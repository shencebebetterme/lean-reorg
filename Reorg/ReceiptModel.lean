import Reorg.Recovery

/-! A range scan is an observation, never a source for the canonical index.
    Headers carry all transaction hashes, including the ones with no logs.
    Each block holds the receipts in transaction order. -/

namespace Reorg.Receipts

/-- An absent condition is a wildcard. A present list is a disjunction. -/
abbrev Choice := Option (List String)

structure Query where
  first : Nat
  last : Nat
  addresses : Choice
  topics : List Choice
  deriving DecidableEq, Repr

structure Receipt where
  height : Nat
  blockHash : String
  txHash : String
  txIndex : Nat
  success : Bool
  logs : Index
  deriving DecidableEq, Repr

structure Frame where
  height : Nat
  hash : String
  parent : String
  transactions : List String
  receipts : List Receipt
  deriving DecidableEq, Repr

structure Window where
  chainId : Nat
  query : Query
  blocks : List Frame
  observed : Index
  deriving DecidableEq, Repr

def allowed (c : Choice) (x : String) : Bool :=
  match c with
  | none => true
  | some xs => xs.contains x

def Allows (c : Choice) (x : String) : Prop :=
  ∀ xs, c = some xs → x ∈ xs

theorem allowed_iff {c : Choice} {x : String} : allowed c x = true ↔ Allows c x := by
  cases c <;> simp [allowed, Allows]

def testTopics : List Choice → List String → Bool
  | [], _ => true
  | _ :: _, [] => false
  | c :: cs, x :: xs => allowed c x && testTopics cs xs

/-- Null still requires a topic at that position. Unspecified trailing
positions are unrestricted. -/
def TopicMatch (cs : List Choice) (xs : List String) : Prop :=
  ∀ (i : Nat) c, cs[i]? = some c → ∃ x, xs[i]? = some x ∧ Allows c x

theorem testTopics_iff {cs : List Choice} {xs : List String} :
    testTopics cs xs = true ↔ TopicMatch cs xs := by
  induction cs generalizing xs with
  | nil => simp [testTopics, TopicMatch]
  | cons c cs ih =>
    cases xs with
    | nil =>
      constructor
      · intro h; contradiction
      · intro h; obtain ⟨_, impossible, _⟩ := h 0 c rfl; contradiction
    | cons x xs =>
      rw [testTopics, Bool.and_eq_true, allowed_iff, ih]
      constructor
      · rintro ⟨head, tail⟩ (_ | i) d hd
        · have : c = d := Option.some.inj hd
          exact ⟨x, rfl, this ▸ head⟩
        · exact tail i d hd
      · intro h
        obtain ⟨y, hy, head⟩ := h 0 c rfl
        have : x = y := Option.some.inj hy
        exact ⟨this.symm ▸ head, fun i d hd => h (i + 1) d hd⟩

def Query.select (q : Query) (e : Entry) : Bool :=
  q.first ≤ e.height && e.height ≤ q.last && allowed q.addresses e.address &&
    testTopics q.topics e.topics

def Query.Matches (q : Query) (e : Entry) : Prop :=
  q.first ≤ e.height ∧ e.height ≤ q.last ∧ Allows q.addresses e.address ∧
    TopicMatch q.topics e.topics

theorem Query.select_iff {q : Query} {e : Entry} : q.select e = true ↔ q.Matches e := by
  simp only [select, Matches, Bool.and_eq_true, decide_eq_true_eq, allowed_iff,
    testTopics_iff, and_assoc]

def Frame.logs (b : Frame) : Index := b.receipts.flatMap Receipt.logs

def Frame.block (b : Frame) : Block :=
  ⟨b.height, b.hash, b.parent, b.logs, some b.transactions⟩

def Window.raw (w : Window) : Index := w.blocks.flatMap Frame.logs

/-- Full unfiltered receipt rebuild, then the range predicate. -/
def Window.index (w : Window) : Index :=
  (rebuild (w.blocks.map Frame.block)).filter w.query.select

theorem Window.index_eq (w : Window) : w.index = w.raw.filter w.query.select := by
  simp [index, rebuild, List.flatMap_map, Frame.block, raw]

/-- A count over individual receipts. The checker need not match any
position of the observed list to a position in a filtered rebuild. -/
def Window.expectedCount (w : Window) : Nat :=
  ((w.blocks.flatMap Frame.receipts).map fun r => r.logs.countP w.query.select).sum

theorem Window.expectedCount_eq (w : Window) : w.expectedCount = w.index.length := by
  rw [index_eq, ← List.countP_eq_length_filter]
  have raw_eq : w.raw = (w.blocks.flatMap Frame.receipts).flatMap Receipt.logs := by
    rw [List.flatMap_assoc]; rfl
  rw [raw_eq, List.countP_flatMap]; rfl

def Window.rangeOK (w : Window) : Bool :=
  0 < w.chainId && w.query.first ≤ w.query.last &&
  w.query.last + 1 == w.query.first + w.blocks.length &&
  w.blocks.map Frame.height == List.range' w.query.first w.blocks.length

def Window.chainOK (w : Window) : Bool :=
  let hashes := w.blocks.map Frame.hash
  decide hashes.Nodup && !hashes.contains ((w.blocks.head?.map Frame.parent).getD "") &&
  (w.blocks.zip w.blocks.tail).all (fun (a,b) => a.hash == b.parent) &&
  decide (w.blocks.flatMap Frame.transactions).Nodup

def Frame.coverageOK (b : Frame) : Bool :=
  b.receipts.map Receipt.txHash == b.transactions &&
  b.receipts.map Receipt.txIndex == List.range b.receipts.length

def Frame.identityOK (b : Frame) (r : Receipt) : Bool :=
  r.height == b.height && r.blockHash == b.hash && (r.success || r.logs.isEmpty) &&
  r.logs.all fun e => e.height == b.height && e.blockHash == b.hash &&
    e.txHash == r.txHash && e.txIndex == r.txIndex

def Frame.denseOK (b : Frame) : Bool :=
  b.logs.map Entry.index == List.range b.logs.length

/-- Check subset, strict order and cardinality. In particular the checker
does not use equality to a filtered rebuild or require reverse membership. -/
def checks (w : Window) : List (String × Bool) :=
  [("block_range", w.rangeOK),
   ("canonical_chain", w.chainOK),
   ("receipt_coverage", w.blocks.all Frame.coverageOK),
   ("receipt_identity", w.blocks.all fun b => b.receipts.all b.identityOK),
   ("receipt_log_index", w.blocks.all Frame.denseOK),
   ("foreign_log", w.observed.all fun e => decide (e ∈ w.raw)),
   ("filter_violation", w.observed.all w.query.select),
   ("scan_order", decide (w.observed.Pairwise Earlier)),
   ("missing_log", w.observed.length == w.expectedCount)]

def audit (w : Window) : Bool := (checks w).all Prod.snd

/-- The observed heights are exactly the requested closed interval, in
strict order. The first parent lies outside the interval. -/
structure Span (w : Window) : Prop where
  chain : 0 < w.chainId
  nonempty : w.query.first ≤ w.query.last
  order : w.blocks.Pairwise (fun a b => a.height < b.height)
  range : ∀ n, (∃ b ∈ w.blocks, b.height = n) ↔ w.query.first ≤ n ∧ n ≤ w.query.last
  hashes : (w.blocks.map Frame.hash).Nodup
  parent : ((w.blocks.head?.map Frame.parent).getD "") ∉ w.blocks.map Frame.hash
  links : ∀ a b, (a,b) ∈ w.blocks.zip w.blocks.tail → a.hash = b.parent
  transactions : (w.blocks.flatMap Frame.transactions).Nodup

/-- A receipt is tied to its header slot, even if it emitted no logs. -/
structure Slot (b : Frame) (i : Nat) (tx : String) (r : Receipt) : Prop where
  located : b.receipts[i]? = some r
  transaction : b.transactions[i]? = some tx
  index : r.txIndex = i
  hash : r.txHash = tx
  height : r.height = b.height
  blockHash : r.blockHash = b.hash
  live : ∀ e ∈ r.logs, r.success = true ∧ e.height = b.height ∧ e.blockHash = b.hash ∧
    e.txHash = tx ∧ e.txIndex = i

theorem Slot.unique {b : Frame} {i : Nat} {tx : String} {r s : Receipt}
    (hr : Slot b i tx r) (hs : Slot b i tx s) : r = s :=
  Option.some.inj (hr.located.symm.trans hs.located)

/-- Both directions include empty and reverted receipts. Log positions
are block-global, before filtering. -/
structure Complete (b : Frame) : Prop where
  forward : ∀ (i : Nat) tx, b.transactions[i]? = some tx → ∃ r, Slot b i tx r
  backward : ∀ (i : Nat) r, b.receipts[i]? = some r → Slot b i r.txHash r
  dense : ∀ (i : Nat) e, b.logs[i]? = some e → e.index = i

def Origin (w : Window) (e : Entry) : Prop :=
  ∃ b ∈ w.blocks, ∃ r, Slot b e.txIndex e.txHash r ∧ r.success = true ∧
    e ∈ r.logs ∧ b.logs[e.index]? = some e

/-- The recovery statement allows an arbitrary prior index. Entries
below the query survive unchanged. No claim is made about their accuracy. -/
structure Corresponds (w : Window) : Prop where
  span : Span w
  coverage : ∀ b ∈ w.blocks, Complete b
  order : w.observed.Pairwise Earlier
  member : ∀ e, e ∈ w.observed ↔ w.query.Matches e ∧ Origin w e
  answer : w.observed = w.index
  refresh : ∀ prior, step (rewind prior w.query.first) (.scan w.observed) =
    rewind prior w.query.first ++ w.index
  outage : ∀ (prior : Index) (during tail : List Action),
    (∀ a ∈ during, Later w.query.first a) →
    tail.all (stable (rewind prior w.query.first ++ w.index)) = true →
    ∀ n, (during ++ .rollback w.query.first :: .scan w.observed :: tail.take n).foldl step prior =
      rewind prior w.query.first ++ w.index

end Reorg.Receipts
