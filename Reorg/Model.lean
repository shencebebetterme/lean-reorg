import Std

namespace Reorg

/-- One mined log. A transaction re-mined on a different branch has a different identity. -/
structure Entry where
  height : Nat
  blockHash : String
  txHash : String
  txIndex : Nat
  index : Nat
  address : String
  topics : List String
  data : String
  deriving DecidableEq, Repr

structure Block where
  height : Nat
  hash : String
  parent : String
  logs : List Entry
  transactions : Option (List String) := none
  deriving Repr

abbrev Index := List Entry

def rebuild (blocks : List Block) : Index := blocks.flatMap Block.logs

def add (s : Index) (e : Entry) : Index :=
  if e ∈ s then s else s ++ [e]

def remove (s : Index) (e : Entry) : Index := s.filter (· != e)

def rewind (s : Index) (first : Nat) : Index := s.filter (·.height < first)

inductive Action
  | added (e : Entry)
  | removed (e : Entry)
  | rollback (first : Nat)
  | scan (entries : Index)
  deriving Repr

def step (s : Index) : Action → Index
  | .added e => add s e
  | .removed e => remove s e
  | .rollback first => rewind s first
  | .scan es => es.foldl add s

def replay (events : List Action) : Index := events.foldl step []

theorem duplicate_add (s : Index) (e : Entry) : add (add s e) e = add s e := by
  have h : e ∈ add s e := by unfold add; split <;> simp_all
  exact ite_eq_left h

theorem duplicate_remove (s : Index) (e : Entry) : remove (remove s e) e = remove s e := by
  simp [remove, List.filter_filter]

theorem remove_other_branch (s : Index) (e old : Entry)
    (h : e.blockHash ≠ old.blockHash) : e ∈ remove s old ↔ e ∈ s := by
  have hne : e ≠ old := fun he => h (congrArg Entry.blockHash he)
  simp [remove, hne]

theorem scan_fresh (s es : Index) (h : (s ++ es).Nodup) :
    es.foldl add s = s ++ es := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    have he : e ∉ s := fun hm =>
      (List.nodup_append.mp h).2.2 e hm e (by simp) rfl
    simp only [List.foldl_cons, add, ite_eq_right he]
    exact (ih (s ++ [e]) (by simpa using h)).trans (by simp)

theorem scan_existing (s es : Index) (h : ∀ e ∈ es, e ∈ s) :
    es.foldl add s = s := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, show add s e = s from ite_eq_left (h e (by simp))]
    exact ih fun x hx => h x (by simp [hx])

/-- The old branch can have arbitrary gaps and duplicates after the fork.
Only the retained part needs to be correct. The second (overlapping) scan
can redeliver any subset in any order. -/
theorem recovery (history : List Action) (first : Nat) (kept fresh : List Block)
    (overlap : Index)
    (checkpoint : rewind (replay history) first = rebuild kept)
    (unique : (rebuild (kept ++ fresh)).Nodup)
    (known : ∀ e ∈ overlap, e ∈ rebuild (kept ++ fresh)) :
    replay (history ++ [.rollback first, .scan (rebuild fresh), .scan overlap]) =
      rebuild (kept ++ fresh) := by
  have cat : rebuild (kept ++ fresh) = rebuild kept ++ rebuild fresh := by simp [rebuild]
  rw [replay, List.foldl_append]
  change overlap.foldl add ((rebuild fresh).foldl add (rewind (replay history) first)) = _
  rw [checkpoint, scan_fresh (rebuild kept) (rebuild fresh) (cat ▸ unique), ← cat, scan_existing _ _ known]

/-- A later delivery cannot edit the prefix below the fork point. -/
def Later (first : Nat) : Action → Prop
  | .added e | .removed e => first ≤ e.height
  | .rollback h => first ≤ h
  | .scan es => ∀ e ∈ es, first ≤ e.height

theorem rewind_add (s : Index) (first : Nat) (e : Entry) (h : first ≤ e.height) :
    rewind (add s e) first = rewind s first := by
  unfold add
  split
  · rfl
  · simp [rewind, Nat.not_lt.mpr h]

theorem rewind_scan (s : Index) (first : Nat) (es : Index)
    (h : ∀ e ∈ es, first ≤ e.height) :
    rewind (es.foldl add s) first = rewind s first := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, ih _ (fun x hx => h x (by simp [hx])), rewind_add _ _ _ (h e (by simp))]

theorem rewind_step (s : Index) (first : Nat) (a : Action) (h : Later first a) :
    rewind (step s a) first = rewind s first := by
  cases a with
  | added e => exact rewind_add _ _ _ h
  | scan es => exact rewind_scan _ _ _ h
  | removed e =>
    change first ≤ e.height at h
    simp only [step, remove, rewind, List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases he : x = e
    · simp [he, Nat.not_lt.mpr h]
    · simp [he]
  | rollback k =>
    change first ≤ k at h
    simp only [step, rewind, List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hx : x.height < first
    · simp [hx, Nat.lt_of_lt_of_le hx h]
    · simp [hx]

theorem rewind_history (s : Index) (first : Nat) (ev : List Action)
    (h : ∀ a ∈ ev, Later first a) :
    rewind (ev.foldl step s) first = rewind s first := by
  induction ev generalizing s with
  | nil => rfl
  | cons a ev ih =>
    rw [List.foldl_cons, ih _ (fun x hx => h x (by simp [hx])), rewind_step _ _ _ (h a (by simp))]

/-- A correct checkpoint survives any number of deliveries confined to the
fork region. The old branch and the new branch need not have the same length. -/
theorem recovery_after_outage (saved during : List Action) (first : Nat)
    (kept fresh : List Block) (overlap : Index)
    (checkpoint : replay saved = rebuild kept)
    (below : ∀ e ∈ rebuild kept, e.height < first)
    (later : ∀ a ∈ during, Later first a)
    (unique : (rebuild (kept ++ fresh)).Nodup)
    (known : ∀ e ∈ overlap, e ∈ rebuild (kept ++ fresh)) :
    replay ((saved ++ during) ++ [.rollback first, .scan (rebuild fresh), .scan overlap]) =
      rebuild (kept ++ fresh) := by
  apply recovery _ _ _ _ _ _ unique known
  rw [show replay (saved ++ during) = during.foldl step (replay saved) from List.foldl_append,
    rewind_history _ _ _ later, checkpoint]
  exact List.filter_eq_self.mpr fun e he => decide_eq_true (below e he)

def ordered (es : Index) : Bool :=
  es.zip es.tail |>.all fun (x,y) => x.index < y.index && x.txIndex ≤ y.txIndex

-- Distinct branches can contain the same transaction. Within one block
-- the tx slot and hash determine one another, and each log slot has exactly
-- one payload irrespective of notification order or the removed flag.
def sameBlock (x y : Entry) : Bool :=
  x.height == y.height && ((x.txIndex == y.txIndex) == (x.txHash == y.txHash)) &&
  if x.index == y.index then decide (x = y)
  else if x.index < y.index then x.txIndex ≤ y.txIndex else y.txIndex ≤ x.txIndex

def Block.txHashes (b : Block) : List String :=
  b.transactions.getD ((b.logs.map Entry.txHash).eraseDups)

def Block.valid (b : Block) : Bool :=
  ordered b.logs && b.logs.all fun e =>
    e.height == b.height && e.blockHash == b.hash &&
    (b.logs.all (sameBlock e)) &&
    (match b.transactions with
    | none => true
    | some ts => ts[e.txIndex]? == some e.txHash)

def wellFormed (blocks : List Block) : Bool :=
  !blocks.isEmpty &&
  !(blocks.map Block.hash).contains ((blocks.head?.map Block.parent).getD "") &&
  (blocks.map Block.hash).eraseDups.length == blocks.length &&
  (blocks.zip blocks.tail).all (fun (x,y) => x.height + 1 == y.height && x.hash == y.parent) &&
  blocks.all Block.valid &&
  decide (blocks.flatMap Block.txHashes).Nodup

def Action.entries : Action → Index
  | .added e | .removed e => [e]
  | .scan es => es
  | .rollback _ => []

/-- Even a subsequently discarded event must agree with the other observations
of its block. A canonical block's logs are complete for the recorded filter. -/
def compatible (blocks : List Block) (events : List Action) : Bool :=
  let entries := events.flatMap Action.entries
  entries.all fun x =>
    (blocks.all fun b => (x.blockHash != b.hash || decide (x ∈ b.logs)) &&
      (x.blockHash != b.parent || x.height + 1 == b.height)) &&
    entries.all fun y => x.blockHash != y.blockHash || sameBlock x y

/-- Any two observations of one mined log slot agree on every decoded
field, even when separated by a rollback. -/
theorem event_slot_unique {blocks : List Block} {events : List Action}
    (h : compatible blocks events = true) {x y : Entry}
    (hx : x ∈ events.flatMap Action.entries) (hy : y ∈ events.flatMap Action.entries)
    (hb : x.blockHash = y.blockHash) (hi : x.index = y.index) : x = y := by
  have hxy := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ hx)).2 _ hy
  simp [hb, sameBlock, hi] at hxy
  exact hxy.2

theorem canonical_delivery {blocks : List Block} {events : List Action}
    (h : compatible blocks events = true) {b : Block} {e : Entry}
    (hb : b ∈ blocks) (he : e ∈ events.flatMap Action.entries)
    (hash : e.blockHash = b.hash) : e ∈ b.logs := by
  have he' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ he)).1 _ hb
  simpa [hash] using (Bool.and_eq_true_iff.mp he').1

theorem transaction_slot {blocks : List Block} (h : wellFormed blocks = true)
    {b : Block} {e : Entry} {ts : List String} (hb : b ∈ blocks) (he : e ∈ b.logs)
    (ht : b.transactions = some ts) : ts[e.txIndex]? = some e.txHash := by
  have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2 _ hb
  have tx := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hv).2 _ he
  simpa [ht] using (Bool.and_eq_true_iff.mp tx).2

def recordingValid (chainId : Nat) (blocks : List Block) (events : List Action) : Bool :=
  chainId != 0 && wellFormed blocks && compatible blocks events

/-- Explicit fallback for arbitrary schedules. No inference about how the
checkpoint was restored is made by this finite comparison. -/
def compareIndex (chainId : Nat) (blocks : List Block) (events : List Action) : Bool :=
  recordingValid chainId blocks events && decide (replay events = rebuild blocks)

theorem comparison_sound {chainId : Nat} {blocks : List Block} {events : List Action}
    (h : compareIndex chainId blocks events = true) :
    recordingValid chainId blocks events = true ∧ replay events = rebuild blocks := by
  simpa [compareIndex] using h

end Reorg
