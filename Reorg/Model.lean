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

def wellFormed (blocks : List Block) : Bool :=
  !blocks.isEmpty &&
  !(blocks.map Block.hash).contains ((blocks.head?.map Block.parent).getD "") &&
  (blocks.map Block.hash).eraseDups.length == blocks.length &&
  (blocks.zip blocks.tail).all (fun (x,y) => x.height + 1 == y.height && x.hash == y.parent) &&
  blocks.all (fun b => ordered b.logs && b.logs.all fun e =>
    e.height == b.height && e.blockHash == b.hash)

def check (blocks : List Block) (events : List Action) : Bool :=
  wellFormed blocks && decide (replay events = rebuild blocks)

theorem sound {blocks : List Block} {events : List Action} (h : check blocks events = true) :
    wellFormed blocks = true ∧ replay events = rebuild blocks := by
  simpa [check] using h

end Reorg
