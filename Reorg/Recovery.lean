import Reorg.Model

namespace Reorg

/-- The canonical order on mined entries is independent of their arrival order. -/
def Earlier (x y : Entry) : Prop :=
  x.height < y.height ∨ (x.height = y.height ∧ x.index < y.index)

instance : DecidableRel Earlier := fun x y => by unfold Earlier; infer_instance

theorem ordered_unique {xs : Index} (h : xs.Pairwise Earlier) : xs.Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply h.imp
  intro x y hxy he
  subst y
  simp [Earlier] at hxy

/-- Validate prefix and scan *separately*. Require complete membership in
both directions and strict order by height and log index. -/
def covers (xs ys : Index) : Bool :=
  decide (xs.Pairwise Earlier) && decide (ys.Pairwise Earlier) &&
  (xs.all fun x => decide (x ∈ ys)) && (ys.all fun y => decide (y ∈ xs))

theorem covers_sound {xs ys : Index} (h : covers xs ys = true) : xs = ys := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hx, hy⟩, forward⟩, backward⟩ := h
  apply List.Perm.eq_of_pairwise _ hx hy
  · exact (List.perm_ext_iff_of_nodup (ordered_unique hx) (ordered_unique hy)).mpr
      fun x => ⟨forward x, backward x⟩
  · intro x y _ _ hxy hyx
    unfold Earlier at *
    omega

def isLater (first : Nat) : Action → Bool
  | .added e | .removed e => first ≤ e.height
  | .rollback h => first ≤ h
  | .scan es => es.all fun e => first ≤ e.height

theorem isLater_sound {first : Nat} {a : Action} (h : isLater first a = true) :
    Later first a := by
  cases a <;> simpa [isLater, Later, List.all_eq_true] using h

/-- After the complete backfill, arbitrary redeliveries of known entries and
late removals for obsolete entries are harmless. -/
def stable (s : Index) : Action → Bool
  | .added e => decide (e ∈ s)
  | .removed e => decide (e ∉ s)
  | .scan es => es.all fun e => decide (e ∈ s)
  | .rollback _ => false

theorem stable_step {s : Index} {a : Action} (h : stable s a = true) : step s a = s := by
  cases a with
  | added e => exact ite_eq_left (of_decide_eq_true h)
  | removed e =>
    have he : e ∉ s := of_decide_eq_true h
    apply List.filter_eq_self.mpr
    intro x hx
    exact bne_iff_ne.mpr fun eq => he (eq ▸ hx)
  | scan es =>
    apply scan_existing
    simpa [stable, List.all_eq_true] using h
  | rollback _ => contradiction

theorem stable_tail {s : Index} {tail : List Action} (h : tail.all (stable s) = true) :
    tail.foldl step s = s := by
  induction tail with
  | nil => rfl
  | cons a tail ih =>
    obtain ⟨ha, ht⟩ := Bool.and_eq_true_iff.mp h
    rw [List.foldl_cons, stable_step ha, ih ht]

def conditions (saved during : List Action) (first : Nat) (kept fresh : List Block)
    (fill : Index) (tail : List Action) : Bool :=
  fresh.head?.map Block.height == some first &&
  (rebuild kept).all (fun e => e.height < first) &&
  during.all (isLater first) &&
  covers (replay saved) (rebuild kept) &&
  covers fill (rebuild fresh) &&
  decide (rebuild (kept ++ fresh)).Nodup &&
  tail.all (stable (rebuild (kept ++ fresh)))

/-- The preconditions suffice without inspecting the final replay. In
particular, the intervening old branch is never compared with a rebuild. -/
theorem conditions_sound {saved during : List Action} {first : Nat} {kept fresh : List Block}
    {fill : Index} {tail : List Action}
    (h : conditions saved during first kept fresh fill tail = true) :
    replay ((saved ++ during) ++ .rollback first :: .scan fill :: tail) =
      rebuild (kept ++ fresh) := by
  simp only [conditions, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, below⟩, later⟩, checkpoint⟩, backfill⟩, unique⟩, rest⟩ := h
  have core := recovery_after_outage saved during first kept fresh [] (covers_sound checkpoint)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp below e he))
    (fun a ha => isLater_sound (List.all_eq_true.mp later a ha)) unique (by simp)
  rw [covers_sound backfill]
  simp only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil, step] at core ⊢
  rw [core, stable_tail rest]

def boundary (events : List Action) : Nat :=
  events.length - (events.reverse.findIdx (fun a => a matches .rollback _) + 1)

def savedCount (past : List Action) (first : Nat) : Nat :=
  past.length - (past.reverse.takeWhile (isLater first)).length

/-- Split at the last rollback, just before the maximal run of actions
confined to the fork, and at the same cutoff in the canonical window. -/
def recoveryPlan (blocks : List Block) (events : List Action) : Bool :=
  let offset := boundary events
  match events.drop offset with
  | .rollback first :: .scan fill :: tail =>
    let past := events.take offset
    let n := savedCount past first
    let below := fun b : Block => decide (b.height < first)
    conditions (past.take n) (past.drop n) first (blocks.takeWhile below)
      (blocks.dropWhile below) fill tail
  | _ => false

/-- Witness what was retained at rollback, the exact backfill and the state
after *every prefix* of late deliveries, including zero late deliveries. -/
def Stages (blocks : List Block) (events : List Action) : Prop :=
  ∃ (past : List Action) (first : Nat) (fill : Index) (tail : List Action),
    events = past ++ .rollback first :: .scan fill :: tail ∧
    (blocks.dropWhile (fun b => b.height < first)).head?.map Block.height = some first ∧
    rewind (replay past) first = rebuild (blocks.takeWhile fun b => b.height < first) ∧
    fill = rebuild (blocks.dropWhile fun b => b.height < first) ∧
    ∀ n, replay (past ++ .rollback first :: .scan fill :: tail.take n) = rebuild blocks

theorem recoveryPlan_sound {blocks : List Block} {events : List Action}
    (h : recoveryPlan blocks events = true) : Stages blocks events := by
  unfold recoveryPlan at h
  dsimp only at h
  split at h
  · rename_i first fill tail splitAt
    refine ⟨events.take (boundary events), first, fill, tail, ?_, ?_⟩
    · rw [← splitAt, List.take_append_drop]
    have facts := h
    simp only [conditions, Bool.and_eq_true, beq_iff_eq] at facts
    obtain ⟨⟨⟨⟨⟨⟨cutoff, below⟩, later⟩, checkpoint⟩, backfill⟩, _⟩, _⟩ := facts
    refine ⟨cutoff, ?_, covers_sound backfill, ?_⟩
    · let past := events.take (boundary events)
      let saved := past.take (savedCount past first)
      have keep := rewind_history (replay saved) first _
        (fun a ha => isLater_sound (List.all_eq_true.mp later a ha))
      have correct : rewind (replay saved) first =
          rebuild (blocks.takeWhile fun b => b.height < first) := by
        dsimp [saved, past]
        rw [covers_sound checkpoint]
        exact List.filter_eq_self.mpr (List.all_eq_true.mp below)
      have result := keep.trans correct
      simp only [saved, past, replay, ← List.foldl_append, List.take_append_drop] at result
      exact result
    · intro n
      have part := Bool.and_eq_true_iff.mp h
      have shortened := conditions_sound (tail := tail.take n)
        (Bool.and_eq_true_iff.mpr ⟨part.1, List.all_eq_true.mpr
          (fun a ha => List.all_eq_true.mp part.2 a (List.mem_of_mem_take ha))⟩)
      rw [List.take_append_drop, List.takeWhile_append_dropWhile] at shortened
      exact shortened
  · contradiction

theorem Stages.final_eq {blocks : List Block} {events : List Action}
    (h : Stages blocks events) : replay events = rebuild blocks := by
  obtain ⟨past, first, fill, tail, shape, _, _, _, all⟩ := h
  rw [shape]
  simpa using all tail.length

def checkRecovery (chainId : Nat) (blocks : List Block) (events : List Action) : Bool :=
  recordingValid chainId blocks events && recoveryPlan blocks events

/-- The strict CLI path checks structural premises. Its proof invokes the
outage theorem and the late-delivery invariant, with no equality oracle. -/
theorem recovery_sound {chainId : Nat} {blocks : List Block} {events : List Action}
    (h : checkRecovery chainId blocks events = true) :
    recordingValid chainId blocks events = true ∧ Stages blocks events ∧
    replay events = rebuild blocks := by
  have hh := Bool.and_eq_true_iff.mp h
  have stages := recoveryPlan_sound hh.2
  exact ⟨hh.1, stages, stages.final_eq⟩

end Reorg
