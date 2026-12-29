import Reorg.ReceiptModel

namespace Reorg.Receipts

theorem span_sound {w : Window} (hr : w.rangeOK = true) (hc : w.chainOK = true) : Span w := by
  simp only [Window.rangeOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  obtain ⟨⟨⟨chain, interval⟩, size⟩, heights⟩ := hr
  simp [Window.chainOK, List.all_eq_true] at hc
  obtain ⟨⟨⟨unique, parent⟩, links⟩, txs⟩ := hc
  refine ⟨chain, interval, ?_, ?_, unique, by simpa using parent, links, txs⟩
  · apply (List.pairwise_map (f := Frame.height) (R := (· < ·))).mp
    rw [heights]
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp [List.getElem_range', lt]
  · intro n
    rw [← List.mem_map, heights, List.mem_range']
    constructor
    · rintro ⟨i, hi, hn⟩
      omega
    · intro hn
      exact ⟨n - w.query.first, by omega, by omega⟩

private theorem position_of_range {xs : List α} {f : α → Nat}
    (h : xs.map f = List.range xs.length) {i : Nat} {x : α}
    (hi : xs[i]? = some x) : f x = i := by
  have hg := List.getElem?_range (List.getElem?_eq_some_iff.mp hi).choose
  rw [← h, List.getElem?_map, hi] at hg
  exact Option.some.inj hg

theorem complete_sound {b : Frame} (hc : b.coverageOK = true)
    (hid : b.receipts.all b.identityOK = true) (hd : b.denseOK = true) : Complete b := by
  simp only [Frame.coverageOK, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hashes, indices⟩ := hc
  have identified (i : Nat) (r : Receipt) (hi : b.receipts[i]? = some r) :
      Slot b i r.txHash r := by
    have position := position_of_range indices hi
    have h := List.all_eq_true.mp hid r (List.mem_of_getElem? hi)
    simp only [Frame.identityOK, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨height, blockHash⟩, status⟩, events⟩ := h
    refine ⟨hi, ?_, position, rfl, height, blockHash, ?_⟩
    · rw [← hashes, List.getElem?_map, hi]; rfl
    · intro e he
      obtain ⟨⟨⟨hh, hb⟩, ht⟩, hx⟩ := events e he
      refine ⟨?_, hh, hb, ht, hx.trans position⟩
      rcases status with success | empty
      · exact success
      · simp [List.isEmpty_iff.mp empty] at he
  refine ⟨?_, identified, ?_⟩
  · intro i tx htx
    rw [← hashes, List.getElem?_map] at htx
    obtain ⟨r, hi, rfl⟩ := Option.map_eq_some_iff.mp htx
    exact ⟨r, identified i r hi⟩
  · intro i e hi
    exact position_of_range (beq_iff_eq.mp hd) hi

theorem Complete.own {b : Frame} (h : Complete b) {r : Receipt} (hr : r ∈ b.receipts) :
    Slot b r.txIndex r.txHash r := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  have hs := h.backward i r hi
  rw [hs.index]
  exact hs

theorem Complete.position {b : Frame} (h : Complete b) {e : Entry} (he : e ∈ b.logs) :
    b.logs[e.index]? = some e := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  rw [h.dense i e hi, hi]

theorem Complete.height {b : Frame} (h : Complete b) {e : Entry} (he : e ∈ b.logs) :
    e.height = b.height := by
  obtain ⟨r, hr, entry⟩ := List.mem_flatMap.mp he
  exact ((h.own hr).live e entry).2.1

/-- No order hypothesis on either receipt logs or the rebuilt list is
needed. Header order and dense block-global indices suffice. -/
theorem raw_order {w : Window} (span : Span w) (complete : ∀ b ∈ w.blocks, Complete b) :
    w.raw.Pairwise Earlier := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro b hb
    have h := complete b hb
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    refine Or.inr ⟨(h.height (List.getElem_mem hi)).trans (h.height (List.getElem_mem hj)).symm, ?_⟩
    rw [h.dense i _ (List.getElem?_eq_getElem hi), h.dense j _ (List.getElem?_eq_getElem hj)]
    exact lt
  · apply span.order.imp_of_mem
    intro a b ha hb lt x hx y hy
    exact Or.inl (by rw [(complete a ha).height hx, (complete b hb).height hy]; exact lt)

theorem raw_iff_origin {w : Window} (complete : ∀ b ∈ w.blocks, Complete b) (e : Entry) :
    e ∈ w.raw ↔ Origin w e := by
  constructor
  · intro he
    obtain ⟨b, hb, he⟩ := List.mem_flatMap.mp he
    have h := complete b hb
    have position := h.position he
    obtain ⟨r, hr, entry⟩ := List.mem_flatMap.mp he
    have slot := h.own hr
    obtain ⟨success, _, _, tx, idx⟩ := slot.live e entry
    exact ⟨b, hb, r, by rw [tx, idx]; exact slot, success, entry, position⟩
  · rintro ⟨b, hb, _, _, _, _, here⟩
    exact List.mem_flatMap.mpr ⟨b, hb, List.mem_of_getElem? here⟩

/-- If a selected log were missing, inserting it into the duplicate-free
observation would give a subset larger than the entire rebuild. -/
theorem ordered_subset_eq {xs ys : Index} (hx : xs.Pairwise Earlier) (hy : ys.Pairwise Earlier)
    (sub : xs ⊆ ys) (size : xs.length = ys.length) : xs = ys := by
  have distinct := ordered_unique hx
  have perm : xs.Perm ys := by
    apply (List.perm_ext_iff_of_nodup distinct (ordered_unique hy)).mpr
    intro e
    refine ⟨fun he => sub he, ?_⟩
    intro he
    by_cases absent : e ∈ xs
    · exact absent
    have more := List.nodup_cons.mpr ⟨absent, distinct⟩
    have larger : e :: xs ⊆ ys := by
      intro x mem
      rcases List.mem_cons.mp mem with rfl | hx'
      · exact he
      · exact sub hx'
    have impossible := more.length_le_of_subset larger
    simp only [List.length_cons] at impossible
    omega
  apply List.Perm.eq_of_pairwise _ hx hy perm
  intro x y _ _ hxy hyx
  unfold Earlier at *
  omega

/-- Generalize the existing scan lemma to arbitrary retained entries,
including duplicates. Only the incoming part needs to be duplicate-free. -/
theorem scan_disjoint (s xs : Index) (unique : xs.Nodup) (apart : ∀ e ∈ xs, e ∉ s) :
    xs.foldl add s = s ++ xs := by
  induction xs generalizing s with
  | nil => simp
  | cons e es ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    have separate : ∀ x ∈ es, x ∉ s ++ [e] := by
      intro x hx
      simp [apart x (by simp [hx]), show x ≠ e from fun eq => fresh (eq ▸ hx)]
    rw [List.foldl_cons, show add s e = s ++ [e] from ite_eq_right (apart e (by simp)),
      ih _ rest separate]
    simp

theorem audit_sound {w : Window} (checked : audit w = true) : Corresponds w := by
  simp only [audit, checks, List.all_cons, List.all_nil, Bool.and_eq_true, and_true,
    decide_eq_true_eq, beq_iff_eq] at checked
  obtain ⟨hr, hc, coverage, identityOK, dense, known, selected, order, count⟩ := checked
  have span := span_sound hr hc
  have complete (b : Frame) (hb : b ∈ w.blocks) : Complete b :=
    complete_sound (List.all_eq_true.mp coverage b hb) (List.all_eq_true.mp identityOK b hb)
      (List.all_eq_true.mp dense b hb)
  have indexOrder : w.index.Pairwise Earlier := by
    rw [Window.index_eq]
    exact (raw_order span complete).filter _
  have answer : w.observed = w.index := by
    apply ordered_subset_eq order indexOrder _ (count.trans w.expectedCount_eq)
    intro e he
    rw [Window.index_eq]
    exact List.mem_filter.mpr ⟨of_decide_eq_true (List.all_eq_true.mp known e he),
      List.all_eq_true.mp selected e he⟩
  have refresh (prior : Index) : step (rewind prior w.query.first) (.scan w.observed) =
      rewind prior w.query.first ++ w.index := by
    rw [answer]
    apply scan_disjoint _ _ (ordered_unique indexOrder)
    intro e he retained
    rw [Window.index_eq] at he
    have ge := (Query.select_iff.mp (List.mem_filter.mp he).2).1
    exact Nat.not_lt.mpr ge (of_decide_eq_true (List.mem_filter.mp retained).2)
  refine ⟨span, complete, order, ?_, answer, refresh, ?_⟩
  · intro e
    rw [answer, Window.index_eq, List.mem_filter, Query.select_iff,
      raw_iff_origin complete, and_comm]
  · intro prior during tail confined safe n
    rw [List.foldl_append, List.foldl_cons, List.foldl_cons]
    change (tail.take n).foldl step
      (step (rewind (during.foldl step prior) w.query.first) (.scan w.observed)) = _
    rw [rewind_history _ _ _ confined, refresh]
    exact stable_tail (List.all_eq_true.mpr fun a ha =>
      List.all_eq_true.mp safe a (List.mem_of_mem_take ha))

/-! Completeness permits semantic counterexamples. A failed decision
    alone would not refute the specification if the checks were stricter
    than the theorem's conclusion. -/

theorem Span.rangeOK {w : Window} (h : Span w) : w.rangeOK = true := by
  let n := w.query.last + 1 - w.query.first
  have interval := h.nonempty
  have order : (w.blocks.map Frame.height).Pairwise (· < ·) := List.pairwise_map.mpr h.order
  have orderedRange : (List.range' w.query.first n).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp [List.getElem_range', lt]
  have heights : w.blocks.map Frame.height = List.range' w.query.first n := by
    apply List.Perm.eq_of_pairwise _ order orderedRange
    · have unique : (w.blocks.map Frame.height).Nodup :=
        List.nodup_iff_pairwise_ne.mpr (order.imp (fun lt => Nat.ne_of_lt lt))
      apply (List.perm_ext_iff_of_nodup unique (List.nodup_range' 1)).mpr
      intro i
      rw [List.mem_map, h.range, List.mem_range']
      dsimp [n]
      constructor
      · intro _
        exact ⟨i - w.query.first, by omega, by omega⟩
      · rintro ⟨j, hj, hi⟩
        omega
    · intro x y _ _ xy yx
      omega
  have size := congrArg List.length heights
  simp only [List.length_map, List.length_range'] at size
  simp only [Window.rangeOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, size]
  exact ⟨⟨⟨h.chain, interval⟩, by dsimp [n]; omega⟩, heights⟩

theorem Span.chainOK {w : Window} (h : Span w) : w.chainOK = true := by
  simp [Window.chainOK, List.all_eq_true]
  exact ⟨⟨⟨h.hashes, by simpa using h.parent⟩, h.links⟩, h.transactions⟩

private theorem range_of_position {xs : List α} {f : α → Nat}
    (h : ∀ (i : Nat) x, xs[i]? = some x → f x = i) :
    xs.map f = List.range xs.length := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map, List.getElem_range]
    exact h i _ (List.getElem?_eq_getElem _)

theorem Complete.coverageOK {b : Frame} (h : Complete b) : b.coverageOK = true := by
  simp only [Frame.coverageOK, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, range_of_position fun i r hi => (h.backward i r hi).index⟩
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  cases hi : b.receipts[i]? with
  | some r => exact (h.backward i r hi).transaction.symm
  | none =>
    cases ht : b.transactions[i]? with
    | none => rfl
    | some tx =>
      obtain ⟨r, slot⟩ := h.forward i tx ht
      have impossible := hi.symm.trans slot.located
      contradiction

theorem Complete.identityOK {b : Frame} (h : Complete b) : b.receipts.all b.identityOK = true := by
  apply List.all_eq_true.mpr
  intro r hr
  have slot := h.own hr
  simp only [Frame.identityOK, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.all_eq_true]
  refine ⟨⟨⟨slot.height, slot.blockHash⟩, ?_⟩, ?_⟩
  · cases he : r.logs with
    | nil => exact Or.inr rfl
    | cons e es => exact Or.inl (slot.live e (by simp [he])).1
  · intro e he
    obtain ⟨_, height, blockHash, txHash, index⟩ := slot.live e he
    exact ⟨⟨⟨height, blockHash⟩, txHash⟩, index⟩

theorem audit_complete {w : Window} (h : Corresponds w) : audit w = true := by
  have subset (e : Entry) (he : e ∈ w.observed) : e ∈ w.raw ∧ w.query.select e = true := by
    obtain ⟨selected, origin⟩ := (h.member e).mp he
    exact ⟨(raw_iff_origin h.coverage e).mpr origin, Query.select_iff.mpr selected⟩
  simp only [audit, checks, List.all_cons, List.all_nil, Bool.and_eq_true, and_true,
    decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  exact ⟨h.span.rangeOK, h.span.chainOK, fun b hb => (h.coverage b hb).coverageOK,
    fun b hb => List.all_eq_true.mp (h.coverage b hb).identityOK,
    fun b hb => beq_iff_eq.mpr (range_of_position (h.coverage b hb).dense),
    fun e he => (subset e he).1, fun e he => (subset e he).2, h.order,
    by rw [h.answer, Window.expectedCount_eq]⟩

theorem audit_rejected {w : Window} (failed : ¬ audit w = true) : ¬ Corresponds w :=
  fun h => failed (audit_complete h)

end Reorg.Receipts
