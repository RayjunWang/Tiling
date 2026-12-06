import Theorems.RectangleTilingsActualMovieMachinePlan

/-! Feed the actual pairs of original and parked outside bridges to the
owned machine compiler without replacing either of their literal cells. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical

theorem source_and_parked_biUnion {η : Type} {M : ℕ+} {movie : Fin 4}
    (J : Finset η) (X Y : η → StraightMovieBridge M movie) :
    ((J.disjSum J).biUnion fun p => ((Sum.elim X Y) p).cells) =
      J.biUnion (fun p => (X p).cells ∪ (Y p).cells) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨p | p, hp, hu⟩
    · exact ⟨p, Finset.inl_mem_disjSum.mp hp, Or.inl hu⟩
    · exact ⟨p, Finset.inr_mem_disjSum.mp hp, Or.inr hu⟩
  · rintro ⟨p, hp, hu | hu⟩
    · exact ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
    · exact ⟨.inr p, Finset.inr_mem_disjSum.mpr hp, hu⟩

theorem source_and_parked_pairwise {η : Type} {M : ℕ+} {movie : Fin 4}
    (J : Finset η) (X Y : η → StraightMovieBridge M movie)
    (hPair : (J : Set η).PairwiseDisjoint fun p => (X p).cells ∪ (Y p).cells)
    (hInternal : ∀ p ∈ J, Disjoint (X p).cells (Y p).cells) :
    ((J.disjSum J : Finset (η ⊕ η)) : Set (η ⊕ η)).PairwiseDisjoint fun p => ((Sum.elim X Y) p).cells := by
  rintro (p | p) hp (q | q) hq hne
  · exact (hPair (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq)
      (fun h => hne (congrArg Sum.inl h))).mono Finset.subset_union_left Finset.subset_union_left
  · by_cases h : p = q
    · subst q
      exact hInternal p (Finset.inl_mem_disjSum.mp hp)
    · exact (hPair (Finset.inl_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq) h).mono
        Finset.subset_union_left Finset.subset_union_right
  · by_cases h : p = q
    · subst q
      exact (hInternal p (Finset.inr_mem_disjSum.mp hp)).symm
    · exact (hPair (Finset.inr_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq) h).mono
        Finset.subset_union_right Finset.subset_union_left
  · exact (hPair (Finset.inr_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq)
      (fun h => hne (congrArg Sum.inr h))).mono Finset.subset_union_right Finset.subset_union_right

theorem source_and_parked_sides_biUnion {α β : Type} {M : ℕ+} {movie : Fin 4}
    (L : Finset α) (R : Finset β) (XL YL : α → StraightMovieBridge M movie) (XR YR : β → StraightMovieBridge M movie) :
    ((L.disjSum R).biUnion fun p => ((Sum.elim XL XR) p).cells ∪ ((Sum.elim YL YR) p).cells) =
      (L.biUnion (fun p => (XL p).cells ∪ (YL p).cells)) ∪ (R.biUnion (fun p => (XR p).cells ∪ (YR p).cells)) := by
  ext u
  simp only [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨p | p, hp, hu⟩
    · exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩
    · exact Or.inr ⟨p, Finset.inr_mem_disjSum.mp hp, hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
    · exact ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
    · exact ⟨.inr p, Finset.inr_mem_disjSum.mpr hp, hu⟩

end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical

theorem outside_channel_pairing
    {movie : Fin 4} {M : ℕ+} {start : ℤ} {H middle collar center : ℕ}
    (T : MachineRecodingTiming M start H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {α β : Type} (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ start)
    (hLate : ∀ p ∈ E, start + ((H + middle + H : ℕ) : ℤ) ≤ (XR p).outgoing.start)
    (hParkBetween : ∀ p ∈ J, ∀ q ∈ E,
      Disjoint (YL p).outgoing.footprint.finsetCells (YR q).outgoing.footprint.finsetCells)
    (hOutsideL : (J : Set α).PairwiseDisjoint (fun p => (XL p).cells ∪ (YL p).cells))
    (hOutsideR : (E : Set β).PairwiseDisjoint (fun p => (XR p).cells ∪ (YR p).cells)) :
    ((J.disjSum E : Finset (α ⊕ β)) : Set (α ⊕ β)).PairwiseDisjoint fun p =>
      ((Sum.elim XL XR) p).cells ∪ ((Sum.elim YL YR) p).cells := by
  let finish := start + ((H + middle + H : ℕ) : ℤ)
  have hBegin : start ≤ T.left.upper :=
    (T.left_lower.symm ▸ le_add_of_nonneg_right (Int.natCast_nonneg H)).trans T.left.ordered
  have hEnd : T.right.lower ≤ finish := by
    have h := T.right_upper
    exact T.right.ordered.trans (by rw [h]; unfold finish; push_cast; omega)
  have hSpan : start ≤ finish := le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hCross (p : α) (hp : p ∈ J) (q : β) (hq : q ∈ E) :
      Disjoint ((XL p).cells ∪ (YL p).cells) ((XR q).cells ∪ (YR q).cells) := by
    have hParkRight := hBegin.trans (backward_bridge_bounds C hCount YR q (hRight q hq).1 (hRight q hq).2).1
    have hParkLeft := (forward_bridge_bounds C hCount YL p (hLeft p hp).1 (hLeft p hp).2).2.trans hEnd
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ?_, (YL p).disjoint_of_lane_disjoint (YR q) (hParkBetween p hp q hq)⟩
    · exact Finset.disjoint_left.mpr (fun u hx hy =>
        not_lt_of_ge ((hSpan.trans (hLate q hq)).trans (((XR q).mem_cells_iff_interval u).mp hy).1)
          ((((XL p).mem_cells_iff_interval u).mp hx).2.1.trans_le (hEarly p hp)))
    · exact Finset.disjoint_left.mpr (fun u hx hy =>
        not_lt_of_ge (hParkRight.trans (((YR q).mem_cells_iff_interval u).mp hy).1)
          ((((XL p).mem_cells_iff_interval u).mp hx).2.1.trans_le (hEarly p hp)))
    · exact Finset.disjoint_left.mpr (fun u hx hy =>
        not_lt_of_ge ((hLate q hq).trans (((XR q).mem_cells_iff_interval u).mp hy).1)
          ((((YL p).mem_cells_iff_interval u).mp hx).2.1.trans_le hParkLeft))
  rintro (p | p) hp (q | q) hq hne
  · exact hOutsideL (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq)
      (fun h => hne (congrArg Sum.inl h))
  · exact hCross p (Finset.inl_mem_disjSum.mp hp) q (Finset.inr_mem_disjSum.mp hq)
  · exact (hCross q (Finset.inl_mem_disjSum.mp hq) p (Finset.inr_mem_disjSum.mp hp)).symm
  · exact hOutsideR (Finset.inr_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq)
      (fun h => hne (congrArg Sum.inr h))

end ContinuousRectangleTilings.ScheduledMovieRealization
