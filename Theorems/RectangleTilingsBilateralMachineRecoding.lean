import Theorems.RectangleTilingsExactGuardedArrayMachine
import Theorems.RectangleTilingsRecodingLiteralResidual

/-! The original two faces may project onto the same lateral coordinates.
Allocate their recoded targets jointly, keeping each original normal. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open scoped Classical

theorem clip_footprint_transverse_le {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ}
    {forward : Bool} {U : Finset (Site 4)}
    (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count)
    (j : Fin 3) (hj : j ≠ (S.asPeriodicMovieClip p).normal) :
    (S.asPeriodicMovieClip p).footprint.upper j - (S.asPeriodicMovieClip p).footprint.lower j ≤ (upper : ℤ) := by
  have hne : movie.succAbove j ≠ S.normal p := fun he =>
    hj (Fin.succAbove_right_injective (he.trans (S.clipNormal_eq p).symm))
  exact (S.transverse p (movie.succAbove j) hne).2

variable {M : ℕ+} {movie : Fin 4} {lf rf : ℤ} {leftWidth leftCount rightWidth rightCount : ℕ}
  {F G : Finset (Site 4)}

theorem exists_bilateral_recodingLayouts
    (S : LiteralMoviePorts M movie lf leftWidth leftCount true F)
    (T : LiteralMoviePorts M movie rf rightWidth rightCount false G)
    (W V : EventInterval) (base : HalfOpenLatticeBox 3) {ι : Type}
    (I : Finset ι) (obstacle : ι → HalfOpenLatticeBox 3)
    (obstacleBound minimum central gap margin : ℕ)
    (hS : ∀ p, (S.footprint p).IsNestedIn base)
    (hT : ∀ p, (T.footprint p).IsNestedIn base)
    (hObstacle : ∀ t ∈ I, ∃ n : Fin 3, ∀ j ≠ n,
      (obstacle t).upper j - (obstacle t).lower j ≤ (obstacleBound : ℤ))
    (hLeftRoom : ∀ j,
      (((I.card + rightCount + leftCount + leftCount + 1) *
        (leftWidth + (M : ℕ) + max (max obstacleBound rightWidth) leftWidth + 2 * gap) + 2 * margin : ℕ) : ℤ) ≤
        base.upper j - base.lower j)
    (hRightRoom : ∀ j,
      (((I.card + leftCount + leftCount + rightCount + rightCount + 1) *
        (rightWidth + (M : ℕ) + max (max obstacleBound leftWidth) rightWidth + 2 * gap) + 2 * margin : ℕ) : ℤ) ≤
        base.upper j - base.lower j)
    (hW : 2 * (minimum + (M : ℕ)) + central ≤ W.width)
    (hV : 2 * (minimum + (M : ℕ)) + central ≤ V.width) :
    let J := I.disjSum (Finset.univ : Finset (Fin T.count))
    let leftOb := Sum.elim obstacle T.footprint
    ∃ L : RecodingLayout S W base J leftOb minimum central gap margin,
      let K := (I.disjSum (Finset.univ : Finset (Fin S.count))).disjSum Finset.univ
      let rightOb := Sum.elim (Sum.elim obstacle S.footprint) (fun p => (L.outputClip p).footprint)
      ∃ R : RecodingLayout T V base K rightOb minimum central gap margin,
        (∀ p q, (L.outputClip p).footprint.SeparatedBy (R.outputClip q).footprint (gap : ℤ)) ∧
        (∀ p q, (L.outputClip p).footprint.SeparatedBy (T.footprint q) (gap : ℤ)) ∧
        (∀ p q, (R.outputClip p).footprint.SeparatedBy (S.footprint q) (gap : ℤ)) := by
  intro J leftOb
  have hJ : J.card ≤ I.card + rightCount := by
    simp only [J, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
    exact Nat.add_le_add_left T.count_le _
  have leftSize (t : ι ⊕ Fin T.count) (ht : t ∈ J) :
      ∃ n : Fin 3, ∀ j ≠ n,
        (leftOb t).upper j - (leftOb t).lower j ≤ ((max obstacleBound rightWidth : ℕ) : ℤ) := by
    cases t with
    | inl t =>
      obtain ⟨n, h⟩ := hObstacle t (Finset.inl_mem_disjSum.mp ht)
      exact ⟨n, fun j hj => (h j hj).trans (Int.ofNat_le.mpr (le_max_left _ _))⟩
    | inr t =>
      exact ⟨(T.asPeriodicMovieClip t).normal, fun j hj =>
        (clip_footprint_transverse_le T t j hj).trans (Int.ofNat_le.mpr (le_max_right _ _))⟩
  have hL (j : Fin 3) :
      ((((J.card + leftCount + leftCount + 1) *
        (leftWidth + (M : ℕ) + max (max obstacleBound rightWidth) leftWidth + 2 * gap) + 2 * margin : ℕ)) : ℤ) ≤
        base.upper j - base.lower j :=
    (Int.ofNat_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hJ _) _) _)) _)).trans (hLeftRoom j)
  obtain ⟨L⟩ := S.exists_recodingLayout W base J leftOb (max obstacleBound rightWidth)
    minimum central gap margin hS leftSize hL hW
  refine ⟨L, ?_⟩
  let K := (I.disjSum (Finset.univ : Finset (Fin S.count))).disjSum (Finset.univ : Finset (Fin S.count))
  let rightOb := Sum.elim (Sum.elim obstacle S.footprint) (fun p => (L.outputClip p).footprint)
  have hK : K.card ≤ I.card + leftCount + leftCount := by
    simp only [K, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
    exact Nat.add_le_add (Nat.add_le_add_left S.count_le _) S.count_le
  have rightSize (t : (ι ⊕ Fin S.count) ⊕ Fin S.count) (ht : t ∈ K) :
      ∃ n : Fin 3, ∀ j ≠ n,
        (rightOb t).upper j - (rightOb t).lower j ≤ ((max obstacleBound leftWidth : ℕ) : ℤ) := by
    rcases t with (t | t) | t
    · obtain ⟨n, h⟩ := hObstacle t (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp ht))
      exact ⟨n, fun j hj => (h j hj).trans (Int.ofNat_le.mpr (le_max_left _ _))⟩
    · exact ⟨(S.asPeriodicMovieClip t).normal, fun j hj =>
        (clip_footprint_transverse_le S t j hj).trans (Int.ofNat_le.mpr (le_max_right _ _))⟩
    · refine ⟨(S.asPeriodicMovieClip t).normal, fun j hj => ?_⟩
      have hh := clip_footprint_transverse_le S t j hj
      change (L.outputClip t).footprint.upper j - (L.outputClip t).footprint.lower j ≤ _
      change L.shift t j + (S.asPeriodicMovieClip t).footprint.upper j -
        (L.shift t j + (S.asPeriodicMovieClip t).footprint.lower j) ≤ _
      rw [add_sub_add_left_eq_sub]
      exact hh.trans (Int.ofNat_le.mpr (le_max_right _ _))
  have hR (j : Fin 3) :
      ((((K.card + rightCount + rightCount + 1) *
        (rightWidth + (M : ℕ) + max (max obstacleBound leftWidth) rightWidth + 2 * gap) + 2 * margin : ℕ)) : ℤ) ≤
        base.upper j - base.lower j :=
    (Int.ofNat_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hK _) _) _)) _)).trans (hRightRoom j)
  obtain ⟨R⟩ := T.exists_recodingLayout V base K rightOb (max obstacleBound leftWidth)
    minimum central gap margin hT rightSize hR hV
  refine ⟨R, ?_, ?_, ?_⟩
  · intro p q
    obtain ⟨j, h⟩ := R.output_clear_obstacles q (Sum.inr p) (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))
    exact ⟨j, h.symm⟩
  · intro p q
    exact L.output_clear_obstacles p (Sum.inr q) (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))
  · intro p q
    exact R.output_clear_obstacles p (Sum.inl (.inr q))
      (Finset.inl_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)))

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

