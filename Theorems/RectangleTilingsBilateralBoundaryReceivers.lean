import Theorems.RectangleTilingsBilateralReceiverRefinement
import Theorems.RectangleTilingsBoundaryReceiverTemplates

/-! Allocate actual simultaneous lower and upper cap prefixes, preserving interior native marks. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

def bilateralReceiverInner (host : HalfOpenLatticeBox 3) (wing : ℕ) : HalfOpenLatticeBox 3 :=
  ⟨fun j => if j = 0 then host.lower j else host.lower j + wing,
    fun j => if j = 0 then host.upper j else host.upper j - wing⟩

theorem bilateralReceiverPrefix_eq_boundaryTemplate (host : HalfOpenLatticeBox 3)
    (reflected : Bool) (oldHeight buffer wing depth : ℕ) :
    bilateralReceiverPrefix host (bilateralReceiverInner host wing) reflected depth =
      lateCapReceiverPrefix host (boundaryBufferedReceiver host 0 reflected oldHeight buffer wing) 0 reflected depth := by
  apply HalfOpenLatticeBox.ext <;> funext j
  all_goals
    by_cases hj : j = 0
    · subst j
      simp [bilateralReceiverPrefix, lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab]
    · have hh := boundaryBufferedReceiver_tangent host 0 reflected oldHeight buffer wing j hj
      simp only [bilateralReceiverPrefix, lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab,
        Function.update_of_ne hj, bilateralReceiverInner, if_neg hj]
      first | exact hh.1.symm | exact hh.2.symm

theorem ExteriorFatChart.allocate_bilateral_boundaryReceivers
    {coarse fat : ℕ} {region : Finset (Site 3)} (A : ExteriorFatChart coarse region)
    (hFat : 0 < fat) (hCoarse : 28 * (28 * fat + 1) < coarse)
    (ambient : HalfOpenLatticeBox 3) (hInside : region ⊆ ambient.finsetCells)
    (depth : ℕ) (hDepth : 0 < depth) (hRoom : 2 * depth + (28 * fat + 1) ≤ coarse) :
    let lowerHosts := boundaryHostCells A ambient 0 false
    let upperHosts := boundaryHostCells A ambient 0 true
    let inner := fun v => bilateralReceiverInner (A.cell v) (28 * fat + 1)
    let lowerDepth := fun v => if v ∈ lowerHosts then depth else 0
    let upperDepth := fun v => if v ∈ upperHosts then depth else 0
    let low := fun v => bilateralReceiverPrefix (A.cell v) (inner v) false (lowerDepth v)
    let high := fun v => bilateralReceiverPrefix (A.cell v) (inner v) true (upperDepth v)
    let holes := fun v => (low v).finsetCells ∪ (high v).finsetCells
    ∃ C : ExteriorFatChart fat (region \ Finset.univ.biUnion holes),
      C.count ≤ 28 * A.count ∧
      (∀ v, v ∉ lowerHosts → v ∉ upperHosts → ∃ w, C.cell w = A.cell v) ∧
      ∀ v, v ∈ lowerHosts ∪ upperHosts → ∃ w,
        C.cell w = bilateralReceiverMiddle (A.cell v) (inner v) (lowerDepth v) (upperDepth v) := by
  classical
  intro lowerHosts upperHosts inner lowerDepth upperDepth low high holes
  let mid := 28 * fat + 1
  have hMid : (0 : ℤ) < mid := by dsimp [mid]; omega
  have hMidCoarse : 3 * mid ≤ coarse := by dsimp [mid]; omega
  have hCoarsePos : (0 : ℤ) < coarse := by exact_mod_cast (by omega : 0 < coarse)
  have hNest (v) : (inner v).IsNestedIn (A.cell v) := by
    intro j
    have hm := Int.ofNat_le.mpr hMidCoarse
    push_cast at hm
    by_cases hj : j = 0
    · subst j
      have hw := A.width v 0
      simp only [inner, bilateralReceiverInner, if_true]
      exact ⟨by omega, by omega, by omega⟩
    · have hw := A.width v j
      simp only [inner, bilateralReceiverInner, if_neg hj]
      exact ⟨by omega, by omega, by omega⟩
  have hNormal (v) : (inner v).lower 0 = (A.cell v).lower 0 ∧ (inner v).upper 0 = (A.cell v).upper 0 := by
    simp [inner, bilateralReceiverInner]
  have hInner (v) (j) : (mid : ℤ) ≤ (inner v).upper j - (inner v).lower j := by
    have hm := Int.ofNat_le.mpr hMidCoarse
    push_cast at hm
    by_cases hj : j = 0
    · subst j
      have hw := A.width v 0
      simp only [inner, bilateralReceiverInner, if_true]
      omega
    · have hw := A.width v j
      simp only [inner, bilateralReceiverInner, if_neg hj]
      omega
  have hLower (v) (j : Fin 3) (hj : j ≠ 0) : (mid : ℤ) ≤ (inner v).lower j - (A.cell v).lower j := by
    simp only [inner, bilateralReceiverInner, if_neg hj]
    change (mid : ℤ) ≤ (A.cell v).lower j + mid - (A.cell v).lower j
    omega
  have hUpper (v) (j : Fin 3) (hj : j ≠ 0) : (mid : ℤ) ≤ (A.cell v).upper j - (inner v).upper j := by
    simp only [inner, bilateralReceiverInner, if_neg hj]
    change (mid : ℤ) ≤ (A.cell v).upper j - ((A.cell v).upper j - mid)
    omega
  have hLowerDepth (v) : lowerDepth v ≤ depth := by dsimp [lowerDepth]; split_ifs <;> omega
  have hUpperDepth (v) : upperDepth v ≤ depth := by dsimp [upperDepth]; split_ifs <;> omega
  have hMiddle (v) : (mid : ℤ) ≤ (A.cell v).upper 0 - (upperDepth v : ℤ) -
      ((A.cell v).lower 0 + lowerDepth v) := by
    have hw := A.width v 0
    have hl := Int.ofNat_le.mpr (hLowerDepth v)
    have hu := Int.ofNat_le.mpr (hUpperDepth v)
    have hr := Int.ofNat_le.mpr hRoom
    push_cast at hr
    change _ ≤ _ - _ - _
    dsimp [mid] at *
    omega
  have hClosedLower (v) (hv : 0 < lowerDepth v) : A.closedFace v 0 false := by
    have hm : v ∈ lowerHosts := by
      by_contra hn
      simp only [lowerDepth, if_neg hn] at hv
      omega
    exact A.closedFace_of_ambient hCoarsePos ambient hInside v 0 false
      ((mem_boundaryHostCells A ambient 0 false v).mp hm)
  have hClosedUpper (v) (hv : 0 < upperDepth v) : A.closedFace v 0 true := by
    have hm : v ∈ upperHosts := by
      by_contra hn
      simp only [upperDepth, if_neg hn] at hv
      omega
    exact A.closedFace_of_ambient hCoarsePos ambient hInside v 0 true
      ((mem_boundaryHostCells A ambient 0 true v).mp hm)
  obtain ⟨C, hC, hPreserve, hMiddleCell⟩ := A.refine_bilateralReceivers_preserving hFat hCoarse
    inner lowerDepth upperDepth hNest hNormal hInner hLower hUpper hMiddle hClosedLower hClosedUpper
  refine ⟨C, hC, ?_, ?_⟩
  · intro v hl hu
    exact hPreserve v (by simp only [lowerDepth, if_neg hl]) (by simp only [upperDepth, if_neg hu])
  · intro v hv
    apply hMiddleCell v
    rcases Finset.mem_union.mp hv with hl | hu
    · exact Or.inl (by simpa only [lowerDepth, if_pos hl] using hDepth)
    · exact Or.inr (by simpa only [upperDepth, if_pos hu] using hDepth)

end ContinuousRectangleTilings
