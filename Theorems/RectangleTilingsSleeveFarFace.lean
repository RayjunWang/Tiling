import Theorems.RectangleTilingsRestoredNativeLanding
import Theorems.RectangleTilingsNativeFarDepth

/-! Restoring interior sleeves leaves all far-face depths unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.farFaceCells_of_preserved_union
    {fat : ℤ} {U extra : Finset (Site 3)}
    (A : ExteriorFatChart fat U) (B : ExteriorFatChart fat (U ∪ extra))
    (hFat : 0 < fat) (R : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool)
    (hKeep : ∀ v : Fin A.count, ∃ w, B.cell w = A.cell v)
    (hInside : ∀ x ∈ extra, if reflected then R.lower i < x i else x i + 1 < R.upper i)
    (v : Fin B.count)
    (hFace : if reflected then (B.cell v).lower i = R.lower i else (B.cell v).upper i = R.upper i) :
    ∃ u : Fin A.count, B.cell v = A.cell u := by
  let x := Function.update (B.cell v).lower i
    (if reflected then (B.cell v).lower i else (B.cell v).upper i - 1)
  have hx : x ∈ (B.cell v).cells := by
    intro j
    have hw := B.width v j
    by_cases hj : j = i
    · subst j
      cases reflected <;> simp [x] <;> omega
    · simp only [x, Function.update_of_ne hj, le_refl, true_and]
      omega
  have hxU : x ∈ U := by
    have hu := Finset.mem_union.mp (B.cell_subset v (((B.cell v).mem_finsetCells_iff x).mpr hx))
    apply hu.resolve_right
    intro he
    have h := hInside x he
    cases reflected <;> simp [x] at h hFace <;> omega
  obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp (A.cover.symm ▸ hxU)
  obtain ⟨w, hw⟩ := hKeep u
  have hW : x ∈ (B.cell w).cells := by rw [hw]; exact ((A.cell u).mem_finsetCells_iff x).mp hu
  by_cases hv : v = w
  · exact ⟨u, hv.symm ▸ hw⟩
  · exact False.elim (Set.disjoint_left.mp (B.disjoint hv) hx hW)

theorem nativeExitArm_cells_strictly_before_farFace
    {I : Type} [Fintype I] (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (lo hi : Site 3) (axis : I → Fin 3) (core : I → HalfOpenLatticeBox 3)
    (hAxis : ∀ t, axis t ≠ 2) (hFar : (f 2 : ℤ) < hi 2) :
    let R := openCornerBox a s lo hi
    let sleeve (t : I) := (nativeExitArm a s f L (axis t)).finsetCells \ (core t).finsetCells
    ∀ x ∈ Finset.univ.biUnion sleeve,
      if s 2 then R.lower 2 < x 2 else x 2 + 1 < R.upper 2 := by
  intro R sleeve x hx
  obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
  have h := (Finset.mem_sdiff.mp ht).1
  rw [nativeExitArm, mem_openCornerBox] at h
  have hs := (h 2).2
  simp only [if_neg (hAxis t).symm] at hs
  cases he : s 2 <;> simp [R, openCornerBox, openCornerCoordinate, he] at hs ⊢ <;> omega

end ContinuousRectangleTilings
