import Theorems.RectangleTilingsGuardNeighborhood
import Theorems.RectangleTilingsStartingCohortMerge

/-! Sitewise protection between the direct starting stream and a full ordinary cohort. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

/-- The entire same-node ordinary part avoids any direct stream's
expanded guard. This sitewise form remains valid under unions with
far-away ordinary pieces, including primitives crossing old chart seams. -/
theorem FixedApertureBentExit.startingOrdinary_avoids_streamGuard
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (R S : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (hWing : wing ≤ X.native.span)
    (w u : Fin 2 → ℕ) (guard : ℤ)
    (hGuard : (f 1 : ℤ) + w 0 + guard ≤ L 1) :
    let a := openCornerAnchor F s
    let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
    (if s 0 then S.upper 0 + guard ≤ a 0 - (f 0 : ℤ)
      else a 0 + (f 0 : ℤ) + guard ≤ S.lower 0) →
    (if s 1 then a 1 - ((f 1 : ℤ) + w 0) ≤ S.lower 1
      else S.upper 1 ≤ a 1 + (f 1 : ℤ) + w 0) →
    Disjoint (C.remainingG ∪ X.nativePathCore R wing plane) (S.guardNeighborhood guard).finsetCells := by
  intro a C hX hY
  apply Finset.disjoint_left.mpr
  intro x hx hGuardSite
  have hh := ((S.guardNeighborhood guard).mem_finsetCells_iff x).mp hGuardSite
  rcases Finset.mem_union.mp hx with hx | hx
  · have hV : openCornerCoordinate a s x 0 < f 0 := by
      rcases Finset.mem_union.mp hx with h | h
      · exact ((mem_openCornerRect _ _ _ _ _ _ _ _ _).mp h).1.2
      · exact ((mem_openCornerRect _ _ _ _ _ _ _ _ _).mp h).1.2
    have h := hh 0
    change S.lower 0 - guard ≤ x 0 ∧ x 0 < S.upper 0 + guard at h
    cases hs : s 0 <;> simp [openCornerCoordinate, hs] at hV hX <;> omega
  · rw [← X.nativePathBox_cover R wing plane] at hx
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
    have hb := X.startingPathBox_outward R wing plane hWing k
    have hp := ((X.nativePathBox R wing plane k).mem_finsetCells_iff x).mp hk 1
    change (if s 1 then (X.nativePathBox R wing plane k).upper 1 ≤ a 1 - (L 1 : ℤ)
      else a 1 + (L 1 : ℤ) ≤ (X.nativePathBox R wing plane k).lower 1) at hb
    have h := hh 1
    change S.lower 1 - guard ≤ x 1 ∧ x 1 < S.upper 1 + guard at h
    cases hs : s 1 <;> simp [hs] at hb hY <;> omega

end ContinuousRectangleTilings
