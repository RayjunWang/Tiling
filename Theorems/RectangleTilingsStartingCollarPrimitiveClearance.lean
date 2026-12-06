import Theorems.RectangleTilingsStartingCollarStage
import Theorems.RectangleTilingsStartingCollarNativeClearance

/-! Protection of a literal ordinary upper primitive against its own starting column. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

/-- A product box contained in the union of two half-spaces oriented
by the same signs is contained wholly in one of the half-spaces.
The statement gives the actual end inequality, including reflections. -/
theorem HalfOpenLatticeBox.spans_directedHalfspace {d : ℕ}
    (B : HalfOpenLatticeBox d) (a : Site d) (s : Fin d → Bool)
    (i j : Fin d) (p q : ℤ) (hBox : ∀ k, B.lower k < B.upper k)
    (hSite : ∀ x ∈ B.cells,
      p ≤ (if s i then a i - 1 - x i else x i - a i) ∨
      q ≤ (if s j then a j - 1 - x j else x j - a j)) :
    (if s i then B.upper i ≤ a i - p else a i + p ≤ B.lower i) ∨
      (if s j then B.upper j ≤ a j - q else a j + q ≤ B.lower j) := by
  classical
  by_contra! h
  let edge (k : Fin d) := if s k then B.upper k - 1 else B.lower k
  have hEdge (k : Fin d) : B.lower k ≤ edge k ∧ edge k < B.upper k := by
    have hp := hBox k
    cases hs : s k <;> simp [edge, hs] <;> omega
  have hp := hSite edge hEdge
  rcases h with ⟨hi, hj⟩
  rcases hp with hvi | hvj
  · cases hs : s i <;> simp [edge, hs] at hi hvi <;> omega
  · cases hs : s j <;> simp [edge, hs] at hj hvj <;> omega

/-- The exact remaining G slabs and all seven literal continuation
boxes have ordinary primitive outputs clear of the actual parked F.
The primitive is allowed to cross the old G/continuation seam. -/
theorem FixedApertureBentExit.startingOrdinaryPrimitive_clear
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (R B : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (hWing : wing ≤ X.native.span)
    (w u : Fin 2 → ℕ) (clearance : ℤ)
    (hY : f 1 + w 0 ≤ L 1) (hW : ∀ k, clearance ≤ (w k : ℤ)) (hPos : ∀ j, B.lower j < B.upper j) :
    let C : StartingColumnCollar := ⟨openCornerAnchor F s, s, f, L, w, u⟩
    B.finsetCells ⊆ C.remainingG ∪ X.nativePathCore R wing plane →
    B.SeparatedBy C.original.footprint clearance := by
  intro C hSub
  let a := openCornerAnchor F s
  have hSites (x : Site 3) (hx : x ∈ B.cells) :
      (f 1 : ℤ) + clearance ≤ openCornerCoordinate a s x 1 ∨
        (f 2 : ℤ) + clearance ≤ openCornerCoordinate a s x 2 := by
    have hu := hSub ((B.mem_finsetCells_iff x).mpr hx)
    rcases Finset.mem_union.mp hu with hG | hPath
    · change x ∈ (C.far 0).finsetCells ∪ (C.far 1).finsetCells at hG
      rcases Finset.mem_union.mp hG with h | h
      · have hh := hW 0
        change (f 1 : ℤ) + clearance ≤ openCornerCoordinate (openCornerAnchor F s) s x 1 ∨ _
        simp [C, StartingColumnCollar.far, mem_openCornerRect, Nat.cast_add] at h
        exact Or.inl (by omega)
      · have hh := hW 1
        change _ ∨ (f 2 : ℤ) + clearance ≤ openCornerCoordinate (openCornerAnchor F s) s x 2
        simp [C, StartingColumnCollar.far, mem_openCornerRect, Nat.cast_add] at h
        exact Or.inr (by omega)
    · rw [← X.nativePathBox_cover R wing plane] at hPath
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hPath
      have h := ((X.nativePathBox R wing plane k).mem_finsetCells_iff x).mp hk 1
      have hb := X.startingPathBox_outward R wing plane hWing k
      change (if s 1 then (X.nativePathBox R wing plane k).upper 1 ≤ a 1 - (L 1 : ℤ)
        else a 1 + (L 1 : ℤ) ≤ (X.nativePathBox R wing plane k).lower 1) at hb
      have hi := Int.ofNat_le.mpr hY
      have hw := hW 0
      apply Or.inl
      cases hs : s 1 <;> simp [openCornerCoordinate, hs] at hb ⊢ <;> omega
  have hB := B.spans_directedHalfspace a s 1 2
    ((f 1 : ℤ) + clearance) ((f 2 : ℤ) + clearance) hPos hSites
  rcases hB with h | h
  · refine ⟨1, ?_⟩
    cases hs : s 1 <;>
      simp [C, a, StartingColumnCollar.original, openCornerArenas, openCornerRect, openCornerBox, hs] at h ⊢ <;> omega
  · refine ⟨2, ?_⟩
    cases hs : s 2 <;>
      simp [C, a, StartingColumnCollar.original, openCornerArenas, openCornerRect, openCornerBox, hs] at h ⊢ <;> omega

end ContinuousRectangleTilings
