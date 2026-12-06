import Theorems.RectangleTilingsStartingCollarPrimitiveClearance

/-! Cross-separation of ordinary and direct collar exports at the same raw node. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

/-- An ordinary primitive may cross the G seam. It either stays on
the native side of the free-x interval, or stays beyond the last
y endpoint of both direct collar prisms. Either interval separates
it from a direct stream by the requested guard width. -/
theorem FixedApertureBentExit.startingOrdinaryPrimitive_separated_from_directPort
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (R B S : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (hWing : wing ≤ X.native.span)
    (w u : Fin 2 → ℕ) (guard : ℤ)
    (hGuard : (f 1 : ℤ) + w 0 + guard ≤ L 1)
    (hPos : ∀ j, B.lower j < B.upper j) :
    let a := openCornerAnchor F s
    let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
    B.finsetCells ⊆ C.remainingG ∪ X.nativePathCore R wing plane →
    (if s 0 then S.upper 0 + guard ≤ a 0 - (f 0 : ℤ)
      else a 0 + (f 0 : ℤ) + guard ≤ S.lower 0) →
    (if s 1 then a 1 - ((f 1 : ℤ) + w 0) ≤ S.lower 1
      else S.upper 1 ≤ a 1 + (f 1 : ℤ) + w 0) →
    B.SeparatedBy S guard := by
  intro a C hSub hPortX hPortY
  let sig : Fin 3 → Bool := Function.update s 0 (!s 0)
  have hSigX : sig 0 = !s 0 := by simp [sig]
  have hSigY : sig 1 = s 1 := Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0) _ _
  have hSites (x : Site 3) (hx : x ∈ B.cells) :
      -(f 0 : ℤ) ≤ (if sig 0 then a 0 - 1 - x 0 else x 0 - a 0) ∨
        (L 1 : ℤ) ≤ (if sig 1 then a 1 - 1 - x 1 else x 1 - a 1) := by
    have hu := hSub ((B.mem_finsetCells_iff x).mpr hx)
    rcases Finset.mem_union.mp hu with hG | hPath
    · change x ∈ (C.far 0).finsetCells ∪ (C.far 1).finsetCells at hG
      have hX : openCornerCoordinate a s x 0 < (f 0 : ℤ) := by
        rcases Finset.mem_union.mp hG with h | h
        · exact ((mem_openCornerRect _ _ _ _ _ _ _ _ _).mp h).1.2
        · exact ((mem_openCornerRect _ _ _ _ _ _ _ _ _).mp h).1.2
      apply Or.inl
      rw [hSigX]
      cases hs : s 0 <;> simp [openCornerCoordinate, hs] at hX ⊢ <;> omega
    · rw [← X.nativePathBox_cover R wing plane] at hPath
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hPath
      have hb := X.startingPathBox_outward R wing plane hWing k
      have h := ((X.nativePathBox R wing plane k).mem_finsetCells_iff x).mp hk 1
      change (if s 1 then (X.nativePathBox R wing plane k).upper 1 ≤ a 1 - (L 1 : ℤ)
        else a 1 + (L 1 : ℤ) ≤ (X.nativePathBox R wing plane k).lower 1) at hb
      apply Or.inr
      rw [hSigY]
      cases hs : s 1 <;> simp [hs] at hb ⊢ <;> omega
  have hB := B.spans_directedHalfspace a sig 0 1 (-(f 0 : ℤ)) (L 1) hPos hSites
  rcases hB with hx | hy
  · refine ⟨0, ?_⟩
    rw [hSigX] at hx
    cases hs : s 0
    · apply Or.inl
      simp [hs] at hx hPortX
      omega
    · apply Or.inr
      simp [hs] at hx hPortX
      omega
  · refine ⟨1, ?_⟩
    rw [hSigY] at hy
    cases hs : s 1
    · apply Or.inr
      simp [hs] at hy hPortY
      omega
    · apply Or.inl
      simp [hs] at hy hPortY
      omega

end ContinuousRectangleTilings
