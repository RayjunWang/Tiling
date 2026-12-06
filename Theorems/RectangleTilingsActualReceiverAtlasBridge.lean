import Theorems.RectangleTilingsNativeOwnerReceiverAtlas
import Theorems.RectangleTilingsWideEventAtlasFatness

/-! Late atlas clearance is paid by the actual raw physical spacing. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings.NativeOwnerReceiver

/-- The original fixed-aperture selection keeps its fine scale.
After the late atlas fatness is known, the literal physical wall
margins of the raw rectangle upgrade the same selected guard and
receiver cuts to that late fatness. -/
theorem atlas_from_physical_wallMargins
    {Q : Finset (Box 3)} {M a K gap height T mesh outerDepth : ℕ}
    {anchor : Site 3} {side : Fin 3 → Bool} {guard : HalfOpenLatticeBox 3}
    (N : NativeOwnerReceiver Q M a K gap height T mesh outerDepth anchor side guard)
    (B raw : HalfOpenLatticeBox 3) (early late : ℕ) (growth : ℤ)
    (hEarly : 0 < early) (hLate : 0 < late) (hRaw : raw.IsNestedIn guard) (hGuard : guard.IsNestedIn B)
    (hEarlyCut : ∀ j, IsCoarseAtlasCut B 0 mesh early j (guard.lower j) ∧
      IsCoarseAtlasCut B 0 mesh early j (guard.upper j))
    (hEarlyAway : ∀ j, if side j then B.lower j + (early : ℤ) ≤ guard.lower j
      else guard.upper j + (early : ℤ) ≤ B.upper j)
    (hCopy : ∀ j, (if side j then guard.upper j = B.upper j else guard.lower j = B.lower j) →
      openCornerAmbientLo anchor side guard j = 0)
    (hGrowth : ∀ j, raw.lower j - guard.lower j ≤ growth ∧ guard.upper j - raw.upper j ≤ growth)
    (hWall : ∀ j, (raw.lower j = B.lower j ∨ growth + (late : ℤ) ≤ raw.lower j - B.lower j) ∧
      (raw.upper j = B.upper j ∨ growth + (late : ℤ) ≤ B.upper j - raw.upper j))
    (hTang : ∀ j ≠ (2 : Fin 3), (late : ℤ) ≤ N.hi j)
    (hNormal : if side 2 then (late : ℤ) ≤ N.cut - N.box.lower 2 else (late : ℤ) ≤ N.box.upper 2 - N.cut) :
    (∀ j, if side j then B.lower j + (late : ℤ) ≤ guard.lower j
      else guard.upper j + (late : ℤ) ≤ B.upper j) ∧
    N.box.IsNestedIn B ∧
    (∀ j, N.box.lower j < N.box.upper j) ∧
    (∀ j, IsCoarseAtlasCut B 0 mesh late j (N.box.lower j) ∧ IsCoarseAtlasCut B 0 mesh late j (N.box.upper j)) ∧
    ProjectedRodExterior.NonspanningTwo B N.box := by
  have hP : (0 : ℤ) < late := Int.ofNat_lt.mpr hLate
  have hEarly' : (0 : ℤ) < early := Int.ofNat_lt.mpr hEarly
  have hAway (j : Fin 3) : if side j then B.lower j + (late : ℤ) ≤ guard.lower j
      else guard.upper j + (late : ℤ) ≤ B.upper j := by
    have ha := hEarlyAway j
    have hr := hRaw j
    have hg := hGrowth j
    have hw := hWall j
    cases hs : side j
    · simp only [hs, Bool.false_eq_true, if_false] at ha ⊢
      rcases hw.2 with h | h <;> omega
    · simp only [hs, if_true] at ha ⊢
      rcases hw.1 with h | h <;> omega
  have hWidth (j : Fin 3) : (late : ℤ) ≤ N.box.upper j - N.box.lower j := by
    by_cases h : j = 2
    · subst j
      have hh := N.cut_inside
      change N.box.lower 2 < N.cut ∧ N.cut < N.box.upper 2 at hh
      cases hs : side 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hNormal <;> omega
    · rw [show N.box.upper j - N.box.lower j = N.hi j - N.lo j from openCornerBox_width anchor side N.lo N.hi j]
      have hh := hTang j h
      have hl := N.lo_nonpos j
      omega
  have hGwidth (j : Fin 3) : (late : ℤ) ≤ guard.upper j - guard.lower j := by
    have hw := hWidth j
    have h := N.nested j
    change guard.lower j ≤ N.box.lower j ∧ N.box.lower j ≤ N.box.upper j ∧ N.box.upper j ≤ guard.upper j at h
    omega
  have hCuts := coarseAtlasCuts_strengthen_of_raw_growth B raw guard 0 mesh early late growth
    hLate hRaw hGuard hGwidth hGrowth hWall hEarlyCut
  obtain ⟨hRB, hWidths, hRCuts, _⟩ := N.atlas_readback B late hLate hGuard hCuts hAway hCopy hTang hNormal
  have hSide (j : Fin 3) : B.lower j < N.box.lower j ∨ N.box.upper j < B.upper j := by
    have ha := hAway j
    have hn := N.nested j
    change guard.lower j ≤ N.box.lower j ∧ N.box.lower j ≤ N.box.upper j ∧ N.box.upper j ≤ guard.upper j at hn
    cases hs : side j
    · simp only [hs, Bool.false_eq_true, if_false] at ha
      exact Or.inr (by omega)
    · simp only [hs, if_true] at ha
      exact Or.inl (by omega)
  exact ⟨hAway, hRB, fun j => by have h := hWidths j; omega, hRCuts,
    ⟨0, 1, by decide, hSide 0, hSide 1⟩⟩

end ContinuousRectangleTilings.NativeOwnerReceiver

