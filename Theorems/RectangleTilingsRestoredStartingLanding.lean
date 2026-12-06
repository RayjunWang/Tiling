import Theorems.RectangleTilingsStartingCollarResidual
import Theorems.RectangleTilingsRestoredNativeLanding

/-! Restore the literal G shoulder while keeping the periodic collar reserved. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings

/-- The same actual contact over the G shoulder survives reservation
of a starting wrapper. The shoulder lives strictly on the original
side of the literal x level where the wrapper begins. -/
theorem FixedApertureBentExit.gRoof_mem_startingLandingExterior
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (lo hi : Site 3) (wing : ℕ) (level : ℤ)
    (hL : ∀ j, f j ≤ L j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j)
    (hTurn : (openCornerReach f L 0 : ℤ) ≤ cut)
    (hLevel : if s 2 then level ≤ openCornerAnchor F s 2 - 1 - (f 2 : ℤ)
      else openCornerAnchor F s 2 + (f 2 : ℤ) < level) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    ∀ x, x ∈ (nativeExitArm a s f L 1).cells →
      nativeArmRoofOutward a s f x ∈ cohortCommonExterior A Finset.univ (X.startingLandingBoxes w u A wing level) := by
  intro a A x hx
  rw [X.startingLandingExterior_eq_sdiff]
  have hTurn' : (openCornerReach f L (openCornerTurnAxis 1) : ℤ) ≤ cut := by
    rwa [show openCornerTurnAxis (1 : Fin 3) = 0 by decide]
  have hOld := nativeExitArm_roof_mem_landingExterior banned .startingParked F f L s
    (fun _ : Unit => (1 : Fin 3)) (fun _ => cut) (fun _ => X) lo hi wing level
    (fun _ => (show (1 : Fin 3) ≠ 2 by decide)) hL hLo hHi (fun _ => hTurn') hLevel () x hx
  refine Finset.mem_sdiff.mpr ⟨hOld, ?_⟩
  intro hw
  have hx' := ((nativeExitArm a s f L 1).mem_finsetCells_iff x).mpr hx
  rw [nativeExitArm, mem_openCornerBox] at hx'
  have hu := (hx' 0).2
  simp only [show (0 : Fin 3) ≠ 1 by decide, if_false] at hu
  simp only [StartingColumnCollar.freeWrapper, mem_openCornerRect, nativeArmRoofOutward,
    openCornerCoordinate, Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide)] at hw hu
  exact (not_lt_of_ge hw.1.1) hu

/-- Restore the actual sleeve of the one live G arm from the literal
endpoint grid around the free wrapper. The original marked cells persist. -/
theorem FixedApertureBentExit.exists_restoredStartingLandingChart
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (lo hi : Site 3) (wing fat : ℕ) (level : ℤ)
    (hFat : 0 < fat) (hT : fat ≤ T) (hPad : fat ≤ pad) (hy : fat ≤ f 1)
    (hx : f 0 + fat ≤ L 0)
    (hL : ∀ j, f j ≤ L j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j)
    (hTurn : (openCornerReach f L 0 : ℤ) ≤ cut)
    (hLevel : if s 2 then level ≤ openCornerAnchor F s 2 - 1 - (f 2 : ℤ)
      else openCornerAnchor F s 2 + (f 2 : ℤ) < level) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    let box := X.startingLandingBoxes w u A wing level
    let levels := bentTrackChartLevels A box
    let full (j : Fin 3) := levels j ∪ nativeRawPhysicalLevels a s f L j
    let U := cohortCommonExterior A Finset.univ box
    let arm := nativeExitArm a s f L 1
    let sleeve := arm.finsetCells \ X.native.literalArmCore.finsetCells
    ∀ C : ExteriorFatChart fat U,
      (∀ v, (C.cell v).IsGridCell levels) →
      (∀ j x y, x ∈ full j → y ∈ full j → x < y → (fat : ℤ) ≤ y - x) →
      ∃ D : ExteriorFatChart fat (U ∪ sleeve),
        D.count ≤ C.count + 27 ∧ ∀ v : Fin C.count, ∃ t, D.cell t = C.cell v := by
  classical
  intro a A box levels full U arm sleeve C hGrid hGap
  let core := X.native.literalArmCore
  have hShell : StraightCorridorShell arm core 1 (fat : ℤ) :=
    X.literalArmShell fat (by decide) hT hPad hy hx
  have hOldDis : Disjoint U arm.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro t ht hArm
    change t ∈ cohortCommonExterior A Finset.univ (X.startingLandingBoxes w u A wing level) at ht
    rw [X.startingLandingExterior_eq_sdiff] at ht
    have hPlain := (Finset.mem_sdiff.mp ht).1
    change t ∈ (_ : Set (Site 3)) at hPlain
    rw [nativeLandingChart_remove_exact, nativeBentChart_remove_exact] at hPlain
    apply hPlain.1.2
    apply Or.inl
    change t ∈ OpenCornerExteriorMode.startingParked.nativeObstacle a s f L
    rw [OpenCornerExteriorMode.nativeObstacle_startingParked a s f L hL]
    apply Finset.mem_union_right
    apply Finset.mem_union_left
    change t ∈ (nativeExitArm a s f L 1).finsetCells at hArm
    rw [nativeExitArm, mem_openCornerBox] at hArm
    change t ∈ (openCornerRect a s 0 (f 0) (f 1) ((L 1 : ℤ) + f 1) 0 (f 2)).finsetCells
    rw [mem_openCornerRect]
    have hY := Int.ofNat_le.mpr (hL 1)
    have h0 := hArm 0
    have h1 := hArm 1
    have h2 := hArm 2
    simp [openCornerReach, Nat.cast_add] at h0 h1 h2
    exact ⟨h0, ⟨by omega, h1.2⟩, h2⟩
  have hArm (j : Fin 3) : arm.lower j ∈ full j ∧ arm.upper j ∈ full j := by
    have h := nativeExitArm_endpoints_mem_rawLevels a s f L 1 (by decide) j
    exact ⟨Finset.mem_union_right _ h.1, Finset.mem_union_right _ h.2⟩
  have hCore (j : Fin 3) : core.lower j ∈ full j ∧ core.upper j ∈ full j := by
    by_cases hj : j = 1
    · subst j
      rw [hShell.lower_end, hShell.upper_end]
      exact hArm 1
    · let B := X.native.outerLink
      have hEq : core.lower j = B.lower j ∧ core.upper j = B.upper j := by
        cases hs : s j <;> simp [core, B, StackedPhysicalExit.literalArmCore, StackedPhysicalExit.outerLink,
          openCornerGridExitLink, openCornerBox, Nat.cast_mul, hj, hs]
      rw [hEq.1, hEq.2]
      let slot : StartingLandingIndex := Sum.inr (Sum.inl (Sum.inr ((), 0)))
      have he : box slot = B := rfl
      have hEnd (p : ℤ) (hp : p ∈ ({B.lower j, B.upper j} : Finset ℤ)) : p ∈ full j := by
        apply Finset.mem_union_left
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        exact Finset.mem_biUnion.mpr ⟨slot, Finset.mem_univ _, he.symm ▸ hp⟩
      exact ⟨hEnd _ (Finset.mem_insert_self _ _), hEnd _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  obtain ⟨D, hD, hKeep⟩ := C.attach_corridorSleeves hFat (fun _ : Unit => arm) (fun _ => core) (fun _ => 1)
    (fun _ => hShell) (fun _ => hOldDis) (by simp [Pairwise]) full
    (fun v j => ⟨Finset.mem_union_left _ (hGrid v j).1, Finset.mem_union_left _ (hGrid v j).2.1⟩)
    (fun _ => hArm) (fun _ => hCore) hGap (fun _ => by
      obtain ⟨t, ht, hStep⟩ := nativeExitArm_roofSample (by decide : (1 : Fin 3) ≠ 2)
        (Int.natCast_pos.mpr hFat) hShell
      exact ⟨t, ht, nativeArmRoofOutward a s f t,
        X.gRoof_mem_startingLandingExterior w u lo hi wing level hL hLo hHi hTurn hLevel t ht.1, hStep⟩)
  have he : (Finset.univ.biUnion fun _ : Unit => arm.finsetCells \ core.finsetCells) = sleeve := by
    ext t
    simp [sleeve, core]
  rw [← he]
  exact ⟨D, by simpa using hD, hKeep⟩

end ContinuousRectangleTilings
