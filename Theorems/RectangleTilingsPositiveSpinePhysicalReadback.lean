import Theorems.RectangleTilingsPositiveSpineUnaryParking
import Theorems.RectangleTilingsSelectedSpineForeignClearance

/-! Restore the positive space inside grouped held rooms and retain the
actual clearance of each member of the selected phase spine. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem PositivePhaseSpine.restore_physical {ν : Type} [Fintype ν] {P : Finset (Box 3)}
    {A : HalfOpenLatticeBox 3} {lo hi : ℤ} {M fine : ℕ} {phase : Site 3}
    {grouped physical outside : Finset (Site 3)} {W : ν → HalfOpenLatticeBox 3}
    (H : PositivePhaseSpine P A lo hi M fine phase grouped outside W)
    (hSub : physical ⊆ grouped) (hAway : Disjoint outside grouped)
    (hPatch : FiniteRegionTiling P (grouped \ physical)) :
    PositivePhaseSpine P A lo hi M fine phase physical outside W := by
  let U := phaseCapCells A 0 lo hi ∪ Finset.univ.biUnion (fun i => (W i).finsetCells)
  have ho : (U \ grouped) \ outside = U \ (outside ∪ grouped) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hi : (U \ physical) \ outside = U \ (outside ∪ physical) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hTile : FiniteRegionTiling P ((U \ physical) \ outside) := by
    rw [hi]
    exact FiniteRegionTiling.restore_relative_region H.physicalInWrapper hSub hAway
      (ho ▸ H.positive) hPatch
  exact ⟨H.normal, H.fineCuts, hSub.trans H.physicalInWrapper, hSub.trans H.physicalInAmbient,
    hTile, H.slice⟩

theorem PrivateWrapper.SelectedPlacement.wholeNativeSpine_separated_foreign
    {κ σ ι υ : Type} [Fintype κ] {mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2}
    {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
    {start : κ → ℤ} {height : κ → ℕ} {B : HalfOpenLatticeBox 2}
    {lo hi phase : ℤ} {N K width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J T R normal own start height B lo hi phase
      N K mesh width mesh gap margin length q y level spineY)
    (left right : ℤ) (hLeft : PrivateWrapper.leftEdge B margin ≤ left)
    (hRight : right ≤ PrivateWrapper.rightEdge B margin)
    (native : υ → HalfOpenLatticeBox 3) (relay : σ → Fin 4 → HalfOpenLatticeBox 3)
    (r : ι) (hr : r ∈ J) (hOther : ∀ i, r ≠ own i) (g : ℤ) (hg : g ≤ (gap : ℤ))
    (hNative : ∀ i, (native i).SeparatedBy (R r) g)
    (hRelay : ∀ i v, (relay i v).SeparatedBy (R r) g) :
    let spine := PrivateWrapper.cell mesh T q y start height level length left right spineY
    ∀ v, (wholeNativeSpineCell spine native relay lo hi v).SeparatedBy (R r) g := by
  intro spine v
  rcases v with v | (i | ⟨i, v⟩)
  · exact (S.cells_separated_from_foreign left right hLeft hRight r hr hOther v).weaken_gap hg
  · change (phaseNormalClip (native i) 0 lo hi).SeparatedBy (R r) g
    apply (hNative i).mono_endpoints
    intro j
    by_cases hj : j = 0
    · subst j
      simpa only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro (le_max_right lo ((native i).lower 0)) (min_le_right hi ((native i).upper 0))
    · simp only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, le_refl, and_self]
  · exact hRelay i v

end ContinuousRectangleTilings

