import Theorems.RectangleTilingsUniformProjectedPhaseSpine
import Theorems.RectangleTilingsProjectedPhasePaletteFamily
import Theorems.RectangleTilingsProjectedPhaseInputMonotonicity

/-! Select common early and late thresholds for all three native-first
projected palettes of a four-dimensional movie. Every returned solver is
the actual positive projected construction. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

def ProjectedPhaseSpineAt (Q : Finset (Box 3)) (M fine minimum capMinimum : ℕ)
    (physicalBound rodBound capDepth nativeCount foreignCount earlyGap : ℕ) (guard width height : ℤ) : Prop :=
  ∀ {κ ι : Type} [Fintype κ] (A : HalfOpenLatticeBox 3)
    (raw : κ → HalfOpenLatticeBox 3) (J I : Finset ι) (foreign : ι → HalfOpenLatticeBox 3)
    (normal helper : ι → Fin 3) (lo hi : ℤ) (grid : Site 3),
  Fintype.card κ ≤ nativeCount → J.card ≤ foreignCount →
  (∀ b : Bool, phaseCapSideDepth A lo hi b = 0 ∨ capMinimum ≤ phaseCapSideDepth A lo hi b) →
  lo - A.lower 0 ≤ (capDepth : ℤ) → A.upper 0 - hi ≤ (capDepth : ℤ) →
  ProjectedPhaseInputs A raw J I foreign normal helper lo hi grid M fine minimum physicalBound rodBound earlyGap guard width height →
  finiteRegionCharge Q (A.finsetCells \ Finset.univ.biUnion (fun i => (raw i).finsetCells)) = 0 →
  Nonempty (ActualPositivePhaseSpine Q A lo hi M fine grid (Finset.univ.biUnion (fun i => (raw i).finsetCells))
    (I.biUnion (fun r => (foreign r).finsetCells)) J foreign (8 * (nativeCount + 8) + 1 + nativeCount + 32) earlyGap)

theorem TwoAxisCondition.exists_uniformPhaseSpines_four {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum fineMinimum : ℕ, 0 < capMinimum ∧ 0 < fineMinimum ∧
    ∀ (fine : ℕ+) (physicalBound rodBound capDepth nativeCount foreignCount earlyGap : ℕ),
      fineMinimum ≤ (fine : ℕ) → (M : ℕ) ∣ (fine : ℕ) →
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
      ∀ axis : Fin 3, ProjectedPhaseSpineAt (ContinuousRectangleTilings.phaseNativePalette P movie axis) M fine minimum capMinimum
        physicalBound rodBound capDepth nativeCount foreignCount earlyGap guard width height := by
  have each (axis : Fin 3) := (hP.phaseNativePalette movie axis).exists_uniformProjectedPhaseSpine_three
  choose d hd start using each
  obtain ⟨D, hD, hDbound⟩ := exists_commonPositiveFinThreeThreshold d hd
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  have atM (axis : Fin 3) := start axis M (phaseNativePalette_period movie axis M hM) ((hDbound axis).trans hDM)
  choose minAxis hMinAxis atA using atM
  obtain ⟨minimum, hMinimum, hMinBound⟩ := exists_commonPositiveFinThreeThreshold minAxis hMinAxis
  refine ⟨minimum, hMinimum, ?_⟩
  intro a ha haM
  have atBaseline (axis : Fin 3) := atA axis a ((hMinBound axis).trans ha) haM
  choose capAxis fineAxis hCapAxis hFineAxis atFine using atBaseline
  obtain ⟨capMinimum, hCapMinimum, hCapBound⟩ := exists_commonPositiveFinThreeThreshold capAxis hCapAxis
  obtain ⟨fineMinimum, hFineMinimum, hFineBound⟩ := exists_commonPositiveFinThreeThreshold fineAxis hFineAxis
  refine ⟨capMinimum, fineMinimum, hCapMinimum, hFineMinimum, ?_⟩
  intro fine physicalBound rodBound capDepth nativeCount foreignCount earlyGap hFine hFinePeriod
  have atSize (axis : Fin 3) := atFine axis fine physicalBound rodBound capDepth nativeCount foreignCount earlyGap
    ((hFineBound axis).trans hFine) hFinePeriod
  choose g w h hg hw hh solve using atSize
  have hgNat (axis : Fin 3) : 0 < (g axis).toNat := by have hp := hg axis; omega
  have hwNat (axis : Fin 3) : 0 < (w axis).toNat := by have hp := hw axis; omega
  have hhNat (axis : Fin 3) : 0 < (h axis).toNat := by have hp := hh axis; omega
  obtain ⟨commonG, hCommonG, hGnat⟩ := exists_commonPositiveFinThreeThreshold (fun axis => (g axis).toNat) hgNat
  obtain ⟨commonW, hCommonW, hWnat⟩ := exists_commonPositiveFinThreeThreshold (fun axis => (w axis).toNat) hwNat
  obtain ⟨commonH, hCommonH, hHnat⟩ := exists_commonPositiveFinThreeThreshold (fun axis => (h axis).toNat) hhNat
  have hG (axis : Fin 3) : g axis ≤ (commonG : ℤ) := by have hp := hGnat axis; omega
  have hW (axis : Fin 3) : w axis ≤ (commonW : ℤ) := by have hp := hWnat axis; omega
  have hH (axis : Fin 3) : h axis ≤ (commonH : ℤ) := by have hp := hHnat axis; omega
  refine ⟨(commonG : ℤ), (commonW : ℤ), (commonH : ℤ), Int.natCast_pos.mpr hCommonG,
    Int.natCast_pos.mpr hCommonW, Int.natCast_pos.mpr hCommonH, ?_⟩
  intro axis κ ι _ A raw J I foreign normal helper lo hi grid hCount hForeignCount hCap hCapLo hCapHi inputs hZero
  have hCap' (b : Bool) : phaseCapSideDepth A lo hi b = 0 ∨ capAxis axis ≤ phaseCapSideDepth A lo hi b :=
    (hCap b).imp_right (fun hc => (hCapBound axis).trans hc)
  exact solve axis A raw J I foreign normal helper lo hi grid hCount hForeignCount hCap' hCapLo hCapHi
    (inputs.mono_thresholds (hMinBound axis) (hG axis) (hW axis) (hH axis)) hZero

end ContinuousRectangleTilings
