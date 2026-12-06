import Theorems.RectangleTilingsStartingCollarPieceWidths
import Theorems.RectangleTilingsPhysicalCohortConverter

/-! The direct starting collar leaves array charge and event height unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

open ProjectedArray

/-- The removed collar footprint has zero auxiliary period charge.
The already selected output array inventory can therefore stay at
its literal anchors and heights after splitting off the direct collar. -/
theorem remainingG_periodCharge_eq (C : StartingColumnCollar) (M : ℕ+)
    (hPeriod : ∀ k, (M : ℕ) ∣ C.collarWidth k)
    (hY : C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1)
    (hZ : C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    finiteRegionCharge (periodPalette M) C.remainingG =
      finiteRegionCharge (periodPalette M) C.original.gTerminal := by
  have hNonnegFace (k : Fin 2) (j : Fin 3) : (C.face k).lower j ≤ (C.face k).upper j := by
    apply sub_nonneg.mp
    fin_cases k <;> fin_cases j <;> simp [face, openCornerRect_width, Nat.cast_add] <;> positivity
  obtain ⟨hExtNonneg, hKNonneg, _⟩ := C.positivePiece_widths 0
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
  have hD : finiteRegionCharge (periodPalette M) C.directBase = 0 :=
    C.collar_charge_zero M hPeriod hNonnegFace (fun j => sub_nonneg.mp (hKNonneg j))
  have hExt (k : Fin 2) : FiniteRegionTiling (periodPalette M) (C.extension k).finsetCells := by
    apply (C.extension k).exists_periodBarTiling M (normal k) (fun j => sub_nonneg.mp (hExtNonneg k j))
    rw [C.extension_normal_width]
    exact Int.natCast_dvd_natCast.mpr (hPeriod k)
  have hDisj : Disjoint (C.extension 0).finsetCells (C.extension 1).finsetCells :=
    (C.faces_disjoint (show (0 : Fin 2) ≠ 1 by decide)).mono (C.extension_subset_face 0)
      (C.extension_subset_face 1)
  have hCore : finiteRegionCharge (periodPalette M) C.directCore = 0 :=
    ((hExt 0).union (hExt 1) hDisj).charge_eq_zero
  have hInput : finiteRegionCharge (periodPalette M) C.directInput = 0 := by
    change finiteRegionCharge (periodPalette M) (C.directBase \ C.directCore) = 0
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ C.directCore_subset, hD, hCore, sub_zero]
  have hd : Disjoint C.directInput C.remainingG :=
    C.directBase_disjoint_remainingG.mono_left Finset.sdiff_subset
  rw [← C.directInput_union_remainingG hY hZ,
    finiteRegionCharge_union _ _ _ hd, hInput, zero_add]

/-- Reuse the physical array placement chosen for the untrimmed G
input. The trimmed ordinary upper cap still has zero auxiliary charge. -/
theorem remainingG_complement_auxiliaryCharge_zero {P : Finset (Box 4)}
    (C : StartingColumnCollar) (M : ℕ+) (movie : Fin 4)
    (hPeriod : ∀ k, (M : ℕ) ∣ C.collarWidth k)
    (hY : C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1)
    (hZ : C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2)
    {O : HalfOpenLatticeBox 3} {scale gap front bound width : ℕ} {core : Finset (Site 3)}
    (A : ProjectedArray.PhysicalCohortArrayPattern P M movie C.original.gTerminal O scale gap front bound)
    (N : CohortCoreCover M width core) (hRoom : O.finsetCells ⊆ core) (hDisj : Disjoint C.original.gTerminal core)
    (c d : ℕ+) (hCoprime : Nat.Coprime c d) :
    finiteRegionCharge (auxiliaryBarPalette M c d) ((C.remainingG ∪ core) \ A.region) = 0 := by
  have hSub : C.remainingG ⊆ C.original.gTerminal := by
    rw [← C.directInput_union_remainingG hY hZ]
    exact Finset.subset_union_right
  apply (auxiliaryBarPalette_zeroCharge_iff M c d hCoprime _).mpr
  apply networkOutput_complement_charge_zero M movie A.array (hRoom.trans Finset.subset_union_right)
  · intro t j
    have hg : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
    have hi := A.clearance t j
    omega
  · rw [finiteRegionCharge_union _ _ _ (hDisj.mono_left hSub), N.periodTiling.charge_eq_zero, add_zero,
      C.remainingG_periodCharge_eq M hPeriod hY hZ]
    exact A.periodCharge

end ContinuousRectangleTilings.StartingColumnCollar
