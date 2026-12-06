import Theorems.RectangleTilingsStartingColumnCollarGeometry
import Theorems.RectangleTilingsOpenCornerExitExterior
import Theorems.RectangleTilingsNeutralShellThree

/-! A rectangular projected wrapper for the two free-x collar extensions. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

variable (C : StartingColumnCollar)

def freeWrapper : HalfOpenLatticeBox 3 :=
  openCornerRect C.anchor C.reflected (C.footprintWidth 0) (C.footprintWidth 0 + C.extensionWidth 0 : ℕ)
    0 (C.footprintWidth 1 + C.collarWidth 0 : ℕ) 0 (C.footprintWidth 2 + C.collarWidth 1 : ℕ)

def wrapperRemainder : Fin 2 → HalfOpenLatticeBox 3 :=
  ![openCornerRect C.anchor C.reflected (C.footprintWidth 0) (C.footprintWidth 0 + C.extensionWidth 0 : ℕ)
      0 (C.footprintWidth 1) 0 (C.footprintWidth 2),
    openCornerRect C.anchor C.reflected (C.footprintWidth 0) (C.footprintWidth 0 + C.extensionWidth 0 : ℕ)
      (C.footprintWidth 1) (C.footprintWidth 1 + C.collarWidth 0 : ℕ)
      (C.footprintWidth 2) (C.footprintWidth 2 + C.collarWidth 1 : ℕ)]

theorem freeWrapper_remainder (hSame : C.extensionWidth 0 = C.extensionWidth 1) :
    C.freeWrapper.finsetCells \ ((C.extension 0).finsetCells ∪ (C.extension 1).finsetCells) =
      (C.wrapperRemainder 0).finsetCells ∪ (C.wrapperRemainder 1).finsetCells := by
  ext u
  simp [freeWrapper, wrapperRemainder, extension, mem_openCornerRect, Finset.mem_sdiff, ← hSame, Nat.cast_add]
  omega

/-- The enlarged exceptional Q obstacle is still a down-set. Taking
the common rectangular wrapper avoids unsupported claims about the
complement of two independent thin projections. -/
theorem freeWrapper_obstacle_downSet
    (hL : ∀ j, C.footprintWidth j ≤ C.carrierWidth j)
    (hY : C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1)
    (hZ : C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    let old := OpenCornerExteriorMode.startingParked.nativeObstacle C.anchor C.reflected C.footprintWidth C.carrierWidth
    OpenCornerDownSet C.anchor C.reflected ((old ∪ C.freeWrapper.finsetCells : Finset (Site 3)) : Set (Site 3)) := by
  intro old
  let wing := openCornerRect C.anchor C.reflected 0 (C.footprintWidth 0 + C.extensionWidth 0 : ℕ)
    0 (C.footprintWidth 1 + C.collarWidth 0 : ℕ) 0 (C.footprintWidth 2 + C.collarWidth 1 : ℕ)
  have hOld : OpenCornerDownSet C.anchor C.reflected (old : Set (Site 3)) :=
    OpenCornerExteriorMode.startingParked.nativeObstacle_downSet C.anchor C.reflected _ _ hL
  have hWing : OpenCornerDownSet C.anchor C.reflected (wing.finsetCells : Set (Site 3)) := by
    intro u v hu hv hle
    change u ∈ wing.finsetCells at hu
    change v ∈ wing.finsetCells
    rw [mem_openCornerRect] at hu ⊢
    exact ⟨⟨hv 0, (hle 0).trans_lt hu.1.2⟩, ⟨hv 1, (hle 1).trans_lt hu.2.1.2⟩,
      ⟨hv 2, (hle 2).trans_lt hu.2.2.2⟩⟩
  have hEq : old ∪ C.freeWrapper.finsetCells = old ∪ wing.finsetCells := by
    have hOriginal : old = C.original.footprint.finsetCells ∪ C.original.gArena :=
      OpenCornerExteriorMode.nativeObstacle_startingParked C.anchor C.reflected _ _ hL
    have hy := Int.ofNat_le.mpr hY
    have hz := Int.ofNat_le.mpr hZ
    ext u
    rw [hOriginal]
    simp [original, OpenCornerArenas.gArena, openCornerArenas, freeWrapper, wing, mem_openCornerRect, Nat.cast_add]
    omega
  rw [hEq, Finset.coe_union]
  intro u v hu hv hle
  rcases hu with hu | hu
  · exact Or.inl (hOld hu hv hle)
  · exact Or.inr (hWing hu hv hle)

/-- The part of the common wrapper outside the two actual extensions
has a positive projected tiling from its own periodic x interval. -/
theorem exists_positiveFreeWrapperRemainder_three {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) (M : ℕ)
    (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M) :
    ∃ threshold : ℕ, ∀ C : StartingColumnCollar,
      C.extensionWidth 0 = C.extensionWidth 1 → M ∣ C.extensionWidth 0 →
      (∀ k j, (threshold : ℤ) ≤ (C.wrapperRemainder k).upper j - (C.wrapperRemainder k).lower j) →
      FiniteRegionTiling Q (C.freeWrapper.finsetCells \ ((C.extension 0).finsetCells ∪ (C.extension 1).finsetCells)) := by
  obtain ⟨threshold, solve⟩ := hQ.exists_periodicAxisBoxTiling_threshold_three M hM
  refine ⟨threshold, ?_⟩
  intro C hSame hPeriod hFat
  have hX (k : Fin 2) : (C.wrapperRemainder k).upper 0 - (C.wrapperRemainder k).lower 0 =
      (C.extensionWidth 0 : ℤ) := by
    fin_cases k <;> simp [wrapperRemainder, openCornerRect_width, Nat.cast_add]
  have hT (k : Fin 2) := solve (C.wrapperRemainder k) (hFat k)
    ⟨0, (hX k).symm ▸ Int.natCast_dvd_natCast.mpr hPeriod⟩
  have hd : Disjoint (C.wrapperRemainder 0).finsetCells (C.wrapperRemainder 1).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    simp [wrapperRemainder, mem_openCornerRect] at hu hv
    omega
  rw [C.freeWrapper_remainder hSame]
  exact (hT 0).union (hT 1) hd

end ContinuousRectangleTilings.StartingColumnCollar
