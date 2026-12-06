import Theorems.RectangleTilingsArrayPhaseCharges
import Theorems.RectangleTilingsArrayBoundaryJoins
import Theorems.RectangleTilingsCommonTransportBlocks
import Theorems.RectangleTilingsPositiveFootprintPlacement

/-! Charge conservation across a literal periodic array movie and its final cap. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

/-- A side-channel prism vanishes in the array quotient when its literal
transverse base has zero period charge. Its movie-axis interval is arbitrary. -/
theorem mappedCharge_extruded_periodicSide (M : ℕ+) (i : Fin 4) (F : HalfOpenLatticeBox 3)
    (hF : ∀ j, F.lower j ≤ F.upper j) (j : Fin 3)
    (hSide : ((M : ℕ) : ℤ) ∣ F.upper j - F.lower j) (start : ℤ) (height : ℕ) :
    regionChargeToArrayLaurent P M i (finiteRegionCharge P (extrudedRegion i start height F.finsetCells)) = 0 := by
  have hCharge := (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three
    (M : ℕ) (periodPalette_side_dvd M) F hF j hSide
  rw [regionChargeToArrayLaurent_extruded, hCharge, map_zero, zero_mul, zero_mul, map_zero]

/-- A positive period-height column closes its original incoming against
the tail of that same placed array. -/
theorem arrayPrefix_tail_periodic {ι : Type*} (I : Finset ι) (i : Fin 4) (M scale H : ℕ)
    (start : ℤ) (atoms : ι → Atom P)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ M) (hH : M ∣ H)
    (hFit : ∀ j ∈ I, (atoms j).height ≤ H)
    (hFoot : (I : Set ι).PairwiseDisjoint (fun j => (arrayFootprint i (atoms j) scale).finsetCells)) :
    Disjoint (arrayInputPrefix I i scale start atoms) (arrayOutputTail I i scale start H atoms) ∧
    FiniteRegionTiling P (arrayInputPrefix I i scale start atoms ∪ arrayOutputTail I i scale start H atoms) := by
  classical
  let F (j : ι) := (arrayFootprint i (atoms j) scale).finsetCells
  let A (j : ι) := extrudedRegion i start (atoms j).height (F j)
  let B (j : ι) := extrudedRegion i (start + ((atoms j).height : ℤ)) (H - (atoms j).height) (F j)
  have hpieces (j : ι) (hj : j ∈ I) : Disjoint (A j) (B j) ∧
      A j ∪ B j = extrudedRegion i start H (F j) := by
    simpa only [Nat.add_sub_of_le (hFit j hj)] using
      extrudedRegion_append i (F j) start (atoms j).height (H - (atoms j).height)
  change Disjoint (I.biUnion A) (I.biUnion B) ∧ FiniteRegionTiling P (I.biUnion A ∪ I.biUnion B)
  constructor
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨k, hk, hv⟩ := Finset.mem_biUnion.mp hv
    by_cases h : j = k
    · subst k
      exact Finset.disjoint_left.mp (hpieces j hj).1 hu hv
    · exact Finset.disjoint_left.mp (hFoot hj hk h)
        ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2
  have hUnion : I.biUnion A ∪ I.biUnion B = I.biUnion (fun j => A j ∪ B j) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_biUnion]
    aesop
  rw [hUnion]
  apply FiniteRegionTiling.biUnion (P := P) I (fun j => A j ∪ B j)
  · intro j hj k hk h
    change Disjoint (A j ∪ B j) (A k ∪ B k)
    rw [(hpieces j hj).2, (hpieces k hk).2]
    exact extrudedRegion_disjoint i start H (F := F j) (G := F k) (hFoot hj hk h)
  · intro j hj
    change FiniteRegionTiling P (A j ∪ B j)
    rw [(hpieces j hj).2, extrudedRegion_box]
    exact arrayPeriodicJoin_positive M i (atoms j) scale start H (hM _ (atoms j).tile.property) hH

private theorem fatAtomRegion_disjoint_of_footprints {D : Type*}
    (i : Fin 4) (K : Finset D) (c : D → Atom P) (s : ℤ) (scale : ℕ)
    (h : (K : Set D).PairwiseDisjoint (fun j => (arrayFootprint i (c j) scale).finsetCells)) :
    (K : Set D).PairwiseDisjoint (fun j => fatAtomRegion i (c j) scale s) := by
  intro j hj k hk hjk
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact Finset.disjoint_left.mp (h hj hk hjk)
    ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2

/-- The actual open movie and cap determine the needed array word.
The exact punctured region partitions into already tiled cells, side
channels, the outgoing array tails, and the cap's incoming prefixes. -/
theorem heightGrouped_path_of_physical_array_closure {ι κ : Type*}
    (M : ℕ+) (i : Fin 4) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (I : Finset ι) (a : ι → Atom P) (J : Finset κ) (b : κ → Atom P)
    (scaleA scaleB H : ℕ) (ha : Nat.ModEq (M : ℕ) scaleA 1) (hb : Nat.ModEq (M : ℕ) scaleB 1)
    (start capStart : ℤ) (typesA : ι → ℕ) (typesB : κ → ℕ)
    (hH : (M : ℕ) ∣ H) (hAlign : Int.ModEq ((M : ℕ) : ℤ) capStart start)
    (hA : ∀ j ∈ I, (a j).height ≤ H)
    (hAType : ∀ j ∈ I, Nat.ModEq (M : ℕ) (a j).height (typesA j))
    (hBType : ∀ j ∈ J, Nat.ModEq (M : ℕ) (b j).height (typesB j))
    (hAFoot : (I : Set ι).PairwiseDisjoint (fun j => (arrayFootprint i (a j) scaleA).finsetCells))
    (hBFoot : (J : Set κ).PairwiseDisjoint (fun j => (arrayFootprint i (b j) scaleB).finsetCells))
    (region filled channels : Finset (Site 4))
    (hFill : FiniteRegionTiling P filled)
    (hChannels : regionChargeToArrayLaurent P M i (finiteRegionCharge P channels) = 0)
    (hZero : finiteRegionCharge P region = 0) :
    let tail := arrayOutputTail I i scaleA start H a
    let incoming := arrayInputPrefix J i scaleB capStart b
    Disjoint filled channels → Disjoint (filled ∪ channels) tail →
    Disjoint ((filled ∪ channels) ∪ tail) incoming →
    region = ((filled ∪ channels) ∪ tail) ∪ incoming →
    HeightGroupedArrayPath M i
      (placedArrayInventory I fun j => { a j with height := typesA j })
      (placedArrayInventory J fun j => { b j with height := typesB j }) := by
  intro tail incoming hFC hTail hPrefix hRegion
  let mapCharge := regionChargeToArrayLaurent P M i
  have hTiled : mapCharge (finiteRegionCharge P filled) = 0 := by rw [hFill.charge_eq_zero, map_zero]
  have hBalance := congrArg mapCharge hZero
  rw [hRegion, finiteRegionCharge_union _ _ _ hPrefix, finiteRegionCharge_union _ _ _ hTail,
    finiteRegionCharge_union _ _ _ hFC, map_add, map_add, map_add,
    hTiled, hChannels, zero_add, zero_add, map_zero] at hBalance
  obtain ⟨hOpenDisj, hOpenTile⟩ := arrayPrefix_tail_periodic I i (M : ℕ) scaleA H start a
    (fun R hR => hM R hR i) hH hA hAFoot
  have hOpen := congrArg mapCharge hOpenTile.charge_eq_zero
  rw [finiteRegionCharge_union _ _ _ hOpenDisj, map_add, map_zero] at hOpen
  have hEqual : mapCharge (finiteRegionCharge P (arrayInputPrefix I i scaleA start a)) =
      mapCharge (finiteRegionCharge P incoming) := by
    apply add_right_cancel (b := mapCharge (finiteRegionCharge P tail))
    exact hOpen.trans ((add_comm _ _).trans hBalance).symm
  exact heightGrouped_path_of_mapped_fatArray_charge_eq M i hM I a J b scaleA scaleB ha hb
    (fun _ => start) (fun _ => capStart) start typesA typesB (fun _ _ => Int.ModEq.refl _)
    (fun _ _ => hAlign) hAType hBType (fatAtomRegion_disjoint_of_footprints i I a start scaleA hAFoot)
    (fatAtomRegion_disjoint_of_footprints i J b capStart scaleB hBFoot) hEqual

end ContinuousRectangleTilings.ProjectedArray
