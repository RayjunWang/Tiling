import Theorems.RectangleTilingsCohortHoldingRooms
import Theorems.RectangleTilingsOuterCapHoldingArrays

/-! Read the actual emitted array boundary back into its original room
catalogue.  The two atom clauses are exactly those retained by the cap
and prepared-event compilers, including each cut's own birth height.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

namespace ArrayBoundary

theorem footprintSupport_eq_of_atom_readback {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {ι : Type*} (I : Finset ι) (a : ι → Atom P) (A : ArrayBoundary P movie scale)
    (hTo : ∀ i ∈ I, ((a i).tile, (a i).anchor) ∈ A.carriers ∧
      A.atom ((a i).tile, (a i).anchor) = a i)
    (hFrom : ∀ p ∈ A.carriers, ∃ i ∈ I, A.atom p = a i) :
    A.footprintSupport = I.biUnion fun i => (arrayFootprint movie (a i) scale).finsetCells := by
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i, hi, he⟩ := hFrom p hp
    exact Finset.mem_biUnion.mpr ⟨i, hi, by simpa only [he] using hx⟩
  · intro hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hp, he⟩ := hTo i hi
    exact Finset.mem_biUnion.mpr ⟨((a i).tile, (a i).anchor), hp, by simpa only [he] using hx⟩

end ArrayBoundary

namespace PhysicalCohortArrayPattern

theorem emittedInventory_holding_readback
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale gap bound : ℕ}
    {ι : Type} [Fintype ι] (input : ι → Finset (Site 3)) (O : ι → HalfOpenLatticeBox 3)
    (front : ι → ℕ)
    (X : ∀ z, PhysicalCohortArrayPattern P M movie (input z) (O z) scale gap (front z) bound)
    (inventory : ArrayBoundary P movie scale)
    (hTo : ∀ z j, (((X z).array j).tile, ((X z).array j).anchor) ∈ inventory.carriers ∧
      inventory.atom (((X z).array j).tile, ((X z).array j).anchor) = (X z).array j)
    (hFrom : ∀ p ∈ inventory.carriers, ∃ z j, inventory.atom p = (X z).array j) :
    inventory.carriers = Finset.univ.biUnion (fun z => (X z).holdingBoundary.carriers) ∧
      (∀ z j, inventory.atom (((X z).array j).tile, ((X z).array j).anchor) = (X z).array j) ∧
      inventory.footprintSupport = Finset.univ.biUnion (fun z => (X z).region) := by
  have hCarriers : inventory.carriers = Finset.univ.biUnion (fun z => (X z).holdingBoundary.carriers) := by
    ext p
    constructor
    · intro hp
      obtain ⟨z, j, he⟩ := hFrom p hp
      have hk : p = (((X z).array j).tile, ((X z).array j).anchor) :=
        Prod.ext (congrArg Atom.tile he) (congrArg Atom.anchor he)
      apply Finset.mem_biUnion.mpr
      refine ⟨z, Finset.mem_univ _, ?_⟩
      rw [hk]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    · intro hp
      obtain ⟨z, _, hp⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨j, _, he⟩ := Finset.mem_image.mp hp
      rw [← he]
      exact (hTo z j).1
  refine ⟨hCarriers, fun z j => (hTo z j).2, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨z, j, he⟩ := hFrom p hp
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simpa only [he] using hx⟩⟩
  · intro hx
    obtain ⟨z, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hp, he⟩ := hTo z j
    exact Finset.mem_biUnion.mpr ⟨(((X z).array j).tile, ((X z).array j).anchor), hp,
      by simpa only [he] using hx⟩

end PhysicalCohortArrayPattern

theorem TwoAxisCondition.exists_positiveEmittedCohortHoldingRooms_three
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ scale : ℕ, minimum ≤ scale → ∀ bound : ℕ, ∃ gap room : ℕ,
      ∀ {ι : Type} [Fintype ι] (input : ι → Finset (Site 3)) (O : ι → HalfOpenLatticeBox 3)
        (front : ι → ℕ) (actualGap : ℕ)
        (X : ∀ z, PhysicalCohortArrayPattern P M movie (input z) (O z) scale actualGap (front z) bound)
        (inventory : ArrayBoundary P movie scale),
      gap ≤ actualGap → (∀ z j, (room : ℤ) ≤ (O z).upper j - (O z).lower j) →
      (∀ z j, (M : ℤ) ∣ (O z).upper j - (O z).lower j) →
      (∀ z j, (((X z).array j).tile, ((X z).array j).anchor) ∈ inventory.carriers ∧
        inventory.atom (((X z).array j).tile, ((X z).array j).anchor) = (X z).array j) →
      (∀ p ∈ inventory.carriers, ∃ z j, inventory.atom p = (X z).array j) →
      inventory.carriers = Finset.univ.biUnion (fun z => (X z).holdingBoundary.carriers) ∧
        inventory.footprintSupport = Finset.univ.biUnion (fun z => (X z).holdingBoundary.footprintSupport) ∧
        ∀ z, FiniteRegionTiling (deleteAxisPalette P movie)
          ((O z).finsetCells \ (X z).holdingBoundary.footprintSupport) := by
  obtain ⟨D, hD, select⟩ := hP.exists_positiveCohortHoldingRoom_three movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, select⟩ := select M hM hDM
  refine ⟨minimum, hMin, fun scale hScale bound => ?_⟩
  obtain ⟨gap, room, restore⟩ := select scale hScale bound
  refine ⟨gap, room, ?_⟩
  intro ι inst input O front actualGap X inventory hGap hWidth hPeriod hTo hFrom
  obtain ⟨hKeys, _, hSupport⟩ := PhysicalCohortArrayPattern.emittedInventory_holding_readback input O front X inventory hTo hFrom
  refine ⟨hKeys, ?_, fun z => ?_⟩
  · simpa only [PhysicalCohortArrayPattern.holdingBoundary_footprintSupport] using hSupport
  · rw [PhysicalCohortArrayPattern.holdingBoundary_footprintSupport]
    exact restore actualGap (X z) hGap (hWidth z) (hPeriod z)

end ContinuousRectangleTilings.ProjectedArray
