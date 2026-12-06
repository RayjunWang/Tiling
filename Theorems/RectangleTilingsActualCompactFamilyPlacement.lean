import Theorems.RectangleTilingsActualCompactPrivatePlacement

/-!
# Bounded private indices and coherent actual compact family placement

The component label is bounded before positions are chosen. The selected
placement retains its actual atomic stratum and all four literal signed
correction moves; summing those complete vectors keeps the signed source.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def finiteSupportIndex {ι : Type*} (S : Finset ι) (bound : ℕ) (h : S.card ≤ bound) :
    ↥S → Fin bound := fun j =>
  ⟨(Fintype.equivFin ↥S j).val, by
    have hcard : Fintype.card ↥S ≤ bound := by simpa only [Fintype.card_coe] using h
    exact lt_of_lt_of_le (Fintype.equivFin ↥S j).isLt hcard⟩

theorem finiteSupportIndex_injective {ι : Type*} (S : Finset ι) (bound : ℕ) (h : S.card ≤ bound) :
    Function.Injective (finiteSupportIndex S bound h) := by
  intro j k he
  apply (Fintype.equivFin ↥S).injective
  apply Fin.ext
  exact congrArg (fun a : Fin bound => a.val) he

structure ActualPrivateCompactComponent {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (M padding extent pitch clearance : ℕ) (B : HalfOpenLatticeBox 4) (slot : ℕ) where
  stratum : ActualAtomicStratum F x B (actualCoreCuts F x B)
  junction : Site 4
  levels : ∀ i ∈ actualCoreCuts F x B, junction i ∈ actualEndpointLevels F x 3 B.lower i
  placement : ProtectedCoreRelocation M B stratum.box (actualCorePaletteBase stratum junction)
    extent pitch clearance padding (actualCoreCuts F x B) slot
  original_tiling : FiniteRegionTiling P (runGeometryCells B)
  original_minimum : ∀ i, (padding : ℤ) ≤ B.upper i - B.lower i
  original_bound : ∀ i, B.upper i - B.lower i ≤ (extent : ℤ)
  original_padding : ∀ i level, level ∈ actualEndpointLevels F x 3 B.lower i →
    (B.lower i = level ∨ (padding : ℤ) ≤ |B.lower i - level|) ∧
      (B.upper i = level ∨ (padding : ℤ) ≤ |B.upper i - level|)

namespace ActualPrivateCompactComponent

variable {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}

def packet (T : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot) :
    ActualProtectedPositivePacket F x P 3 3 extent pitch clearance B.lower slot (.core (actualCoreCuts F x B)) :=
  T.placement.toActualProtectedPositivePacket_of_cut_levels T.stratum T.junction T.levels T.original_tiling

theorem packet_region (T : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot) :
    T.packet.region = runGeometryCells (B.translate T.placement.shift) :=
  T.placement.actual_packet_region T.stratum T.junction T.levels T.original_tiling

theorem exact_owner_vector (T : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P T.packet.region H +
      (∑ i : Fin 4, (T.placement.move i).correction F x P H) =
        actualCarrierVector F x P (runGeometryCells B) H := by
  rw [T.packet_region]
  exact T.placement.exact_owner_vector F x P T.stratum.nested H

end ActualPrivateCompactComponent

theorem exists_actual_private_compact_family
    {nearFactor gap padding extent slots pitch clearance M : ℕ} {P : Finset (Box 4)}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → Fin slots)
    (hnear : 6 ≤ nearFactor) (hM : 0 < M)
    (hbound : ∀ j ∈ S, ∀ i, (B j).upper i - (B j).lower i ≤ (extent : ℤ))
    (hminimum : ∀ j ∈ S, ∀ i, (padding : ℤ) ≤ (B j).upper i - (B j).lower i)
    (havoid : ∀ j ∈ S, ∀ i level, level ∈ actualEndpointLevels F x 3 (B j).lower i →
      ((B j).lower i = level ∨ (padding : ℤ) ≤ |(B j).lower i - level|) ∧
        ((B j).upper i = level ∨ (padding : ℤ) ≤ |(B j).upper i - level|))
    (hTile : ∀ j ∈ S, FiniteRegionTiling P (B j).finsetCells)
    (hstratum : ∀ j ∈ S, ∃ T : ActualAtomicStratum F x (B j) (actualCoreCuts F x (B j)),
      BoxEndpointsPadded (B j) T.box (padding : ℤ))
    (hbudget : 2 * clearance + slots * pitch ≤ gap) (hclear : padding ≤ clearance)
    (hroom : (extent : ℤ) + (M : ℤ) + (padding : ℤ) ≤ pitch) :
    ∃ T : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance
      (B j.val) (slot j).val,
      ∀ H, (∑ j : ↥S, (actualCarrierVector F x P (T j).packet.region H +
        (∑ i : Fin 4, ((T j).placement.move i).correction F x P H))) =
          ∑ j ∈ S, actualCarrierVector F x P (B j).finsetCells H := by
  have hex (j : ↥S) : Nonempty (ActualPrivateCompactComponent F x P M padding extent pitch clearance
      (B j.val) (slot j).val) := by
    obtain ⟨stratum, hpad⟩ := hstratum j.val j.property
    obtain ⟨g, hg, ⟨place⟩⟩ := exists_actual_core_placement_of_padded_stratum F x (B j.val) stratum
      hnear hM (hbound j.val j.property) hpad hbudget hclear hroom (slot j)
    refine ⟨⟨stratum, g, hg, place, ?_, hminimum j.val j.property,
      hbound j.val j.property, havoid j.val j.property⟩⟩
    rw [runGeometryCells_eq_finsetCells_palette]
    exact hTile j.val j.property
  let T (j : ↥S) := Classical.choice (hex j)
  refine ⟨T, ?_⟩
  intro H
  trans ∑ j : ↥S, actualCarrierVector F x P (runGeometryCells (B j.val)) H
  · exact Finset.sum_congr rfl (fun j _ => (T j).exact_owner_vector H)
  · simp_rw [runGeometryCells_eq_finsetCells_palette]
    exact Finset.sum_coe_sort S (fun j => actualCarrierVector F x P (B j).finsetCells H)

/-- The whole compact replacement family has its literal correction
identity before any correction is assigned an independent private slot. -/
theorem actual_private_compact_family_signed_source
    {nearFactor gap padding extent pitch clearance M : ℕ} {P : Finset (Box 4)}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → ℕ)
    (T : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance (B j.val) (slot j))
    (source : Finset (Site 4)) (positive : Bool)
    (hvector : ∀ H, (∑ j ∈ S, actualCarrierVector F x P (B j).finsetCells H) =
      if positive then actualCarrierVector F x P source H else -actualCarrierVector F x P source H)
    (H : HalfOpenLatticeBox 4) :
    (∑ j : ↥S, (actualCarrierVector F x P (T j).packet.region H +
      (∑ i : Fin 4, ((T j).placement.move i).correction F x P H))) =
        if positive then actualCarrierVector F x P source H else -actualCarrierVector F x P source H := by
  calc
    _ = ∑ j : ↥S, actualCarrierVector F x P (runGeometryCells (B j.val)) H :=
      Finset.sum_congr rfl (fun j _ => (T j).exact_owner_vector H)
    _ = ∑ j ∈ S, actualCarrierVector F x P (B j).finsetCells H := by
      simp_rw [runGeometryCells_eq_finsetCells_palette]
      exact Finset.sum_coe_sort S (fun j => actualCarrierVector F x P (B j).finsetCells H)
    _ = _ := hvector H

end ContinuousRectangleTilings
