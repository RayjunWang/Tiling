import Theorems.RectangleTilingsActualCompactPositiveFamilies

/-!
# A genuine positive compact replacement union

The relocated core and independently colored literal correction requests
form an actual disjoint positive union. Actual geometry proves separation;
the complete union has exactly the original compact component's owner
vector, with no supplied balance identity or full placement assumption.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem ActualProtectedPositivePacket.enlarge_neighborhood_region
    {nearFactor gap A A' R R' extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind)
    (hA : A ≤ A') (hR : R ≤ R') : (T.enlarge_neighborhood hA hR).region = T.region := rfl

theorem ActualProtectedPositivePacket.enlarge_extent_region
    {nearFactor gap A R extent extent' pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind)
    (he : extent ≤ extent') : (T.enlarge_extent he).region = T.region := rfl

theorem ActualPrivateCompactComponent.correctionChoices_exact_owner_vector
    {nearFactor gap M padding extent pitch clearance componentSlot a K slots : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (hB : ∀ j, B.lower j < B.upper j)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (slot : ActualCompactCorrectionRequest C → Fin slots)
    (chosen : ∀ r, ActualCompactCorrectionChoice C hM route a K r (slot r).val)
    (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P C.packet.region H +
      (∑ r : ActualCompactCorrectionRequest C, actualCarrierVector F x P (chosen r).packet.region H) =
        actualCarrierVector F x P (runGeometryCells B) H := by
  apply C.positive_corrections_exact_owner_vector hM hB route (fun r => (chosen r).packet.region)
  · intro i hz r
    apply (chosen ⟨i, r⟩).inactive_empty
    simp [ActualCompactCorrectionActive, hz]
  · intro i hD endpoint D E hw
    apply (chosen ⟨i, endpoint, D, E⟩).inactive_empty
    simp [ActualCompactCorrectionActive, hD, hw]
  · intro i hD endpoint D E _ H
    simpa only [actualCompactCorrectionRequestVector, dif_pos hD] using
      (chosen ⟨i, endpoint, D, E⟩).charge H

theorem ActualPrivateCompactComponent.exists_positive_union_of_private_indices
    {nearFactor gap M padding extent pitch clearance componentSlot a K slots : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (hB : ∀ j, B.lower j < B.upper j)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (slot : ActualCompactCorrectionRequest C → Fin slots)
    (chosen : ∀ r, ActualCompactCorrectionChoice C hM route a K r (slot r).val)
    (hcuts : (actualCoreCuts F x B).card ≤ 3)
    (hcoreSlot : componentSlot < slots) (hslot : Function.Injective slot)
    (hcore : ∀ r, componentSlot ≠ (slot r).val)
    (hfactor : 18 ≤ nearFactor) (hclear : max extent (a * M) ≤ clearance)
    (hbudget : max extent (a * M) + 2 * paletteTubeRadius slots pitch clearance ≤ gap) :
    ∃ U : Finset (Site 4), FiniteRegionTiling P U ∧
      (∀ z ∈ U, CoordinateDistLE (6 * F.scale) z B.lower) ∧
      ∀ H, actualCarrierVector F x P U H = actualCarrierVector F x P (runGeometryCells B) H := by
  let I := Unit ⊕ ActualCompactCorrectionRequest C
  let index : I → ℕ := Sum.elim (fun _ => componentSlot) (fun r => (slot r).val)
  let kind : I → CoreRodPaletteKind := Sum.elim (fun _ => .core (actualCoreCuts F x B))
    (fun r => .rod (chosen r).face (C.placement.move r.1).axis)
  let packet (r : I) : ActualProtectedPositivePacket F x P 3 6 (max extent (a * M)) pitch clearance
      B.lower (index r) (kind r) :=
    Sum.rec (motive := fun r : I => ActualProtectedPositivePacket F x P 3 6 (max extent (a * M))
      pitch clearance B.lower (index r) (kind r))
      (fun _ => (C.packet.enlarge_neighborhood (A' := 3) (R' := 6) le_rfl (by decide)).enlarge_extent (le_max_left _ _))
      (fun r => (chosen r).packet.enlarge_extent (le_max_right _ _)) r
  have hproper (r : I) : (kind r).IsProper := by
    cases r
    · exact hcuts
    · trivial
  have hi (r : I) : index r < slots := by
    cases r with
    | inl u => exact hcoreSlot
    | inr r => exact (slot r).isLt
  have hinj : Function.Injective index := by
    intro r s he
    cases r with
    | inl u =>
      cases s with
      | inl v => exact congrArg Sum.inl (Subsingleton.elim u v)
      | inr s => exact False.elim (hcore s he)
    | inr r =>
      cases s with
      | inl u => exact False.elim (hcore r he.symm)
      | inr s =>
        have hs : slot r = slot s := Fin.ext he
        exact congrArg Sum.inr (hslot hs)
  let U := Finset.univ.biUnion (fun r : I => (packet r).region)
  obtain ⟨htile, hvector⟩ := actual_global_positive_palette_union F x P Finset.univ (fun _ : I => B.lower)
    index kind packet (fun r _ => hproper r) (fun r _ => hi r)
    (fun r _ s _ hne _ => fun he => hne (hinj he)) hfactor hclear hbudget
  refine ⟨U, htile, ?_, ?_⟩
  · intro z hz
    obtain ⟨r, _, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hz
    exact (packet r).near k z (((packet r).packet.box k).mem_finsetCells_iff z |>.mp hk)
  · intro H
    have hv := hvector H
    change actualCarrierVector F x P U H = ∑ r : I, actualCarrierVector F x P (packet r).region H at hv
    rw [Fintype.sum_sum_type] at hv
    have hcoreRegion (u : Unit) : (packet (Sum.inl u)).region = C.packet.region := by
      dsimp only [packet]
      exact (ActualProtectedPositivePacket.enlarge_extent_region
        (C.packet.enlarge_neighborhood (A' := 3) (R' := 6) le_rfl (by decide))
        (le_max_left extent (a * M))).trans
          (ActualProtectedPositivePacket.enlarge_neighborhood_region C.packet le_rfl (show 3 ≤ 6 by decide))
    have hcorrectionRegion (r : ActualCompactCorrectionRequest C) :
        (packet (Sum.inr r)).region = (chosen r).packet.region := by
      dsimp only [packet]
      exact ActualProtectedPositivePacket.enlarge_extent_region _ _
    simp_rw [hcoreRegion, hcorrectionRegion] at hv
    have hv' : actualCarrierVector F x P U H = actualCarrierVector F x P C.packet.region H +
        ∑ r : ActualCompactCorrectionRequest C, actualCarrierVector F x P (chosen r).packet.region H := by
      simpa only [Fintype.sum_unique] using hv
    exact hv'.trans (C.correctionChoices_exact_owner_vector hM hB route slot chosen H)

end ContinuousRectangleTilings
