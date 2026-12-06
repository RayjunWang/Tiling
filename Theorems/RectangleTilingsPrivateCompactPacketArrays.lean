import Theorems.RectangleTilingsActualSelectedClassCatalogue

/-!
# Actual compact core and correction packet arrays

The genuine relocated compact core and its genuinely chosen correction
packets are assembled as a single complete relative family at the core
owner. Actual levels and private indices derive disjointness. Its entire
owner vector is the original component's vector, with the fixed carrier
bound and literal directional hole types retained.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem ActualPrivateCompactComponent.exists_normalized_core_correction_family
    {nearFactor gap terminal g0 padding extent pitch clearance componentSlot a K slots G B0 : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P (augmentedRoutingPeriod g0 terminal)
      padding extent pitch clearance B componentSlot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal)
    (hB : ∀ j, B.lower j < B.upper j)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (slot : ActualCompactCorrectionRequest C → Fin slots)
    (chosen : ∀ r, ActualCompactCorrectionChoice C hM route a K r (slot r).val)
    (hchosen : ∀ r, (chosen r).internal_margin = G)
    (movie : Fin 4) (p : Site 4) (hnear : CoordinateDistLE (5 * F.scale) B.lower p)
    (hcuts : (actualCoreCuts F x B).card ≤ 3)
    (hcoreSlot : componentSlot < slots) (hslot : Function.Injective slot)
    (hcore : ∀ r, componentSlot ≠ (slot r).val)
    (hfactor : 38 ≤ nearFactor)
    (hclear : max extent (a * augmentedRoutingPeriod g0 terminal) ≤ clearance)
    (hbudget : max extent (a * augmentedRoutingPeriod g0 terminal) + 2 * paletteTubeRadius slots pitch clearance ≤ gap)
    (hg0 : 0 < g0) (ht : 0 < terminal) (hpad : g0 ≤ padding) (ha : g0 ≤ a)
    (hpadgap : padding ≤ gap) (hB0core : extent ≤ B0)
    (hB0run : 2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0)
    (hG : g0 ≤ G) (hGclear : G ≤ clearance)
    (hcut : max extent (a * augmentedRoutingPeriod g0 terminal) + G ≤ gap)
    (hgap : paletteTubeRadius slots pitch clearance + G ≤ gap) :
    ∃ T : RelativeProtectedPacketFamily P movie (11 * F.scale)
        (max extent (a * augmentedRoutingPeriod g0 terminal)) pitch clearance,
      T.carrierCount ≤ 1 + (8 * (actualCoarseChartBound 4 3)^2) * K ∧
      (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
      (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < slots ∧ U.internal_margin = G ∧
        (U.slot = componentSlot ∨ ∃ r, U.slot = (slot r).val)) ∧
      (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
      T.PhysicalDirectional F x p terminal g0 B0 G ∧
      ∀ H, actualCarrierVector F x P (T.positiveRegion.atAnchor p) H =
        actualCarrierVector F x P (runGeometryCells B) H := by
  let I := Unit ⊕ ActualCompactCorrectionRequest C
  let index : I → ℕ := Sum.elim (fun _ => componentSlot) (fun r => (slot r).val)
  let kind : I → CoreRodPaletteKind := Sum.elim (fun _ => .core (actualCoreCuts F x B))
    (fun r => .rod (chosen r).face (C.placement.move r.1).axis)
  let localPacket (r : I) : ActualProtectedPositivePacket F x P 3 6
      (max extent (a * augmentedRoutingPeriod g0 terminal)) pitch clearance B.lower (index r) (kind r) :=
    Sum.rec (motive := fun r : I => ActualProtectedPositivePacket F x P 3 6
      (max extent (a * augmentedRoutingPeriod g0 terminal)) pitch clearance B.lower (index r) (kind r))
      (fun _ => (C.packet.enlarge_neighborhood (A' := 3) (R' := 6) le_rfl (by decide)).enlarge_extent (le_max_left _ _))
      (fun r => (chosen r).packet.enlarge_extent (le_max_right _ _)) r
  let packet (r : I) : ActualProtectedPositivePacket F x P 8 11
      (max extent (a * augmentedRoutingPeriod g0 terminal)) pitch clearance p (index r) (kind r) :=
    (localPacket r).reanchor p hnear
  have hproper (r : I) : (kind r).IsProper := by
    cases r
    · exact hcuts
    · trivial
  have hindex (r : I) : index r < slots := by
    cases r with
    | inl _ => exact hcoreSlot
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
      | inl _ => exact False.elim (hcore r he.symm)
      | inr s => exact congrArg Sum.inr (hslot (Fin.ext he))
  have hd : Pairwise fun r s => Disjoint (packet r).region (packet s).region := by
    intro r s hne
    exact (packet r).disjoint_region (packet s) (hproper s) (hindex r) (hindex s)
      (fun _ he => hne (hinj he)) hfactor hclear hbudget
  let holeKind (r : I) : Fin (packet r).packet.count → DirectionalHoleKind movie :=
    Sum.rec (motive := fun r : I => Fin (packet r).packet.count → DirectionalHoleKind movie)
      (fun _ _ => .bounded) (fun r _ => literalRunHoleKind movie (C.placement.move r.1).axis) r
  have hinternal (r : I) : Pairwise fun k l =>
      ((packet r).packet.box k).SeparatedBy ((packet r).packet.box l) (G : ℤ) := by
    exact Sum.rec (motive := fun r : I => Pairwise fun k l =>
      ((packet r).packet.box k).SeparatedBy ((packet r).packet.box l) (G : ℤ))
      (fun _ k l hne => by
        have hk : k.val < 1 := k.isLt
        have hl : l.val < 1 := l.isLt
        exact False.elim (hne (Fin.ext (by omega))))
      (fun r k l hne => by
        change ((chosen r).packet.packet.box k).SeparatedBy ((chosen r).packet.packet.box l) (G : ℤ)
        rw [← hchosen r]
        exact (chosen r).internal_separated hne) r
  let T := normalizeActualProtectedFamily packet movie holeKind hinternal hd
  refine ⟨T, ?_, normalizeActualProtectedFamily_centers packet movie holeKind hinternal hd, ?_, ?_, ?_, ?_⟩
  · rw [normalizeActualProtectedFamily_count packet movie holeKind hinternal hd hinj]
    rw [Fintype.sum_sum_type]
    change (∑ _u : Unit, C.packet.packet.count) +
      (∑ r : ActualCompactCorrectionRequest C, (chosen r).packet.packet.count) ≤ _
    simpa only [Fintype.sum_unique] using C.positive_family_carrier_count_le hM hB route slot chosen
  · intro U hU
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hU
    refine ⟨hproper r, hindex r, rfl, ?_⟩
    cases r with
    | inl _ => exact Or.inl rfl
    | inr r => exact Or.inr ⟨r, rfl⟩
  · intro U hU V hV he
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hV
    exact congrArg (normalizedActualPacket packet movie holeKind hinternal) (hinj he)
  · apply normalizeActualProtectedFamily_directional packet movie holeKind hinternal hd
    intro r
    exact Sum.rec (motive := fun r : I => ∀ k owner,
      (∃ z, z ∈ ((packet r).packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells) →
      DirectionalHoleAdmissible (F.boxAt x owner)
        (literalBoxIntersection ((packet r).packet.box k) (F.boxAt x owner)) movie terminal g0 B0 G (holeKind r k))
      (fun _ _ owner hne => C.directional_bounded_fragment movie terminal owner hne hg0 hpad hpadgap hB0core
        hcoreSlot (by omega) hG hGclear (by omega) hgap)
      (fun r k owner hne => ActualCompactCorrectionChoice.directional_fragment C hM route r (slot r) (chosen r)
        movie owner k hne hg0 ht hpad ha hpadgap hB0run (by omega) hG hGclear (by omega) hgap) r
  · intro H
    rw [normalizeActualProtectedFamily_vector packet movie holeKind hinternal hd]
    rw [Fintype.sum_sum_type]
    change (∑ _u : Unit, actualCarrierVector F x P C.packet.region H) +
      (∑ r : ActualCompactCorrectionRequest C, actualCarrierVector F x P (chosen r).packet.region H) = _
    simpa only [Fintype.sum_unique] using C.correctionChoices_exact_owner_vector hM hB route slot chosen H

/-- The correction route and every positive packet are constructed by the
two-axis theorem. Their uniform count is chosen before the physical guard,
regulated scale and source position. -/
theorem TwoAxisCondition.exists_normalized_compact_component_family
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (terminal g0 a : ℕ)
    (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ K : ℕ, ∀ {nearFactor gap padding extent pitch clearance componentSlot slots G B0 : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (B : HalfOpenLatticeBox 4)
      (C : ActualPrivateCompactComponent F x P (augmentedRoutingPeriod g0 terminal)
        padding extent pitch clearance B componentSlot)
      (R : ↥P) (slot : ActualCompactCorrectionRequest C → Fin slots) (movie : Fin 4) (p : Site 4),
      (∀ j, B.lower j < B.upper j) → (∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j) →
      CoordinateDistLE (5 * F.scale) B.lower p → (actualCoreCuts F x B).card ≤ 3 →
      componentSlot < slots → Function.Injective slot → (∀ r, componentSlot ≠ (slot r).val) →
      38 ≤ nearFactor → max extent (a * augmentedRoutingPeriod g0 terminal) ≤ clearance →
      max extent (a * augmentedRoutingPeriod g0 terminal) + 2 * paletteTubeRadius slots pitch clearance ≤ gap →
      (K : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch →
      g0 ≤ padding → padding ≤ gap → extent ≤ B0 → 2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0 →
      g0 ≤ G → G ≤ clearance → max extent (a * augmentedRoutingPeriod g0 terminal) + G ≤ gap →
      paletteTubeRadius slots pitch clearance + G ≤ gap →
      ∃ T : RelativeProtectedPacketFamily P movie (11 * F.scale)
          (max extent (a * augmentedRoutingPeriod g0 terminal)) pitch clearance,
        T.carrierCount ≤ 1 + (8 * (actualCoarseChartBound 4 3)^2) * K ∧
        (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < slots ∧ U.internal_margin = G ∧
          (U.slot = componentSlot ∨ ∃ r, U.slot = (slot r).val)) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        T.PhysicalDirectional F x p terminal g0 B0 G ∧
        ∀ H, actualCarrierVector F x P (T.positiveRegion.atAnchor p) H =
          actualCarrierVector F x P (runGeometryCells B) H := by
  have hMpos : 0 < augmentedRoutingPeriod g0 terminal := Nat.mul_pos hg0 ht
  obtain ⟨K, gen⟩ := exists_actual_compact_positive_correction_family hP
    (augmentedRoutingPeriod g0 terminal) a hMpos (lt_of_lt_of_le hg0 ha) haM hM
  refine ⟨K, ?_⟩
  intro nf gap padding extent pitch clearance componentSlot slots G B0 F x B C R slot movie p
    hB hgrid hnear hcuts hcoreSlot hslot hcore hfactor hclear hbudget hpitch hpad hpadgap hB0core hB0run hG hGclear hcut hgap
  have hroom : 2 * clearance + slots * pitch ≤ gap := by
    have hb := hbudget
    dsimp only [paletteTubeRadius] at hb
    omega
  obtain ⟨route, chosen, hchosen, _⟩ := gen F x B C R slot hB hgrid (by omega) (by omega) hroom hpitch
  exact C.exists_normalized_core_correction_family hM hB route slot chosen hchosen movie p hnear hcuts
    hcoreSlot hslot hcore hfactor hclear hbudget hg0 ht hpad ha hpadgap hB0core hB0run hG hGclear hcut hgap

end ContinuousRectangleTilings
