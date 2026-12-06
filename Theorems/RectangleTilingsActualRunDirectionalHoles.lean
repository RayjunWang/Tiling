import Theorems.RectangleTilingsActualCoreDirectionalHoles

/-!
# Literal normal endpoint gaps for actual correction runs

The private compact move stays in a genuine free atom in its moving
coordinate. Actual endpoint-plane separation transfers its old padding
from that atom to every real common routing owner.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem FiniteEndpointAtom.padded_point_in_owner {levels : Finset ℤ} {lo hi : ℤ}
    (atom : FiniteEndpointAtom levels lo hi) (a b point : ℤ) (minimum padding gap : ℕ)
    (ha : a ∈ levels) (hb : b ∈ levels) (hcover : a ≤ lo ∧ hi ≤ b)
    (hpad : EndpointBoundaryPadded lo hi (padding : ℤ) point)
    (hmin : minimum ≤ padding) (hgap : minimum ≤ gap)
    (hsep : ∀ u ∈ levels, ∀ v ∈ levels, u ≠ v → (gap : ℤ) < |u - v|) :
    EndpointBoundaryPadded a b (minimum : ℤ) point := by
  have hp : (0 : ℤ) ≤ padding := Nat.cast_nonneg _
  have hm : (minimum : ℤ) ≤ padding := by exact_mod_cast hmin
  have hg : (minimum : ℤ) ≤ gap := by exact_mod_cast hgap
  have hpoint : lo ≤ point ∧ point ≤ hi := by
    rcases hpad.1 with h | h <;> rcases hpad.2 with h' | h' <;> constructor <;> omega
  constructor
  · by_cases he : a = lo
    · rcases hpad.1 with h | h
      · exact Or.inl (h.trans he.symm)
      · exact Or.inr (by omega)
    · right
      have hs := hsep a ha lo atom.lower_mem he
      rw [abs_of_nonpos (by omega)] at hs
      omega
  · by_cases he : b = hi
    · rcases hpad.2 with h | h
      · exact Or.inl (h.trans he.symm)
      · exact Or.inr (by omega)
    · right
      have hs := hsep b hb hi atom.upper_mem he
      rw [abs_of_nonneg (by omega)] at hs
      omega

namespace ActualPrivateCompactComponent

variable {nearFactor gap M padding extent pitch clearance componentSlot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}

theorem commonSlot_full_stratum_interval
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (hB : ∀ j, B.lower j < B.upper j) (i : Fin 4) (hD : 0 < (C.placement.move i).distance)
    (E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis) :
    E.val.lower (C.placement.move i).axis ≤ C.stratum.box.lower (C.placement.move i).axis ∧
      C.stratum.box.upper (C.placement.move i).axis ≤ E.val.upper (C.placement.move i).axis := by
  let move := C.placement.move i
  have hw : move.hull.lower move.axis < move.hull.upper move.axis := by
    have he := C.placement.move_base_width i move.axis
    have hp := hB move.axis
    have hd : (0 : ℤ) ≤ move.distance := Nat.cast_nonneg _
    simp only [SignedCompactMove.hull, compactRelocationHull, HalfOpenLatticeBox.axisSlab, Function.update_self]
    change move.base.upper move.axis - move.base.lower move.axis = _ at he
    omega
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp E.property
  have hzW := ((mem_literalSliceBox move.hull move.axis (move.hull.lower move.axis)
    ⟨le_rfl, hw⟩ z).mp ((mem_runGeometryCells _ _).mp hz)).1
  have hzS : z ∈ C.stratum.box.cells := by
    intro j
    have hn := C.placement.sweep i j
    exact ⟨hn.1.trans (hzW j).1, (hzW j).2.trans_le hn.2.2⟩
  exact C.stratum.full_normal_owner_interval _ (C.move_axis_free i hD)
    (Finset.mem_image.mpr ⟨z, (mem_runGeometryCells _ _).mpr hzS, he⟩)

theorem commonSlot_endpoint_padding
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (hB : ∀ j, B.lower j < B.upper j) (i : Fin 4) (hD : 0 < (C.placement.move i).distance)
    (endpoint : Bool) (E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis)
    (minimum : ℕ) (hnear : 6 ≤ nearFactor) (hmin : minimum ≤ padding) (hgap : minimum ≤ gap) :
    EndpointBoundaryPadded (E.val.lower (C.placement.move i).axis) (E.val.upper (C.placement.move i).axis)
      (minimum : ℤ) (((C.placement.move i).endpointRun endpoint).lower (C.placement.move i).axis) ∧
    EndpointBoundaryPadded (E.val.lower (C.placement.move i).axis) (E.val.upper (C.placement.move i).axis)
      (minimum : ℤ) (((C.placement.move i).endpointRun endpoint).upper (C.placement.move i).axis) := by
  let run := (C.placement.move i).axis
  have hfree := C.move_axis_free i hD
  have atom := C.stratum.free_atom run hfree
  have hchart := C.move_commonSlot_mem_chart i hB E
  have hl : E.val.lower run ∈ actualEndpointLevels F x 3 B.lower run :=
    (mem_actualEndpointLevels F x 3 B.lower run _).mpr ⟨_, hchart, Or.inl rfl⟩
  have hu : E.val.upper run ∈ actualEndpointLevels F x 3 B.lower run :=
    (mem_actualEndpointLevels F x 3 B.lower run _).mpr ⟨_, hchart, Or.inr rfl⟩
  have hcover := C.commonSlot_full_stratum_interval hB i hD E
  have hpad := C.placement.correction_padded i endpoint run
  have hsep : ∀ u ∈ actualEndpointLevels F x 3 B.lower run, ∀ v ∈ actualEndpointLevels F x 3 B.lower run,
      u ≠ v → (gap : ℤ) < |u - v| :=
    fun _ hu _ hv hn => actualEndpointLevels_separated F x 3 B.lower hnear run hu hv hn
  exact ⟨atom.padded_point_in_owner _ _ _ minimum padding gap hl hu hcover hpad.1 hmin hgap hsep,
    atom.padded_point_in_owner _ _ _ minimum padding gap hl hu hcover hpad.2 hmin hgap hsep⟩

end ActualPrivateCompactComponent

theorem SignedCompactMove.endpointRun_width {d : ℕ} (move : SignedCompactMove d) (endpoint : Bool) :
    (move.endpointRun endpoint).upper move.axis - (move.endpointRun endpoint).lower move.axis = (move.distance : ℤ) := by
  simp [SignedCompactMove.endpointRun, compactRelocationRun, HalfOpenLatticeBox.axisSlab]

theorem ActualCompactCorrectionChoice.normal_endpoint_padding
    {nearFactor gap M padding extent pitch clearance componentSlot a K : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (r : ActualCompactCorrectionRequest C) (slot : ℕ)
    (chosen : ActualCompactCorrectionChoice C hM route a K r slot)
    (minimum : ℕ) (hg0 : 0 < minimum) (hpad : minimum ≤ padding) (hgap : minimum ≤ gap)
    (hnear : 6 ≤ nearFactor) (k : Fin chosen.packet.packet.count) (owner : Site 4)
    (hne : ∃ z, z ∈ (chosen.packet.packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells) :
    let move := C.placement.move r.1
    EndpointBoundaryPadded ((F.boxAt x owner).lower move.axis) ((F.boxAt x owner).upper move.axis)
      (minimum : ℤ) ((move.endpointRun r.2.1).lower move.axis) ∧
    EndpointBoundaryPadded ((F.boxAt x owner).lower move.axis) ((F.boxAt x owner).upper move.axis)
      (minimum : ℤ) ((move.endpointRun r.2.1).upper move.axis) := by
  let move := C.placement.move r.1
  have hB (i : Fin 4) : B.lower i < B.upper i := by
    have hp := C.original_minimum i
    have hg : (0 : ℤ) < minimum := by exact_mod_cast hg0
    have hh : (minimum : ℤ) ≤ padding := by exact_mod_cast hpad
    omega
  obtain ⟨d, hd, _⟩ := nearbyAssignedBoxes_site_witness F x 3 B.lower (C.move_commonSlot_mem_chart r.1 hB r.2.2.1)
  obtain ⟨e, he, _⟩ := nearbyAssignedBoxes_site_witness F x 3 B.lower (C.move_commonSlot_mem_chart r.1 hB r.2.2.2)
  have hPair : F.boxAt x owner = r.2.2.1.val ∨ F.boxAt x owner = r.2.2.2.val := by
    rcases chosen.fits k with hf | hf
    · exact hf.intersecting_actual_owner ⟨d, hd⟩ ⟨e, he⟩ owner hne
    · exact (hf.intersecting_actual_owner ⟨e, he⟩ ⟨d, hd⟩ owner hne).symm
  have hD : 0 < move.distance := by
    obtain ⟨z, hz, _⟩ := hne
    have hz' : (chosen.packet.packet.box k).lower move.axis ≤ z move.axis ∧
        z move.axis < (chosen.packet.packet.box k).upper move.axis := hz move.axis
    have hl : (chosen.packet.packet.box k).lower move.axis = (move.endpointRun r.2.1).lower move.axis := (chosen.literal k).1
    have hu : (chosen.packet.packet.box k).upper move.axis = (move.endpointRun r.2.1).upper move.axis := (chosen.literal k).2
    have hw := move.endpointRun_width r.2.1
    have hp : (0 : ℤ) < move.distance := by omega
    exact_mod_cast hp
  rcases hPair with ho | ho
  · rw [ho]
    exact C.commonSlot_endpoint_padding hB r.1 hD r.2.1 r.2.2.1 minimum hnear hpad hgap
  · rw [ho]
    exact C.commonSlot_endpoint_padding hB r.1 hD r.2.1 r.2.2.2 minimum hnear hpad hgap

theorem DirectionalHoleKind.sideCondition_mono_bound {movie : Fin 4}
    (kind : DirectionalHoleKind movie) {M B0 B1 : ℕ} (hB : B0 ≤ B1)
    (B : HalfOpenLatticeBox 4) (h : kind.sideCondition M B0 B) : kind.sideCondition M B1 B := by
  have hb : (B0 : ℤ) ≤ B1 := by exact_mod_cast hB
  cases kind with
  | bounded => exact fun i => (h i).trans hb
  | movieLong => exact fun i hi => (h i hi).trans hb
  | baseRun axis haxis => exact ⟨h.1, fun i hi => (h.2 i hi).trans hb⟩

theorem literalRunHoleKind_requiredGap_run (movie run : Fin 4) (g0 G : ℕ) :
    (literalRunHoleKind movie run).requiredGap g0 G run = g0 := by
  by_cases h : run = movie
  · rw [literalRunHoleKind, dif_pos h]
    simp [DirectionalHoleKind.requiredGap, h]
  · rw [literalRunHoleKind, dif_neg h]
    simp [DirectionalHoleKind.requiredGap, h]

theorem ActualCompactCorrectionChoice.directional_fragment
    {nearFactor gap g0 terminal padding extent pitch clearance componentSlot a K slots B0 G : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P (augmentedRoutingPeriod g0 terminal)
      padding extent pitch clearance B componentSlot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (r : ActualCompactCorrectionRequest C) (slot : Fin slots)
    (chosen : ActualCompactCorrectionChoice C hM route a K r slot.val)
    (movie : Fin 4) (owner : Site 4) (k : Fin chosen.packet.packet.count)
    (hne : ∃ z, z ∈ (chosen.packet.packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells)
    (hg0 : 0 < g0) (ht : 0 < terminal) (hpad : g0 ≤ padding) (ha : g0 ≤ a)
    (hpadgap : padding ≤ gap) (hB0 : 2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0)
    (hfactor : 18 ≤ nearFactor) (hG : g0 ≤ G) (hclear : G ≤ clearance)
    (hcut : a * augmentedRoutingPeriod g0 terminal + G ≤ gap)
    (hbudget : paletteTubeRadius slots pitch clearance + G ≤ gap) :
    DirectionalHoleAdmissible (F.boxAt x owner)
      (literalBoxIntersection (chosen.packet.packet.box k) (F.boxAt x owner))
      movie terminal g0 B0 G (literalRunHoleKind movie (C.placement.move r.1).axis) := by
  obtain ⟨hwidth, hside⟩ := ActualCompactCorrectionChoice.terminal_fragment_widths C hM route r slot chosen
    hg0 ht hpad ha k owner movie hne
  have hg0' : (0 : ℤ) < g0 := by exact_mod_cast hg0
  refine ⟨?_, hwidth, (literalRunHoleKind movie (C.placement.move r.1).axis).sideCondition_mono_bound hB0 _ hside, ?_⟩
  · intro i
    change (F.boxAt x owner).lower i ≤ max _ _ ∧ max _ _ ≤ min _ _ ∧ min _ _ ≤ (F.boxAt x owner).upper i
    have hw : (g0 : ℤ) ≤ min ((chosen.packet.packet.box k).upper i) ((F.boxAt x owner).upper i) -
      max ((chosen.packet.packet.box k).lower i) ((F.boxAt x owner).lower i) := hwidth i
    exact ⟨le_max_right _ _, by omega, min_le_right _ _⟩
  · intro i
    let move := C.placement.move r.1
    by_cases hi : i = move.axis
    · subst i
      have hp := ActualCompactCorrectionChoice.normal_endpoint_padding C hM route r slot.val chosen g0 hg0 hpad
        (hpad.trans hpadgap) (by omega) k owner hne
      change EndpointBoundaryPadded ((F.boxAt x owner).lower move.axis) ((F.boxAt x owner).upper move.axis)
        (g0 : ℤ) ((move.endpointRun r.2.1).lower move.axis) ∧
        EndpointBoundaryPadded ((F.boxAt x owner).lower move.axis) ((F.boxAt x owner).upper move.axis)
        (g0 : ℤ) ((move.endpointRun r.2.1).upper move.axis) at hp
      have hl : (chosen.packet.packet.box k).lower move.axis = (move.endpointRun r.2.1).lower move.axis := (chosen.literal k).1
      have hu : (chosen.packet.packet.box k).upper move.axis = (move.endpointRun r.2.1).upper move.axis := (chosen.literal k).2
      have hlo : (F.boxAt x owner).lower move.axis ≤ (chosen.packet.packet.box k).lower move.axis := by
        rcases hp.1.1 with h | h <;> omega
      have hup : (chosen.packet.packet.box k).upper move.axis ≤ (F.boxAt x owner).upper move.axis := by
        rcases hp.2.2 with h | h <;> omega
      change (max _ _ = _ ∨ _ ≤ max _ _ - _) ∧ (min _ _ = _ ∨ _ ≤ _ - min _ _)
      rw [max_eq_left hlo, min_eq_left hup]
      rw [literalRunHoleKind_requiredGap_run]
      constructor
      · rcases hp.1.1 with h | h
        · exact Or.inl (hl.trans h)
        · exact Or.inr (by omega)
      · rcases hp.2.2 with h | h
        · exact Or.inl (hu.trans h)
        · exact Or.inr (by omega)
    · have hcross : ∀ (l : Fin chosen.packet.packet.count) j,
          (CoreRodPaletteKind.rod chosen.face move.axis).IsCutAxis j →
          (chosen.packet.packet.box l).lower j ≤ chosen.packet.center j ∧
            chosen.packet.center j ≤ (chosen.packet.packet.box l).upper j := by
        intro l j hj
        have hj' : j = chosen.face := hj
        subst j
        have hd := chosen.face_depths l
        have hapos : (0 : ℤ) ≤ a := Nat.cast_nonneg _
        constructor <;> omega
      have hgaps := chosen.packet.bounded_axis_fragment_boundary_gaps slot.isLt hfactor hclear hcut hbudget hcross
        k owner hne i hi
      have hreq : ((literalRunHoleKind movie move.axis).requiredGap g0 G i : ℤ) ≤ G := by
        exact_mod_cast (literalRunHoleKind movie move.axis).requiredGap_le_medium hG i
      exact ⟨hgaps.1.imp id (fun h => hreq.trans h), hgaps.2.imp id (fun h => hreq.trans h)⟩

end ContinuousRectangleTilings
