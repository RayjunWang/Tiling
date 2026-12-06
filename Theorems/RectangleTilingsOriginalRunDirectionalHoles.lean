import Theorems.RectangleTilingsActualJointPrivateSlots

/-!
# Directional holes for the original literal class runs

The lower normal endpoint is the bounded core's upper endpoint and the
upper normal endpoint is the assembled class endpoint. Actual source
padding therefore protects both. A positive protected face packet with
those literal endpoints inherits the complete directional hole predicate.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem VariableRunTemplate.rod_normal_lower {d M base h0 : ℕ} {C : AlignedAnchorClass d}
    (T : VariableRunTemplate C M base h0) (i : Fin d) :
    (T.rod i).lower i = (runGeometryBox C.origin T.core).upper i := by
  simp only [VariableRunTemplate.rod, runGeometryRod, runGeometryBox, Pi.add_apply, Pi.single_apply, if_true]

theorem VariableRunTemplate.rod_normal_upper {d M base h0 : ℕ} {C : AlignedAnchorClass d}
    (T : VariableRunTemplate C M base h0) (i : Fin d) :
    (T.rod i).upper i = C.assembledBox.upper i := by
  rw [T.rod_normal_length, T.rod_normal_lower]
  change C.origin i + (T.core i : ℤ) + ((M * T.tails i : ℕ) : ℤ) =
    C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ)
  rw [T.side_eq, Nat.cast_add]
  abel

theorem ActualAlignedFiber.original_run_actual_endpoint_avoidance
    {nearFactor gap reach margin meshBound M base h0 padding : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {R : Box 4} {phase : Offset R} {S : Finset (Site 4)} {chart : Finset (HalfOpenLatticeBox 4)}
    (T : ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S chart)
    (owner : Site 4)
    (howner : ∀ t : Offset T.family.count,
      periodicGridAnchor R phase (T.lower + offsetVector t) ∈ (F.boxAt x owner).cells)
    (hchart : nearbyAssignedBoxes F x 3 T.family.origin ⊆ chart)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (hreach : 7 * F.scale ≤ reach) (hnormal : margin + meshBound + 1 ≤ reach)
    (template : VariableRunTemplate T.family M base h0) (hpad : padding ≤ h0) (hmargin : padding ≤ margin) :
    ∀ i level, level ∈ actualEndpointLevels F x 3 T.family.origin i →
      (padding : ℤ) ≤ |(template.rod i).lower i - level| ∧
        (padding : ℤ) ≤ |(template.rod i).upper i - level| := by
  have hc := T.compact_core_actual_endpoint_avoidance owner howner hchart hmesh hscale hreach hnormal template hpad hmargin
  have ho := T.assembled_endpoints_avoid_actual_levels owner howner hmesh hscale hreach hnormal
  intro i level hl
  rw [template.rod_normal_lower, template.rod_normal_upper]
  have hp : (padding : ℤ) ≤ margin := by exact_mod_cast hmargin
  exact ⟨(hc i level hl).2, hp.trans (ho i level hl).2.le⟩

theorem BoundedActualRunPacketChoice.directional_fragment_of_normal_padding
    {nearFactor gap minimum extent pitch clearance slot K slots terminal g0 B0 G : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {run : Fin 4} {start finish : ℤ} {D E : HalfOpenLatticeBox 4}
    {active : Prop} {vector : HalfOpenLatticeBox 4 → RectangleChargeRing P}
    (C : BoundedActualRunPacketChoice F x P minimum extent pitch clearance anchor slot run start finish D E active vector K)
    (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (movie : Fin 4) (hg0 : 0 < g0) (hmin : g0 ≤ minimum)
    (hlong : (g0 : ℤ) ≤ finish - start) (hterminal : (terminal : ℤ) ∣ finish - start)
    (hpD : EndpointBoundaryPadded (D.lower run) (D.upper run) (g0 : ℤ) start ∧
      EndpointBoundaryPadded (D.lower run) (D.upper run) (g0 : ℤ) finish)
    (hpE : EndpointBoundaryPadded (E.lower run) (E.upper run) (g0 : ℤ) start ∧
      EndpointBoundaryPadded (E.lower run) (E.upper run) (g0 : ℤ) finish)
    (hB0 : 2 * extent ≤ B0) (hs : slot < slots) (hfactor : 18 ≤ nearFactor)
    (hG : g0 ≤ G) (hclear : G ≤ clearance) (hcut : extent + G ≤ gap)
    (hbudget : paletteTubeRadius slots pitch clearance + G ≤ gap)
    (k : Fin C.packet.packet.count) (owner : Site 4)
    (hne : ∃ z, z ∈ (C.packet.packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells) :
    DirectionalHoleAdmissible (F.boxAt x owner)
      (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)) movie terminal g0 B0 G
      (literalRunHoleKind movie run) := by
  obtain ⟨hwidth, hbound, hrun⟩ := C.owner_fragment_widths hD hE hg0 hmin hlong k owner hne
  have hg0' : (0 : ℤ) < g0 := by exact_mod_cast hg0
  have hside : (literalRunHoleKind movie run).sideCondition terminal B0
      (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)) := by
    have hb : ∀ i ≠ run,
        (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).upper i -
          (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).lower i ≤ (B0 : ℤ) := by
      intro i hi
      have hB : 2 * (extent : ℤ) ≤ B0 := by exact_mod_cast hB0
      exact (hbound i hi).trans hB
    by_cases hm : run = movie
    · rw [literalRunHoleKind, dif_pos hm]
      simpa only [hm] using hb
    · rw [literalRunHoleKind, dif_neg hm]
      exact ⟨by rwa [hrun], hb⟩
  refine ⟨?_, hwidth, hside, ?_⟩
  · intro i
    change (F.boxAt x owner).lower i ≤ max _ _ ∧ max _ _ ≤ min _ _ ∧ min _ _ ≤ (F.boxAt x owner).upper i
    have hw := hwidth i
    change (g0 : ℤ) ≤ min ((C.packet.packet.box k).upper i) ((F.boxAt x owner).upper i) -
      max ((C.packet.packet.box k).lower i) ((F.boxAt x owner).lower i) at hw
    exact ⟨le_max_right _ _, by omega, min_le_right _ _⟩
  · intro i
    by_cases hi : i = run
    · subst i
      have hpad : EndpointBoundaryPadded ((F.boxAt x owner).lower run) ((F.boxAt x owner).upper run) (g0 : ℤ) start ∧
          EndpointBoundaryPadded ((F.boxAt x owner).lower run) ((F.boxAt x owner).upper run) (g0 : ℤ) finish := by
        rcases C.fits k with hf | hf
        · rcases hf.intersecting_actual_owner hD hE owner hne with he | he
          · rwa [he]
          · rwa [he]
        · rcases hf.intersecting_actual_owner hE hD owner hne with he | he
          · rwa [he]
          · rwa [he]
      have hl := (C.literal k).1
      have hu := (C.literal k).2
      have hlo : (F.boxAt x owner).lower run ≤ (C.packet.packet.box k).lower run := by
        rcases hpad.1.1 with h | h <;> omega
      have hup : (C.packet.packet.box k).upper run ≤ (F.boxAt x owner).upper run := by
        rcases hpad.2.2 with h | h <;> omega
      change (max _ _ = _ ∨ _ ≤ max _ _ - _) ∧ (min _ _ = _ ∨ _ ≤ _ - min _ _)
      rw [max_eq_left hlo, min_eq_left hup, literalRunHoleKind_requiredGap_run]
      constructor
      · exact hpad.1.1.imp (fun h => hl.trans h) (fun h => by omega)
      · exact hpad.2.2.imp (fun h => hu.trans h) (fun h => by omega)
    · have hcross : ∀ (l : Fin C.packet.packet.count) j,
          (CoreRodPaletteKind.rod C.face run).IsCutAxis j →
          (C.packet.packet.box l).lower j ≤ C.packet.center j ∧ C.packet.center j ≤ (C.packet.packet.box l).upper j := by
        intro l j hj
        have hj' : j = C.face := hj
        subst j
        have hd := C.face_depths l
        have hapos : (0 : ℤ) ≤ minimum := Nat.cast_nonneg _
        constructor <;> omega
      have hgaps := C.packet.bounded_axis_fragment_boundary_gaps hs hfactor hclear hcut hbudget hcross k owner hne i hi
      have hreq : ((literalRunHoleKind movie run).requiredGap g0 G i : ℤ) ≤ G := by
        exact_mod_cast (literalRunHoleKind movie run).requiredGap_le_medium hG i
      exact ⟨hgaps.1.imp id (fun h => hreq.trans h), hgaps.2.imp id (fun h => hreq.trans h)⟩

end ContinuousRectangleTilings
