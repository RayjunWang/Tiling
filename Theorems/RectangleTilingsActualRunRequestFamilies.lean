import Theorems.RectangleTilingsActualRunRequestGeometry

/-!
# Positive families for every actual original-run request

The actual selected edge fixes both physical owners and its unchanged
normal interval. Genuine source padding supplies the terminal endpoint
guards. A uniform finite weight alphabet chooses the packet count before
the physical guard and positions, and the reserved run decoration fixes
its actual private slot.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_actual_original_run_request_family
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (terminal g0 a A : ℕ)
    (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ K : ℕ, ∀ {nearFactor gap extent pitch clearance colors G B0 reach margin meshBound base h0 window N components : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4)
      (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
      (selected : WholeClassSelectorFamily P R (augmentedRoutingPeriod g0 terminal) base h0 A window N)
      (_hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
      (x : FreeBinaryShift 4) (r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x)
      (negative : Bool) (color : ℕ → ℕ)
      (_hcolorBound : ∀ k ∈ jointPalettePotentialRequests F R reach margin components (actualCoarseChartBound 4 3) x r.1,
        color k < colors),
      (∀ j, (R j : ℕ) ≤ meshBound) → meshBound ≤ F.scale →
      7 * F.scale ≤ reach → margin ≤ F.scale →
      base + augmentedRoutingPeriod g0 terminal + h0 ≤ 3 * F.scale → g0 ≤ h0 → g0 ≤ margin →
      18 ≤ nearFactor → a * augmentedRoutingPeriod g0 terminal ≤ extent →
      a * augmentedRoutingPeriod g0 terminal ≤ gap → 2 * clearance + (3 * colors) * pitch ≤ gap →
      (K : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch →
      2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0 → g0 ≤ G → G ≤ clearance →
      a * augmentedRoutingPeriod g0 terminal + G ≤ gap → paletteTubeRadius (3 * colors) pitch clearance + G ≤ gap →
      ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale) extent pitch clearance,
        T.carrierCount ≤ K ∧
        (∀ center ∈ T.centers, ∀ i, r.1 i + center i ∈ actualEndpointLevels F x 8 r.1 i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
          U.slot = 3 * color (decoratedPaletteCode r.2.val
            (Sum.inr (Sum.inl ()) : JointPaletteDecoration components (actualCoarseChartBound 4 3))) + 1) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        T.PhysicalDirectional F x r.1 terminal g0 B0 G ∧
        ∀ H, T.positiveRegion.normalizedVector F x r.1 H = originalRunCodeTarget selected hM negative x r.1 r.2.val H := by
  have hMg : 0 < augmentedRoutingPeriod g0 terminal := Nat.mul_pos hg0 ht
  have haxis (i : Fin 4) := hP.exists_normalized_original_run_family i terminal g0 a hg0 ht ha haM hM
    (normalizedActualRunWeightCatalogue P i (augmentedRoutingPeriod g0 terminal) A)
  choose K gen using haxis
  refine ⟨∑ i, K i, ?_⟩
  intro nf gap extent pitch clearance colors G B0 reach margin meshBound base h0 window N components
    F R hexcl selected hvalid x r negative color hcolorBound hmesh hscale hreach hmarginScale hcore hpad hmargin
    hfactor hextent hsmall hroom hpitch hB0 hG hGclear hcut hgap
  have hreachMesh : 2 * meshBound ≤ reach := by nlinarith
  have hmeshScale : ∀ j, (R j : ℕ) ≤ F.scale := fun j => (hmesh j).trans hscale
  let e := runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreachMesh hmeshScale hvalid r
  obtain ⟨c, hd, hsource, hphase, hrank, hdesc⟩ :=
    run_request_equiv_represents F margin selected x hexcl hmesh hreachMesh hmeshScale hvalid r
  have hs : selected c.sourcePhase c.rank x (r.1 + c.source.lower) = some e.data := by
    rw [← hsource, ← hphase, ← hrank]
    exact e.selected_eq
  have hactive : c.IsChosenActiveEdge (some e.data) := by
    obtain ⟨_, c', hd', ha⟩ := (mem_chosenActiveRunRequests_iff F margin selected x r.1 r.2.val).mp r.2.property
    have hec : c' = c := Option.some.inj (hd'.symm.trans hd)
    subst c'
    rw [hs] at ha
    exact ha
  have hreal : e.data.IsRealized F margin hexcl x e.source := by
    have hv := hvalid e.phase e.rank x e.source
    rw [e.selected_eq] at hv
    exact hv.1
  have hf : ((e.data.route e.edge.axis e.edge.active).owner e.edge.fromIndex).translate e.source = c.fromOwner.translate r.1 :=
    congrArg (fun k => k.2.1) hdesc
  have ht' : ((e.data.route e.edge.axis e.edge.active).owner e.edge.toIndex).translate e.source = c.toOwner.translate r.1 :=
    congrArg (fun k => k.2.2) hdesc
  have hmatch : c.MatchesSelectedEdge e.data e.edge := by
    apply c.matches_selected_edge_of_descriptor e.data hactive e.edge r.1
    · exact (congrArg Prod.fst hdesc).symm
    · rw [← hsource]; exact hf
    · rw [← hsource]; exact ht'
    · exact e.nonzero
  let data := e.data.route e.edge.axis e.edge.active
  let B := data.region.translate e.source
  let owner := fun v : Fin data.count => (data.owner v).translate e.source
  let route := data.routing F x e.source (hreal.2 e.edge.axis e.edge.active)
  have hn : route.weight e.edge.fromIndex e.edge.toIndex ≠ 0 :=
    data.actual_weight_ne_zero F x e.source (hreal.2 e.edge.axis e.edge.active) _ _ e.nonzero
  have hnegative : NegativeOwnerAtZero e.edge.axis ((owner e.edge.fromIndex).translate (-r.1))
      ((owner e.edge.toIndex).translate (-r.1)) := by
    change NegativeOwnerAtZero e.edge.axis
      ((((e.data.route e.edge.axis e.edge.active).owner e.edge.fromIndex).translate e.source).translate (-r.1))
      ((((e.data.route e.edge.axis e.edge.active).owner e.edge.toIndex).translate e.source).translate (-r.1))
    rw [hf, ht', HalfOpenLatticeBox.translate_neg_cancel, HalfOpenLatticeBox.translate_neg_cancel]
    exact hmatch.2.2.2.2
  let L := augmentedRoutingPeriod g0 terminal * e.data.template.tails e.edge.axis
  have hLpos : 0 < L := Nat.mul_pos hMg (Nat.pos_of_ne_zero e.edge.active)
  have hend : B.upper e.edge.axis = B.lower e.edge.axis + (L : ℤ) := by
    have hh := e.data.template.rod_normal_length e.edge.axis
    rw [← e.data.rod_eq e.edge.axis e.edge.active] at hh
    change e.source e.edge.axis + data.region.upper e.edge.axis =
      e.source e.edge.axis + data.region.lower e.edge.axis + (L : ℤ)
    dsimp only [data, L]
    omega
  let weight := signedRunTransfer negative (route.weight e.edge.fromIndex e.edge.toIndex)
  have hw := data.actual_signed_weight_mem_catalogue F x e.source (hreal.2 e.edge.axis e.edge.active) hP hMg hM
    e.edge.fromIndex e.edge.toIndex negative
  have hnweight := normalizedActualRunWeightCatalogue_neg_closed P e.edge.axis (augmentedRoutingPeriod g0 terminal) A hw
  have hpD := e.data.actual_run_owner_padding F x hexcl e.source hreal hmesh hscale hreach hmarginScale
    hMg hcore hpad hmargin e.edge.axis e.edge.active e.edge.fromIndex
  have hpE := e.data.actual_run_owner_padding F x hexcl e.source hreal hmesh hscale hreach hmarginScale
    hMg hcore hpad hmargin e.edge.axis e.edge.active e.edge.toIndex
  have hcode := (mem_chosenActiveRunRequests_iff F margin selected x r.1 r.2.val).mp r.2.property |>.1
  let request := decoratedPaletteCode r.2.val (Sum.inr (Sum.inl ()) : JointPaletteDecoration components (actualCoarseChartBound 4 3))
  have hrequest : request ∈ jointPalettePotentialRequests F R reach margin components (actualCoarseChartBound 4 3) x r.1 :=
    mem_jointPalettePotentialRequests F R reach margin x r.1 hcode _
  let slot := privateSlotForRequest _ color colors hcolorBound ⟨request, hrequest⟩
  have hKi : K e.edge.axis ≤ ∑ i, K i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hpitchi : (K e.edge.axis : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hKi) (Nat.cast_nonneg _)).trans hpitch
  obtain ⟨T, hTcount, hTreal, hTmeta, hTslot, hTphysical, hTvector⟩ :=
    gen e.edge.axis F x r.1 B owner route e.edge.fromIndex e.edge.toIndex hn hnegative weight hw hnweight
      L (dvd_mul_right _ _) hLpos hend slot hfactor hextent hsmall hroom hpitchi hB0 hG hGclear hcut hgap hpD hpE 3
  refine ⟨T, hTcount.trans hKi, hTreal, ?_, hTslot, hTphysical, ?_⟩
  · intro U hU
    obtain ⟨hproper, hslot, hguard⟩ := hTmeta U hU
    refine ⟨hproper, by rw [hslot]; exact slot.isLt, hguard, ?_⟩
    exact hslot
  · intro H
    change chargeShift P (-r.1) (actualCarrierVector F x P (T.positiveRegion.atAnchor r.1) (H.translate r.1)) = _
    rw [hTvector]
    dsimp only [weight, route]
    rw [RelativeRunRouting.routing_weight]
    change chargeShift P (-r.1) (e.ownerVector hM negative (H.translate r.1)) = _
    have hh := original_request_vector_eq_target F margin selected x hexcl hmesh hreachMesh hmeshScale hvalid hM negative r (H.translate r.1)
    simp only [HalfOpenLatticeBox.translate_neg_cancel] at hh
    rw [hh, chargeShift_cancel]

end ContinuousRectangleTilings
