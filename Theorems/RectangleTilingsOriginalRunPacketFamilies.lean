import Theorems.RectangleTilingsOriginalRunOwnerGeometry

/-!
# Uniform normalized positive families for original run transfers

A genuine nonzero common-interval route edge and its actual negative owner
give the physical private packet. The original interval is unchanged; the
terminal hole uses the original designated run kind. Count is fixed from
the finite weight alphabet before the guard, coarse scale and positions.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem RelativeRunRouting.actual_signed_weight_mem_catalogue
    {nearFactor gap : ℕ} {P : Finset (Box 4)} {run : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P run M A window N) (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (source : Site 4) (hreal : data.IsRealized F x source)
    (hP : TwoAxisCondition P) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (D E : Fin data.count) (negative : Bool) :
    signedRunTransfer negative ((data.routing F x source hreal).weight D E) ∈
      normalizedActualRunWeightCatalogue P run M A := by
  apply signed_normalizedActualRunWeightCatalogue_mem
  rw [data.routing_weight]
  exact hP.normalized_run_catalogue_closed run M A hMpos hM (Fin.removeNth run source) (data.weights_mem D E)

theorem RelativeRunRouting.actual_weight_ne_zero
    {nearFactor gap : ℕ} {P : Finset (Box 4)} {run : Fin 4} {M A window N : ℕ}
    (data : RelativeRunRouting P run M A window N) (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (source : Site 4) (hreal : data.IsRealized F x source)
    (D E : Fin data.count) (hne : data.weight D E ≠ 0) :
    (data.routing F x source hreal).weight D E ≠ 0 := by
  rw [data.routing_weight]
  intro he
  apply hne
  apply chargeShift_injective (deleteAxisPalette P run) (Fin.removeNth run source)
  exact he.trans (map_zero _).symm

theorem TwoAxisCondition.exists_normalized_original_run_family
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (run : Fin 4) (terminal g0 a : ℕ)
    (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal)
    (W : Finset (RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P run))) :
    ∃ K : ℕ, ∀ {nearFactor gap slots pitch clearance G extent B0 : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4)
      (B : HalfOpenLatticeBox 4) {V : Type} [Fintype V] (owner : V → HalfOpenLatticeBox 4)
      (route : CommonIntervalOwnerRouting F x P B run owner) (D E : V),
      route.weight D E ≠ 0 → NegativeOwnerAtZero run ((owner D).translate (-p)) ((owner E).translate (-p)) →
      ∀ c, c ∈ W → -c ∈ W → ∀ (L : ℕ) (hL : augmentedRoutingPeriod g0 terminal ∣ L),
      0 < L → B.upper run = B.lower run + (L : ℤ) → ∀ slot : Fin slots,
      18 ≤ nearFactor → a * augmentedRoutingPeriod g0 terminal ≤ extent →
      a * augmentedRoutingPeriod g0 terminal ≤ gap → 2 * clearance + slots * pitch ≤ gap →
      (K : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch →
      2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0 → g0 ≤ G → G ≤ clearance →
      a * augmentedRoutingPeriod g0 terminal + G ≤ gap → paletteTubeRadius slots pitch clearance + G ≤ gap →
      (EndpointBoundaryPadded ((owner D).lower run) ((owner D).upper run) (g0 : ℤ) (B.lower run) ∧
        EndpointBoundaryPadded ((owner D).lower run) ((owner D).upper run) (g0 : ℤ) (B.upper run)) →
      (EndpointBoundaryPadded ((owner E).lower run) ((owner E).upper run) (g0 : ℤ) (B.lower run) ∧
        EndpointBoundaryPadded ((owner E).lower run) ((owner E).upper run) (g0 : ℤ) (B.upper run)) →
      ∀ movie : Fin 4,
      ∃ T : RelativeProtectedPacketFamily P movie (11 * F.scale) extent pitch clearance,
        T.carrierCount ≤ K ∧
        (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot = slot.val ∧ U.internal_margin = G) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        T.PhysicalDirectional F x p terminal g0 B0 G ∧
        ∀ H, actualCarrierVector F x P (T.positiveRegion.atAnchor p) H =
          faceOwnerCharge (owner E) (owner D) H
            (projectedRunChargeMap P run (augmentedRoutingPeriod g0 terminal)
              (fun R hR => hM R hR run) (B.lower run) L hL c) := by
  have hMpos : 0 < augmentedRoutingPeriod g0 terminal := Nat.mul_pos hg0 ht
  obtain ⟨K, gen⟩ := hP.exists_privateRoutedEdgePalette_bound run (augmentedRoutingPeriod g0 terminal)
    a hMpos (lt_of_lt_of_le hg0 ha) haM hM W
  refine ⟨K, ?_⟩
  intro nf gap slots pitch clearance G extent B0 F x p B V _ owner route D E hDE hnegative c hc hnc
    L hL hLpos hend slot hfactor hextent hsmall hroom hpitch hB0 hG hclear hcut hgap hpD hpE movie
  have hheight : B.lower run < B.upper run := by
    rw [hend]
    exact lt_add_of_pos_right _ (by exact_mod_cast hLpos)
  obtain ⟨_, u, _, v, _, _, hu, hv⟩ := route.adjacent D E hDE (B.lower run) le_rfl hheight
  have hD : ∃ u, F.boxAt x u = owner D := ⟨u, hu⟩
  have hE : ∃ u, F.boxAt x u = owner E := ⟨v, hv⟩
  have howners := negative_owner_face_owners_in_chart_three F x p hD hE hnegative
  have hnear : 1 ≤ nf * F.scale := by have hs := F.scale_pos; nlinarith
  obtain ⟨face, hface, raw, hcount, hliteral, hwidth, hdepth, hfits, hinternal, hcharge⟩ :=
    gen F x p B owner route D E hDE howners.1 howners.2 c hc hnc L hL hLpos hend hnear hsmall hroom hpitch slot
  let vector := fun H => faceOwnerCharge (owner E) (owner D) H
    (projectedRunChargeMap P run (augmentedRoutingPeriod g0 terminal) (fun R hR => hM R hR run) (B.lower run) L hL c)
  let choice : BoundedActualRunPacketChoice F x P a (a * augmentedRoutingPeriod g0 terminal) pitch clearance
      p slot.val run (B.lower run) (B.upper run) (owner D) (owner E) True vector K := {
    face := face
    face_ne := hface
    packet := raw
    count_le := hcount
    literal := fun k => ⟨(hliteral k).1, (hliteral k).2.trans hend.symm⟩
    transverse_width := hwidth
    face_depths := hdepth
    fits := hfits
    internal_margin := G
    internal_separated := hinternal
    inactive_empty := fun hn => False.elim (hn trivial)
    charge := hcharge }
  let packet (_u : Unit) : ActualProtectedPositivePacket F x P 8 11 extent pitch clearance p slot.val (.rod face run) :=
    (raw.enlarge_neighborhood (A' := 8) (R' := 11) (by decide) (by decide)).enlarge_extent hextent
  let kind (_u : Unit) (_k : Fin (packet ()).packet.count) : DirectionalHoleKind movie := literalRunHoleKind movie run
  have hsep (_u : Unit) : Pairwise fun k l =>
      ((packet ()).packet.box k).SeparatedBy ((packet ()).packet.box l) (G : ℤ) := hinternal
  have hd : Pairwise fun u v : Unit => Disjoint (packet u).region (packet v).region := by
    intro u v hne
    exact False.elim (hne (Subsingleton.elim _ _))
  let T := normalizeActualProtectedFamily packet movie kind hsep hd
  refine ⟨T, ?_, normalizeActualProtectedFamily_centers packet movie kind hsep hd, ?_, ?_, ?_, ?_⟩
  · rw [normalizeActualProtectedFamily_count packet movie kind hsep hd (by intro u v _; exact Subsingleton.elim _ _)]
    simpa only [Fintype.sum_unique] using hcount
  · intro U hU
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨trivial, rfl, rfl⟩
  · intro U hU V hV _
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hV
    exact congrArg (normalizedActualPacket packet movie kind hsep) (Subsingleton.elim u v)
  · have hMle : g0 ≤ augmentedRoutingPeriod g0 terminal := by
      unfold augmentedRoutingPeriod
      nlinarith
    have hlongNat := hMle.trans (Nat.le_of_dvd hLpos hL)
    have hlong : (g0 : ℤ) ≤ B.upper run - B.lower run := by
      have hn : (g0 : ℤ) ≤ L := by exact_mod_cast hlongNat
      rw [hend]
      omega
    have hterminal : (terminal : ℤ) ∣ B.upper run - B.lower run := by
      rw [hend, add_sub_cancel_left]
      exact_mod_cast (dvd_mul_left terminal g0).trans hL
    apply normalizeActualProtectedFamily_directional packet movie kind hsep hd
    intro _ k ownerRef hne
    exact choice.directional_fragment_of_normal_padding hD hE movie hg0 ha hlong hterminal hpD hpE hB0
      slot.isLt hfactor hG hclear hcut hgap k ownerRef hne
  · intro H
    rw [normalizeActualProtectedFamily_vector packet movie kind hsep hd]
    simpa only [Fintype.sum_unique] using hcharge H

end ContinuousRectangleTilings
