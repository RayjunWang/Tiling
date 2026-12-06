import Theorems.RectangleTilingsWidthFirstLateBufferedMovieSchedule
import Theorems.RectangleTilingsNonspanningRunSourcePorts

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section
namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_uniformProtectedMovieSchedule_beforeGap_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ sourceFloor : ℕ,
    ∃ runSide K sideBound : ℕ, sourceFloor ≤ runSide ∧ 0 < runSide ∧
    ∀ gapFloor : ℕ, ∃ groupBound : ℕ,
    ∀ eventFloor bottom topFloor : ℕ, ∀ physicalFloor : ℕ → ℕ,
    ∃ g0 runPad oldSide oldBound : ℕ,
      0 < g0 ∧ physicalFloor runSide ≤ g0 ∧ runSide ≤ g0 ∧ bottom < g0 ∧ topFloor + (M : ℕ) ≤ g0 ∧
      eventFloor ≤ runPad ∧
    ∀ guard buffer : ℕ, 0 < buffer → ∃ baseMinimum : ℕ,
    ∀ (countBound B0 basePadding _margin length gap collar : ℕ) (work : ℕ → ℕ),
      baseMinimum ≤ basePadding → collar ≤ gap → (M : ℕ) ∣ collar → 0 < length →
      (M : ℕ) ∣ length → 0 < gap → Monotone work →
    let maxWidth := eventClusterWorkBound B0 (runPad + collar) M work (3 * countBound)
    let expansion := B0 + 2 * basePadding + (M : ℕ)
    ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] (A : HalfOpenLatticeBox 4) (I : Finset ι)
      (B : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie),
    I.card ≤ countBound → (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0 →
    ∃ top : ℕ, topFloor ≤ top ∧ top < topFloor + (M : ℕ) ∧
    ∃ S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound
      maxWidth expansion oldSide oldBound,
    S.padding = runPad ∧ S.recodingHeight = collar ∧
    ∃ W : ScheduledMovieRealization S,
      W.expansion = expansion ∧ W.minSide = runSide ∧ W.portBound = 2 * K ∧
      ∀ r : PhysicalRunIndex I kind,
        ∃ R : ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val
          M bottom top W.expansion W.minSide W.portBound buffer (S.band (S.assign r))
          (runTowardCollector (S.band (S.assign r)) S.time.lo),
        W.packet r = R.packet ∧
        (∀ p j, j ≠ (physicalRunAxis r).val →
          (R.packet.port p).upper j - (R.packet.port p).lower j ≤ (sideBound : ℤ)) ∧
        (Pairwise fun p q => (R.packet.port p).SeparatedBy (R.packet.port q) (gapFloor : ℤ)) ∧
        (∀ p, (W.minSide : ℤ) ≤ (R.packet.port p).upper (physicalRunAxis r).val -
          (R.packet.port p).lower (physicalRunAxis r).val) ∧
        (∀ p j, j ≠ (physicalRunAxis r).val → j ≠ movie →
          (gapFloor : ℤ) ≤ (R.packet.port p).lower j - A.lower j ∧
          (gapFloor : ℤ) ≤ A.upper j - (R.packet.port p).upper j) ∧
        ∃ G : RunPortSupportGroups R.packet.port movie (physicalRunAxis r).val guard,
          G.HasBoundedFootprints groupBound := by
  obtain ⟨D, hD, make⟩ := hP.exists_uniformLateBufferedMovieSchedule_beforeGap_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM sourceFloor
  obtain ⟨runSide, K, sideBound, hSource, ha, make⟩ := make M hM hDM sourceFloor
  refine ⟨runSide, K, sideBound, hSource, ha, fun gapFloor => ?_⟩
  obtain ⟨groupBound, make⟩ := make gapFloor
  refine ⟨groupBound, ?_⟩
  intro eventFloor bottom topFloor physicalFloor
  obtain ⟨g0, runPad, oldSide, oldBound, hg0, hFloor, hSideG, hBottom, hTop, hEvent, make⟩ :=
    make eventFloor bottom topFloor physicalFloor
  refine ⟨g0, runPad, oldSide, oldBound, hg0, hFloor, hSideG, hBottom, hTop, hEvent, ?_⟩
  intro guard buffer hb
  obtain ⟨baseMinimum, make⟩ := make guard buffer hb
  refine ⟨baseMinimum, ?_⟩
  intro countBound B0 basePadding margin length gap collar work hBase hCollarGap hCollar hLen hPer hGap hWork
    maxWidth expansion
  obtain ⟨G, L, hG, hL, make⟩ :=
    make countBound B0 basePadding margin length gap collar work hBase hCollarGap hCollar hLen hPer hGap hWork
  refine ⟨G, L, hG, hL, ?_⟩
  intro ι inst A I B kind hCount hLarge hGeom hSep hZero
  obtain ⟨top, hTopLo, hTopHi, S, hPad, hRecoding, W, hExpansion, hMinSide, hPortBound, hPackets⟩ :=
    make A I B kind hCount hLarge hGeom hSep hZero
  have hPositive (r : PhysicalRunIndex I kind) : (B r.val).lower movie < (B r.val).upper movie := by
    have h := (hGeom r.val r.property.1).minimum_width movie
    have hz := Int.natCast_pos.mpr hg0
    omega
  have hAllowed (r : PhysicalRunIndex I kind) :
      if runTowardCollector (S.band (S.assign r)) S.time.lo then
        (B r.val).upper movie ≠ A.upper movie else (B r.val).lower movie ≠ A.lower movie := by
    have hContact := S.run_events_at_assignment hPositive r
    have hOwner : S.assign r ∈ S.clusters := by
      rw [← S.order_cover]; exact List.mem_toFinset.mpr (S.assigned r)
    exact S.time.run_orientation_allowed hLen r.val (S.assign r) hOwner S.padding
      hContact.2.1 hContact.2.2
  refine ⟨top, hTopLo, hTopHi, S, hPad, hRecoding, W, hExpansion, hMinSide, hPortBound, ?_⟩
  intro r
  obtain ⟨R, hR⟩ := hPackets r
  have ha' : 0 < W.minSide := hMinSide.symm ▸ ha
  refine ⟨R.toProtectedRunSource ha' (physicalRunAxis r).property (hAllowed r), hR,
    R.side_bound, R.separated, R.normal_width, R.transverse_clearance, R.support, R.support_bound⟩

theorem TwoAxisCondition.exists_uniformProtectedMovieSchedule_widthFirst_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ sourceFloor gapFloor : ℕ,
    ∃ runSide K sideBound groupBound : ℕ, sourceFloor ≤ runSide ∧ 0 < runSide ∧
    ∀ eventFloor bottom topFloor : ℕ, ∀ physicalFloor : ℕ → ℕ,
    ∃ g0 runPad oldSide oldBound : ℕ,
      0 < g0 ∧ physicalFloor runSide ≤ g0 ∧ runSide ≤ g0 ∧ bottom < g0 ∧ topFloor + (M : ℕ) ≤ g0 ∧
      eventFloor ≤ runPad ∧
    ∀ guard buffer : ℕ, 0 < buffer → ∃ baseMinimum : ℕ,
    ∀ (countBound B0 basePadding _margin length gap collar : ℕ) (work : ℕ → ℕ),
      baseMinimum ≤ basePadding → collar ≤ gap → (M : ℕ) ∣ collar → 0 < length →
      (M : ℕ) ∣ length → 0 < gap → Monotone work →
    let maxWidth := eventClusterWorkBound B0 (runPad + collar) M work (3 * countBound)
    let expansion := B0 + 2 * basePadding + (M : ℕ)
    ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] (A : HalfOpenLatticeBox 4) (I : Finset ι)
      (B : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie),
    I.card ≤ countBound → (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0 →
    ∃ top : ℕ, topFloor ≤ top ∧ top < topFloor + (M : ℕ) ∧
    ∃ S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound
      maxWidth expansion oldSide oldBound,
    S.padding = runPad ∧ S.recodingHeight = collar ∧
    ∃ W : ScheduledMovieRealization S,
      W.expansion = expansion ∧ W.minSide = runSide ∧ W.portBound = 2 * K ∧
      ∀ r : PhysicalRunIndex I kind,
        ∃ R : ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val
          M bottom top W.expansion W.minSide W.portBound buffer (S.band (S.assign r))
          (runTowardCollector (S.band (S.assign r)) S.time.lo),
        W.packet r = R.packet ∧
        (∀ p j, j ≠ (physicalRunAxis r).val →
          (R.packet.port p).upper j - (R.packet.port p).lower j ≤ (sideBound : ℤ)) ∧
        (Pairwise fun p q => (R.packet.port p).SeparatedBy (R.packet.port q) (gapFloor : ℤ)) ∧
        (∀ p, (W.minSide : ℤ) ≤ (R.packet.port p).upper (physicalRunAxis r).val -
          (R.packet.port p).lower (physicalRunAxis r).val) ∧
        (∀ p j, j ≠ (physicalRunAxis r).val → j ≠ movie →
          (gapFloor : ℤ) ≤ (R.packet.port p).lower j - A.lower j ∧
          (gapFloor : ℤ) ≤ A.upper j - (R.packet.port p).upper j) ∧
        ∃ G : RunPortSupportGroups R.packet.port movie (physicalRunAxis r).val guard,
          G.HasBoundedFootprints groupBound := by
  obtain ⟨D, hD, make⟩ := hP.exists_uniformProtectedMovieSchedule_beforeGap_four movie
  refine ⟨D, hD, fun M hM hDM sourceFloor gapFloor => ?_⟩
  obtain ⟨runSide, K, sideBound, hSource, ha, make⟩ := make M hM hDM sourceFloor
  obtain ⟨groupBound, make⟩ := make gapFloor
  exact ⟨runSide, K, sideBound, groupBound, hSource, ha, make⟩

end ContinuousRectangleTilings
