import Theorems.RectangleTilingsOrientedRunAllocationFloor
import Theorems.RectangleTilingsScheduledMovieRealization

/-! Construct the common physical schedule and its inward-directed run packets with
one early minimum and late clearance. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_uniformOrientedMovieSchedule_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ sourceFloor eventFloor bottom topFloor minimumFloor : ℕ,
    ∃ g0 runPad oldSide oldBound runSide runBound : ℕ,
      0 < g0 ∧ minimumFloor ≤ g0 ∧ bottom < g0 ∧ topFloor + (M : ℕ) ≤ g0 ∧
      eventFloor ≤ runPad ∧ sourceFloor ≤ runSide ∧ 0 < runSide ∧
    ∀ (countBound B0 basePadding margin length gap collar : ℕ) (work : ℕ → ℕ),
      runPad ≤ basePadding → collar ≤ gap → (M : ℕ) ∣ collar → 0 < length →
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
      W.expansion = expansion ∧ W.minSide = runSide ∧ W.portBound = runBound ∧
      ∀ r : PhysicalRunIndex I kind,
        ∃ R : OrientedScheduledRunPacket P A (B r.val) movie (physicalRunAxis r).val
          M bottom top expansion runSide runBound (S.band (S.assign r))
          (runTowardCollector (S.band (S.assign r)) S.time.lo),
        (W.packet r).reserve = R.reserve ∧ (W.packet r).ports = R.toRunPortPacket.ports := by
  obtain ⟨Ds, hDs, schedule⟩ :=
    hP.exists_scheduledDirectionalMovie_with_recodingGaps_and_padding_four movie
  obtain ⟨Dr, _, allocate⟩ := hP.exists_oriented_packets_on_schedule_four_withFloor movie
  refine ⟨max Ds Dr, hDs.trans_le (le_max_left _ _), ?_⟩
  intro M hM hD sourceFloor eventFloor bottom topFloor minimumFloor
  obtain ⟨runMin, padding, runSide, runBound, _, _, hSource, hRunSide, allocate⟩ :=
    allocate M hM ((le_max_right _ _).trans hD) sourceFloor
  obtain ⟨runPad, oldSide, oldBound, hPad, _, schedule⟩ :=
    schedule M hM ((le_max_left _ _).trans hD) (max eventFloor padding)
  obtain ⟨scheduleMin, hSchedule, hBottom, hTop, schedule⟩ := schedule bottom topFloor
  let g0 := max scheduleMin (max runMin minimumFloor)
  have hScheduleMin : scheduleMin ≤ g0 := le_max_left _ _
  have hRunMin : runMin ≤ g0 := (le_max_left _ _).trans (le_max_right _ _)
  have hMinimumFloor : minimumFloor ≤ g0 := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨g0, runPad, oldSide, oldBound, runSide, runBound, hSchedule.trans_le hScheduleMin,
    hMinimumFloor, hBottom.trans_le hScheduleMin, hTop.trans hScheduleMin,
    (le_max_left _ _).trans hPad, hSource, hRunSide, ?_⟩
  intro countBound B0 basePadding margin length gap collar work hBase hCollarGap hCollar hLen hPer hGap hWork
    maxWidth expansion
  obtain ⟨G, L, _, hL, hSmall, hClear, hShort, hPair, schedule⟩ :=
    schedule countBound B0 basePadding margin length gap collar work hBase hCollarGap hCollar hLen hPer hGap hWork
  let clearance := max g0 G
  have hG : G ≤ clearance := le_max_right _ _
  refine ⟨clearance, L, le_max_left _ _, hL, ?_⟩
  intro ι inst A I B kind hCount hLarge hGeom hSep hZero
  have hSepG : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ) := by
    intro p hp q hq hn
    obtain ⟨j, hj⟩ := hSep hp hq hn
    exact ⟨j, hj.imp
      (fun h => (add_le_add_right (Int.ofNat_le.mpr hG) _).trans h)
      (fun h => (add_le_add_right (Int.ofNat_le.mpr hG) _).trans h)⟩
  obtain ⟨top, hTopLo, hTopHi, S, hRunPad, hRecoding⟩ :=
    schedule A I B kind hCount hLarge
      (fun p hp => (hGeom p hp).weaken hScheduleMin le_rfl hG) hSepG hZero
  have hp : padding ≤ runPad := (le_max_right _ _).trans hPad
  have hWide : ∀ j, (B0 : ℤ) < A.upper j - A.lower j := by
    intro j
    have hb : ((B0 + 1 : ℕ) : ℤ) ≤ L := Int.ofNat_le.mpr hSmall
    have hJ := hLarge j
    push_cast at hb
    omega
  obtain ⟨packet, hDis, hAvoid⟩ := allocate A I B kind bottom top length gap countBound maxWidth
    expansion oldSide oldBound S basePadding margin B0 clearance (hp.trans hBase) (hRunPad ▸ hp)
    (hClear.trans hG) ((Nat.add_le_add_left hTopHi.le _).trans (hShort.trans hG))
    (hPair.trans hG) hWide (fun p hp => (hGeom p hp).weaken hRunMin le_rfl le_rfl) hSep
  refine ⟨top, hTopLo, hTopHi, S, hRunPad, hRecoding,
    ScheduledMovieRealization.ofOrientedFamily expansion runSide runBound _ packet hDis hAvoid,
    rfl, rfl, rfl, fun r => ⟨packet r, rfl, rfl⟩⟩

end ContinuousRectangleTilings
