import Theorems.RectangleTilingsUniformOrientedMovieSchedule
import Theorems.RectangleTilingsScheduledSourceBudget
import Theorems.RectangleTilingsUnaryParkingChronology
import Theorems.RectangleTilingsScheduledRecodingIntervals

/-! Choose the literal schedule after source counts and before geometric locations. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

/-- The unary slot thickness is fixed before all source counts. An
ordinary event, every actual run assigned to it, and either cap may
share one collar. The complete original movie is then selected using
that collar and the requested late spatial floors. -/
theorem TwoAxisCondition.exists_uniformOrientedMovieSchedule_with_source_sizing_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ sourceFloor eventFloor bottom topFloor minimumFloor parkingFloor : ℕ,
    ∃ g0 runPad oldSide oldBound runSide runBound slot : ℕ,
      0 < g0 ∧ minimumFloor ≤ g0 ∧ bottom < g0 ∧ topFloor + (M : ℕ) ≤ g0 ∧
      eventFloor ≤ runPad ∧ sourceFloor ≤ runSide ∧ 0 < runSide ∧
      0 < slot ∧ parkingFloor ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ (countBound B0 basePadding _margin length collectorGap ordinaryCap lowerCap upperCap : ℕ) (work : ℕ → ℕ),
      runPad ≤ basePadding → 0 < length → (M : ℕ) ∣ length → Monotone work →
    let localCount := ordinaryCap + countBound * runBound + lowerCap + upperCap
    let collar := max 1 localCount * slot
    let gap := max collectorGap collar
    let maxWidth := eventClusterWorkBound B0 (runPad + collar) M work (3 * countBound)
    let expansion := B0 + 2 * basePadding + (M : ℕ)
    ∀ (clearanceFloor sizeFloor : ℕ), ∃ G L : ℕ,
      g0 ≤ G ∧ clearanceFloor ≤ G ∧ 0 < L ∧ sizeFloor ≤ L ∧
      0 < collar ∧ (M : ℕ) ∣ collar ∧ localCount * slot ≤ collar ∧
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
    (∀ C ∈ S.clusters, ∀ count : ℕ, 0 < count → count ≤ localCount →
      let W := S.recodingInterval C
      ∃ T : LiteralMovieChronology W.lower W.upper M,
        T.count = count ∧ (∀ k < T.count, slot ≤ (T.cell k).width) ∧
        (∀ k, k + 1 < T.count → (T.cell k).width = slot)) ∧
    ∃ W : ScheduledMovieRealization S,
      W.expansion = expansion ∧ W.minSide = runSide ∧ W.portBound = runBound ∧
      ∀ r : PhysicalRunIndex I kind,
        ∃ R : OrientedScheduledRunPacket P A (B r.val) movie (physicalRunAxis r).val
          M bottom top expansion runSide runBound (S.band (S.assign r))
          (runTowardCollector (S.band (S.assign r)) S.time.lo),
        (W.packet r).reserve = R.reserve ∧ (W.packet r).ports = R.toRunPortPacket.ports := by
  obtain ⟨D, hD, solve⟩ := hP.exists_uniformOrientedMovieSchedule_four movie
  refine ⟨D, hD, fun M hM hDM sourceFloor eventFloor bottom topFloor minimumFloor parkingFloor => ?_⟩
  obtain ⟨g0, runPad, oldSide, oldBound, runSide, runBound, hg0, hMin, hBot, hTop, hPad, hSide, hRun, solve⟩ :=
    solve M hM hDM sourceFloor eventFloor bottom topFloor minimumFloor
  obtain ⟨slot, hSlot, hParking, hSP, chronology⟩ := exists_uniformUnaryParkingChronology M parkingFloor
  refine ⟨g0, runPad, oldSide, oldBound, runSide, runBound, slot, hg0, hMin, hBot, hTop, hPad, hSide, hRun,
    hSlot, hParking, hSP, ?_⟩
  intro countBound B0 basePadding margin length collectorGap ordinaryCap lowerCap upperCap work
    hBase hLength hPeriod hWork localCount collar gap maxWidth expansion clearanceFloor sizeFloor
  have hCollar : 0 < collar := Nat.mul_pos (Nat.zero_lt_one.trans_le (le_max_left _ _)) hSlot
  have hCD : (M : ℕ) ∣ collar := dvd_mul_of_dvd_right hSP _
  have hFits : localCount * slot ≤ collar := Nat.mul_le_mul_right _ (le_max_right _ _)
  have hGap : collar ≤ gap := le_max_right _ _
  obtain ⟨G, L, hG, hL, solve⟩ :=
    solve countBound B0 basePadding margin length gap collar work hBase hGap hCD hLength hPeriod
      (hCollar.trans_le hGap) hWork
  let G' := max G clearanceFloor
  let L' := max L sizeFloor
  have hg : G ≤ G' := le_max_left _ _
  have hl : L ≤ L' := le_max_left _ _
  refine ⟨G', L', hG.trans hg, le_max_right _ _, hL.trans_le hl, le_max_right _ _,
    hCollar, hCD, hFits, ?_⟩
  intro ι inst A I B kind hCount hLarge hGeom hSep hZero
  have hSep' : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ) :=
    fun _ hp _ hq hn => (hSep hp hq hn).lower_gap (Int.ofNat_le.mpr hg)
  obtain ⟨top, hTopLo, hTopHi, S, hPadding, hRecoding, hPackets⟩ :=
    solve A I B kind hCount (fun j => (Int.ofNat_le.mpr hl).trans (hLarge j))
      (fun p hp => (hGeom p hp).weaken le_rfl le_rfl hg) hSep' hZero
  refine ⟨top, hTopLo, hTopHi, S, hPadding, hRecoding, ?_, hPackets⟩
  intro C hC count hCountPos hCountLe W
  have hWidth : W.width = collar := (S.recodingInterval_width C).trans hRecoding
  have hRoom : (count * slot : ℕ) ≤ W.upper - W.lower := by
    rw [← W.width_cast, hWidth]
    exact Int.ofNat_le.mpr ((Nat.mul_le_mul_right _ hCountLe).trans hFits)
  have hPhases := S.recodingInterval_phases C hC
  exact chronology count W.lower W.upper (Or.inl hCountPos) hRoom (hPhases.2.trans hPhases.1.symm)

end ContinuousRectangleTilings
