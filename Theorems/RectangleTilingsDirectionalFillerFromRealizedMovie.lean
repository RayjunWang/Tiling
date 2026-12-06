import Theorems.RectangleTilingsScheduledMovieSourceSizing
import Theorems.RectangleTilingsWidthFirstProtectedMovieSchedule
import Theorems.RectangleTilingsUniformDirectionalGlobal
import Theorems.RectangleTilingsUniformPeriods

/-! Separate the early directional minimum, the bounded source catalogue,
and the late geometry of the actual punctured box. -/

set_option autoImplicit false
set_option maxHeartbeats 7200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

structure MovieEarlyFloors where
  event : ℕ
  bottom : ℕ
  top : ℕ
  physical : ℕ
  parking : ℕ

structure MovieEarlySizes (M : ℕ+) (floor : MovieEarlyFloors) where
  minimum : ℕ
  padding : ℕ
  oldSide : ℕ
  oldCount : ℕ
  runSide : ℕ
  runCount : ℕ
  slot : ℕ
  minimum_pos : 0 < minimum
  physical_le : floor.physical ≤ minimum
  bottom_lt : floor.bottom < minimum
  top_le : floor.top + (M : ℕ) ≤ minimum
  event_le : floor.event ≤ padding
  runSide_pos : 0 < runSide
  slot_pos : 0 < slot
  parking_le : floor.parking ≤ slot
  slot_period : (M : ℕ) ∣ slot

structure RealizedMovieSizing {M : ℕ+} {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor) where
  basePadding : ℕ
  length : ℕ
  collectorGap : ℕ
  ordinaryCap : ℕ
  lowerCap : ℕ
  upperCap : ℕ
  work : ℕ → ℕ
  clearanceFloor : ℕ
  sizeFloor : ℕ
  padding_le : early.padding ≤ basePadding
  length_pos : 0 < length
  length_period : (M : ℕ) ∣ length
  work_mono : Monotone work

namespace RealizedMovieSizing

variable {M : ℕ+} {floor : MovieEarlyFloors} {early : MovieEarlySizes M floor} (B : RealizedMovieSizing early)

def localCount (K : ℕ) : ℕ := B.ordinaryCap + K * early.runCount + B.lowerCap + B.upperCap

def collar (K : ℕ) : ℕ := max 1 (B.localCount K) * early.slot

def gap (K : ℕ) : ℕ := max B.collectorGap (B.collar K)

def maxWidth (K B0 : ℕ) : ℕ := eventClusterWorkBound B0 (early.padding + B.collar K) M B.work (3 * K)

def expansion (B0 : ℕ) : ℕ := B0 + 2 * B.basePadding + (M : ℕ)

def FillsScheduledMovie (P : Finset (Box 4)) (movie : Fin 4)
    (K B0 sideBound pairGap groupBound guard buffer : ℕ) : Prop :=
  ∀ (G L : ℕ), early.minimum ≤ G → B.clearanceFloor ≤ G → 0 < L → B.sizeFloor ≤ L →
    ∀ {ι : Type} [DecidableEq ι] (A : HalfOpenLatticeBox 4) (I : Finset ι)
      (hole : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie),
    I.card ≤ K → (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (hole p) movie M early.minimum B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (hole p).SeparatedBy (hole q) (G : ℤ)) →
    ∀ (top : ℕ), floor.top ≤ top → top < floor.top + (M : ℕ) →
    ∀ (S : ScheduledDirectionalMovie P A I hole movie M kind floor.bottom top B.length (B.gap K) K
      (B.maxWidth K B0) (B.expansion B0) early.oldSide early.oldCount),
    S.padding = early.padding → S.recodingHeight = B.collar K →
    (∀ c ∈ S.clusters, ∀ count : ℕ, 0 < count → count ≤ B.localCount K →
      let W := S.recodingInterval c
      ∃ T : LiteralMovieChronology W.lower W.upper M, T.count = count ∧
        (∀ k < T.count, early.slot ≤ (T.cell k).width) ∧
        (∀ k, k + 1 < T.count → (T.cell k).width = early.slot)) →
    ∀ (W : ScheduledMovieRealization S),
    W.expansion = B.expansion B0 → W.minSide = early.runSide → W.portBound = early.runCount →
    (∀ r : PhysicalRunIndex I kind,
      ∃ R : ProtectedRunSource P A (hole r.val) movie (physicalRunAxis r).val
        M floor.bottom top W.expansion W.minSide W.portBound buffer (S.band (S.assign r))
        (runTowardCollector (S.band (S.assign r)) S.time.lo),
        W.packet r = R.packet ∧
        (∀ p j, j ≠ (physicalRunAxis r).val →
          (R.packet.port p).upper j - (R.packet.port p).lower j ≤ (sideBound : ℤ)) ∧
        (Pairwise fun p q => (R.packet.port p).SeparatedBy (R.packet.port q) (pairGap : ℤ)) ∧
        (∀ p, (W.minSide : ℤ) ≤ (R.packet.port p).upper (physicalRunAxis r).val -
          (R.packet.port p).lower (physicalRunAxis r).val) ∧
        (∀ p j, j ≠ (physicalRunAxis r).val → j ≠ movie →
          (pairGap : ℤ) ≤ (R.packet.port p).lower j - A.lower j ∧
          (pairGap : ℤ) ≤ A.upper j - (R.packet.port p).upper j) ∧
        ∃ G : RunPortSupportGroups R.packet.port movie (physicalRunAxis r).val guard,
          G.HasBoundedFootprints groupBound) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 → FiniteRegionTiling P (A.finsetCells \ W.rawPhysical)

end RealizedMovieSizing

theorem TwoAxisCondition.exists_uniformDirectionalFiller_from_realizedMovie
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ sourceFloor : ℕ,
    ∃ runSide runHalfCount sideBound : ℕ, sourceFloor ≤ runSide ∧ 0 < runSide ∧
    ∀ pairGap : ℕ, ∃ groupBound : ℕ,
    ∀ floor : MovieEarlyFloors,
    ∃ early : MovieEarlySizes M floor, early.runSide = runSide ∧ early.runCount = 2 * runHalfCount ∧
    ∀ K B0 : ℕ, ∀ guard buffer : ℕ, 0 < buffer → ∃ baseMinimum : ℕ,
      (∃ B : RealizedMovieSizing early, baseMinimum ≤ B.basePadding ∧
        B.FillsScheduledMovie P movie K B0 sideBound pairGap groupBound guard buffer) →
      ∃ G L : ℕ, early.minimum ≤ G ∧ 0 < L ∧ DirectionalFillerAt P M movie early.minimum K B0 G L := by
  obtain ⟨D, hD, chooseEarly⟩ := hP.exists_uniformProtectedMovieSchedule_beforeGap_four movie
  refine ⟨D, hD, fun M hM hDM sourceFloor => ?_⟩
  obtain ⟨runSide, runHalfCount, sideBound, hSource, hSide, chooseEarly⟩ := chooseEarly M hM hDM sourceFloor
  refine ⟨runSide, runHalfCount, sideBound, hSource, hSide, fun pairGap => ?_⟩
  obtain ⟨groupBound, chooseEarly⟩ := chooseEarly pairGap
  refine ⟨groupBound, fun floor => ?_⟩
  obtain ⟨g0, runPad, oldSide, oldBound, hg0, hMin, _, hBottom, hTop, hEvent, chooseMovie⟩ :=
    chooseEarly floor.event floor.bottom floor.top (fun _ => floor.physical)
  obtain ⟨slot, hSlot, hPark, hPeriod, chronology⟩ := exists_uniformUnaryParkingChronology M floor.parking
  let early : MovieEarlySizes M floor :=
    ⟨g0, runPad, oldSide, oldBound, runSide, 2 * runHalfCount, slot, hg0, hMin, hBottom, hTop, hEvent, hSide, hSlot, hPark, hPeriod⟩
  refine ⟨early, rfl, rfl, fun K B0 guard buffer hb => ?_⟩
  obtain ⟨baseMinimum, chooseMovie⟩ := chooseMovie guard buffer hb
  refine ⟨baseMinimum, ?_⟩
  rintro ⟨B, hPadFloor, fill⟩
  have hCollar : 0 < B.collar K := Nat.mul_pos (Nat.zero_lt_one.trans_le (le_max_left _ _)) hSlot
  have hCollarGap : B.collar K ≤ B.gap K := le_max_right _ _
  have hFits : B.localCount K * slot ≤ B.collar K := Nat.mul_le_mul_right slot (le_max_right _ _)
  have hCollarPeriod : (M : ℕ) ∣ B.collar K := dvd_mul_of_dvd_right hPeriod _
  obtain ⟨G, L, hG, hL, build⟩ := chooseMovie K B0 B.basePadding 0 B.length (B.gap K) (B.collar K)
    B.work hPadFloor hCollarGap hCollarPeriod B.length_pos B.length_period (hCollar.trans_le hCollarGap) B.work_mono
  let clearance := max G B.clearanceFloor
  let size := max L B.sizeFloor
  have hSmallG : G ≤ clearance := le_max_left _ _
  have hSmallL : L ≤ size := le_max_left _ _
  refine ⟨clearance, size, hG.trans hSmallG, hL.trans_le hSmallL, ?_⟩
  intro A I hole kind hLarge hGeom hSep hZero
  have hCount : I.card ≤ K := I.card_le_univ.trans_eq (Fintype.card_fin K)
  obtain ⟨top, hTopLo, hTopHi, S, hPad, hRec, W, hExpansion, hRunSide, hRunCount, hPack⟩ :=
    build A I hole kind hCount (fun j => (Int.ofNat_le.mpr hSmallL).trans (hLarge j))
      (fun p hp => (hGeom p hp).weaken le_rfl le_rfl hSmallG)
      (fun _ hp _ hq hn => (hSep hp hq hn).lower_gap (Int.ofNat_le.mpr hSmallG)) hZero
  apply fill clearance size (hG.trans hSmallG) (le_max_right _ _) (hL.trans_le hSmallL) (le_max_right _ _)
    A I hole kind hCount hLarge hGeom hSep top hTopLo hTopHi S hPad hRec ?_ W hExpansion hRunSide hRunCount hPack hZero
  intro c hc count hPos hBound V
  have hWidth : V.width = B.collar K := (S.recodingInterval_width c).trans hRec
  have hSpace : ((count * slot : ℕ) : ℤ) ≤ V.upper - V.lower := by
    rw [← V.width_cast, hWidth]
    exact Int.ofNat_le.mpr ((Nat.mul_le_mul_right _ hBound).trans hFits)
  have hPhases := S.recodingInterval_phases c hc
  exact chronology count V.lower V.upper (Or.inl hPos) hSpace (hPhases.2.trans hPhases.1.symm)

theorem hasContinuousTiling_four_of_largePeriodDirectionalFillers {P : Finset (Box 4)}
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P) (threshold : ℕ)
    (fill : ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
      HasUniformDirectionalFiller P M (3 : Fin 4)) : HasContinuousTiling P := by
  obtain ⟨period, hPos, hThreshold, hSides⟩ := exists_admissible_period_ge P threshold
  exact hasContinuousTiling_four_of_uniformDirectionalFiller hV hP hPos hSides (fill ⟨period, hPos⟩ hSides hThreshold)

end ContinuousRectangleTilings
