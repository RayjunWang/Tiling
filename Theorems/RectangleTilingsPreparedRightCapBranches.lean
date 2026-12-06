import Theorems.RectangleTilingsPreparedStandaloneRightProgram
import Theorems.RectangleTilingsActualPreparedBridgeRetiming
import Theorems.RectangleTilingsActualUpperCapClock

/-! Select the actual cap window. A separated cap starts at slot zero;
an attached cap consumes the first backwards event on the same clock. -/
set_option autoImplicit false
set_option maxHeartbeats 18000000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ScheduledMovieRealization StraightMovieBridge
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L))

def AttachedCapProgramBuilder : Prop :=
  ∀ (F : S.BackwardEventChronology) (T : UpperCapRecodingWindow S)
    (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) (hDir : S.towardCollector c = false),
    T.window = S.recodingInterval c →
    (∀ d ∈ S.clusters, d ≠ c → (S.band d).upper + 2 * (S.recodingHeight : ℤ) < (S.band c).lower) →
    ∀ (first : 1 ≤ F.timeline.count),
      F.tag 0 = some ⟨c, Finset.mem_filter.mpr ⟨hc, hDir⟩⟩ →
      S.finalOutsideCut = (S.band c).upper →
      F.timeline.cut 1 = -T.window.lower →
      T.window.upper = (S.band c).lower →
      ∃ (α : Type) (finite : Fintype α), letI := finite
      Nonempty (V.RightCapProgram pack F 1 first α)

theorem producesRight_of_capBranches
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (tile : ∀ X : StraightMovieBridge M movie, (∀ j ≠ X.outgoing.normal,
      (U.bridgeMinimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) → FiniteRegionTiling P X.cells)
    (attached : AttachedCapProgramBuilder V pack)
    (ordinary : ∀ {F : S.BackwardEventChronology} {n : ℕ} {hn : n ≤ F.timeline.count}
      {α : Type} [Fintype α] (Z : V.RightCapProgram pack F n hn α), BackwardOrdinaryCellBuilder Z) :
    Prepared.producesRight L V pack := by
  have hLength : 0 < L.ScheduledLength := by
    change 0 < U.machine.fullMovieLength L.machine.clock.middle
    rw [← L.machine.scheduleClock]
    exact L.machine.schedule.length_pos
  have hMargin : U.machine.clearance ≤ L.machine.spatial.bankMargin :=
    (le_max_right _ _).trans ((le_max_right _ _).trans L.bank_stock_margin)
  obtain ⟨F⟩ := S.exists_backwardEventChronology hLength
  obtain ⟨T⟩ := S.exists_upperCapRecodingWindow
  rcases T.location with ⟨hFace, hLocation⟩ | ⟨c, hc, _, hDir, hWindow, hEarlier⟩
  · obtain ⟨E⟩ := V.exists_capEmission T none
    obtain ⟨cap⟩ := V.exists_standaloneCap hM E hFace hLocation
    let Z := cap.rightProgram pack F hP hM L.ordinary_cap_array_gap
    exact producesRight_of_backwardOrdinaryCells Z hP hM hMargin (V.rightRetiming tile) (ordinary Z)
  · have hLast : ∀ d ∈ S.clusters, d ≠ c → (S.band d).upper < (S.band c).lower := by
      intro d hd hne
      have h := hEarlier d hd hne
      have hn := Int.natCast_nonneg S.recodingHeight
      omega
    obtain ⟨hFirst, hTag, hStart, hCut, hEmit⟩ := T.attached_first_backward_timing F hLength c hc hDir hWindow hLast
    obtain ⟨α, finite, ⟨Z⟩⟩ := attached F T c hc hDir hWindow hEarlier hFirst hTag hStart hCut hEmit
    letI : Fintype α := finite
    exact producesRight_of_backwardOrdinaryCells Z hP hM hMargin (V.rightRetiming tile) (ordinary Z)

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
