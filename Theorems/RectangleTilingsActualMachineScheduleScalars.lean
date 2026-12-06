import Theorems.RectangleTilingsActualMachineStartupScalars

/-! Read the count-first machine and the outside bounds into the
width-first scheduler without inspecting any actual event sources. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

structure ActualOutsideMovieScalars where
  ordinaryPorts : ℕ
  lowerPorts : ℕ
  upperPorts : ℕ
  ordinaryArrays : ℕ
  lowerArrays : ℕ
  upperArrays : ℕ
  collectorGap : ℕ
  basePadding : ℕ
  clearanceFloor : ℕ
  sizeFloor : ℕ
  work : ℕ → ℕ
  work_mono : Monotone work

namespace ActualOutsideMovieScalars

def eventSlots (K : ℕ) : ℕ := 6 * K + 1

def capPorts (F : ActualOutsideMovieScalars) : ℕ := F.lowerPorts + F.upperPorts

def portsPerCell {M : ℕ+} {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor)
    (F : ActualOutsideMovieScalars) (K : ℕ) : ℕ :=
  F.ordinaryPorts + K * early.runCount + F.lowerPorts + F.upperPorts

def arrayCount (F : ActualOutsideMovieScalars) (K : ℕ) : ℕ :=
  max F.lowerArrays F.upperArrays + eventSlots K * F.ordinaryArrays

def bankCount {M : ℕ+} {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor)
    (F : ActualOutsideMovieScalars) (K : ℕ) : ℕ :=
  2 * (eventSlots K * F.portsPerCell early K) + F.capPorts

theorem arrayCount_bounds (F : ActualOutsideMovieScalars) (K : ℕ) :
    F.lowerArrays + eventSlots K * F.ordinaryArrays ≤ F.arrayCount K ∧
      F.upperArrays + eventSlots K * F.ordinaryArrays ≤ F.arrayCount K :=
  ⟨Nat.add_le_add_right (le_max_left _ _) _, Nat.add_le_add_right (le_max_right _ _) _⟩

theorem bankCount_exact {M : ℕ+} {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor)
    (F : ActualOutsideMovieScalars) (K : ℕ) :
    Fintype.card (ScheduledMovieBankKey (eventSlots K) (F.portsPerCell early K) F.capPorts) = F.bankCount early K :=
  scheduledMovieBankKey_card _ _ _

def collectorSourceCount {M : ℕ+} {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor)
    (F : ActualOutsideMovieScalars) (K exportBound : ℕ) : ℕ :=
  F.bankCount early K + 2 * ActualMachineEarlyScalars.machineExportCount M exportBound

theorem collectorSourceCount_bounds {M : ℕ+} {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor)
    (F : ActualOutsideMovieScalars) (K exportBound left right first last : ℕ)
    (hOutside : left + right ≤ F.bankCount early K)
    (hFirst : first ≤ ActualMachineEarlyScalars.machineExportCount M exportBound)
    (hLast : last ≤ ActualMachineEarlyScalars.machineExportCount M exportBound) :
    left + right + first + last ≤ F.collectorSourceCount early K exportBound := by
  unfold collectorSourceCount
  omega

end ActualOutsideMovieScalars

structure ActualMachineTiming (M : ℕ+) (E : ActualMachineEarlyScalars)
    (exportBound phaseFloor : ℕ) where
  middle : ℕ
  collar : ℕ
  center : ℕ
  middleLarge : E.stageHeight ≤ middle
  collarLarge : (M : ℕ) ≤ collar
  collarPeriod : (M : ℕ) ∣ collar
  middlePeriod : (M : ℕ) ∣ middle
  portsFit : ActualMachineEarlyScalars.machineExportCount M exportBound * E.slot ≤ collar
  clock : ∀ start : ℤ, ∃ T : MachineRecodingTiming M start E.stageHeight middle collar center,
    ∃ C : LiteralMovieChronology T.left.upper T.right.lower M,
      let finish := start + (E.fullMovieLength middle : ℤ)
      C.count = 3 * (M : ℕ) ∧ C.height = center ∧
      start ≤ T.left.upper ∧ start ≡ T.left.upper [ZMOD (M : ℤ)] ∧
      -finish ≤ -T.right.lower ∧ -finish ≡ -T.right.lower [ZMOD (M : ℤ)] ∧
      ∀ k < C.count, max phaseFloor (E.terminalWidth + (M : ℕ)) ≤ (C.cell k).width

theorem ActualMachineTiming.choose {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (E : ActualMachineEarlyScalars) {cutoff capMinimum a physicalBound physicalCount sourceCount : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (B : ParkedCollectorCenterBudget P M movie cutoff E.terminalWidth capMinimum a E.rawBound E.phasePad
      physicalBound E.rawBound physicalCount sourceCount kb oldFat oldClear)
    (hH : (M : ℕ) ∣ E.stageHeight) (exportBound : ℕ) :
    Nonempty (ActualMachineTiming M E exportBound B.numerics.movieMinimum) := by
  let ports := ActualMachineEarlyScalars.machineExportCount M exportBound
  obtain ⟨middle, collar, center, hMid, hMin, hColP, hMidP, hPorts, _, hClock⟩ :=
    B.choose_complete_machineChronology E.stageHeight ports ports E.slot B.numerics.movieMinimum hH
  refine ⟨⟨middle, collar, center, hMid, hMin, hColP, hMidP, hPorts, ?_⟩⟩
  intro start
  obtain ⟨T, C, hCount, hHeight, hLeft, hLeftP, hRight, hRightP, hWidths⟩ := hClock start
  exact ⟨T, C, hCount, hHeight, hLeft, hLeftP, hRight, hRightP, fun k hk => (le_max_right _ _).trans (hWidths k hk)⟩

/-- Supply only the actual side-specific schedule budgets and the chosen
machine clock. The scheduler's native collar still depends on its own counts. -/
def ActualMachineTiming.realizedMovieSizing
    {M : ℕ+} (E : ActualMachineEarlyScalars) {exportBound phaseFloor : ℕ}
    (T : ActualMachineTiming M E exportBound phaseFloor) (hH : 0 < E.stageHeight) (hPeriod : (M : ℕ) ∣ E.stageHeight)
    (F : ActualOutsideMovieScalars) (baseMinimum additionalGap clearanceNeed ambientNeed : ℕ)
    {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor) : RealizedMovieSizing early where
  basePadding := max early.padding (max baseMinimum F.basePadding)
  length := E.fullMovieLength T.middle
  collectorGap := max F.collectorGap additionalGap
  ordinaryCap := F.ordinaryPorts
  lowerCap := F.lowerPorts
  upperCap := F.upperPorts
  work := F.work
  clearanceFloor := max F.clearanceFloor clearanceNeed
  sizeFloor := max F.sizeFloor ambientNeed
  padding_le := le_max_left _ _
  length_pos := by unfold ActualMachineEarlyScalars.fullMovieLength; omega
  length_period := dvd_add (dvd_add hPeriod T.middlePeriod) hPeriod
  work_mono := F.work_mono

theorem ActualMachineTiming.realizedMovieSizing_bounds
    {M : ℕ+} (E : ActualMachineEarlyScalars) {exportBound phaseFloor : ℕ}
    (T : ActualMachineTiming M E exportBound phaseFloor) (hH : 0 < E.stageHeight) (hPeriod : (M : ℕ) ∣ E.stageHeight)
    (F : ActualOutsideMovieScalars) (baseMinimum additionalGap clearanceNeed ambientNeed : ℕ)
    {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor) (K : ℕ) :
    let B := T.realizedMovieSizing E hH hPeriod F baseMinimum additionalGap clearanceNeed ambientNeed early
    baseMinimum ≤ B.basePadding ∧ B.length = E.fullMovieLength T.middle ∧
      F.portsPerCell early K = B.localCount K ∧ additionalGap ≤ B.gap K ∧
      clearanceNeed ≤ B.clearanceFloor ∧ ambientNeed ≤ B.sizeFloor := by
  intro B
  exact ⟨(le_max_left _ _).trans (le_max_right _ _), rfl, rfl,
    (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _, le_max_right _ _⟩

end ContinuousRectangleTilings
