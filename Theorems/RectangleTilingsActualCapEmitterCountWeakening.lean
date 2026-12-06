import Theorems.RectangleTilingsActualCapStartupContracts
import Theorems.RectangleTilingsLiteralMoviePortAppend

/-! Include a second cap compiler's count in the early room budget
without moving the actual outlets of the existing compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 13000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray ScheduledMovieRealization

def ScheduledMovieRealization.UpperCapMachineOutput.weakenBounds
    {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
    {X : UpperCapCollars W pad coarse capWidth radius space} {R : UpperCapRecodingWindow S}
    {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
    {Y : UpperCapLookahead X R regularGuard lookWidth lookReach}
    {scale aperture arrayBound portBound arrayBound' portBound' : ℕ} {guard : ℤ}
    {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
    {rows cols width depth side margin arrayGap machineGap n : ℕ}
    {row : Fin n → Fin rows} {col : Fin n → Fin cols}
    (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard O obstacles
      rows cols width depth side margin arrayGap machineGap n row col)
    (hArrays : arrayBound ≤ arrayBound') (hPorts : portBound ≤ portBound') :
    UpperCapMachineOutput Y scale aperture arrayBound' portBound' guard O obstacles
      rows cols width depth side margin arrayGap machineGap n row col where
  machine := Z.machine
  cell := Z.cell
  array := Z.array
  channels := Z.channels
  ports := Z.ports.weakenBounds le_rfl hPorts
  machine_size := Z.machine_size
  machine_avoid := Z.machine_avoid
  cell_nested := Z.cell_nested
  cell_size := Z.cell_size
  cell_strips := Z.cell_strips
  cell_pair := Z.cell_pair
  array_count := Z.array_count.trans hArrays
  array_heights := Z.array_heights
  array_slots := Z.array_slots
  port_width := Z.port_width
  port_pair := Z.port_pair
  active_clear := Z.active_clear
  no_outlet_clear := Z.no_outlet_clear
  neighbor_clear := Z.neighbor_clear
  normal_wall := Z.normal_wall
  stage := Z.stage
  transverse_guard := Z.transverse_guard
  normal_far := Z.normal_far

theorem ActualCapEmitterFarCompiler.weakenBounds
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {aperture pad : ℕ} {guard : ℤ}
    {capHeight : ℕ} {radius : ℤ} {scale capCount coarse arrayBound portBound arrayBound' portBound' arrayGap : ℕ}
    {space : ℤ} {far roomFloor : ℕ}
    (emit : ActualCapEmitterFarCompiler P M movie aperture pad guard capHeight radius scale capCount
      coarse arrayBound portBound arrayGap space far roomFloor)
    (hArrays : arrayBound ≤ arrayBound') (hPorts : portBound ≤ portBound') :
    ActualCapEmitterFarCompiler P M movie aperture pad guard capHeight radius scale capCount
      coarse arrayBound' portBound' arrayGap space far roomFloor := by
  intro ι κ ζ _ A I B kind bottom top length gap countBound maxWidth expansion a K S W T capWidth X
    regularGuard lookWidth lookReach Y bank blank C events side width depth margin outerMargin reserveGap J obstacle G
    base tag n e row col hCount hSide hRoom hTop hRead hOld hOldZero hBankZero hOuter hBase hOuterFar hSpan hCollarFar hClear
  obtain ⟨Z, hMachine, hPos, hHeld, hPair, hSeparation, hAvoid, hFar⟩ :=
    emit W T X Y bank blank C events side width depth margin outerMargin reserveGap J obstacle G
      hCount hSide hRoom hTop hRead hOld hOldZero hBankZero hOuter hBase hOuterFar hSpan hCollarFar hClear
  exact ⟨Z.weakenBounds hArrays hPorts, hMachine, hPos, hHeld, hPair, hSeparation, hAvoid, hFar⟩

theorem ActualCapEmitterCompiler.weakenBounds
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {aperture pad : ℕ} {guard : ℤ}
    {capHeight : ℕ} {radius : ℤ} {scale capCount coarse arrayBound portBound arrayBound' portBound' arrayGap : ℕ}
    {space : ℤ} {roomFloor : ℕ}
    (emit : ActualCapEmitterCompiler P M movie aperture pad guard capHeight radius scale capCount
      coarse arrayBound portBound arrayGap space roomFloor)
    (hArrays : arrayBound ≤ arrayBound') (hPorts : portBound ≤ portBound') :
    ActualCapEmitterCompiler P M movie aperture pad guard capHeight radius scale capCount
      coarse arrayBound' portBound' arrayGap space roomFloor := by
  intro ι κ ζ _ A I B kind bottom top length gap countBound maxWidth expansion a K S W T capWidth X
    regularGuard lookWidth lookReach Y bank blank C events side width depth margin outerMargin reserveGap J obstacle G
    base tag n e row col hCount hSide hRoom hTop hRead hOld hOldZero hBankZero hOuter hBase hSpan hClear
  obtain ⟨Z, hMachine, hPos, hHeld, hPair, hSeparation, hAvoid⟩ :=
    emit W T X Y bank blank C events side width depth margin outerMargin reserveGap J obstacle G
      hCount hSide hRoom hTop hRead hOld hOldZero hBankZero hOuter hBase hSpan hClear
  exact ⟨Z.weakenBounds hArrays hPorts, hMachine, hPos, hHeld, hPair, hSeparation, hAvoid⟩

end ContinuousRectangleTilings
