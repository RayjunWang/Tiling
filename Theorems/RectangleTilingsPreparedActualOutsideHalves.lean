import Theorems.RectangleTilingsPreparedInwardRunPackets
import Theorems.RectangleTilingsActualBilateralOutsideData

/-! Combine the genuinely positive two outside histories. Their disjoint
global address ranges bound the total source count, and the actual
tagged run packets give the exact wrapped-hole overlap. -/
set_option autoImplicit false
set_option maxHeartbeats 9800000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan

open ProjectedArray
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  (L : ActualDirectionalMoviePlan U R K B0)

def Prepared.producesLeft
    {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
    {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
      (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
    {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
    (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L)) : Prop :=
  ∃ (α : Type) (finite : Fintype α), letI := finite
  ∃ data : W.ActualLeftOutsideData V.bank V.center V.grid.room α U.scale L.machine.arrayGap
    ((L.D.sizing R K).arrayCount K) ((L.D.sizing R K).bankCount U.early K)
    U.cutoff U.machine.terminalWidth U.machine.phasePad U.machine.rawBound L.machine.budget.numerics.sourceGuard
    U.machine.rodMinimum U.machine.clearance U.machine.exteriorMinimum pack.forwardRegion,
    ∀ p, ∃ key, data.address p = Sum.inl key

def Prepared.producesRight
    {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
    {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
      (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
    {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
    (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L)) : Prop :=
  ∃ (β : Type) (finite : Fintype β), letI := finite
  ∃ data : W.ActualRightOutsideData V.bank V.center V.grid.room β U.scale L.machine.arrayGap
    ((L.D.sizing R K).arrayCount K) ((L.D.sizing R K).bankCount U.early K)
    U.cutoff U.machine.terminalWidth U.machine.phasePad U.machine.rawBound L.machine.budget.numerics.sourceGuard
    U.machine.rodMinimum U.machine.clearance U.machine.exteriorMinimum pack.backwardRegion,
    ∀ p, ∃ key, data.address p = Sum.inr key

theorem executesOutside_of_actualSides (phase : Site 3)
    (left : ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
        (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
      {W : ScheduledMovieRealization S} {clearance size : ℕ}
      (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L)),
      Prepared.producesLeft L V pack)
    (right : ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
        (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
      {W : ScheduledMovieRealization S} {clearance size : ℕ}
      (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L)),
      Prepared.producesRight L V pack) :
    L.ExecutesOutside phase := by
  intro ι inst A I B kind top S W clearance size V
  let pack := V.inwardRunPackets
  obtain ⟨α, finiteα, XL, hLeft⟩ := left V pack
  obtain ⟨β, finiteβ, XR, hRight⟩ := right V pack
  letI : Fintype α := finiteα
  letI : Fintype β := finiteβ
  have hApart (p : α) (q : β) : XL.address p ≠ XR.address q := by
    obtain ⟨x, hX⟩ := hLeft p
    obtain ⟨y, hY⟩ := hRight q
    rw [hX, hY]
    exact Sum.inl_ne_inr
  let e : (α ⊕ β) ↪ L.BankKey := ⟨Sum.elim XL.address XR.address, by
    rintro (p | p) (q | q) h
    · exact congrArg Sum.inl (XL.address.injective h)
    · exact (hApart p q h).elim
    · exact (hApart q p h.symm).elim
    · exact congrArg Sum.inr (XR.address.injective h)⟩
  have hCount := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_sum, (L.D.sizing R K).bankCount_exact U.early K] at hCount
  exact ⟨α, β, Finset.univ, Finset.univ,
    ⟨W.actualOutsideMachineData_of_sides V.grid V.bank V.time V.center XL XR hApart hCount pack.cover⟩⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan
