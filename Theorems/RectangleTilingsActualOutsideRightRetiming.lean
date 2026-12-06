import Theorems.RectangleTilingsActualLeftOutsideData

/-! Retiming moves each inlet to its literal collector cell. Both the cap
and subsequent parked outlets preserve their positive earlier prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical

def RightOutsideRetiming (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    {start finish : ℤ} (C : LiteralMovieChronology start finish M) (edge : ℤ) (transverse : ℕ) : Prop :=
    ∀ {α : Type} (old : α → StraightMovieBridge M movie),
    (∀ p, (old p).arrival = edge) →
    (∀ p j, j ≠ (old p).outgoing.normal →
      (transverse : ℤ) ≤ (old p).outgoing.footprint.upper j - (old p).outgoing.footprint.lower j) →
    (∀ p k, k < C.count → (old p).arrivalWidth ≤ (C.cell k).width) →
    ∃ Y : α → StraightMovieBridge M movie,
      (∀ p, (Y p).outgoing = (old p).outgoing ∧ (Y p).arrivalWidth = (old p).arrivalWidth ∧
        edge ≤ (Y p).arrival ∧ FiniteRegionTiling P (Y p).cells ∧
        ((Y p).cells.filter fun u => u movie < edge) = ((old p).cells.filter fun u => u movie < edge)) ∧
      (∀ p, let V := (Y p).reflect 0
        V.cut = (C.cell (actualCollectorEmit (fun q => (Y q).reflect 0) p)).upper ∧
        V.outgoing.width ≤ (C.cell (actualCollectorEmit (fun q => (Y q).reflect 0) p)).width ∧
        start ≤ V.outgoing.start)

theorem RightOutsideRetiming.of_positive
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {transverse : ℕ}
    (tile : ∀ X : StraightMovieBridge M movie,
      (∀ j ≠ X.outgoing.normal, (transverse : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) →
        FiniteRegionTiling P X.cells)
    {start finish : ℤ} (C : LiteralMovieChronology start finish M) (edge : ℤ)
    (hCount : C.count = 3 * (M : ℕ)) (hRight : edge ≤ -finish) (hPhase : edge ≡ -finish [ZMOD (M : ℤ)]) :
    RightOutsideRetiming P M movie C edge transverse := by
  intro α old hEdge hWide hWidths
  obtain ⟨Y, hY, hTerminal⟩ :=
    outsideFamilyCollectorSlots_of_positive tile old edge hEdge C false hCount hRight hPhase hWide hWidths
  refine ⟨Y, hY, ?_⟩
  intro p
  let R := fun q => (Y q).reflect 0
  let k := actualCollectorEmit R p
  have hk : k < C.count := hCount.symm ▸ (collectorPhaseIndex M _).isLt
  have h := hTerminal p
  have hCast := (C.cell k).width_cast
  have hLeft := (C.cell_bounds hk).1
  refine ⟨h.1, h.2, ?_⟩
  change start ≤ (R p).outgoing.start
  have hCut : (R p).outgoing.start + ((R p).outgoing.width : ℤ) = (C.cell k).upper := h.1
  have hWidth : ((R p).outgoing.width : ℤ) ≤ ((C.cell k).width : ℤ) := Int.ofNat_le.mpr h.2
  omega

theorem LeftOutsideRetiming.of_positive
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {transverse shortWidth : ℕ}
    (tile : ∀ X : StraightMovieBridge M movie,
      (∀ j ≠ X.outgoing.normal, (transverse : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) →
        FiniteRegionTiling P X.cells)
    {start finish : ℤ} (C : LiteralMovieChronology start finish M) (edge : ℤ)
    (hCount : C.count = 3 * (M : ℕ)) (hLeft : edge ≤ start) (hWidth : transverse ≤ shortWidth) :
    LeftOutsideRetiming P M movie C edge shortWidth := by
  intro α old hEdge hPhase hWide hWidths
  obtain ⟨Y, hY, hTerminal⟩ := outsideFamilyCollectorSlots_of_positive tile old edge hEdge C true
    hCount hLeft hPhase (fun p j hj => (Int.ofNat_le.mpr hWidth).trans (hWide p j hj)) hWidths
  exact ⟨Y, (fun p => ⟨(hY p).1, (hY p).2.1, (hY p).2.2.1, (hY p).2.2.2.1⟩), hTerminal⟩

end ContinuousRectangleTilings.StraightMovieBridge
