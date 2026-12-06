import Theorems.RectangleTilingsMixedEventWallRegistry
import Theorems.RectangleTilingsCollectorContinuingNeutral
import Theorems.RectangleTilingsWallPhaseStationaryEnclosure

/-! Construct stationary collars from the actual previously parked lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open scoped Classical

/-- Actual clips have arbitrary finite normal span, and the same lane
construction permits literal contacts with true ambient walls. This
preserves all their projected masks and the independent shell fillings. -/
theorem exists_actualParkedEventAtlas_three {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ {V : Type} (B : HalfOpenLatticeBox 3) (phase : Site 3) (mesh fat reach bound : ℕ)
      (A : WallPhaseAtlas B phase mesh M fat reach) (lanes : V → PeriodicMovieClip M movie),
    let grow := max (4 * mesh) (reach + 2 * mesh)
    let Q := deleteAxisPalette P movie
    minimum ≤ mesh → fat ≤ mesh → (M : ℕ) ∣ mesh → bound + minimum ≤ reach →
    (∀ j, (bound : ℤ) + 2 * (grow : ℤ) < B.upper j - B.lower j) →
    (∀ p, (lanes p).footprint.IsNestedIn B) →
    (∀ p j, (minimum : ℤ) ≤ (lanes p).footprint.upper j - (lanes p).footprint.lower j) →
    (∀ p j, ((lanes p).footprint.lower j = B.lower j ∨ (minimum : ℤ) ≤ (lanes p).footprint.lower j - B.lower j) ∧
      ((lanes p).footprint.upper j = B.upper j ∨ (minimum : ℤ) ≤ B.upper j - (lanes p).footprint.upper j)) →
    (∀ p j, j ≠ (lanes p).normal → (lanes p).footprint.upper j - (lanes p).footprint.lower j ≤ (bound : ℤ)) →
    (∀ p, ∃ helper : Fin 3, helper ≠ (lanes p).normal ∧
      ((lanes p).footprint.lower helper = B.lower helper ∨
        4 * (mesh : ℤ) ≤ (lanes p).footprint.lower helper - B.lower helper) ∧
      ((lanes p).footprint.upper helper = B.upper helper ∨
        4 * (mesh : ℤ) ≤ B.upper helper - (lanes p).footprint.upper helper)) →
    (Pairwise fun p q => (lanes p).footprint.SeparatedBy (lanes q).footprint (1 + 2 * (grow : ℤ))) →
    ∃ X : WallEventAtlas Q A (bound + 2 * grow + 2) (fun p => (lanes p).footprint.finsetCells)
        (fun p => (lanes p).normal),
      ∀ p j, (lanes p).footprint.lower j - (X.box p).lower j ≤ (grow : ℤ) ∧
        (X.box p).upper j - (lanes p).footprint.upper j ≤ (grow : ℤ) := by
  obtain ⟨minimum, hMinimum, build⟩ := (hP.deleteAxisPalette movie).exists_wallPhaseStationaryEnclosure_three
  refine ⟨minimum, hMinimum, ?_⟩
  intro M hM V B phase mesh fat reach bound A lanes grow Q hMin hFat hMP hReach hWide hNest hSize
    hWall hShort hHelp hPair
  let raw (p : V) := (lanes p).footprint
  have hSides (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  choose helper hHelper using hHelp
  have select (p : V) :=
    build A hSides (raw p) bound (lanes p).normal (helper p) (hHelper p).1 hMin hFat hMP hReach
      (hNest p) (hSize p) (fun j => (hWall p j).1) (fun j => (hWall p j).2) (hShort p)
      (fun j _ => hWide j) (hHelper p).2.1 (hHelper p).2.2 ((lanes p).footprint_charge_zero hP hM)
  choose E hE using select
  have hStep (p : V) := (hE p).2.2.2.2.1
  have hPos (p : V) (j : Fin 3) : (raw p).lower j < (raw p).upper j :=
    lt_of_sub_pos ((Int.natCast_pos.mpr hMinimum).trans_le (hSize p j))
  have hSep : Pairwise fun p q => (E p).SeparatedBy (E q) 1 := by
    intro p q hn
    have hs : (raw p).SeparatedBy (raw q) ((1 : ℤ) + (grow : ℤ) + (grow : ℤ)) := by
      rw [show (1 : ℤ) + grow + grow = 1 + 2 * (grow : ℤ) by omega]
      exact hPair hn
    exact HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions hs (hStep p) (hStep q)
  have hSmall (p : V) (j : Fin 3) (hj : j ≠ (lanes p).normal) :
      (paletteHalo (E p) 1).upper j - (paletteHalo (E p) 1).lower j ≤ ((bound + 2 * grow + 2 : ℕ) : ℤ) := by
    have h := (hE p).2.2.2.2.2.1 j hj
    change (E p).upper j + 1 - ((E p).lower j - 1) ≤ _
    push_cast
    omega
  exact ⟨WallEventAtlas.of_enclosures (A := A) raw E (fun p => (lanes p).normal) hPos
    (fun p => ⟨(hE p).1, (hE p).2.1, (hE p).2.2.1⟩) (fun p => (hE p).2.2.2.1)
    hSmall hSep (fun p => (hE p).2.2.2.2.2.2), hStep⟩

end ContinuousRectangleTilings.LiteralCohortTags
