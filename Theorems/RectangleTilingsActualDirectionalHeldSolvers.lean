import Theorems.RectangleTilingsActualDirectionalPrepared
import Theorems.RectangleTilingsActualCapHeldAtlas

/-! Choose the actual held-room compilers and read their gap and depth
requirements at the exact carrier counts used by the shared movie. -/

set_option autoImplicit false
set_option maxHeartbeats 19500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray LiteralCohortTags
open scoped Classical

def ActualOrdinaryHeldAtlasAt (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (scale bound neededGap depth : ℕ) : Prop :=
  ∀ {events : ℕ} (B : HalfOpenLatticeBox 3)
    (compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3)
    (mesh fat actualGap : ℕ) (held : ArrayBoundary P movie scale)
    (H : CausalHoldingRoomCatalogue compartments mesh actualGap held)
    (long : H.Slot → Fin 3),
    0 < mesh → fat ≤ mesh → (M : ℕ) ∣ mesh → neededGap ≤ actualGap → depth ≤ mesh →
    (∀ p, (H.template p).carriers.card ≤ bound) →
    (∀ tag j, B.lower j + (max fat 1 : ℕ) ≤ (compartments tag).lower j ∧
      (compartments tag).upper j + (max fat 1 : ℕ) ≤ B.upper j) →
    ∃ atlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B 0 mesh fat (mesh + 2)
      (fun p => (held.restrictKeys (H.template p).carriers).footprintSupport) long,
      atlas.box = H.room ∧
      Finset.univ.biUnion (fun p => (held.restrictKeys (H.template p).carriers).footprintSupport) = held.footprintSupport

def ActualCapHeldAtlasAt (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (scale capGap depth : ℕ) : Prop :=
  ∀ {ι : Type} {B : HalfOpenLatticeBox 3} {events : ℕ}
    {I : Finset ι} {obs : ι → HalfOpenLatticeBox 3} {side width depth' margin outerMargin guard : ℕ}
    (G : SharedMovieEndpointGrid M events B I obs side width depth' margin outerMargin guard)
    (tag : MovieEndpointTag M events) (U : ArrayBoundary P movie scale) (mesh : ℕ+) (fat : ℕ),
    let extra := max capGap (mesh : ℕ)
    let grow := extra + (mesh : ℕ)
    let short := scale * (M : ℕ) + 2 * grow
    let actual (p : ↥U.carriers) := (arrayFootprint movie (U.atom p.val) scale).finsetCells
    (M : ℕ) ∣ (mesh : ℕ) → fat ≤ (mesh : ℕ) → depth ≤ (mesh : ℕ) → grow ≤ margin → max fat 1 ≤ outerMargin →
    (∀ p ∈ U.carriers, (arrayFootprint movie (U.atom p) scale).IsNestedIn (G.room tag)) →
    ((U.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (U.atom p) scale).SeparatedBy (arrayFootprint movie (U.atom q) scale)
        ((2 * grow + 1 : ℕ) : ℤ)) →
    ∃ T : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B 0 mesh fat (short + 2) actual (fun _ => 0),
      Finset.univ.biUnion actual = U.footprintSupport ∧
      (∀ p, (T.box p).IsNestedIn G.machine) ∧
      (∀ p t, t ≠ tag → ∀ δ : ℕ, δ + grow ≤ margin → (G.room t).SeparatedBy (T.box p) (δ : ℤ)) ∧
      (∀ p (R : HalfOpenLatticeBox 3) (δ : ℕ),
        R.SeparatedBy (arrayFootprint movie (U.atom p.val) scale) ((δ + grow : ℕ) : ℤ) →
        R.SeparatedBy (T.box p) (δ : ℤ))

structure ActualDirectionalHeldSolvers (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (scale : ℕ) where
  ordinaryGap : ℕ → ℕ
  ordinaryDepth : ℕ → ℕ
  capGap : ℕ
  capDepth : ℕ
  ordinary : ∀ bound, ActualOrdinaryHeldAtlasAt P M movie scale bound (ordinaryGap bound) (ordinaryDepth bound)
  cap : ActualCapHeldAtlasAt P M movie scale capGap capDepth

def ActualDirectionalHeldSolvers.requests {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
    (H : ActualDirectionalHeldSolvers P M movie scale) : ActualDirectionalPlanRequests where
  bankMesh := 1
  work := fun _ => 0
  work_mono := fun _ _ _ => le_rfl
  room := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  basePadding := 0
  sourceSpace := 0
  topGap := 0
  runGuard := 0
  runBuffer := 0
  ordinaryHeldGap := H.ordinaryGap
  ordinaryHeldDepth := H.ordinaryDepth
  capAtlasGap := H.capGap
  capAtlasDepth := H.capDepth
  extraStationary := 0
  extraCapNative := 0
  stationaryWidth := 0
  stationaryMinimum := 0
  stationaryGuard := 0
  far := 0

theorem TwoAxisCondition.exists_actualDirectionalWithHeldSolvers_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4)
    (registryMinimum bankMinimum bridgeMinimum : ℕ) :
    ∃ D : ℕ, 0 < D ∧
      ∀ (M : ℕ+) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
      ∃ U : ActualDirectionalMovieStartup P M movie,
        U.registryMinimum = registryMinimum ∧ U.bankMinimum = bankMinimum ∧ U.bridgeMinimum = bridgeMinimum ∧
        Nonempty (ActualDirectionalHeldSolvers P M movie U.scale) := by
  obtain ⟨dU, hdU, start⟩ := hP.exists_actualDirectionalMovieStartup_withPrerequisites_four movie
  obtain ⟨dO, _, ordinary⟩ := exists_positiveCausalHoldingRoomAtlas_three hP movie
  obtain ⟨dC, _, cap⟩ := exists_actualCapHeldAtlas_four hP movie
  let D := dU + dO + dC + bankMinimum
  refine ⟨D, by dsimp [D]; omega, ?_⟩
  intro M hM hDM
  dsimp only [D] at hDM
  obtain ⟨minimumOrdinary, _, ordinary⟩ := ordinary M hM (by omega)
  obtain ⟨minimumCap, _, cap⟩ := cap M hM (by omega)
  let need : ActualDirectionalEarlyPrerequisites :=
    ⟨registryMinimum, bankMinimum, bridgeMinimum, max minimumOrdinary minimumCap⟩
  have hBank : bankMinimum ≤ (M : ℕ) := by omega
  obtain ⟨U, hr, hb, hh, hScale⟩ := start M hM (by omega) need hBank
  have holdOrdinary (bound : ℕ) : ∃ neededGap depth,
      ActualOrdinaryHeldAtlasAt P M movie U.scale bound neededGap depth :=
    ordinary U.scale ((le_max_left _ _).trans hScale) bound
  choose ordinaryGap ordinaryDepth ordinary using holdOrdinary
  obtain ⟨capGap, capDepth, cap⟩ := cap U.scale ((le_max_right _ _).trans hScale)
  exact ⟨U, hr, hb, hh, ⟨⟨ordinaryGap, ordinaryDepth, capGap, capDepth, ordinary, cap⟩⟩⟩

end ContinuousRectangleTilings