import Theorems.RectangleTilingsPositiveGroupedMachineCollar
import Theorems.RectangleTilingsPositiveLiteralMachineCollar
import Theorems.RectangleTilingsUnaryParkingNestedRegistry
import Theorems.RectangleTilingsMachineOuterStreamCuts

/-! Reuse the literal parked plan on the native registry and substitute
the genuine center arrivals into its solved collar reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open scoped Classical

variable {κ τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    {S : LiteralMoviePorts M movie face upper bound forward U}
    {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {Q : EventInterval} {arrival : ℤ} {gap margin minimum slotNeed : ℕ}
    (plan : OrientedUnaryParkingPlan (P := P) S A J obstacle Q arrival gap margin minimum slotNeed)

def withRegistry
    (native : Finset τ) (box : τ → HalfOpenLatticeBox 3)
    (hClear : ∀ p : Fin S.count, ∀ q ∈ native,
      (plan.parking.parked p).footprint.SeparatedBy (box q) (gap : ℤ)) :
    OrientedUnaryParkingPlan (P := P) S A native box Q arrival gap margin minimum slotNeed where
  parking := plan.parking.withRegistry native box (fun p _ => hClear p)
  chronology := plan.chronology
  count := plan.count
  steps := plan.steps.withRegistry native box (fun p _ => hClear p)
  slot_width := plan.slot_width
  source_end := plan.source_end

def withNestedRegistry
    (native : Finset τ) (box : τ → HalfOpenLatticeBox 3)
    (hCovered : ∀ p ∈ native, ∃ q ∈ J, (box p).IsNestedIn (obstacle q)) :
    OrientedUnaryParkingPlan (P := P) S A native box Q arrival gap margin minimum slotNeed :=
  plan.withRegistry native box
    (fun p => plan.parking.clears_nested_obstacle gap le_rfl native box hCovered p (Finset.mem_univ p))

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

namespace ContinuousRectangleTilings.ProjectedArray.MachineCollectorFace

open scoped Classical

variable {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {face left right : ℤ} {upper bound minimum : ℕ} {forward : Bool} {U : Finset (Site 4)}
    {S : LiteralMoviePorts M movie face upper bound forward U} {C : LiteralMovieChronology left right M}
    {parked : Fin S.count → PeriodicMovieClip M movie}
    (F : MachineCollectorFace (P := P) (minWidth := minimum) S C parked)

theorem exists_short_collar_plan_with_nested_registry
    {τ : Type} {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {gap margin slotNeed : ℕ} (Q : EventInterval)
    (native : Finset τ) (box : τ → HalfOpenLatticeBox 3)
    (hCovered : ∀ p ∈ native, ∃ q ∈ J, (box p).IsNestedIn (obstacle q))
    (hPlan : 0 < S.count → ∃ plan : S.OrientedUnaryParkingPlan (P := P) A J obstacle (Q.movieOriented forward)
      (Q.movieOriented forward).upper gap margin minimum slotNeed,
      (∀ p : Fin S.count, F.original p =
        if forward then plan.steps.X ⟨p, Finset.mem_univ _⟩ else (plan.steps.X ⟨p, Finset.mem_univ _⟩).reflect 0) ∧
      let short := Finset.univ.biUnion fun p => (plan.steps.Y p).cells
      let ambient := if forward then short else reflectRegion movie 0 short
      let window := fun u : Site 4 => if forward then u movie < Q.upper else Q.lower ≤ u movie
      (Finset.univ.biUnion fun p => (F.bridge p).cells).filter window = ambient.filter window) :
    0 < S.count → ∃ plan : S.OrientedUnaryParkingPlan (P := P) A native box (Q.movieOriented forward)
      (Q.movieOriented forward).upper gap margin minimum slotNeed,
      (∀ p : Fin S.count, F.original p =
        if forward then plan.steps.X ⟨p, Finset.mem_univ _⟩ else (plan.steps.X ⟨p, Finset.mem_univ _⟩).reflect 0) ∧
      let short := Finset.univ.biUnion fun p => (plan.steps.Y p).cells
      let ambient := if forward then short else reflectRegion movie 0 short
      let window := fun u : Site 4 => if forward then u movie < Q.upper else Q.lower ≤ u movie
      (Finset.univ.biUnion fun p => (F.bridge p).cells).filter window = ambient.filter window := by
  intro hPos
  obtain ⟨plan, hOriginal, hArrival⟩ := hPlan hPos
  exact ⟨plan.withNestedRegistry native box hCovered, hOriginal, hArrival⟩

theorem tile_collars_of_literal_parking
    {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {gap margin slotNeed : ℕ}
    (Q : EventInterval)
    (plan : S.OrientedUnaryParkingPlan (P := P) A J obstacle (Q.movieOriented forward)
      (Q.movieOriented forward).upper gap margin minimum slotNeed)
    (free foreign : Finset (Site 3))
    (hOriginal : ∀ p : Fin S.count, F.original p =
      if forward then plan.steps.X ⟨p, Finset.mem_univ _⟩ else (plan.steps.X ⟨p, Finset.mem_univ _⟩).reflect 0)
    (hArrivals : let short := Finset.univ.biUnion fun p => (plan.steps.Y p).cells
      let ambient := if forward then short else reflectRegion movie 0 short
      let window := fun u : Site 4 => if forward then u movie < Q.upper else Q.lower ≤ u movie
      (Finset.univ.biUnion fun p => (F.bridge p).cells).filter window = ambient.filter window)
    (hTile : FiniteRegionTiling P (extrudedRegion movie (Q.movieOriented forward).lower Q.width free \
      (extrudedRegion movie (Q.movieOriented forward).lower Q.width foreign ∪
        ((Finset.univ.biUnion fun p => (plan.steps.X p).cells) ∪ (Finset.univ.biUnion fun p => (plan.steps.Y p).cells))))) :
    FiniteRegionTiling P (extrudedRegion movie Q.lower Q.width free \
      (extrudedRegion movie Q.lower Q.width foreign ∪ Finset.univ.biUnion (fun p => (F.original p).cells ∪ (F.bridge p).cells))) := by
  let shortX := Finset.univ.biUnion fun p => (plan.steps.X p).cells
  let shortY := Finset.univ.biUnion fun p => (plan.steps.Y p).cells
  let XL := Finset.univ.biUnion fun p => (F.original p).cells
  let YL := Finset.univ.biUnion fun p => (F.bridge p).cells
  have hFirst : XL = if forward then shortX else reflectRegion movie 0 shortX := by
    cases forward
    · simp only [Bool.false_eq_true, if_false]
      rw [reflectRegion_biUnion]
      ext u
      simp only [XL, shortX, Finset.mem_biUnion, Finset.mem_univ, true_and, hOriginal, Bool.false_eq_true, if_false]
      exact ⟨fun ⟨p, hp⟩ => ⟨⟨p, Finset.mem_univ _⟩, (StraightMovieBridge.reflect_cells _ _) ▸ hp⟩,
        fun ⟨p, hp⟩ => ⟨p.val, (StraightMovieBridge.reflect_cells _ _).symm ▸ hp⟩⟩
    · simp only [if_true]
      ext u
      simp only [XL, shortX, Finset.mem_biUnion, Finset.mem_univ, true_and, hOriginal, if_true]
      exact ⟨fun ⟨p, hp⟩ => ⟨⟨p, Finset.mem_univ _⟩, hp⟩, fun ⟨p, hp⟩ => ⟨p.val, hp⟩⟩
  have hPort : (Finset.univ.biUnion fun p => (F.original p).cells ∪ (F.bridge p).cells) = XL ∪ YL := by
    ext u
    simp only [XL, YL, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, exists_or]
  rw [hPort]
  exact FiniteRegionTiling.tile_collar_with_actual_arrivals Q forward free foreign XL shortY shortX YL hFirst hArrivals.symm hTile

end ContinuousRectangleTilings.ProjectedArray.MachineCollectorFace
