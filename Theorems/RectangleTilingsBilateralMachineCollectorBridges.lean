import Theorems.RectangleTilingsBilateralMachineCollectorCatalogue
import Theorems.RectangleTilingsForwardUnaryParkingCharge
import Theorems.RectangleTilingsBackwardUnaryParkingCharge
import Theorems.RectangleTilingsUnaryParkingTemporalBounds
import Theorems.RectangleTilingsActualConstructedCollectorPhase
import Theorems.RectangleTilingsParkedCollectorArrivalReadback

/-! Extend the actual bilateral machine's parked connectors to the
selected collector cells. Keep every literal original source and every
already compiled unary collar on its original clock. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray
open StraightMovieBridge
open scoped Classical

structure MachineCollectorFace {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {face left right : ℤ} {upper bound minWidth : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (S : LiteralMoviePorts M movie face upper bound forward U)
    (C : LiteralMovieChronology left right M) (parked : Fin S.count → PeriodicMovieClip M movie) where
  original : Fin S.count → StraightMovieBridge M movie
  bridge : Fin S.count → StraightMovieBridge M movie
  sourceCells : ∀ p, (orientedSource forward (original p)).movieCells = (S.box p).finsetCells
  originalAway : ∀ p u, u ∈ (original p).cells → if forward then u movie < left else right ≤ u movie
  phase : ∀ p, (orientedCollector forward (bridge p)).phaseGroup = (S.orientedParkingClip p).phaseGroup
  footprint : ∀ p, (orientedCollector forward (bridge p)).footprint = (parked p).footprint
  normal : ∀ p, (orientedCollector forward (bridge p)).normal = (parked p).normal
  terminalTime : ∀ p, if forward then
    (bridge p).cut ≤ left ∧ (bridge p).arrival = (C.cell (actualCollectorReceive bridge p)).lower ∧
      (bridge p).arrivalWidth ≤ (C.cell (actualCollectorReceive bridge p)).width
    else right ≤ (bridge p).arrival ∧ (bridge p).cut = (C.cell (actualCollectorEmit bridge p)).upper ∧
      (bridge p).outgoing.width ≤ (C.cell (actualCollectorEmit bridge p)).width
  width : ∀ p, minWidth ≤ (orientedCollector forward (bridge p)).width ∧
    (orientedCollector forward (bridge p)).width < minWidth + (M : ℕ)
  positiveOriginal : ∀ p, FiniteRegionTiling P (original p).cells
  positiveBridge : ∀ p, FiniteRegionTiling P (bridge p).cells
  charge : ∀ p, finiteRegionCharge P (S.box p).finsetCells +
    finiteRegionCharge P (orientedCollector forward (bridge p)).movieCells = 0

private def univKey {α : Type} [Fintype α] (p : α) : ↥(Finset.univ : Finset α) := by
  classical
  exact ⟨p, Finset.mem_univ _⟩

private theorem univKey_bridgeUnion {α : Type} [Fintype α] {M : ℕ+} {movie : Fin 4}
    (Y : ↥(Finset.univ : Finset α) → StraightMovieBridge M movie) :
    (Finset.univ.biUnion fun p : α => (Y (univKey p)).cells) =
      Finset.univ.biUnion fun p : ↥(Finset.univ : Finset α) => (Y p).cells := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨p, hp⟩ => ⟨univKey p, hp⟩, fun ⟨p, hp⟩ => ⟨p.val, hp⟩⟩

private theorem reflect_incoming_movieCells {M : ℕ+} {movie : Fin 4}
    (Y : StraightMovieBridge M movie) :
    (Y.reflect 0).incoming.movieCells = reflectRegion movie 0 Y.outgoing.movieCells := by
  rw [PeriodicMovieClip.movieCells, PeriodicMovieClip.movieCells, reflectRegion_movie_extruded]
  rfl

private def emptyMachineCollectorFace {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {face left right : ℤ} {upper bound minWidth : ℕ} {forward : Bool} {U : Finset (Site 4)}
    {S : LiteralMoviePorts M movie face upper bound forward U}
    {C : LiteralMovieChronology left right M} {parked : Fin S.count → PeriodicMovieClip M movie}
    (hNone : ¬ 0 < S.count) : MachineCollectorFace (P := P) (minWidth := minWidth) S C parked := by
  have impossible (p : Fin S.count) : False := hNone (Nat.zero_lt_of_lt p.isLt)
  exact ⟨fun p => (impossible p).elim, fun p => (impossible p).elim, fun p => (impossible p).elim,
    fun p => (impossible p).elim, fun p => (impossible p).elim, fun p => (impossible p).elim,
    fun p => (impossible p).elim, fun p => (impossible p).elim, fun p => (impossible p).elim,
    fun p => (impossible p).elim, fun p => (impossible p).elim, fun p => (impossible p).elim⟩

theorem BilateralMachineUnaryParking.exists_uniform_collectorBridges {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) {M : ℕ+} {movie : Fin 4}
    (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧
    ∀ {κ : Type} {start : ℤ} {H middle collar center leftWidth rightWidth leftBound rightBound : ℕ}
    {FL FR : Finset (Site 4)} {A : HalfOpenLatticeBox 3} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin minWidth slotNeed : ℕ}
    {T : MachineRecodingTiming M start H middle collar center}
    {S : LiteralMoviePorts M movie (start + (H : ℤ)) leftWidth leftBound true FL}
    {R : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) rightWidth rightBound false FR}
    (plan : BilateralMachineUnaryParking (P := P) T S R A J obstacle gap margin minWidth slotNeed)
    (C : LiteralMovieChronology T.left.upper T.right.lower M),
    C.count = 3 * (M : ℕ) → (∀ k < C.count, minWidth + (M : ℕ) ≤ (C.cell k).width) →
    (∀ p j, j ≠ (S.orientedParkingClip p).normal →
      (transverse : ℤ) ≤ (S.orientedParkingClip p).footprint.upper j - (S.orientedParkingClip p).footprint.lower j) →
    (∀ p j, j ≠ (R.orientedParkingClip p).normal →
      (transverse : ℤ) ≤ (R.orientedParkingClip p).footprint.upper j - (R.orientedParkingClip p).footprint.lower j) →
    ∃ F : MachineCollectorFace (P := P) (minWidth := minWidth) S C plan.left.parked,
    ∃ B : MachineCollectorFace (P := P) (minWidth := minWidth) R C plan.right.parked,
      (0 < S.count → ∃ D : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) S A J obstacle T.left
        T.left.upper gap margin minWidth slotNeed,
        D.parking = plan.left ∧ (∀ p, F.original p = D.steps.X (univKey p)) ∧
        ((Finset.univ.biUnion fun p => (F.bridge p).cells).filter fun u => u movie < T.left.upper) =
          ((Finset.univ.biUnion fun p => (D.steps.Y p).cells).filter fun u => u movie < T.left.upper)) ∧
      (0 < R.count → ∃ D : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) R A J obstacle
        (T.right.movieOriented false) (T.right.movieOriented false).upper gap margin minWidth slotNeed,
        D.parking = plan.right ∧ (∀ p, B.original p = (D.steps.X (univKey p)).reflect 0) ∧
        ((Finset.univ.biUnion fun p => (B.bridge p).cells).filter fun u => T.right.lower ≤ u movie) =
          ((reflectRegion movie 0 (Finset.univ.biUnion fun p => (D.steps.Y p).cells)).filter
            fun u => T.right.lower ≤ u movie)) := by
  obtain ⟨nF, hnF, buildF⟩ := FixedRunParking.UnaryParkingConnectors.exists_uniform_chargedForwardArrivals_at_literalCollectorPhaseSlots
    (movie := movie) hP hM
  obtain ⟨nB, _, buildB⟩ := FixedRunParking.UnaryParkingConnectors.exists_uniform_chargedBackwardArrivals_at_literalCollectorPhaseSlots
    (movie := movie) hP hM
  refine ⟨max nF nB, hnF.trans_le (le_max_left _ _), ?_⟩
  intro κ start H middle collar center lw rw lb rb FL FR A J obstacle gap margin minWidth slotNeed T S R plan C hCount hSlot hF hB
  have leftFace : ∃ F : MachineCollectorFace (P := P) (minWidth := minWidth) S C plan.left.parked,
      0 < S.count → ∃ D : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) S A J obstacle T.left
        T.left.upper gap margin minWidth slotNeed,
        D.parking = plan.left ∧ (∀ p, F.original p = D.steps.X (univKey p)) ∧
        ((Finset.univ.biUnion fun p => (F.bridge p).cells).filter fun u => u movie < T.left.upper) =
          ((Finset.univ.biUnion fun p => (D.steps.Y p).cells).filter fun u => u movie < T.left.upper) := by
    by_cases hPos : 0 < S.count
    · obtain ⟨D, hD⟩ := plan.leftPlan hPos
      obtain ⟨Y, hY, hRead⟩ := buildF D.steps C hCount le_rfl (Int.ModEq.refl _) hSlot
        (fun p _ j hj => (Int.ofNat_le.mpr (le_max_left nF nB)).trans (hF p j hj))
      have hSource (p : Fin S.count) : (S.orientedParkingClip p).movieCells = (S.box p).finsetCells := by
        simpa only [if_true] using S.unorientParkingClip_region p
      refine ⟨⟨fun p => D.steps.X (univKey p), fun p => Y (univKey p), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro p
        change (D.steps.X (univKey p)).outgoing.movieCells = _
        rw [D.steps.sourceExact (univKey p)]
        exact hSource p
      · intro p u hu
        exact (((D.steps.X (univKey p)).mem_cells_iff_interval u).mp hu).2.1.trans_le
          (D.steps.temporal_bounds (univKey p)).2.1
      · exact fun p => (hY (univKey p)).2.2.2.2.2.1
      · intro p
        change (Y (univKey p)).incoming.footprint = _
        rw [(hY (univKey p)).2.2.2.2.2.2.2.2.1, hD]
        rfl
      · intro p
        exact congrArg Prod.fst ((hY (univKey p)).2.2.2.2.2.1.trans
          (plan.left.collector_phase_preserved p (Finset.mem_univ _)).symm)
      · intro p
        exact ⟨(hY (univKey p)).2.1, (hY (univKey p)).2.2.1, (hY (univKey p)).2.2.2.2.1⟩
      · intro p
        change minWidth ≤ (Y (univKey p)).arrivalWidth ∧
          (Y (univKey p)).arrivalWidth < minWidth + (M : ℕ)
        rw [(hY (univKey p)).2.2.2.1]
        exact (D.steps.widths (univKey p)).2.2.2.2
      · exact fun p => D.steps.Xpositive (univKey p)
      · exact fun p => (hY (univKey p)).2.2.2.2.2.2.2.2.2.1
      · intro p
        rw [← hSource p]
        exact (hY (univKey p)).2.2.2.2.2.2.2.2.2.2
      · intro _
        exact ⟨D, hD, fun _ => rfl, by rwa [univKey_bridgeUnion Y]⟩
    · exact ⟨emptyMachineCollectorFace hPos, fun h => (hPos h).elim⟩
  have rightFace : ∃ B : MachineCollectorFace (P := P) (minWidth := minWidth) R C plan.right.parked,
      0 < R.count → ∃ D : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) R A J obstacle
        (T.right.movieOriented false) (T.right.movieOriented false).upper gap margin minWidth slotNeed,
        D.parking = plan.right ∧ (∀ p, B.original p = (D.steps.X (univKey p)).reflect 0) ∧
        ((Finset.univ.biUnion fun p => (B.bridge p).cells).filter fun u => T.right.lower ≤ u movie) =
          ((reflectRegion movie 0 (Finset.univ.biUnion fun p => (D.steps.Y p).cells)).filter
            fun u => T.right.lower ≤ u movie) := by
    by_cases hPos : 0 < R.count
    · obtain ⟨D, hD⟩ := plan.rightPlan hPos
      have hEnd : (T.right.movieOriented false).upper = 0 - T.right.lower := by
        change -T.right.lower = 0 - T.right.lower
        ring
      have hEndPhase : (T.right.movieOriented false).upper ≡ 0 - T.right.lower [ZMOD (M : ℤ)] :=
        hEnd ▸ Int.ModEq.refl _
      obtain ⟨Y, hY, hRead⟩ := buildB D.steps C 0 hCount hEnd.le hEndPhase hSlot
        (fun p _ j hj => (Int.ofNat_le.mpr (le_max_right nF nB)).trans (hB p j hj))
      have hSource (p : Fin R.count) : reflectRegion movie 0 (R.orientedParkingClip p).movieCells = (R.box p).finsetCells := by
        simpa only [Bool.false_eq_true, if_false] using R.unorientParkingClip_region p
      refine ⟨⟨fun p => (D.steps.X (univKey p)).reflect 0, fun p => Y (univKey p), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro p
        change ((D.steps.X (univKey p)).reflect 0).incoming.movieCells = _
        rw [reflect_incoming_movieCells, D.steps.sourceExact (univKey p)]
        exact hSource p
      · intro p u hu
        have ht := (((D.steps.X (univKey p)).reflect 0).mem_cells_iff_interval u |>.mp hu).1
        change 0 - ((D.steps.X (univKey p)).arrival + ((D.steps.X (univKey p)).arrivalWidth : ℤ)) ≤ u movie at ht
        have hBefore : (D.steps.X (univKey p)).arrival + ((D.steps.X (univKey p)).arrivalWidth : ℤ) ≤
            -T.right.lower := (D.steps.temporal_bounds (univKey p)).2.1
        change T.right.lower ≤ u movie
        omega
      · exact fun p => (hY (univKey p)).2.2.2.2.1
      · intro p
        change (Y (univKey p)).outgoing.footprint = _
        rw [(hY (univKey p)).2.2.2.2.2.2.2.1, hD]
        rfl
      · intro p
        exact congrArg Prod.fst ((hY (univKey p)).2.2.2.2.1.trans
          (plan.right.collector_phase_preserved p (Finset.mem_univ _)).symm)
      · intro p
        exact ⟨(hY (univKey p)).2.1, (hY (univKey p)).1, (hY (univKey p)).2.2.2.1⟩
      · intro p
        change minWidth ≤ (Y (univKey p)).outgoing.width ∧
          (Y (univKey p)).outgoing.width < minWidth + (M : ℕ)
        rw [(hY (univKey p)).2.2.1]
        exact (D.steps.widths (univKey p)).2.2.2.2
      · intro p
        rw [StraightMovieBridge.reflect_cells]
        exact (D.steps.Xpositive (univKey p)).reflect movie 0
      · exact fun p => (hY (univKey p)).2.2.2.2.2.2.2.2.1
      · intro p
        rw [← hSource p]
        exact (hY (univKey p)).2.2.2.2.2.2.2.2.2
      · intro _
        refine ⟨D, hD, fun _ => rfl, ?_⟩
        rw [univKey_bridgeUnion Y]
        simpa only [hEnd, sub_sub_cancel] using hRead
    · exact ⟨emptyMachineCollectorFace hPos, fun h => (hPos h).elim⟩
  obtain ⟨F, hReadF⟩ := leftFace
  obtain ⟨B, hReadB⟩ := rightFace
  exact ⟨F, B, hReadF, hReadB⟩

end ContinuousRectangleTilings.ProjectedArray
