import Theorems.RectangleTilingsMachineOuterStreamCuts
import Theorems.RectangleTilingsGuardedMachineParkedFaces

/-! Each original machine key retains a disjoint positive pair of
connectors. Bilateral parking supplies the exact cross-face guards. -/

set_option autoImplicit false
set_option maxHeartbeats 5900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray
open StraightMovieBridge
open scoped Classical

namespace MachineCollectorFace

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {face left right : ℤ}
  {upper bound minWidth : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {S : LiteralMoviePorts M movie face upper bound forward U} {C : LiteralMovieChronology left right M}
  {parked : Fin S.count → PeriodicMovieClip M movie}

theorem bridge_footprint_cells (F : MachineCollectorFace (P := P) (minWidth := minWidth) S C parked) (p : Fin S.count) :
    (F.bridge p).outgoing.footprint.finsetCells = (parked p).footprint.finsetCells := by
  have h := congrArg HalfOpenLatticeBox.finsetCells (F.footprint p)
  cases forward <;> exact h

theorem positive_disjoint_channels
    {κ : Type} {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}
    (R : FixedRunParking M movie A Finset.univ S.orientedParkingClip J obstacle gap margin)
    (F : MachineCollectorFace (P := P) (minWidth := minWidth) S C R.parked)
    (g : ℤ) (hGap : 0 ≤ g)
    (hOld : Pairwise fun p q => (S.footprint p).SeparatedBy (S.footprint q) g) :
    let channel (p : Fin S.count) := (F.original p).cells ∪ (F.bridge p).cells
    (∀ p, FiniteRegionTiling P (channel p)) ∧ Pairwise (fun p q => Disjoint (channel p) (channel q)) := by
  intro channel
  have hMix (p q : Fin S.count) : Disjoint (F.bridge p).cells (F.original q).cells := by
    apply (F.bridge p).disjoint_of_lane_disjoint (F.original q)
    rw [F.bridge_footprint_cells, F.original_footprint_cells]
    exact (R.clears_sources p (Finset.mem_univ _) q (Finset.mem_univ _)).disjoint_finsetCells (Int.natCast_nonneg _)
  refine ⟨fun p => (F.positiveOriginal p).union (F.positiveBridge p) (hMix p p).symm, ?_⟩
  intro p q hne
  change Disjoint ((F.original p).cells ∪ (F.bridge p).cells) ((F.original q).cells ∪ (F.bridge q).cells)
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  refine ⟨⟨?_, (hMix q p).symm⟩, hMix p q, ?_⟩
  · apply (F.original p).disjoint_of_lane_disjoint (F.original q)
    rw [F.original_footprint_cells, F.original_footprint_cells]
    exact (hOld hne).disjoint_finsetCells hGap
  · apply (F.bridge p).disjoint_of_lane_disjoint (F.bridge q)
    rw [F.bridge_footprint_cells, F.bridge_footprint_cells]
    exact (R.separated (Finset.mem_univ _) (Finset.mem_univ _) hne).disjoint_finsetCells (Int.natCast_nonneg _)

end MachineCollectorFace

theorem BilateralMachineUnaryParking.positive_machine_channels
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {start : ℤ} {H middle collar center leftWidth rightWidth leftBound rightBound : ℕ}
    {FL FR : Finset (Site 4)} {κ : Type}
    {T : MachineRecodingTiming M start H middle collar center}
    {L : LiteralMoviePorts M movie (start + (H : ℤ)) leftWidth leftBound true FL}
    {R : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) rightWidth rightBound false FR}
    {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {gap margin minWidth slotNeed : ℕ}
    (plan : BilateralMachineUnaryParking (P := P) T L R A J obstacle gap margin minWidth slotNeed)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    (F : MachineCollectorFace (P := P) (minWidth := minWidth) L C plan.left.parked)
    (D : MachineCollectorFace (P := P) (minWidth := minWidth) R C plan.right.parked)
    (g : ℤ) (hGap : 0 ≤ g)
    (hOldL : Pairwise fun p q => (L.footprint p).SeparatedBy (L.footprint q) g)
    (hOldR : Pairwise fun p q => (R.footprint p).SeparatedBy (R.footprint q) g) :
    let channelL (p : Fin L.count) := (F.original p).cells ∪ (F.bridge p).cells
    let channelR (p : Fin R.count) := (D.original p).cells ∪ (D.bridge p).cells
    let channel := Sum.elim channelL channelR
    (∀ p, FiniteRegionTiling P (channel p)) ∧ Pairwise (fun p q => Disjoint (channel p) (channel q)) := by
  intro channelL channelR channel
  obtain ⟨hPosL, hPairL⟩ := F.positive_disjoint_channels plan.left g hGap hOldL
  obtain ⟨hPosR, hPairR⟩ := D.positive_disjoint_channels plan.right g hGap hOldR
  have hCross (p : Fin L.count) (q : Fin R.count) : Disjoint (channelL p) (channelR q) := by
    change Disjoint ((F.original p).cells ∪ (F.bridge p).cells) ((D.original q).cells ∪ (D.bridge q).cells)
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · apply Finset.disjoint_left.mpr
      intro u hp hq
      have hL : u movie < T.left.upper := F.originalAway p u hp
      have hR : T.right.lower ≤ u movie := D.originalAway q u hq
      have hOrder := T.right_lower
      omega
    · apply (F.original p).disjoint_of_lane_disjoint (D.bridge q)
      rw [F.original_footprint_cells, D.bridge_footprint_cells]
      exact (plan.rightClearsLeftSource p q).symm.disjoint_finsetCells (Int.natCast_nonneg _)
    · apply (F.bridge p).disjoint_of_lane_disjoint (D.original q)
      rw [F.bridge_footprint_cells, D.original_footprint_cells]
      exact (plan.leftClearsRightSource p q).disjoint_finsetCells (Int.natCast_nonneg _)
    · apply (F.bridge p).disjoint_of_lane_disjoint (D.bridge q)
      rw [F.bridge_footprint_cells, D.bridge_footprint_cells]
      exact (plan.separated p q).disjoint_finsetCells (Int.natCast_nonneg _)
  refine ⟨fun p => Sum.rec hPosL hPosR p, ?_⟩
  rintro (p | p) (q | q) hne
  · exact hPairL (fun h => hne (congrArg Sum.inl h))
  · exact hCross p q
  · exact (hCross q p).symm
  · exact hPairR (fun h => hne (congrArg Sum.inr h))

end ContinuousRectangleTilings.ProjectedArray
