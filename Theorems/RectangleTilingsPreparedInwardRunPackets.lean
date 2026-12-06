import Theorems.RectangleTilingsActualDirectionalPrepared
import Theorems.RectangleTilingsCausalSideRunCoverage

/-! Reuse the scheduler's exact run packets on the literal inward event
calendar, with no change to either face or source region. -/
set_option autoImplicit false
set_option maxHeartbeats 8800000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan

open ProjectedArray
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}

structure InwardRunPackets where
  source : ∀ r : PhysicalRunIndex I kind, ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val
    M U.floor.bottom top W.expansion W.minSide W.portBound L.runBuffer
    (S.band (S.assign r)) (S.towardCollector (S.assign r))
  packet_eq : ∀ r, W.packet r = (source r).packet
  width : ∀ r p j, j ≠ (physicalRunAxis r).val →
    ((source r).packet.port p).upper j - ((source r).packet.port p).lower j ≤ (U.machine.rawBound : ℤ)
  pair : ∀ r, Pairwise fun p q =>
    ((source r).packet.port p).SeparatedBy ((source r).packet.port q) (U.runPairGap : ℤ)
  normal : ∀ r p, (W.minSide : ℤ) ≤ ((source r).packet.port p).upper (physicalRunAxis r).val -
    ((source r).packet.port p).lower (physicalRunAxis r).val
  transverse : ∀ r p j, j ≠ (physicalRunAxis r).val → j ≠ movie →
    (U.runPairGap : ℤ) ≤ ((source r).packet.port p).lower j - A.lower j ∧
    (U.runPairGap : ℤ) ≤ A.upper j - ((source r).packet.port p).upper j

theorem Prepared.exists_inwardRunPackets (V : L.Prepared W phase clearance size) :
    ∃ Q : ∀ r : PhysicalRunIndex I kind, ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val
      M U.floor.bottom top W.expansion W.minSide W.portBound L.runBuffer
      (S.band (S.assign r)) (S.towardCollector (S.assign r)),
      (∀ r, W.packet r = (Q r).packet) ∧
      (∀ r p j, j ≠ (physicalRunAxis r).val →
        ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (U.machine.rawBound : ℤ)) ∧
      (∀ r, Pairwise fun p q => ((Q r).packet.port p).SeparatedBy ((Q r).packet.port q) (U.runPairGap : ℤ)) ∧
      (∀ r p, (W.minSide : ℤ) ≤ ((Q r).packet.port p).upper (physicalRunAxis r).val -
        ((Q r).packet.port p).lower (physicalRunAxis r).val) ∧
      (∀ r p j, j ≠ (physicalRunAxis r).val → j ≠ movie →
        (U.runPairGap : ℤ) ≤ ((Q r).packet.port p).lower j - A.lower j ∧
        (U.runPairGap : ℤ) ≤ A.upper j - ((Q r).packet.port p).upper j) := by
  have selected (r : PhysicalRunIndex I kind) :
      ∃ Q : ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M U.floor.bottom top
        W.expansion W.minSide W.portBound L.runBuffer (S.band (S.assign r)) (S.towardCollector (S.assign r)),
      W.packet r = Q.packet ∧
      (∀ p j, j ≠ (physicalRunAxis r).val →
        (Q.packet.port p).upper j - (Q.packet.port p).lower j ≤ (U.machine.rawBound : ℤ)) ∧
      (Pairwise fun p q => (Q.packet.port p).SeparatedBy (Q.packet.port q) (U.runPairGap : ℤ)) ∧
      (∀ p, (W.minSide : ℤ) ≤ (Q.packet.port p).upper (physicalRunAxis r).val -
        (Q.packet.port p).lower (physicalRunAxis r).val) ∧
      ∀ p j, j ≠ (physicalRunAxis r).val → j ≠ movie →
        (U.runPairGap : ℤ) ≤ (Q.packet.port p).lower j - A.lower j ∧
        (U.runPairGap : ℤ) ≤ A.upper j - (Q.packet.port p).upper j := by
    obtain ⟨Q, hPacket, hWidth, hPair, hNormal, hMargin, _⟩ := V.protectedRun r
    exact ⟨Q, hPacket, fun p j hj => (hWidth p j hj).trans (Int.ofNat_le.mpr U.raw_run), hPair, hNormal, hMargin⟩
  choose Q hPacket hWidth hPair hNormal hMargin using selected
  exact ⟨Q, hPacket, hWidth, hPair, hNormal, hMargin⟩


def Prepared.inwardRunPackets (V : L.Prepared W phase clearance size) :
    InwardRunPackets (W := W) (L := L) := by
  let h := V.exists_inwardRunPackets
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1,
    h.choose_spec.2.2.2.1, h.choose_spec.2.2.2.2⟩

def InwardRunPackets.forwardRegion (pack : InwardRunPackets (W := W) (L := L)) : Finset (Site 4) :=
  (Finset.univ : Finset ↥S.forwardEvents).biUnion fun c =>
    S.protectedRunSourceRegion S.towardCollector pack.source c.val

def InwardRunPackets.backwardRegion (pack : InwardRunPackets (W := W) (L := L)) : Finset (Site 4) :=
  (Finset.univ : Finset ↥S.backwardEvents).biUnion fun c =>
    S.protectedRunSourceRegion S.towardCollector pack.source c.val

theorem InwardRunPackets.cover (pack : InwardRunPackets (W := W) (L := L)) :
    pack.forwardRegion ∪ pack.backwardRegion = W.runChannels :=
  S.protectedRunSourceRegions_side_cover S.towardCollector pack.source W
    (fun r => congrArg (fun p => p.ports) (pack.packet_eq r))

end ContinuousRectangleTilings.ActualDirectionalMoviePlan
