import Theorems.RectangleTilingsScheduledRunFootprint
import Theorems.RectangleTilingsScheduledMovieRestore
import Theorems.RectangleTilingsOrientedScheduledRuns

/-! The actual complete physical run realization, independent of the
legacy packet's emission convention. Ports and positive complements
always refer to the actual selected reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

structure ScheduledRunPortPacket (P : Finset (Box 4)) (A B : HalfOpenLatticeBox 4)
    (movie normal : Fin 4) (M bottom top expansion a K : ℕ) (band : EventInterval)
    extends ScheduledRunFootprint A B movie normal M bottom top expansion band where
  count : ℕ
  port : Fin count → HalfOpenLatticeBox 4
  count_le : count ≤ K
  port_normal : ∀ p, B.lower normal ≤ (port p).lower normal ∧
    (port p).upper normal ≤ B.upper normal
  port_minimum : ∀ p j, j ≠ normal → (a : ℤ) ≤ (port p).upper j - (port p).lower j
  port_disjoint : Pairwise fun p q => Disjoint (port p).finsetCells (port q).finsetCells
  avoids_hole : Disjoint B.finsetCells (Finset.univ.biUnion fun p => (port p).finsetCells)
  footprint : B.finsetCells ∪ (Finset.univ.biUnion fun p => (port p).finsetCells) ⊆ reserve.finsetCells
  positive : FiniteRegionTiling P (reserve.finsetCells \
    (B.finsetCells ∪ (Finset.univ.biUnion fun p => (port p).finsetCells)))

def ScheduledRunPortPacket.ports {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K : ℕ} {band : EventInterval}
    (R : ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band) : Finset (Site 4) :=
  Finset.univ.biUnion fun p => (R.port p).finsetCells

def ScheduledRunPacket.toRunPortPacket {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K : ℕ} {band : EventInterval}
    (R : ScheduledRunPacket P A B movie normal M bottom top expansion a K band) :
    ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band where
  toScheduledRunFootprint := R.toRunFootprint
  count := R.count
  port := R.port
  count_le := R.count_le
  port_normal := fun p => ⟨(R.port_geometry p).1.ge, (R.port_geometry p).2.1.le⟩
  port_minimum := fun p => (R.port_geometry p).2.2.2
  port_disjoint := R.port_disjoint
  avoids_hole := R.avoids_hole
  footprint := R.footprint
  positive := R.positive

def OrientedScheduledRunPacket.toRunFootprint {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K : ℕ} {band : EventInterval} {forward : Bool}
    (R : OrientedScheduledRunPacket P A B movie normal M bottom top expansion a K band forward) :
    ScheduledRunFootprint A B movie normal M bottom top expansion band :=
  ⟨R.reserve, R.geometry, R.periodic_base⟩

def OrientedScheduledRunPacket.toRunPortPacket {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K : ℕ} {band : EventInterval} {forward : Bool}
    (R : OrientedScheduledRunPacket P A B movie normal M bottom top expansion a K band forward) :
    ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band where
  toScheduledRunFootprint := R.toRunFootprint
  count := R.count
  port := R.port
  count_le := R.count_le
  port_normal := fun p => ⟨(R.port_geometry p).1.ge, (R.port_geometry p).2.1.le⟩
  port_minimum := fun p => (R.port_geometry p).2.2.2
  port_disjoint := R.port_disjoint
  avoids_hole := R.avoids_hole
  footprint := R.footprint
  positive := R.positive

structure ScheduledMovieRealization {ι : Type} [DecidableEq ι] {P : Finset (Box 4)}
    {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
    {movie : Fin 4} {M : ℕ+} {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK) where
  expansion : ℕ
  minSide : ℕ
  portBound : ℕ
  packet : ∀ r : PhysicalRunIndex I kind, ScheduledRunPortPacket P A (B r.val) movie (physicalRunAxis r).val M
    bottom top expansion minSide portBound (S.band (S.assign r))
  run_disjoint : Pairwise fun p q => Disjoint (packet p).reserve.finsetCells (packet q).reserve.finsetCells
  run_avoids_physical : ∀ p q, q ∈ I → p.val ≠ q → Disjoint (packet p).reserve.finsetCells (B q).finsetCells

namespace ScheduledMovieRealization

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}

def ofLegacy (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK) :
    ScheduledMovieRealization S where
  expansion := oldExpansion
  minSide := oldA
  portBound := oldK
  packet := fun r => (S.packet r).toRunPortPacket
  run_disjoint := S.run_disjoint
  run_avoids_physical := S.run_avoids_physical

def ofOrientedFamily (expansion a K : ℕ) (forward : PhysicalRunIndex I kind → Bool)
    (packet : ∀ r : PhysicalRunIndex I kind,
      OrientedScheduledRunPacket P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K
        (S.band (S.assign r)) (forward r))
    (hDis : Pairwise fun p q => Disjoint (packet p).reserve.finsetCells (packet q).reserve.finsetCells)
    (hAvoid : ∀ p q, q ∈ I → p.val ≠ q → Disjoint (packet p).reserve.finsetCells (B q).finsetCells) :
    ScheduledMovieRealization S where
  expansion := expansion
  minSide := a
  portBound := K
  packet := fun r => (packet r).toRunPortPacket
  run_disjoint := hDis
  run_avoids_physical := hAvoid

def runFootprint (R : ScheduledMovieRealization S) (r : PhysicalRunIndex I kind) :
    ScheduledRunFootprint A (B r.val) movie (physicalRunAxis r).val M bottom top R.expansion (S.band (S.assign r)) :=
  (R.packet r).toScheduledRunFootprint

def physicalBox (R : ScheduledMovieRealization S) (p : ι) : HalfOpenLatticeBox 4 :=
  if h : p ∈ I ∧ (kind p).isBaseRun = true then (R.packet ⟨p, h⟩).reserve else B p

def rawPhysical (_R : ScheduledMovieRealization S) : Finset (Site 4) := I.biUnion fun p => (B p).finsetCells

def wrappedPhysical (R : ScheduledMovieRealization S) : Finset (Site 4) := I.biUnion fun p => (R.physicalBox p).finsetCells

def runChannels (R : ScheduledMovieRealization S) : Finset (Site 4) :=
  (physicalRunInventory I kind).biUnion fun r => (R.packet r).ports

theorem ofLegacy_wrappedPhysical : (ofLegacy S).wrappedPhysical = S.wrappedPhysical := by
  unfold wrappedPhysical ScheduledDirectionalMovie.wrappedPhysical
  apply Finset.biUnion_congr rfl
  intro p _hp
  unfold physicalBox scheduledMoviePhysicalBox
  split_ifs <;> rfl

theorem ofLegacy_runChannels : (ofLegacy S).runChannels = S.runChannels := rfl

end ScheduledMovieRealization
end ContinuousRectangleTilings
