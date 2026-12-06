import Theorems.RectangleTilingsCollectorMachineSourceInterleave

/-! The actual machine parking registry contains the previously parked
outside sources. Its proved obstacle clearance supplies every cross guard
when the original machine/outside tags are interleaved. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace ContinuousRectangleTilings

theorem CollectorSpatialCatalogue.interleave_registered_machine
    {α β μ ν κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    (L : Finset α) (R : Finset β) (F : Finset μ) (B : Finset ν)
    (outsideLeft : α → PeriodicMovieClip M movie) (outsideRight : β → PeriodicMovieClip M movie)
    (machineLeft : μ → PeriodicMovieClip M movie) (machineRight : ν → PeriodicMovieClip M movie)
    (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3) (cutoff minimum pad rawBound oldBound guard : ℕ)
    (hOutside : CollectorSpatialCatalogue M movie A (L.disjSum R) (Sum.elim outsideLeft outsideRight)
      J obstacle cutoff minimum pad rawBound oldBound guard)
    (hMachine : CollectorSpatialCatalogue M movie A (F.disjSum B) (Sum.elim machineLeft machineRight)
      (J.disjSum (L.disjSum R))
      (Sum.elim obstacle (fun p => ((Sum.elim outsideLeft outsideRight) p).footprint))
      cutoff minimum pad rawBound oldBound guard) :
    CollectorSpatialCatalogue M movie A ((L.disjSum F).disjSum (R.disjSum B))
      (Sum.elim (Sum.elim outsideLeft machineLeft) (Sum.elim outsideRight machineRight))
      J obstacle cutoff minimum pad rawBound oldBound guard := by
  have machinePhysical : CollectorSpatialCatalogue M movie A (F.disjSum B) (Sum.elim machineLeft machineRight)
      J obstacle cutoff minimum pad rawBound oldBound guard := {
    nested := hMachine.nested
    normal_positive := hMachine.normal_positive
    short_widths := hMachine.short_widths
    short_walls := hMachine.short_walls
    normal_walls := hMachine.normal_walls
    far := hMachine.far
    pair := hMachine.pair
    physical := fun p hp q hq => hMachine.physical p hp (.inl q) (Finset.inl_mem_disjSum.mpr hq) }
  apply CollectorSpatialCatalogue.interleave_machine L R F B outsideLeft outsideRight machineLeft machineRight
    J obstacle cutoff minimum pad rawBound oldBound guard hOutside machinePhysical
  intro p hp q hq
  exact (hMachine.physical q hq (.inr p) (Finset.inr_mem_disjSum.mpr hp)).symm

end ContinuousRectangleTilings
