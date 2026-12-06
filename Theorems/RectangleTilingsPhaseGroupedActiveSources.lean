import Theorems.RectangleTilingsBoundaryRetainingFamilies
import Theorems.RectangleTilingsPhaseTerminalNormalMargins
import Theorems.RectangleTilingsScheduledStreamPhase

/-! An original producer group is either wholly active in a normal
block or absent. Boundary-retaining lanes preserve this support. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem PeriodicMovieClip.phaseGroup_congr_normal {M : ℕ+} {movie : Fin 4}
    {C D : PeriodicMovieClip M movie} (hn : C.normal = D.normal)
    (hl : C.normalStart = D.normalStart) : C.phaseGroup = D.phaseGroup := by
  apply Prod.ext
  · exact hn
  · apply Fin.ext
    change (C.normalStart % (M : ℤ)).toNat = (D.normalStart % (M : ℤ)).toNat
    rw [hl]

theorem BoundaryRetainingLane.terminal_normalWallMargins
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {C : PeriodicMovieClip M movie}
    {W : EventInterval} {forward : Bool} {height terminalMin : ℕ}
    (L : BoundaryRetainingLane P C W forward height terminalMin) (A : HalfOpenLatticeBox 4) (floor : ℕ)
    (hC : C.NormalWallMargins A floor) : L.terminal.NormalWallMargins A floor := by
  obtain ⟨_, _, ha, hl, hN, _⟩ := L.terminal_normalSupport
  exact (PeriodicMovieClip.normalWallMargins_congr A floor ha hl hN).mpr hC

theorem activePhaseSource_groups {ι σ : Type} {M : ℕ+} {movie : Fin 4}
    (I : Finset ι) (key : ι → σ) (clip : ι → PeriodicMovieClip M movie)
    (group : CollectorPhaseGroup M) (z : ℤ)
    (hCommon : ∀ p ∈ I, ∀ q ∈ I, key p = key q →
      (clip p).normal = (clip q).normal ∧ (clip p).normalStart = (clip q).normalStart ∧
      (clip p).normalLength = (clip q).normalLength) :
    let active := I.filter fun p => (clip p).phaseGroup = group ∧
      (clip p).normalStart ≤ z ∧ z < (clip p).normalStart + ((clip p).normalLength : ℤ)
    let groups := active.image key
    let members := fun s => I.filter fun p => key p = s
    (groups.biUnion members) = active ∧
      (∀ s ∈ groups, (members s).Nonempty) ∧
      ((groups : Set σ).PairwiseDisjoint members) := by
  intro active groups members
  have hEq : groups.biUnion members = active := by
    ext p
    constructor
    · intro hp
      obtain ⟨s, hs, hp⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hs
      obtain ⟨hpI, hpK⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqI, hActive⟩ := Finset.mem_filter.mp hq
      obtain ⟨hn, hl, hN⟩ := hCommon p hpI q hqI (hpK.trans heq.symm)
      refine Finset.mem_filter.mpr ⟨hpI, ?_⟩
      rw [PeriodicMovieClip.phaseGroup_congr_normal hn hl, hl, hN]
      exact hActive
    · intro hp
      have hpI := (Finset.mem_filter.mp hp).1
      exact Finset.mem_biUnion.mpr ⟨key p, Finset.mem_image_of_mem key hp,
        Finset.mem_filter.mpr ⟨hpI, rfl⟩⟩
  refine ⟨hEq, ?_, ?_⟩
  · intro s hs
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hs
    exact ⟨p, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, he⟩⟩
  · intro s _ t _ hne
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    exact hne (((Finset.mem_filter.mp hp).2).symm.trans (Finset.mem_filter.mp hq).2)

end ContinuousRectangleTilings

