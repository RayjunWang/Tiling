import Theorems.RectangleTilingsScheduledRecodingIntervals
import Theorems.RectangleTilingsScheduledWaitingInventory

/-! Recoding and waiting windows use the actual stationary physical data. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem stationaryInventory_of_clearInterval (start : ℤ) (height : ℕ) (hHeight : 0 < height)
    (hInside : A.lower movie + (bottom : ℤ) ≤ start ∧ start + (height : ℤ) ≤ A.upper movie - (top : ℤ))
    (hClear : ∀ C ∈ S.clusters, (S.band C).upper ≤ start ∨ start + (height : ℤ) ≤ (S.band C).lower)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0) :
    Nonempty (ScheduledWaitingInventory P A I B movie minimum bound clearance kind start height) := by
  refine exists_scheduledWaitingInventory A I B movie M minimum bound clearance kind S.clusters S.band
    (A.lower movie + (bottom : ℤ)) (A.upper movie - (top : ℤ)) start height S.padding
    hHeight ⟨by omega, hInside.1, hInside.2, by omega⟩ hClear hGeom hSep hZero ?_ ?_
  · intro p hp hr
    obtain ⟨D, hD, _, hl, hu⟩ := S.run_events p hp hr
    exact ⟨D, hD, hl, hu⟩
  · intro p hp hr
    constructor
    · intro he
      obtain ⟨D, hD, _, hl, hu⟩ := (S.regular_events p hp hr).1 he
      exact ⟨D, hD, by omega, by omega⟩
    · intro he
      obtain ⟨D, hD, _, hl, hu⟩ := (S.regular_events p hp hr).2 he
      exact ⟨D, hD, by omega, by omega⟩

theorem recodingInventory (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters)
    (hHeight : 0 < S.recodingHeight) (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0) :
    Nonempty (ScheduledWaitingInventory P A I B movie minimum bound clearance kind
      (S.recodingInterval C).lower S.recodingHeight) := by
  let row := S.recodingInterval C
  have hH : row.lower + (S.recodingHeight : ℤ) = row.upper := by
    have h := row.width_cast
    have hw : row.width = S.recodingHeight := S.recodingInterval_width C
    rw [hw] at h
    omega
  refine S.stationaryInventory_of_clearInterval row.lower S.recodingHeight hHeight ?_ ?_
    minimum bound clearance hGeom hSep hZero
  · rw [hH]
    exact S.recodingInterval_inside C hC
  · intro D hD
    rw [hH]
    exact S.recodingInterval_clear C hC D hD

end ContinuousRectangleTilings.ScheduledDirectionalMovie
