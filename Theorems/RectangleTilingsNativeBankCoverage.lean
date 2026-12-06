import Theorems.RectangleTilingsActualMovieBank
import Theorems.RectangleTilingsActualFinalOutsidePhysical
import Theorems.RectangleTilingsScheduledWaitingInventory
import Theorems.RectangleTilingsLiteralArrayStages

/-! Active non-run columns and held array columns reuse the original complete
physical-wrapper and machine-room obstacles of the parking bank. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem nativeColumns_coveredBy_bankObstacles {scale : ℕ} (held : ArrayBoundary P movie scale)
    (room : HalfOpenLatticeBox 3) (J : Finset ι) (hSubset : J ⊆ I)
    (hNonrun : ∀ p ∈ J, (kind p).isBaseRun = false)
    (hNative : ∀ p ∈ J, (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox A movie))
    (hHeld : ∀ q ∈ held.carriers, (arrayFootprint movie (held.atom q) scale).IsNestedIn room) :
    let active := J.disjSum held.carriers
    let native := Sum.elim (fun p => projectedLatticeBox (B p) movie)
      (fun q => arrayFootprint movie (held.atom q) scale)
    ∀ p ∈ active, ∃ q ∈ bankObstacleKeys I, (native p).IsNestedIn (W.bankObstacle room q) := by
  intro active native p hp
  rcases p with p | p
  · have hpJ := Finset.inl_mem_disjSum.mp hp
    refine ⟨Sum.inl p, Finset.inl_mem_disjSum.mpr (hSubset hpJ), ?_⟩
    change (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox (W.physicalBox p) movie)
    rw [W.physicalBox_eq_native p (hNonrun p hpJ)]
    intro j
    exact ⟨le_rfl, (hNative p hpJ j).2.1, le_rfl⟩
  · exact ⟨Sum.inr (), Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self ()),
      hHeld p (Finset.inr_mem_disjSum.mp hp)⟩

/-- The mixed upper recoding window uses the same registry as the complete
original bank, including when the first ordinary event has added arrays. -/
theorem waitingColumns_coveredBy_bankObstacles {g0 B0 G span scale : ℕ} {lo : ℤ}
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind lo span)
    (held : ArrayBoundary P movie scale) (room : HalfOpenLatticeBox 3)
    (hHeld : ∀ q ∈ held.carriers, (arrayFootprint movie (held.atom q) scale).IsNestedIn room) :
    let active := V.active.disjSum held.carriers
    let native := Sum.elim (fun p => projectedLatticeBox (B p) movie)
      (fun q => arrayFootprint movie (held.atom q) scale)
    ∀ p ∈ active, ∃ q ∈ bankObstacleKeys I, (native p).IsNestedIn (W.bankObstacle room q) :=
  W.nativeColumns_coveredBy_bankObstacles held room V.active V.subset V.nonrun V.nested hHeld

/-- The standalone upper cap uses the final stationary columns of the actual
schedule. All held cells stay in the same original machine obstacle. -/
theorem finalColumns_coveredBy_bankObstacles {scale : ℕ} (held : ArrayBoundary P movie scale)
    (room : HalfOpenLatticeBox 3) (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hHeld : ∀ q ∈ held.carriers, (arrayFootprint movie (held.atom q) scale).IsNestedIn room) :
    let active := S.finalPhysicalKeys.disjSum held.carriers
    let native := Sum.elim (fun p => projectedLatticeBox (B p) movie)
      (fun q => arrayFootprint movie (held.atom q) scale)
    ∀ p ∈ active, ∃ q ∈ bankObstacleKeys I, (native p).IsNestedIn (W.bankObstacle room q) := by
  apply W.nativeColumns_coveredBy_bankObstacles held room S.finalPhysicalKeys
  · intro p hp
    exact (Finset.mem_filter.mp hp).1
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  · intro p hp j
    exact hNest p (Finset.mem_filter.mp hp).1 (movie.succAbove j)
  · exact hHeld

end ContinuousRectangleTilings.ScheduledMovieRealization
