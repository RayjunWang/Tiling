import Theorems.RectangleTilingsReflectedEventCompiler
import Theorems.RectangleTilingsWallCompiledLiteralCohorts

/-! The whole reflected event retains its literal protected stream geometry. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem EventStreamProtection.reflect_movie {B : HalfOpenLatticeBox 3}
    {movie normal : Fin 4} {Q : HalfOpenLatticeBox 4} {buffer : ℕ} {guard : ℤ}
    (hQ : EventStreamProtection B movie Q normal buffer guard)
    (hNormal : normal ≠ movie) (center : ℤ) :
    EventStreamProtection B movie (Q.reflect movie center) normal buffer guard := by
  constructor
  · intro j hj
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne hNormal] using hQ.normalWalls j hj
  · intro j hj
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne hNormal] using hQ.oneFarEnd j hj
  · intro j hj
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne (Fin.succAbove_ne movie j)] using
      hQ.transverseInset j hj
  · intro j hj
    rw [projectedLatticeBox_reflect_movie]
    exact hQ.contactWidth j hj

namespace ProjectedArray

/-- Reflection reverses source chronology while retaining the literal
projected owner region. This preserves uniqueness of source owners. -/
theorem LiteralMoviePorts.reflected_source_iff
    {M : ℕ+} {movie : Fin 4} {top : ℤ} {upper bound : ℕ} {ports : Finset (Site 4)}
    (S : LiteralMoviePorts M movie top upper bound true ports) (center : ℤ)
    (t : Fin S.count) (cut : ℤ) (U : Finset (Site 3)) :
    ((S.reflect center).box t).upper movie ≤ center - cut ∧
      ((S.reflect center).footprint t).finsetCells ⊆ U ↔
      cut ≤ (S.box t).lower movie ∧ (S.footprint t).finsetCells ⊆ U := by
  change ((S.box t).reflect movie center).upper movie ≤ center - cut ∧
    (projectedLatticeBox ((S.box t).reflect movie center) movie).finsetCells ⊆ U ↔
    cut ≤ (S.box t).lower movie ∧ (S.footprint t).finsetCells ⊆ U
  rw [projectedLatticeBox_reflect_movie]
  simp only [HalfOpenLatticeBox.reflect, Function.update_self, LiteralMoviePorts.footprint]
  constructor <;> rintro ⟨h, hU⟩ <;> exact ⟨by omega, hU⟩

namespace PositiveArrayStage

/-- Reflect the exact physical residual, narrow source ports, and output
inventory together. The normal axis, physical wall margins, and unique
projected provenance of each port remain available on the new lower face. -/
theorem reflect_wallCompiledEvent {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale width bound height reserve : ℕ} {start : ℤ} {B : HalfOpenLatticeBox 3}
    {physical ports : Finset (Site 4)} {inventory : ArrayBoundary P movie scale}
    (stage : PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory
      (physical ∪ ports) start height)
    (S : LiteralMoviePorts M movie (start + (height : ℤ)) (width + (M : ℕ)) bound true ports)
    (center guard : ℤ)
    (hWidth : ∀ t j, j ≠ S.normal t → (width : ℤ) ≤ (S.box t).upper j - (S.box t).lower j)
    (hApart : Pairwise fun t u => (S.footprint t).SeparatedBy (S.footprint u) guard)
    (hProtect : ∀ t, EventStreamProtection B movie (S.box t) (S.normal t) reserve guard)
    {κ : Type} (cut : κ → ℤ) (source : κ → Finset (Site 3))
    (hSource : ∀ t, ∃! c, cut c ≤ (S.box t).lower movie ∧ (S.footprint t).finsetCells ⊆ source c) :
    let start' := center - (start + (height : ℤ))
    let R := S.reflect center
    (∀ t j, j ≠ R.normal t → (width : ℤ) ≤ (R.box t).upper j - (R.box t).lower j) ∧
    (Pairwise fun t u => (R.footprint t).SeparatedBy (R.footprint u) guard) ∧
    (∀ t, EventStreamProtection B movie (R.box t) (R.normal t) reserve guard) ∧
    (∀ t, ∃! c, (R.box t).upper movie ≤ center - cut c ∧ (R.footprint t).finsetCells ⊆ source c) ∧
    PositiveArrayStage B.finsetCells (inventory.reflectHeight height) (ArrayBoundary.empty P movie scale)
      (reflectRegion movie center physical ∪ reflectRegion movie center ports) start' height := by
  obtain ⟨hW, hA, hStage⟩ := stage.reflect_compiledEvent S center width guard hWidth hApart
  refine ⟨hW, hA, ?_, ?_, hStage⟩
  · intro t
    exact (hProtect t).reflect_movie (S.normal_ne t) center
  · intro t
    obtain ⟨c, hc, hUnique⟩ := hSource t
    refine ⟨c, (S.reflected_source_iff center t (cut c) (source c)).mpr hc, ?_⟩
    intro u hu
    exact hUnique u ((S.reflected_source_iff center t (cut u) (source u)).mp hu)

end PositiveArrayStage

end ProjectedArray

end ContinuousRectangleTilings

