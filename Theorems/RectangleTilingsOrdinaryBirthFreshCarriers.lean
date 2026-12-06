import Theorems.RectangleTilingsCausalOrdinaryArrayState
import Theorems.RectangleTilingsHeldArrayRegistryGeometry

/-! A strict last-slice birth yields genuinely new carriers outside the
literal stationary earlier array stock. -/
set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
  {base : Finset (Site 3)} {old born : ArrayBoundary P movie scale}
  {reserve : Finset (Site 4)} {start : ℤ} {height : ℕ}

theorem newborn_fits_complement
    (stage : PositiveArrayStage base (ArrayBoundary.empty P movie scale) born
      (reserve ∪ extrudedRegion movie start height old.footprintSupport) start height)
    (hStrict : ∀ p ∈ born.carriers, born.height p < height) :
    born.Fits (base \ old.footprintSupport) height := by
  intro p hp
  have hFit := stage.outputFits p hp
  refine ⟨hFit.1, ?_⟩
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨hFit.2 hx, fun ho => ?_⟩
  let z := start + (born.height p : ℤ)
  let u := movie.insertNth (α := fun _ => ℤ) z x
  have hOut : u ∈ born.above start height := by
    apply Finset.mem_biUnion.mpr
    refine ⟨p, hp, (mem_extrudedRegion _ _ _ _ _).mpr ?_⟩
    simp only [u, z, ArrayBoundary.atom, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    exact ⟨le_rfl, lt_add_of_pos_right _ (Int.natCast_pos.mpr (Nat.sub_pos_of_lt (hStrict p hp))), hx⟩
  have hOld : u ∈ extrudedRegion movie start height old.footprintSupport := by
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    simp only [u, z, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    exact ⟨le_add_of_nonneg_right (Int.natCast_nonneg _), by have hs := Int.ofNat_lt.mpr (hStrict p hp); omega, ho⟩
  exact Finset.disjoint_left.mp stage.reserveDisjoint (Finset.mem_union_right _ hOld) (Finset.mem_union_right _ hOut)

theorem newborn_carriers_disjoint_of_complement
    (hScale : 0 < scale) (fit : born.Fits (base \ old.footprintSupport) height) :
    Disjoint old.carriers born.carriers := by
  refine Finset.disjoint_left.mpr ?_
  intro p hp hb
  let F := arrayFootprint movie (born.atom p) scale
  have hF : F.lower ∈ F.finsetCells := by
    apply (F.mem_finsetCells_iff _).mpr
    intro j
    refine ⟨le_rfl, sub_pos.mp ?_⟩
    dsimp only [F]
    rw [arrayFootprint_width]
    exact Int.natCast_pos.mpr (Nat.mul_pos hScale ((born.atom p).tile.val (movie.succAbove j)).pos)
  have hOld : F.lower ∈ old.footprintSupport :=
    Finset.mem_biUnion.mpr ⟨p, hp, hF⟩
  exact (Finset.mem_sdiff.mp ((fit p hb).2 hF)).2 hOld

end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage
