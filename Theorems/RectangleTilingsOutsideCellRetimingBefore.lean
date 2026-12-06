import Theorems.RectangleTilingsCausalOutsideConstruction

/-! Changing only rows after the inward terminal cut preserves each
positive cell and its original edge certificate. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem movieSlab_inter_eq_of_agree_before {movie : Fin 4} {old new : Finset (Site 4)} {edge lo : ℤ}
    {height : ℕ} {base : Finset (Site 3)}
    (agree : ∀ x : Site 4, x movie < edge → (x ∈ old ↔ x ∈ new))
    (hEnd : lo + (height : ℤ) ≤ edge) :
    old ∩ extrudedRegion movie lo height base = new ∩ extrudedRegion movie lo height base := by
  ext x
  simp only [Finset.mem_inter]
  by_cases h : x ∈ extrudedRegion movie lo height base
  · have he := ((mem_extrudedRegion movie lo height base x).mp h).2.1.trans_le hEnd
    simpa only [h, and_true] using agree x he
  · simp only [h, and_false]

theorem RightEdgeStageSource.congr_before
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}
    {old new : Finset (Site 4)} {output : ArrayBoundary P movie scale} {edge : ℤ}
    (H : RightEdgeStageSource M base old output edge)
    (agree : ∀ x : Site 4, x movie < edge → (x ∈ old ↔ x ∈ new)) :
    RightEdgeStageSource M base new output edge := by
  cases H with
  | constant held lo height positive endpoint stage phase =>
      exact .constant held lo height positive endpoint
        (movieSlab_inter_eq_of_agree_before agree endpoint.le ▸ stage) phase
  | strict input held lo height positive endpoint stage input_height output_height phase =>
      exact .strict input held lo height positive endpoint
        (movieSlab_inter_eq_of_agree_before agree endpoint.le ▸ stage) input_height output_height phase
  | streamless_birth stored born lo height positive endpoint stage bh si sc os =>
      have hh := movieSlab_inter_eq_of_agree_before (base := base) agree endpoint.le
      exact .streamless_birth stored born lo height positive endpoint (hh ▸ stage) bh si (hh ▸ sc) os

open OutsideCellBatch in
theorem OutsideCellBatch.CellPositive.congr_before
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ} {start finish : ℤ}
    {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
    {old new : Finset (Site 4)} {k : Fin C.count} {prior : Finset (Site 3)}
    {D : OutsideCellBatch C movie base k} {before after : ArrayBoundary P movie scale}
    (H : CellPositive old prior D before after)
    (agree : ∀ x : Site 4, x movie < finish → (x ∈ old ↔ x ∈ new)) :
    CellPositive new prior D before after := by
  have hBound := (C.cell_bounds k.isLt).2
  have sameWorld (x : Site 4) (hx : x movie < (C.cell k.val).upper) :
      x ∈ cellWorld old prior D ↔ x ∈ cellWorld new prior D := by
    simp only [cellWorld, Finset.mem_union, agree x (hx.trans_le hBound)]
  have hEnd : (C.cell k.val).lower + ((C.cell k.val).width : ℤ) = (C.cell k.val).upper := by
    rw [(C.cell k.val).width_cast]
    ring
  obtain ⟨input, output, hi, ho, stage, seed⟩ := H
  exact ⟨input, output, hi, ho,
    movieSlab_inter_eq_of_agree_before sameWorld hEnd.le ▸ stage, seed.congr_before sameWorld⟩

theorem capChannelUnion_agree_before
    {α : Type} [Fintype α] {M : ℕ+} {movie : Fin 4} (edge : ℤ)
    (X Y Z : α → StraightMovieBridge M movie)
    (agree : ∀ p, ((Y p).cells.filter fun u => u movie < edge) = ((Z p).cells.filter fun u => u movie < edge))
    (physical : Finset (Site 4)) (x : Site 4) (hx : x movie < edge) :
    x ∈ physical ∪ Finset.univ.biUnion (fun p => (X p).cells ∪ (Y p).cells) ↔
      x ∈ physical ∪ Finset.univ.biUnion (fun p => (X p).cells ∪ (Z p).cells) := by
  have hEach (p : α) : x ∈ (Y p).cells ↔ x ∈ (Z p).cells := by
    simpa only [Finset.mem_filter, hx, and_true] using Finset.ext_iff.mp (agree p) x
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, hEach]

end ContinuousRectangleTilings.ProjectedArray
