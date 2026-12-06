import Theorems.RectangleTilingsCapCornerLeadPhases
import Theorems.RectangleTilingsCapEscapeEnvelope
import Theorems.RectangleTilingsNativeForeignClearance

/-! The selected band contains the cap turn, the actual lead, and its
outgoing packet layer. Its whole square avoids the continuing rods. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

def capEscapeTurnStart (band : ℤ) (lead outputHeight : ℕ) (upper : Bool) : ℤ :=
  if upper then band + (lead : ℤ) + outputHeight else band

theorem capEscapeTrimmedTurn_nested (C : HalfOpenLatticeBox 2) (q : Site 2) (wide : ℕ)
    (lowerWall : Bool) (hC : ∀ j, C.lower j ≤ C.upper j)
    (hTurn : if lowerWall then C.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.lower 1) :
    (capEscapeTrimmedTurn C q wide lowerWall).IsNestedIn (capEscapeTurnStrip C q wide) := by
  intro j
  fin_cases j
  · exact ⟨le_rfl, le_add_of_nonneg_right (Int.natCast_nonneg _), le_rfl⟩
  · cases lowerWall
    · simp only [capEscapeTrimmedTurn, capEscapeTurnStrip, Matrix.cons_val_zero, Matrix.cons_val_one,
        Bool.false_eq_true, if_false] at hTurn ⊢
      exact ⟨(min_le_right _ _).trans (le_add_of_nonneg_right (Int.natCast_nonneg _)), hTurn,
        (hC 1).trans (le_max_left _ _)⟩
    · simp only [capEscapeTrimmedTurn, capEscapeTurnStrip, Matrix.cons_val_zero, Matrix.cons_val_one, if_true] at hTurn ⊢
      exact ⟨(min_le_left _ _).trans (hC 1), hTurn,
        (le_add_of_nonneg_right (Int.natCast_nonneg _)).trans (le_max_right _ _)⟩

theorem tailPrismBox_endpoint_mono {C D : HalfOpenLatticeBox 2} {z start : ℤ} {height total : ℕ}
    (hC : C.IsNestedIn D) (hStart : start ≤ z) (hEnd : z + (height : ℤ) ≤ start + (total : ℤ)) :
    ∀ j, (tailPrismBox start total D).lower j ≤ (tailPrismBox z height C).lower j ∧
      (tailPrismBox z height C).upper j ≤ (tailPrismBox start total D).upper j := by
  intro j
  exact Fin.cases (⟨hStart, hEnd⟩) (fun k => ⟨(hC k).1, (hC k).2.2⟩) j

theorem capEscapeInitialColumn_is_prism (C : HalfOpenLatticeBox 2) (cut z : ℤ)
    (height : ℕ) (upper : Bool)
    (hDir : if upper then z + (height : ℤ) ≤ cut else cut ≤ z) :
    ∃ start depth, capEscapeInitialColumn C cut z height upper = tailPrismBox start depth C := by
  let l := if upper then z + (height : ℤ) else cut
  let u := if upper then cut else z
  have hd : 0 ≤ u - l := by cases upper <;> simp [l, u] at hDir ⊢ <;> omega
  have he := Int.toNat_of_nonneg hd
  refine ⟨l, (u-l).toNat, ?_⟩
  apply HalfOpenLatticeBox.ext
  · rfl
  · funext j
    refine Fin.cases ?_ (fun _ => rfl) j
    change u = l + (↑(u-l).toNat : ℤ)
    omega

theorem capEscapeLeadTail_farLayer_in_band (q : Site 2) (band : ℤ)
    (height wide lead outputHeight : ℕ) (upper : Bool) :
    let z := capEscapeTurnStart band lead outputHeight upper
    let last := capEscapeLeadTail q z height wide lead upper
    let capBand := tailPrismBox band (height + lead + outputHeight) (square wide q)
    (∀ j, capBand.lower j ≤ last.lower j ∧ last.upper j ≤ capBand.upper j) ∧
    (∀ j, capBand.lower j ≤ (last.farLayerBox 0 upper outputHeight).lower j ∧
      (last.farLayerBox 0 upper outputHeight).upper j ≤ capBand.upper j) := by
  intro z last capBand
  have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
  have ho : (0 : ℤ) ≤ outputHeight := Int.natCast_nonneg _
  constructor <;> intro j <;> refine Fin.cases ?_ (fun k => ?_) j
  · cases upper <;> simp [z, last, capBand, capEscapeTurnStart, capEscapeLeadTail, tailPrismBox, Nat.cast_add] <;> omega
  · exact ⟨le_rfl, le_rfl⟩
  · cases upper <;> simp [z, last, capBand, capEscapeTurnStart, capEscapeLeadTail, HalfOpenLatticeBox.farLayerBox,
      HalfOpenLatticeBox.axisSlab, tailPrismBox, Nat.cast_add] <;> omega
  · simp [HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Ne.symm (Fin.succ_ne_zero k)]
    exact ⟨le_rfl, le_rfl⟩

end ContinuousRectangleTilings

