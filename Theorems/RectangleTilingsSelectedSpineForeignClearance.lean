import Theorems.RectangleTilingsNativeForeignClearance
import Theorems.RectangleTilingsPrivateCollectorProducerAvoidance

/-! The actual spine cells retain the selected positive clearance from
its whole foreign catalogue, including both shortened spine ends. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes TerminalEscapePartition SparseDetours

theorem SelectedPlacement.cells_separated_from_foreign {κ ι : Type} [Fintype κ]
    {mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K mesh width mesh gap margin length q y level spineY)
    (left right : ℤ) (hLeft : leftEdge B margin ≤ left) (hRight : right ≤ rightEdge B margin)
    (r : ι) (hr : r ∈ J) (hOther : ∀ i, r ≠ own i) :
    ∀ v, (cell mesh T q y start height level length left right spineY v).SeparatedBy (R r) (gap : ℤ) := by
  intro v
  cases v with
  | inl p =>
    obtain ⟨k, hk⟩ := TerminalEscapePartition.primitive_coarse_bounds mesh (T p.1) (q p.1) (y p.1)
      (fun j => (S.sourceInside p.1 j).2.1) p.2.val
    refine (S.native.localProtected p.1 (Finset.mem_univ _) r hr (hOther p.1) k).mono_endpoints ?_
    intro j
    exact Fin.cases ⟨le_rfl, le_rfl⟩ hk j
  | inr v =>
    rcases v with i | i | u
    · exact S.native.columnRod i (Finset.mem_univ _) r hr (columnStart start level i)
        (columnHeight start height level length i)
    · exact S.stemsProtected i r hr
    · apply (S.spineProtected r hr).mono_endpoints
      intro j
      refine Fin.cases ⟨le_rfl, le_rfl⟩ (fun k => ?_) j
      fin_cases k
      · exact ⟨hLeft, hRight⟩
      · exact ⟨le_rfl, le_rfl⟩

end ContinuousRectangleTilings.PrivateWrapper

