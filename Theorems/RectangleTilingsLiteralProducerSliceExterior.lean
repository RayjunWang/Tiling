import Theorems.RectangleTilingsLiteralProducerCatalogue
import Theorems.RectangleTilingsMixedProducerSliceExterior

/-! All-slice exterior paths from actual native prisms and cap relay
parameters. No optional slice shapes or collar witnesses are supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours
open scoped Classical

theorem SelectedPlacement.all_slices_with_literal_producers_outer_base_edges
    {κ ι χ : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (A : HalfOpenLatticeBox 2) (hNest : B.IsNestedIn A)
    (hInset : ∀ j, A.lower j < B.lower j ∧ B.upper j < A.upper j)
    (left right : ℤ) (hInLeft : leftEdge B margin ≤ left) (hInRight : right ≤ rightEdge B margin)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hLeft : B.lower 0 < left) (hWidth : left < right)
    (ha : 0 < a) (hMargin : 0 < margin) (hGap : 1 ≤ gap)
    (hLateral : ∀ j, (width : ℤ) + 2 * RodTerminalEscapes.radius N K M width a gap margin < B.upper j - B.lower j)
    (hBackboneRoom : ∀ j, 2 * reach (N + 1) 1 (selectedHullBound N K M width a gap margin) 1 0 + 1 ≤ B.upper j - B.lower j)
    (I : Finset χ) (producer : χ → LiteralProducer A)
    (hRegistered : ∀ i ∈ I, ∀ Q ∈ (producer i).registry, ∃ r ∈ J, R r = Q)
    (hOwn : ∀ i r, r ∈ J → r = own i →
      (R r).upper 0 ≤ start i ∨ start i + (height i : ℤ) ≤ (R r).lower 0)
    (hPair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ Q ∈ (producer i).registry, ∀ U ∈ (producer j).registry,
      Q.SeparatedBy U 1) :
    ∀ z, RegionPathConnected LatticeUnitAdjacent
      (A.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪
        I.biUnion (fun i => (producer i).cells)}) ∧
      (A.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪
        I.biUnion (fun i => (producer i).cells)}).Nonempty := by
  let registry := fun i => J.filter fun r => R r ∈ (producer i).registry
  refine S.all_slices_with_mixed_producers_outer_base_edges A hNest hInset left right hInLeft hInRight
    hSpan hLeft hWidth ha hMargin hGap hLateral hBackboneRoom I (fun i => (producer i).cells) registry
    (fun _ _ => Finset.filter_subset _ _) (fun z i => (producer i).sliceShape z)
    (fun z i _ => (producer i).sliceShape_read z) ?_ hOwn ?_
  · intro z i hi Q hQ
    obtain ⟨U, hU, hEq, hActive⟩ := (producer i).sliceShape_components z Q hQ
    obtain ⟨r, hr, hR⟩ := hRegistered i hi U hU
    refine ⟨r, Finset.mem_filter.mpr ⟨hr, hR.symm ▸ hU⟩, ?_, ?_⟩
    · rw [hR]
      exact hEq
    · rw [hR]
      exact hActive
  · intro i hi j hj hij r hr s hs
    exact hPair i hi j hj hij (R r) (Finset.mem_filter.mp hr).2 (R s) (Finset.mem_filter.mp hs).2

end ContinuousRectangleTilings.PrivateWrapper
