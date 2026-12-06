import Theorems.RectangleTilingsOptionalProducerSliceRemoval
import Theorems.RectangleTilingsCollectorOuterBaseSliceExterior

/-! The actual selected arena retains connected nonempty exteriors when
native rectangular prisms and cap wall-turn relays are registered together.
Only different producers need separation; touching cells within one relay
are handled by its derived wall-turn collar. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours
open scoped Classical

theorem SelectedPlacement.all_slices_with_mixed_producers_outer_base_edges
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
    (I : Finset χ) (producer : χ → Finset (Site 3))
    (registry : χ → Finset ι) (hRegistry : ∀ i ∈ I, registry i ⊆ J)
    (shape : ℤ → χ → Option (ProducerSliceShape A))
    (hRead : ∀ z i, i ∈ I → {p | liftSite z p ∈ producer i} = optionalProducerRegion (shape z i))
    (hComponents : ∀ z i, i ∈ I → ∀ Q ∈ optionalProducerComponents (shape z i),
      ∃ r ∈ registry i, Q = RodPrivateColumns.transverse (R r) ∧ (R r).lower 0 ≤ z ∧ z < (R r).upper 0)
    (hOwn : ∀ i r, r ∈ J → r = own i →
      (R r).upper 0 ≤ start i ∨ start i + (height i : ℤ) ≤ (R r).lower 0)
    (hPair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ r ∈ registry i, ∀ s ∈ registry j,
      (R r).SeparatedBy (R s) 1) :
    ∀ z, RegionPathConnected LatticeUnitAdjacent
      (A.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪ I.biUnion producer}) ∧
      (A.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪ I.biUnion producer}).Nonempty := by
  have hGeometry := S.all_slices_connected_outer_base_edges A hNest hInset left right hInLeft hInRight
    hSpan hLeft hWidth ha hMargin hGap hLateral hBackboneRoom
  intro z
  let removed := {p | liftSite z p ∈ arena a T q y start height level length left right spineY}
  have hLiteral : {p | liftSite z p ∈ arena a T q y start height level length left right spineY ∪ I.biUnion producer} =
      removed ∪ {p | ∃ i ∈ I, p ∈ optionalProducerRegion (shape z i)} := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact Or.inl hp
      · obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
        have hh : p ∈ {u | liftSite z u ∈ producer i} := hp
        rw [hRead z i hi] at hh
        exact Or.inr ⟨i, hi, hh⟩
    · rintro (hp | ⟨i, hi, hp⟩)
      · exact Finset.mem_union_left _ hp
      · rw [← hRead z i hi] at hp
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hp⟩)
  rw [hLiteral]
  refine remove_registeredOptionalProducerSlices_connected_nonempty A removed I registry (fun _ => R) z
    (shape z) (hGeometry z).1 (hGeometry z).2 (hComponents z) ?_ hPair
  intro i hi r hr hActive
  have hAvoid := S.registered_rib_collar_avoids_slice hGap (hRegistry i hi)
    (fun k v hv he => hOwn k v (hRegistry i hi hv) he) z r hr hActive
  apply hAvoid.mono
  · intro p hp j
    have hj := hp j
    change max (A.lower j) ((RodPrivateColumns.transverse (R r)).lower j - 1) ≤ p j ∧
      p j < min (A.upper j) ((RodPrivateColumns.transverse (R r)).upper j + 1) at hj
    exact ⟨(le_max_right _ _).trans hj.1, hj.2.trans_le (min_le_right _ _)⟩
  · intro p hp
    exact arena_edges_mono a T q y start height level length spineY (leftEdge B margin) (rightEdge B margin)
      left right hInLeft hInRight hp

end ContinuousRectangleTilings.PrivateWrapper
