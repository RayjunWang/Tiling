import Theorems.RectangleTilingsCapLeadSliceShapes

/-! Simultaneous slice removal permits inactive producers. All local
collars are derived from the actual rectangle/wall-turn constructors. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes
open scoped Classical

theorem remove_optionalProducerSliceShapes_connected_nonempty {ι : Type}
    (A : HalfOpenLatticeBox 2) (removed : Set (Site 2)) (I : Finset ι)
    (shape : ι → Option (ProducerSliceShape A))
    (hConn : RegionPathConnected LatticeUnitAdjacent (A.cells \ removed))
    (hNE : (A.cells \ removed).Nonempty)
    (hAvoid : ∀ i ∈ I, ∀ R ∈ optionalProducerComponents (shape i),
      Disjoint (clippedBoxCollarOuter A R).cells removed)
    (hPair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∀ R ∈ optionalProducerComponents (shape i), ∀ T ∈ optionalProducerComponents (shape j),
        R.SeparatedBy T 1) :
    RegionPathConnected LatticeUnitAdjacent
      (A.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ optionalProducerRegion (shape i)})) ∧
      (A.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ optionalProducerRegion (shape i)})).Nonempty := by
  let active := I.filter fun i => (shape i).isSome
  let actual (i : ↥active) : ProducerSliceShape A :=
    (shape i.val).get (Finset.mem_filter.mp i.property).2
  have hGet (i : ↥active) : some (actual i) = shape i.val := Option.some_get _
  have hRegion (i : ↥active) : optionalProducerRegion (shape i.val) = (actual i).region := by
    rw [← hGet i]
    rfl
  have hComponents (i : ↥active) : optionalProducerComponents (shape i.val) = (actual i).components := by
    rw [← hGet i]
    rfl
  have hUnion : {u | ∃ i ∈ I, u ∈ optionalProducerRegion (shape i)} =
      {u | ∃ i ∈ (Finset.univ : Finset ↥active), u ∈ (actual i).region} := by
    ext u
    constructor
    · rintro ⟨i, hi, hu⟩
      have hs : (shape i).isSome := by
        cases h : shape i <;> simp [h, optionalProducerRegion] at hu ⊢
      let ii : ↥active := ⟨i, Finset.mem_filter.mpr ⟨hi, hs⟩⟩
      exact ⟨ii, Finset.mem_univ _, (hRegion ii) ▸ hu⟩
    · rintro ⟨i, _, hu⟩
      exact ⟨i.val, (Finset.mem_filter.mp i.property).1, (hRegion i).symm ▸ hu⟩
  rw [hUnion]
  refine remove_producerSliceShapes_connected_nonempty A removed Finset.univ actual hConn hNE ?_ ?_
  · intro i _ R hR
    exact hAvoid i.val (Finset.mem_filter.mp i.property).1 R ((hComponents i).symm ▸ hR)
  · intro i _ j _ hij R hR T hT
    exact hPair i.val (Finset.mem_filter.mp i.property).1 j.val (Finset.mem_filter.mp j.property).1
      (fun he => hij (Subtype.ext he)) R ((hComponents i).symm ▸ hR) T ((hComponents j).symm ▸ hT)

theorem remove_registeredOptionalProducerSlices_connected_nonempty {ι σ : Type}
    (A : HalfOpenLatticeBox 2) (removed : Set (Site 2)) (I : Finset ι)
    (registry : ι → Finset σ) (W : ι → σ → HalfOpenLatticeBox 3) (t : ℤ)
    (shape : ι → Option (ProducerSliceShape A))
    (hConn : RegionPathConnected LatticeUnitAdjacent (A.cells \ removed))
    (hNE : (A.cells \ removed).Nonempty)
    (hComponents : ∀ i ∈ I, ∀ R ∈ optionalProducerComponents (shape i),
      ∃ v ∈ registry i, R = RodPrivateColumns.transverse (W i v) ∧
        (W i v).lower 0 ≤ t ∧ t < (W i v).upper 0)
    (hAvoid : ∀ i ∈ I, ∀ v ∈ registry i, (W i v).lower 0 ≤ t ∧ t < (W i v).upper 0 →
      Disjoint (clippedBoxCollarOuter A (RodPrivateColumns.transverse (W i v))).cells removed)
    (hPair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ v ∈ registry i, ∀ w ∈ registry j,
      (W i v).SeparatedBy (W j w) 1) :
    RegionPathConnected LatticeUnitAdjacent
      (A.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ optionalProducerRegion (shape i)})) ∧
      (A.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ optionalProducerRegion (shape i)})).Nonempty := by
  refine remove_optionalProducerSliceShapes_connected_nonempty A removed I shape hConn hNE ?_ ?_
  · intro i hi R hR
    obtain ⟨v, hv, rfl, hActive⟩ := hComponents i hi R hR
    exact hAvoid i hi v hv hActive
  · intro i hi j hj hij R hR T hT
    obtain ⟨v, hv, rfl, hActive⟩ := hComponents i hi R hR
    obtain ⟨w, hw, rfl, hActive'⟩ := hComponents j hj T hT
    exact projected_separation_of_common_normal (W i v) (W j w) 1 t (by decide)
      hActive hActive' (hPair i hi j hj hij v hv w hw)

end ContinuousRectangleTilings
