import Theorems.RectangleTilingsPositiveBoundaryGroupedSources
import Theorems.RectangleTilingsGroupedPhaseBudgets

/-! A quantitative positive solver for literal projected phase blocks.
The input data are geometric catalogues and exact physical unions. No
positive block filler or native room layout is an input. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical

structure BoundaryGroupedBlockData
    (minimum nativeCount carrierCount oldCount oldBound oldClear C mesh frameBound : ℕ)
    (B : HalfOpenLatticeBox 3) (stationary ports : Finset (Site 3)) where
  nativeN : ℕ
  carrierN : ℕ
  W : Fin nativeN → HalfOpenLatticeBox 3
  J : Finset (Fin carrierN)
  foreign : Fin carrierN → HalfOpenLatticeBox 3
  F : ↥J → HalfOpenLatticeBox 2
  upper : ↥J → Bool
  oldN : ↥J → ℕ
  old : ∀ r, Fin (oldN r) → HalfOpenLatticeBox 3
  native_count : nativeN ≤ nativeCount
  carrier_count : carrierN ≤ carrierCount
  lateral : ∀ j : Fin 2, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ B.upper j.succ - B.lower j.succ
  movie : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0
  regular : ∀ v, HasRegularEndpoints B C (W v)
  connected : RegionPathConnected LatticeUnitAdjacent
    (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3)))
  nonempty : (B.finsetCells \ Finset.univ.biUnion (fun v => (W v).finsetCells)).Nonempty
  foreign_nested : ∀ r ∈ Finset.univ \ J, (foreign r).IsNestedIn B
  foreign_inner : ∀ r ∈ Finset.univ \ J, ∀ j, (C : ℤ) ≤ (foreign r).upper j - (foreign r).lower j
  foreign_nonspanning : ∀ r ∈ Finset.univ \ J, NonspanningTwo B (foreign r)
  foreign_lower : ∀ r ∈ Finset.univ \ J, ∀ j,
    (foreign r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (foreign r).lower j - B.lower j
  foreign_upper : ∀ r ∈ Finset.univ \ J, ∀ j,
    (foreign r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (foreign r).upper j
  foreign_pair : (((Finset.univ \ J : Finset (Fin carrierN)) : Set (Fin carrierN)).Pairwise
    fun r s => (foreign r).SeparatedBy (foreign s) (6 * (C : ℤ) + 1))
  foreign_avoid : ∀ r ∈ Finset.univ \ J, ∀ v, (foreign r).SeparatedBy (W v) (3 * (C : ℤ) + 1)
  frame_nested : ∀ r, (F r).IsNestedIn (tailLatticeBox B)
  frame_width : ∀ r j, (F r).upper j - (F r).lower j ≤ (frameBound : ℤ)
  frame_pair : Pairwise fun r s => upper r = upper s →
    (F r).SeparatedBy (F s) (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1)
  frame_foreign : ∀ s r, r ∈ Finset.univ \ J →
    (F s).SeparatedBy (tailLatticeBox (foreign r)) (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1)
  frame_network : ∀ s v,
    (F s).SeparatedBy (tailLatticeBox (W v)) (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1)
  old_count : ∀ r, oldN r ≤ oldCount
  old_nested : ∀ r j, (old r j).IsNestedIn B
  old_face : ∀ r j, if upper r then (old r j).upper 0 = B.upper 0 else (old r j).lower 0 = B.lower 0
  old_width : ∀ r j k, (minimum : ℤ) ≤ (old r j).upper k - (old r j).lower k ∧
    (old r j).upper k - (old r j).lower k ≤ (oldBound : ℤ)
  old_lateral : ∀ r j k, (oldClear : ℤ) ≤ (old r j).lower k.succ - (F r).lower k ∧
    (oldClear : ℤ) ≤ (F r).upper k - (old r j).upper k.succ
  old_pair : ∀ r, Pairwise fun j k => (old r j).SeparatedBy (old r k) (oldClear : ℤ)
  stationary_literal : stationary = (Finset.univ.biUnion fun v => (W v).finsetCells) ∪
    (Finset.univ \ J).biUnion fun r => (foreign r).finsetCells
  ports_literal : ports = Finset.univ.biUnion fun r => Finset.univ.biUnion fun j => (old r j).finsetCells

theorem TwoAxisCondition.exists_uniform_groupedTargetBlockSolver_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldCount oldBound : ℕ, ∃ K oldFat oldClear : ℕ, 0 < oldFat ∧ 0 < oldClear ∧
    ∀ nativeCount carrierCount frameBound : ℕ,
    ∃ fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
    ∃ budget : GroupedPhaseBudget M a K oldFat oldClear fat clear oldBound frameBound,
    ∀ B : HalfOpenLatticeBox 3, ∀ stationary ports : Finset (Site 3),
      BoundaryGroupedBlockData minimum nativeCount carrierCount oldCount oldBound oldClear
        budget.C budget.mesh frameBound B stationary ports →
      finiteRegionCharge P (B.finsetCells \ (stationary ∪ ports)) = 0 →
      FiniteRegionTiling P (B.finsetCells \ (stationary ∪ ports)) := by
  classical
  obtain ⟨D, hD, init⟩ := hP.exists_positiveBoundaryGroupedSources_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, init⟩ := init M hM hDM
  refine ⟨minimum, hMin, fun a ha haM oldCount oldBound => ?_⟩
  obtain ⟨K, oldFat, oldClear, hOldFat, hOldClear, init⟩ := init a ha haM oldCount oldBound
  refine ⟨K, oldFat, oldClear, hOldFat, hOldClear, fun nativeCount carrierCount frameBound => ?_⟩
  obtain ⟨fat, clear, hFat, hClear, init⟩ := init nativeCount carrierCount
  obtain ⟨B₀⟩ := exists_groupedPhaseBudget M a K oldFat oldClear fat clear oldBound frameBound
  refine ⟨fat, clear, hFat, hClear, B₀, fun B stationary ports G hZero => ?_⟩
  have hFinish := init B₀.packetGap B₀.packetHeight B₀.C frameBound B₀.mesh
    B₀.packet_oldGap B₀.packet_bulkGap B₀.packet_depth B₀.packet_fits B₀.coarse B₀.old_fat
    B₀.packet_span B₀.old_fits B₀.frame_fits B G.W Finset.univ G.J G.foreign G.F G.upper G.oldN G.old
    (Finset.subset_univ _) (by simpa only [Fintype.card_fin] using G.native_count)
    (by simpa only [Finset.card_univ, Fintype.card_fin] using G.carrier_count)
    G.lateral G.movie G.regular G.connected G.nonempty
    (by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using G.foreign_nested)
    (by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using G.foreign_inner)
    (by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using G.foreign_nonspanning)
    (by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using G.foreign_lower)
    (by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using G.foreign_upper)
    (by simpa only [Finset.coe_sdiff, Finset.coe_univ] using G.foreign_pair)
    (by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using G.foreign_avoid)
    G.frame_nested G.frame_width G.frame_pair
    (by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using G.frame_foreign)
    G.frame_network G.old_count G.old_nested G.old_face G.old_width G.old_lateral G.old_pair
  dsimp only at hFinish
  generalize hRaw : (B.finsetCells \ _) = raw at hFinish
  have hReadback : raw = B.finsetCells \ (stationary ∪ ports) := by
    rw [← hRaw]
    ext u
    have hS := Iff.of_eq (congrArg (fun U : Finset (Site 3) => u ∈ U) G.stationary_literal)
    have hP := Iff.of_eq (congrArg (fun U : Finset (Site 3) => u ∈ U) G.ports_literal)
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hS hP ⊢
    rw [hS, hP]
  rw [hReadback] at hFinish
  exact hFinish hZero

end ContinuousRectangleTilings
