import Theorems.RectangleTilingsSingleMoveChargeReadback

/-! Positively fill a fixed-mesh periodic chart with the two actual
endpoints of one channel move. The room requirements depend on the
size of a terminal and its charge catalogue, independently of the
number of stationary rods and the length of the route. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_positiveSingleMoveChart_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum a : ℕ,
    0 < minimum ∧ minimum ≤ a ∧ Nat.ModEq (M : ℕ) a 1 ∧
    ∀ oldBound : ℕ, ∃ K gap room : ℕ, 0 < room ∧
    ∀ {V : Type} [Fintype V] [LinearOrder V] (cell : V → HalfOpenLatticeBox 3)
      (G : SimpleGraph V) (start finish : V) (movie : Fin 3)
      (input output : HalfOpenLatticeBox 3) (active : Prop),
    let old := fun v => (Finset.univ : Finset Bool).filter fun b =>
      active ∧ v = (if b then finish else start)
    let H := fun b : Bool => if b then output else input
    let both := if active then input.finsetCells ∪ output.finsetCells else ∅
    G.Reachable start finish →
    (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
    (∀ v, (M : ℤ) ∣ (cell v).upper movie - (cell v).lower movie) →
    (∀ v j, (room : ℤ) ≤ (cell v).upper j - (cell v).lower j) →
    (active → finiteRegionCharge Q input.finsetCells + finiteRegionCharge Q output.finsetCells = 0) →
    (input.SeparatedBy output (gap : ℤ)) →
    (∀ b : Bool, active →
      let B := cell (if b then finish else start)
      (H b).IsNestedIn B ∧
      (∀ j, (minimum : ℤ) ≤ (H b).upper j - (H b).lower j ∧
        (H b).upper j - (H b).lower j ≤ (oldBound : ℤ)) ∧
      (∀ j, ((H b).lower j = B.lower j ∨ (gap : ℤ) ≤ (H b).lower j - B.lower j) ∧
        ((H b).upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - (H b).upper j))) →
    ∀ frame : ∀ u v, u < v → G.Adj u v → OrientedFatFaceFrame cell (a * M + gap) u v,
    (∀ u v hu ha j, j ≠ (frame u v hu ha).frame.axis →
      2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
        (frame u v hu ha).frame.box.upper j - (frame u v hu ha).frame.box.lower j) →
    (∀ u v hu ha, Disjoint (frame u v hu ha).frame.box.finsetCells both) →
    FiniteRegionTiling Q ((Finset.univ.biUnion fun v => (cell v).finsetCells) \ both) := by
  classical
  obtain ⟨D, hD, build⟩ := hQ.exists_positiveOneChargeChart_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, a, hm, hma, hp, build⟩ := build M hM hDM
  refine ⟨minimum, a, hm, hma, hp, fun oldBound => ?_⟩
  let charges := insert 0 (boxChargeCatalogueThree Q M)
  obtain ⟨K, gap, room, hr, fill⟩ := build 2 oldBound charges
  refine ⟨K, gap, room, hr, ?_⟩
  intro V _ _ cell G start finish movie input output active old H both hReach hCells
    hPeriod hRoom hCancel hSeparation hGeometry frame hSlot hAvoid
  let q := if active then finiteRegionCharge Q input.finsetCells else 0
  have hq : q ∈ charges := by
    by_cases h : active
    · rw [show q = finiteRegionCharge Q input.finsetCells from if_pos h]
      exact Finset.mem_insert_of_mem (hQ.latticeBoxCharge_mem_catalogue_three M M.pos hM input)
    · rw [show q = 0 from if_neg h]
      exact Finset.mem_insert_self _ _
  have h0 (v : V) : finiteRegionCharge Q (cell v).finsetCells = 0 := by
    apply hQ.finiteRegionCharge_periodicSide_three M hM (cell v) _ movie (hPeriod v)
    intro j
    have h := hRoom v j
    have hNonneg : (0 : ℤ) ≤ room := Int.natCast_nonneg _
    omega
  have hFit (b : Bool) (h : active) :
      (H b).finsetCells ⊆ (cell (if b then finish else start)).finsetCells :=
    (hGeometry b h).1.finsetCells_subset
  have hKnown (v : V) (b : Bool) (hb : b ∈ old v) :
      active ∧ v = (if b then finish else start) := (Finset.mem_filter.mp hb).2
  have hSub (v : V) : (old v).biUnion (fun p => (H p).finsetCells) ⊆ both := by
    intro u hu
    obtain ⟨b, hb, hu⟩ := Finset.mem_biUnion.mp hu
    rw [show both = input.finsetCells ∪ output.finsetCells from if_pos (hKnown v b hb).1]
    cases b
    · exact Finset.mem_union_left _ hu
    · exact Finset.mem_union_right _ hu
  have hOldSeparates (v : V) : (old v : Set Bool).Pairwise fun p q => (H p).SeparatedBy (H q) (gap : ℤ) := by
    intro b _ c _ hne
    cases b <;> cases c
    · exact (hne rfl).elim
    · exact hSeparation
    · obtain ⟨j, h⟩ := hSeparation
      exact ⟨j, h.symm⟩
    · exact (hne rfl).elim
  have hBal (v : V) : finiteRegionCharge Q ((cell v).finsetCells \
      (old v).biUnion (fun b => (H b).finsetCells)) =
      (if v = finish then q else 0) - (if v = start then q else 0) := by
    have h := oneChargeChart_residual_balance cell start finish input output active old
      (fun v b => by simp only [old, Finset.mem_filter, Finset.mem_univ, true_and]) h0 hCancel
      (hSeparation.disjoint_finsetCells (Int.natCast_nonneg _)) (fun h => ⟨hFit false h, hFit true h⟩) v
    by_cases hs : v = start <;> by_cases hf : v = finish <;>
      simpa only [q, H, hs, hf, if_pos, if_neg] using h
  have hFill := fill cell old (fun _ p => H p) G start finish q hReach hq hCells hRoom
    (fun v => by simpa using (Finset.card_le_univ (old v)))
    (fun v b hb => by obtain ⟨ha, he⟩ := hKnown v b hb; rw [he]; exact (hGeometry b ha).1)
    (fun v b hb => (hGeometry b (hKnown v b hb).1).2.1)
    (fun v b hb j => by obtain ⟨ha, he⟩ := hKnown v b hb; rw [he]; exact (hGeometry b ha).2.2 j)
    hOldSeparates hBal frame hSlot
    (fun u v hu ha => (hAvoid u v hu ha).mono_right (Finset.union_subset (hSub u) (hSub v)))
  have hRead : (Finset.univ.biUnion (fun v => (cell v).finsetCells \
      (old v).biUnion (fun p => (H p).finsetCells))) =
      (Finset.univ.biUnion fun v => (cell v).finsetCells) \ both := by
    ext u
    constructor
    · intro hu
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hv, hnot⟩ := Finset.mem_sdiff.mp hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hv⟩, ?_⟩
      intro hb
      by_cases h : active
      · rw [show both = input.finsetCells ∪ output.finsetCells from if_pos h] at hb
        have hFind : ∃ b : Bool, u ∈ (H b).finsetCells := by
          rcases Finset.mem_union.mp hb with hl | hr
          · exact ⟨false, hl⟩
          · exact ⟨true, hr⟩
        obtain ⟨b, hb⟩ := hFind
        let owner := if b then finish else start
        have he : v = owner := by
          by_contra hn
          exact Set.disjoint_left.mp (hCells hn) (((cell v).mem_finsetCells_iff _).mp hv)
            (((cell owner).mem_finsetCells_iff _).mp (hFit b h hb))
        exact hnot (Finset.mem_biUnion.mpr ⟨b,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, he⟩, hb⟩)
      · exact Finset.notMem_empty u ((if_neg h : both = ∅) ▸ hb)
    · intro hu
      obtain ⟨hu, hnot⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hv, fun h => hnot (hSub v h)⟩⟩
  exact hRead ▸ hFill

end ContinuousRectangleTilings
