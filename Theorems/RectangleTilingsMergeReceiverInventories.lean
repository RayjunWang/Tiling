import Theorems.RectangleTilingsMarkedChartHoleFamilies

/-! Merge several literal packet inventories in one protected receiver cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

/-- Several incoming cap/finger packet inventories may share one marked
native cell. The actual boxes are only reindexed; their physical union,
clearance and cross-packet separation are retained exactly. -/
theorem ExteriorFatChart.merge_receiverInventories {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (v : Fin A.count) {ι : Type} (I : Finset ι)
    (count : ι → ℕ) (box : ∀ i, Fin (count i) → HalfOpenLatticeBox 3)
    (K minimum bound clearance : ℕ)
    (hCount : ∀ i ∈ I, count i ≤ K)
    (hNest : ∀ i ∈ I, ∀ p, (box i p).IsNestedIn (A.cell v))
    (hWidth : ∀ i ∈ I, ∀ p j, (minimum : ℤ) ≤ (box i p).upper j - (box i p).lower j ∧
      (box i p).upper j - (box i p).lower j ≤ (bound : ℤ))
    (hClear : ∀ i ∈ I, ∀ p, A.HoleClear clearance v (box i p))
    (hSame : ∀ i ∈ I, Pairwise fun p q => (box i p).SeparatedBy (box i q) (clearance : ℤ))
    (hCross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ p q, (box i p).SeparatedBy (box j q) (clearance : ℤ)) :
    ∃ (n : ℕ) (H : Fin n → HalfOpenLatticeBox 3),
      n ≤ I.card * K ∧
      (Finset.univ.biUnion fun p => (H p).finsetCells) =
        I.biUnion (fun i => Finset.univ.biUnion fun p => (box i p).finsetCells) ∧
      (∀ p, (H p).IsNestedIn (A.cell v)) ∧
      (∀ p j, (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ (bound : ℤ)) ∧
      (∀ p, A.HoleClear clearance v (H p)) ∧
      Pairwise (fun p q => (H p).SeparatedBy (H q) (clearance : ℤ)) := by
  classical
  let Ξ := Σ i : ↥I, Fin (count i.val)
  let n := Fintype.card Ξ
  let e : Fin n ≃ Ξ := (Fintype.equivFin Ξ).symm
  let H (p : Fin n) := box (e p).1.val (e p).2
  have hCard : n = ∑ i : ↥I, count i.val := by simp only [n, Ξ, Fintype.card_sigma, Fintype.card_fin]
  have hN : n ≤ I.card * K := by
    rw [hCard]
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ↥I)) => hCount i.val i.property)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] using hh
  refine ⟨n, H, hN, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨(e p).1.val, (e p).1.property, (e p).2, hp⟩
    · rintro ⟨i, hi, p, hp⟩
      refine ⟨e.symm ⟨⟨i, hi⟩, p⟩, ?_⟩
      have he := e.apply_symm_apply (⟨⟨i, hi⟩, p⟩ : Ξ)
      change x ∈ (box (e (e.symm (⟨⟨i, hi⟩, p⟩ : Ξ))).1.val (e (e.symm (⟨⟨i, hi⟩, p⟩ : Ξ))).2).finsetCells
      rw [he]
      exact hp
  · intro p
    exact hNest (e p).1.val (e p).1.property (e p).2
  · intro p j
    exact hWidth (e p).1.val (e p).1.property (e p).2 j
  · intro p
    exact hClear (e p).1.val (e p).1.property (e p).2
  · intro p q hpq
    generalize heP : e p = ep
    generalize heQ : e q = eq
    obtain ⟨i, pi⟩ := ep
    obtain ⟨j, pj⟩ := eq
    by_cases hij : i = j
    · subst j
      have hpi : pi ≠ pj := by
        intro he
        apply hpq
        apply e.injective
        rw [heP, heQ]
        exact congrArg (fun x => (⟨i, x⟩ : Ξ)) he
      change (box (e p).1.val (e p).2).SeparatedBy (box (e q).1.val (e q).2) _
      rw [heP, heQ]
      exact hSame i.val i.property hpi
    · change (box (e p).1.val (e p).2).SeparatedBy (box (e q).1.val (e q).2) _
      rw [heP, heQ]
      exact hCross i.val i.property j.val j.property (fun he => hij (Subtype.ext he)) pi pj

end ContinuousRectangleTilings
