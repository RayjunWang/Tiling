import Theorems.RectangleTilingsMixedCapCollars
import Theorems.RectangleTilingsCapLookaheadDirectCollar

/-! Add a neighboring event's temporary enclosures to the actual
mixed cap. The physical projected omission remains unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000

noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_appendCapLookahead_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ,
      ∀ {ι κ : Type} {movie : Fin 4} {B : HalfOpenLatticeBox 3}
        {I : Finset ι} {F : ι → HalfOpenLatticeBox 3} {start : ℤ} {height pad coarse : ℕ} {radius space : ℤ}
        (X : MixedCapCollars P M movie B I F start height pad coarse radius space)
        (J : Finset κ) (E : κ → HalfOpenLatticeBox 3),
      cutoff ≤ height → 0 ≤ space →
      (∀ p ∈ J, (E p).IsNestedIn B) →
      (∀ p ∈ J, ∀ j, (cutoff : ℤ) ≤ (E p).upper j - (E p).lower j ∧
        2 * space ≤ (E p).upper j - (E p).lower j ∧
        ((max pad coarse : ℕ) : ℤ) ≤ (E p).upper j - (E p).lower j) →
      (∀ p ∈ J, ∃ i j, (i : Fin 3) ≠ j ∧ (M : ℤ) ∣ (E p).upper i - (E p).lower i ∧
        (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
      (∀ p ∈ J, ProjectedRodExterior.NonspanningTwo B (E p)) →
      (∀ p ∈ J, ∀ j, (E p).lower j = B.lower j ∨ 4 * (coarse : ℤ) ≤ (E p).lower j - B.lower j) →
      (∀ p ∈ J, ∀ j, (E p).upper j = B.upper j ∨ 4 * (coarse : ℤ) ≤ B.upper j - (E p).upper j) →
      ((J : Set κ).Pairwise fun p q => (E p).SeparatedBy (E q) (6 * (coarse : ℤ) + 1)) →
      (∀ p ∈ I, ∀ q ∈ J, (X.outer p).SeparatedBy (E q) (6 * (coarse : ℤ) + 1)) →
      ∃ F₀ : κ → HalfOpenLatticeBox 3,
      ∃ Y : MixedCapCollars P M movie B (I.disjSum J) (Sum.elim F F₀) start height pad coarse radius space,
        (I.disjSum J).biUnion (fun p => ((Sum.elim F F₀) p).finsetCells) = I.biUnion (fun p => (F p).finsetCells) ∧
        (∀ p, Y.outer (.inl p) = X.outer p) ∧
        (∀ q, Y.outer (.inr q) = E q) ∧
        (∀ q (hq : q ∈ J), (Y.collars ⟨.inr q, Finset.inr_mem_disjSum.mpr hq⟩).count = 0) ∧
        (∀ q : ↥I, (Y.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = (X.collars q).count) ∧
        (∀ q ∈ J, (F₀ q).finsetCells = ∅) := by
  classical
  obtain ⟨cutoff, fill⟩ := hP.exists_positive_capLookaheadCollar_four M hM
  refine ⟨cutoff, ?_⟩
  intro ι κ movie B I F start height pad coarse radius space X J E hHeight hSpace hNest hWide hPeriod hNonspan hLow hUp
    hPair hApart
  have hLocal (p : ↥J) := fill B (E p) movie start height radius space hHeight (hNest p p.property)
    hSpace (fun j => ⟨(hWide p p.property j).1, (hWide p p.property j).2.1⟩) (hPeriod p p.property)
  choose center hCenter hEmpty hProtect D hNone using hLocal
  let F₀ (p : κ) := if hp : p ∈ J then center ⟨p, hp⟩ else E p
  have hF (p : κ) (hp : p ∈ J) : F₀ p = center ⟨p, hp⟩ := dif_pos hp
  let collars (p : ↥(I.disjSum J)) :
      CapCollarPrimitives P M movie start height radius space
        ((Sum.elim X.outer E) p.val) ((Sum.elim F F₀) p.val) := by
    obtain ⟨p, hp⟩ := p
    cases p with
    | inl p => exact X.collars ⟨p, Finset.inl_mem_disjSum.mp hp⟩
    | inr p =>
        have hq := Finset.inr_mem_disjSum.mp hp
        change CapCollarPrimitives P M movie start height radius space (E p) (F₀ p)
        exact (hF p hq).symm ▸ D ⟨p, hq⟩
  have hCount (q : κ) (hq : q ∈ J) : (collars ⟨.inr q, Finset.inr_mem_disjSum.mpr hq⟩).count = 0 := by
    have unchanged {C₁ C₂ : HalfOpenLatticeBox 3} (h : C₁ = C₂)
        (S : CapCollarPrimitives P M movie start height radius space (E q) C₁) :
        (h ▸ S).count = S.count := by cases h; rfl
    exact (unchanged (hF q hq).symm _).trans (hNone ⟨q, hq⟩)
  have hRead : (I.disjSum J).biUnion (fun p => ((Sum.elim F F₀) p).finsetCells) =
      I.biUnion (fun p => (F p).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_disjSum]
    constructor
    · rintro ⟨p, (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩), hu⟩
      · exact ⟨q, hq, hu⟩
      · change u ∈ (F₀ q).finsetCells at hu
        rw [hF q hq, hEmpty] at hu
        simp at hu
    · rintro ⟨q, hq, hu⟩
      exact ⟨Sum.inl q, Or.inl ⟨q, hq, rfl⟩, hu⟩
  let Y : MixedCapCollars P M movie B (I.disjSum J) (Sum.elim F F₀) start height pad coarse radius space := {
    outer := Sum.elim X.outer E
    inner := by
      intro p hp
      cases p with
      | inl p => exact X.inner p (Finset.inl_mem_disjSum.mp hp)
      | inr p =>
          have hq := Finset.inr_mem_disjSum.mp hp
          change (F₀ p).IsNestedIn (E p)
          rw [hF p hq]
          exact hCenter ⟨p, hq⟩
    nested := by
      intro p hp
      cases p with
      | inl p => exact X.nested p (Finset.inl_mem_disjSum.mp hp)
      | inr p => exact hNest p (Finset.inr_mem_disjSum.mp hp)
    fat := by
      intro p hp j
      cases p with
      | inl p => exact X.fat p (Finset.inl_mem_disjSum.mp hp) j
      | inr p => exact (hWide p (Finset.inr_mem_disjSum.mp hp) j).2.2
    nonspanning := by
      intro p hp
      cases p with
      | inl p => exact X.nonspanning p (Finset.inl_mem_disjSum.mp hp)
      | inr p => exact hNonspan p (Finset.inr_mem_disjSum.mp hp)
    wall_lower := by
      intro p hp j
      cases p with
      | inl p => exact X.wall_lower p (Finset.inl_mem_disjSum.mp hp) j
      | inr p => exact hLow p (Finset.inr_mem_disjSum.mp hp) j
    wall_upper := by
      intro p hp j
      cases p with
      | inl p => exact X.wall_upper p (Finset.inl_mem_disjSum.mp hp) j
      | inr p => exact hUp p (Finset.inr_mem_disjSum.mp hp) j
    separated := by
      intro p hp q hq hn
      cases p with
      | inl p =>
        cases q with
        | inl q => exact X.separated (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq) (fun h => hn (congrArg Sum.inl h))
        | inr q => exact hApart p (Finset.inl_mem_disjSum.mp hp) q (Finset.inr_mem_disjSum.mp hq)
      | inr p =>
        cases q with
        | inl q =>
            obtain ⟨j, h⟩ := hApart q (Finset.inl_mem_disjSum.mp hq) p (Finset.inr_mem_disjSum.mp hp)
            exact ⟨j, h.symm⟩
        | inr q => exact hPair (Finset.inr_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq) (fun h => hn (congrArg Sum.inr h))
    collars := collars
    port_wall := by
      intro q p
      obtain ⟨q, hq⟩ := q
      cases q with
      | inl q => exact X.port_wall ⟨q, Finset.inl_mem_disjSum.mp hq⟩ p
      | inr q =>
          have h := p.isLt
          have hz := hCount q (Finset.inr_mem_disjSum.mp hq)
          omega
    port_width := by
      intro q p
      obtain ⟨q, hq⟩ := q
      cases q with
      | inl q => exact X.port_width ⟨q, Finset.inl_mem_disjSum.mp hq⟩ p
      | inr q =>
          have h := p.isLt
          have hz := hCount q (Finset.inr_mem_disjSum.mp hq)
          omega
    outside := by
      intro p hp Q hQ hQP hSep
      cases p with
      | inl p => exact X.outside p (Finset.inl_mem_disjSum.mp hp) Q hQ hQP hSep
      | inr p =>
          have hq := Finset.inr_mem_disjSum.mp hp
          change Q.SeparatedBy (F₀ p) space
          rw [hF p hq]
          exact hProtect ⟨p, hq⟩ Q hSep
  }
  exact ⟨F₀, Y, hRead, fun _ => rfl, fun _ => rfl, hCount, fun _ => rfl, fun q hq => (hF q hq).symm ▸ hEmpty ⟨q, hq⟩⟩

end ContinuousRectangleTilings

