import Theorems.RectangleTilingsPuncturedBackground

/-! Regular enclosures with explicit expansion, for unbounded rods. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- No upper bound on any side length is needed. Each actual endpoint is
kept when it contacts the ambient boundary, and otherwise moved outward
by between C and 3C to a literal regular-grid cut. -/
theorem exists_boundaryControlledRegularEnclosures {d C : ℕ} {ι : Type*} (hC : 0 < C)
    (B : HalfOpenLatticeBox d) (I : Finset ι) (R : ι → HalfOpenLatticeBox d)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hR : ∀ r ∈ I, (R r).IsNestedIn B)
    (hLower : ∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ (C : ℤ) ≤ (R r).lower j - B.lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ (C : ℤ) ≤ B.upper j - (R r).upper j) :
    ∃ lo hi : ι → Fin d → ℕ,
      (∀ r j, lo r j ≤ regularBoxWidth B j / C) ∧
      (∀ r j, hi r j ≤ regularBoxWidth B j / C) ∧
      let E := fun r => regularBoxEnclosure B C (lo r) (hi r)
      (∀ r ∈ I, (R r).IsNestedIn (E r)) ∧
      (∀ r ∈ I, ∀ j,
        ((R r).lower j - (E r).lower j = 0 ∨ (C : ℤ) ≤ (R r).lower j - (E r).lower j) ∧
          (R r).lower j - (E r).lower j ≤ 3 * (C : ℤ)) ∧
      (∀ r ∈ I, ∀ j,
        ((E r).upper j - (R r).upper j = 0 ∨ (C : ℤ) ≤ (E r).upper j - (R r).upper j) ∧
          (E r).upper j - (R r).upper j ≤ 3 * (C : ℤ)) ∧
      (∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ (C : ℤ) ≤ (R r).lower j - (E r).lower j) ∧
      (∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ (C : ℤ) ≤ (E r).upper j - (R r).upper j) := by
  classical
  let cut (j : Fin d) := regularIntervalCut (B.lower j) (regularBoxWidth B j) C
  have hEnd (j : Fin d) : B.lower j + (regularBoxWidth B j : ℤ) = B.upper j := by
    rw [regularBoxWidth_cast B C hB j]
    omega
  have lower (r : ι) (j : Fin d) : ∃ k ≤ regularBoxWidth B j / C, r ∈ I →
      ((R r).lower j - cut j k = 0 ∨ (C : ℤ) ≤ (R r).lower j - cut j k) ∧
        (R r).lower j - cut j k ≤ 3 * (C : ℤ) ∧
        ((R r).lower j = B.lower j ∨ (C : ℤ) ≤ (R r).lower j - cut j k) := by
    by_cases hr : r ∈ I
    · have hU : (R r).lower j ≤ B.lower j + (regularBoxWidth B j : ℤ) := by
        rw [hEnd j]
        exact (hR r hr j).2.1.trans (hR r hr j).2.2
      obtain ⟨k, hk, hcut⟩ := exists_regularLowerCut _ _ _ hC (regularBoxWidth_ge B C hB j)
        _ hU (hLower r hr j)
      refine ⟨k, hk, fun _ => ?_⟩
      rcases hcut with ⟨hc, he⟩ | hg
      · change cut j k = (R r).lower j at he
        rw [he, sub_self]
        exact ⟨Or.inl rfl, by positivity, Or.inl hc⟩
      · exact ⟨Or.inr hg.1, hg.2, Or.inr hg.1⟩
    · exact ⟨0, Nat.zero_le _, fun h => (hr h).elim⟩
  have upper (r : ι) (j : Fin d) : ∃ k ≤ regularBoxWidth B j / C, r ∈ I →
      (cut j k - (R r).upper j = 0 ∨ (C : ℤ) ≤ cut j k - (R r).upper j) ∧
        cut j k - (R r).upper j ≤ 3 * (C : ℤ) ∧
        ((R r).upper j = B.upper j ∨ (C : ℤ) ≤ cut j k - (R r).upper j) := by
    by_cases hr : r ∈ I
    · have hL := (hR r hr j).1.trans (hR r hr j).2.1
      have hGap := hUpper r hr j
      rw [← hEnd j] at hGap
      obtain ⟨k, hk, hcut⟩ := exists_regularUpperCut _ _ _ hC (regularBoxWidth_ge B C hB j)
        _ hL hGap
      refine ⟨k, hk, fun _ => ?_⟩
      rcases hcut with ⟨hc, he⟩ | hg
      · change cut j k = (R r).upper j at he
        rw [he, sub_self]
        exact ⟨Or.inl rfl, by positivity, Or.inl (hc.trans (hEnd j))⟩
      · exact ⟨Or.inr hg.1, hg.2, Or.inr hg.1⟩
    · exact ⟨0, Nat.zero_le _, fun h => (hr h).elim⟩
  choose lo hlo hlg using lower
  choose hi hhi hhg using upper
  refine ⟨lo, hi, hlo, hhi, ?_, (fun r hr j => ⟨(hlg r j hr).1, (hlg r j hr).2.1⟩),
    (fun r hr j => ⟨(hhg r j hr).1, (hhg r j hr).2.1⟩),
    (fun r hr j => (hlg r j hr).2.2), (fun r hr j => (hhg r j hr).2.2)⟩
  intro r hr j
  have hl := (hlg r j hr).1
  have hh := (hhg r j hr).1
  change cut j (lo r j) ≤ (R r).lower j ∧ (R r).lower j ≤ (R r).upper j ∧
    (R r).upper j ≤ cut j (hi r j)
  refine ⟨?_, (hR r hr j).2.1, ?_⟩
  · rcases hl with h | h <;> omega
  · rcases hh with h | h <;> omega

/-- Compatibility form omitting the additional boundary readback. -/
theorem exists_controlledRegularEnclosures {d C : ℕ} {ι : Type*} (hC : 0 < C)
    (B : HalfOpenLatticeBox d) (I : Finset ι) (R : ι → HalfOpenLatticeBox d)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hR : ∀ r ∈ I, (R r).IsNestedIn B)
    (hLower : ∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ (C : ℤ) ≤ (R r).lower j - B.lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ (C : ℤ) ≤ B.upper j - (R r).upper j) :
    ∃ lo hi : ι → Fin d → ℕ,
      (∀ r j, lo r j ≤ regularBoxWidth B j / C) ∧
      (∀ r j, hi r j ≤ regularBoxWidth B j / C) ∧
      let E := fun r => regularBoxEnclosure B C (lo r) (hi r)
      (∀ r ∈ I, (R r).IsNestedIn (E r)) ∧
      (∀ r ∈ I, ∀ j,
        ((R r).lower j - (E r).lower j = 0 ∨ (C : ℤ) ≤ (R r).lower j - (E r).lower j) ∧
          (R r).lower j - (E r).lower j ≤ 3 * (C : ℤ)) ∧
      (∀ r ∈ I, ∀ j,
        ((E r).upper j - (R r).upper j = 0 ∨ (C : ℤ) ≤ (E r).upper j - (R r).upper j) ∧
          (E r).upper j - (R r).upper j ≤ 3 * (C : ℤ)) := by
  obtain ⟨lo, hi, hlo, hhi, hNest, hL, hU, _, _⟩ :=
    exists_boundaryControlledRegularEnclosures hC B I R hB hR hLower hUpper
  exact ⟨lo, hi, hlo, hhi, hNest, hL, hU⟩

theorem controlled_enclosures_separated {d : ℕ} (R S E F : HalfOpenLatticeBox d) (C gap : ℤ)
    (hE : ∀ j, E.upper j - R.upper j ≤ 3 * C ∧ R.lower j - E.lower j ≤ 3 * C)
    (hF : ∀ j, F.upper j - S.upper j ≤ 3 * C ∧ S.lower j - F.lower j ≤ 3 * C)
    (hSep : R.SeparatedBy S (6 * C + gap)) : E.SeparatedBy F gap := by
  obtain ⟨j, hs | hs⟩ := hSep
  · exact ⟨j, Or.inl (by have he := hE j; have hf := hF j; omega)⟩
  · exact ⟨j, Or.inr (by have he := hE j; have hf := hF j; omega)⟩

theorem controlled_enclosure_avoids {d : ℕ} (R E W : HalfOpenLatticeBox d) (C gap : ℤ)
    (hE : ∀ j, E.upper j - R.upper j ≤ 3 * C ∧ R.lower j - E.lower j ≤ 3 * C)
    (hSep : R.SeparatedBy W (3 * C + gap)) : E.SeparatedBy W gap := by
  obtain ⟨j, hs | hs⟩ := hSep
  · exact ⟨j, Or.inl (by have he := hE j; omega)⟩
  · exact ⟨j, Or.inr (by have he := hE j; omega)⟩

end ContinuousRectangleTilings
