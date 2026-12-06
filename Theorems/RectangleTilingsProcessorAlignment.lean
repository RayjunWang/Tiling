import Theorems.RectangleTilingsLaneSeparation
import Theorems.RectangleTilingsStageJoins

/-! Literal phase padding for the normal supports of processor blocks. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_phasePadding_endpoints (M : ℕ) (hM : 0 < M)
    (phase lower upper : ℤ) (gap : ℕ) :
    ∃ a b : ℤ,
      a ≡ phase [ZMOD (M : ℤ)] ∧ b ≡ phase [ZMOD (M : ℤ)] ∧
      lower - (gap : ℤ) - (M : ℤ) < a ∧ a ≤ lower - (gap : ℤ) ∧
      upper + (gap : ℤ) ≤ b ∧ b < upper + (gap : ℤ) + (M : ℤ) := by
  let origin := lower - (gap : ℤ) - (M : ℤ) + 1
  let a := residueLaneStart M origin 0 phase 0
  let b := residueLaneStart M (upper + (gap : ℤ)) 0 phase 0
  have hL := residueLaneStart_spec M hM origin 0 phase 0
  have hR := residueLaneStart_spec M hM (upper + (gap : ℤ)) 0 phase 0
  change origin + (0 : ℤ) * 0 ≤ a ∧ a < origin + (0 : ℤ) * 0 + (M : ℤ) ∧
    a ≡ phase [ZMOD (M : ℤ)] at hL
  change upper + (gap : ℤ) + (0 : ℤ) * 0 ≤ b ∧
    b < upper + (gap : ℤ) + (0 : ℤ) * 0 + (M : ℤ) ∧ b ≡ phase [ZMOD (M : ℤ)] at hR
  dsimp only [origin] at hL
  refine ⟨a, b, hL.2.2, hR.2.2, ?_, ?_, ?_, ?_⟩
  · have := hL.1; omega
  · have := hL.2.1; omega
  · have := hR.1; omega
  · have := hR.2.1; omega

private theorem phase_le_step_of_lt (M : ℕ) (hM : 0 < M) {a b : ℤ}
    (h : a ≡ b [ZMOD (M : ℤ)]) (hlt : a < b) : a + (M : ℤ) ≤ b := by
  have hd : (M : ℤ) ∣ b - a := Int.modEq_iff_dvd.mp h
  have hx : 0 < b - a := sub_pos.mpr hlt
  have hh := Int.le_of_dvd hx hd
  have hm : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  omega

/-- A one-period block either avoids a same-phase obstacle support,
or its whole normal interval lies in that literal support. -/
theorem phaseBlock_inside_or_disjoint (M : ℕ) (hM : 0 < M) (phase a b z : ℤ)
    (ha : a ≡ phase [ZMOD (M : ℤ)]) (hb : b ≡ phase [ZMOD (M : ℤ)])
    (hz : z ≡ phase [ZMOD (M : ℤ)]) :
    z + (M : ℤ) ≤ a ∨ b ≤ z ∨ (a ≤ z ∧ z + (M : ℤ) ≤ b) := by
  rcases le_or_gt b z with h | h
  · exact Or.inr (Or.inl h)
  rcases le_or_gt a z with hl | hl
  · exact Or.inr (Or.inr ⟨hl, phase_le_step_of_lt M hM (hz.trans hb.symm) h⟩)
  · exact Or.inl (phase_le_step_of_lt M hM (hz.trans ha.symm) hl)

/-- Align a carrier on one normal coordinate while keeping its original
physical support and transverse windows unchanged inside the padding. -/
theorem exists_phasePaddedBox {d : ℕ} (B : HalfOpenLatticeBox d)
    (hB : ∀ j, B.lower j ≤ B.upper j) (i : Fin d)
    (M : ℕ) (hM : 0 < M) (phase : ℤ) (gap : ℕ) :
    ∃ E : HalfOpenLatticeBox d,
      B.IsNestedIn E ∧
      E.lower i ≡ phase [ZMOD (M : ℤ)] ∧ E.upper i ≡ phase [ZMOD (M : ℤ)] ∧
      (gap : ℤ) ≤ B.lower i - E.lower i ∧ B.lower i - E.lower i < (gap : ℤ) + (M : ℤ) ∧
      (gap : ℤ) ≤ E.upper i - B.upper i ∧ E.upper i - B.upper i < (gap : ℤ) + (M : ℤ) ∧
      (∀ j ≠ i, E.lower j = B.lower j ∧ E.upper j = B.upper j) := by
  obtain ⟨a, b, ha, hb, ha', ha'', hb', hb''⟩ :=
    exists_phasePadding_endpoints M hM phase (B.lower i) (B.upper i) gap
  let E := B.axisSlab i a b
  have h1 : E.lower i = a := Function.update_self _ _ _
  have h2 : E.upper i = b := Function.update_self _ _ _
  have htrans (j : Fin d) (hj : j ≠ i) : E.lower j = B.lower j ∧ E.upper j = B.upper j :=
    ⟨Function.update_of_ne hj _ _, Function.update_of_ne hj _ _⟩
  refine ⟨E, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htrans⟩
  · intro j
    by_cases hj : j = i
    · subst j
      rw [h1, h2]
      exact ⟨by omega, hB i, by omega⟩
    · rw [(htrans j hj).1, (htrans j hj).2]
      exact ⟨le_rfl, hB j, le_rfl⟩
  · rw [h1]; exact ha
  · rw [h2]; exact hb
  · rw [h1]; omega
  · rw [h1]; omega
  · rw [h2]; omega
  · rw [h2]; omega

theorem extrudedRegion_periodBlocks (i : Fin 4) (start : ℤ) (M n : ℕ) (F : Finset (Site 3)) :
    (Finset.range n).biUnion (fun k => extrudedRegion i (start + ((k * M : ℕ) : ℤ)) M F) =
      extrudedRegion i start (n * M) F := by
  induction n with
  | zero =>
    ext u
    simp [mem_extrudedRegion]
    omega
  | succ n ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih, Finset.union_comm]
    exact (extrudedRegion_append i F start (n * M) M).2.trans (by
      rw [Nat.succ_mul])

/-- Cutting out same-phase carriers on a target block removes whole
projected footprints. The proof uses their literal normal supports. -/
theorem phaseBlock_sdiff_alignedCarriers {ι : Type*} (i : Fin 4) (M : ℕ) (hM : 0 < M)
    (phase z : ℤ) (hz : z ≡ phase [ZMOD (M : ℤ)]) (F : Finset (Site 3))
    (I : Finset ι) (lower : ι → ℤ) (width : ι → ℕ) (base : ι → Finset (Site 3))
    (hL : ∀ t ∈ I, lower t ≡ phase [ZMOD (M : ℤ)])
    (hR : ∀ t ∈ I, lower t + (width t : ℤ) ≡ phase [ZMOD (M : ℤ)]) :
    let active := I.filter fun t => lower t ≤ z ∧ z + (M : ℤ) ≤ lower t + (width t : ℤ)
    extrudedRegion i z M F \ (I.biUnion fun t => extrudedRegion i (lower t) (width t) (base t)) =
      extrudedRegion i z M (F \ active.biUnion base) := by
  intro active
  ext u
  have hActive (t : ι) : t ∈ active ↔ t ∈ I ∧ lower t ≤ z ∧ z + (M : ℤ) ≤ lower t + (width t : ℤ) :=
    Finset.mem_filter
  simp only [Finset.mem_sdiff, Finset.mem_biUnion, mem_extrudedRegion]
  constructor
  · rintro ⟨⟨hl, hr, hF⟩, hAvoid⟩
    refine ⟨hl, hr, hF, ?_⟩
    rintro ⟨t, ht, hp⟩
    obtain ⟨ht', hLo, hHi⟩ := (hActive t).mp ht
    exact hAvoid ⟨t, ht', hLo.trans hl, hr.trans_le hHi, hp⟩
  · rintro ⟨hl, hr, hF, hAvoid⟩
    refine ⟨⟨hl, hr, hF⟩, ?_⟩
    rintro ⟨t, ht, htLo, htHi, hp⟩
    rcases phaseBlock_inside_or_disjoint M hM phase (lower t) (lower t + (width t : ℤ)) z
      (hL t ht) (hR t ht) hz with h | h | h
    · omega
    · omega
    · exact hAvoid ⟨t, (hActive t).mpr ⟨ht, h.1, h.2⟩, hp⟩

end ContinuousRectangleTilings
