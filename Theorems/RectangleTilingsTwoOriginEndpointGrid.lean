import Theorems.RectangleTilingsFreePeriodicInterval
import Theorems.RectangleTilingsProcessorAlignment

/-! A fat endpoint grid for bounded intervals at either actual boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

/-- Fat padded intervals below an empty seam use the lower ambient
phase. Those above it use the upper ambient phase. This supports
arbitrary ambient residues and preserves literal boundary contacts. -/
theorem exists_twoOrigin_interval_enclosures {ι : Type*} (I : Finset ι) (B : ι → EventInterval)
    (M : ℕ+) (a b : ℤ) (pad bound : ℕ)
    (hIn : ∀ p ∈ I, a ≤ (B p).lower ∧ (B p).upper ≤ b)
    (hBound : ∀ p ∈ I, (B p).width ≤ bound)
    (hGap : ∀ p ∈ I,
      ((B p).lower = a ∨ (pad : ℤ) + (M : ℤ) ≤ (B p).lower - a) ∧
      ((B p).upper = b ∨ (pad : ℤ) + (M : ℤ) ≤ b - (B p).upper))
    (hRoom : ((((I.card + 1) * (((M : ℕ) + bound + 2 * (pad + (M : ℕ)) + 1) * (M : ℕ)) : ℕ)) : ℤ) ≤ b - a) :
    ∃ (lower upper : ι → ℤ) (levels : Finset ℤ),
      a ∈ levels ∧ b ∈ levels ∧ levels.card ≤ 2 * I.card + 2 ∧
      (∀ x y, x ∈ levels → y ∈ levels → x < y → (M : ℤ) ≤ y - x) ∧
      (∀ p ∈ I, lower p ∈ levels ∧ upper p ∈ levels ∧
        a ≤ lower p ∧ lower p ≤ (B p).lower ∧ (B p).upper ≤ upper p ∧ upper p ≤ b ∧
        (M : ℤ) ∣ upper p - lower p) ∧
      (∀ p ∈ I, ((B p).lower = a ∧ lower p = a ∨ (pad : ℤ) ≤ (B p).lower - lower p) ∧
        ((B p).upper = b ∧ upper p = b ∨ (pad : ℤ) ≤ upper p - (B p).upper) ∧
        (B p).lower - lower p < (pad : ℤ) + (M : ℤ) ∧ upper p - (B p).upper < (pad : ℤ) + (M : ℤ)) := by
  classical
  obtain ⟨s, hS, hR, _, _, hClear⟩ := exists_freePeriodicMovieInterval M I B a b M bound (pad + M)
    (dvd_refl _) hBound hRoom
  have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  let seam := s + (M : ℤ)
  have hLocal (p : ↥I) : ∃ lo hi : ℤ, ∃ right : Bool,
      a ≤ lo ∧ lo ≤ (B p).lower ∧ (B p).upper ≤ hi ∧ hi ≤ b ∧
      lo ≡ (if right then b else a) [ZMOD (M : ℤ)] ∧ hi ≡ (if right then b else a) [ZMOD (M : ℤ)] ∧
      (if right then seam ≤ lo ∧ seam ≤ hi else lo ≤ s ∧ hi ≤ s) ∧
      (((B p).lower = a ∧ lo = a) ∨ (pad : ℤ) ≤ (B p).lower - lo) ∧
      (((B p).upper = b ∧ hi = b) ∨ (pad : ℤ) ≤ hi - (B p).upper) ∧
      (B p).lower - lo < (pad : ℤ) + (M : ℤ) ∧ hi - (B p).upper < (pad : ℤ) + (M : ℤ) := by
    have hBP := (B p).ordered
    have hInside := hIn p p.property
    have hMargins := hGap p p.property
    rcases hClear p p.property with hHigh | hLow
    · change seam + ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (B p).lower at hHigh
      push_cast at hHigh
      obtain ⟨lo, up, hLo, hUp, hlo, hlo', hup, hup'⟩ :=
        exists_phasePadding_endpoints M M.pos b (B p).lower (B p).upper pad
      have hSA : seam ≤ lo := by omega
      have ha : a ≤ lo := by dsimp only [seam] at hSA; omega
      by_cases hB : (B p).upper = b
      · refine ⟨lo, b, true, ha, by omega, hB.le, le_rfl, hLo, Int.ModEq.refl _, ⟨hSA, hR⟩,
          Or.inr (by omega), Or.inl ⟨hB, rfl⟩, by omega, ?_⟩
        omega
      · have hb := hMargins.2.resolve_left hB
        exact ⟨lo, up, true, ha, by omega, by omega, by omega, hLo, hUp, ⟨hSA, by omega⟩,
          Or.inr (by omega), Or.inr (by omega), by omega, by omega⟩
    · push_cast at hLow
      obtain ⟨low, hi, hLow', hHi, hlo, hlo', hhi, hhi'⟩ :=
        exists_phasePadding_endpoints M M.pos a (B p).lower (B p).upper pad
      have hST : hi ≤ s := by omega
      have hb : hi ≤ b := by omega
      by_cases hA : (B p).lower = a
      · exact ⟨a, hi, false, le_rfl, hA.ge, by omega, hb, Int.ModEq.refl _, hHi, ⟨hS, hST⟩,
          Or.inl ⟨hA, rfl⟩, Or.inr (by omega), by omega, by omega⟩
      · have ha := hMargins.1.resolve_left hA
        exact ⟨low, hi, false, by omega, by omega, by omega, hb, hLow', hHi, ⟨by omega, hST⟩,
          Or.inr (by omega), Or.inr (by omega), by omega, by omega⟩
  choose low high right hAL hLo hHi hBU hLP hUP hLoc hCL hCR hSizeL hSizeR using hLocal
  let lower (p : ι) : ℤ := if hp : p ∈ I then low ⟨p, hp⟩ else a
  let upper (p : ι) : ℤ := if hp : p ∈ I then high ⟨p, hp⟩ else b
  let levels := insert a (insert b (I.image lower ∪ I.image upper))
  have hLow (p : ι) (hp : p ∈ I) : lower p = low ⟨p, hp⟩ := dif_pos hp
  have hHigh (p : ι) (hp : p ∈ I) : upper p = high ⟨p, hp⟩ := dif_pos hp
  have hTag (x : ℤ) (hx : x ∈ levels) :
      (x ≡ a [ZMOD (M : ℤ)] ∧ x ≤ s) ∨ (x ≡ b [ZMOD (M : ℤ)] ∧ seam ≤ x) := by
    change x ∈ insert a (insert b (I.image lower ∪ I.image upper)) at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inl ⟨Int.ModEq.refl _, hS⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inr ⟨Int.ModEq.refl _, hR⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      rw [hLow p hp]
      cases he : right ⟨p, hp⟩
      · exact Or.inl ⟨by simpa [he] using hLP ⟨p, hp⟩, (by simpa [he] using hLoc ⟨p, hp⟩ : _ ∧ _).1⟩
      · exact Or.inr ⟨by simpa [he] using hLP ⟨p, hp⟩, (by simpa [he] using hLoc ⟨p, hp⟩ : _ ∧ _).1⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      rw [hHigh p hp]
      cases he : right ⟨p, hp⟩
      · exact Or.inl ⟨by simpa [he] using hUP ⟨p, hp⟩, (by simpa [he] using hLoc ⟨p, hp⟩ : _ ∧ _).2⟩
      · exact Or.inr ⟨by simpa [he] using hUP ⟨p, hp⟩, (by simpa [he] using hLoc ⟨p, hp⟩ : _ ∧ _).2⟩
  have hSize : levels.card ≤ 2 * I.card + 2 := by
    have h₁ : levels.card ≤ (insert b (I.image lower ∪ I.image upper)).card + 1 := Finset.card_insert_le _ _
    have h₂ := Finset.card_insert_le b (I.image lower ∪ I.image upper)
    have hu := (Finset.card_union_le (I.image lower) (I.image upper)).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    omega
  refine ⟨lower, upper, levels, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hSize, ?_, ?_, ?_⟩
  · intro x y hx hy hxy
    have phaseStep {r : ℤ} (h₁ : x ≡ r [ZMOD (M : ℤ)]) (h₂ : y ≡ r [ZMOD (M : ℤ)]) :=
      Int.le_of_dvd (sub_pos.mpr hxy) (Int.modEq_iff_dvd.mp (h₁.trans h₂.symm))
    have hSeam : seam = s + (M : ℤ) := rfl
    rcases hTag x hx with ⟨hX, hL⟩ | ⟨hX, hL⟩ <;> rcases hTag y hy with ⟨hY, hU⟩ | ⟨hY, hU⟩
    · exact phaseStep hX hY
    · omega
    · omega
    · exact phaseStep hX hY
  · intro p hp
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem lower hp))),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem upper hp))), ?_⟩
    rw [hLow p hp, hHigh p hp]
    exact ⟨hAL ⟨p, hp⟩, hLo ⟨p, hp⟩, hHi ⟨p, hp⟩, hBU ⟨p, hp⟩,
      Int.modEq_iff_dvd.mp ((hLP ⟨p, hp⟩).trans (hUP ⟨p, hp⟩).symm)⟩
  · intro p hp
    rw [hLow p hp, hHigh p hp]
    exact ⟨hCL ⟨p, hp⟩, hCR ⟨p, hp⟩, hSizeL ⟨p, hp⟩, hSizeR ⟨p, hp⟩⟩

end ContinuousRectangleTilings

