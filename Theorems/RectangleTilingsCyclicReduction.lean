import Theorems.RectangleTilingsReducedWords

/-!
# Cyclic reduction in the actual free product

Matching endpoint factors can be rotated together, strictly shortening the
normal form. Finite descent therefore gives an identity, a factor element,
or a nonempty reduced word with different endpoint factors.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ReducedWords

open Monoid.CoprodI

universe u v

section Indexed

variable {ι : Type u} {M : ι → Type v} [∀ i, Group (M i)]
    [DecidableEq ι] [∀ i, DecidableEq (M i)]

/-- Multiplication in the first factor can only replace or delete the first
syllable; it cannot create an additional syllable. -/
theorem indexedLength_of_mul_neWord_le {i j : ι} (w : NeWord M i j) (a : M i) :
    indexedLength (Monoid.CoprodI.of a * w.prod) ≤ w.toList.length := by
  induction w with
  | singleton b hb =>
    simpa only [NeWord.prod_singleton, ← map_mul, NeWord.toList,
      List.length_singleton] using indexedLength_of_le (a * b)
  | append w₁ hne w₂ ih₁ ih₂ =>
    rw [NeWord.append_prod, ← mul_assoc]
    have h := indexedLength_mul (Monoid.CoprodI.of a * w₁.prod) w₂.prod
    rw [indexedLength_neWord_prod] at h
    simpa only [NeWord.toList, List.length_append] using le_trans h (Nat.add_le_add_right (ih₁ a) _)

/-- The analogous no-growth estimate for the final factor. -/
theorem indexedLength_neWord_mul_of_le {i j : ι} (w : NeWord M i j) (a : M j) :
    indexedLength (w.prod * Monoid.CoprodI.of a) ≤ w.toList.length := by
  have h := indexedLength_of_mul_neWord_le w.inv a⁻¹
  rw [NeWord.inv_prod, map_inv, ← mul_inv_rev, indexedLength_inv,
    neWord_inv_length] at h
  exact h

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem word_empty_or_cons (w : Word M) :
    w = Word.empty ∨ ∃ (i : ι) (a : M i) (tail : Word M)
      (hfirst : tail.fstIdx ≠ some i) (ha : a ≠ 1), w = Word.cons a tail hfirst ha := by
  induction w using Word.consRecOn with
  | empty => exact Or.inl rfl
  | cons i a tail hfirst ha _ => exact Or.inr ⟨i, a, tail, hfirst, ha, rfl⟩

/-- The three possible cyclic cores, including the empty indexed family. -/
def IsIndexedCyclicCore (g : Monoid.CoprodI M) : Prop :=
  g = 1 ∨ (∃ (i : ι) (a : M i), g = Monoid.CoprodI.of a) ∨
    ∃ (i j : ι) (w : NeWord M i j), i ≠ j ∧ g = w.prod

/-- Every free-product element is conjugate to a cyclic core. -/
theorem exists_indexed_cyclic_reduction (g : Monoid.CoprodI M) :
    ∃ a c : Monoid.CoprodI M, g = a * c * a⁻¹ ∧ IsIndexedCyclicCore c := by
  suffices ∀ n : ℕ, ∀ g : Monoid.CoprodI M, indexedLength g = n →
      ∃ a c : Monoid.CoprodI M, g = a * c * a⁻¹ ∧ IsIndexedCyclicCore c from this _ g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g hn
    rcases word_empty_or_cons (Word.equiv g) with hw | ⟨i, b, tail, hfirst, hb, hw⟩
    · have hg : g = 1 := by
        have hp := congrArg Word.prod hw
        simpa only [prod_word_equiv, Word.prod_empty] using hp
      exact ⟨1, g, by simp, Or.inl hg⟩
    · have hg : g = Monoid.CoprodI.of b * tail.prod := by
        rw [← prod_word_equiv g, hw, Word.prod_cons]
      by_cases ht : tail = Word.empty
      · refine ⟨1, g, by simp, Or.inr (Or.inl ⟨i, b, ?_⟩)⟩
        simpa only [ht, Word.prod_empty, mul_one] using hg
      · obtain ⟨k, j, w, htail⟩ := NeWord.of_word tail ht
        have hik : i ≠ k := by
          intro hik
          subst k
          apply hfirst
          rw [← htail]
          simp only [Word.fstIdx, NeWord.toWord, NeWord.toList_head?, Option.map_some]
        have hgw : g = Monoid.CoprodI.of b * w.prod := by
          rw [hg, ← htail]
          rfl
        by_cases hij : i = j
        · subst j
          have hshort : indexedLength (w.prod * Monoid.CoprodI.of b) < n := by
            have hbound := indexedLength_neWord_mul_of_le w b
            have hlen : indexedLength g = w.toList.length + 1 := by
              rw [indexedLength, hw, Word.cons_toList, List.length_cons, ← htail]
              rfl
            omega
          obtain ⟨a, c, hac, hc⟩ := ih _ hshort (w.prod * Monoid.CoprodI.of b) rfl
          refine ⟨Monoid.CoprodI.of b * a, c, ?_, hc⟩
          rw [hgw]
          calc
            Monoid.CoprodI.of b * w.prod =
                Monoid.CoprodI.of b * (w.prod * Monoid.CoprodI.of b) *
                  (Monoid.CoprodI.of b)⁻¹ := by group
            _ = Monoid.CoprodI.of b * (a * c * a⁻¹) * (Monoid.CoprodI.of b)⁻¹ := by rw [hac]
            _ = (Monoid.CoprodI.of b * a) * c * (Monoid.CoprodI.of b * a)⁻¹ := by group
        · refine ⟨1, g, by simp, Or.inr (Or.inr
            ⟨i, j, NeWord.append (NeWord.singleton b hb) hik w, hij, ?_⟩)⟩
          simpa only [NeWord.append_prod, NeWord.prod_singleton] using hgw

end Indexed

section WordSizes

variable {ι : Type u} {M : ι → Type v} [∀ i, Monoid (M i)]

theorem neWord_length_pos {i j : ι} (w : NeWord M i j) : 0 < w.toList.length :=
  Nat.pos_of_ne_zero (fun h => w.toList_ne_nil (List.length_eq_zero_iff.mp h))

theorem neWord_head_ne_one {i j : ι} (w : NeWord M i j) : w.head ≠ 1 := by
  induction w with
  | singleton a ha => exact ha
  | append w₁ _ _ ih₁ _ => exact ih₁

theorem neWord_length_one {i j : ι} (w : NeWord M i j) (h : w.toList.length = 1) :
    i = j ∧ w.prod = Monoid.CoprodI.of w.head := by
  cases w with
  | singleton a ha => exact ⟨rfl, NeWord.prod_singleton a ha⟩
  | append w₁ hne w₂ =>
    have h₁ := neWord_length_pos w₁
    have h₂ := neWord_length_pos w₂
    simp only [NeWord.toList, List.length_append] at h
    omega

end WordSizes

section Binary

variable (A B : Type u) [Group A] [Group B]

@[simp] theorem binaryIndexedEquiv_inl (a : A) :
    binaryIndexedEquiv A B (Monoid.Coprod.inl a) =
      Monoid.CoprodI.of (M := Factor A B) (i := false) a := by
  change binaryToIndexed A B (Monoid.Coprod.inl a) = _
  rw [binaryToIndexed, Monoid.Coprod.lift_apply_inl]
  rfl

@[simp] theorem binaryIndexedEquiv_inr (b : B) :
    binaryIndexedEquiv A B (Monoid.Coprod.inr b) =
      Monoid.CoprodI.of (M := Factor A B) (i := true) b := by
  change binaryToIndexed A B (Monoid.Coprod.inr b) = _
  rw [binaryToIndexed, Monoid.Coprod.lift_apply_inr]
  rfl

@[simp] theorem binaryIndexedEquiv_symm_of_false (a : A) :
    (binaryIndexedEquiv A B).symm
      (Monoid.CoprodI.of (M := Factor A B) (i := false) a) = Monoid.Coprod.inl a := by
  change indexedToBinary A B (Monoid.CoprodI.of (M := Factor A B) (i := false) a) = _
  exact Monoid.CoprodI.lift_of (M := Factor A B) (i := false) _ a

@[simp] theorem binaryIndexedEquiv_symm_of_true (b : B) :
    (binaryIndexedEquiv A B).symm
      (Monoid.CoprodI.of (M := Factor A B) (i := true) b) = Monoid.Coprod.inr b := by
  change indexedToBinary A B (Monoid.CoprodI.of (M := Factor A B) (i := true) b) = _
  exact Monoid.CoprodI.lift_of (M := Factor A B) (i := true) _ b

/-- Cyclic cores expressed in the primary binary coproduct. -/
def IsCyclicCore (c : Monoid.Coprod A B) : Prop :=
  c = 1 ∨ (∃ a : A, c = Monoid.Coprod.inl a) ∨ (∃ b : B, c = Monoid.Coprod.inr b) ∨
    ∃ (i j : Bool) (w : NeWord (Factor A B) i j),
      i ≠ j ∧ c = (binaryIndexedEquiv A B).symm w.prod

variable [DecidableEq A] [DecidableEq B]

/-- Every element of the primary group is conjugate to an identity,
a single-factor element, or a distinct-endpoint reduced word. -/
theorem exists_cyclic_reduction (g : Monoid.Coprod A B) :
    ∃ a c : Monoid.Coprod A B, g = a * c * a⁻¹ ∧ IsCyclicCore A B c := by
  obtain ⟨a, c, hconj, hc⟩ := exists_indexed_cyclic_reduction (binaryIndexedEquiv A B g)
  refine ⟨(binaryIndexedEquiv A B).symm a, (binaryIndexedEquiv A B).symm c, ?_, ?_⟩
  · have h := congrArg (binaryIndexedEquiv A B).symm hconj
    simpa only [MulEquiv.symm_apply_apply, map_mul, map_inv] using h
  · rcases hc with rfl | ⟨i, x, rfl⟩ | ⟨i, j, w, hij, rfl⟩
    · exact Or.inl (map_one _)
    · cases i with
      | false => exact Or.inr (Or.inl ⟨x, binaryIndexedEquiv_symm_of_false A B x⟩)
      | true => exact Or.inr (Or.inr (Or.inl ⟨x, binaryIndexedEquiv_symm_of_true A B x⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, j, w, hij, rfl⟩))

end Binary

section Projection

variable (A B : Type u) [Group A] [Group B]

/-- Projection to the second free-product factor. -/
def rightProjection : Monoid.Coprod A B →* B := Monoid.Coprod.lift 1 (.id B)

@[simp] theorem rightProjection_inl (a : A) : rightProjection A B (Monoid.Coprod.inl a) = 1 :=
  Monoid.Coprod.lift_apply_inl _ _ a

@[simp] theorem rightProjection_inr (b : B) : rightProjection A B (Monoid.Coprod.inr b) = b :=
  Monoid.Coprod.lift_apply_inr _ _ b

theorem rightProjection_eq_snd_toProd (g : Monoid.Coprod A B) :
    rightProjection A B g = (Monoid.Coprod.toProd g).2 := by
  have h : rightProjection A B = (MonoidHom.snd A B).comp Monoid.Coprod.toProd := by
    apply Monoid.Coprod.hom_ext <;> ext x <;> rfl
  exact DFunLike.congr_fun h g

/-- A two-syllable cyclic word has nontrivial projection to the second factor. -/
theorem rightProjection_ne_one_of_cyclic_length_two {i j : Bool}
    (w : NeWord (Factor A B) i j) (hij : i ≠ j) (hlen : w.toList.length = 2) :
    rightProjection A B ((binaryIndexedEquiv A B).symm w.prod) ≠ 1 := by
  cases w with
  | singleton a ha => exact False.elim (hij rfl)
  | @append i k l j w₁ hkl w₂ =>
    have hp₁ := neWord_length_pos w₁
    have hp₂ := neWord_length_pos w₂
    simp only [NeWord.toList, List.length_append] at hlen
    have h₁ : w₁.toList.length = 1 := by omega
    have h₂ : w₂.toList.length = 1 := by omega
    obtain ⟨rfl, hw₁⟩ := neWord_length_one w₁ h₁
    obtain ⟨rfl, hw₂⟩ := neWord_length_one w₂ h₂
    rw [NeWord.append_prod, hw₁, hw₂, map_mul, map_mul]
    cases i <;> cases l
    · exact False.elim (hij rfl)
    · simpa only [binaryIndexedEquiv_symm_of_false, binaryIndexedEquiv_symm_of_true,
        rightProjection_inl, rightProjection_inr, one_mul] using neWord_head_ne_one w₂
    · simpa only [binaryIndexedEquiv_symm_of_false, binaryIndexedEquiv_symm_of_true,
        rightProjection_inl, rightProjection_inr, mul_one] using neWord_head_ne_one w₁
    · exact False.elim (hij rfl)

theorem cyclic_length_ge_three_of_rightProjection_eq_one {i j : Bool}
    (w : NeWord (Factor A B) i j) (hij : i ≠ j)
    (hp : rightProjection A B ((binaryIndexedEquiv A B).symm w.prod) = 1) :
    3 ≤ w.toList.length := by
  have hpos := neWord_length_pos w
  have hne₁ : w.toList.length ≠ 1 := fun h => hij (neWord_length_one w h).1
  have hne₂ : w.toList.length ≠ 2 := fun h =>
    rightProjection_ne_one_of_cyclic_length_two A B w hij h hp
  omega

end Projection

section CommutativeProjection

variable (A B : Type u) [Group A] [CommGroup B]

@[simp] theorem rightProjection_conjugate (a c : Monoid.Coprod A B) :
    rightProjection A B (a * c * a⁻¹) = rightProjection A B c := by
  simp [mul_assoc]

variable [DecidableEq A] [DecidableEq B]

/-- A cyclic core whose opposite cyclic projection vanishes has power
growth at least three, up to the fixed conjugator's additive error. -/
theorem three_mul_le_length_conjugate_cyclic_pow {i j : Bool}
    (w : NeWord (Factor A B) i j) (hij : i ≠ j) (a : Monoid.Coprod A B)
    (hp : rightProjection A B (a * (binaryIndexedEquiv A B).symm w.prod * a⁻¹) = 1)
    (n : ℕ) :
    3 * n ≤ length A B ((a * (binaryIndexedEquiv A B).symm w.prod * a⁻¹) ^ n) +
      2 * length A B a := by
  have hlen := cyclic_length_ge_three_of_rightProjection_eq_one A B w hij
    (by simpa only [rightProjection_conjugate] using hp)
  have hbound := (length_conjugate_cyclic_pow A B w hij a n).1
  nlinarith

/-- An element with trivial second projection and a slope-two power bound
must be conjugate into the first factor. The cyclic-word alternative would
have slope at least three, contradicting the bound at a concrete exponent. -/
theorem conjugate_inl_of_rightProjection_eq_one_of_power_bound (g : Monoid.Coprod A B)
    (hp : rightProjection A B g = 1) (C : ℕ)
    (hupper : ∀ n : ℕ, length A B (g ^ n) ≤ 2 * n + C) :
    ∃ (a : Monoid.Coprod A B) (x : A), g = a * Monoid.Coprod.inl x * a⁻¹ := by
  obtain ⟨a, c, hconj, hc⟩ := exists_cyclic_reduction A B g
  rcases hc with rfl | ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨i, j, w, hij, rfl⟩
  · exact ⟨a, 1, by simpa only [map_one] using hconj⟩
  · exact ⟨a, x, hconj⟩
  · have hy : y = 1 := by
      rw [hconj, rightProjection_conjugate, rightProjection_inr] at hp
      exact hp
    subst y
    exact ⟨a, 1, by simpa only [map_one] using hconj⟩
  · rw [hconj] at hp
    let n := C + 2 * length A B a + 1
    have hlow := three_mul_le_length_conjugate_cyclic_pow A B w hij a hp n
    have hupp := hupper n
    rw [hconj] at hupp
    dsimp [n] at hlow hupp
    omega

end CommutativeProjection

end ContinuousRectangleTilings.ReducedWords

namespace ContinuousRectangleTilings.BarFreeProduct

/-- Cyclic reduction for the bar cocycle's primary group. -/
theorem exists_cyclic_reduction {p q : ℕ} (g : BarFreeProduct p q) :
    ∃ a c : BarFreeProduct p q, g = a * c * a⁻¹ ∧
      ReducedWords.IsCyclicCore (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) c :=
  ReducedWords.exists_cyclic_reduction _ _ g

/-- The slope-two estimate and a vanishing vertical residue force the
horizontal-factor alternative, with no assumptions about a presentation. -/
theorem conjugate_horizontal_factor_of_power_bound {p q : ℕ} (g : BarFreeProduct p q)
    (hp : (residues g).2 = 1) (C : ℕ)
    (hupper : ∀ n : ℕ, syllableLength (g ^ n) ≤ 2 * n + C) :
    ∃ (a : BarFreeProduct p q) (x : Multiplicative (ZMod p)),
      g = a * Monoid.Coprod.inl x * a⁻¹ := by
  apply ReducedWords.conjugate_inl_of_rightProjection_eq_one_of_power_bound _ _ g _ C hupper
  rwa [ReducedWords.rightProjection_eq_snd_toProd]

/-- In particular, such an element has order dividing the horizontal bar length. -/
theorem horizontal_power_eq_one_of_power_bound {p q : ℕ} (g : BarFreeProduct p q)
    (hp : (residues g).2 = 1) (C : ℕ)
    (hupper : ∀ n : ℕ, syllableLength (g ^ n) ≤ 2 * n + C) : g ^ p = 1 := by
  obtain ⟨a, x, rfl⟩ := conjugate_horizontal_factor_of_power_bound g hp C hupper
  have hx : x ^ p = 1 := by
    change Multiplicative.ofAdd (x.toAdd) ^ p = 1
    rw [← ofAdd_nsmul]
    simp [nsmul_eq_mul]
  rw [conj_pow, ← map_pow, hx, map_one]
  simp

end ContinuousRectangleTilings.BarFreeProduct
