import Theorems.RectangleTilingsBarGroup
import Mathlib.GroupTheory.CoprodI
import Mathlib.Tactic

/-!
# Reduced-word lengths for the actual bar free product

The primary group remains `BarFreeProduct p q`, Mathlib's binary coproduct.
An explicit multiplicative equivalence transfers Mathlib's indexed-coproduct
normal form. In particular, the length below counts nonidentity syllables,
not generators in a presentation or unreduced expressions.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ReducedWords

open Monoid.CoprodI

universe u v

section IndexedLength

variable {ι : Type u} {M : ι → Type v} [∀ i, Monoid (M i)]
    [DecidableEq ι] [∀ i, DecidableEq (M i)]

/-- The number of syllables in Mathlib's unique reduced normal form. -/
def indexedLength (g : Monoid.CoprodI M) : ℕ :=
  (Word.equiv g).toList.length

@[simp] theorem word_equiv_prod (w : Word M) : Word.equiv w.prod = w :=
  Word.equiv.apply_symm_apply w

@[simp] theorem prod_word_equiv (g : Monoid.CoprodI M) : (Word.equiv g).prod = g :=
  Word.equiv.symm_apply_apply g

@[simp] theorem indexedLength_one : indexedLength (1 : Monoid.CoprodI M) = 0 := by
  change ((1 : Monoid.CoprodI M) • (Word.empty : Word M)).toList.length = 0
  simp

@[simp] theorem indexedLength_prod (w : Word M) : indexedLength w.prod = w.toList.length := by
  simp only [indexedLength, word_equiv_prod]

/-- Multiplication by one free-factor element adds at most one syllable. -/
theorem length_of_smul_le {i : ι} (a : M i) (w : Word M) :
    (Monoid.CoprodI.of a • w).toList.length ≤ w.toList.length + 1 := by
  let p := Word.equivPair i w
  have hp : Word.rcons p = w := Word.equivPair i |>.symm_apply_apply w
  have htail : p.tail.toList.length ≤ w.toList.length := by
    rw [← hp]
    unfold Word.rcons
    split_ifs <;> simp [Word.cons]
  have hnew : (Monoid.CoprodI.of a • w).toList.length ≤ p.tail.toList.length + 1 := by
    rw [Word.of_smul_def]
    unfold Word.rcons
    split_ifs <;> simp [Word.cons, p]
  omega

theorem length_prod_smul_le (a b : Word M) :
    (a.prod • b).toList.length ≤ a.toList.length + b.toList.length := by
  induction a using Word.consRecOn with
  | empty => simp
  | cons i a w hfirst hne ih =>
    rw [Word.prod_cons, mul_smul]
    have h := length_of_smul_le a (w.prod • b)
    simp only [Word.cons_toList, List.length_cons]
    omega

/-- The reduced-word syllable length satisfies the triangle inequality. -/
theorem indexedLength_mul (g h : Monoid.CoprodI M) :
    indexedLength (g * h) ≤ indexedLength g + indexedLength h := by
  have hbound := length_prod_smul_le (Word.equiv g) (Word.equiv h)
  rw [prod_word_equiv] at hbound
  change ((g * h) • (Word.empty : Word M)).toList.length ≤ _
  rw [mul_smul]
  exact hbound

/-- An arbitrary power in one factor still has at most one syllable. -/
theorem indexedLength_of_le {i : ι} (a : M i) :
    indexedLength (Monoid.CoprodI.of a) ≤ 1 := by
  simpa only [indexedLength, Word.equiv, Equiv.coe_fn_mk, Word.empty_toList,
    List.length_nil, zero_add] using length_of_smul_le a (Word.empty : Word M)

@[simp] theorem indexedLength_eq_zero_iff (g : Monoid.CoprodI M) :
    indexedLength g = 0 ↔ g = 1 := by
  constructor
  · intro h
    have hlist : (Word.equiv g).toList = [] := List.length_eq_zero_iff.mp h
    have hw : Word.equiv g = Word.empty := Word.ext hlist
    have hp := congrArg Word.prod hw
    simpa only [prod_word_equiv, Word.prod_empty] using hp
  · rintro rfl
    exact indexedLength_one

/-- Repeat a nonempty word with different first and last factor indices.
At every join the word is already reduced, so no cancellation is possible. -/
def cyclicRepeat {i j : ι} (w : NeWord M i j) (hij : i ≠ j) : ℕ → NeWord M i j
  | 0 => w
  | n + 1 => NeWord.append (cyclicRepeat w hij n) hij.symm w

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
@[simp] theorem cyclicRepeat_prod {i j : ι} (w : NeWord M i j) (hij : i ≠ j) (n : ℕ) :
    (cyclicRepeat w hij n).prod = w.prod ^ (n + 1) := by
  induction n with
  | zero => simp [cyclicRepeat]
  | succ n ih => simp [cyclicRepeat, ih, pow_succ]

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
@[simp] theorem cyclicRepeat_length {i j : ι} (w : NeWord M i j) (hij : i ≠ j) (n : ℕ) :
    (cyclicRepeat w hij n).toList.length = (n + 1) * w.toList.length := by
  induction n with
  | zero => simp [cyclicRepeat]
  | succ n ih => simp [cyclicRepeat, ih, Nat.add_mul]

@[simp] theorem indexedLength_neWord_prod {i j : ι} (w : NeWord M i j) :
    indexedLength w.prod = w.toList.length :=
  indexedLength_prod w.toWord

/-- Powers of a non-factor cyclically reduced word have exactly linear
syllable length. This is the power-growth identity used for the bar obstruction. -/
theorem indexedLength_cyclic_pow {i j : ι} (w : NeWord M i j) (hij : i ≠ j) (n : ℕ) :
    indexedLength (w.prod ^ n) = n * w.toList.length := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← cyclicRepeat_prod w hij n, indexedLength_neWord_prod, cyclicRepeat_length]

end IndexedLength

section IndexedGroup

variable {ι : Type u} {M : ι → Type v} [∀ i, Group (M i)]
    [DecidableEq ι] [∀ i, DecidableEq (M i)]

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem neWord_inv_length {i j : ι} (w : NeWord M i j) :
    w.inv.toList.length = w.toList.length := by
  induction w with
  | singleton => simp [NeWord.inv]
  | append w₁ hne w₂ ih₁ ih₂ => simp [NeWord.inv, ih₁, ih₂, Nat.add_comm]

@[simp] theorem indexedLength_inv (g : Monoid.CoprodI M) :
    indexedLength g⁻¹ = indexedLength g := by
  by_cases hg : g = 1
  · simp [hg]
  · have hw : Word.equiv g ≠ Word.empty := by
      intro heq
      have h := congrArg Word.prod heq
      simp only [prod_word_equiv, Word.prod_empty] at h
      exact hg h
    obtain ⟨i, j, w, hw⟩ := NeWord.of_word (Word.equiv g) hw
    have hprod : w.prod = g := by
      change w.toWord.prod = g
      rw [hw, prod_word_equiv]
    rw [← hprod, ← NeWord.inv_prod, indexedLength_neWord_prod, indexedLength_neWord_prod,
      neWord_inv_length]

theorem indexedLength_conjugate_le (a g : Monoid.CoprodI M) :
    indexedLength (a * g * a⁻¹) ≤ indexedLength g + 2 * indexedLength a := by
  have h₁ := indexedLength_mul a g
  have h₂ := indexedLength_mul (a * g) a⁻¹
  rw [indexedLength_inv] at h₂
  omega

theorem indexedLength_le_conjugate (a g : Monoid.CoprodI M) :
    indexedLength g ≤ indexedLength (a * g * a⁻¹) + 2 * indexedLength a := by
  have h := indexedLength_conjugate_le a⁻¹ (a * g * a⁻¹)
  rw [inv_inv, indexedLength_inv] at h
  have heq : a⁻¹ * (a * g * a⁻¹) * a = g := by group
  rwa [heq] at h

end IndexedGroup

section BinaryEquivalence

variable (A B : Type u) [Group A] [Group B]

/-- Two factors indexed by booleans, compatible with Mathlib's normal form. -/
def Factor : Bool → Type u
  | false => A
  | true => B

instance factorGroup : ∀ i, Group (Factor A B i)
  | false => inferInstanceAs (Group A)
  | true => inferInstanceAs (Group B)

instance factorDecidableEq [DecidableEq A] [DecidableEq B] : ∀ i, DecidableEq (Factor A B i)
  | false => inferInstanceAs (DecidableEq A)
  | true => inferInstanceAs (DecidableEq B)

def binaryToIndexed : Monoid.Coprod A B →* Monoid.CoprodI (Factor A B) :=
  Monoid.Coprod.lift (Monoid.CoprodI.of (M := Factor A B) (i := false))
    (Monoid.CoprodI.of (M := Factor A B) (i := true))

def indexedToBinary : Monoid.CoprodI (Factor A B) →* Monoid.Coprod A B :=
  Monoid.CoprodI.lift (fun i => match i with
    | false => Monoid.Coprod.inl
    | true => Monoid.Coprod.inr)

/-- The actual binary free product and the indexed normal-form presentation
are multiplicatively equivalent, with both canonical factors preserved. -/
def binaryIndexedEquiv : Monoid.Coprod A B ≃* Monoid.CoprodI (Factor A B) where
  toFun := binaryToIndexed A B
  invFun := indexedToBinary A B
  left_inv g := by
    have h : (indexedToBinary A B).comp (binaryToIndexed A B) = MonoidHom.id _ := by
      apply Monoid.Coprod.hom_ext
      · ext a
        change indexedToBinary A B (binaryToIndexed A B (Monoid.Coprod.inl a)) = _
        rw [binaryToIndexed, Monoid.Coprod.lift_apply_inl]
        exact Monoid.CoprodI.lift_of (M := Factor A B) (i := false) _ a
      · ext b
        change indexedToBinary A B (binaryToIndexed A B (Monoid.Coprod.inr b)) = _
        rw [binaryToIndexed, Monoid.Coprod.lift_apply_inr]
        exact Monoid.CoprodI.lift_of (M := Factor A B) (i := true) _ b
    exact DFunLike.congr_fun h g
  right_inv g := by
    have h : (binaryToIndexed A B).comp (indexedToBinary A B) = MonoidHom.id _ := by
      apply Monoid.CoprodI.ext_hom
      intro i
      cases i with
      | false =>
        ext a
        change binaryToIndexed A B (indexedToBinary A B (Monoid.CoprodI.of a)) = _
        rw [indexedToBinary, Monoid.CoprodI.lift_of (i := false)]
        exact Monoid.Coprod.lift_apply_inl _ _ a
      | true =>
        ext b
        change binaryToIndexed A B (indexedToBinary A B (Monoid.CoprodI.of b)) = _
        rw [indexedToBinary, Monoid.CoprodI.lift_of (i := true)]
        exact Monoid.Coprod.lift_apply_inr _ _ b
    exact DFunLike.congr_fun h g
  map_mul' := (binaryToIndexed A B).map_mul

variable [DecidableEq A] [DecidableEq B]

def normalFormEquiv : Monoid.Coprod A B ≃ Word (Factor A B) :=
  (binaryIndexedEquiv A B).toEquiv.trans Word.equiv

def length (g : Monoid.Coprod A B) : ℕ :=
  indexedLength (binaryIndexedEquiv A B g)

@[simp] theorem length_one : length A B (1 : Monoid.Coprod A B) = 0 := by
  simp [length]

theorem length_mul (g h : Monoid.Coprod A B) : length A B (g * h) ≤ length A B g + length A B h := by
  simpa only [length, map_mul] using indexedLength_mul (binaryIndexedEquiv A B g) (binaryIndexedEquiv A B h)

theorem length_inl_le (a : A) : length A B (Monoid.Coprod.inl a) ≤ 1 := by
  change indexedLength (binaryToIndexed A B (Monoid.Coprod.inl a)) ≤ 1
  rw [binaryToIndexed, Monoid.Coprod.lift_apply_inl]
  exact indexedLength_of_le (M := Factor A B) (i := false) a

theorem length_inr_le (b : B) : length A B (Monoid.Coprod.inr b) ≤ 1 := by
  change indexedLength (binaryToIndexed A B (Monoid.Coprod.inr b)) ≤ 1
  rw [binaryToIndexed, Monoid.Coprod.lift_apply_inr]
  exact indexedLength_of_le (M := Factor A B) (i := true) b

@[simp] theorem length_eq_zero_iff (g : Monoid.Coprod A B) : length A B g = 0 ↔ g = 1 := by
  rw [length, indexedLength_eq_zero_iff]
  exact (binaryIndexedEquiv A B).map_eq_one_iff

theorem length_pow_le (g : Monoid.Coprod A B) (n : ℕ) :
    length A B (g ^ n) ≤ n * length A B g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h := length_mul A B (g ^ n) g
    rw [Nat.succ_mul]
    omega

@[simp] theorem length_inv (g : Monoid.Coprod A B) : length A B g⁻¹ = length A B g := by
  simp [length]

theorem length_le_conjugate (a g : Monoid.Coprod A B) :
    length A B g ≤ length A B (a * g * a⁻¹) + 2 * length A B a := by
  simpa only [length, map_mul, map_inv] using
    indexedLength_le_conjugate (binaryIndexedEquiv A B a) (binaryIndexedEquiv A B g)

theorem length_conjugate_le (a g : Monoid.Coprod A B) :
    length A B (a * g * a⁻¹) ≤ length A B g + 2 * length A B a := by
  simpa only [length, map_mul, map_inv] using
    indexedLength_conjugate_le (binaryIndexedEquiv A B a) (binaryIndexedEquiv A B g)

theorem length_cyclic_pow {i j : Bool} (w : NeWord (Factor A B) i j) (hij : i ≠ j) (n : ℕ) :
    length A B ((binaryIndexedEquiv A B).symm w.prod ^ n) = n * w.toList.length := by
  simpa only [length, map_pow, MulEquiv.apply_symm_apply] using indexedLength_cyclic_pow w hij n

/-- A fixed conjugator changes the power-growth formula by a uniform additive bound. -/
theorem length_conjugate_cyclic_pow {i j : Bool} (w : NeWord (Factor A B) i j)
    (hij : i ≠ j) (a : Monoid.Coprod A B) (n : ℕ) :
    n * w.toList.length ≤
      length A B ((a * (binaryIndexedEquiv A B).symm w.prod * a⁻¹) ^ n) +
        2 * length A B a ∧
    length A B ((a * (binaryIndexedEquiv A B).symm w.prod * a⁻¹) ^ n) ≤
      n * w.toList.length + 2 * length A B a := by
  rw [conj_pow]
  constructor
  · simpa only [length_cyclic_pow A B w hij n] using
      length_le_conjugate A B a ((binaryIndexedEquiv A B).symm w.prod ^ n)
  · simpa only [length_cyclic_pow A B w hij n] using
      length_conjugate_le A B a ((binaryIndexedEquiv A B).symm w.prod ^ n)

end BinaryEquivalence
end ContinuousRectangleTilings.ReducedWords

namespace ContinuousRectangleTilings.BarFreeProduct

/-- Syllable length on the primary group already used by the bar cocycle. -/
def syllableLength {p q : ℕ} (g : BarFreeProduct p q) : ℕ :=
  ReducedWords.length (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) g

@[simp] theorem syllableLength_one {p q : ℕ} :
    syllableLength (1 : BarFreeProduct p q) = 0 := ReducedWords.length_one _ _

@[simp] theorem syllableLength_eq_zero_iff {p q : ℕ} (g : BarFreeProduct p q) :
    syllableLength g = 0 ↔ g = 1 := ReducedWords.length_eq_zero_iff _ _ g

theorem syllableLength_mul {p q : ℕ} (g h : BarFreeProduct p q) :
    syllableLength (g * h) ≤ syllableLength g + syllableLength h :=
  ReducedWords.length_mul _ _ g h

@[simp] theorem syllableLength_inv {p q : ℕ} (g : BarFreeProduct p q) :
    syllableLength g⁻¹ = syllableLength g := ReducedWords.length_inv _ _ g

theorem syllableLength_conjugate_le {p q : ℕ} (a g : BarFreeProduct p q) :
    syllableLength (a * g * a⁻¹) ≤ syllableLength g + 2 * syllableLength a :=
  ReducedWords.length_conjugate_le _ _ a g

theorem syllableLength_le_conjugate {p q : ℕ} (a g : BarFreeProduct p q) :
    syllableLength g ≤ syllableLength (a * g * a⁻¹) + 2 * syllableLength a :=
  ReducedWords.length_le_conjugate _ _ a g

theorem syllableLength_horizontal_pow_le {p q : ℕ} (n : ℕ) :
    syllableLength ((horizontalGenerator : BarFreeProduct p q) ^ n) ≤ 1 := by
  change ReducedWords.length _ _ ((Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod p))) ^ n) ≤ 1
  rw [← map_pow]
  exact ReducedWords.length_inl_le _ _ _

theorem syllableLength_vertical_pow_le {p q : ℕ} (n : ℕ) :
    syllableLength ((verticalGenerator : BarFreeProduct p q) ^ n) ≤ 1 := by
  change ReducedWords.length _ _ ((Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod q))) ^ n) ≤ 1
  rw [← map_pow]
  exact ReducedWords.length_inr_le _ _ _

end ContinuousRectangleTilings.BarFreeProduct
