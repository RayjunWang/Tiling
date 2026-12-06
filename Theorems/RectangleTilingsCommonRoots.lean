import Theorems.RectangleTilingsCyclicReduction
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.GroupTheory.OrderOfElement

/-!
# Repeated reduced words and common roots

This module keeps the primary group as Mathlib's coproduct and records the
word-level data needed to compare conjugate nonzero powers.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings.CommonRoots

open Monoid.CoprodI

universe u v

/-- Repetition as a list, with the free-monoid multiplication exposed. -/
def wordPower {α : Type u} (w : List α) (n : ℕ) : List α :=
  FreeMonoid.toList (FreeMonoid.ofList w ^ n)

@[simp] theorem wordPower_zero {α : Type u} (w : List α) : wordPower w 0 = [] := rfl

@[simp] theorem wordPower_one {α : Type u} (w : List α) : wordPower w 1 = w := by
  simp [wordPower]

theorem wordPower_succ {α : Type u} (w : List α) (n : ℕ) :
    wordPower w (n + 1) = w ++ wordPower w n := by
  simp only [wordPower, pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_ofList]

theorem wordPower_succ' {α : Type u} (w : List α) (n : ℕ) :
    wordPower w (n + 1) = wordPower w n ++ w := by
  simp only [wordPower, pow_succ, FreeMonoid.toList_mul, FreeMonoid.toList_ofList]

theorem wordPower_add {α : Type u} (w : List α) (m n : ℕ) :
    wordPower w (m + n) = wordPower w m ++ wordPower w n := by
  simp only [wordPower, pow_add, FreeMonoid.toList_mul]

theorem wordPower_mul {α : Type u} (w : List α) (m n : ℕ) :
    wordPower w (m * n) = wordPower (wordPower w m) n := by
  simp only [wordPower, FreeMonoid.ofList_toList, pow_mul]

@[simp] theorem wordPower_length {α : Type u} (w : List α) (n : ℕ) :
    (wordPower w n).length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [wordPower_succ', ih, Nat.succ_mul]

theorem wordPower_prefix {α : Type u} (w : List α) (n : ℕ) :
    wordPower w n <+: wordPower w (n + 1) := by
  rw [wordPower_succ']
  exact List.prefix_append _ _

theorem word_prefix_wordPower {α : Type u} (w : List α) {n : ℕ} (hn : 0 < n) :
    w <+: wordPower w n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [wordPower_succ]
  exact List.prefix_append _ _

theorem wordPower_getElem? {α : Type u} (w : List α) (n i : ℕ)
    (hi : i < (wordPower w n).length) :
    (wordPower w n)[i]? = w[i % w.length]? := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [wordPower_succ]
    by_cases hsmall : i < w.length
    · rw [List.getElem?_append_left hsmall, Nat.mod_eq_of_lt hsmall]
    · have hlarge : w.length ≤ i := Nat.le_of_not_lt hsmall
      rw [List.getElem?_append_right hlarge]
      rw [ih (i - w.length) (by
        simp only [wordPower_length, Nat.add_mul, Nat.one_mul] at hi ⊢
        omega)]
      rw [← Nat.mod_eq_sub_mod hlarge]

/-- Every repeated list has the length of one copy as a period. -/
theorem wordPower_hasPeriod {α : Type u} (w : List α) (n : ℕ) :
    List.HasPeriod (wordPower w n) w.length := by
  cases n with
  | zero => simp
  | succ n =>
    have ht : (wordPower w (n + 1)).take w.length = w := by
      rw [wordPower_succ]
      simp
    change wordPower w (n + 1) <+:
      (wordPower w (n + 1)).take w.length ++ wordPower w (n + 1)
    rw [ht, ← wordPower_succ]
    exact wordPower_prefix w (n + 1)

/-- A word whose period divides its length is an exact power of its prefix. -/
theorem word_eq_wordPower_take_of_period_dvd {α : Type u} (w : List α) (p : ℕ)
    (hperiod : List.HasPeriod w p) (hdvd : p ∣ w.length) :
    w = wordPower (w.take p) (w.length / p) := by
  by_cases hw : w = []
  · subst w
    simp
  have hlenpos : 0 < w.length := Nat.pos_of_ne_zero (fun h => hw (List.length_eq_zero_iff.mp h))
  have hp : 0 < p := by
    by_contra h
    have hz : p = 0 := by omega
    rw [hz, zero_dvd_iff] at hdvd
    omega
  have hple : p ≤ w.length := Nat.le_of_dvd hlenpos hdvd
  have htake : (w.take p).length = p := by simp only [List.length_take, Nat.min_eq_left hple]
  have hpowlen : (wordPower (w.take p) (w.length / p)).length = w.length := by
    rw [wordPower_length, htake, Nat.div_mul_cancel hdvd]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < w.length
  · have hipow : i < (wordPower (w.take p) (w.length / p)).length := by rwa [hpowlen]
    rw [wordPower_getElem? _ _ _ hipow, htake,
      List.getElem?_take_of_lt (Nat.mod_lt i hp)]
    exact (hperiod.getElem?_mod p i w hi).symm
  · have hipow : (wordPower (w.take p) (w.length / p)).length ≤ i := by omega
    simp only [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hi),
      List.getElem?_eq_none_iff.mpr hipow]

/-- Equal nonzero powers of nonempty words have an actual common word root.
The chosen root has the gcd of the two word lengths. -/
theorem common_word_root_of_power_eq {α : Type u} (u v : List α)
    (hu : u ≠ []) (hv : v ≠ []) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (heq : wordPower u a = wordPower v b) :
    ∃ w : List α, w.length = u.length.gcd v.length ∧
      u = wordPower w (u.length / (u.length.gcd v.length)) ∧
      v = wordPower w (v.length / (u.length.gcd v.length)) := by
  let W := wordPower u (2 * a)
  have hdouble : W = wordPower v (2 * b) := by
    simp only [W, two_mul, wordPower_add, heq]
  have hlen : a * u.length = b * v.length := by
    simpa only [wordPower_length] using congrArg List.length heq
  have huW : u.length ≤ a * u.length := Nat.le_mul_of_pos_left _ ha
  have hvW : v.length ≤ b * v.length := Nat.le_mul_of_pos_left _ hb
  have hlong : u.length + v.length - u.length.gcd v.length ≤ W.length := by
    simp only [W, wordPower_length]
    exact le_trans (Nat.sub_le _ _) (by nlinarith)
  have hperu : List.HasPeriod W u.length := wordPower_hasPeriod u (2 * a)
  have hperv : List.HasPeriod W v.length := by rw [hdouble]; exact wordPower_hasPeriod v (2 * b)
  have hper := hperu.gcd hperv hlong
  have hup : u <+: W := word_prefix_wordPower u (by omega)
  have hvp : v <+: W := by rw [hdouble]; exact word_prefix_wordPower v (by omega)
  have hpu : List.HasPeriod u (u.length.gcd v.length) := hper.infix hup.isInfix
  have hpv : List.HasPeriod v (u.length.gcd v.length) := hper.infix hvp.isInfix
  have hulen : 0 < u.length := Nat.pos_of_ne_zero (fun h => hu (List.length_eq_zero_iff.mp h))
  have hgu : u.length.gcd v.length ≤ u.length := Nat.gcd_le_left _ hulen
  have hgv : u.length.gcd v.length ≤ v.length := Nat.le_of_dvd
    (Nat.pos_of_ne_zero (fun h => hv (List.length_eq_zero_iff.mp h))) (Nat.gcd_dvd_right _ _)
  have hroot : u.take (u.length.gcd v.length) = v.take (u.length.gcd v.length) := by
    obtain ⟨s, hs⟩ := hup
    obtain ⟨t, ht⟩ := hvp
    have h₁ := congrArg (List.take (u.length.gcd v.length)) hs
    have h₂ := congrArg (List.take (u.length.gcd v.length)) ht
    rw [List.take_append_of_le_length hgu] at h₁
    rw [List.take_append_of_le_length hgv] at h₂
    exact h₁.trans h₂.symm
  refine ⟨u.take (u.length.gcd v.length), ?_,
    word_eq_wordPower_take_of_period_dvd u _ hpu (Nat.gcd_dvd_left _ _), ?_⟩
  · simp only [List.length_take, Nat.min_eq_left hgu]
  · rw [hroot]
    exact word_eq_wordPower_take_of_period_dvd v _ hpv (Nat.gcd_dvd_right _ _)

/-- Coprime power exponents determine the exponents of a common word root. -/
theorem common_word_root_of_coprime_power_eq {α : Type u} (u v : List α)
    (hu : u ≠ []) (hv : v ≠ []) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hc : Nat.Coprime m n) (heq : wordPower u m = wordPower v n) :
    ∃ w : List α, u = wordPower w n ∧ v = wordPower w m := by
  have hlen : m * u.length = n * v.length := by
    simpa only [wordPower_length] using congrArg List.length heq
  have hndiv : n ∣ u.length := hc.symm.dvd_of_dvd_mul_left (by
    rw [hlen]
    exact ⟨v.length, rfl⟩)
  obtain ⟨t, ht⟩ := hndiv
  have hvt : v.length = m * t := by
    apply Nat.eq_of_mul_eq_mul_left hn
    calc
      n * v.length = m * u.length := hlen.symm
      _ = n * (m * t) := by rw [ht]; ac_rfl
  have htpos : 0 < t := by
    have hulen : 0 < u.length := Nat.pos_of_ne_zero (fun h => hu (List.length_eq_zero_iff.mp h))
    rw [ht] at hulen
    nlinarith
  have hgt : u.length.gcd v.length = t := by
    rw [ht, hvt, Nat.gcd_mul_right, hc.symm.gcd_eq_one, one_mul]
  obtain ⟨w, hwlen, hwu, hwv⟩ := common_word_root_of_power_eq u v hu hv m n hm hn heq
  rw [hgt] at hwu hwv
  refine ⟨w, ?_, ?_⟩
  · simpa only [ht, Nat.mul_div_left _ htpos] using hwu
  · simpa only [hvt, Nat.mul_div_left _ htpos] using hwv

@[simp] theorem wordPower_nil {α : Type u} (n : ℕ) : wordPower ([] : List α) n = [] := by
  apply List.length_eq_zero_iff.mp
  simp

theorem wordPower_cons_append {α : Type u} (a : α) (l : List α) (n : ℕ) :
    wordPower (a :: l) n ++ [a] = a :: wordPower (l ++ [a]) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [wordPower_succ, List.cons_append, List.append_assoc, ih, List.nil_append]

/-- Rotation commutes with repetition, even when the rotation exceeds one copy. -/
theorem wordPower_rotate_one {α : Type u} (w : List α) (n : ℕ) :
    (wordPower w n).rotate 1 = wordPower (w.rotate 1) n := by
  cases w with
  | nil => simp
  | cons a l =>
    cases n with
    | zero => simp
    | succ n =>
      rw [wordPower_succ, List.cons_append, List.rotate_cons_succ, List.rotate_zero,
        List.rotate_cons_succ, List.rotate_zero]
      rw [List.append_assoc, wordPower_cons_append]
      simp only [wordPower_succ, List.append_assoc, List.cons_append, List.nil_append]

theorem wordPower_rotate {α : Type u} (w : List α) (n k : ℕ) :
    (wordPower w n).rotate k = wordPower (w.rotate k) n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 = k + 1 by rfl, ← List.rotate_rotate, ih, wordPower_rotate_one,
      List.rotate_rotate]

/-- Taking equal positive powers is injective on lists. -/
theorem wordPower_injective {α : Type u} (u v : List α) (n : ℕ) (hn : 0 < n)
    (heq : wordPower u n = wordPower v n) : u = v := by
  have hlen : u.length = v.length := Nat.eq_of_mul_eq_mul_left hn (by
    simpa only [wordPower_length] using congrArg List.length heq)
  have ht (w : List α) : (wordPower w n).take w.length = w := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [wordPower_succ]
    simp
  have h := congrArg (List.take u.length) heq
  rw [ht u, hlen, ht v] at h
  exact h

/-- A common repetition factor can be cancelled before taking roots. -/
theorem common_word_root_of_scaled_coprime_power_eq {α : Type u} (u v : List α)
    (hu : u ≠ []) (hv : v ≠ []) (m n r : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hr : 0 < r) (hc : Nat.Coprime m n)
    (heq : wordPower u (r * m) = wordPower v (r * n)) :
    ∃ w : List α, u = wordPower w n ∧ v = wordPower w m := by
  apply common_word_root_of_coprime_power_eq u v hu hv m n hm hn hc
  apply wordPower_injective _ _ r hr
  simpa only [← wordPower_mul, Nat.mul_comm m r, Nat.mul_comm n r] using heq

/-- Rotated equal powers have common word roots after rotating one base word. -/
theorem common_word_root_of_rotated_scaled_coprime_powers {α : Type u} (u v : List α)
    (hu : u ≠ []) (hv : v ≠ []) (m n r : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hr : 0 < r) (hc : Nat.Coprime m n)
    (heq : wordPower u (r * m) ~r wordPower v (r * n)) :
    ∃ (k : ℕ) (w : List α), u.rotate k = wordPower w n ∧ v = wordPower w m := by
  obtain ⟨k, hk⟩ := heq
  rw [wordPower_rotate] at hk
  obtain ⟨w, hwu, hwv⟩ := common_word_root_of_scaled_coprime_power_eq
    (u.rotate k) v (fun h => hu (List.rotate_eq_nil_iff.mp h)) hv m n r hm hn hr hc hk
  exact ⟨k, w, hwu, hwv⟩

/-- Rotating a list of group elements conjugates its product. -/
theorem isConj_prod_of_isRotated {G : Type u} [Group G] (l₁ l₂ : List G)
    (h : l₁ ~r l₂) : IsConj l₁.prod l₂.prod := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.prod_append]
  have hsplit : (l₁.take (n % l₁.length)).prod * (l₁.drop (n % l₁.length)).prod = l₁.prod := by
    rw [← List.prod_append, List.take_append_drop]
  apply isConj_iff.mpr
  refine ⟨(l₁.take (n % l₁.length)).prod⁻¹, ?_⟩
  rw [← hsplit]
  group

section Indexed

variable {ι : Type u} {M : ι → Type v} [∀ i, Group (M i)]
    [DecidableEq ι] [∀ i, DecidableEq (M i)]

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem neWord_uncons {i j : ι} (w : NeWord M i j) :
    (i = j ∧ ∃ a : M i, a ≠ 1 ∧ w.toList = [⟨i, a⟩] ∧ w.prod = Monoid.CoprodI.of a) ∨
    ∃ (k : ι) (a : M i), a ≠ 1 ∧ ∃ tail : NeWord M k j,
      i ≠ k ∧ w.toList = ⟨i, a⟩ :: tail.toList ∧
        w.prod = Monoid.CoprodI.of a * tail.prod := by
  induction w with
  | singleton a ha => exact Or.inl ⟨rfl, a, ha, rfl, NeWord.prod_singleton a ha⟩
  | @append i j k l w₁ hne w₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨rfl, a, ha, hlist, hprod⟩ | ⟨t, a, ha, tail, hit, hlist, hprod⟩
    · exact Or.inr ⟨k, a, ha, w₂, hne, by simp only [NeWord.toList, hlist, List.singleton_append],
        by rw [NeWord.append_prod, hprod]⟩
    · refine Or.inr ⟨t, a, ha, NeWord.append tail hne w₂, hit, ?_, ?_⟩
      · simp only [NeWord.toList, hlist, List.cons_append]
      · simp only [NeWord.append_prod, hprod, mul_assoc]

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem neWord_unsnoc {i j : ι} (w : NeWord M i j) :
    (i = j ∧ ∃ a : M j, a ≠ 1 ∧ w.toList = [⟨j, a⟩] ∧ w.prod = Monoid.CoprodI.of a) ∨
    ∃ (k : ι) (a : M j), a ≠ 1 ∧ ∃ init : NeWord M i k,
      k ≠ j ∧ w.toList = init.toList ++ [⟨j, a⟩] ∧
        w.prod = init.prod * Monoid.CoprodI.of a := by
  induction w with
  | singleton a ha => exact Or.inl ⟨rfl, a, ha, rfl, NeWord.prod_singleton a ha⟩
  | @append i j k l w₁ hne w₂ ih₁ ih₂ =>
    rcases ih₂ with ⟨rfl, a, ha, hlist, hprod⟩ | ⟨t, a, ha, init, htl, hlist, hprod⟩
    · exact Or.inr ⟨j, a, ha, w₁, hne, by simp only [NeWord.toList, hlist],
        by rw [NeWord.append_prod, hprod]⟩
    · refine Or.inr ⟨t, a, ha, NeWord.append w₁ hne init, htl, ?_, ?_⟩
      · simp only [NeWord.toList, hlist, List.append_assoc]
      · simp only [NeWord.append_prod, hprod, mul_assoc]

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem neWord_inv_toList {i j : ι} (w : NeWord M i j) :
    w.inv.toList = w.toList.reverse.map (fun a : Σ i, M i => ⟨a.1, a.2⁻¹⟩) := by
  induction w with
  | singleton a ha => rfl
  | append w₁ hne w₂ ih₁ ih₂ =>
    simp only [NeWord.inv, NeWord.toList, List.reverse_append, List.map_append, ih₁, ih₂]

theorem neWord_indices_eq_of_prod_eq {i j k l : ι} (w : NeWord M i j) (v : NeWord M k l)
    (h : w.prod = v.prod) : i = k ∧ j = l := by
  have hw := congrArg (fun g => (Word.equiv g).toList) h
  change (Word.equiv w.toWord.prod).toList = (Word.equiv v.toWord.prod).toList at hw
  simp only [ReducedWords.word_equiv_prod] at hw
  change w.toList = v.toList at hw
  constructor
  · simpa only [NeWord.toList_head?, Option.map_some, Option.some.injEq] using
      congrArg (fun l : List (Σ i, M i) => l.head?.map Sigma.fst) hw
  · simpa only [NeWord.toList_getLast?, Option.map_some, Option.some.injEq] using
      congrArg (fun l : List (Σ i, M i) => l.getLast?.map Sigma.fst) hw

theorem neWord_toList_eq_of_prod_eq {i j k l : ι} (w : NeWord M i j) (v : NeWord M k l)
    (h : w.prod = v.prod) : w.toList = v.toList := by
  have hw := congrArg (fun g => (Word.equiv g).toList) h
  change (Word.equiv w.toWord.prod).toList = (Word.equiv v.toWord.prod).toList at hw
  simpa only [ReducedWords.word_equiv_prod] using hw

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem neWord_inv_inv_toList {i j : ι} (w : NeWord M i j) : w.inv.inv.toList = w.toList := by
  induction w with
  | singleton a ha => simp only [NeWord.inv, NeWord.toList, inv_inv]
  | append w₁ hne w₂ ih₁ ih₂ => simp only [NeWord.inv, NeWord.toList, ih₁, ih₂]

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem factor_conjugate_first {i j : ι} (w : NeWord M i j) (hij : i ≠ j)
    (x : M i) (hx : x ≠ 1) :
    (∃ (k : ι) (v : NeWord M k i), k ≠ i ∧
      Monoid.CoprodI.of x * w.prod * (Monoid.CoprodI.of x)⁻¹ = v.prod ∧ w.toList ~r v.toList) ∨
    ∃ v : NeWord M i i, Monoid.CoprodI.of x * w.prod * (Monoid.CoprodI.of x)⁻¹ = v.prod := by
  rcases neWord_uncons w with ⟨h, _⟩ | ⟨k, b, hb, tail, hik, hlist, hprod⟩
  · exact False.elim (hij h)
  · by_cases hxb : x * b = 1
    · have hof : Monoid.CoprodI.of x * Monoid.CoprodI.of b = 1 := by
        rw [← map_mul, hxb, map_one]
      have hxi : Monoid.CoprodI.of x = (Monoid.CoprodI.of b)⁻¹ := by
        apply mul_right_cancel (b := Monoid.CoprodI.of b)
        simpa only [inv_mul_cancel] using hof
      refine Or.inl ⟨k, NeWord.append tail hij.symm (NeWord.singleton b hb), hik.symm, ?_, ?_⟩
      · rw [hprod, NeWord.append_prod, NeWord.prod_singleton, hxi]
        group
      · simp only [hlist, NeWord.toList]
        exact List.IsRotated.cons_append_singleton
    · refine Or.inr ⟨NeWord.append
        (NeWord.append (NeWord.singleton (x * b) hxb) hik tail) hij.symm
        (NeWord.singleton x⁻¹ (inv_ne_one.mpr hx)), ?_⟩
      rw [hprod]
      simp only [NeWord.append_prod, NeWord.prod_singleton, map_mul, map_inv]
      group

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
/-- Conjugating a cyclic word by one nonidentity factor either rotates it,
or gives a reduced word with both endpoint factors equal to that factor. -/
theorem factor_conjugate_cyclic {i j k : ι} (w : NeWord M i j) (hij : i ≠ j)
    (x : M k) (hx : x ≠ 1) :
    (∃ (s t : ι) (v : NeWord M s t), s ≠ t ∧
      Monoid.CoprodI.of x * w.prod * (Monoid.CoprodI.of x)⁻¹ = v.prod ∧ w.toList ~r v.toList) ∨
    ∃ v : NeWord M k k, Monoid.CoprodI.of x * w.prod * (Monoid.CoprodI.of x)⁻¹ = v.prod := by
  by_cases hki : k = i
  · subst k
    rcases factor_conjugate_first w hij x hx with ⟨s, v, hsi, hprod, hrot⟩ | hsame
    · exact Or.inl ⟨s, i, v, hsi, hprod, hrot⟩
    · exact Or.inr hsame
  · by_cases hkj : k = j
    · subst k
      rcases factor_conjugate_first w.inv hij.symm x hx with ⟨s, v, hsj, hprod, hrot⟩ | ⟨v, hprod⟩
      · refine Or.inl ⟨j, s, v.inv, hsj.symm, ?_, ?_⟩
        · simpa only [mul_inv_rev, inv_inv, NeWord.inv_prod, mul_assoc] using congrArg Inv.inv hprod
        · simpa only [← neWord_inv_toList, neWord_inv_inv_toList] using
            (hrot.reverse.map (fun a : Σ i, M i => (⟨a.1, a.2⁻¹⟩ : Σ i, M i)))
      · refine Or.inr ⟨v.inv, ?_⟩
        simpa only [mul_inv_rev, inv_inv, NeWord.inv_prod, mul_assoc] using congrArg Inv.inv hprod
    · refine Or.inr ⟨NeWord.append
        (NeWord.append (NeWord.singleton x hx) hki w) (Ne.symm hkj)
        (NeWord.singleton x⁻¹ (inv_ne_one.mpr hx)), ?_⟩
      simp only [NeWord.append_prod, NeWord.prod_singleton, map_inv]

/-- The conjugacy theorem for non-factor cyclically reduced free-product words:
conjugate products have syllable lists differing by a cyclic rotation. -/
theorem cyclic_isRotated_of_conjugate {i j k l : ι}
    (u : NeWord M i j) (v : NeWord M k l) (hij : i ≠ j) (hkl : k ≠ l)
    (a : Monoid.CoprodI M) (hconj : u.prod = a * v.prod * a⁻¹) :
    u.toList ~r v.toList := by
  suffices ∀ n : ℕ, ∀ a : Monoid.CoprodI M, ReducedWords.indexedLength a = n →
      ∀ {i j k l : ι} (u : NeWord M i j) (v : NeWord M k l), i ≠ j → k ≠ l →
        u.prod = a * v.prod * a⁻¹ → u.toList ~r v.toList from
    this _ a rfl u v hij hkl hconj
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a han i j k l u v hij hkl hconj
    by_cases ha : a = 1
    · have huv : u.prod = v.prod := by simpa only [ha, inv_one, one_mul, mul_one] using hconj
      rw [neWord_toList_eq_of_prod_eq u v huv]
    · have hne : Word.equiv a ≠ Word.empty := by
        intro heq
        have hp := congrArg Word.prod heq
        simp only [ReducedWords.prod_word_equiv, Word.prod_empty] at hp
        exact ha hp
      obtain ⟨s, t, z, hz⟩ := NeWord.of_word (Word.equiv a) hne
      have haz : a = z.prod := by
        have hp := congrArg Word.prod hz
        simpa only [ReducedWords.prod_word_equiv] using hp.symm
      rcases neWord_unsnoc z with ⟨hst, x, hx, hlist, hprod⟩ |
          ⟨r, x, hx, init, hrt, hlist, hprod⟩
      · have hax : a = Monoid.CoprodI.of x := haz.trans hprod
        rw [hax] at hconj
        rcases factor_conjugate_cyclic v hkl x hx with
          ⟨s', t', v', hst', hinner, hrot⟩ | ⟨v', hinner⟩
        · rw [neWord_toList_eq_of_prod_eq u v' (hconj.trans hinner)]
          exact hrot.symm
        · obtain ⟨hi, hj⟩ := neWord_indices_eq_of_prod_eq u v' (hconj.trans hinner)
          exact False.elim (hij (hi.trans hj.symm))
      · have hax : a = init.prod * Monoid.CoprodI.of x := haz.trans hprod
        have hshort : ReducedWords.indexedLength init.prod < n := by
          rw [← han, haz, ReducedWords.indexedLength_neWord_prod,
            ReducedWords.indexedLength_neWord_prod, hlist, List.length_append, List.length_singleton]
          omega
        have houter : u.prod = init.prod *
            (Monoid.CoprodI.of x * v.prod * (Monoid.CoprodI.of x)⁻¹) * init.prod⁻¹ := by
          rw [hconj, hax]
          group
        rcases factor_conjugate_cyclic v hkl x hx with
          ⟨s', t', v', hst', hinner, hrot⟩ | ⟨v', hinner⟩
        · rw [hinner] at houter
          exact (ih _ hshort init.prod rfl u v' hij hst' houter).trans hrot.symm
        · let full : NeWord M s s :=
            NeWord.append (NeWord.append init hrt v') hrt.symm init.inv
          have hfull : u.prod = full.prod := by
            rw [hinner] at houter
            simpa only [full, NeWord.append_prod, NeWord.inv_prod] using houter
          obtain ⟨hi, hj⟩ := neWord_indices_eq_of_prod_eq u full hfull
          exact False.elim (hij (hi.trans hj.symm))

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
/-- Rotation of actual reduced syllable lists gives conjugate elements. -/
theorem isConj_word_prod_of_isRotated (w v : Word M) (h : w.toList ~r v.toList) :
    IsConj w.prod v.prod :=
  isConj_prod_of_isRotated _ _ (h.map fun a => Monoid.CoprodI.of a.snd)

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem cyclicRepeat_toList {i j : ι} (w : NeWord M i j) (hij : i ≠ j) (n : ℕ) :
    (ReducedWords.cyclicRepeat w hij n).toList = wordPower w.toList (n + 1) := by
  induction n with
  | zero => simp [ReducedWords.cyclicRepeat]
  | succ n ih =>
    simp only [ReducedWords.cyclicRepeat, NeWord.toList, ih, wordPower_succ']

/-- Powers of a cyclically reduced word are literally repeated syllable lists. -/
theorem cyclic_power_normalForm {i j : ι} (w : NeWord M i j) (hij : i ≠ j) (n : ℕ) :
    (Word.equiv (w.prod ^ n)).toList = wordPower w.toList n := by
  cases n with
  | zero =>
    simp only [pow_zero, wordPower_zero]
    change ((1 : Monoid.CoprodI M) • (Word.empty : Word M)).toList = []
    simp
  | succ n =>
    rw [← ReducedWords.cyclicRepeat_prod w hij n]
    change (Word.equiv (ReducedWords.cyclicRepeat w hij n).toWord.prod).toList = _
    rw [ReducedWords.word_equiv_prod]
    exact cyclicRepeat_toList w hij n

/-- In particular, equality of cyclic powers gives equality of repeated words. -/
theorem wordPower_eq_of_cyclic_pow_eq {i j k l : ι}
    (w : NeWord M i j) (v : NeWord M k l) (hij : i ≠ j) (hkl : k ≠ l)
    (m n : ℕ) (h : w.prod ^ m = v.prod ^ n) :
    wordPower w.toList m = wordPower v.toList n := by
  simpa only [cyclic_power_normalForm w hij m, cyclic_power_normalForm v hkl n] using
    congrArg (fun g => (Word.equiv g).toList) h

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem syllableProduct_wordPower (w : List (Σ i, M i)) (n : ℕ) :
    ((wordPower w n).map (fun a => Monoid.CoprodI.of a.snd)).prod =
      (w.map (fun a => Monoid.CoprodI.of a.snd)).prod ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [wordPower_succ', List.map_append, List.prod_append, ih, pow_succ]

/-- The common-root comparison for conjugate positive powers of cyclic words. -/
theorem common_root_of_conjugate_cyclic_powers {i j k l : ι}
    (u : NeWord M i j) (v : NeWord M k l) (hij : i ≠ j) (hkl : k ≠ l)
    (m n r : ℕ) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hc : Nat.Coprime m n)
    (a : Monoid.CoprodI M)
    (hconj : u.prod ^ (r * m) = a * v.prod ^ (r * n) * a⁻¹) :
    ∃ c : Monoid.CoprodI M, IsConj u.prod (c ^ n) ∧ IsConj v.prod (c ^ m) := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.mul_pos hr hm))
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.mul_pos hr hn))
  have hs' : s + 1 = r * m := hs.symm
  have ht' : t + 1 = r * n := ht.symm
  let up := ReducedWords.cyclicRepeat u hij s
  let vp := ReducedWords.cyclicRepeat v hkl t
  have hp : up.prod = a * vp.prod * a⁻¹ := by
    simpa only [up, vp, ReducedWords.cyclicRepeat_prod, hs', ht'] using hconj
  have hrot := cyclic_isRotated_of_conjugate up vp hij hkl a hp
  have hrot' : wordPower u.toList (r * m) ~r wordPower v.toList (r * n) := by
    simpa only [up, vp, cyclicRepeat_toList, hs', ht'] using hrot
  obtain ⟨d, w, hwu, hwv⟩ := common_word_root_of_rotated_scaled_coprime_powers
    u.toList v.toList u.toList_ne_nil v.toList_ne_nil m n r hm hn hr hc hrot'
  let c : Monoid.CoprodI M := (w.map (fun a => Monoid.CoprodI.of a.snd)).prod
  refine ⟨c, ?_, ?_⟩
  · have hrotu : u.toList ~r wordPower w n := ⟨d, hwu⟩
    have h := isConj_prod_of_isRotated _ _ (hrotu.map (fun a => Monoid.CoprodI.of a.snd))
    simpa only [syllableProduct_wordPower] using h
  · have hprod : v.prod = c ^ m := by
      change (v.toList.map (fun a => Monoid.CoprodI.of a.snd)).prod = _
      rw [hwv, syllableProduct_wordPower]
    rw [hprod]

/-- In a free product of torsion groups, every infinite-order element has
a non-factor cyclically reduced conjugate. -/
theorem infinite_order_cyclic_reduction
    (hfactor : ∀ (i : ι) (x : M i), ∃ n : ℕ, 0 < n ∧ x ^ n = 1)
    (g : Monoid.CoprodI M) (hg : ¬ IsOfFinOrder g) :
    ∃ (a : Monoid.CoprodI M) (i j : ι) (w : NeWord M i j),
      i ≠ j ∧ g = a * w.prod * a⁻¹ := by
  obtain ⟨a, c, hconj, hc⟩ := ReducedWords.exists_indexed_cyclic_reduction g
  rcases hc with rfl | ⟨i, x, rfl⟩ | ⟨i, j, w, hij, rfl⟩
  · have heq : g = 1 := by simpa only [mul_one, mul_inv_cancel] using hconj
    exact False.elim (hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by omega, by simp [heq]⟩))
  · obtain ⟨n, hn, hxn⟩ := hfactor i x
    apply False.elim
    apply hg
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨n, hn, ?_⟩
    rw [hconj, conj_pow, ← map_pow, hxn, map_one]
    simp
  · exact ⟨a, i, j, w, hij, hconj⟩

/-- Conjugate nonzero powers in a free product of torsion groups have a
common root with the exponents prescribed by the coprime power ratio. -/
theorem common_root_of_conjugate_powers
    (hfactor : ∀ (i : ι) (x : M i), ∃ n : ℕ, 0 < n ∧ x ^ n = 1)
    (g h : Monoid.CoprodI M) (hg : ¬ IsOfFinOrder g) (hh : ¬ IsOfFinOrder h)
    (m n r : ℕ) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hc : Nat.Coprime m n)
    (hpow : IsConj (g ^ (r * m)) (h ^ (r * n))) :
    ∃ c : Monoid.CoprodI M, IsConj g (c ^ n) ∧ IsConj h (c ^ m) := by
  obtain ⟨ag, i, j, u, hij, hgu⟩ := infinite_order_cyclic_reduction hfactor g hg
  obtain ⟨ah, k, l, v, hkl, hhv⟩ := infinite_order_cyclic_reduction hfactor h hh
  have hug : IsConj u.prod g := isConj_iff.mpr ⟨ag, hgu.symm⟩
  have hvh : IsConj v.prod h := isConj_iff.mpr ⟨ah, hhv.symm⟩
  have huv : IsConj (u.prod ^ (r * m)) (v.prod ^ (r * n)) :=
    (hug.pow _).trans (hpow.trans (hvh.pow _).symm)
  obtain ⟨a, ha⟩ := isConj_iff.mp huv.symm
  obtain ⟨c, huc, hvc⟩ := common_root_of_conjugate_cyclic_powers
    u v hij hkl m n r hm hn hr hc a ha.symm
  exact ⟨c, hug.symm.trans huc, hvh.symm.trans hvc⟩

/-- Cyclic length is invariant under conjugacy, proved using arbitrarily
large powers and the fixed conjugator's additive length error. -/
theorem cyclic_length_eq_of_conjugate {i j k l : ι}
    (w : NeWord M i j) (v : NeWord M k l) (hij : i ≠ j) (hkl : k ≠ l)
    (a : Monoid.CoprodI M) (h : w.prod = a * v.prod * a⁻¹) :
    w.toList.length = v.toList.length := by
  have hbound (n : ℕ) :
      n * w.toList.length ≤ n * v.toList.length + 2 * ReducedWords.indexedLength a ∧
      n * v.toList.length ≤ n * w.toList.length + 2 * ReducedWords.indexedLength a := by
    have hp : w.prod ^ n = a * v.prod ^ n * a⁻¹ := by rw [h, conj_pow]
    have h₁ := ReducedWords.indexedLength_conjugate_le a (v.prod ^ n)
    have h₂ := ReducedWords.indexedLength_le_conjugate a (v.prod ^ n)
    rw [← hp, ReducedWords.indexedLength_cyclic_pow w hij n,
      ReducedWords.indexedLength_cyclic_pow v hkl n] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have hb := hbound (2 * ReducedWords.indexedLength a + 1)
  rcases lt_trichotomy w.toList.length v.toList.length with hlt | heq | hgt
  · nlinarith [hb.2]
  · exact heq
  · nlinarith [hb.1]

end Indexed

end ContinuousRectangleTilings.CommonRoots

namespace ContinuousRectangleTilings.BarFreeProduct

private theorem indexed_factor_torsion {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∀ (i : Bool) (x : ReducedWords.Factor (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) i),
      ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  intro i
  cases i with
  | false =>
    intro x
    change Multiplicative (ZMod p) at x
    refine ⟨p, hp, ?_⟩
    change Multiplicative.ofAdd x.toAdd ^ p = 1
    rw [← ofAdd_nsmul]
    simp [nsmul_eq_mul]
  | true =>
    intro x
    change Multiplicative (ZMod q) at x
    refine ⟨q, hq, ?_⟩
    change Multiplicative.ofAdd x.toAdd ^ q = 1
    rw [← ofAdd_nsmul]
    simp [nsmul_eq_mul]

/-- Common roots of conjugate positive powers in the actual cyclic-factor
free product. The coprime ratio m:n determines the root exponents n:m. -/
theorem exists_common_root_of_conjugate_powers {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (g h : BarFreeProduct p q) (hg : ¬ IsOfFinOrder g) (hh : ¬ IsOfFinOrder h)
    (m n r : ℕ) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hc : Nat.Coprime m n)
    (hpow : IsConj (g ^ (r * m)) (h ^ (r * n))) :
    ∃ c : BarFreeProduct p q, IsConj g (c ^ n) ∧ IsConj h (c ^ m) := by
  let e := ReducedWords.binaryIndexedEquiv (Multiplicative (ZMod p)) (Multiplicative (ZMod q))
  have hinf (x : BarFreeProduct p q) (hx : ¬ IsOfFinOrder x) : ¬ IsOfFinOrder (e x) := by
    intro hfin
    apply hx
    obtain ⟨k, hk, hpow⟩ := hfin.exists_pow_eq_one
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨k, hk, ?_⟩
    apply e.injective
    simpa only [map_pow, map_one] using hpow
  have hpow' : IsConj ((e g) ^ (r * m)) ((e h) ^ (r * n)) := by
    simpa only [map_pow] using e.toMonoidHom.map_isConj hpow
  obtain ⟨c, hgc, hhc⟩ := CommonRoots.common_root_of_conjugate_powers
    (indexed_factor_torsion hp hq) (e g) (e h) (hinf g hg) (hinf h hh)
    m n r hm hn hr hc hpow'
  refine ⟨e.symm c, ?_, ?_⟩
  · have hback := e.symm.toMonoidHom.map_isConj hgc
    change IsConj (e.symm (e g)) (e.symm (c ^ n)) at hback
    simpa only [MulEquiv.symm_apply_apply, map_pow] using hback
  · have hback := e.symm.toMonoidHom.map_isConj hhc
    change IsConj (e.symm (e h)) (e.symm (c ^ m)) at hback
    simpa only [MulEquiv.symm_apply_apply, map_pow] using hback

/-- The root can be chosen of infinite order, as forced by either original element. -/
theorem exists_common_infinite_root_of_conjugate_powers {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (g h : BarFreeProduct p q) (hg : ¬ IsOfFinOrder g) (hh : ¬ IsOfFinOrder h)
    (m n r : ℕ) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hc : Nat.Coprime m n)
    (hpow : IsConj (g ^ (r * m)) (h ^ (r * n))) :
    ∃ c : BarFreeProduct p q, ¬ IsOfFinOrder c ∧ IsConj g (c ^ n) ∧ IsConj h (c ^ m) := by
  obtain ⟨c, hgc, hhc⟩ := exists_common_root_of_conjugate_powers hp hq g h hg hh
    m n r hm hn hr hc hpow
  exact ⟨c, (fun hfin => hg (hgc.symm.isOfFinOrder hfin.pow)), hgc, hhc⟩

/-- Infinite-order elements with conjugate positive r-th powers are conjugate.
This is the m=n=1 case needed to orient the planar torus argument. -/
theorem isConj_of_isConj_pow_of_infinite_order {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (g h : BarFreeProduct p q) (hg : ¬ IsOfFinOrder g) (hh : ¬ IsOfFinOrder h)
    (r : ℕ) (hr : 0 < r) (hpow : IsConj (g ^ r) (h ^ r)) : IsConj g h := by
  obtain ⟨c, hgc, hhc⟩ := exists_common_root_of_conjugate_powers hp hq g h hg hh
    1 1 r (by omega) (by omega) hr (by decide) (by simpa only [mul_one] using hpow)
  simp only [pow_one] at hgc hhc
  exact hgc.trans hhc.symm

/-- The adjacent exponent form used for comparison of consecutive row periods. -/
theorem exists_common_root_of_conjugate_adjacent_powers {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (g h : BarFreeProduct p q) (hg : ¬ IsOfFinOrder g) (hh : ¬ IsOfFinOrder h)
    (k r : ℕ) (hk : 0 < k) (hr : 0 < r)
    (hpow : IsConj (g ^ (r * (k + 1))) (h ^ (r * k))) :
    ∃ c : BarFreeProduct p q, ¬ IsOfFinOrder c ∧ IsConj g (c ^ k) ∧ IsConj h (c ^ (k + 1)) := by
  apply exists_common_infinite_root_of_conjugate_powers hp hq g h hg hh
    (k + 1) k r (by omega) hk hr _ hpow
  simp [Nat.Coprime]

end ContinuousRectangleTilings.BarFreeProduct
