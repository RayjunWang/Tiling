import Theorems.RectangleTilingsBarPotential
import Theorems.RectangleTilingsReducedWords

set_option autoImplicit false

namespace ContinuousRectangleTilings.BarCocycle

open BarFreeProduct

private theorem pathLength_le {p q : ℕ} (a b : BarFreeProduct p q)
    (P : ℕ → BarFreeProduct p q) (tag : ℕ → ℕ)
    (h0 : P 0 = 1) (hstep : ∀ n, P (n + 1) = P n * ((b ^ tag n)⁻¹ * a * b ^ tag n))
    (ha : syllableLength a ≤ 1) (hb : ∀ n, syllableLength (b ^ n) ≤ 1)
    (hbb : ∀ n m, syllableLength (b ^ n * (b ^ m)⁻¹) ≤ 1) (n : ℕ) :
    syllableLength (P n) ≤ 2 * n + 2 := by
  let Q (i : ℕ) := P i * (b ^ tag i)⁻¹
  have hQ (i : ℕ) : syllableLength (Q i) ≤ 2 * i + 1 := by
    induction i with
    | zero =>
      simpa [Q, h0] using hb (tag 0)
    | succ i ih =>
      have hnext : Q (i + 1) = Q i * a * (b ^ tag i * (b ^ tag (i + 1))⁻¹) := by
        simp only [Q, hstep, mul_assoc]
      rw [hnext]
      have h1 := syllableLength_mul (Q i * a) (b ^ tag i * (b ^ tag (i + 1))⁻¹)
      have h2 := syllableLength_mul (Q i) a
      have h3 := hbb (tag i) (tag (i + 1))
      omega
  have he : P n = Q n * b ^ tag n := by simp [Q, mul_assoc]
  calc
    syllableLength (P n) = syllableLength (Q n * b ^ tag n) := congrArg syllableLength he
    _ ≤ syllableLength (Q n) + syllableLength (b ^ tag n) := syllableLength_mul _ _
    _ ≤ _ := by have := hQ n; have := hb (tag n); omega

private theorem horizontal_pair_pow_length {p q : ℕ} (n m : ℕ) :
    syllableLength ((horizontalGenerator : BarFreeProduct p q) ^ n *
      ((horizontalGenerator : BarFreeProduct p q) ^ m)⁻¹) ≤ 1 := by
  let a : Multiplicative (ZMod p) := Multiplicative.ofAdd 1
  let i : Multiplicative (ZMod p) →* BarFreeProduct p q := Monoid.Coprod.inl
  have he : i (a ^ n * (a ^ m)⁻¹) = i a ^ n * (i a ^ m)⁻¹ := by
    simp only [map_mul, map_inv, map_pow]
  change syllableLength (i a ^ n * (i a ^ m)⁻¹) ≤ 1
  rw [← he]
  exact ReducedWords.length_inl_le _ _ _

private theorem vertical_pair_pow_length {p q : ℕ} (n m : ℕ) :
    syllableLength ((verticalGenerator : BarFreeProduct p q) ^ n *
      ((verticalGenerator : BarFreeProduct p q) ^ m)⁻¹) ≤ 1 := by
  let a : Multiplicative (ZMod q) := Multiplicative.ofAdd 1
  let i : Multiplicative (ZMod q) →* BarFreeProduct p q := Monoid.Coprod.inr
  have he : i (a ^ n * (a ^ m)⁻¹) = i a ^ n * (i a ^ m)⁻¹ := by
    simp only [map_mul, map_inv, map_pow]
  change syllableLength (i a ^ n * (i a ^ m)⁻¹) ≤ 1
  rw [← he]
  exact ReducedWords.length_inr_le _ _ _

/-- The planar bar cocycle has syllable growth at most two per horizontal step. -/
theorem horizontal_barPotential_length_le {p q : ℕ+}
    (x : TilingSpace (palette p q)) (n : ℕ) :
    syllableLength ((barGridEdges x).potential (n : ℤ) 0) ≤ 2 * n + 2 := by
  let h : BarFreeProduct (p : ℕ) (q : ℕ) := horizontalGenerator
  let v : BarFreeProduct (p : ℕ) (q : ℕ) := verticalGenerator
  let P (i : ℕ) := (barGridEdges x).potential (i : ℤ) 0
  let tag (i : ℕ) := offsetCoordinate (x.val (![i, 0] : Site 2)) 1
  refine pathLength_le h v P tag (by simp [P]) ?_ ?_ syllableLength_vertical_pow_le
    vertical_pair_pow_length n
  · intro i
    simpa only [P, tag, Nat.cast_succ] using
      (barGridEdges x).potential_step_horizontal (i : ℤ) 0
  · simpa [h] using (syllableLength_horizontal_pow_le (p := (p : ℕ)) (q := (q : ℕ)) 1)

/-- The planar bar cocycle has syllable growth at most two per vertical step. -/
theorem vertical_barPotential_length_le {p q : ℕ+}
    (x : TilingSpace (palette p q)) (n : ℕ) :
    syllableLength ((barGridEdges x).potential 0 (n : ℤ)) ≤ 2 * n + 2 := by
  let h : BarFreeProduct (p : ℕ) (q : ℕ) := horizontalGenerator
  let v : BarFreeProduct (p : ℕ) (q : ℕ) := verticalGenerator
  let P (i : ℕ) := (barGridEdges x).potential 0 (i : ℤ)
  let tag (i : ℕ) := offsetCoordinate (x.val (![0, i] : Site 2)) 0
  refine pathLength_le v h P tag (by simp [P]) ?_ ?_ syllableLength_horizontal_pow_le
    horizontal_pair_pow_length n
  · intro i
    simpa only [P, tag, Nat.cast_succ] using
      (barGridEdges x).potential_step_vertical 0 (i : ℤ)
  · simpa [v] using (syllableLength_vertical_pow_le (p := (p : ℕ)) (q := (q : ℕ)) 1)

end ContinuousRectangleTilings.BarCocycle
