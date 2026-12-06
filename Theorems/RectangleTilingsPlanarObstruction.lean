import Theorems.RectangleTilingsPeriodicSubsystem
import Theorems.RectangleTilingsPeriodicLoops
import Theorems.RectangleTilingsRowComparison
import Theorems.RectangleTilingsRowGluing
import Theorems.RectangleTilingsCommonRoots

set_option autoImplicit false

namespace ContinuousRectangleTilings.BarCocycle

open BarFreeProduct

private theorem torusQuotient_axis_period (m : ℕ) :
    torusQuotient 2 m (![(m : ℤ), 0] : Site 2) = 0 ∧
      torusQuotient 2 m (![0, (m : ℤ)] : Site 2) = 0 := by
  constructor <;> funext i <;> fin_cases i <;> simp [torusQuotient]

private theorem rowPeriodic_of_axis_period {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℕ) (h : shiftTiling (![(m : ℤ), 0] : Site 2) x = x) :
    RowPeriodic x (m : ℤ) := by
  intro j
  have hval := congrFun (congrArg Subtype.val h) (![j + (m : ℤ), 0] : Site 2)
  change x.val ((![j + (m : ℤ), 0] : Site 2) - (![m, 0] : Site 2)) =
    x.val (![j + (m : ℤ), 0] : Site 2) at hval
  have he : (![j + (m : ℤ), 0] : Site 2) - (![m, 0] : Site 2) = (![j, 0] : Site 2) := by
    funext i
    fin_cases i <;> simp
  rw [he] at hval
  exact hval.symm

private theorem infinite_of_compared_powers {p q : ℕ} {u v a : BarFreeProduct p q}
    {m n : ℕ} (hn : 0 < n) (hu : ¬ IsOfFinOrder u)
    (he : u ^ n = a * v ^ m * a⁻¹) : ¬ IsOfFinOrder v := by
  intro hv
  obtain ⟨k, hk, heq⟩ := hv.exists_pow_eq_one
  apply hu
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨n * k, Nat.mul_pos hn hk, ?_⟩
  rw [pow_mul, he, conj_pow, ← pow_mul, Nat.mul_comm m k, pow_mul, heq]
  simp

private theorem horizontal_loop_infinite {p q : ℕ+}
    (hp : 1 < (p : ℕ)) (hq : 1 < (q : ℕ))
    (x : TilingSpace (palette p q)) (m : ℕ)
    (hmp : Nat.ModEq (p : ℕ) m 1) (hmq : Nat.ModEq (q : ℕ) m 1)
    (hh : shiftTiling (![(m : ℤ), 0] : Site 2) x = x)
    (hv : shiftTiling (![0, (m : ℤ)] : Site 2) x = x) :
    ¬ IsOfFinOrder ((barGridEdges x).potential (m : ℤ) 0) := by
  letI : Fact (1 < (p : ℕ)) := ⟨hp⟩
  let H := (barGridEdges x).potential (m : ℤ) 0
  let V := (barGridEdges x).potential 0 (m : ℤ)
  have hcomm : Commute H V := periodic_barPotentials_commute x m hh hv
  have hHV : ¬ IsOfFinOrder (H * V) :=
    periodic_barPotentials_mul_infiniteOrder hp hq x m hmp hmq
  intro hH
  obtain ⟨r, hr, hrH⟩ := hH.exists_pow_eq_one
  have hpow : (H * V) ^ r = V ^ r := by rw [hcomm.mul_pow, hrH, one_mul]
  have hV : ¬ IsOfFinOrder V :=
    infinite_of_compared_powers (a := 1) hr hHV (by simpa using hpow)
  have hpow' : IsConj ((H * V) ^ r) (V ^ r) := by
    rw [hpow]
  obtain ⟨a, ha⟩ := isConj_iff.mp
    (isConj_of_isConj_pow_of_infinite_order p.pos q.pos (H * V) V hHV hV r hr hpow')
  have hres : residues (H * V) = residues V := by
    calc
      _ = residues (a * (H * V) * a⁻¹) := (residues_conjugate a (H * V)).symm
      _ = _ := congrArg residues ha
  have hresH : residues H = (Multiplicative.ofAdd 1, 1) :=
    residues_horizontal_axis_of_modEq_one x m hmp
  have hresV : residues V = (1, Multiplicative.ofAdd 1) :=
    residues_vertical_axis_of_modEq_one x m hmq
  have he := congrArg Prod.fst hres
  simp only [map_mul, hresH, hresV, Prod.fst_mul, mul_one] at he
  exact one_ne_zero (congrArg (fun z : Multiplicative (ZMod (p : ℕ)) => z.toAdd) he)

/-- Two orthogonal bars of prime lengths do not continuously tile the free
binary shift. This uses a compact subsystem with all large common periods,
parallel row gluing, and the cyclically reduced word comparison. -/
theorem noContinuousPlanarBars (p q : ℕ+) (hp : Nat.Prime (p : ℕ)) (hq : Nat.Prime (q : ℕ)) :
    ¬ HasContinuousTiling (palette p q) := by
  intro h
  obtain ⟨N, X, _, hclosed, hshift, hSI, hlegal, hperiods⟩ :=
    h.exists_stronglyIrreducible_periodic_subshift
  letI : Finite (TileLabel (palette p q)) := Finite.of_injective
    (fun l : TileLabel (palette p q) => (⟨l.tile, l.offset⟩ : Σ R : ↥(palette p q), Offset R.val))
    (fun _ _ h => congrArg (fun r : Σ R : ↥(palette p q), Offset R.val =>
      (⟨r.1, r.2⟩ : TileLabel (palette p q))) h)
  obtain ⟨height, _, hglue⟩ := hSI.exists_glue_parallel_rows hclosed hshift
  let m := (N + 1) * ((p : ℕ) * (q : ℕ)) + 1
  have hmpos : 0 < m := Nat.succ_pos _
  have hm : N ≤ m := by
    have hh : 0 < (p : ℕ) * (q : ℕ) := Nat.mul_pos p.pos q.pos
    have hle := Nat.le_mul_of_pos_right (n := N + 1) hh
    dsimp [m]
    omega
  have hmp : Nat.ModEq (p : ℕ) m 1 := by
    change ((N + 1) * ((p : ℕ) * (q : ℕ)) + 1) % (p : ℕ) = 1 % (p : ℕ)
    rw [show (N + 1) * ((p : ℕ) * (q : ℕ)) + 1 = (p : ℕ) * ((N + 1) * (q : ℕ)) + 1 by ring]
    exact Nat.mul_add_mod_self_left _ _ _
  have hmq : Nat.ModEq (q : ℕ) m 1 := by
    change ((N + 1) * ((p : ℕ) * (q : ℕ)) + 1) % (q : ℕ) = 1 % (q : ℕ)
    rw [show (N + 1) * ((p : ℕ) * (q : ℕ)) + 1 = (q : ℕ) * ((N + 1) * (p : ℕ)) + 1 by ring]
    exact Nat.mul_add_mod_self_left _ _ _
  obtain ⟨x₀, hx₀, hxper⟩ := hperiods m hm
  obtain ⟨y₀, hy₀, hyper⟩ := hperiods (m + 1) (hm.trans (Nat.le_succ _))
  obtain ⟨z₀, hz₀, hbottom, htop⟩ := hglue x₀ hx₀ y₀ hy₀
  let x : TilingSpace (palette p q) := ⟨x₀, hlegal hx₀⟩
  let y : TilingSpace (palette p q) := ⟨y₀, hlegal hy₀⟩
  let z : TilingSpace (palette p q) := ⟨z₀, hlegal hz₀⟩
  have hxhor : shiftTiling (![(m : ℤ), 0] : Site 2) x = x :=
    Subtype.ext (hxper _ (torusQuotient_axis_period m).1)
  have hxvert : shiftTiling (![0, (m : ℤ)] : Site 2) x = x :=
    Subtype.ext (hxper _ (torusQuotient_axis_period m).2)
  have hyhor : shiftTiling (![((m + 1 : ℕ) : ℤ), 0] : Site 2) y = y :=
    Subtype.ext (hyper _ (torusQuotient_axis_period (m + 1)).1)
  have hxrow := rowPeriodic_of_axis_period x m hxhor
  have hyrow := rowPeriodic_of_axis_period y (m + 1) hyhor
  let U := (barGridEdges x).potential (m : ℤ) 0
  let V := (barGridEdges y).potential ((m + 1 : ℕ) : ℤ) 0
  have hU : ¬ IsOfFinOrder U := horizontal_loop_infinite hp.one_lt hq.one_lt x m hmp hmq hxhor hxvert
  obtain ⟨k, hk, a, he⟩ :=
    horizontal_rows_conjugate_powers x y z m (m + 1) height hxrow hyrow hbottom htop
  change U ^ ((m + 1) * k) = a * V ^ (m * k) * a⁻¹ at he
  have hV : ¬ IsOfFinOrder V :=
    infinite_of_compared_powers (Nat.mul_pos (Nat.succ_pos m) hk) hU he
  have hconj : IsConj (V ^ (k * m)) (U ^ (k * (m + 1))) := by
    apply isConj_iff.mpr
    exact ⟨a, by simpa only [Nat.mul_comm k m, Nat.mul_comm k (m + 1)] using he.symm⟩
  obtain ⟨g, hg, hUg, _⟩ := exists_common_root_of_conjugate_adjacent_powers
    p.pos q.pos U V hU hV m k hmpos hk hconj.symm
  obtain ⟨b, hb⟩ := isConj_iff.mp hUg.symm
  have hroot : (barGridEdges x).potential (m : ℤ) 0 = b * g ^ m * b⁻¹ := hb.symm
  have ht := periodic_row_root_horizontal_power_eq_one x m hmpos hxrow hmq b g hroot
  exact hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨(p : ℕ), p.pos, ht⟩)

end ContinuousRectangleTilings.BarCocycle
