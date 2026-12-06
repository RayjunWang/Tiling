import Theorems.RectangleTilingsTorus

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- The representative of a torus site in the half-open box with lower corner zero. -/
def torusRepresentative {d m : ℕ} (u : TorusSite d m) : Site d :=
  fun i => ((u i).val : ℤ)

@[simp] theorem torusQuotient_torusRepresentative {d m : ℕ} [NeZero m]
    (u : TorusSite d m) : torusQuotient d m (torusRepresentative u) = u := by
  funext i
  change (((u i).val : ℤ) : ZMod m) = u i
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem torusRepresentative_bounds {d m : ℕ} [NeZero m] (u : TorusSite d m)
    (i : Fin d) : 0 ≤ torusRepresentative u i ∧ torusRepresentative u i < (m : ℤ) := by
  change 0 ≤ ((u i).val : ℤ) ∧ ((u i).val : ℤ) < (m : ℤ)
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt (u i))⟩

/-- The half-open period box, with a collar of thickness L. -/
def InTorusCollar {d : ℕ} (m L : ℕ) (u : Site d) : Prop :=
  ∀ i, -(L : ℤ) ≤ u i ∧ u i < (m : ℤ) + (L : ℤ)

/-- Reducing one box with an agreeing collar modulo the period produces a
    consistent torus labeling. -/
theorem torusTiling_of_collar_agreement {d m L : ℕ} [NeZero m]
    {P : Finset (Box d)} (x : Site d → TileLabel P) (hx : IsTiling x)
    (hL : ∀ R ∈ P, ∀ i, (R i : ℕ) ≤ L)
    (hagree : ∀ u, InTorusCollar m L u →
      x (torusRepresentative (torusQuotient d m u)) = x u) :
    IsTorusTiling (x ∘ torusRepresentative : TorusSite d m → TileLabel P) := by
  intro u v
  let a := torusRepresentative u
  let b := a - offsetVector (x a).offset + offsetVector v
  let w := u - torusOffsetVector (x a).offset + torusOffsetVector v
  have hw : torusQuotient d m b = w := by simp [b, a, w]
  have hb : InTorusCollar m L b := by
    intro i
    obtain ⟨ha₁, ha₂⟩ := torusRepresentative_bounds u i
    have hsize := hL (x a).tile.val (x a).tile.property i
    have ho := ((x a).offset i).isLt
    have hv := (v i).isLt
    change -(L : ℤ) ≤ a i - ((x a).offset i).val + (v i).val ∧
      a i - ((x a).offset i).val + (v i).val < (m : ℤ) + (L : ℤ)
    change 0 ≤ a i at ha₁
    change a i < (m : ℤ) at ha₂
    change (v i).val < ((x a).tile.val i : ℕ) at hv
    omega
  change x (torusRepresentative w) = ⟨(x a).tile, v⟩
  rw [← hw, hagree b hb]
  exact hx a v

/-- Reduction followed by taking the representative is the identity inside the period box. -/
theorem torusRepresentative_torusQuotient_of_bounds {d m : ℕ} [NeZero m]
    (u : Site d) (hu : ∀ i, 0 ≤ u i ∧ u i < (m : ℤ)) :
    torusRepresentative (torusQuotient d m u) = u := by
  funext i
  have hcast : ((u i).toNat : ℤ) = u i := Int.toNat_of_nonneg (hu i).1
  have hlt : (u i).toNat < m := by have h := (hu i).2; omega
  change (((u i : ZMod m).val : ℕ) : ℤ) = u i
  calc
    _ = ((u i).toNat : ℤ) := by
      congr 1
      have h : (u i : ZMod m) = ((u i).toNat : ZMod m) := by
        rw [← Int.cast_natCast, hcast]
      rw [h, ZMod.val_natCast_of_lt hlt]
    _ = _ := hcast

private theorem intCast_ne_zero_of_between {m : ℕ} {x : ℤ}
    (hx₁ : 0 < x) (hx₂ : x < (m : ℤ)) : (x : ZMod m) ≠ 0 := by
  intro hx
  have h := (ZMod.intCast_eq_intCast_iff' x 0 m).mp (by simpa using hx)
  rw [Int.zero_emod, Int.emod_eq_of_lt hx₁.le hx₂] at h
  omega

/-- A finite-window rule applied to a configuration periodic away from the zero
    residue class yields a valid torus labeling once the period fits a collar
    disjoint from all exceptional positions read by the rule. -/
theorem exists_torusTiling_of_finite_rule {d m L B : ℕ} [NeZero m]
    {P : Finset (Box d)} (x : Site d → Bool) (y : Site d → TileLabel P)
    (hy : IsTiling y) (hL : ∀ R ∈ P, ∀ i, (R i : ℕ) ≤ L)
    (W : Finset (Site d)) (hW : ∀ w ∈ W, ∀ i, -(B : ℤ) ≤ w i ∧ w i ≤ (B : ℤ))
    (hm : 2 * (L + B + 1) < m)
    (hrule : ∀ u v, (∀ w ∈ W, x (w + u) = x (w + v)) → y u = y v)
    (hperiod : ∀ a b, torusQuotient d m a = torusQuotient d m b →
      torusQuotient d m a ≠ 0 → x a = x b) :
    ∃ z : TorusSite d m → TileLabel P, IsTorusTiling z := by
  let c : Site d := fun _ => (L : ℤ) + B + 1
  let y' := shift (-c) y
  have hy' : IsTiling y' := (shiftTiling (-c) ⟨y, hy⟩).property
  refine ⟨y' ∘ torusRepresentative, torusTiling_of_collar_agreement y' hy' hL ?_⟩
  intro u hu
  let v := torusRepresentative (torusQuotient d m u)
  by_cases hbounds : ∀ i, 0 ≤ u i ∧ u i < (m : ℤ)
  · exact congrArg y' (torusRepresentative_torusQuotient_of_bounds u hbounds)
  push Not at hbounds
  obtain ⟨i, hi⟩ := hbounds
  obtain ⟨hu₁, hu₂⟩ := hu i
  have hm' : 2 * ((L : ℤ) + B + 1) < (m : ℤ) := by exact_mod_cast hm
  have he : torusQuotient d m v = torusQuotient d m u := by simp [v]
  change y (v - -c) = y (u - -c)
  rw [sub_neg_eq_add, sub_neg_eq_add]
  apply Eq.symm
  apply hrule
  intro w hw
  obtain ⟨hw₁, hw₂⟩ := hW w hw i
  have hsame : torusQuotient d m (w + (u + c)) = torusQuotient d m (w + (v + c)) := by
    simp only [map_add, he]
  apply hperiod _ _ hsame
  intro hz
  have hcastzero := congrFun hz i
  change ((w i + (u i + c i) : ℤ) : ZMod m) = 0 at hcastzero
  have hc : c i = (L : ℤ) + B + 1 := rfl
  by_cases hnegative : u i < 0
  · have hpos : 0 < w i + (u i + c i) := by omega
    have hlt : w i + (u i + c i) < (m : ℤ) := by omega
    exact intCast_ne_zero_of_between hpos hlt hcastzero
  · have hmu : (m : ℤ) ≤ u i := hi (by omega)
    have hpos : 0 < w i + (u i + c i) - (m : ℤ) := by omega
    have hlt : w i + (u i + c i) - (m : ℤ) < (m : ℤ) := by omega
    apply intCast_ne_zero_of_between hpos hlt
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero, hcastzero]

end ContinuousRectangleTilings
