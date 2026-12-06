import Theorems.RectangleTilingsFreePeriodicInterval
import Theorems.RectangleTilingsRodTerminalEscapes

/-!
# A common fat normal interval for the physical-column processor

Avoid bounded terminal normal bands, bounded normal projections of
non-target rods, and the two endpoints of every target-normal rod.
Only the endpoints of a long target-normal rod enter the search budget.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings.PrivateCommonInterval

def budget (N K M length bound gap : ℕ) : ℕ :=
  (N + 3 * K + 1) * ((length + bound + 2 * gap + 1) * M)

private def terminalBand {κ : Type} (start : κ → ℤ) (height : κ → ℕ) (t : κ) : EventInterval :=
  ⟨start t, start t + height t, by omega⟩

private def rodBand (R : HalfOpenLatticeBox 3) : EventInterval :=
  ⟨R.lower 0, max (R.lower 0) (R.upper 0), le_max_left _ _⟩

private def bands {κ ι : Type} (start : κ → ℤ) (height : κ → ℕ)
    (R : ι → HalfOpenLatticeBox 3) : κ ⊕ (ι ⊕ (ι × Bool)) → EventInterval
  | .inl t => terminalBand start height t
  | .inr (.inl r) => rodBand (R r)
  | .inr (.inr (r, upper)) => EventInterval.point (if upper then (R r).upper 0 else (R r).lower 0)

/-- An actual common interval of prescribed periodic length and phase.
Its size threshold has no dependence on a target-normal rod's length. -/
theorem exists_common_interval {κ ι : Type} (I : Finset κ) (J : Finset ι)
    (start : κ → ℤ) (height : κ → ℕ) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3)
    (N K : ℕ) (M : ℕ+) (length bound gap margin : ℕ)
    (hN : I.card ≤ N) (hK : J.card ≤ K) (hLength : (M : ℕ) ∣ length)
    (hTerminal : ∀ t ∈ I, height t ≤ bound)
    (hRod : ∀ r ∈ J, normal r ≠ 0 → (R r).upper 0 - (R r).lower 0 ≤ (bound : ℤ))
    (lower upper phase : ℤ)
    (hRoom : (budget N K M length bound gap : ℤ) + M + 2 * margin ≤ upper - lower) :
    ∃ z : ℤ, lower + (margin : ℤ) ≤ z ∧ z + (length : ℤ) + margin ≤ upper ∧
      Int.ModEq (M : ℤ) z phase ∧ Int.ModEq (M : ℤ) (z + length) phase ∧
      (∀ t ∈ I, z + (length : ℤ) + gap ≤ start t ∨ start t + height t + (gap : ℤ) ≤ z) ∧
      (∀ r ∈ J, normal r ≠ 0 → z + (length : ℤ) + gap ≤ (R r).lower 0 ∨
        (R r).upper 0 + (gap : ℤ) ≤ z) ∧
      ∀ r ∈ J, ∀ endpoint : Bool,
        z + (length : ℤ) + gap ≤ (if endpoint then (R r).upper 0 else (R r).lower 0) ∨
          (if endpoint then (R r).upper 0 else (R r).lower 0) + (gap : ℤ) ≤ z := by
  classical
  let F := I.disjSum ((J.filter (fun r => normal r ≠ 0)).disjSum (J.product (Finset.univ : Finset Bool)))
  let band := bands start height R
  have hCard : F.card ≤ N + 3 * K := by
    have hf : (J.filter (fun r => normal r ≠ 0)).card ≤ K :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hK
    have hp : (J.product (Finset.univ : Finset Bool)).card ≤ 2 * K := by
      rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, Fintype.card_bool]
      omega
    have hc : F.card = I.card + ((J.filter (fun r => normal r ≠ 0)).card +
        (J.product (Finset.univ : Finset Bool)).card) := by
      rw [show F = _ from rfl, Finset.card_disjSum, Finset.card_disjSum]
    rw [hc]
    omega
  have hWidth (p : κ ⊕ (ι ⊕ (ι × Bool))) (hp : p ∈ F) : (band p).width ≤ bound := by
    cases p with
    | inl t =>
      have ht := Finset.inl_mem_disjSum.mp hp
      have hc := hTerminal t ht
      simpa [band, bands, terminalBand, EventInterval.width] using hc
    | inr p =>
      have hp := Finset.inr_mem_disjSum.mp hp
      cases p with
      | inl r =>
        have hr := Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)
        have hb := hRod r hr.1 hr.2
        have hc : ((band (.inr (.inl r))).width : ℤ) ≤ (bound : ℤ) := by
          rw [EventInterval.width_cast]
          change max ((R r).lower 0) ((R r).upper 0) - (R r).lower 0 ≤ (bound : ℤ)
          rcases le_total ((R r).lower 0) ((R r).upper 0) with h | h
          · rw [max_eq_right h]
            exact hb
          · rw [max_eq_left h]
            simp
        exact_mod_cast hc
      | inr p => simp [band, bands, EventInterval.width_point]
  let first := phase + roundUpMultiple M (lower + margin - phase)
  obtain ⟨hFirstDiv, hFirstLo, hFirstHi⟩ := roundUpMultiple_spec M.pos (lower + margin - phase)
  have hFirst : lower + (margin : ℤ) ≤ first ∧ first < lower + margin + M := by
    dsimp [first]
    omega
  have hFirstMod : Int.ModEq (M : ℤ) first phase := by
    simpa only [first, add_zero] using (Int.ModEq.refl phase).add (Int.modEq_zero_iff_dvd.mpr hFirstDiv)
  have hWide : (((F.card + 1) * ((length + bound + 2 * gap + 1) * (M : ℕ)) : ℕ) : ℤ) ≤
      (upper - margin) - first := by
    have hc := Nat.mul_le_mul_right ((length + bound + 2 * gap + 1) * (M : ℕ)) (Nat.add_le_add_right hCard 1)
    have hc' : (((F.card + 1) * ((length + bound + 2 * gap + 1) * (M : ℕ)) : ℕ) : ℤ) ≤
        (budget N K M length bound gap : ℤ) := by exact_mod_cast hc
    omega
  obtain ⟨z, hzLo, hzHi, hzMod, hzEnd, hClear⟩ := exists_freePeriodicMovieInterval M F band first (upper - margin)
    length bound gap hLength hWidth hWide
  refine ⟨z, hFirst.1.trans hzLo, by omega, hzMod.trans hFirstMod, hzEnd.trans hFirstMod, ?_, ?_, ?_⟩
  · intro t ht
    exact hClear (.inl t) (Finset.inl_mem_disjSum.mpr ht)
  · intro r hr hn
    have hc := hClear (.inr (.inl r)) (Finset.inr_mem_disjSum.mpr
      (Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hr, hn⟩)))
    change z + (length : ℤ) + gap ≤ (R r).lower 0 ∨ max ((R r).lower 0) ((R r).upper 0) + (gap : ℤ) ≤ z at hc
    rcases hc with h | h
    · exact Or.inl h
    · exact Or.inr ((by have hm := le_max_right ((R r).lower 0) ((R r).upper 0); omega) : (R r).upper 0 + (gap : ℤ) ≤ z)
  · intro r hr endpoint
    exact hClear (.inr (.inr (r, endpoint))) (Finset.inr_mem_disjSum.mpr
      (Finset.inr_mem_disjSum.mpr (Finset.mem_product.mpr ⟨hr, Finset.mem_univ _⟩)))

/-- Avoiding both endpoint levels makes the rod's projected cross-section
constant throughout the selected common normal block. -/
theorem active_constant (z lower upper : ℤ) (length gap : ℕ) (hLength : 0 < length)
    (hLow : z + (length : ℤ) + gap ≤ lower ∨ lower + (gap : ℤ) ≤ z)
    (hHigh : z + (length : ℤ) + gap ≤ upper ∨ upper + (gap : ℤ) ≤ z) :
    ∀ t, z ≤ t → t < z + (length : ℤ) →
      (lower ≤ t ∧ t < upper ↔ lower ≤ z ∧ z < upper) := by
  intro t htL htU
  rcases hLow with hL | hL <;> rcases hHigh with hU | hU <;> constructor <;> intro h <;> constructor <;> omega

end ContinuousRectangleTilings.PrivateCommonInterval
