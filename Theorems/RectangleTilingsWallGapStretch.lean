import Theorems.RectangleTilingsAuxiliaryNormalWallSplit
import Theorems.RectangleTilingsRunFragmentStretchBound

/-! Concentrate available periodic stretch at the literal outer wall cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000

namespace ContinuousRectangleTilings

namespace WallGapStretch

/-- Put the excess in an open cut interval next to its chosen endpoint. -/
def move (f : ℤ → ℤ) (a b : ℤ) (atLowerWall : Bool) (x : ℤ) : ℤ :=
  if a < x ∧ x < b then x + (if atLowerWall then f b - b else f a - a) else f x

theorem move_of_outside {f : ℤ → ℤ} {a b x : ℤ} {s : Bool} (h : x ≤ a ∨ b ≤ x) :
    move f a b s x = f x := if_neg (by omega)

theorem move_strictMono {f : ℤ → ℤ} (hf : StrictMono f) {a b : ℤ} (h : a ≤ b) (s : Bool) :
    StrictMono (move f a b s) := by
  have hGap := intervalLength_le_of_strictMono f hf h
  have interior (u : ℤ) (hu : a < u ∧ u < b) : f a < move f a b s u ∧ move f a b s u < f b := by
    rw [move, if_pos hu]
    cases s <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
  intro x y hxy
  by_cases hx : a < x ∧ x < b
  · by_cases hy : a < y ∧ y < b
    · rw [move, if_pos hx, move, if_pos hy]
      exact add_lt_add_left hxy _
    · have hY : b ≤ y := by omega
      rw [move_of_outside (Or.inr hY)]
      exact (interior x hx).2.trans_le (hf.monotone hY)
  · by_cases hy : a < y ∧ y < b
    · have hX : x ≤ a := by omega
      rw [move_of_outside (Or.inl hX)]
      exact (hf.monotone hX).trans_lt (interior y hy).1
    · rw [move, if_neg hx, move, if_neg hy]
      exact hf hxy

theorem move_phase {f : ℤ → ℤ} {M a b : ℤ} (h : ∀ x, f x ≡ x [ZMOD M]) (s : Bool) (x : ℤ) :
    move f a b s x ≡ x [ZMOD M] := by
  by_cases hx : a < x ∧ x < b
  · rw [move, if_pos hx]
    have H (z : ℤ) : x + (f z - z) ≡ x [ZMOD M] := by
      simpa only [sub_self, add_zero] using (Int.ModEq.refl x).add ((h z).sub (Int.ModEq.refl z))
    cases s
    · simpa only [Bool.false_eq_true, if_false] using H a
    · simpa only [if_true] using H b
  · rw [move, if_neg hx]
    exact h x

theorem move_firstStep {f : ℤ → ℤ} {a b reserve : ℤ} (h : a < b)
    (hReserve : reserve ≤ (f b - f a) - (b - a)) :
    move f a b true a + reserve ≤ move f a b true (a + 1) := by
  rw [move_of_outside (Or.inl le_rfl)]
  by_cases hx : a + 1 < b
  · rw [move, if_pos ⟨by omega, hx⟩]
    simp only [if_true]
    omega
  · rw [move_of_outside (Or.inr (by omega : b ≤ a + 1))]
    rw [show a + 1 = b by omega]
    omega

theorem move_lastStep {f : ℤ → ℤ} {a b reserve : ℤ} (h : a < b)
    (hReserve : reserve ≤ (f b - f a) - (b - a)) :
    move f a b false (b - 1) + reserve ≤ move f a b false b := by
  rw [move_of_outside (Or.inr le_rfl)]
  by_cases hx : a < b - 1
  · rw [move, if_pos ⟨hx, by omega⟩]
    simp only [Bool.false_eq_true, if_false]
    omega
  · rw [move_of_outside (Or.inl (by omega : b - 1 ≤ a))]
    rw [show b - 1 = a by omega]
    omega

/-- Both end jumps can be installed on a common stretch while fixing
every cut outside the two actual open boundary gaps. -/
theorem exists_stretch_with_wallJumps (f : ℤ → ℤ) (hf : StrictMono f)
    (M l s t u reserve : ℤ) (hPhase : ∀ x, f x ≡ x [ZMOD M])
    (hL : l < s) (hMid : s ≤ t) (hU : t < u)
    (hLeft : reserve ≤ (f s - f l) - (s - l))
    (hRight : reserve ≤ (f u - f t) - (u - t)) :
    ∃ g : ℤ → ℤ, StrictMono g ∧ (∀ x, g x ≡ x [ZMOD M]) ∧
      (∀ x, (x ≤ l ∨ s ≤ x) → (x ≤ t ∨ u ≤ x) → g x = f x) ∧
      g l + reserve ≤ g (l + 1) ∧ g (u - 1) + reserve ≤ g u := by
  let left := move f l s true
  let g := move left t u false
  have hz (x : ℤ) (h : s ≤ x) : left x = f x := move_of_outside (Or.inr h)
  refine ⟨g, move_strictMono (move_strictMono hf hL.le true) hU.le false,
    move_phase (move_phase hPhase true) false, ?_, ?_, ?_⟩
  · intro x hx hy
    exact (move_of_outside hy).trans (move_of_outside hx)
  · have hl : g l = left l := move_of_outside (Or.inl (by omega))
    have hh : g (l + 1) = left (l + 1) := move_of_outside (Or.inl (by omega))
    rw [hl, hh]
    exact move_firstStep hL hLeft
  · apply move_lastStep hU
    rw [hz u (by omega), hz t hMid]
    exact hRight

end WallGapStretch

theorem stretchedBox_wallMargins_of_wallJumps {d : ℕ} (φ : Fin d → ℤ → ℤ)
    (hφ : ∀ j, StrictMono (φ j)) (A R : HalfOpenLatticeBox d) (normal : Fin d) (buffer : ℕ)
    (hR : R.IsNestedIn A)
    (hl : φ normal (A.lower normal) + (buffer : ℤ) ≤ φ normal (A.lower normal + 1))
    (hu : φ normal (A.upper normal - 1) + (buffer : ℤ) ≤ φ normal (A.upper normal)) :
    (stretchedLatticeBox φ R).NormalWallMargins (stretchedLatticeBox φ A) normal buffer := by
  unfold HalfOpenLatticeBox.NormalWallMargins
  change (φ normal (R.lower normal) = φ normal (A.lower normal) ∨
      (buffer : ℤ) ≤ φ normal (R.lower normal) - φ normal (A.lower normal)) ∧
    (φ normal (R.upper normal) = φ normal (A.upper normal) ∨
      (buffer : ℤ) ≤ φ normal (A.upper normal) - φ normal (R.upper normal))
  constructor
  · by_cases he : R.lower normal = A.lower normal
    · exact Or.inl (congrArg (φ normal) he)
    · have h := (hR normal).1
      have ha := (hφ normal).monotone (show A.lower normal + 1 ≤ R.lower normal by omega)
      exact Or.inr (by omega)
  · by_cases he : R.upper normal = A.upper normal
    · exact Or.inl (congrArg (φ normal) he)
    · have h := (hR normal).2.2
      have ha := (hφ normal).monotone (show R.upper normal ≤ A.upper normal - 1 by omega)
      exact Or.inr (by omega)

end ContinuousRectangleTilings
