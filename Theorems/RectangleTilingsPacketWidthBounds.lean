import Theorems.RectangleTilingsActualRunPaletteCapacity
import Theorems.RectangleTilingsPuncturedBackground

/-!
# Run-packet widths independent of private lane separation

The guard cancels from the two lane inequalities. Thus the bounded
transverse widths are at most `2*a*M`, even though private pitch and
separation are chosen later. Face halves retain their minimum depth.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem CenteredPositiveRunPacket.transverse_width_bounds
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {origin : Site 3} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (packet : CenteredPositiveRunPacket P run axes M a hM c origin guard start L hL m)
    (ha : 0 < a) (k : Fin m) (j : Fin 3) :
    (a : ℤ) ≤ (packet.box k).upper (run.succAbove j) - (packet.box k).lower (run.succAbove j) ∧
      (packet.box k).upper (run.succAbove j) - (packet.box k).lower (run.succAbove j) ≤
        2 * ((a * M : ℕ) : ℤ) := by
  refine ⟨packet.fat k j, ?_⟩
  by_cases hj : j = axes 0
  · subst j
    have hh := packet.face k
    omega
  · have hl := packet.lane k j hj
    rw [add_mul, one_mul] at hl
    have hMa : (M : ℤ) ≤ ((a * M : ℕ) : ℤ) := by
      exact_mod_cast (show M ≤ a * M by have hh : 1 ≤ a := ha; nlinarith)
    omega

theorem CenteredPositiveRunPacket.protectedRun_transverse_width_bounds
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {origin : Site 3} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (packet : CenteredPositiveRunPacket P run axes M a hM c origin guard start L hL m)
    (ha : 0 < a) (level : ℤ) (k : Fin m) (j : Fin 4) (hj : j ≠ run) :
    (a : ℤ) ≤ (protectedRunBox packet level k).upper j - (protectedRunBox packet level k).lower j ∧
      (protectedRunBox packet level k).upper j - (protectedRunBox packet level k).lower j ≤
        2 * ((a * M : ℕ) : ℤ) := by
  obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hj
  have he : (protectedRunBox packet level k).upper (run.succAbove q) -
      (protectedRunBox packet level k).lower (run.succAbove q) =
      (packet.box k).upper (run.succAbove q) - (packet.box k).lower (run.succAbove q) := by
    simp only [protectedRunBox, HalfOpenLatticeBox.translate, Pi.add_apply]
    ring
  rw [he]
  exact packet.transverse_width_bounds ha k q

theorem CenteredPositiveRunPacket.protectedRun_face_depths
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {origin : Site 3} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (packet : CenteredPositiveRunPacket P run axes M a hM c origin guard start L hL m)
    (level : ℤ) (k : Fin m) :
    (a : ℤ) ≤ level - (protectedRunBox packet level k).lower (run.succAbove (axes 0)) ∧
      (a : ℤ) ≤ (protectedRunBox packet level k).upper (run.succAbove (axes 0)) - level := by
  have hh := packet.face k
  simp only [protectedRunBox, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.single_eq_same]
  constructor <;> omega

theorem CenteredPositiveRunPacket.protectedRun_separated
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {origin : Site 3} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (packet : CenteredPositiveRunPacket P run axes M a hM c origin guard start L hL m)
    (level : ℤ) : Pairwise fun k l =>
      (protectedRunBox packet level k).SeparatedBy (protectedRunBox packet level l) (guard : ℤ) := by
  intro k l hne
  let j : Fin 3 := axes 1
  have hj : j ≠ axes 0 := axes.injective.ne (by decide)
  have hface : run.succAbove j ≠ run.succAbove (axes 0) := fun he => hj (Fin.succAbove_right_injective he)
  have hk := packet.lane k j hj
  have hl := packet.lane l j hj
  let pitch : ℤ := ((a * M : ℕ) : ℤ) + (M : ℤ) + (guard : ℤ)
  have hp : 0 ≤ pitch := by dsimp only [pitch]; positivity
  have hval : k.val ≠ l.val := fun he => hne (Fin.ext he)
  refine ⟨run.succAbove j, ?_⟩
  rcases lt_or_gt_of_ne hval with h | h
  · have hn : (k.val : ℤ) + 1 ≤ l.val := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_right hn hp
    have hs : (packet.box k).upper (run.succAbove j) + (guard : ℤ) ≤ (packet.box l).lower (run.succAbove j) := by
      change ((k.val : ℤ) + 1) * pitch ≤ (l.val : ℤ) * pitch at hm
      change origin j + (k.val : ℤ) * pitch ≤ _ ∧ _ ≤ origin j + ((k.val : ℤ) + 1) * pitch at hk
      change origin j + (l.val : ℤ) * pitch ≤ _ ∧ _ ≤ origin j + ((l.val : ℤ) + 1) * pitch at hl
      omega
    exact Or.inl (by simpa only [protectedRunBox, HalfOpenLatticeBox.translate, Pi.add_apply,
      Pi.single_eq_of_ne hface, zero_add] using hs)
  · have hn : (l.val : ℤ) + 1 ≤ k.val := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_right hn hp
    have hs : (packet.box l).upper (run.succAbove j) + (guard : ℤ) ≤ (packet.box k).lower (run.succAbove j) := by
      change ((l.val : ℤ) + 1) * pitch ≤ (k.val : ℤ) * pitch at hm
      change origin j + (k.val : ℤ) * pitch ≤ _ ∧ _ ≤ origin j + ((k.val : ℤ) + 1) * pitch at hk
      change origin j + (l.val : ℤ) * pitch ≤ _ ∧ _ ≤ origin j + ((l.val : ℤ) + 1) * pitch at hl
      omega
    exact Or.inr (by simpa only [protectedRunBox, HalfOpenLatticeBox.translate, Pi.add_apply,
      Pi.single_eq_of_ne hface, zero_add] using hs)

/-- The minimum intersection width is controlled by genuine endpoint gaps,
including literal contact. No choice of the relative endpoint ordering is
assumed. -/
theorem fat_interval_intersection (lo hi a b width : ℤ)
    (hsrc : width ≤ hi - lo) (hown : width ≤ b - a)
    (hgap : (lo = b ∨ width ≤ |lo - b|) ∧ (hi = a ∨ width ≤ |hi - a|))
    (hne : max lo a < min hi b) : width ≤ min hi b - max lo a := by
  by_cases hl : lo ≤ a
  · rw [max_eq_right hl] at hne ⊢
    by_cases hu : hi ≤ b
    · rw [min_eq_left hu] at hne ⊢
      rcases hgap.2 with he | hg
      · omega
      · rw [abs_of_pos (by omega)] at hg
        exact hg
    · rw [min_eq_right (by omega)]
      exact hown
  · rw [max_eq_left (by omega)] at hne ⊢
    by_cases hu : hi ≤ b
    · rw [min_eq_left hu]
      exact hsrc
    · rw [min_eq_right (by omega)] at hne ⊢
      rcases hgap.1 with he | hg
      · omega
      · rw [abs_of_neg (by omega)] at hg
        omega

end ContinuousRectangleTilings
