import Theorems.RectangleTilingsExactStretching

/-! Compress the interior of one physical hole while preserving exterior gaps. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

structure SingleHoleContraction {d : ℕ} (M minimum : ℕ) (ambient physical : HalfOpenLatticeBox d) where
  base : HalfOpenLatticeBox d
  hole : HalfOpenLatticeBox d
  stretch : Fin d → ℤ → ℤ
  increasing : ∀ j, StrictMono (stretch j)
  admissible : ∀ j, AdmissibleChargeMesh M (stretch j)
  phase : ∀ j t, Int.ModEq (M : ℤ) (stretch j t) t
  ambient_exact : stretchedLatticeBox stretch base = ambient
  physical_exact : stretchedLatticeBox stretch hole = physical
  nested : hole.IsNestedIn base
  hole_width : ∀ j, (minimum : ℤ) ≤ hole.upper j - hole.lower j ∧
    hole.upper j - hole.lower j < ((minimum + M : ℕ) : ℤ)
  lower_gap : ∀ j, hole.lower j - base.lower j = physical.lower j - ambient.lower j
  upper_gap : ∀ j, base.upper j - hole.upper j = ambient.upper j - physical.upper j
  below : ∀ j t, t ≤ hole.lower j → stretch j t = t
  above : ∀ j t, hole.upper j ≤ t → stretch j t = t + physical.upper j - hole.upper j

/-- Only cells inside the original hole's coordinate interval are
    compressed. Opposite clearance, true contacts and all endpoint
    residues are preserved exactly. -/
theorem exists_singleHoleContraction {d : ℕ} (ambient physical : HalfOpenLatticeBox d)
    (M : ℕ+) (minimum : ℕ) (hMin : 0 < minimum)
    (hNested : physical.IsNestedIn ambient)
    (hWide : ∀ j, (minimum : ℤ) ≤ physical.upper j - physical.lower j) :
    Nonempty (SingleHoleContraction (M : ℕ) minimum ambient physical) := by
  let w (j : Fin d) := physical.upper j - physical.lower j
  let small (j : Fin d) := (minimum : ℤ) + (w j - (minimum : ℤ)) % (M : ℤ)
  let upper (j : Fin d) := physical.lower j + small j
  let extra (j : Fin d) := physical.upper j - upper j
  let base : HalfOpenLatticeBox d := ⟨ambient.lower, fun j => ambient.upper j - extra j⟩
  let hole : HalfOpenLatticeBox d := ⟨physical.lower, upper⟩
  let f (j : Fin d) (t : ℤ) := t + if upper j ≤ t then extra j else 0
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  have hW (j : Fin d) : (minimum : ℤ) ≤ small j ∧ small j < (minimum : ℤ) + (M : ℤ) ∧ small j ≤ w j := by
    have h := hWide j
    have h₀ := Int.emod_nonneg (w j - (minimum : ℤ)) hM.ne'
    have h₁ := Int.emod_lt_of_pos (w j - (minimum : ℤ)) hM
    have hq := Int.ediv_nonneg (show 0 ≤ w j - (minimum : ℤ) from sub_nonneg.mpr h) hM.le
    have h₂ := Int.emod_add_mul_ediv (w j - (minimum : ℤ)) (M : ℤ)
    have h₃ := mul_nonneg hM.le hq
    dsimp only [small]
    omega
  have hExtra (j : Fin d) : 0 ≤ extra j := by
    have h := (hW j).2.2
    dsimp only [extra, upper, w] at *
    omega
  have hDvd (j : Fin d) : (M : ℤ) ∣ extra j := by
    refine ⟨(w j - (minimum : ℤ)) / (M : ℤ), ?_⟩
    have h := Int.emod_add_mul_ediv (w j - (minimum : ℤ)) (M : ℤ)
    dsimp only [extra, upper, small, w] at h ⊢
    omega
  have hPL (j : Fin d) : physical.lower j < upper j := by
    have hh := (hW j).1
    have hg : (0 : ℤ) < minimum := by exact_mod_cast hMin
    dsimp only [upper]
    omega
  have hBU (j : Fin d) : upper j ≤ ambient.upper j - extra j := by
    have h := (hNested j).2.2
    dsimp only [extra]
    omega
  have hPhase (j : Fin d) (t : ℤ) : Int.ModEq (M : ℤ) (f j t) t := by
    by_cases h : upper j ≤ t
    · simpa only [f, if_pos h, add_zero] using
        (Int.ModEq.refl t).add (Int.modEq_zero_iff_dvd.mpr (hDvd j))
    · simp only [f, if_neg h, add_zero, Int.ModEq.refl]
  have hMono (j : Fin d) : StrictMono (f j) := by
    intro t u htu
    have hh := hExtra j
    change t + (if upper j ≤ t then extra j else 0) < u + (if upper j ≤ u then extra j else 0)
    split_ifs <;> omega
  have hLower (j : Fin d) (t : ℤ) (ht : t ≤ physical.lower j) : f j t = t := by
    have h : ¬ upper j ≤ t := fun hh => not_le_of_gt (hPL j) (hh.trans ht)
    simp only [f, if_neg h, add_zero]
  have hUpper (j : Fin d) (t : ℤ) (ht : upper j ≤ t) : f j t = t + physical.upper j - upper j := by
    simp only [f, if_pos ht, extra]
    omega
  refine ⟨⟨base, hole, f, hMono, ?_, hPhase, ?_, ?_, ?_, ?_, ?_, ?_, hLower, hUpper⟩⟩
  · intro j t
    have h := (hPhase j (t + 1)).sub (hPhase j t)
    change Int.ModEq (M : ℤ) (f j (t + 1) - f j t) 1
    simpa only [add_sub_cancel_left] using h
  · apply HalfOpenLatticeBox.ext <;> funext j
    · exact hLower j (ambient.lower j) (hNested j).1
    · change f j (ambient.upper j - extra j) = ambient.upper j
      rw [hUpper _ _ (hBU j)]
      dsimp only [extra]
      omega
  · apply HalfOpenLatticeBox.ext <;> funext j
    · exact hLower j _ le_rfl
    · change f j (upper j) = physical.upper j
      rw [hUpper _ _ le_rfl]
      omega
  · exact fun j => ⟨(hNested j).1, (hPL j).le, hBU j⟩
  · intro j
    have h := hW j
    change (minimum : ℤ) ≤ physical.lower j + small j - physical.lower j ∧
      physical.lower j + small j - physical.lower j < ((minimum + (M : ℕ) : ℕ) : ℤ)
    push_cast
    omega
  · intro j
    rfl
  · intro j
    change ambient.upper j - extra j - upper j = ambient.upper j - physical.upper j
    dsimp only [extra]
    omega

end ContinuousRectangleTilings
