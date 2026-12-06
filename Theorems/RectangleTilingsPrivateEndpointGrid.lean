import Theorems.RectangleTilingsPrivateMarginPhases

/-! A fat endpoint grid for actual source cuts, phased private columns and the opposite spine endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

theorem regularIntervalCut_gap_of_lt (start : ℤ) (N C l r : ℕ) (hC : 0 < C)
    (hl : l ≤ N / C) (hr : r ≤ N / C)
    (hLt : regularIntervalCut start N C l < regularIntervalCut start N C r) :
    (C : ℤ) ≤ regularIntervalCut start N C r - regularIntervalCut start N C l := by
  have hMono := (regularIntervalCut_strictMonoOn start N C hC).monotoneOn
  have hlr : l < r := by
    by_contra! hle
    exact (not_lt_of_ge (hMono hr hl hle)) hLt
  have hWidth := (regularIntervalCut_width start N C l hC (hlr.trans_le hr)).1
  have hStep := hMono (by omega : l + 1 ≤ N / C) hr (by omega : l + 1 ≤ r)
  omega

namespace PrivateWrapper

theorem privateEndpointLevels_gap (start : ℤ) (N step margin : ℕ) (hStep : 0 < step)
    (hN : 7 * step ≤ N) (hMargin : step ≤ margin) (hRoom : 2 * margin ≤ N)
    (hPhase₁ : ∀ k : ℤ, (step : ℤ) ≤ |(margin : ℤ) - k * ((7 * step : ℕ) : ℤ)|)
    (hPhase₂ : ∀ k : ℤ, (step : ℤ) ≤ |(N : ℤ) - margin - k * ((7 * step : ℕ) : ℤ)|)
    (hPhase₃ : ∀ k : ℤ, (step : ℤ) ≤ |(N : ℤ) - 2 * (margin : ℤ) - k * ((7 * step : ℕ) : ℤ)|)
    (levels : Finset ℤ)
    (hTag : ∀ x ∈ levels,
      (∃ k ≤ N / (7 * step), x = regularIntervalCut start N (7 * step) k) ∨
      (x ≡ start + margin [ZMOD ((7 * step : ℕ) : ℤ)] ∧
        start + margin ≤ x ∧ x ≤ start + N - margin) ∨ x = start + N - margin) :
    ∀ x y, x ∈ levels → y ∈ levels → x < y → (step : ℤ) ≤ y - x := by
  have hMesh : 0 < 7 * step := by omega
  have hMarginInt : (step : ℤ) ≤ margin := Int.ofNat_le.mpr hMargin
  have hRoomInt : 2 * (margin : ℤ) ≤ N := by exact_mod_cast hRoom
  have phase_form (x : ℤ) (hx : x ≡ start + margin [ZMOD ((7 * step : ℕ) : ℤ)]) :
      ∃ k : ℤ, x = start + margin + k * ((7 * step : ℕ) : ℤ) := by
    have hd : ((7 * step : ℕ) : ℤ) ∣ x - (start + margin) :=
      Int.modEq_zero_iff_dvd.mp (by simpa only [sub_self] using hx.sub (Int.ModEq.refl (start + margin)))
    obtain ⟨k, hk⟩ := hd
    rw [mul_comm] at hk
    exact ⟨k, by omega⟩
  have source_private (k : ℕ) (hk : k ≤ N / (7 * step)) (x : ℤ)
      (hx : x ≡ start + margin [ZMOD ((7 * step : ℕ) : ℤ)])
      (hBounds : start + margin ≤ x ∧ x ≤ start + N - margin) :
      (step : ℤ) ≤ |x - regularIntervalCut start N (7 * step) k| := by
    by_cases hIndex : k < N / (7 * step)
    · obtain ⟨q, hq⟩ := phase_form x hx
      rw [regularIntervalCut, if_pos hIndex, hq]
      have he : start + (margin : ℤ) + q * ((7 * step : ℕ) : ℤ) - (start + ((k * (7 * step) : ℕ) : ℤ)) =
          (margin : ℤ) - ((k : ℤ) - q) * ((7 * step : ℕ) : ℤ) := by push_cast; ring
      rw [he]
      exact hPhase₁ _
    · rw [regularIntervalCut, if_neg hIndex, abs_of_nonpos (by omega : x - (start + (N : ℤ)) ≤ 0)]
      omega
  have source_right (k : ℕ) (hk : k ≤ N / (7 * step)) :
      (step : ℤ) ≤ |start + N - margin - regularIntervalCut start N (7 * step) k| := by
    by_cases hIndex : k < N / (7 * step)
    · rw [regularIntervalCut, if_pos hIndex]
      have he : start + (N : ℤ) - margin - (start + ((k * (7 * step) : ℕ) : ℤ)) =
          (N : ℤ) - margin - (k : ℤ) * ((7 * step : ℕ) : ℤ) := by push_cast; ring
      rw [he]
      exact hPhase₂ _
    · rw [regularIntervalCut, if_neg hIndex]
      have he : start + (N : ℤ) - margin - (start + (N : ℤ)) = -(margin : ℤ) := by ring
      rw [he, abs_neg, abs_of_nonneg (Int.natCast_nonneg margin)]
      exact hMarginInt
  have private_right (x : ℤ) (hx : x ≡ start + margin [ZMOD ((7 * step : ℕ) : ℤ)]) :
      (step : ℤ) ≤ |start + N - margin - x| := by
    obtain ⟨q, hq⟩ := phase_form x hx
    rw [hq]
    have he : start + (N : ℤ) - margin - (start + margin + q * ((7 * step : ℕ) : ℤ)) =
        (N : ℤ) - 2 * (margin : ℤ) - q * ((7 * step : ℕ) : ℤ) := by ring
    rw [he]
    exact hPhase₃ _
  intro x y hx hy hxy
  have hAbs : |y - x| = y - x := abs_of_pos (sub_pos.mpr hxy)
  rcases hTag x hx with ⟨l, hl, rfl⟩ | ⟨hxP, hxB⟩ | rfl <;>
    rcases hTag y hy with ⟨r, hr, rfl⟩ | ⟨hyP, hyB⟩ | rfl
  · have hh := regularIntervalCut_gap_of_lt start N (7 * step) l r hMesh hl hr hxy
    have hSmall : (step : ℤ) ≤ ((7 * step : ℕ) : ℤ) := by exact_mod_cast (by omega : step ≤ 7 * step)
    exact hSmall.trans hh
  · simpa only [hAbs] using source_private l hl y hyP hyB
  · simpa only [hAbs] using source_right l hl
  · have hh := source_private r hr x hxP hxB
    rw [abs_sub_comm] at hh
    simpa only [hAbs] using hh
  · have hd : ((7 * step : ℕ) : ℤ) ∣ y - x := Int.modEq_zero_iff_dvd.mp
        (by simpa only [sub_self] using (hyP.trans hxP.symm).sub (Int.ModEq.refl x))
    have hh := Int.le_of_dvd (sub_pos.mpr hxy) hd
    have hSmall : (step : ℤ) ≤ ((7 * step : ℕ) : ℤ) := by exact_mod_cast (by omega : step ≤ 7 * step)
    exact hSmall.trans hh
  · simpa only [hAbs] using private_right x hxP
  · have hh := source_right r hr
    rw [abs_sub_comm] at hh
    simpa only [hAbs] using hh
  · have hh := private_right y hyP
    rw [abs_sub_comm] at hh
    simpa only [hAbs] using hh
  · exact (lt_irrefl _ hxy).elim

theorem exists_private_endpoint_grid (step base N : ℕ) (hStep : 0 < step) (hBase : step ≤ base)
    (hRoom : 2 * (base + 2 * (7 * step)) ≤ N) :
    ∃ margin : ℕ, base ≤ margin ∧ margin ≤ base + 2 * (7 * step) ∧
      ∀ (start : ℤ) (source privateCuts : Finset ℤ),
      (∀ x ∈ source, ∃ k ≤ N / (7 * step), x = regularIntervalCut start N (7 * step) k) →
      (∀ x ∈ privateCuts, x ≡ start + margin [ZMOD ((7 * step : ℕ) : ℤ)] ∧
        start + margin ≤ x ∧ x ≤ start + N - margin) →
      ∃ levels : Finset ℤ, start ∈ levels ∧ start + N ∈ levels ∧ start + N - margin ∈ levels ∧
        source ⊆ levels ∧ privateCuts ⊆ levels ∧ levels.card ≤ source.card + privateCuts.card + 3 ∧
        ∀ x y, x ∈ levels → y ∈ levels → x < y → (step : ℤ) ≤ y - x := by
  classical
  obtain ⟨margin, hLower, hUpper, hPhase₁, hPhase₂, hPhase₃⟩ := exists_private_margin_phase step base hStep (N : ℤ)
  refine ⟨margin, hLower, hUpper, fun start source privateCuts hSource hPrivate => ?_⟩
  let levels := insert start (insert (start + (N : ℤ)) (insert (start + (N : ℤ) - margin) (source ∪ privateCuts)))
  have hMesh : 0 < 7 * step := by omega
  have hN : 7 * step ≤ N := by omega
  have hCard : levels.card ≤ source.card + privateCuts.card + 3 := by
    have h₁ := Finset.card_insert_le start (insert (start + (N : ℤ)) (insert (start + (N : ℤ) - margin) (source ∪ privateCuts)))
    have h₂ := Finset.card_insert_le (start + (N : ℤ)) (insert (start + (N : ℤ) - margin) (source ∪ privateCuts))
    have h₃ := Finset.card_insert_le (start + (N : ℤ) - margin) (source ∪ privateCuts)
    have h₄ := Finset.card_union_le source privateCuts
    dsimp only [levels]
    omega
  refine ⟨levels, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
    ?_, ?_, hCard, ?_⟩
  · intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))
  · intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)))
  · apply privateEndpointLevels_gap start N step margin hStep hN (hBase.trans hLower) (by omega)
      hPhase₁ hPhase₂ hPhase₃ levels
    intro x hx
    rcases Finset.mem_insert.mp hx with he | hx
    · exact Or.inl ⟨0, Nat.zero_le _, he.trans (regularIntervalCut_start start N (7 * step) hMesh hN).symm⟩
    rcases Finset.mem_insert.mp hx with he | hx
    · exact Or.inl ⟨N / (7 * step), le_rfl, he.trans (regularIntervalCut_end start N (7 * step)).symm⟩
    rcases Finset.mem_insert.mp hx with he | hx
    · exact Or.inr (Or.inr he)
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Or.inl (hSource x hx)
    · exact Or.inr (Or.inl (hPrivate x hx))

end PrivateWrapper
end ContinuousRectangleTilings

