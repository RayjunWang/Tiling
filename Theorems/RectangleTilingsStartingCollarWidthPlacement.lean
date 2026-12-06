import Theorems.RectangleTilingsStartingCollarProjectedWrapper
import Theorems.RectangleTilingsEndpointAvoidance

/-! Periodic collar widths with count-independent clearance from actual native cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

/-- Choose the three new oriented endpoints of the collar as literal
periodic offsets. The two free extensions use the same x offset. -/
theorem exists_wrapperWidths_avoiding
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (M : ℕ+) (fat K : ℕ)
    (levels : Fin 3 → Finset ℤ) (need : Fin 3 → ℕ)
    (hCount : ∀ j, (levels j).card ≤ K) :
    ∃ C : StartingColumnCollar,
      C.anchor = a ∧ C.reflected = s ∧ C.footprintWidth = f ∧ C.carrierWidth = L ∧
      C.extensionWidth 0 = C.extensionWidth 1 ∧
      let delta (j : Fin 3) := (![C.extensionWidth 0, C.collarWidth 0, C.collarWidth 1] : Fin 3 → ℕ) j
      (∀ j, need j ≤ delta j ∧ delta j < need j + endpointAvoidanceWidth K M fat ∧ (M : ℕ) ∣ delta j) ∧
      (∀ j p, p ∈ levels j →
        (fat : ℤ) < |physicalChartCut a s j ((f j : ℤ) + delta j) - p|) := by
  classical
  let pull (j : Fin 3) (p : ℤ) := if s j then a j - p else p - a j
  let pullLevels (j : Fin 3) := (levels j).image (pull j)
  have result (j : Fin 3) : ∃ n : ℕ,
      need j ≤ n ∧ n < need j + endpointAvoidanceWidth K M fat ∧ (M : ℕ) ∣ n ∧
      ∀ p ∈ levels j, (fat : ℤ) < |physicalChartCut a s j ((f j : ℤ) + n) - p| := by
    obtain ⟨z, hLo, hHi, hMod, hGap⟩ := exists_residueCorrect_avoiding_endpoints (pullLevels j) K M fat
      ((f j : ℤ) + need j) (f j) (Finset.card_image_le.trans (hCount j)) M.pos
    let n := (z - (f j : ℤ)).toNat
    have hn : (n : ℤ) = z - (f j : ℤ) := Int.toNat_of_nonneg (by omega)
    have hD : (M : ℤ) ∣ (n : ℤ) := by
      rw [hn]
      apply Int.modEq_zero_iff_dvd.mp
      simpa only [sub_self] using hMod.sub (Int.ModEq.refl (f j : ℤ))
    refine ⟨n, by omega, by omega, Int.natCast_dvd_natCast.mp hD, ?_⟩
    intro p hp
    have h := hGap (pull j p) (Finset.mem_image_of_mem _ hp)
    rw [show (f j : ℤ) + n = z by omega]
    cases hs : s j
    · simpa only [pull, physicalChartCut, hs, Bool.false_eq_true, if_false, sub_sub_eq_add_sub, add_comm] using h
    · simp only [pull, physicalChartCut, hs, if_true] at h ⊢
      rwa [show a j - z - p = -(z - (a j - p)) by ring, abs_neg]
  choose n hLo hHi hDiv hSep using result
  let C : StartingColumnCollar := ⟨a, s, f, L, ![n 1, n 2], fun _ => n 0⟩
  refine ⟨C, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hN (j : Fin 3) :
      (![C.extensionWidth 0, C.collarWidth 0, C.collarWidth 1] : Fin 3 → ℕ) j = n j := by
    fin_cases j <;> rfl
  refine ⟨?_, ?_⟩
  · intro j
    simp only [hN j]
    exact ⟨hLo j, hHi j, hDiv j⟩
  · intro j p hp
    simpa only [hN j] using hSep j p hp

end ContinuousRectangleTilings.StartingColumnCollar
