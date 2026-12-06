import Theorems.RectangleTilingsPrivateEndpointGrid
import Theorems.RectangleTilingsSparseRegularEndpointCuts

/-! Interior phased endpoints are actual cuts of the clipped regular grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

theorem regularIntervalCut_modEq_of_lt (start : ℤ) (N C k : ℕ) (hk : k < N / C) :
    regularIntervalCut start N C k ≡ start [ZMOD (C : ℤ)] := by
  rw [regularIntervalCut, if_pos hk]
  have hp : ((k * C : ℕ) : ℤ) ≡ 0 [ZMOD (C : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr (dvd_mul_left C k))
  simpa only [add_zero] using (Int.ModEq.refl start).add hp

theorem regularIntervalCut_exists_of_phase (start x : ℤ) (N C : ℕ) (hC : 0 < C)
    (hPhase : x ≡ start [ZMOD (C : ℤ)]) (hLower : start ≤ x)
    (hUpper : x + (C : ℤ) ≤ start + N) :
    ∃ k ≤ N / C, x = regularIntervalCut start N C k := by
  have hPos : (0 : ℤ) < C := Int.natCast_pos.mpr hC
  have hd : (C : ℤ) ∣ x - start := Int.modEq_zero_iff_dvd.mp
    (by simpa only [sub_self] using hPhase.sub (Int.ModEq.refl start))
  obtain ⟨q, hq⟩ := hd
  have hqNonneg : 0 ≤ q := by
    by_contra! hn
    have hm := mul_neg_of_pos_of_neg hPos hn
    omega
  have hqCast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hqNonneg
  have hMul : (q.toNat + 1) * C ≤ N := by
    apply Int.ofNat_le.mp
    push_cast
    rw [hqCast]
    nlinarith
  have hIndex : q.toNat < N / C := by
    have hh := (Nat.le_div_iff_mul_le hC).mpr hMul
    omega
  refine ⟨q.toNat, hIndex.le, ?_⟩
  rw [regularIntervalCut, if_pos hIndex]
  push_cast
  rw [hqCast, mul_comm]
  omega

theorem regularIntervalCut_window_endpoints (start x : ℤ) (N C : ℕ) (hC : 0 < C)
    (hPhase : x ≡ start [ZMOD (C : ℤ)]) (hLower : start ≤ x)
    (hUpper : x + 2 * (C : ℤ) ≤ start + N) :
    (∃ k ≤ N / C, x = regularIntervalCut start N C k) ∧
      ∃ k ≤ N / C, x + (C : ℤ) = regularIntervalCut start N C k := by
  have hPeriod : (C : ℤ) ≡ 0 [ZMOD (C : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hNextPhase : x + (C : ℤ) ≡ start [ZMOD (C : ℤ)] := by simpa only [add_zero] using hPhase.add hPeriod
  exact ⟨regularIntervalCut_exists_of_phase start x N C hC hPhase hLower (by omega),
    regularIntervalCut_exists_of_phase start (x + C) N C hC hNextPhase (by omega) (by omega)⟩

theorem HasRegularEndpoints.lower_modEq {d C : ℕ} {ambient source : HalfOpenLatticeBox d}
    (h : HasRegularEndpoints ambient C source) (hC : 0 < C)
    (hPositive : ∀ j, source.lower j < source.upper j) (j : Fin d) :
    source.lower j ≡ ambient.lower j [ZMOD (C : ℤ)] := by
  obtain ⟨l, hl, r, hr, hL, hU⟩ := h j
  have hLt : regularIntervalCut (ambient.lower j) (regularBoxWidth ambient j) C l <
      regularIntervalCut (ambient.lower j) (regularBoxWidth ambient j) C r := by rw [← hL, ← hU]; exact hPositive j
  have hlr : l < r := by
    by_contra! hn
    have hm := (regularIntervalCut_strictMonoOn (ambient.lower j) (regularBoxWidth ambient j) C hC).monotoneOn hr hl hn
    omega
  rw [hL]
  exact regularIntervalCut_modEq_of_lt _ _ _ _ (hlr.trans_le hr)

end ContinuousRectangleTilings
