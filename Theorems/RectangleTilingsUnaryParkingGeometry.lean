import Theorems.RectangleTilingsUnaryParkingOrder
import Theorems.RectangleTilingsSelectedPhaseStationaryAlignment

/-! Uniform stationary-lane estimates throughout the literal parking
order. Only transverse positions change. The early normal wall gaps
therefore apply at every later move without enlarging the source. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking

open scoped Classical

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
  {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
  {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}

theorem unary_state_width (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (k : ℕ) (p : ι) (j : Fin 3) :
    (R.state (unaryOrder I) k p).footprint.upper j - (R.state (unaryOrder I) k p).footprint.lower j =
      (source p).footprint.upper j - (source p).footprint.lower j := by
  by_cases h : unaryOrder I p < k
  · simpa only [state, if_pos h] using R.parked_width p j
  · simp only [state, if_neg h]

theorem unary_state_literal_geometry (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (k : ℕ) (p : ι) (hp : p ∈ I) (early : ℕ) (hLate : early ≤ margin)
    (hNest : (source p).footprint.IsNestedIn ambient)
    (hTransverse : ∀ j ≠ (source p).normal,
      ambient.lower j + (early : ℤ) ≤ (source p).footprint.lower j ∧
      (source p).footprint.upper j + (early : ℤ) ≤ ambient.upper j) :
    let B := (R.state (unaryOrder I) k p).footprint
    let own := (source p).normal
    B.IsNestedIn ambient ∧
    B.lower own = (source p).footprint.lower own ∧ B.upper own = (source p).footprint.upper own ∧
    (M : ℤ) ∣ B.upper own - B.lower own ∧
    ∀ j ≠ own, ambient.lower j + (early : ℤ) ≤ B.lower j ∧ B.upper j + (early : ℤ) ≤ ambient.upper j := by
  intro B own
  by_cases h : unaryOrder I p < k
  · have hLow : B.lower own = (source p).footprint.lower own := by
      simp only [B, state, if_pos h, parked]
      change R.shift p (source p).normal + (source p).footprint.lower own = (source p).footprint.lower own
      rw [R.normal_fixed p hp, zero_add]
    have hUp : B.upper own = (source p).footprint.upper own := by
      simp only [B, state, if_pos h, parked]
      change R.shift p (source p).normal + (source p).footprint.upper own = (source p).footprint.upper own
      rw [R.normal_fixed p hp, zero_add]
    refine ⟨?_, hLow, hUp, ?_, ?_⟩
    · simpa only [B, state, if_pos h, parked] using R.nested p hp
    · rw [hLow, hUp]
      exact (source p).periodic
    · intro j hj
      have hw := R.transverse_margin p hp j hj
      change ambient.lower j + (margin : ℤ) ≤ (R.parked p).footprint.lower j ∧
        (R.parked p).footprint.upper j + (margin : ℤ) ≤ ambient.upper j at hw
      have hEarly := Int.ofNat_le.mpr hLate
      simp only [B, state, if_pos h]
      exact ⟨by omega, by omega⟩
  · simp only [B, state, if_neg h]
    exact ⟨hNest, trivial, trivial, (source p).periodic, hTransverse⟩

theorem unary_state_for_phaseWindow
    (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (k : ℕ) (p : ι) (hp : p ∈ I)
    {r : CollectorPhaseGroup M} {pad : ℕ} (window : SelectedLiteralPhaseWindow ambient r pad)
    (reach early : ℕ) (hLate : early ≤ margin) (hEarly : pad + (M : ℕ) + reach ≤ early)
    (hNest : (source p).footprint.IsNestedIn ambient)
    (hWidth : ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source p).footprint.upper r.1 - (source p).footprint.lower r.1)
    (hTransverse : ∀ j ≠ (source p).normal,
      ambient.lower j + (early : ℤ) ≤ (source p).footprint.lower j ∧
      (source p).footprint.upper j + (early : ℤ) ≤ ambient.upper j)
    (hNormal :
      let own := (source p).normal
      let B := (source p).footprint
      (B.lower own = ambient.lower own ∨ (early : ℤ) ≤ B.lower own - ambient.lower own) ∧
      (B.upper own = ambient.upper own ∨ (early : ℤ) ≤ ambient.upper own - B.upper own)) :
    let B := (R.state (unaryOrder I) k p).footprint
    (B.lower r.1 < window.finish ∧ window.start < B.upper r.1) ∧
    (B.lower r.1 ≤ window.start ∨ (reach : ℤ) ≤ B.lower r.1 - window.start) ∧
    (window.finish ≤ B.upper r.1 ∨ (reach : ℤ) ≤ window.finish - B.upper r.1) := by
  intro B
  obtain ⟨hB, hLow, hUp, _, hTrans⟩ := R.unary_state_literal_geometry k p hp early hLate hNest hTransverse
  apply window.stationary_alignment_ready B reach hB (by rw [R.unary_state_width k p]; exact hWidth)
  have hEarlyZ := Int.ofNat_le.mpr hEarly
  by_cases he : r.1 = (source p).normal
  · rw [he, hLow, hUp]
    exact ⟨hNormal.1.imp id (hEarlyZ.trans), hNormal.2.imp id (hEarlyZ.trans)⟩
  · have h := hTrans r.1 he
    change ambient.lower r.1 + (early : ℤ) ≤ B.lower r.1 ∧
      B.upper r.1 + (early : ℤ) ≤ ambient.upper r.1 at h
    exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

end ContinuousRectangleTilings.FixedRunParking
