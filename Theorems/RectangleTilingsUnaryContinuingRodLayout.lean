import Theorems.RectangleTilingsUnaryParkingGeometry
import Theorems.RectangleTilingsConstructedPositiveSingleMove

/-!
# Actual continuing rods during one parking move

The unchanged ports provide the rod catalogue at this slot. Every
rod keeps its literal normal interval, and the two transverse
directions supply its bounded widths and wall clearance.
-/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking

open scoped Classical

private def spareAxis (x y : Fin 3) : Fin 3 :=
  if 0 ≠ x ∧ 0 ≠ y then 0 else if 1 ≠ x ∧ 1 ≠ y then 1 else 2

private theorem spareAxis_ne (x y : Fin 3) : spareAxis x y ≠ x ∧ spareAxis x y ≠ y := by
  fin_cases x <;> fin_cases y <;> decide

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
  {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
  {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}
  (R : FixedRunParking M movie ambient I source J obstacle gap margin)

theorem unary_continuingRodLayout {p : ι} (hp : p ∈ I)
    {r : CollectorPhaseGroup M} {pad : ℕ} (W : SelectedLiteralPhaseWindow ambient r pad)
    (minimum width reach clearance separation : ℕ)
    (hPad : pad + (M : ℕ) + reach ≤ clearance) (hClear : 0 < clearance)
    (hLate : clearance ≤ margin) (hGap : separation ≤ gap)
    (hNest : ∀ q ∈ I, (source q).footprint.IsNestedIn ambient)
    (hMinimum : ∀ q ∈ I, ∀ j, (minimum : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j)
    (hWidth : ∀ q ∈ I, ∀ j ≠ (source q).normal,
      (source q).footprint.upper j - (source q).footprint.lower j ≤ (width : ℤ))
    (hSpan : ∀ q ∈ I, ((pad + (M : ℕ) : ℕ) : ℤ) ≤
      (source q).footprint.upper r.1 - (source q).footprint.lower r.1)
    (hTransverse : ∀ q ∈ I, ∀ j ≠ (source q).normal,
      ambient.lower j + (clearance : ℤ) ≤ (source q).footprint.lower j ∧
      (source q).footprint.upper j + (clearance : ℤ) ≤ ambient.upper j)
    (hNormal : ∀ q ∈ I,
      let n := (source q).normal
      let B := (source q).footprint
      (B.lower n = ambient.lower n ∨ (clearance : ℤ) ≤ B.lower n - ambient.lower n) ∧
      (B.upper n = ambient.upper n ∨ (clearance : ℤ) ≤ ambient.upper n - B.upper n))
    (hNonspan : ∀ q ∈ I, let n := (source q).normal
      ambient.lower n < (source q).footprint.lower n ∨ (source q).footprint.upper n < ambient.upper n)
    (hStart : (I : Set ι).Pairwise fun u v => (source u).footprint.SeparatedBy (source v).footprint (separation : ℤ))
    (active : Finset κ) (hActive : active ⊆ J)
    (hObstacle : ∀ q ∈ I, ∀ j ∈ active, (source q).footprint.SeparatedBy (obstacle j) (separation : ℤ)) :
    let live := I.erase p
    let k := unaryOrder I p
    let raw := fun q => (R.state (unaryOrder I) k q).footprint
    let own := fun q => (source q).normal
    let helper := fun q => spareAxis (own q) r.1
    (∀ q ∈ live, (raw q).IsNestedIn ambient) ∧
    (∀ q ∈ live, ∀ j, (minimum : ℤ) ≤ (raw q).upper j - (raw q).lower j) ∧
    (∀ q ∈ live, (M : ℤ) ∣ (raw q).upper (own q) - (raw q).lower (own q)) ∧
    (∀ q ∈ live, ∀ j ≠ own q, (raw q).upper j - (raw q).lower j ≤ (width : ℤ)) ∧
    (∀ q ∈ live, helper q ≠ own q ∧ helper q ≠ r.1 ∧
      ambient.lower (helper q) < (raw q).lower (helper q) ∧ (raw q).upper (helper q) < ambient.upper (helper q)) ∧
    (∀ q ∈ live, ∀ j ≠ r.1, ambient.lower j < (raw q).lower j ∨ (raw q).upper j < ambient.upper j) ∧
    (∀ q ∈ live, ∀ j ≠ r.1,
      ((raw q).lower j = ambient.lower j ∨ (clearance : ℤ) ≤ (raw q).lower j - ambient.lower j) ∧
      ((raw q).upper j = ambient.upper j ∨ (clearance : ℤ) ≤ ambient.upper j - (raw q).upper j)) ∧
    (∀ q ∈ live, (raw q).lower r.1 < W.finish ∧ W.start < (raw q).upper r.1) ∧
    (∀ q ∈ live, (raw q).lower r.1 ≤ W.start ∨ (reach : ℤ) ≤ (raw q).lower r.1 - W.start) ∧
    (∀ q ∈ live, W.finish ≤ (raw q).upper r.1 ∨ (reach : ℤ) ≤ W.finish - (raw q).upper r.1) ∧
    ((live : Set ι).Pairwise fun u v => (raw u).SeparatedBy (raw v) (separation : ℤ)) ∧
    (∀ q ∈ live, (raw q).SeparatedBy (source p).footprint (separation : ℤ) ∧
      (raw q).SeparatedBy (R.parked p).footprint (separation : ℤ)) ∧
    (∀ q ∈ live, ∀ j ∈ active, (raw q).SeparatedBy (obstacle j) (separation : ℤ)) := by
  intro live k raw own helper
  have mem (q : ι) (hq : q ∈ live) : q ≠ p ∧ q ∈ I := Finset.mem_erase.mp hq
  have geometry (q : ι) (hq : q ∈ live) :=
    R.unary_state_literal_geometry k q (mem q hq).2 clearance hLate (hNest q (mem q hq).2) (hTransverse q (mem q hq).2)
  have window (q : ι) (hq : q ∈ live) :=
    R.unary_state_for_phaseWindow k q (mem q hq).2 W reach clearance hLate hPad
      (hNest q (mem q hq).2) (hSpan q (mem q hq).2) (hTransverse q (mem q hq).2) (hNormal q (mem q hq).2)
  have near := Int.ofNat_le.mpr hGap
  have guards : (I : Set ι).Pairwise fun u v => (raw u).SeparatedBy (raw v) (separation : ℤ) := by
    intro u hu v hv hne
    by_cases hu' : unaryOrder I u < k <;> by_cases hv' : unaryOrder I v < k
    · simpa only [raw, state, if_pos hu', if_pos hv'] using (R.separated hu hv hne).lower_gap near
    · simpa only [raw, state, if_pos hu', if_neg hv'] using (R.clears_sources u hu v hv).lower_gap near
    · obtain ⟨j, hj⟩ := (R.clears_sources v hv u hu).lower_gap near
      have h : (source u).footprint.SeparatedBy (R.parked v).footprint (separation : ℤ) := ⟨j, hj.symm⟩
      simpa only [raw, state, if_neg hu', if_pos hv'] using h
    · simpa only [raw, state, if_neg hu', if_neg hv'] using hStart hu hv hne
  have hKeep (q : ι) (hq : q ∈ live) (j : κ) (hj : j ∈ active) :
      (raw q).SeparatedBy (obstacle j) (separation : ℤ) := by
    by_cases h : unaryOrder I q < k
    · simpa only [raw, state, if_pos h] using (R.clears_obstacles q (mem q hq).2 j (hActive hj)).lower_gap near
    · simpa only [raw, state, if_neg h] using hObstacle q (mem q hq).2 j hj
  have hClearZ := Int.ofNat_lt.mpr hClear
  refine ⟨fun q hq => (geometry q hq).1, ?_, fun q hq => (geometry q hq).2.2.2.1, ?_, ?_, ?_, ?_,
    (fun q hq => (window q hq).1), (fun q hq => (window q hq).2.1), (fun q hq => (window q hq).2.2),
    ?_, ?_, hKeep⟩
  · intro q hq j
    change (minimum : ℤ) ≤ (R.state (unaryOrder I) k q).footprint.upper j - (R.state (unaryOrder I) k q).footprint.lower j
    rw [R.unary_state_width k q j]
    exact hMinimum q (mem q hq).2 j
  · intro q hq j hj
    change (R.state (unaryOrder I) k q).footprint.upper j - (R.state (unaryOrder I) k q).footprint.lower j ≤ (width : ℤ)
    rw [R.unary_state_width k q j]
    exact hWidth q (mem q hq).2 j hj
  · intro q hq
    obtain ⟨ho, hr⟩ := spareAxis_ne (own q) r.1
    have hw := (geometry q hq).2.2.2.2 (helper q) ho
    change ambient.lower (helper q) + (clearance : ℤ) ≤ (raw q).lower (helper q) ∧
      (raw q).upper (helper q) + (clearance : ℤ) ≤ ambient.upper (helper q) at hw
    exact ⟨ho, hr, by omega, by omega⟩
  · intro q hq j _
    by_cases hj : j = own q
    · subst j
      have hn := hNonspan q (mem q hq).2
      have hl : (raw q).lower (own q) = (source q).footprint.lower (own q) := (geometry q hq).2.1
      have hu : (raw q).upper (own q) = (source q).footprint.upper (own q) := (geometry q hq).2.2.1
      rw [hl, hu]
      exact hn
    · have hz := (geometry q hq).2.2.2.2 j hj
      change ambient.lower j + (clearance : ℤ) ≤ (raw q).lower j ∧
        (raw q).upper j + (clearance : ℤ) ≤ ambient.upper j at hz
      exact Or.inl (by omega)
  · intro q hq j _
    by_cases hj : j = own q
    · subst j
      have hl : (raw q).lower (own q) = (source q).footprint.lower (own q) := (geometry q hq).2.1
      have hu : (raw q).upper (own q) = (source q).footprint.upper (own q) := (geometry q hq).2.2.1
      rw [hl, hu]
      exact hNormal q (mem q hq).2
    · have hz := (geometry q hq).2.2.2.2 j hj
      change ambient.lower j + (clearance : ℤ) ≤ (raw q).lower j ∧
        (raw q).upper j + (clearance : ℤ) ≤ ambient.upper j at hz
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  · intro u hu v hv hne
    exact guards (mem u hu).2 (mem v hv).2 hne
  · intro q hq
    have he := (R.unary_state_readback k p hp rfl).1
    have hs := guards (mem q hq).2 hp (mem q hq).1
    change (raw q).SeparatedBy (R.state (unaryOrder I) k p).footprint (separation : ℤ) at hs
    rw [he] at hs
    obtain ⟨j, hj⟩ := (R.unary_destination_guard k hp (mem q hq).2 (mem q hq).1.symm).lower_gap near
    exact ⟨hs, ⟨j, hj.symm⟩⟩

end ContinuousRectangleTilings.FixedRunParking
