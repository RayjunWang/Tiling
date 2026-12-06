import Theorems.RectangleTilingsReservedUnaryParkingSlot

/-! A parked line from an earlier event can remain at its actual location
while a later source is moved. Its normal endpoints and its helper axis
give the same stationary estimates as a waiting source in that move. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

def continuingHelperAxis (own target : Fin 3) : Fin 3 :=
  if 0 ≠ own ∧ 0 ≠ target then 0 else if 1 ≠ own ∧ 1 ≠ target then 1 else 2

theorem continuingHelperAxis_ne (own target : Fin 3) :
    continuingHelperAxis own target ≠ own ∧ continuingHelperAxis own target ≠ target := by
  fin_cases own <;> fin_cases target <;> decide

structure StationaryUnaryRod {M : ℕ+} {movie : Fin 4} (A : HalfOpenLatticeBox 3)
    (X : PeriodicMovieClip M movie) (minimum rawBound clearance : ℕ) : Prop where
  nested : X.footprint.IsNestedIn A
  minWidth : ∀ j, (minimum : ℤ) ≤ X.footprint.upper j - X.footprint.lower j
  maxWidth : ∀ j ≠ X.normal, X.footprint.upper j - X.footprint.lower j ≤ (rawBound : ℤ)
  transverse : ∀ j ≠ X.normal,
    A.lower j + (clearance : ℤ) ≤ X.footprint.lower j ∧
    X.footprint.upper j + (clearance : ℤ) ≤ A.upper j
  normal :
    (X.footprint.lower X.normal = A.lower X.normal ∨
      (clearance : ℤ) ≤ X.footprint.lower X.normal - A.lower X.normal) ∧
    (X.footprint.upper X.normal = A.upper X.normal ∨
      (clearance : ℤ) ≤ A.upper X.normal - X.footprint.upper X.normal)
  nonspan : A.lower X.normal < X.footprint.lower X.normal ∨ X.footprint.upper X.normal < A.upper X.normal

namespace StationaryUnaryRod

variable {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
  {X : PeriodicMovieClip M movie} {minimum rawBound clearance : ℕ}
  (L : StationaryUnaryRod A X minimum rawBound clearance)

include L

theorem walls (j : Fin 3) :
    (X.footprint.lower j = A.lower j ∨ (clearance : ℤ) ≤ X.footprint.lower j - A.lower j) ∧
    (X.footprint.upper j = A.upper j ∨ (clearance : ℤ) ≤ A.upper j - X.footprint.upper j) := by
  by_cases hj : j = X.normal
  · subst j
    exact L.normal
  · obtain ⟨hl, hu⟩ := L.transverse j hj
    exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

theorem helper (target : Fin 3) (hClearance : 0 < clearance) :
    let j := continuingHelperAxis X.normal target
    j ≠ X.normal ∧ j ≠ target ∧ A.lower j < X.footprint.lower j ∧ X.footprint.upper j < A.upper j := by
  dsimp only
  obtain ⟨hn, ht⟩ := continuingHelperAxis_ne X.normal target
  obtain ⟨hl, hu⟩ := L.transverse _ hn
  have hp : 0 < (clearance : ℤ) := Int.ofNat_lt.mpr hClearance
  exact ⟨hn, ht, by omega, by omega⟩

theorem nonspanning (hClearance : 0 < clearance) (j : Fin 3) :
    A.lower j < X.footprint.lower j ∨ X.footprint.upper j < A.upper j := by
  by_cases hj : j = X.normal
  · rw [hj]
    exact L.nonspan
  · have hp : 0 < (clearance : ℤ) := Int.ofNat_lt.mpr hClearance
    exact Or.inl (lt_of_lt_of_le (by omega) (L.transverse j hj).1)

theorem alignment {r : CollectorPhaseGroup M} {pad : ℕ} (W : SelectedLiteralPhaseWindow A r pad)
    (reach : ℕ) (hEarly : pad + (M : ℕ) + reach ≤ clearance)
    (hMin : 0 < minimum)
    (hContact : X.footprint.lower r.1 = A.lower r.1 ∨ X.footprint.upper r.1 = A.upper r.1 →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ X.footprint.upper r.1 - X.footprint.lower r.1) :
    (X.footprint.lower r.1 < W.finish ∧ W.start < X.footprint.upper r.1) ∧
    (X.footprint.lower r.1 ≤ W.start ∨ (reach : ℤ) ≤ X.footprint.lower r.1 - W.start) ∧
    (W.finish ≤ X.footprint.upper r.1 ∨ (reach : ℤ) ≤ W.finish - X.footprint.upper r.1) := by
  obtain ⟨hl, hu⟩ := L.walls r.1
  by_cases ht : X.footprint.lower r.1 = A.lower r.1 ∨ X.footprint.upper r.1 = A.upper r.1
  · have hc := Int.ofNat_le.mpr hEarly
    exact W.stationary_alignment_ready X.footprint reach L.nested (hContact ht)
      ⟨hl.imp id hc.trans, hu.imp id hc.trans⟩
  · push_neg at ht
    have hL := hl.resolve_left ht.1
    have hU := hu.resolve_left ht.2
    have hDepthLo := W.lowerDepth
    have hDepthHi : A.upper r.1 - W.finish < ((pad + (M : ℕ) : ℕ) : ℤ) := W.upperDepth
    have hWide := (Int.ofNat_lt.mpr hMin).trans_le (L.minWidth r.1)
    have hClear := Int.ofNat_le.mpr hEarly
    push_cast at hClear hDepthLo hDepthHi
    exact ⟨⟨by omega, by omega⟩, Or.inr (by omega), Or.inr (by omega)⟩

theorem paddedCaps {r : CollectorPhaseGroup M} {pad : ℕ} (W : SelectedLiteralPhaseWindow A r pad)
    (E : HalfOpenLatticeBox 3) (growth rim : ℕ)
    (hInner : X.footprint.IsNestedIn E) (hOuter : E.IsNestedIn A)
    (hDepth : pad + (M : ℕ) + growth ≤ clearance) (hRim : rim + growth ≤ clearance)
    (hContact : X.footprint.lower r.1 = A.lower r.1 ∨ X.footprint.upper r.1 = A.upper r.1 →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ X.footprint.upper r.1 - X.footprint.lower r.1)
    (hGrow : ∀ j, X.footprint.lower j - E.lower j < (growth : ℤ) ∧
      E.upper j - X.footprint.upper j < (growth : ℤ)) :
    (∀ j, (E.lower j = A.lower j ∨ (rim : ℤ) ≤ E.lower j - A.lower j) ∧
      (E.upper j = A.upper j ∨ (rim : ℤ) ≤ A.upper j - E.upper j)) ∧
    (∀ j ≠ X.normal, A.lower j + (rim : ℤ) ≤ E.lower j ∧ E.upper j + (rim : ℤ) ≤ A.upper j) ∧
    (((E.upper r.1 ≤ A.lower r.1 ∨ W.start ≤ E.lower r.1) ∨
      E.lower r.1 ≤ A.lower r.1 ∧ W.start ≤ E.upper r.1) ∧
    ((E.upper r.1 ≤ W.finish ∨ A.upper r.1 ≤ E.lower r.1) ∨
      E.lower r.1 ≤ W.finish ∧ A.upper r.1 ≤ E.upper r.1)) := by
  by_cases ht : X.footprint.lower r.1 = A.lower r.1 ∨ X.footprint.upper r.1 = A.upper r.1
  · exact W.paddedContinuingCaps_of_wallClearance X.footprint E X.normal growth rim clearance
      L.nested hInner hOuter hDepth hRim (hContact ht) hGrow L.transverse L.normal.1 L.normal.2
  · push_neg at ht
    have hR : (rim : ℤ) + (growth : ℤ) ≤ clearance := by exact_mod_cast hRim
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have h := L.walls j
      have hw := HalfOpenLatticeBox.expanded_preserves_walls (Int.natCast_nonneg rim)
        L.nested hInner hOuter hGrow (fun k => ⟨(L.walls k).1.imp id hR.trans, (L.walls k).2.imp id hR.trans⟩) j
      exact ⟨hw.2.1.imp id LT.lt.le, hw.2.2.imp id LT.lt.le⟩
    · intro j hj
      have h := L.transverse j hj
      have hg := hGrow j
      omega
    · have hw := L.walls r.1
      have hLo := hw.1.resolve_left ht.1
      have hHi := hw.2.resolve_left ht.2
      have hg := hGrow r.1
      have hd := Int.ofNat_le.mpr hDepth
      have hA := W.lowerDepth
      have hB : A.upper r.1 - W.finish < ((pad + (M : ℕ) : ℕ) : ℤ) := W.upperDepth
      push_cast at hd hA hB
      exact ⟨Or.inl (Or.inr (by omega)), Or.inl (Or.inl (by omega))⟩

end StationaryUnaryRod

namespace FixedRunParking

open scoped Classical

theorem stationaryUnaryRod_state {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin minimum bound clearance : ℕ}
    (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (k : ℕ) (p : ι) (hp : p ∈ I) (hLate : clearance ≤ margin)
    (h : StationaryUnaryRod ambient (source p) minimum bound clearance) :
    StationaryUnaryRod ambient (R.state (unaryOrder I) k p) minimum bound clearance := by
  have hNormal : (R.state (unaryOrder I) k p).normal = (source p).normal := by
    by_cases hk : unaryOrder I p < k
    · simp only [state, if_pos hk, parked, PeriodicMovieClip.translateFootprint]
    · simp only [state, if_neg hk]
  obtain ⟨hNest, hL, hU, _, hTrans⟩ :=
    R.unary_state_literal_geometry k p hp clearance hLate h.nested h.transverse
  refine ⟨hNest, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [R.unary_state_width]
    exact h.minWidth j
  · intro j hj
    rw [R.unary_state_width]
    exact h.maxWidth j (by simpa only [hNormal] using hj)
  · intro j hj
    exact hTrans j (by simpa only [hNormal] using hj)
  · rw [hNormal, hL, hU]
    exact h.normal
  · rw [hNormal, hL, hU]
    exact h.nonspan

end FixedRunParking
end ContinuousRectangleTilings
