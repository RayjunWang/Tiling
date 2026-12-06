import Theorems.RectangleTilingsFiniteCutCompression
import Theorems.RectangleTilingsEndpointAvoidance

/-! Put the excess width of a room into a finite set of periodic interior jumps. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def capRoomJumps {ι : Type} (I : Finset ι) (cut stretch : ι → ℤ) (u : ℤ) : ℤ :=
  ∑ p ∈ I, if cut p < u then stretch p else 0

theorem capRoomJumps_mono {ι : Type} (I : Finset ι) (cut stretch : ι → ℤ)
    (hShift : ∀ p ∈ I, 0 ≤ stretch p) : Monotone (capRoomJumps I cut stretch) := by
  intro u v huv
  apply Finset.sum_le_sum
  intro p hp
  by_cases h : cut p < u
  · rw [if_pos h, if_pos (h.trans_le huv)]
  · rw [if_neg h]
    split_ifs
    · exact hShift p hp
    · exact le_rfl

theorem capRoomJumps_periodic {ι : Type} (I : Finset ι) (cut stretch : ι → ℤ)
    (M : ℤ) (hShift : ∀ p ∈ I, M ∣ stretch p) (u : ℤ) : M ∣ capRoomJumps I cut stretch u := by
  apply Finset.dvd_sum
  intro p hp
  split_ifs
  · exact hShift p hp
  · exact dvd_zero _

theorem capRoomJumps_width {ι : Type} (I : Finset ι) (cut stretch : ι → ℤ) {u v : ℤ} (huv : u ≤ v) :
    capRoomJumps I cut stretch v - capRoomJumps I cut stretch u =
      ∑ p ∈ I, if u ≤ cut p ∧ cut p < v then stretch p else 0 := by
  rw [capRoomJumps, capRoomJumps, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hu : cut p < u
  · have hv := hu.trans_le huv
    simp [hu, hv, not_le.mpr hu]
  · by_cases hv : cut p < v
    · simp [hu, hv, le_of_not_gt hu]
    · simp [hu, hv]

/-- Redistribute the extra room between two protected cuts, preserving every
original cut and the period on every lattice coordinate. -/
theorem exists_capRoomStretch {ι : Type} (I : Finset ι) (cut jump : ι → ℤ)
    (M : ℕ+) (f : ℤ → ℤ) (hf : StrictMono f) (hM : ∀ u, f u ≡ u [ZMOD (M : ℤ)])
    (low high : ℤ) (hRoom : low < high)
    (hJump : ∀ p ∈ I, low ≤ cut p ∧ cut p < high ∧ 0 ≤ jump p ∧ (M : ℤ) ∣ jump p)
    (hTotal : ∑ p ∈ I, jump p ≤ f high - f low - (high - low)) :
    ∃ g : ℤ → ℤ, StrictMono g ∧ (∀ u, g u ≡ u [ZMOD (M : ℤ)]) ∧
      (∀ u, u ≤ low ∨ high ≤ u → g u = f u) ∧
      (∀ u v, low ≤ u → u ≤ v → v < high →
        g v - g u = (v - u) + ∑ p ∈ I, if u ≤ cut p ∧ cut p < v then jump p else 0) := by
  let shift := f low - low
  let live (u : ℤ) := u + shift + capRoomJumps I cut jump u
  let g (u : ℤ) := if low < u ∧ u < high then live u else f u
  have hLt : StrictMono live := by
    intro u v huv
    have hj := capRoomJumps_mono I cut jump (fun p hp => (hJump p hp).2.2.1) huv.le
    dsimp only [live]
    omega
  have hAtLow : live low = f low := by
    have h := Finset.sum_eq_zero (s := I) (f := fun p => if cut p < low then jump p else 0)
      (fun p hp => if_neg (not_lt_of_ge (hJump p hp).1))
    change capRoomJumps I cut jump low = 0 at h
    dsimp only [live, shift]
    omega
  have hAtHigh : live high ≤ f high := by
    have h := Finset.sum_congr (s₁ := I) (s₂ := I) rfl
      (f := fun p => if cut p < high then jump p else 0) (g := jump)
      (fun p hp => if_pos (hJump p hp).2.1)
    change capRoomJumps I cut jump high = ∑ p ∈ I, jump p at h
    dsimp only [live, shift]
    omega
  have hEdge (u : ℤ) (hu : u ≤ low ∨ high ≤ u) : g u = f u := by
    have hOut : ¬ (low < u ∧ u < high) := by rcases hu with hu | hu <;> omega
    exact if_neg hOut
  have hInner (u : ℤ) (hl : low ≤ u) (hu : u < high) : g u = live u := by
    rcases hl.eq_or_lt with h | h
    · rw [← h, hEdge low (Or.inl le_rfl), hAtLow]
    · exact if_pos ⟨h, hu⟩
  have hMono : StrictMono g := by
    intro u v huv
    by_cases hu : low < u ∧ u < high
    · by_cases hv : low < v ∧ v < high
      · rw [hInner u hu.1.le hu.2, hInner v hv.1.le hv.2]
        exact hLt huv
      · have hV : high ≤ v := by omega
        rw [hInner u hu.1.le hu.2, hEdge v (Or.inr hV)]
        exact (hLt hu.2).trans_le (hAtHigh.trans (hf.monotone hV))
    · by_cases hv : low < v ∧ v < high
      · have hU : u ≤ low := by omega
        rw [hEdge u (Or.inl hU), hInner v hv.1.le hv.2]
        exact (hf.monotone hU).trans_lt (hAtLow ▸ hLt hv.1)
      · rw [show g u = f u from if_neg hu, show g v = f v from if_neg hv]
        exact hf huv
  refine ⟨g, hMono, ?_, hEdge, ?_⟩
  · intro u
    by_cases hu : low < u ∧ u < high
    · rw [hInner u hu.1.le hu.2]
      have hs : shift ≡ 0 [ZMOD (M : ℤ)] := by
        simpa only [sub_self] using (hM low).sub (Int.ModEq.refl low)
      have hJumpMod : capRoomJumps I cut jump u ≡ 0 [ZMOD (M : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (capRoomJumps_periodic I cut jump _ (fun p hp => (hJump p hp).2.2.2) u)
      simpa only [live, add_zero] using ((Int.ModEq.refl u).add hs).add hJumpMod
    · rw [show g u = f u from if_neg hu]
      exact hM u
  · intro u v hu huv hv
    rw [hInner u hu (huv.trans_lt hv), hInner v (hu.trans huv) hv]
    have hw := capRoomJumps_width I cut jump huv
    dsimp only [live]
    omega

/-- A literal room interval can avoid every old cut while retaining any prescribed width. -/
theorem exists_capRoom_cutFreeInterval (levels : Finset ℤ) (N span : ℕ) (hCount : levels.card ≤ N)
    (low high : ℤ) (hWidth : ((endpointAvoidanceWidth N 1 span + 2 * span : ℕ) : ℤ) ≤ high - low) :
    ∃ a b : ℤ, low ≤ a ∧ b ≤ high ∧ b - a = (2 * (span : ℤ)) ∧
      ∀ z ∈ levels, z < a ∨ b < z := by
  obtain ⟨c, hl, hu, _, hAvoid⟩ := exists_residueCorrect_avoiding_endpoints levels N 1 span
    (low + (span : ℤ)) 0 hCount (by decide)
  push_cast at hWidth
  refine ⟨c - (span : ℤ), c + (span : ℤ), by omega, by omega, by omega, ?_⟩
  intro z hz
  have h := hAvoid z hz
  rcases (lt_abs.mp h) with h | h <;> omega

end ContinuousRectangleTilings
