import Theorems.RectangleTilingsFixedRunParkingReadiness
import Theorems.RectangleTilingsPhaseGroupedActiveSources

/-! Enumerate the actual sources for unary parking. Throughout the
sequence every stationary footprint is either the unchanged original
or its one prescribed translation. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking

open scoped Classical

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
  {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
  {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}

def unaryOrder (I : Finset ι) (p : ι) : ℕ :=
  if hp : p ∈ I then (I.equivFin ⟨p, hp⟩).val else I.card

theorem unaryOrder_lt {p : ι} (hp : p ∈ I) : unaryOrder I p < I.card := by
  simp only [unaryOrder, dif_pos hp]
  exact (I.equivFin ⟨p, hp⟩).isLt

theorem unaryOrder_eq_iff {p q : ι} (hp : p ∈ I) (hq : q ∈ I) :
    unaryOrder I p = unaryOrder I q ↔ p = q := by
  simp only [unaryOrder, dif_pos hp, dif_pos hq]
  constructor
  · intro h
    exact congrArg Subtype.val (I.equivFin.injective (Fin.ext h))
  · rintro rfl
    rfl

theorem unaryOrder_pick (k : ℕ) (hk : k < I.card) :
    ∃! p, p ∈ I ∧ unaryOrder I p = k := by
  let q := I.equivFin.symm ⟨k, hk⟩
  have hq : unaryOrder I q.val = k := by
    simp only [unaryOrder, dif_pos q.property, Subtype.coe_eta, q, Equiv.apply_symm_apply]
  refine ⟨q.val, ⟨q.property, hq⟩, ?_⟩
  intro p hp
  exact (unaryOrder_eq_iff hp.1 q.property).mp (hp.2.trans hq.symm)

theorem unary_state_readback (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (k : ℕ) (p : ι) (hp : p ∈ I) (hAt : unaryOrder I p = k) :
    R.state (unaryOrder I) k p = source p ∧
    R.state (unaryOrder I) (k + 1) p = R.parked p ∧
    ∀ q ∈ I, q ≠ p → R.state (unaryOrder I) (k + 1) q = R.state (unaryOrder I) k q := by
  refine ⟨by simp [state, hAt], by simp [state, hAt], ?_⟩
  intro q hq hne
  have hqk : unaryOrder I q ≠ k := fun h =>
    hne ((unaryOrder_eq_iff hq hp).mp (h.trans hAt.symm))
  have hr : unaryOrder I q < k + 1 ↔ unaryOrder I q < k := by omega
  simp only [state, hr]

theorem unary_state_ends (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (p : ι) (hp : p ∈ I) :
    R.state (unaryOrder I) 0 p = source p ∧ R.state (unaryOrder I) I.card p = R.parked p := by
  simp [state, unaryOrder_lt hp]

theorem unary_state_guards (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    {localGap : ℤ} (hGap : localGap ≤ (gap : ℤ))
    (hStart : (I : Set ι).Pairwise fun p q => (source p).footprint.SeparatedBy (source q).footprint localGap)
    (hPhysical : ∀ p ∈ I, ∀ q ∈ J, (source p).footprint.SeparatedBy (obstacle q) localGap) (k : ℕ) :
    ((I : Set ι).Pairwise fun p q =>
      (R.state (unaryOrder I) k p).footprint.SeparatedBy (R.state (unaryOrder I) k q).footprint localGap) ∧
    (∀ p ∈ I, ∀ q ∈ J, (R.state (unaryOrder I) k p).footprint.SeparatedBy (obstacle q) localGap) := by
  have narrow {A B : HalfOpenLatticeBox 3} (h : A.SeparatedBy B (gap : ℤ)) : A.SeparatedBy B localGap := by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, hj.imp (fun h => by omega) (fun h => by omega)⟩
  constructor
  · intro p hp q hq hne
    by_cases a : unaryOrder I p < k <;> by_cases b : unaryOrder I q < k
    · simpa only [state, if_pos a, if_pos b] using narrow (R.separated hp hq hne)
    · simpa only [state, if_pos a, if_neg b] using narrow (R.clears_sources p hp q hq)
    · obtain ⟨j, hj⟩ := narrow (R.clears_sources q hq p hp)
      simpa only [state, if_neg a, if_pos b] using
        (show (source p).footprint.SeparatedBy (R.parked q).footprint localGap from ⟨j, hj.symm⟩)
    · simpa only [state, if_neg a, if_neg b] using hStart hp hq hne
  · intro p hp q hq
    by_cases h : unaryOrder I p < k
    · simpa only [state, if_pos h] using narrow (R.clears_obstacles p hp q hq)
    · simpa only [state, if_neg h] using hPhysical p hp q hq

theorem unary_destination_guard (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (k : ℕ) {p q : ι} (hp : p ∈ I) (hq : q ∈ I) (hne : p ≠ q) :
    (R.parked p).footprint.SeparatedBy (R.state (unaryOrder I) k q).footprint (gap : ℤ) := by
  by_cases h : unaryOrder I q < k
  · simpa only [state, if_pos h] using R.separated hp hq hne
  · simpa only [state, if_neg h] using R.clears_sources p hp q hq

theorem unary_state_normalSupport (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (k : ℕ) (p : ι) (hp : p ∈ I) :
    (R.state (unaryOrder I) k p).normal = (source p).normal ∧
    (R.state (unaryOrder I) k p).normalStart = (source p).normalStart ∧
    (R.state (unaryOrder I) k p).normalLength = (source p).normalLength := by
  by_cases h : unaryOrder I p < k
  · simpa only [state, if_pos h] using
      (show (R.parked p).normal = (source p).normal ∧ _ from ⟨rfl, R.normalSupport p hp⟩)
  · simp only [state, if_neg h, and_self]

end ContinuousRectangleTilings.FixedRunParking
