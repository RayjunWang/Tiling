import Theorems.RectangleTilingsDirectionalBandFootprints
import Theorems.RectangleTilingsDirectionalStationarySlab

/-! Every raw physical footprint meeting a scheduled short band is
separated in actual base space, including its admissible one-axis runs. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

/-- Actual intersection of a physical movie interval with a band.
The witness is a lattice time in both half-open intervals. -/
def HalfOpenLatticeBox.MeetsMovieBand (B : HalfOpenLatticeBox 4) (movie : Fin 4)
    (band : EventInterval) : Prop :=
  ∃ z : ℤ, (band.lower ≤ z ∧ z < band.upper) ∧ (B.lower movie ≤ z ∧ z < B.upper movie)

noncomputable def physicalMovieBandInventory {ι : Type*} (I : Finset ι)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval) : Finset ι := by
  classical
  exact I.filter (fun p => (B p).MeetsMovieBand movie band)

theorem mem_physicalMovieBandInventory {ι : Type*} (I : Finset ι)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval) (p : ι) :
    p ∈ physicalMovieBandInventory I B movie band ↔
      p ∈ I ∧ (B p).MeetsMovieBand movie band := by
  classical
  simp only [physicalMovieBandInventory, Finset.mem_filter]

theorem physicalMovieBandInventory_card_le {ι : Type*} (I : Finset ι)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval) :
    (physicalMovieBandInventory I B movie band).card ≤ I.card := by
  classical
  exact Finset.card_filter_le _ _

/-- The two short base directions remain uniformly bounded even for a
run in any transverse direction. -/
theorem DirectionalHoleAdmissible.two_projected_short_axes {A B : HalfOpenLatticeBox 4}
    {movie : Fin 4} {M g0 bound G : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible A B movie M g0 bound G kind) :
    ∃ j k : Fin 3, j ≠ k ∧
      (projectedLatticeBox B movie).upper j - (projectedLatticeBox B movie).lower j ≤ (bound : ℤ) ∧
      (projectedLatticeBox B movie).upper k - (projectedLatticeBox B movie).lower k ≤ (bound : ℤ) := by
  cases kind with
  | bounded =>
      exact ⟨0, 1, by decide, h.side_condition _, h.side_condition _⟩
  | movieLong =>
      exact ⟨0, 1, by decide, h.side_condition _ (Fin.succAbove_ne _ _),
        h.side_condition _ (Fin.succAbove_ne _ _)⟩
  | baseRun normal hn =>
      obtain he | ⟨a, rfl⟩ := Fin.eq_self_or_eq_succAbove movie normal
      · exact (hn he).elim
      have complement (a : Fin 3) : ∃ j k : Fin 3, j ≠ k ∧ j ≠ a ∧ k ≠ a :=
        (by decide : ∀ a : Fin 3, ∃ j k : Fin 3, j ≠ k ∧ j ≠ a ∧ k ≠ a) a
      obtain ⟨j, k, hjk, hj, hk⟩ := complement a
      exact ⟨j, k, hjk,
        h.side_condition.2 _ (fun e => hj (Fin.succAbove_right_injective e)),
        h.side_condition.2 _ (fun e => hk (Fin.succAbove_right_injective e))⟩

theorem physicalMovieBandInventory_projected_separation {ι : Type*}
    (I : Finset ι) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval)
    (G : ℤ) (hWidth : band.upper - band.lower ≤ G)
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) G) :
    (physicalMovieBandInventory I B movie band : Set ι).Pairwise
      fun p q => (projectedLatticeBox (B p) movie).SeparatedBy (projectedLatticeBox (B q) movie) G := by
  intro p hp q hq hpq
  obtain ⟨hIp, z, hz, hzp⟩ := (mem_physicalMovieBandInventory I B movie band p).mp hp
  obtain ⟨hIq, t, ht, htq⟩ := (mem_physicalMovieBandInventory I B movie band q).mp hq
  exact (hSep hIp hIq hpq).projected_of_shortMovieBand movie band.lower band.upper z t hWidth
    ⟨hz.1, hz.2, hzp.1, hzp.2⟩ ⟨ht.1, ht.2, htq.1, htq.2⟩

/-- Replacing every active projected footprint by a locally chosen
guard consumes only the two outward growth bounds. The same witness
handles mixed regular guards and long run guards. -/
theorem physicalMovieBandInventory_separated_guards {ι : Type*}
    (I : Finset ι) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval)
    (guard : ι → HalfOpenLatticeBox 3) (reach gap : ℤ)
    (hWidth : band.upper - band.lower ≤ gap + reach + reach)
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (gap + reach + reach))
    (hGuard : ∀ p ∈ physicalMovieBandInventory I B movie band, ∀ j,
      (projectedLatticeBox (B p) movie).lower j - (guard p).lower j ≤ reach ∧
        (guard p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ reach) :
    (physicalMovieBandInventory I B movie band : Set ι).Pairwise
      fun p q => (guard p).SeparatedBy (guard q) gap := by
  intro p hp q hq hn
  have h := physicalMovieBandInventory_projected_separation I B movie band _ hWidth hSep hp hq hn
  exact h.expanded_both (hGuard p hp) (hGuard q hq)

end ContinuousRectangleTilings

