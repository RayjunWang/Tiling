import Theorems.RectangleTilingsCollectorSourceCatalogue
import Theorems.RectangleTilingsLiteralMovieChronology
import Theorems.RectangleTilingsStreamBridgeReadback

/-! An online parked-lane ledger on original finite source keys. A later
step retains every previously born clip literally, including its width. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.OnlineParkedLedger

open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] {N : ℕ}

def activeKeys (birth : ι → Fin N) (k : ℕ) : Finset ι := Finset.univ.filter fun p => (birth p).val < k

def bornKeys (birth : ι → Fin N) (k : ℕ) : Finset ι := Finset.univ.filter fun p => (birth p).val = k

theorem active_succ (birth : ι → Fin N) (k : ℕ) :
    activeKeys birth (k + 1) = activeKeys birth k ∪ bornKeys birth k := by
  ext p
  simp only [activeKeys, bornKeys, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  omega

theorem active_disjoint_born (birth : ι → Fin N) (k : ℕ) :
    Disjoint (activeKeys birth k) (bornKeys birth k) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hp := (Finset.mem_filter.mp hp).2
  have hq := (Finset.mem_filter.mp hq).2
  omega

theorem active_final (birth : ι → Fin N) : activeKeys birth N = Finset.univ := by
  ext p
  simp only [activeKeys, Finset.mem_filter, Finset.mem_univ, true_and]
  exact iff_true_intro (birth p).isLt

theorem active_zero (birth : ι → Fin N) : activeKeys birth 0 = ∅ := by
  ext p
  simp [activeKeys]

theorem active_card_step (birth : ι → Fin N) (k : ℕ) :
    (activeKeys birth (k + 1)).card = (activeKeys birth k).card + (bornKeys birth k).card := by
  rw [active_succ, Finset.card_union_of_disjoint (active_disjoint_born birth k)]

theorem total_count_eq_batches (birth : ι → Fin N) :
    Fintype.card ι = ∑ k ∈ Finset.range N, (bornKeys birth k).card := by
  have h (n : ℕ) : (activeKeys birth n).card = ∑ k ∈ Finset.range n, (bornKeys birth k).card := by
    induction n with
    | zero => simp [active_zero]
    | succ n ih => rw [active_card_step, ih, Finset.sum_range_succ]
  simpa only [active_final, Finset.card_univ] using h N

theorem total_count_le_batches (birth : ι → Fin N) (bound : ℕ → ℕ)
    (hBound : ∀ k < N, (bornKeys birth k).card ≤ bound k) :
    Fintype.card ι ≤ ∑ k ∈ Finset.range N, bound k := by
  rw [total_count_eq_batches birth]
  exact Finset.sum_le_sum (fun k hk => hBound k (Finset.mem_range.mp hk))

theorem snapshot_stable {α : Type} (birth : ι → Fin N) (snapshot : ℕ → ι → α)
    (hRetain : ∀ k < N, ∀ p, (birth p).val < k → snapshot (k + 1) p = snapshot k p)
    {k n : ℕ} (hkn : k ≤ n) (hn : n ≤ N) (p : ι) (hp : (birth p).val < k) :
    snapshot n p = snapshot k p := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases he : k = n + 1
    · subst k
      rfl
    · have hk : k ≤ n := by omega
      exact (hRetain n (by omega) p (hp.trans_le hk)).trans (ih hk (by omega) hp)

variable {M : ℕ+} {movie : Fin 4}

def stateRegion (birth : ι → Fin N) (snapshot : ℕ → ι → PeriodicMovieClip M movie) (k : ℕ) : Finset (Site 3) :=
  (activeKeys birth k).biUnion fun p => (snapshot k p).footprint.finsetCells

def finalClip (snapshot : ℕ → ι → PeriodicMovieClip M movie) (N : ℕ) (p : ι) : PeriodicMovieClip M movie := snapshot N p

theorem stateRegion_eq_final (birth : ι → Fin N) (snapshot : ℕ → ι → PeriodicMovieClip M movie)
    (hRetain : ∀ k < N, ∀ p, (birth p).val < k → snapshot (k + 1) p = snapshot k p)
    {k : ℕ} (hk : k ≤ N) :
    stateRegion birth snapshot k = (activeKeys birth k).biUnion fun p => (finalClip snapshot N p).footprint.finsetCells := by
  apply Finset.biUnion_congr rfl
  intro p hp
  have he := snapshot_stable birth snapshot hRetain hk le_rfl p (Finset.mem_filter.mp hp).2
  exact congrArg (fun C : PeriodicMovieClip M movie => C.footprint.finsetCells) he.symm

theorem born_clip_eq_final (birth : ι → Fin N) (snapshot : ℕ → ι → PeriodicMovieClip M movie)
    (hRetain : ∀ k < N, ∀ p, (birth p).val < k → snapshot (k + 1) p = snapshot k p) (p : ι) :
    snapshot ((birth p).val + 1) p = finalClip snapshot N p := by
  exact (snapshot_stable birth snapshot hRetain (Nat.succ_le_of_lt (birth p).isLt) le_rfl p (by omega)).symm

theorem stateRegion_step (birth : ι → Fin N) (snapshot : ℕ → ι → PeriodicMovieClip M movie)
    (hRetain : ∀ k < N, ∀ p, (birth p).val < k → snapshot (k + 1) p = snapshot k p)
    {k : ℕ} (hk : k < N) :
    stateRegion birth snapshot (k + 1) = stateRegion birth snapshot k ∪
      (bornKeys birth k).biUnion (fun p => (snapshot (k + 1) p).footprint.finsetCells) := by
  unfold stateRegion
  rw [active_succ, Finset.union_biUnion]
  congr 1
  exact Finset.biUnion_congr rfl (fun p hp => congrArg
    (fun C : PeriodicMovieClip M movie => C.footprint.finsetCells)
    (hRetain k hk p (Finset.mem_filter.mp hp).2))

end ContinuousRectangleTilings.OnlineParkedLedger
