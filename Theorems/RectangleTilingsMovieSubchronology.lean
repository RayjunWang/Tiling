import Theorems.RectangleTilingsLiteralMovieAssembly

/-! Restrict the actual chronology on either side of its free cell. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)

/-- Include the fixed positive bottom cap as the first literal cell.
The existing middle cells, including the collector, remain unchanged. -/
def prepend (outerStart : ℤ) (hBefore : outerStart < start)
    (hPhase : start ≡ outerStart [ZMOD (M : ℤ)]) : LiteralMovieChronology outerStart finish M where
  count := C.count + 1
  cut
    | 0 => outerStart
    | n + 1 => C.cut n
  origin := rfl
  final := C.final
  increasing k hk := by
    cases k with
    | zero => simpa only [C.origin] using hBefore
    | succ k => exact C.increasing k (by omega)
  phase k hk := by
    cases k with
    | zero => rfl
    | succ k => exact (C.phase k (by omega)).trans hPhase

theorem prepend_first_lower (outerStart : ℤ) (hBefore : outerStart < start)
    (hPhase : start ≡ outerStart [ZMOD (M : ℤ)]) :
    ((C.prepend outerStart hBefore hPhase).cell 0).lower = outerStart := by
  rw [(C.prepend outerStart hBefore hPhase).cell_lower (by change 0 < C.count + 1; omega)]
  rfl

theorem prepend_first_upper (outerStart : ℤ) (hBefore : outerStart < start)
    (hPhase : start ≡ outerStart [ZMOD (M : ℤ)]) :
    ((C.prepend outerStart hBefore hPhase).cell 0).upper = start := by
  rw [(C.prepend outerStart hBefore hPhase).cell_upper (by change 0 < C.count + 1; omega)]
  exact C.origin

theorem prepend_cell (outerStart : ℤ) (hBefore : outerStart < start)
    (hPhase : start ≡ outerStart [ZMOD (M : ℤ)]) (k : ℕ) (hk : k < C.count) :
    (C.prepend outerStart hBefore hPhase).cell (k + 1) = C.cell k := by
  have hkp : k + 1 < (C.prepend outerStart hBefore hPhase).count := by change k + 1 < C.count + 1; omega
  apply EventInterval.ext
  · rw [(C.prepend outerStart hBefore hPhase).cell_lower hkp, C.cell_lower hk]
    rfl
  · rw [(C.prepend outerStart hBefore hPhase).cell_upper hkp, C.cell_upper hk]
    rfl

def take (n : ℕ) (hn : n ≤ C.count) : LiteralMovieChronology start (C.cut n) M where
  count := n
  cut := C.cut
  origin := C.origin
  final := rfl
  increasing k hk := C.increasing k (hk.trans_le hn)
  phase k hk := C.phase k (hk.trans hn)

def drop (n : ℕ) (hn : n ≤ C.count) : LiteralMovieChronology (C.cut n) finish M where
  count := C.count - n
  cut k := C.cut (n + k)
  origin := by simp only [Nat.add_zero]
  final := by rw [Nat.add_sub_of_le hn]; exact C.final
  increasing k hk := by
    simpa only [Nat.add_assoc] using C.increasing (n + k) (by omega)
  phase k hk := (C.phase (n + k) (by omega)).trans (C.phase n hn).symm

theorem take_cell (n : ℕ) (hn : n ≤ C.count) (k : ℕ) (hk : k < n) :
    (C.take n hn).cell k = C.cell k := by
  apply EventInterval.ext
  · rw [(C.take n hn).cell_lower hk, C.cell_lower (hk.trans_le hn)]
    rfl
  · rw [(C.take n hn).cell_upper hk, C.cell_upper (hk.trans_le hn)]
    rfl

theorem drop_cell (n : ℕ) (hn : n ≤ C.count) (k : ℕ) (hk : k < C.count - n) :
    (C.drop n hn).cell k = C.cell (n + k) := by
  apply EventInterval.ext
  · rw [(C.drop n hn).cell_lower hk, C.cell_lower (by omega)]
    rfl
  · rw [(C.drop n hn).cell_upper hk, C.cell_upper (by omega)]
    change C.cut (n + (k + 1)) = C.cut (n + k + 1)
    rw [Nat.add_assoc]

/-- Splitting at a literal cut changes no physical stage interval.
The lower outside film starts at the original exterior face. -/
theorem take_height (n : ℕ) (hn : n ≤ C.count) :
    ((C.take n hn).height : ℤ) = C.cut n - start := (C.take n hn).height_cast

/-- The upper outside film starts at the literal upper collector cut.
Its subsequent arbitrary-height cap is composed without changing it. -/
theorem drop_height (n : ℕ) (hn : n ≤ C.count) :
    ((C.drop n hn).height : ℤ) = finish - C.cut n := (C.drop n hn).height_cast

theorem free_cell_endpoints (k : ℕ) (hk : k < C.count) (lo : ℤ) (length : ℕ)
    (hLo : (C.cell k).lower = lo) (hHi : (C.cell k).upper = lo + (length : ℤ)) :
    ((C.take k (Nat.le_of_lt hk)).height : ℤ) = lo - start ∧
      ((C.drop (k + 1) (by omega)).height : ℤ) = finish - (lo + (length : ℤ)) := by
  have hLower : C.cut k = lo := (C.cell_lower hk).symm.trans hLo
  have hUpper : C.cut (k + 1) = lo + (length : ℤ) := (C.cell_upper hk).symm.trans hHi
  exact ⟨(C.take_height _ _).trans (congrArg (fun z => z - start) hLower),
    (C.drop_height _ _).trans (congrArg (fun z => finish - z) hUpper)⟩

open ProjectedArray

/-- Join the lower outside film. Its external outgoing array remains on
the exact original carriers, with its accumulated literal time shift. -/
theorem composePeriodic {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (base : Finset (Site 3)) (input output : ℕ → ArrayBoundary P movie scale)
    (reserve : ℕ → Finset (Site 4)) (hCount : 0 < C.count)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hStage : ∀ k < C.count, PositiveArrayStage base (input k) (output k)
      (reserve k) (C.cell k).lower (C.cell k).width)
    (hPhase : ∀ k, k + 1 < C.count →
      ArrayBoundary.PhaseMatched (M : ℕ) (output k) (input (k + 1))) :
    PositiveArrayStage base (input 0)
      ((output (C.count - 1)).shiftHeight
        ((Finset.range (C.count - 1)).sum (fun k => (C.cell k).width)))
      ((Finset.range C.count).biUnion reserve) start C.height := by
  have hn : C.count - 1 + 1 = C.count := by omega
  obtain ⟨_, h⟩ := PositiveArrayStage.concat_periodic (M : ℕ) hM
    (fun k => (C.cell k).lower) (fun k => (C.cell k).width) input output reserve (C.count - 1)
    (fun k hk => hStage k (by omega))
    (fun k hk => C.cell_width_dvd (by omega))
    (fun k hk => by
      have hw := (C.cell k).width_cast
      rw [C.cell_next (by omega)] at hw
      change (C.cell (k + 1)).lower = (C.cell k).lower + ((C.cell k).width : ℤ)
      omega)
    (fun k hk => hPhase k (by omega))
  have hOrigin : (C.cell 0).lower = start := (C.cell_lower hCount).trans C.origin
  rw [hn, hOrigin] at h
  exact h

/-- If the collector is the last middle cell, the upper outside film
is just the true final cap. Otherwise its actual suffix cells join to
that cap by the same exact phase rule. -/
theorem composeWithFinalCap_allow_empty {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (base : Finset (Site 3)) (physical : Finset (Site 4))
    (input output : ℕ → ArrayBoundary P movie scale) (channels : ℕ → Finset (Site 4))
    (capInput : ArrayBoundary P movie scale) (capChannels : Finset (Site 4)) (capHeight : ℕ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hStage : ∀ k < C.count, PositiveArrayStage base (input k) (output k)
      ((physical ∩ extrudedRegion movie (C.cell k).lower (C.cell k).width base) ∪ channels k)
      (C.cell k).lower (C.cell k).width)
    (hPhase : ∀ k, k + 1 < C.count →
      ArrayBoundary.PhaseMatched (M : ℕ) (output k) (input (k + 1)))
    (hCap : PositiveArrayStage base capInput (ArrayBoundary.empty P movie scale)
      ((physical ∩ extrudedRegion movie finish capHeight base) ∪ capChannels) finish capHeight)
    (hCapPhase : 0 < C.count →
      ArrayBoundary.PhaseMatched (M : ℕ) (output (C.count - 1)) capInput)
    (hPhysical : physical ⊆ extrudedRegion movie start (C.height + capHeight) base) :
    PositiveArrayStage base (if 0 < C.count then input 0 else capInput) (ArrayBoundary.empty P movie scale)
      (physical ∪ ((Finset.range C.count).biUnion channels ∪ capChannels)) start (C.height + capHeight) := by
  by_cases hc : 0 < C.count
  · rw [if_pos hc]
    exact C.composeWithFinalCap base physical input output channels capInput capChannels capHeight hc hM
      hStage hPhase hCap (hCapPhase hc) hPhysical
  · have hz : C.count = 0 := by omega
    have hH : C.height = 0 := by simp only [height, hz, Finset.range_zero, Finset.sum_empty]
    have hEnd : C.cut 0 = finish := by simpa only [hz] using C.final
    have he : start = finish := C.origin.symm.trans hEnd
    have hSub : physical ⊆ extrudedRegion movie finish capHeight base := by
      simpa only [hH, zero_add, he] using hPhysical
    have hInter : physical ∩ extrudedRegion movie finish capHeight base = physical := Finset.inter_eq_left.mpr hSub
    rw [hInter] at hCap
    simpa only [if_neg hc, hz, Finset.range_zero, Finset.biUnion_empty, Finset.empty_union, hH, zero_add, he] using hCap

end ContinuousRectangleTilings.LiteralMovieChronology
