import Theorems.RectangleTilingsRestrictedMovieChronology

/-! Compile the actual periodic cells in order, letting each event react
to the already placed stationary lanes and array carriers. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace ContinuousRectangleTilings.LiteralMovieChronology

open ProjectedArray
open scoped Classical BigOperators

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ} {start finish : ℤ}
  (C : LiteralMovieChronology start finish M)

theorem compose_onlineStages {σ : Type}
    (base : Finset (Site 3)) (array : σ → ArrayBoundary P movie scale)
    (Ready : ℕ → σ → Prop)
    (move : ℕ → σ → σ → Finset (Site 4) → Prop)
    (initial : σ) (hInitial : Ready 0 initial) (hCount : 0 < C.count)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hStep : ∀ k < C.count, ∀ current, Ready k current →
      ∃ next, Ready (k + 1) next ∧
      ∃ A B : ArrayBoundary P movie scale, ∃ reserve,
        A.PhaseMatched M (array current) ∧ B.PhaseMatched M (array next) ∧
        move k current next reserve ∧
        PositiveArrayStage base A B reserve (C.cell k).lower (C.cell k).width) :
    ∃ state : ℕ → σ, ∃ inArray outArray : ArrayBoundary P movie scale, ∃ reserve : ℕ → Finset (Site 4),
      state 0 = initial ∧ (∀ k ≤ C.count, Ready k (state k)) ∧
      (∀ k < C.count, move k (state k) (state (k + 1)) (reserve k)) ∧
      inArray.PhaseMatched M (array initial) ∧ outArray.PhaseMatched M (array (state C.count)) ∧
      PositiveArrayStage base inArray outArray ((Finset.range C.count).biUnion reserve) start C.height := by
  let next (k : ℕ) (state : σ) :=
    if h : k < C.count ∧ Ready k state then Classical.choose (hStep k h.1 state h.2) else state
  let state : ℕ → σ := Nat.rec initial (fun k current => next k current)
  have ready (k : ℕ) (hk : k ≤ C.count) : Ready k (state k) := by
    induction k with
    | zero => exact hInitial
    | succ k ih =>
      have hp : k < C.count := hk
      have h := ih hp.le
      have he : state (k + 1) = Classical.choose (hStep k hp (state k) h) := by
        change next k (state k) = _
        exact dif_pos ⟨hp, h⟩
      exact he.symm ▸ (Classical.choose_spec (hStep k hp (state k) h)).1
  have step (k : ℕ) : ∃ A B : ArrayBoundary P movie scale, ∃ reserve : Finset (Site 4), k < C.count →
      A.PhaseMatched M (array (state k)) ∧ B.PhaseMatched M (array (state (k + 1))) ∧
      move k (state k) (state (k + 1)) reserve ∧
      PositiveArrayStage base A B reserve (C.cell k).lower (C.cell k).width := by
    by_cases hk : k < C.count
    · have h := ready k hk.le
      have he : state (k + 1) = Classical.choose (hStep k hk (state k) h) := by
        change next k (state k) = _
        exact dif_pos ⟨hk, h⟩
      obtain ⟨A, B, res, ha, hb, hm, hp⟩ := (Classical.choose_spec (hStep k hk (state k) h)).2
      exact ⟨A, B, res, fun _ => ⟨ha, he.symm ▸ hb, he.symm ▸ hm, hp⟩⟩
    · exact ⟨array initial, array initial, ∅, fun e => (hk e).elim⟩
  choose A B reserve read using step
  let n := C.count - 1
  have hn : n + 1 = C.count := by dsimp only [n]; omega
  have hStages (k : ℕ) (hk : k ≤ n) :
      PositiveArrayStage base (A k) (B k) (reserve k) (C.cell k).lower (C.cell k).width :=
    (read k (by omega)).2.2.2
  have hPeriod (k : ℕ) (hk : k ≤ n) : (M : ℕ) ∣ (C.cell k).width := C.cell_width_dvd (by omega)
  have hCut (k : ℕ) (hk : k < n) :
      (C.cell (k + 1)).lower = (C.cell k).lower + ((C.cell k).width : ℤ) := by
    have hh := (C.cell k).width_cast
    rw [C.cell_next (by omega)] at hh
    omega
  have hJoin (k : ℕ) (hk : k < n) : (B k).PhaseMatched M (A (k + 1)) := by
    have hB := (read k (by omega)).2.1
    have hA := (read (k + 1) (by omega)).1
    have hKey := hB.1.trans hA.1.symm
    refine ⟨hKey, fun p hp => (hB.2 p hp).trans (hA.2 p (hKey ▸ hp)).symm⟩
  obtain ⟨_, hWhole⟩ := PositiveArrayStage.concat_periodic (M : ℕ) hM
    (fun k => (C.cell k).lower) (fun k => (C.cell k).width) A B reserve n hStages hPeriod hCut hJoin
  have hOrigin : (C.cell 0).lower = start := (C.cell_lower hCount).trans C.origin
  let elapsed := (Finset.range n).sum (fun k => (C.cell k).width)
  have hElapsed : (M : ℕ) ∣ elapsed := by
    apply Finset.dvd_sum
    intro k hk
    exact hPeriod k (Finset.mem_range.mp hk).le
  have hOutput := ((read n (by omega)).2.1).shiftHeight_left hElapsed
  rw [hn] at hOutput
  rw [hn, hOrigin] at hWhole
  exact ⟨state, A 0, (B n).shiftHeight elapsed, reserve, rfl, ready,
    (fun k hk => (read k hk).2.2.1), (read 0 hCount).1, hOutput, hWhole⟩

end ContinuousRectangleTilings.LiteralMovieChronology

