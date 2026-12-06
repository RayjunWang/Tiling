import Theorems.RectangleTilingsCausalOutsideCellReadback

/-! Build each outside cell from the births already chosen, then assemble
the movie in that same chronology. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  {P : Finset (Box 4)} {scale : ℕ}

def cellWorld (physical : Finset (Site 4)) (prior : Finset (Site 3)) {k : Fin C.count}
    (B : OutsideCellBatch C movie base k) : Finset (Site 4) :=
  physical ∪ (extrudedRegion movie (C.cell k.val).lower (C.cell k.val).width prior ∪
    Finset.univ.biUnion (fun p => (B.original p).cells ∪ (B.parked p).cells))

theorem cellWorld_eq (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
    (physical : Finset (Site 4)) (k : Fin C.count) :
    cellWorld physical (priorFootprint D k.val) (D k) = localWorld D physical k.val := by
  simp only [cellWorld, localWorld, bornRegion_eq D k]

def CellPositive (physical : Finset (Site 4)) (prior : Finset (Site 3)) {k : Fin C.count}
    (B : OutsideCellBatch C movie base k) (before after : ArrayBoundary P movie scale) : Prop :=
  ∃ input output : ArrayBoundary P movie scale,
    input.PhaseMatched M before ∧ output.PhaseMatched M after ∧
    PositiveArrayStage base input output
      (cellWorld physical prior B ∩ slit (base := base) (C := C) (movie := movie) k.val)
      (C.cell k.val).lower (C.cell k.val).width ∧
    RightEdgeStageSource M base (cellWorld physical prior B) after (C.cell k.val).upper

theorem exists_causal_cellBatches (physical : Finset (Site 4)) (initial : ArrayBoundary P movie scale)
    (valid : ∀ k : Fin C.count, OutsideCellBatch C movie base k → ArrayBoundary P movie scale → Prop)
    (build : ∀ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale) (k : Fin C.count),
      state 0 = initial →
      (∀ j : Fin C.count, j.val < k.val → valid j (D j) (state (j.val + 1)) ∧
        CellPositive physical (priorFootprint D j.val) (D j) (state j.val) (state (j.val + 1))) →
      ∃ batch : OutsideCellBatch C movie base k, ∃ after : ArrayBoundary P movie scale,
        valid k batch after ∧ CellPositive physical (priorFootprint D k.val) batch (state k.val) after) :
    ∃ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale),
      state 0 = initial ∧ ∀ k : Fin C.count, valid k (D k) (state (k.val + 1)) ∧
        CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)) := by
  classical
  have hPrefix (n : ℕ) (hLimit : n ≤ C.count) :
      ∃ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
        (state : ℕ → ArrayBoundary P movie scale),
        state 0 = initial ∧ ∀ k : Fin C.count, k.val < n → valid k (D k) (state (k.val + 1)) ∧
          CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)) := by
    induction n with
    | zero => exact ⟨fun k => OutsideCellBatch.empty k, fun _ => initial, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
        obtain ⟨D, state, hFirst, hPrevious⟩ := ih (by omega)
        let k : Fin C.count := ⟨n, hLimit⟩
        obtain ⟨batch, after, hValid, hCell⟩ := build D state k hFirst hPrevious
        let E := Function.update D k batch
        let next := Function.update state (n + 1) after
        have hPrior (m : ℕ) (hm : m ≤ n) : priorFootprint E m = priorFootprint D m := by
          apply priorFootprint_congr E
          intro j hj
          have hne : j ≠ k := fun h => (ne_of_lt (hj.trans_le hm)) (congrArg Fin.val h)
          exact Function.update_of_ne hne _ _
        refine ⟨E, next, ?_, ?_⟩
        · simpa only [next, Function.update_of_ne (show 0 ≠ n + 1 by omega)] using hFirst
        · intro j hj
          have hLe : j.val ≤ n := Nat.lt_succ_iff.mp hj
          by_cases he : j = k
          · subst j
            change valid k (E k) (next (n + 1)) ∧
              CellPositive physical (priorFootprint E n) (E k) (next n) (next (n + 1))
            rw [hPrior n le_rfl]
            simpa only [E, next, Function.update_self, Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self n))]
              using And.intro hValid hCell
          · have hlt : j.val < n := lt_of_le_of_ne hLe (fun hv => he (Fin.ext hv))
            obtain ⟨hValidOld, hCellOld⟩ := hPrevious j hlt
            rw [hPrior j.val hLe]
            simpa only [E, next, Function.update_of_ne he,
              Function.update_of_ne (show j.val ≠ n + 1 by omega),
              Function.update_of_ne (show j.val + 1 ≠ n + 1 by omega)] using And.intro hValidOld hCellOld
  obtain ⟨D, state, hInitial, hCertificates⟩ := hPrefix C.count le_rfl
  exact ⟨D, state, hInitial, fun k => hCertificates k k.isLt⟩

theorem positiveStage_of_cellCertificates (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
    (physical : Finset (Site 4)) (state : ℕ → ArrayBoundary P movie scale)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hCount : 0 < C.count)
    (hStep : ∀ k : Fin C.count, CellPositive physical (priorFootprint D k.val) (D k)
      (state k.val) (state (k.val + 1))) :
    ∃ input output : ArrayBoundary P movie scale,
      input.PhaseMatched M (state 0) ∧ output.PhaseMatched M (state C.count) ∧
      PositiveArrayStage base input output
        (fullWorld D physical ∩ extrudedRegion movie start C.height base) start C.height := by
  apply positiveStage D physical state hM hCount
  intro k
  obtain ⟨input, output, hIn, hOut, hTiling, _⟩ := hStep k
  rw [cellWorld_eq D physical k] at hTiling
  exact ⟨input, output, hIn, hOut, hTiling⟩

/-- An empty gap keeps the actual array inventory. The positive projected
tiling comes from the preceding cell's exact right edge. -/
theorem CellPositive.wait (k : Fin C.count) (physical previousWorld : Finset (Site 4))
    (prior : Finset (Site 3)) (held : ArrayBoundary P movie scale)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hPrevious : RightEdgeStageSource M base previousWorld held (C.cell k.val).lower)
    (hRead : cellWorld physical prior (empty (movie := movie) (base := base) k) ∩
          slit (base := base) (C := C) (movie := movie) k.val =
        extrudedRegion movie (C.cell k.val).lower (C.cell k.val).width
          (maskedMovieSlice movie ((C.cell k.val).lower - 1) previousWorld base)) :
    CellPositive physical prior (empty (base := base) k) held held := by
  let W := C.cell k.val
  let L := held.periodicRepresentative M
  have hWidth : 0 < W.width := by
    apply Int.natCast_pos.mp
    rw [W.width_cast]
    exact sub_pos.mpr (C.cell_positive k.isLt)
  have hPeriod : (M : ℕ) ∣ W.width := C.cell_width_dvd k.isLt
  have hEnd : W.lower + (W.width : ℤ) = W.upper := by have h := W.width_cast; omega
  have hPhase : L.PhaseMatched M held :=
    ArrayBoundary.phaseMatched_symm (held.periodicRepresentative_phase M)
  obtain ⟨hPhysical, hHeld, hPositive⟩ := hPrevious.projected_seed
  have ht : PositiveArrayStage base L L
      (cellWorld physical prior (empty (movie := movie) (base := base) k) ∩
        slit (movie := movie) (base := base) (C := C) k.val) W.lower W.width := by
    rw [hRead]
    apply PositiveArrayStage.constantInventory_of_projected_tiling M L base _ _ _ hM hPeriod hPhysical
    · intro p hp
      refine ⟨(Nat.mod_lt _ M.pos).le.trans (Nat.le_of_dvd hWidth hPeriod), ?_⟩
      intro u hu
      have hFoot : u ∈ L.footprintSupport := Finset.mem_biUnion.mpr ⟨p, hp, hu⟩
      rw [hPhase.footprintSupport_eq] at hFoot
      exact hHeld hFoot
    · simpa only [hPhase.footprintSupport_eq] using hPositive
  exact ⟨L, L, hPhase, hPhase, ht, .constant L W.lower W.width hWidth hEnd ht hPhase⟩

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch
