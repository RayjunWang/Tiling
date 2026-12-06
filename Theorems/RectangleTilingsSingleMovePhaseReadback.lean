import Theorems.RectangleTilingsSelectedLiteralPhaseWindow
import Theorems.RectangleTilingsRecodingGroupClips

/-! A one-channel stage has two real complementary terminals. The
common literal normal span means both are present in each selected
block, or both are absent. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

theorem pair_biUnion {α : Type} [DecidableEq α] (A B : Finset α) :
    (Finset.univ : Finset Bool).biUnion (fun p => if p then B else A) = A ∪ B := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨b, h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩

theorem pair_actualPhase_readback
    {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}
    (W : SelectedLiteralPhaseWindow A r pad) (L R : PeriodicMovieClip M movie)
    (hL : L.phaseGroup = r) (hR : R.phaseGroup = r)
    (hs : R.normalStart = L.normalStart) (hn : R.normalLength = L.normalLength)
    (hDis : Disjoint L.movieCells R.movieCells) :
    let clip (b : Bool) := if b then R else L
    let phase := (Finset.univ : Finset Bool).filter fun p =>
      (clip p).axis = movie.succAbove r.1 ∧ (clip p).normalStart ≡ W.start [ZMOD (M : ℤ)]
    phase = Finset.univ ∧
    (phase.biUnion fun p => (clip p).movieCells) = L.movieCells ∪ R.movieCells ∧
    (phase : Set Bool).PairwiseDisjoint (fun p => (clip p).movieCells) ∧
    ∀ z : ℤ, ((phase.filter fun p => (clip p).normalStart ≤ z ∧
      z < (clip p).normalStart + ((clip p).normalLength : ℤ)).biUnion fun p => (clip p).crossSection) =
      if L.normalStart ≤ z ∧ z < L.normalStart + (L.normalLength : ℤ)
      then L.crossSection ∪ R.crossSection else ∅ := by
  intro clip phase
  have hPhase : phase = Finset.univ := by
    change ((Finset.univ : Finset Bool).filter _) = _
    rw [W.terminalFilter_eq Finset.univ clip]
    apply Finset.filter_true_of_mem
    intro b _
    cases b
    · exact hL
    · exact hR
  refine ⟨hPhase, ?_, ?_, ?_⟩
  · rw [hPhase]
    have h := pair_biUnion L.movieCells R.movieCells
    have he (b : Bool) : (clip b).movieCells = if b then R.movieCells else L.movieCells := by cases b <;> rfl
    simpa only [he] using h
  · intro b _ c _ hne
    cases b <;> cases c
    · exact (hne rfl).elim
    · exact hDis
    · exact hDis.symm
    · exact (hne rfl).elim
  · intro z
    let active := L.normalStart ≤ z ∧ z < L.normalStart + (L.normalLength : ℤ)
    have hTest (b : Bool) : ((clip b).normalStart ≤ z ∧
        z < (clip b).normalStart + ((clip b).normalLength : ℤ)) ↔ active := by
      cases b
      · rfl
      · change (R.normalStart ≤ z ∧ z < R.normalStart + (R.normalLength : ℤ)) ↔ _
        rw [hs, hn]
    have he (b : Bool) : (clip b).crossSection = if b then R.crossSection else L.crossSection := by cases b <;> rfl
    by_cases ha : active
    · have hAll : (phase.filter fun p => (clip p).normalStart ≤ z ∧
          z < (clip p).normalStart + ((clip p).normalLength : ℤ)) = Finset.univ := by
        rw [hPhase]
        exact Finset.filter_true_of_mem (fun b _ => (hTest b).mpr ha)
      rw [hAll, if_pos ha]
      simpa only [he] using pair_biUnion L.crossSection R.crossSection
    · have hNone : (phase.filter fun p => (clip p).normalStart ≤ z ∧
          z < (clip p).normalStart + ((clip p).normalLength : ℤ)) = ∅ := by
        apply Finset.filter_false_of_mem
        intro b _ h
        exact ha ((hTest b).mp h)
      rw [hNone, if_neg ha]
      simp

end PeriodicMovieClip
end ContinuousRectangleTilings
