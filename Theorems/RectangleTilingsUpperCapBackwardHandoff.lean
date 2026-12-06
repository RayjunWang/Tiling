import Theorems.RectangleTilingsUpperCapRecodingWindow
import Theorems.RectangleTilingsBackwardRunArrival
import Theorems.RectangleTilingsLiteralRunRecodingLayout
import Theorems.RectangleTilingsRefineStageReserves

/-! Whole upper-cap ports feed the literal backward recoding inputs.
The protected middle is the actual last event plus its short final gap. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace ProjectedArray.LiteralMoviePorts

theorem exists_positiveBackwardInputs_onWindow {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
        {face : ℤ} {upper bound : ℕ} {U : Finset (Site 4)}
        (T : LiteralMoviePorts M movie face upper bound false U)
        (W : EventInterval) (before : Fin T.count → ℕ),
      W.upper ≤ face → W.upper ≡ face [ZMOD (M : ℤ)] →
      (∀ p, (M : ℕ) ∣ (T.asPeriodicMovieClip p).width + before p) →
      (∀ p j, j ≠ T.normal p → (minimum : ℤ) ≤ (T.box p).upper j - (T.box p).lower j) →
      ∃ X : Fin T.count → StraightMovieBridge M movie,
        (∀ p, (X p).incoming = T.asPeriodicMovieClip p ∧
          (X p).outgoing = (T.asPeriodicMovieClip p).recodingInput W false (before p) ∧
          (X p).cut = W.upper ∧ (X p).arrival = face ∧
          (X p).outgoing.normalStart = (T.asPeriodicMovieClip p).normalStart ∧
          (X p).outgoing.normalLength = (T.asPeriodicMovieClip p).normalLength) ∧
        let middle := extrudedRegion movie W.upper (face - W.upper).toNat
          (Finset.univ.biUnion fun p => (T.footprint p).finsetCells)
        let inside := Finset.univ.biUnion fun p => ((T.asPeriodicMovieClip p).recodingInput W false (before p)).movieCells
        (Finset.univ.biUnion fun p => (X p).cells) = (U ∪ middle) ∪ inside ∧
          FiniteRegionTiling P ((U ∪ middle) ∪ inside) := by
  obtain ⟨minimum, hMin, fill⟩ := StraightMovieBridge.exists_uniform_positive_family hP movie
  refine ⟨minimum, hMin, ?_⟩
  intro M hM face upper bound U T W before hTime hPhase hDiv hWidths
  let O (p : Fin T.count) := T.asPeriodicMovieClip p
  let input (p : Fin T.count) := (O p).recodingInput W false (before p)
  have hStart (p : Fin T.count) : (O p).start = face := by
    simpa only [Bool.false_eq_true, if_false] using T.asPeriodicMovieClip_endpoints p
  have hCut (p : Fin T.count) : (input p).start + ((input p).width : ℤ) = W.upper := by
    change W.upper - (before p : ℤ) + (before p : ℤ) = W.upper
    ring
  let X (p : Fin T.count) : StraightMovieBridge M movie :=
    ⟨input p, face, (O p).width, (hCut p).trans_le hTime, (hCut p).symm ▸ hPhase,
      by simpa only [input, PeriodicMovieClip.recodingInput, PeriodicMovieClip.atFace, Nat.add_comm] using hDiv p⟩
  have hIncoming (p : Fin T.count) : (X p).incoming = O p := by
    change { O p with start := face, width := (O p).width } = O p
    have hEta : { O p with start := (O p).start, width := (O p).width } = O p := rfl
    simpa only [hStart p] using hEta
  refine ⟨X, (fun p => ⟨hIncoming p, rfl, hCut p, rfl, rfl, rfl⟩), ?_⟩
  intro middle inside
  have hMiddle : (Finset.univ.biUnion fun p => (X p).middle) = middle := by
    change _ = extrudedRegion movie W.upper (face - W.upper).toNat
      (Finset.univ.biUnion fun p => (T.footprint p).finsetCells)
    rw [extrudedRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    change extrudedRegion movie (X p).cut (face - (X p).cut).toNat (T.footprint p).finsetCells = _
    rw [show (X p).cut = W.upper from hCut p]
  have hSource : (Finset.univ.biUnion fun p => (X p).incoming.movieCells) = U := by
    simp only [hIncoming]
    exact T.asPeriodicMovieClip_cover
  have hExact : (Finset.univ.biUnion fun p => (X p).cells) = (U ∪ middle) ∪ inside := by
    have he : (Finset.univ.biUnion fun p => (X p).cells) =
        (inside ∪ Finset.univ.biUnion (fun p => (X p).middle)) ∪
          Finset.univ.biUnion (fun p => (X p).incoming.movieCells) := by
      ext x
      simp only [StraightMovieBridge.cells, inside, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_union, exists_or]
      rfl
    rw [hMiddle, hSource] at he
    simpa only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using he
  have hPositive : FiniteRegionTiling P (Finset.univ.biUnion fun p => (X p).cells) := by
    apply fill M hM Finset.univ X
    · intro p _ j hj
      change j ≠ T.clipNormal p at hj
      have hne : movie.succAbove j ≠ T.normal p := fun h =>
        hj (Fin.succAbove_right_injective (h.trans (T.clipNormal_eq p).symm))
      exact hWidths p (movie.succAbove j) hne
    · intro p _ q _ hpq
      exact Or.inl (T.footprints_pairwiseDisjoint hpq)
  exact ⟨hExact, hExact ▸ hPositive⟩

end ProjectedArray.LiteralMoviePorts

namespace UpperCapRecodingWindow

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

theorem exists_uniform_positive_handoff (hP : TwoAxisCondition P) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (_hM : ∀ X ∈ P, ∀ j, (X j : ℕ) ∣ (M : ℕ))
        (R : UpperCapRecodingWindow S) {upper bound : ℕ} {U : Finset (Site 4)}
        (T : LiteralMoviePorts M movie (A.upper movie - (top : ℤ)) upper bound false U)
        {base : HalfOpenLatticeBox 3} {κ : Type} {J : Finset κ}
        {obstacle : κ → HalfOpenLatticeBox 3} {localMinimum central laneGap margin : ℕ}
        (L : T.RecodingLayout R.window base J obstacle localMinimum central laneGap margin),
      (∀ p j, j ≠ T.normal p → (minimum : ℤ) ≤ (T.box p).upper j - (T.box p).lower j) →
      FiniteRegionTiling P ((U ∪ extrudedRegion movie R.crossing.lower R.crossing.width
        (Finset.univ.biUnion fun p => (T.footprint p).finsetCells)) ∪ L.inputRegion) := by
  obtain ⟨minimum, hMin, fill⟩ := LiteralMoviePorts.exists_positiveBackwardInputs_onWindow hP movie
  refine ⟨minimum, hMin, ?_⟩
  intro hM R upper bound U T base κ J obstacle localMinimum central laneGap margin L hWidths
  obtain ⟨_, _, _, hPositive⟩ := fill M hM T R.window L.before R.inside.2 R.phase L.source_complement hWidths
  exact hPositive

theorem restore_handoff {scale : ℕ} {base : Finset (Site 3)}
    {input output : ArrayBoundary P movie scale} {start : ℤ} {height : ℕ}
    (keep handoff : Finset (Site 4))
    (H : PositiveArrayStage base input output (keep ∪ handoff) start height)
    (hDisjoint : Disjoint keep handoff) (hPositive : FiniteRegionTiling P handoff) :
    PositiveArrayStage base input output keep start height := H.restoreReserve hDisjoint hPositive

end UpperCapRecodingWindow
end ContinuousRectangleTilings
