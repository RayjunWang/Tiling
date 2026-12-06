import Theorems.RectangleTilingsLiteralRunArrival

/-! Positive handoff of complete backward-emitting source prefixes to
an earlier congruent cut, with their original normal interval intact. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

theorem exists_positiveBackwardRunArrival {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
      {face : ℤ} {upper bound : ℕ} {U : Finset (Site 4)}
      (S : LiteralMoviePorts M movie face upper bound false U)
      (arrival : ℤ) (arrivalMin : ℕ), arrival ≤ face → arrival ≡ face [ZMOD (M : ℤ)] →
      (∀ p j, j ≠ S.normal p → (minimum : ℤ) ≤ (S.box p).upper j - (S.box p).lower j) →
      ∃ X : Fin S.count → StraightMovieBridge M movie,
        (∀ p, (X p).incoming = S.asPeriodicMovieClip p ∧
          (X p).cut = arrival ∧ (X p).arrival = face ∧
          arrivalMin ≤ (X p).outgoing.width ∧ (X p).outgoing.width < arrivalMin + (M : ℕ) ∧
          (X p).outgoing.footprint = S.footprint p ∧
          (X p).outgoing.normalStart = (S.asPeriodicMovieClip p).normalStart ∧
          (X p).outgoing.normalLength = (S.asPeriodicMovieClip p).normalLength) ∧
        let middle := extrudedRegion movie arrival (face - arrival).toNat
          (Finset.univ.biUnion fun p => (S.footprint p).finsetCells)
        let earlier := Finset.univ.biUnion fun p => (X p).outgoing.movieCells
        (Finset.univ.biUnion fun p => (X p).cells) = (U ∪ middle) ∪ earlier ∧
          FiniteRegionTiling P ((U ∪ middle) ∪ earlier) := by
  classical
  obtain ⟨minimum, hMin, fill⟩ := StraightMovieBridge.exists_uniform_positive_family hP movie
  refine ⟨minimum, hMin, ?_⟩
  intro M hM face upper bound U S arrival arrivalMin hTime hPhase hWidths
  let O (p : Fin S.count) := S.asPeriodicMovieClip p
  have hStart (p : Fin S.count) : (O p).start = face := by
    simpa only [Bool.false_eq_true, if_false] using S.asPeriodicMovieClip_endpoints p
  choose w hLow hHigh hDiv using fun p => exists_complementary_stream_thickness M (O p).width arrivalMin
  let outgoing (p : Fin S.count) := (O p).atFace (arrival - (w p : ℤ)) (w p)
  have hCut (p : Fin S.count) : (outgoing p).start + ((outgoing p).width : ℤ) = arrival := by
    change arrival - (w p : ℤ) + (w p : ℤ) = arrival
    ring
  let X (p : Fin S.count) : StraightMovieBridge M movie :=
    ⟨outgoing p, face, (O p).width, (hCut p).trans_le hTime, (hCut p).symm ▸ hPhase,
      by simpa only [outgoing, PeriodicMovieClip.atFace, Nat.add_comm] using hDiv p⟩
  have hIncoming (p : Fin S.count) : (X p).incoming = O p := by
    change { O p with start := face, width := (O p).width } = O p
    have hEta : { O p with start := (O p).start, width := (O p).width } = O p := rfl
    simpa only [hStart p] using hEta
  refine ⟨X, (fun p => ⟨hIncoming p, hCut p, rfl, hLow p, hHigh p, rfl, rfl, rfl⟩), ?_⟩
  intro middle earlier
  have hMid (p : Fin S.count) : (X p).middle =
      extrudedRegion movie arrival (face - arrival).toNat (S.footprint p).finsetCells := by
    change extrudedRegion movie (X p).cut (face - (X p).cut).toNat (S.footprint p).finsetCells = _
    rw [show (X p).cut = arrival from hCut p]
  have hMiddle : (Finset.univ.biUnion fun p => (X p).middle) = middle := by
    change _ = extrudedRegion movie arrival (face - arrival).toNat
      (Finset.univ.biUnion fun p => (S.footprint p).finsetCells)
    rw [extrudedRegion_biUnion]
    exact Finset.biUnion_congr rfl (fun p _ => hMid p)
  have hSource : (Finset.univ.biUnion fun p => (X p).incoming.movieCells) = U := by
    simp only [hIncoming]
    exact S.asPeriodicMovieClip_cover
  have hExact : (Finset.univ.biUnion fun p => (X p).cells) = (U ∪ middle) ∪ earlier := by
    have he : (Finset.univ.biUnion fun p => (X p).cells) =
        (earlier ∪ Finset.univ.biUnion (fun p => (X p).middle)) ∪
          Finset.univ.biUnion (fun p => (X p).incoming.movieCells) := by
      ext x
      simp only [StraightMovieBridge.cells, earlier, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_union, exists_or]
    rw [hMiddle, hSource] at he
    simpa only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using he
  have hPositive : FiniteRegionTiling P (Finset.univ.biUnion fun p => (X p).cells) := by
    apply fill M hM Finset.univ X
    · intro p _ j hj
      change j ≠ S.clipNormal p at hj
      have hne : movie.succAbove j ≠ S.normal p := fun h =>
        hj (Fin.succAbove_right_injective (h.trans (S.clipNormal_eq p).symm))
      exact hWidths p (movie.succAbove j) hne
    · intro p _ q _ hpq
      exact Or.inl (S.footprints_pairwiseDisjoint hpq)
  exact ⟨hExact, hExact ▸ hPositive⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
