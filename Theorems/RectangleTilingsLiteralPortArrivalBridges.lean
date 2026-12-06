import Theorems.RectangleTilingsRecodedStreamBridges

/-! Positive literal bridges from all protected event ports to a common arrival cut. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

/-- Keep every emitted stream exactly where the converter placed it.
The next recoder may start at the same face or at any later congruent
cut. Its incoming clips are selected on the same literal lanes. -/
theorem exists_positiveArrivalBridges {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
      {face : ℤ} {upper bound : ℕ} {U : Finset (Site 4)}
      (S : LiteralMoviePorts M movie face upper bound true U)
      (arrival : ℤ) (arrivalMin : ℕ) (_hTime : face ≤ arrival) (_hPhase : face ≡ arrival [ZMOD (M : ℤ)])
      (guard : ℤ) (_hG : 0 ≤ guard),
      (∀ t j, j ≠ S.normal t → (minimum : ℤ) ≤ (S.box t).upper j - (S.box t).lower j) →
      (Pairwise fun t u => (S.footprint t).SeparatedBy (S.footprint u) guard) →
      ∃ X : Fin S.count → StraightMovieBridge M movie,
        (∀ p, (X p).outgoing = S.asPeriodicMovieClip p ∧
          (X p).cut = face ∧ (X p).arrival = arrival ∧
          arrivalMin ≤ (X p).arrivalWidth ∧ (X p).arrivalWidth < arrivalMin + (M : ℕ) ∧
          (X p).incoming.footprint = S.footprint p) ∧
        let middle := extrudedRegion movie face (arrival - face).toNat
          (Finset.univ.biUnion fun p => (S.footprint p).finsetCells)
        let incoming := Finset.univ.biUnion fun p => (X p).incoming.movieCells
        (Finset.univ.biUnion fun p => (X p).cells) = (U ∪ middle) ∪ incoming ∧
          FiniteRegionTiling P ((U ∪ middle) ∪ incoming) := by
  obtain ⟨minimum, hMin, fill⟩ := StraightMovieBridge.exists_uniform_positive_family hP movie
  refine ⟨minimum, hMin, ?_⟩
  intro M hM face upper bound U S arrival arrivalMin hTime hPhase guard hG hWidths hApart
  let O (p : Fin S.count) := S.asPeriodicMovieClip p
  have hCut (p : Fin S.count) : (O p).start + ((O p).width : ℤ) = face := by
    have h := S.asPeriodicMovieClip_endpoints p
    change (O p).start = face - (S.movieWidth p : ℤ) at h
    change (O p).start + (S.movieWidth p : ℤ) = face
    omega
  choose w hLow hHigh hDiv using fun p => exists_complementary_stream_thickness M (O p).width arrivalMin
  let X (p : Fin S.count) : StraightMovieBridge M movie :=
    ⟨O p, arrival, w p, (hCut p).trans_le hTime, (hCut p).symm ▸ hPhase, hDiv p⟩
  refine ⟨X, fun p => ⟨rfl, hCut p, rfl, hLow p, hHigh p, rfl⟩, ?_⟩
  intro middle incoming
  have hMid (p : Fin S.count) : (X p).middle =
      extrudedRegion movie face (arrival - face).toNat (S.footprint p).finsetCells := by
    change extrudedRegion movie (X p).cut (arrival - (X p).cut).toNat (S.footprint p).finsetCells = _
    rw [show (X p).cut = face from hCut p]
  have hMiddle : (Finset.univ.biUnion fun p => (X p).middle) = middle := by
    change _ = extrudedRegion movie face (arrival - face).toNat
      (Finset.univ.biUnion fun p => (S.footprint p).finsetCells)
    rw [extrudedRegion_biUnion]
    exact Finset.biUnion_congr rfl (fun p _ => hMid p)
  have hBefore : (Finset.univ.biUnion fun p => (X p).outgoing.movieCells) = U :=
    S.asPeriodicMovieClip_cover
  have hExact : (Finset.univ.biUnion fun p => (X p).cells) = (U ∪ middle) ∪ incoming := by
    calc
      _ = ((Finset.univ.biUnion fun p => (X p).outgoing.movieCells) ∪
          (Finset.univ.biUnion fun p => (X p).middle)) ∪ incoming := by
        ext u
        simp only [StraightMovieBridge.cells, incoming, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_union, exists_or]
      _ = _ := congrArg (fun T => T ∪ incoming) (congrArg₂ (· ∪ ·) hBefore hMiddle)
  have hActual : FiniteRegionTiling P (Finset.univ.biUnion fun p => (X p).cells) := by
    apply fill M hM Finset.univ X
    · intro p _ j hj
      change j ≠ S.clipNormal p at hj
      have hne : movie.succAbove j ≠ S.normal p := fun h =>
        hj (Fin.succAbove_right_injective (h.trans (S.clipNormal_eq p).symm))
      exact hWidths p (movie.succAbove j) hne
    · intro p _ q _ hne
      exact Or.inl ((hApart hne).disjoint_finsetCells hG)
  rw [hExact] at hActual
  exact ⟨hExact, hActual⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
