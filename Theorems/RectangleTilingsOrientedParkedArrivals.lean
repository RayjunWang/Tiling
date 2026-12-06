import Theorems.RectangleTilingsStreamBridgeReadback

/-! A finite family of actual parked clips reaches either collector
face without changing indices, footprints or normal endpoints. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace StraightMovieBridge

def orientedSource {M : ℕ+} {movie : Fin 4} (forward : Bool) (X : StraightMovieBridge M movie) :
    PeriodicMovieClip M movie := if forward then X.outgoing else X.incoming

def orientedCollector {M : ℕ+} {movie : Fin 4} (forward : Bool) (X : StraightMovieBridge M movie) :
    PeriodicMovieClip M movie := if forward then X.incoming else X.outgoing

theorem family_oriented_readback {M : ℕ+} {movie : Fin 4} {n : ℕ}
    (X : Fin n → StraightMovieBridge M movie) (forward : Bool) :
    (Finset.univ.biUnion fun p => (X p).cells) =
      ((Finset.univ.biUnion fun p => (orientedSource forward (X p)).movieCells) ∪
        Finset.univ.biUnion (fun p => (X p).middle)) ∪
        Finset.univ.biUnion (fun p => (orientedCollector forward (X p)).movieCells) := by
  cases forward <;> ext x <;>
    simp only [cells, orientedSource, orientedCollector, Bool.false_eq_true, if_false, if_true,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, exists_or] <;> tauto

end StraightMovieBridge

def orientedArrivalStart (forward : Bool) (sourceFace arrival : ℤ) : ℤ := if forward then sourceFace else arrival

def orientedArrivalLength (forward : Bool) (sourceFace arrival : ℤ) : ℕ :=
  (if forward then arrival - sourceFace else sourceFace - arrival).toNat

theorem TwoAxisCondition.exists_uniform_orientedParkedArrivals {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
        {n : ℕ} (C : Fin n → PeriodicMovieClip M movie) (forward : Bool)
        (sourceFace arrival : ℤ) (arrivalMin : ℕ),
      (∀ p, if forward then (C p).start + ((C p).width : ℤ) = sourceFace else (C p).start = sourceFace) →
      (if forward then sourceFace ≤ arrival else arrival ≤ sourceFace) →
      (if forward then sourceFace ≡ arrival [ZMOD (M : ℤ)] else arrival ≡ sourceFace [ZMOD (M : ℤ)]) →
      (∀ p j, j ≠ (C p).normal → (minimum : ℤ) ≤ (C p).footprint.upper j - (C p).footprint.lower j) →
      (Pairwise fun p q => Disjoint (C p).footprint.finsetCells (C q).footprint.finsetCells) →
      ∃ X : Fin n → StraightMovieBridge M movie,
        (∀ p, StraightMovieBridge.orientedSource forward (X p) = C p ∧
          (if forward then (X p).cut = sourceFace ∧ (X p).arrival = arrival
            else (X p).cut = arrival ∧ (X p).arrival = sourceFace) ∧
          arrivalMin ≤ (StraightMovieBridge.orientedCollector forward (X p)).width ∧
          (StraightMovieBridge.orientedCollector forward (X p)).width < arrivalMin + (M : ℕ) ∧
          (StraightMovieBridge.orientedCollector forward (X p)).footprint = (C p).footprint ∧
          (StraightMovieBridge.orientedCollector forward (X p)).normalStart = (C p).normalStart ∧
          (StraightMovieBridge.orientedCollector forward (X p)).normalLength = (C p).normalLength ∧
          (StraightMovieBridge.orientedCollector forward (X p)).axis = (C p).axis) ∧
        let source := Finset.univ.biUnion fun p => (C p).movieCells
        let middle := extrudedRegion movie (orientedArrivalStart forward sourceFace arrival)
          (orientedArrivalLength forward sourceFace arrival)
          (Finset.univ.biUnion fun p => (C p).footprint.finsetCells)
        let collector := Finset.univ.biUnion fun p => (StraightMovieBridge.orientedCollector forward (X p)).movieCells
        (Finset.univ.biUnion fun p => (X p).cells) = (source ∪ middle) ∪ collector ∧
          FiniteRegionTiling P ((source ∪ middle) ∪ collector) := by
  obtain ⟨minimum, hMin, fill⟩ := StraightMovieBridge.exists_uniform_positive_family hP movie
  refine ⟨minimum, hMin, ?_⟩
  intro M hM n C forward sourceFace arrival arrivalMin hFace hTime hPhase hWidths hApart
  choose w hLow hHigh hDiv using fun p => exists_complementary_stream_thickness M (C p).width arrivalMin
  have build : ∃ X : Fin n → StraightMovieBridge M movie,
      (∀ p, StraightMovieBridge.orientedSource forward (X p) = C p ∧
        (if forward then (X p).cut = sourceFace ∧ (X p).arrival = arrival
          else (X p).cut = arrival ∧ (X p).arrival = sourceFace) ∧
        arrivalMin ≤ (StraightMovieBridge.orientedCollector forward (X p)).width ∧
        (StraightMovieBridge.orientedCollector forward (X p)).width < arrivalMin + (M : ℕ) ∧
        (StraightMovieBridge.orientedCollector forward (X p)).footprint = (C p).footprint ∧
        (StraightMovieBridge.orientedCollector forward (X p)).normalStart = (C p).normalStart ∧
        (StraightMovieBridge.orientedCollector forward (X p)).normalLength = (C p).normalLength ∧
        (StraightMovieBridge.orientedCollector forward (X p)).axis = (C p).axis) ∧
      (∀ p, (X p).outgoing.footprint = (C p).footprint ∧ (X p).outgoing.normal = (C p).normal) ∧
      (∀ p, (X p).middle = extrudedRegion movie (orientedArrivalStart forward sourceFace arrival)
        (orientedArrivalLength forward sourceFace arrival) (C p).footprint.finsetCells) := by
    cases forward
    · simp only [Bool.false_eq_true, if_false] at hFace hTime hPhase
      let outgoing (p : Fin n) := (C p).atFace (arrival - (w p : ℤ)) (w p)
      have hCut (p : Fin n) : (outgoing p).start + ((outgoing p).width : ℤ) = arrival := by
        change arrival - (w p : ℤ) + (w p : ℤ) = arrival
        ring
      let X (p : Fin n) : StraightMovieBridge M movie :=
        ⟨outgoing p, sourceFace, (C p).width, (hCut p).trans_le hTime, (hCut p).symm ▸ hPhase,
          by simpa only [outgoing, PeriodicMovieClip.atFace, Nat.add_comm] using hDiv p⟩
      have hIncoming (p : Fin n) : (X p).incoming = C p := by
        change { C p with start := sourceFace, width := (C p).width } = C p
        have hEta : { C p with start := (C p).start, width := (C p).width } = C p := rfl
        simpa only [hFace p] using hEta
      refine ⟨X, (fun p => ⟨hIncoming p, ⟨hCut p, rfl⟩, hLow p, hHigh p, rfl, rfl, rfl, rfl⟩),
        (fun _ => ⟨rfl, rfl⟩), ?_⟩
      intro p
      change extrudedRegion movie (X p).cut (sourceFace - (X p).cut).toNat (C p).footprint.finsetCells = _
      rw [show (X p).cut = arrival from hCut p]
      rfl
    · simp only [if_true] at hFace hTime hPhase
      let X (p : Fin n) : StraightMovieBridge M movie :=
        ⟨C p, arrival, w p, (hFace p).trans_le hTime, (hFace p).symm ▸ hPhase, hDiv p⟩
      refine ⟨X, (fun p => ⟨rfl, ⟨hFace p, rfl⟩, hLow p, hHigh p, rfl, rfl, rfl, rfl⟩),
        (fun _ => ⟨rfl, rfl⟩), ?_⟩
      intro p
      change extrudedRegion movie (X p).cut (arrival - (X p).cut).toNat (C p).footprint.finsetCells = _
      rw [show (X p).cut = sourceFace from hFace p]
      rfl
  obtain ⟨X, hInfo, hOut, hMiddle⟩ := build
  refine ⟨X, hInfo, ?_⟩
  intro source middle collector
  have hSource : (Finset.univ.biUnion fun p => (StraightMovieBridge.orientedSource forward (X p)).movieCells) = source :=
    Finset.biUnion_congr rfl (fun p _ => congrArg PeriodicMovieClip.movieCells (hInfo p).1)
  have hMid : (Finset.univ.biUnion fun p => (X p).middle) = middle := by
    rw [show middle = extrudedRegion movie (orientedArrivalStart forward sourceFace arrival)
      (orientedArrivalLength forward sourceFace arrival) (Finset.univ.biUnion fun p => (C p).footprint.finsetCells) from rfl,
      extrudedRegion_biUnion]
    exact Finset.biUnion_congr rfl (fun p _ => hMiddle p)
  have hExact := StraightMovieBridge.family_oriented_readback X forward
  rw [hSource, hMid] at hExact
  have hPositive : FiniteRegionTiling P (Finset.univ.biUnion fun p => (X p).cells) := by
    apply fill M hM Finset.univ X
    · intro p _ j hj
      simpa only [(hOut p).1, (hOut p).2] using hWidths p j (by simpa only [(hOut p).2] using hj)
    · intro p _ q _ hpq
      exact Or.inl (by simpa only [(hOut p).1, (hOut q).1] using hApart hpq)
  exact ⟨hExact, hExact ▸ hPositive⟩

end ContinuousRectangleTilings
