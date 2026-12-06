import Theorems.RectangleTilingsReverseCollectorBridges
import Theorems.RectangleTilingsScheduledStreamPhase

/-! Exact phase-cell reserves for streams entering from either end. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}

theorem reverseCollectorBridgeFamily_readback {ι : Type*} (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (C : LiteralMovieChronology start finish M) (emit : ι → Fin C.count)
    (hCut : ∀ p ∈ J, (X p).cut = (C.cell (emit p).val).upper)
    (hArrival : ∀ p ∈ J, finish ≤ (X p).arrival)
    (hFit : ∀ p ∈ J, (X p).outgoing.width ≤ (C.cell (emit p).val).width)
    (k : ℕ) (hk : k < C.count) :
    let I := C.cell k
    let live := J.filter (fun p => (emit p).val < k)
    let here := J.filter (fun p => k = (emit p).val)
    (J.biUnion fun p => (X p).cells).filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) =
      extrudedRegion movie I.lower I.width (live.biUnion fun p => (X p).outgoing.footprint.finsetCells) ∪
        here.biUnion (fun p => (X p).outgoing.movieCells) := by
  classical
  intro I live here
  have hEach (p : ι) (hp : p ∈ J) := (X p).reverseCollectorCell_readback C (emit p)
    (hCut p hp) (hArrival p hp) (hFit p hp) k hk
  rw [extrudedRegion_biUnion, Finset.filter_biUnion]
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union, live, here, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, hX, htime⟩
    have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) :=
      Finset.mem_filter.mpr ⟨hX, htime⟩
    rw [hEach p hp] at hClip
    rcases lt_trichotomy (emit p).val k with hb | he | ha
    · simp only [if_pos hb] at hClip
      exact Or.inl ⟨p, ⟨hp, hb⟩, hClip⟩
    · simp only [if_neg (not_lt_of_ge he.ge), if_pos he.symm] at hClip
      exact Or.inr ⟨p, ⟨hp, he.symm⟩, hClip⟩
    · simpa only [if_neg (not_lt_of_ge ha.le), if_neg ha.ne, Finset.notMem_empty] using hClip
  · rintro (⟨p, ⟨hp, hb⟩, hu⟩ | ⟨p, ⟨hp, he⟩, hu⟩)
    · have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) := by
        rw [hEach p hp, if_pos hb]
        exact hu
      exact ⟨p, hp, Finset.mem_filter.mp hClip⟩
    · have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) := by
        rw [hEach p hp, if_neg (not_lt_of_ge he.le), if_pos he]
        exact hu
      exact ⟨p, hp, Finset.mem_filter.mp hClip⟩

end ContinuousRectangleTilings.StraightMovieBridge
