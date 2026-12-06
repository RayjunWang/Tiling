import Theorems.RectangleTilingsOrientedRecodingClips
import Theorems.RectangleTilingsParkedClipLayout
import Theorems.RectangleTilingsLiteralMovieClipReadback

/-! Choose actual free parked lanes for the actual finite source clips.
All movement is transverse and preserves their original normal intervals. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper countBound : ℕ}
    {forward : Bool} {U : Finset (Site 4)}

structure RecodingLayout (S : LiteralMoviePorts M movie face upper countBound forward U)
    (W : EventInterval) (base : HalfOpenLatticeBox 3) {κ : Type}
    (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    (minimum central gap margin : ℕ) where
  shift : Fin S.count → Site 3
  before : Fin S.count → ℕ
  after : Fin S.count → ℕ
  before_bounds : ∀ p, minimum ≤ before p ∧ before p < minimum + (M : ℕ)
  after_bounds : ∀ p, minimum ≤ after p ∧ after p < minimum + (M : ℕ)
  source_complement : ∀ p, (M : ℕ) ∣ (S.asPeriodicMovieClip p).width + before p
  pair_complement : ∀ p, (M : ℕ) ∣ before p + after p
  output_phase : ∀ p, Nat.ModEq (M : ℕ) (S.asPeriodicMovieClip p).width (after p)
  central_space : ∀ p q, before p + after q + central ≤ W.width
  shift_periodic : ∀ p j, (M : ℤ) ∣ shift p j
  normal_fixed : ∀ p, shift p (S.asPeriodicMovieClip p).normal = 0
  source_nested : ∀ p, (S.asPeriodicMovieClip p).footprint.IsNestedIn base
  output_nested : ∀ p, ((S.asPeriodicMovieClip p).translateFootprint (shift p)).footprint.IsNestedIn base
  output_margin : ∀ p j, j ≠ (S.asPeriodicMovieClip p).normal →
    base.lower j + (margin : ℤ) ≤ ((S.asPeriodicMovieClip p).translateFootprint (shift p)).footprint.lower j ∧
      ((S.asPeriodicMovieClip p).translateFootprint (shift p)).footprint.upper j + (margin : ℤ) ≤ base.upper j
  output_clear_obstacles : ∀ p q, q ∈ J →
    ((S.asPeriodicMovieClip p).translateFootprint (shift p)).footprint.SeparatedBy (obstacle q) (gap : ℤ)
  output_clear_sources : ∀ p q,
    ((S.asPeriodicMovieClip p).translateFootprint (shift p)).footprint.SeparatedBy
      (S.asPeriodicMovieClip q).footprint (gap : ℤ)
  output_separated : Pairwise fun p q =>
    ((S.asPeriodicMovieClip p).translateFootprint (shift p)).footprint.SeparatedBy
      ((S.asPeriodicMovieClip q).translateFootprint (shift q)).footprint (gap : ℤ)

theorem exists_recodingLayout (S : LiteralMoviePorts M movie face upper countBound forward U)
    (W : EventInterval) (base : HalfOpenLatticeBox 3) {κ : Type}
    (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    (obstacleBound minimum central gap margin : ℕ)
    (hInside : ∀ p, (S.footprint p).IsNestedIn base)
    (hSmall : ∀ q ∈ J, ∃ n : Fin 3, ∀ j ≠ n,
      (obstacle q).upper j - (obstacle q).lower j ≤ (obstacleBound : ℤ))
    (hRoom : ∀ j,
      ((((J.card + countBound + countBound + 1) *
          (upper + (M : ℕ) + max obstacleBound upper + 2 * gap) + 2 * margin : ℕ)) : ℤ) ≤
        base.upper j - base.lower j)
    (hTime : 2 * (minimum + (M : ℕ)) + central ≤ W.width) :
    Nonempty (RecodingLayout S W base J obstacle minimum central gap margin) := by
  let C (p : Fin S.count) := S.asPeriodicMovieClip p
  have hWide (p : Fin S.count) (_hp : p ∈ (Finset.univ : Finset (Fin S.count)))
      (j : Fin 3) (hj : j ≠ (C p).normal) :
      (C p).footprint.upper j - (C p).footprint.lower j ≤ (upper : ℤ) := by
    have hne : movie.succAbove j ≠ S.normal p := fun he =>
      hj (Fin.succAbove_right_injective (he.trans (S.clipNormal_eq p).symm))
    exact (S.transverse p (movie.succAbove j) hne).2
  have hRoom' (j : Fin 3) :
      ((((J.card + (Finset.univ : Finset (Fin S.count)).card +
          (Finset.univ : Finset (Fin S.count)).card + 1) *
          (upper + (M : ℕ) + max obstacleBound upper + 2 * gap) + 2 * margin : ℕ)) : ℤ) ≤
        base.upper j - base.lower j := by
    simp only [Finset.card_univ, Fintype.card_fin]
    have hc : J.card + S.count + S.count + 1 ≤ J.card + countBound + countBound + 1 := by
      have h := S.count_le
      omega
    exact (Int.ofNat_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _)).trans (hRoom j)
  obtain ⟨δ, hData, hPair⟩ := PeriodicMovieClip.exists_parkedClips_away_from_all_source_lanes
    base Finset.univ C J obstacle obstacleBound upper gap margin
    (fun p _ => hInside p) hWide hSmall hRoom'
  choose before after hBL hBH hAL hAH hSource hPairDiv hPhase using fun p =>
    exists_two_stream_complements M (C p).width minimum
  refine ⟨⟨δ, before, after, (fun p => ⟨hBL p, hBH p⟩), (fun p => ⟨hAL p, hAH p⟩),
    hSource, hPairDiv, hPhase, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p q
    have hp := hBH p
    have hq := hAH q
    omega
  · intro p j
    exact (hData p (Finset.mem_univ p)).1 j
  · intro p
    exact (hData p (Finset.mem_univ p)).2.1
  · exact hInside
  · intro p
    exact (hData p (Finset.mem_univ p)).2.2.1
  · intro p j hj
    exact (hData p (Finset.mem_univ p)).2.2.2.2.2.1 j hj
  · intro p q hq
    exact (hData p (Finset.mem_univ p)).2.2.2.2.2.2.1 q hq
  · intro p q
    exact (hData p (Finset.mem_univ p)).2.2.2.2.2.2.2 q (Finset.mem_univ q)
  · intro p q hpq
    exact hPair (Finset.mem_univ p) (Finset.mem_univ q) hpq

namespace RecodingLayout

variable {S : LiteralMoviePorts M movie face upper countBound forward U}
    {W : EventInterval} {base : HalfOpenLatticeBox 3} {κ : Type}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {minimum central gap margin : ℕ}

def inputClip (L : RecodingLayout S W base J obstacle minimum central gap margin) (p : Fin S.count) :
    PeriodicMovieClip M movie := (S.asPeriodicMovieClip p).recodingInput W forward (L.before p)

def outputClip (L : RecodingLayout S W base J obstacle minimum central gap margin) (p : Fin S.count) :
    PeriodicMovieClip M movie := (S.asPeriodicMovieClip p).recodingOutput (L.shift p) W forward (L.after p)

def inputRegion (L : RecodingLayout S W base J obstacle minimum central gap margin) : Finset (Site 4) :=
  Finset.univ.biUnion fun p => (L.inputClip p).movieCells

def outputRegion (L : RecodingLayout S W base J obstacle minimum central gap margin) : Finset (Site 4) :=
  Finset.univ.biUnion fun p => (L.outputClip p).movieCells

theorem normalSupport (L : RecodingLayout S W base J obstacle minimum central gap margin) (p : Fin S.count) :
    (L.inputClip p).axis = (S.asPeriodicMovieClip p).axis ∧
      (L.outputClip p).axis = (S.asPeriodicMovieClip p).axis ∧
      (L.inputClip p).normalStart = (S.asPeriodicMovieClip p).normalStart ∧
      (L.outputClip p).normalStart = (S.asPeriodicMovieClip p).normalStart ∧
      (L.inputClip p).normalLength = (S.asPeriodicMovieClip p).normalLength ∧
      (L.outputClip p).normalLength = (S.asPeriodicMovieClip p).normalLength :=
  (S.asPeriodicMovieClip p).recodingPair_normalSupport (L.shift p) (L.normal_fixed p) W forward _ _

theorem regions_subset_slab (L : RecodingLayout S W base J obstacle minimum central gap margin) :
    L.inputRegion ∪ L.outputRegion ⊆ extrudedRegion movie W.lower W.width base.finsetCells := by
  have hClip (p : Fin S.count) : (L.inputClip p).movieCells ∪ (L.outputClip p).movieCells ⊆
      extrudedRegion movie W.lower W.width base.finsetCells :=
    (S.asPeriodicMovieClip p).recodingPair_subset_slab (L.shift p) W forward _ _ central
      (L.central_space p p) base.finsetCells (L.source_nested p).finsetCells_subset
      (L.output_nested p).finsetCells_subset
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
    exact hClip p (Finset.mem_union_left _ hx)
  · obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
    exact hClip p (Finset.mem_union_right _ hx)

end RecodingLayout

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
