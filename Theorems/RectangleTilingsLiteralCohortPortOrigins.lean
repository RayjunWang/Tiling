import Theorems.RectangleTilingsLiteralCohortArrayStage
import Theorems.RectangleTilingsLiteralMoviePortsUnion
import Theorems.RectangleTilingsLiteralMoviePortFootprints

/-! Read source ports at the actual arena that emitted them. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem LiteralCohortStageCertificate.port_origin
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale upper bound height : ℕ} {start cut : ℤ}
    {arena input : Finset (Site 3)} {n : ℕ} {a : Fin n → Atom P}
    (C : LiteralCohortStageCertificate P M movie scale upper bound start cut height arena input a)
    (t : Fin C.streams.count) :
    cut ≤ (C.streams.box t).lower movie ∧
      (C.streams.footprint t).finsetCells ⊆ arena \ arrayRowBase movie scale a := by
  have hIn : (C.streams.box t).finsetCells ⊆ C.ports := by
    intro x hx
    rw [← C.streams.cover]
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hx⟩
  constructor
  · let u := (C.streams.box t).lower
    have hu : u ∈ (C.streams.box t).finsetCells := by
      apply ((C.streams.box t).mem_finsetCells_iff _).mpr
      intro j
      refine ⟨le_rfl, ?_⟩
      by_cases h : j = C.streams.normal t
      · rw [h]
        exact C.streams.normal_pos t
      · exact sub_pos.mp (C.streams.transverse t j h).1
    exact ((mem_extrudedRegion _ _ _ _ u).mp (C.portsContained (hIn hu))).1
  · intro x hx
    let u : Site 4 := movie.insertNth (LiteralMoviePorts.nearMovieLevel (start + (height : ℤ)) true) x
    have hu : u ∈ (C.streams.box t).finsetCells := (C.streams.footprint_mem_iff t x).mp hx
    have h := ((mem_extrudedRegion _ _ _ _ u).mp (C.portsContained (hIn hu))).2.2
    simpa only [u, Fin.removeNth_insertNth] using h

/-- The assembled output box and normal are exactly one local source
box and its own normal; there is no new carrier choice after assembly. -/
theorem ProjectedArray.LiteralMoviePorts.biUnion_exact_source
    {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
    {κ : Type} [Fintype κ] (U : κ → Finset (Site 4))
    (S : ∀ c, LiteralMoviePorts M movie face upper bound forward (U c))
    (hSep : Pairwise fun c d => Disjoint (U c) (U d)) :
    let R := biUnion U S hSep
    ∀ t, ∃ (c : κ) (p : Fin (S c).count), R.box t = (S c).box p ∧ R.normal t = (S c).normal p := by
  classical
  intro R t
  let I := Σ c : κ, Fin (S c).count
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  exact ⟨(e t).1, (e t).2, rfl, rfl⟩

theorem ProjectedArray.LiteralMoviePorts.footprint_nonempty
    {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
    {U : Finset (Site 4)} (S : LiteralMoviePorts M movie face upper bound forward U) (t : Fin S.count) :
    (S.footprint t).finsetCells.Nonempty := by
  refine ⟨(S.footprint t).lower, ((S.footprint t).mem_finsetCells_iff _).mpr fun j => ⟨le_rfl, ?_⟩⟩
  change (S.box t).lower (movie.succAbove j) < (S.box t).upper (movie.succAbove j)
  by_cases h : movie.succAbove j = S.normal t
  · rw [h]
    exact S.normal_pos t
  · exact sub_pos.mp (S.transverse t _ h).1

end ContinuousRectangleTilings
