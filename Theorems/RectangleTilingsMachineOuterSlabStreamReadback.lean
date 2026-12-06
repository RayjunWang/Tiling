import Theorems.RectangleTilingsBoundaryRecoderBridgePads
import Theorems.RectangleTilingsActualMachineWorldAssembly

/-! Distinguish the old through lanes from the original machine source
boxes on either end slab, using the actual bridge endpoints. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge
open scoped Classical

theorem machine_outerSlab_stream_readback {ι κ σ : Type} {M : ℕ+} {movie : Fin 4}
    (base : Finset (Site 3)) (start : ℤ) (height : ℕ) (forward : Bool)
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie)
    (E : Finset σ) (other : σ → Finset (Site 4))
    (hThrough : ∀ p ∈ J, (X p).outgoing.start ≤ start ∧
      start + (height : ℤ) ≤ (X p).arrival + (X p).arrivalWidth ∧
      (X p).outgoing.footprint.finsetCells ⊆ base)
    (hSource : ∀ p ∈ K,
      (if forward then (Y p).cut = start + (height : ℤ) ∧ start ≤ (Y p).outgoing.start
      else (Y p).arrival = start ∧ (Y p).incoming.width ≤ height) ∧
      (Y p).outgoing.footprint.finsetCells ⊆ base)
    (hAbsent : ∀ p ∈ E, ∀ u ∈ other p, u movie < start ∨ start + (height : ℤ) ≤ u movie) :
    let through := J.biUnion (fun p => (X p).outgoing.footprint.finsetCells)
    let sources := K.biUnion (fun p => (if forward then (Y p).outgoing else (Y p).incoming).movieCells)
    let streams := ((J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells)) ∪ E.biUnion other
    streams ∩ extrudedRegion movie start height base =
      sources ∪ extrudedRegion movie start height through := by
  intro through sources streams
  have hTerminal (p : κ) (hp : p ∈ K) (u : Site 4) :
      u ∈ (Y p).cells ∧ u ∈ extrudedRegion movie start height base ↔
        u ∈ (if forward then (Y p).outgoing else (Y p).incoming).movieCells := by
    obtain ⟨hPhase, hBase⟩ := hSource p hp
    rw [mem_cells_iff_interval, mem_extrudedRegion, PeriodicMovieClip.movieCells, mem_extrudedRegion]
    have hSort := (Y p).ordered
    have hCut : (Y p).cut = (Y p).outgoing.start + (Y p).outgoing.width := rfl
    have hWidth : 0 ≤ ((Y p).arrivalWidth : ℤ) := Int.natCast_nonneg _
    cases forward
    · simp only [Bool.false_eq_true, if_false] at hPhase ⊢
      change (((Y p).outgoing.start ≤ u movie ∧ u movie < (Y p).arrival + (Y p).arrivalWidth ∧
        movie.removeNth u ∈ (Y p).outgoing.footprint.finsetCells) ∧
        (start ≤ u movie ∧ u movie < start + (height : ℤ) ∧ movie.removeNth u ∈ base)) ↔
          (Y p).arrival ≤ u movie ∧ u movie < (Y p).arrival + (Y p).arrivalWidth ∧
          movie.removeNth u ∈ (Y p).outgoing.footprint.finsetCells
      have hW : ((Y p).arrivalWidth : ℤ) ≤ height := Int.ofNat_le.mpr hPhase.2
      have hs : (Y p).outgoing.start ≤ (Y p).cut := by rw [hCut]; exact le_add_of_nonneg_right (Int.natCast_nonneg _)
      constructor
      · rintro ⟨⟨_, ht, hb⟩, hl, _, _⟩
        exact ⟨hPhase.1.symm ▸ hl, ht, hb⟩
      · rintro ⟨hl, hu, hb⟩
        exact ⟨⟨by omega, hu, hb⟩, by omega, by omega, hBase hb⟩
    · simp only [if_true] at hPhase ⊢
      have hs : (Y p).cut ≤ (Y p).arrival + (Y p).arrivalWidth := hSort.trans (le_add_of_nonneg_right hWidth)
      constructor
      · rintro ⟨⟨hl, _, hb⟩, _, hu, _⟩
        exact ⟨hl, by omega, hb⟩
      · rintro ⟨hl, hu, hb⟩
        exact ⟨⟨hl, by omega, hb⟩, by omega, by omega, hBase hb⟩
  ext u
  simp only [streams, sources, through, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨(⟨p, hp, h⟩ | ⟨p, hp, h⟩) | ⟨p, hp, h⟩, ht⟩
    · obtain ⟨hl, hu, _⟩ := (mem_extrudedRegion _ _ _ _ u).mp ht
      exact Or.inr ((mem_extrudedRegion _ _ _ _ u).mpr
        ⟨hl, hu, Finset.mem_biUnion.mpr ⟨p, hp, ((X p).mem_cells_iff_interval u).mp h |>.2.2⟩⟩)
    · exact Or.inl ⟨p, hp, (hTerminal p hp u).mp ⟨h, ht⟩⟩
    · obtain ⟨hl, hu, _⟩ := (mem_extrudedRegion _ _ _ _ u).mp ht
      obtain h' | h' := hAbsent p hp u h <;> omega
  · rintro (⟨p, hp, h⟩ | h)
    · obtain ⟨hs, ht⟩ := (hTerminal p hp u).mpr h
      exact ⟨Or.inl (Or.inr ⟨p, hp, hs⟩), ht⟩
    · obtain ⟨hl, hu, hb⟩ := (mem_extrudedRegion _ _ _ _ u).mp h
      obtain ⟨p, hp, hb⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨hx, hy, hBase⟩ := hThrough p hp
      exact ⟨Or.inl (Or.inl ⟨p, hp, ((X p).mem_cells_iff_interval u).mpr ⟨hx.trans hl, hu.trans_le hy, hb⟩⟩),
        (mem_extrudedRegion _ _ _ _ u).mpr ⟨hl, hu, hBase hb⟩⟩

end ContinuousRectangleTilings.StraightMovieBridge
