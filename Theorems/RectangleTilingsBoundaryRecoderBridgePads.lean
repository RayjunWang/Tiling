import Theorems.RectangleTilingsBoundaryRecoderChronology

/-! The two periodic pads contain precisely the through lanes on their
own side of a boundary-retaining recoder. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace ContinuousRectangleTilings.StraightMovieBridge

open ProjectedArray
open scoped Classical

variable {M : ℕ+} {movie : Fin 4}

theorem mem_cells_iff_interval (X : StraightMovieBridge M movie) (u : Site 4) :
    u ∈ X.cells ↔
      X.outgoing.start ≤ u movie ∧ u movie < X.arrival + (X.arrivalWidth : ℤ) ∧
      movie.removeNth u ∈ X.outgoing.footprint.finsetCells := by
  rw [X.exactCells, mem_extrudedRegion]
  have he : X.outgoing.start + (((X.outgoing.width + X.gap) + X.arrivalWidth : ℕ) : ℤ) =
      X.arrival + (X.arrivalWidth : ℤ) := by
    rw [Nat.cast_add, Nat.cast_add, X.gap_cast]
    unfold cut
    ring
  rw [he]

variable {W : EventInterval} {pad terminalMax slotWidth : ℕ} {ι κ : Type}
  (D : BoundaryRecoderChronology M W pad terminalMax slotWidth)
  (J : Finset ι) (X : ι → StraightMovieBridge M movie)
  (K : Finset κ) (Y : κ → StraightMovieBridge M movie)

theorem boundaryRecoder_bridgePads
    (hX : ∀ p ∈ J, (X p).cut = W.lower ∧
      W.lower + (pad : ℤ) ≤ (X p).arrival ∧
      (X p).arrival + ((X p).arrivalWidth : ℤ) ≤ W.upper - (D.rear : ℤ))
    (hY : ∀ q ∈ K, W.lower + (pad : ℤ) ≤ (Y q).outgoing.start ∧
      (Y q).cut ≤ W.upper - (D.rear : ℤ) ∧ (Y q).arrival = W.upper) :
    let bridges := (J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells)
    let left := J.biUnion fun p => (X p).outgoing.footprint.finsetCells
    let right := K.biUnion fun p => (Y p).outgoing.footprint.finsetCells
    (bridges.filter (fun u => W.lower ≤ u movie ∧ u movie < W.lower + (pad : ℤ)) =
      extrudedRegion movie W.lower pad left) ∧
    (bridges.filter (fun u => W.upper - (D.rear : ℤ) ≤ u movie ∧ u movie < W.upper) =
      extrudedRegion movie (W.upper - (D.rear : ℤ)) D.rear right) := by
  intro bridges left right
  constructor
  · ext u
    simp only [bridges, left, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion,
      mem_cells_iff_interval, mem_extrudedRegion]
    constructor
    · rintro ⟨(⟨p, hp, _, _, hs⟩ | ⟨q, hq, hqlo, _, _⟩), hl, hu⟩
      · exact ⟨hl, hu, ⟨p, hp, hs⟩⟩
      · have hh := (hY q hq).1; omega
    · rintro ⟨hl, hu, p, hp, hs⟩
      obtain ⟨hc, ha, _⟩ := hX p hp
      have hb : (X p).outgoing.start ≤ (X p).cut := by
        unfold cut
        exact le_add_of_nonneg_right (Int.natCast_nonneg _)
      have hw : (0 : ℤ) ≤ (X p).arrivalWidth := Int.natCast_nonneg _
      exact ⟨Or.inl ⟨p, hp, by omega, by omega, hs⟩, hl, hu⟩
  · ext u
    have he : W.upper - (D.rear : ℤ) + (D.rear : ℤ) = W.upper := by ring
    simp only [bridges, right, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion,
      mem_cells_iff_interval, mem_extrudedRegion, he]
    constructor
    · rintro ⟨(⟨p, hp, _, hpu, _⟩ | ⟨q, hq, _, _, hs⟩), hl, hu⟩
      · have hh := (hX p hp).2.2; omega
      · exact ⟨hl, hu, ⟨q, hq, hs⟩⟩
    · rintro ⟨hl, hu, q, hq, hs⟩
      obtain ⟨_, hc, ha⟩ := hY q hq
      have hb : (Y q).outgoing.start ≤ (Y q).cut := by
        unfold cut
        exact le_add_of_nonneg_right (Int.natCast_nonneg _)
      have hw : (0 : ℤ) ≤ (Y q).arrivalWidth := Int.natCast_nonneg _
      exact ⟨Or.inr ⟨q, hq, by omega, by omega, hs⟩, hl, hu⟩

end ContinuousRectangleTilings.StraightMovieBridge

