import Theorems.RectangleTilingsParallelArrayTracks
import Theorems.RectangleTilingsArrayGridPartition

/-! Literal fixed arrays in the birth-row and death-column layout. -/

set_option autoImplicit false
set_option maxHeartbeats 2350000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

def ArrayTrack.birthRow (M : ℕ+) (p : ArrayTrack P) : Fin ((M : ℕ) + 1) :=
  if p.kind = .input then 0 else (⟨p.source.height % (M : ℕ), Nat.mod_lt _ M.pos⟩ : Fin (M : ℕ)).succ

def ArrayTrack.deathColumn (M : ℕ+) (i : Fin 4) (p : ArrayTrack P) : Fin ((M : ℕ) + 1) :=
  if p.kind = .output then 0 else (⟨(p.after i).height % (M : ℕ), Nat.mod_lt _ M.pos⟩ : Fin (M : ℕ)).succ

private theorem exists_indexedTrackInventory (T : Multiset (ArrayTrack P)) :
    ∃ p : Fin T.card → ArrayTrack P, (Finset.univ : Finset (Fin T.card)).val.map p = T := by
  induction T using Quotient.inductionOn with
  | h l =>
    change ∃ p : Fin l.length → ArrayTrack P, (Finset.univ : Finset (Fin l.length)).val.map p = (l : Multiset _)
    exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]⟩

/-- Select one anchor for each use of a track. All positive updates keep
that footprint, and neutral rows use their assigned transverse strip. -/
theorem exists_literalArrayTracks_in_grid (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (scale g width : ℕ) (ha : Nat.ModEq (M : ℕ) scale 1)
    (T : Multiset (ArrayTrack P)) (B : HalfOpenLatticeBox 3)
    (hWide : footprintPackingWidth (M : ℕ) scale g T.card ≤ width)
    (hDepth : (footprintPackingWidth (M : ℕ) scale g T.card : ℤ) ≤ B.upper 2 - B.lower 2)
    (hRows : (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ) ≤ B.upper 0 - B.lower 0)
    (hCols : (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ) ≤ B.upper 1 - B.lower 1) :
    ∃ t : Fin T.card → ArrayTrack P, ∃ place : Fin T.card → Atom P,
      (Finset.univ : Finset (Fin T.card)).val.map t = T ∧
      (∀ j, (place j).tile = (t j).source.tile ∧ (place j).height = (t j).source.height ∧
        (∀ k, (place j).anchor k ≡ (t j).source.anchor k [ZMOD (M : ℤ)])) ∧
      (∀ j k (G : HalfOpenLatticeBox 3),
        (G = arrayGridStrip B 0 width ((t j).birthRow M).val ∨
          G = arrayGridStrip B 1 width ((t j).deathColumn M i).val) →
        G.lower k + (g : ℤ) ≤ (arrayFootprint i (place j) scale).lower k ∧
        (arrayFootprint i (place j) scale).upper k + (g : ℤ) ≤ G.upper k) ∧
      Pairwise (fun j k => (arrayFootprint i (place j) scale).SeparatedBy
        (arrayFootprint i (place k) scale) (g : ℤ)) ∧
      (∀ j (h : ℕ),
        footprintCharge M i {place j with height := h} = footprintCharge M i (t j).source) := by
  obtain ⟨t, ht⟩ := exists_indexedTrackInventory T
  obtain ⟨place, hPlace, hInside, hSep⟩ := exists_arrayGridPlacement M i hM T.card scale g _ _ width ha
    B (fun j => (t j).source) (fun j => (t j).birthRow M) (fun j => (t j).deathColumn M i)
    hWide hDepth hRows hCols
  refine ⟨t, place, ht, hPlace, hInside, hSep, ?_⟩
  intro j h
  have h := footprintCharge_anchor_congr M i (t j).source (place j).anchor (hPlace j).2.2
  change _ = footprintCharge M i (t j).source
  rw [← h]
  unfold footprintCharge
  rw [(hPlace j).1]

end ContinuousRectangleTilings.ProjectedArray

