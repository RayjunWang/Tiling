import Theorems.RectangleTilingsExtendedOrdinaryBankCertificate
import Theorems.RectangleTilingsProtectedRunOrdinaryClearance

/-! The earlier ordinary cells retain the exact ownership of the run
channels that they actually removed from the wrapped physical world. -/
set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}

def channelCells {k : Fin C.count} (D : OutsideCellBatch C movie base k) : Finset (Site 4) :=
  Finset.univ.biUnion fun p => (D.original p).cells ∪ (D.parked p).cells

@[simp] theorem channelCells_empty (k : Fin C.count) :
    (empty (movie := movie) (base := base) k).channelCells = ∅ := by
  unfold channelCells
  change (Finset.univ : Finset (Fin 0)).biUnion _ = ∅
  simp

theorem whole_channels_eq_by_cell (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k) :
    (Finset.univ : Finset (Key D)).biUnion (fun p => (originalAt D p).cells ∪ (parkedAt D p).cells) =
      (Finset.univ : Finset (Fin C.count)).biUnion (fun k => (D k).channelCells) := by
  ext u
  constructor
  · intro h
    obtain ⟨⟨k, p⟩, _, hp⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩⟩
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hk
    exact Finset.mem_biUnion.mpr ⟨⟨k, p⟩, Finset.mem_univ _, hp⟩

theorem whole_channels_owned_by_cell (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
    (physical : Finset (Site 4)) (owner : Fin C.count → Finset (Site 4))
    (hOwner : ∀ k, (D k).channelCells ∩ physical = owner k) :
    ((Finset.univ : Finset (Key D)).biUnion (fun p => (originalAt D p).cells ∪ (parkedAt D p).cells)) ∩ physical =
      (Finset.univ : Finset (Fin C.count)).biUnion owner := by
  rw [whole_channels_eq_by_cell]
  ext u
  constructor
  · intro h
    obtain ⟨hk, hp⟩ := Finset.mem_inter.mp h
    obtain ⟨k, _, hx⟩ := Finset.mem_biUnion.mp hk
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hOwner k ▸ Finset.mem_inter.mpr ⟨hx, hp⟩⟩
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hx, hp⟩ := Finset.mem_inter.mp ((hOwner k).symm ▸ hk)
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hx⟩, hp⟩

theorem whole_channels_reflected_ownership (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
    (physical : Finset (Site 4)) (owner : Fin C.count → Finset (Site 4))
    (hOwner : ∀ k, (D k).channelCells ∩ reflectRegion movie 0 physical = reflectRegion movie 0 (owner k)) :
    ((Finset.univ : Finset (Key D)).biUnion (fun p => ((originalAt D p).reflect 0).cells ∪ ((parkedAt D p).reflect 0).cells)) ∩
      physical = (Finset.univ : Finset (Fin C.count)).biUnion owner := by
  have h := whole_channels_owned_by_cell D (reflectRegion movie 0 physical) (fun k => reflectRegion movie 0 (owner k)) hOwner
  have hr : reflectRegion movie 0 ((Finset.univ : Finset (Key D)).biUnion
      (fun p => (originalAt D p).cells ∪ (parkedAt D p).cells)) =
      (Finset.univ : Finset (Key D)).biUnion
        (fun p => ((originalAt D p).reflect 0).cells ∪ ((parkedAt D p).reflect 0).cells) := by
    rw [reflectRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    rw [reflectRegion_union, StraightMovieBridge.reflect_cells, StraightMovieBridge.reflect_cells]
  ext u
  let x := reflectSite movie 0 u
  have he := Finset.ext_iff.mp h x
  have hR : reflectRegion movie 0 ((Finset.univ : Finset (Fin C.count)).biUnion owner) =
      (Finset.univ : Finset (Fin C.count)).biUnion (fun k => reflectRegion movie 0 (owner k)) :=
    reflectRegion_biUnion _ _ _ _
  rw [← hR, Finset.mem_inter] at he
  rw [← hr, Finset.mem_inter]
  simp only [mem_reflectRegion] at he ⊢
  have hx : reflectSite movie 0 x = u := reflectSite_involutive movie 0 u
  rwa [hx] at he

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch
