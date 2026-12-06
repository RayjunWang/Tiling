import Theorems.RectangleTilingsPositiveTimedNativeBatch
import Theorems.RectangleTilingsCausalHoldingRoomCatalogue

/-! Register the unchanged active native columns, actual stored array
footprints and earlier parked rods under distinct literal keys. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {ι σ : Type} {M : ℕ+} {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

namespace OrdinaryRecodingRegistry

def active (nativeKeys : Finset ι) (held : ArrayBoundary P movie scale) (σ : Type) :
    Finset (ι ⊕ (ArrayCarrier P ⊕ σ)) :=
  nativeKeys.disjSum (held.carriers.disjSum ∅)

def keys (nativeKeys : Finset ι) (held : ArrayBoundary P movie scale) (fixed : Finset σ) :
    Finset (ι ⊕ (ArrayCarrier P ⊕ σ)) :=
  nativeKeys.disjSum (held.carriers.disjSum fixed)

def box (native : ι → HalfOpenLatticeBox 3) (held : ArrayBoundary P movie scale)
    (clip : σ → PeriodicMovieClip M movie) : ι ⊕ (ArrayCarrier P ⊕ σ) → HalfOpenLatticeBox 3 :=
  Sum.elim native (Sum.elim (fun p => arrayFootprint movie (held.atom p) scale) (fun p => (clip p).footprint))

theorem active_subset (nativeKeys : Finset ι) (held : ArrayBoundary P movie scale) (fixed : Finset σ) :
    active nativeKeys held σ ⊆ keys nativeKeys held fixed := by
  intro p hp
  rcases p with p | (p | p)
  · exact Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mp hp)
  · exact Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr
      (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hp)))
  · exact (Finset.notMem_empty p (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hp))).elim

theorem active_card (nativeKeys : Finset ι) (held : ArrayBoundary P movie scale) :
    (active nativeKeys held σ).card = nativeKeys.card + held.carriers.card := by
  simp [active]

theorem active_read (nativeKeys : Finset ι) (native : ι → HalfOpenLatticeBox 3)
    (held : ArrayBoundary P movie scale) (clip : σ → PeriodicMovieClip M movie) :
    (active nativeKeys held σ).biUnion (fun p => (box native held clip p).finsetCells) =
      (nativeKeys.biUnion (fun p => (native p).finsetCells)) ∪ held.footprintSupport := by
  ext x
  simp only [active, box, ArrayBoundary.footprintSupport, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨p | (p | p), hp, hx⟩
    · exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, hx⟩
    · exact Or.inr ⟨p, Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hp), hx⟩
    · exact (Finset.notMem_empty p (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hp))).elim
  · rintro (⟨p, hp, hx⟩ | ⟨p, hp, hx⟩)
    · exact ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, hx⟩
    · exact ⟨.inr (.inl p), Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hp), hx⟩

theorem fixed_registered (nativeKeys : Finset ι) (native : ι → HalfOpenLatticeBox 3)
    (held : ArrayBoundary P movie scale) (fixed : Finset σ) (clip : σ → PeriodicMovieClip M movie)
    (p : σ) (hp : p ∈ fixed) :
    Sum.inr (Sum.inr p) ∈ keys nativeKeys held fixed ∧
      box native held clip (Sum.inr (Sum.inr p)) = (clip p).footprint :=
  ⟨Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr hp), rfl⟩

theorem active_pairwise (nativeKeys : Finset ι) (native : ι → HalfOpenLatticeBox 3)
    (held : ArrayBoundary P movie scale) (clip : σ → PeriodicMovieClip M movie) (gap : ℤ)
    (hNative : (nativeKeys : Set ι).Pairwise fun p q => (native p).SeparatedBy (native q) gap)
    (hHeld : (held.carriers : Set (ArrayCarrier P)).Pairwise fun p q => (arrayFootprint movie (held.atom p) scale).SeparatedBy
      (arrayFootprint movie (held.atom q) scale) gap)
    (hCross : ∀ p ∈ nativeKeys, ∀ q ∈ held.carriers, (native p).SeparatedBy (arrayFootprint movie (held.atom q) scale) gap) :
    ((active nativeKeys held σ : Finset _) : Set _).Pairwise fun p q => (box native held clip p).SeparatedBy (box native held clip q) gap := by
  rintro (p | (p | p)) hp (q | (q | q)) hq hn
  all_goals change _ ∈ active nativeKeys held σ at hp hq
  all_goals simp only [active, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hp hq
  all_goals try exact (Finset.notMem_empty _ hp).elim
  all_goals try exact (Finset.notMem_empty _ hq).elim
  · exact hNative hp hq (fun he => hn (congrArg Sum.inl he))
  · exact hCross p hp q hq
  · exact (hCross q hq p hp).symm
  · exact hHeld hp hq (fun he => hn (congrArg (fun t => Sum.inr (Sum.inl t)) he))

end OrdinaryRecodingRegistry
end ContinuousRectangleTilings.ProjectedArray
