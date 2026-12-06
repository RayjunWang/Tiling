import Theorems.RectangleTilingsOutsideBridgeArrayCharge
import Theorems.RectangleTilingsReflectedRegionCharge

/-! Read the true charge of a full outside clip from its finite original
source catalogue, including batches selected during earlier cells. -/

set_option autoImplicit false
set_option maxHeartbeats 5700000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open ProjectedArray
open scoped Classical BigOperators

variable {ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem family_outside_clip_charge
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (I : Finset ι) (X Y : ι → StraightMovieBridge M movie) (source : ι → Finset (Site 4))
    (base : Finset (Site 3)) (lo : ℤ) (height : ℕ) (hi : ℤ) (hClock : lo + (height : ℤ) = hi)
    (hX : ∀ p ∈ I, lo ≤ (X p).outgoing.start ∧ (X p).arrival + ((X p).arrivalWidth : ℤ) ≤ hi)
    (hY : ∀ p ∈ I, lo ≤ (Y p).outgoing.start ∧ (Y p).cut ≤ hi ∧ hi ≤ (Y p).arrival ∧
      (Y p).cut ≡ hi [ZMOD (M : ℤ)])
    (hInside : ∀ p ∈ I, (X p).outgoing.footprint.finsetCells ⊆ base ∧
      (Y p).outgoing.footprint.finsetCells ⊆ base)
    (hPair : (I : Set ι).PairwiseDisjoint (fun p => (X p).cells ∪ (Y p).cells))
    (hDis : ∀ p ∈ I, Disjoint (X p).cells (Y p).cells)
    (hPositive : ∀ p ∈ I, FiniteRegionTiling P (X p).cells)
    (hOriginal : ∀ p ∈ I, finiteRegionCharge P (Y p).outgoing.movieCells = finiteRegionCharge P (source p)) :
    finiteRegionCharge P ((I.biUnion fun p => (X p).cells ∪ (Y p).cells) ∩
      extrudedRegion movie lo height base) = ∑ p ∈ I, finiteRegionCharge P (source p) := by
  classical
  let W := extrudedRegion movie lo height base
  let Yclip (p : ι) := (Y p).cells.filter (fun u => lo ≤ u movie ∧ u movie < hi)
  let clip (p : ι) := (X p).cells ∪ Yclip p
  have hRead (p : ι) (hp : p ∈ I) : ((X p).cells ∪ (Y p).cells) ∩ W = clip p := by
    ext u
    simp only [W, clip, Yclip, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      mem_extrudedRegion, hClock]
    constructor
    · rintro ⟨hx | hy, hl, hu, _⟩
      · exact Or.inl hx
      · exact Or.inr ⟨hy, hl, hu⟩
    · rintro (hx | ⟨hy, hl, hu⟩)
      · obtain ⟨hlo, hhi, hb⟩ := ((X p).movieCells_mem u).mp hx
        exact ⟨Or.inl hx, (hX p hp).1.trans hlo, hhi.trans_le (hX p hp).2, (hInside p hp).1 hb⟩
      · exact ⟨Or.inr hy, hl, hu, (hInside p hp).2 (((Y p).movieCells_mem u).mp hy).2.2⟩
  have hAll : (I.biUnion fun p => (X p).cells ∪ (Y p).cells) ∩ W = I.biUnion clip := by
    ext u
    constructor
    · intro hu
      obtain ⟨hUnion, hSlab⟩ := Finset.mem_inter.mp hu
      obtain ⟨p, hp, hPort⟩ := Finset.mem_biUnion.mp hUnion
      exact Finset.mem_biUnion.mpr ⟨p, hp, hRead p hp ▸ Finset.mem_inter.mpr ⟨hPort, hSlab⟩⟩
    · intro hu
      obtain ⟨p, hp, hc⟩ := Finset.mem_biUnion.mp hu
      rw [← hRead p hp] at hc
      obtain ⟨hPort, hSlab⟩ := Finset.mem_inter.mp hc
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hp, hPort⟩, hSlab⟩
  have hClips : (I : Set ι).PairwiseDisjoint clip := by
    intro p hp q hq hne
    change Disjoint (clip p) (clip q)
    rw [← hRead p hp, ← hRead q hq]
    exact (hPair hp hq hne).mono Finset.inter_subset_left Finset.inter_subset_left
  change finiteRegionCharge P ((I.biUnion fun p => (X p).cells ∪ (Y p).cells) ∩ W) = _
  rw [hAll, finiteRegionCharge_biUnion_disjoint _ _ _ hClips]
  apply Finset.sum_congr rfl
  intro p hp
  have hPY := hY p hp
  change finiteRegionCharge P ((X p).cells ∪ Yclip p) = _
  rw [finiteRegionCharge_union _ _ _ ((hDis p hp).mono_right (Finset.filter_subset _ _)),
    (hPositive p hp).charge_eq_zero, zero_add]
  exact (OnlineParkedLedger.bridge_outside_trueCharge hP hM (Y p) lo hi
    hPY.1 hPY.2.1 hPY.2.2.1 hPY.2.2.2).trans (hOriginal p hp)

theorem reflected_family_clip_charge
    (I : Finset ι) (source : ι → Finset (Site 4)) (W : Finset (Site 4))
    (h : finiteRegionCharge P W = ∑ p ∈ I, finiteRegionCharge P (source p)) :
    finiteRegionCharge P (reflectRegion movie 0 W) =
      ∑ p ∈ I, finiteRegionCharge P (reflectRegion movie 0 (source p)) := by
  have hr := congrArg (reflectedChargeMap P movie 0) h
  simpa only [map_sum, reflectedChargeMap_finiteRegion] using hr

end ContinuousRectangleTilings.StraightMovieBridge
