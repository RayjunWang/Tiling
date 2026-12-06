import Theorems.RectangleTilingsPlacedParticleCharge
import Theorems.RectangleTilingsSparseDetourStages

/-!
# Positive stages for particle packets

An upward update fills the literal interval between the input prefix and
output tail. The exterior of the packet carrier is tiled independently,
with all stationary columns kept reserved.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle

open SparseDetourStages

theorem tailPrismCells_between_reserves (F : Finset (Site 2)) (start : ℤ)
    (H before after : ℕ) (hba : before ≤ after) (haH : after ≤ H) :
    let reserved := tailPrismCells start before F ∪
      tailPrismCells (start + (after : ℤ)) (H - after) F
    reserved ⊆ tailPrismCells start H F ∧
      tailPrismCells start H F \ reserved =
        tailPrismCells (start + (before : ℤ)) (after - before) F := by
  dsimp only
  constructor
  · intro u hu
    simp only [Finset.mem_union, mem_tailPrismCells, Nat.cast_sub haH] at hu
    apply (mem_tailPrismCells _ _ _ u).mpr
    rcases hu with ⟨hl, hh, hf⟩ | ⟨hl, hh, hf⟩ <;> exact ⟨by omega, by omega, hf⟩
  · ext u
    simp only [Finset.mem_union, Finset.mem_sdiff, mem_tailPrismCells,
      Nat.cast_sub hba, Nat.cast_sub haH]
    by_cases hf : (fun j : Fin 2 => u j.succ) ∈ F
    · simp only [hf, and_true]
      omega
    · simp [hf]

/-- Glue a positively tiled packet block to the actual periodic
background and keep the stationary columns and the literal reserves. -/
theorem fixedFootprint_stage_of_block {P : Finset (Box 3)}
    (base obstacles F : Finset (Site 2)) (start : ℤ) (H before after : ℕ)
    (hba : before ≤ after) (haH : after ≤ H) (hsub : F ⊆ base) (hd : Disjoint F obstacles)
    (hbackground : FiniteRegionTiling P (tailPrismCells start H (base \ (F ∪ obstacles))))
    (hblock : FiniteRegionTiling P (tailPrismCells (start + (before : ℤ)) (after - before) F)) :
    FiniteRegionTiling P (region base obstacles F F start H before (H - after)) := by
  have he : start + (H : ℤ) - ((H - after : ℕ) : ℤ) = start + (after : ℤ) := by
    rw [Nat.cast_sub haH]
    ring
  unfold region
  rw [he]
  obtain ⟨hres, hcomp⟩ := tailPrismCells_between_reserves F start H before after hba haH
  apply assemble_particle_sweep _ _ _ _ _ _ hsub hd hbackground _ hres
  rw [hcomp]
  exact hblock

/-- A tiled packet block produces a full positive stage once the
stationary columns and packet carrier have the stated geometric clearance. -/
theorem exists_fixedFootprintStage_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (base F : HalfOpenLatticeBox 2) (T : Finset ι)
      (stationary : ι → HalfOpenLatticeBox 2) (start : ℤ) (H before after : ℕ),
      StageGeometry C base T stationary F →
      (∀ i, (C : ℤ) ≤ F.upper i - F.lower i) →
      (M : ℕ) ∣ H → before ≤ after → after ≤ H →
      FiniteRegionTiling P (tailPrismCells (start + (before : ℤ)) (after - before) F.finsetCells) →
      FiniteRegionTiling P (region base.finsetCells (T.biUnion fun t => (stationary t).finsetCells)
        F.finsetCells F.finsetCells start H before (H - after)) := by
  obtain ⟨C, hC, hfill⟩ := hP.exists_periodicPuncturedBackground_three (M : ℕ) (fun R hR => hM R hR 0)
  refine ⟨C, hC, fun base F T stationary start H before after hG hF hH hba haH hblock => ?_⟩
  have hbackground := hfill base (holeTags T) (taggedHole F stationary) hG.baseThick hG.nested
    (fun t ht i => by
      cases t with
      | none => exact hF i
      | some x => exact hG.stationaryThick x (by simpa [holeTags] using ht) i)
    hG.lowerGap hG.upperGap hG.separated start H hH
  rw [tagged_union] at hbackground
  have hsub : F.finsetCells ⊆ base.finsetCells := by
    intro u hu
    apply (base.mem_finsetCells_iff u).mpr
    intro i
    have hi := (F.mem_finsetCells_iff u).mp hu i
    have hs : F.IsNestedIn base := hG.nested none (by simp [holeTags])
    exact ⟨(hs i).1.trans hi.1, hi.2.trans_le (hs i).2.2⟩
  have hsep : Disjoint F.finsetCells (T.biUnion fun t => (stationary t).finsetCells) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hv
    have hsep : F.SeparatedBy (stationary t) (6 * (C : ℤ)) :=
      hG.separated none (by simp [holeTags]) (some t) (by simpa [holeTags] using ht) (by simp)
    exact Finset.disjoint_left.mp (hsep.disjoint_finsetCells (by positivity)) hu hut
  exact fixedFootprint_stage_of_block _ _ _ _ _ _ _ hba haH hsub hsep hbackground hblock

/-- The footprint of the original tile packet has the same cell sides
as the tile, multiplied by the physical particle side. -/
def updatePacketFootprint (R : Box 3) (a : ℕ) (p : Site 2) : HalfOpenLatticeBox 2 :=
  runGeometryBox p fun i => a * (R i.succ : ℕ)

theorem updatePacket_prism_eq (R : Box 3) (a : ℕ) (p : Site 2) (h : ℤ) (L : ℕ) :
    tailPrismBox h L (updatePacketFootprint R a p) =
      ParticleUpdates.prism 0 R a (anchorAtHeight p h) L := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    refine Fin.cases ?_ (fun i => ?_) j <;>
    simp [tailPrismBox, updatePacketFootprint, ParticleUpdates.prism, ParticleUpdates.prismSide,
      runGeometryBox, Fin.succ_ne_zero]

theorem updatePacket_block_positive {P : Finset (Box 3)} (R : ↥P)
    (a : ℕ) (p : Site 2) (h : ℤ) (L : ℕ) (hL : (R.val 0 : ℕ) ∣ L) :
    FiniteRegionTiling P (tailPrismCells h L (updatePacketFootprint R.val a p).finsetCells) := by
  rw [tailPrismCells_box, updatePacket_prism_eq]
  exact ParticleUpdates.prism_positive 0 R a _ L hL

/-- A packet of adjacent particles of one type admits a birth or death
block when the common height or a transverse side is period-divisible. -/
theorem exists_periodicParticleBlock_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (F : HalfOpenLatticeBox 2) (h : ℤ) (L : ℕ),
      (∀ i, (C : ℤ) ≤ F.upper i - F.lower i) → C ≤ L →
      ((M : ℕ) ∣ L ∨ ∃ i, ((M : ℕ) : ℤ) ∣ F.upper i - F.lower i) →
      FiniteRegionTiling P (tailPrismCells h L F.finsetCells) := by
  obtain ⟨C, hfill⟩ := hP.exists_periodicAxisBoxTiling_threshold_three (M : ℕ) hM
  refine ⟨C, fun F h L hw hL hd => ?_⟩
  rw [tailPrismCells_box]
  apply hfill
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [tailPrismBox] using (Int.ofNat_le.mpr hL)
    · simpa [tailPrismBox] using hw j
  · rcases hd with hperiod | ⟨j, hperiod⟩
    · refine ⟨0, ?_⟩
      have hm : ((M : ℕ) : ℤ) ∣ (L : ℤ) := by exact_mod_cast hperiod
      simpa [tailPrismBox] using hm
    · exact ⟨j.succ, by simpa [tailPrismBox] using hperiod⟩

end ContinuousRectangleTilings.TypedParticle
