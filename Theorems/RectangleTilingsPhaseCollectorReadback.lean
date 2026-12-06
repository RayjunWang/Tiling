import Theorems.RectangleTilingsPhaseStationaryCells
import Theorems.RectangleTilingsPhaseWrapperRestore

/-! Literal carrier readback for an assembled phase collector. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

/-- All phase-aligned old cells are read on their exact clipped
supports. This includes whole physical rooms crossing a cap cut. -/
theorem phaseNormalClip_stationaryFamily {ι : Type*} (I : Finset ι)
    (B : ι → HalfOpenLatticeBox 3) (movie i : Fin 4) (hne : i ≠ movie)
    (time : ℤ) (height M : ℕ) (hM : M ∣ height) (start finish : ℤ) :
    let C (p : ι) := extrudedBox movie time height (B p)
    let lo (p : ι) := max start ((C p).lower i)
    let hi (p : ι) := min finish ((C p).upper i)
    let active := I.filter (fun p => lo p ≤ hi p)
    let width (p : ι) := (hi p - lo p).toNat
    let base (p : ι) := projectedLatticeBox (phaseNormalClip (C p) i start finish) i
    (∀ p ∈ active, lo p + (width p : ℤ) = hi p ∧
      ∃ j, (M : ℤ) ∣ (base p).upper j - (base p).lower j) ∧
    (∀ p ∈ active, extrudedRegion i (lo p) (width p) (base p).finsetCells =
      (phaseNormalClip (C p) i start finish).finsetCells) ∧
    (active.biUnion fun p => extrudedRegion i (lo p) (width p) (base p).finsetCells) =
      (I.biUnion fun p => (C p).finsetCells).filter (fun u => start ≤ u i ∧ u i < finish) := by
  classical
  intro C lo hi active width base
  have h (p : ι) (hp : p ∈ active) :=
    phaseNormalClip_movieCell_readback movie i hne time height M hM (B p) start finish (Finset.mem_filter.mp hp).2
  have hCells (p : ι) (hp : p ∈ active) : extrudedRegion i (lo p) (width p) (base p).finsetCells =
      (phaseNormalClip (C p) i start finish).finsetCells := (h p hp).1.symm
  refine ⟨fun p hp => (h p hp).2, hCells, ?_⟩
  rw [Finset.biUnion_congr rfl hCells, ← phaseNormalClip_biUnion I C i start finish]
  ext u
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hu⟩
    exact ⟨p, (Finset.mem_filter.mp hp).1, hu⟩
  · rintro ⟨p, hp, hu⟩
    have hNorm := (mem_phaseNormalClip (C p) i start finish u).mp hu
    have hC := ((C p).mem_finsetCells_iff u).mp hNorm.1 i
    have hlo : lo p ≤ u i := max_le hNorm.2.1 hC.1
    have hhi : u i < hi p := lt_min hNorm.2.2 hC.2
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hlo.trans hhi.le⟩, hu⟩

/-- A full wrapper containing the two outer caps leaves the exterior
entirely in the central phase strip. This equality retains the actual
old cells and target windows on their original supports. -/
theorem phaseStrip_readback_of_reservedCaps (ambient : HalfOpenLatticeBox 4) (i : Fin 4)
    (start : ℤ) (length : ℕ) (hLo : ambient.lower i ≤ start)
    (hHi : start + (length : ℤ) ≤ ambient.upper i)
    (old target : Finset (Site 4))
    (hCap : ∀ u ∈ ambient.finsetCells, u i < start ∨ start + (length : ℤ) ≤ u i → u ∈ old) :
    let central := extrudedRegion i start length (projectedLatticeBox ambient i).finsetCells
    let clipped := old.filter fun u => start ≤ u i ∧ u i < start + (length : ℤ)
    central \ (clipped ∪ target) = ambient.finsetCells \ (old ∪ target) := by
  intro central clipped
  have hMembership (u : Site 4) : u ∈ central ↔
      u ∈ ambient.finsetCells ∧ start ≤ u i ∧ u i < start + (length : ℤ) := by
    have hBox : extrudedBox i start length (projectedLatticeBox ambient i) =
        ambient.axisSlab i start (start + (length : ℤ)) := by
      apply HalfOpenLatticeBox.ext <;> funext j <;>
        obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
      · simp [HalfOpenLatticeBox.axisSlab]
      · simp [HalfOpenLatticeBox.axisSlab, Function.update_of_ne (Fin.succAbove_ne i k),
          projectedLatticeBox, Fin.removeNth]
      · simp [HalfOpenLatticeBox.axisSlab]
      · simp [HalfOpenLatticeBox.axisSlab, Function.update_of_ne (Fin.succAbove_ne i k),
          projectedLatticeBox, Fin.removeNth]
    rw [show central = _ from extrudedRegion_box _ _ _ _, hBox, ambient.mem_axisSlab_finsetCells]
    constructor
    · rintro ⟨hl, hh, hBase⟩
      refine ⟨(ambient.mem_finsetCells_iff u).mpr ?_, hl, hh⟩
      intro j
      by_cases h : j = i
      · subst j
        exact ⟨hLo.trans hl, hh.trans_le hHi⟩
      · exact hBase j h
    · rintro ⟨hu, hl, hh⟩
      exact ⟨hl, hh, fun j _ => (ambient.mem_finsetCells_iff u).mp hu j⟩
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_union, hMembership, clipped, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hu, hl, hh⟩, hn⟩
    exact ⟨hu, fun h => hn (h.imp (fun h => ⟨h, hl, hh⟩) id)⟩
  · rintro ⟨hu, hn⟩
    have hl : start ≤ u i := le_of_not_gt (fun h => hn (Or.inl (hCap u hu (Or.inl h))))
    have hh : u i < start + (length : ℤ) := lt_of_not_ge (fun h => hn (Or.inl (hCap u hu (Or.inr h))))
    exact ⟨⟨hu, hl, hh⟩, fun h => hn (h.imp And.left id)⟩

end ContinuousRectangleTilings

