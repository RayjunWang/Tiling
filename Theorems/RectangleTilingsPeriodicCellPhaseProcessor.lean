import Theorems.RectangleTilingsPeriodicProcessorDomain

/-! Read a processor's stationary complex from its actual aligned cells. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

/-- A phase processor can use a positive chart around a literal complex
of aligned cells. The old cells may share faces. Exact projected
neutrality and disjointness of the target footprints are automatic. -/
theorem TwoAxisCondition.commonTransport_phaseStrip_of_periodicCells_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) {κ ι : Type*} (i : Fin 4) (M n : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) (start : ℤ) (B : HalfOpenLatticeBox 3)
    (hB : ∀ j, B.lower j ≤ B.upper j) (hBPeriod : ∃ j, (M : ℤ) ∣ B.upper j - B.lower j)
    (I : Finset ι) (lower : ι → ℤ) (width : ι → ℕ) (H : ι → HalfOpenLatticeBox 3)
    (hL : ∀ t ∈ I, lower t ≡ start [ZMOD (M : ℤ)])
    (hU : ∀ t ∈ I, lower t + (width t : ℤ) ≡ start [ZMOD (M : ℤ)])
    (hNest : ∀ p ∈ I, (H p).IsNestedIn B)
    (hPeriod : ∀ p ∈ I, ∃ j, (M : ℤ) ∣ (H p).upper j - (H p).lower j)
    (S : Finset κ) (normal : κ → Fin 4) (lo : κ → ℤ) (len : κ → ℕ) (F : κ → HalfOpenLatticeBox 3)
    (hLen : ∀ t ∈ S, M ∣ len t)
    (hDis : (S : Set κ).PairwiseDisjoint (fun t => extrudedRegion (normal t) (lo t) (len t) (F t).finsetCells))
    (hZero : finiteRegionCharge P (S.biUnion (fun t => extrudedRegion (normal t) (lo t) (len t) (F t).finsetCells)) = 0) :
    let Q := ContinuousRectangleTilings.deleteAxisPalette P i
    let phase := S.filter fun t => normal t = i ∧ lo t ≡ start [ZMOD (M : ℤ)]
    let carriers := I.biUnion fun t => extrudedRegion i (lower t) (width t) (H t).finsetCells
    let target := phase.biUnion fun t => extrudedRegion i (lo t) (len t) (F t).finsetCells
    let z (k : ℕ) := start + ((k * M : ℕ) : ℤ)
    let active (k : ℕ) := I.filter fun t => lower t ≤ z k ∧ z k + (M : ℤ) ≤ lower t + (width t : ℤ)
    let receiving (k : ℕ) := phase.filter fun t => lo t ≤ z k ∧ z k < lo t + (len t : ℤ)
    let old (k : ℕ) := (active k).biUnion fun t => (H t).finsetCells
    let ports (k : ℕ) := (receiving k).biUnion fun t => (F t).finsetCells
    ((I : Set ι).PairwiseDisjoint (fun t => extrudedRegion i (lower t) (width t) (H t).finsetCells)) →
    Disjoint carriers target →
    (∀ t ∈ phase, (F t).IsNestedIn B) →
    (∀ k < n, finiteRegionCharge Q ((B.finsetCells \ old k) \ ports k) = 0 →
      FiniteRegionTiling Q ((B.finsetCells \ old k) \ ports k)) →
    FiniteRegionTiling P (extrudedRegion i start (n * M) B.finsetCells \ (carriers ∪ target)) := by
  classical
  intro Q phase carriers target z active receiving old ports hOld hCap hFit hChart
  have hMQ (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ M := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (i.succAbove j)
  have hNeutral (k : ℕ) (_ : k < n) : finiteRegionCharge Q (B.finsetCells \ old k) = 0 := by
    apply (hP.deleteAxisPalette i).periodicProcessorDomain_zero_three M hMQ B (active k) H hB hBPeriod
    · exact fun p hp => hNest p (Finset.mem_filter.mp hp).1
    · exact fun p hp => hPeriod p (Finset.mem_filter.mp hp).1
    · exact aligned_active_boxes_pairwiseDisjoint i M hMpos (z k) I lower width
        (fun p => (H p).finsetCells) hOld
  have hInside (k : ℕ) (_ : k < n) : ports k ⊆ B.finsetCells \ old k := by
    intro v hv
    obtain ⟨t, ht, hFt⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨htPhase, htL, htU⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_sdiff.mpr ⟨(hFit t htPhase).finsetCells_subset hFt, ?_⟩
    intro hu
    obtain ⟨p, hp, hHp⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hpI, hpL, hpU⟩ := Finset.mem_filter.mp hp
    let u : Site 4 := Fin.insertNth (α := fun _ : Fin 4 => ℤ) i (z k) v
    have hUI : u i = z k := Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℤ) _ _ _
    have hUV : i.removeNth u = v := Fin.removeNth_insertNth (α := fun _ : Fin 4 => ℤ) _ _ _
    have hMP : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hMpos
    have hIn : u ∈ carriers := by
      refine Finset.mem_biUnion.mpr ⟨p, hpI, ?_⟩
      rw [mem_extrudedRegion, hUI, hUV]
      exact ⟨hpL, by omega, hHp⟩
    have hT : u ∈ target := by
      refine Finset.mem_biUnion.mpr ⟨t, htPhase, ?_⟩
      rw [mem_extrudedRegion, hUI, hUV]
      exact ⟨htL, htU, hFt⟩
    exact Finset.disjoint_left.mp hCap hIn hT
  exact hP.commonTransport_phaseStrip_positive i M n hMpos hM start B.finsetCells I lower width
    (fun p => (H p).finsetCells) hL hU S normal lo len (fun t => (F t).finsetCells)
    hLen hDis hZero hInside hNeutral hChart

end ContinuousRectangleTilings

