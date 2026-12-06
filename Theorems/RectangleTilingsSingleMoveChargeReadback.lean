import Theorems.RectangleTilingsOneChargeChart
import Theorems.RectangleTilingsRecodingGroupClips
import Theorems.RectangleTilingsPhaseGroupedActiveSources

/-! Read a single physical move into the fixed-size charge catalogue.
A normal block either sees both original terminal cross-sections or
sees neither. The two visible charges cancel before any grid is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace PeriodicMovieClip

theorem recodingSingleClip_slicePair {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (X : PeriodicMovieClip M movie) (shift : Site 3) (time : ℤ) (height before after : ℕ)
    (hHeight : (M : ℕ) ∣ height) (hDvd : ∀ j, (M : ℤ) ∣ shift j)
    (hKeep : shift X.normal = 0) (hPeriod : (M : ℕ) ∣ before + after)
    (hRoom : before + after ≤ height) :
    let L := X.atFace time before
    let R := (X.translateFootprint shift).atFace (time + (height : ℤ) - (after : ℤ)) after
    Disjoint L.movieCells R.movieCells ∧
    finiteRegionCharge P (L.movieCells ∪ R.movieCells) = 0 ∧
    L.phaseGroup = X.phaseGroup ∧ R.phaseGroup = X.phaseGroup ∧
    L.normalStart = X.normalStart ∧ R.normalStart = X.normalStart ∧
    L.normalLength = X.normalLength ∧ R.normalLength = X.normalLength ∧
    (0 < X.normalLength → Disjoint L.crossSection R.crossSection ∧
      finiteRegionCharge (deleteAxisPalette P X.axis) L.crossSection +
        finiteRegionCharge (deleteAxisPalette P X.axis) R.crossSection = 0) := by
  intro L R
  have hKeepShift : ∀ j, movie.succAbove j = X.axis → shift j = 0 := by
    intro j hj
    have he : j = X.normal := Fin.succAbove_right_injective hj
    simpa only [he] using hKeep
  have hNorm : ∀ j, movie.succAbove j = X.axis → (M : ℤ) ∣ X.footprint.upper j - X.footprint.lower j := by
    intro j hj
    have he : j = X.normal := Fin.succAbove_right_injective hj
    simpa only [he] using X.periodic
  have hSum := hP.recodingFacePair_charge_zero_four M hM movie X.axis (Fin.succAbove_ne _ _) X.footprint
    X.ordered hNorm shift hDvd hKeepShift time height before after hHeight hPeriod
  have hDis : Disjoint L.movieCells R.movieCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hl := ((mem_extrudedRegion _ _ _ _ u).mp hu).2.1
    have hr := ((mem_extrudedRegion _ _ _ _ u).mp hv).1
    change u movie < time + (before : ℤ) at hl
    change time + (height : ℤ) - (after : ℤ) ≤ u movie at hr
    have hw : ((before + after : ℕ) : ℤ) ≤ (height : ℤ) := Int.ofNat_le.mpr hRoom
    push_cast at hw
    omega
  have hZero : finiteRegionCharge P (L.movieCells ∪ R.movieCells) = 0 := by
    rw [finiteRegionCharge_union _ _ _ hDis]
    exact hSum
  have hs : R.normalStart = X.normalStart := X.translateFootprint_normalStart shift hKeep
  have hn : R.normalLength = X.normalLength := X.translateFootprint_normalLength shift
  refine ⟨hDis, hZero, rfl, PeriodicMovieClip.phaseGroup_congr_normal rfl hs, rfl, hs, rfl, hn, ?_⟩
  intro hLength
  have hlo : X.normalStart < X.normalStart + (X.normalLength : ℤ) := by
    have h := Int.ofNat_lt.mpr hLength
    omega
  have hRead (C : PeriodicMovieClip M movie) (ha : C.axis = X.axis)
      (hb : C.normalStart = X.normalStart) (hc : C.normalLength = X.normalLength) :
      projectedRegionSlice X.axis X.normalStart C.movieCells = C.crossSection := by
    change projectedRegionSlice X.axis X.normalStart
      (extrudedRegion movie C.start C.width C.footprint.finsetCells) = C.crossSection
    rw [← C.normalReadback, ha, hb, hc]
    ext u
    simp only [mem_projectedRegionSlice_extrudedRegion, le_refl, hlo, true_and]
  have h := congrArg (projectedSliceChargeMap P X.axis X.normalStart) hSum
  change projectedSliceChargeMap P X.axis X.normalStart
    (finiteRegionCharge P L.movieCells + finiteRegionCharge P R.movieCells) = _ at h
  rw [map_add, map_zero, projectedSliceChargeMap_finiteRegion, projectedSliceChargeMap_finiteRegion,
    hRead L rfl rfl rfl, hRead R rfl hs hn] at h
  refine ⟨?_, h⟩
  rw [← hRead L rfl rfl rfl, ← hRead R rfl hs hn]
  exact Finset.disjoint_left.mpr fun u hu hv =>
    Finset.disjoint_left.mp hDis ((mem_projectedRegionSlice _ _ _ _).mp hu)
      ((mem_projectedRegionSlice _ _ _ _).mp hv)

end PeriodicMovieClip

/-- The actual old boxes have the opposite effect on their owners'
residual charges. If the endpoints occupy one common cell, both
summands of the balance occur in that cell. -/
theorem oneChargeChart_residual_balance {Q : Finset (Box 3)} {V : Type}
    (cell : V → HalfOpenLatticeBox 3) (start finish : V)
    (input output : HalfOpenLatticeBox 3) (active : Prop) (old : V → Finset Bool)
    (hMembers : ∀ v b, b ∈ old v ↔ active ∧ v = (if b then finish else start)) :
    let q := if active then finiteRegionCharge Q input.finsetCells else 0
    let H := fun b : Bool => if b then output else input
    (∀ v, finiteRegionCharge Q (cell v).finsetCells = 0) →
    (active → finiteRegionCharge Q input.finsetCells + finiteRegionCharge Q output.finsetCells = 0) →
    Disjoint input.finsetCells output.finsetCells →
    (active → input.finsetCells ⊆ (cell start).finsetCells ∧ output.finsetCells ⊆ (cell finish).finsetCells) →
    ∀ v, finiteRegionCharge Q ((cell v).finsetCells \ (old v).biUnion (fun b => (H b).finsetCells)) =
      (if v = finish then q else 0) - (if v = start then q else 0) := by
  intro q H hCell hCancel hDis hFit v
  let inV := if active ∧ v = start then input.finsetCells else ∅
  let outV := if active ∧ v = finish then output.finsetCells else ∅
  have hOld : (old v).biUnion (fun b => (H b).finsetCells) = inV ∪ outV := by
    ext u
    simp only [Finset.mem_biUnion, hMembers, Finset.mem_union, H]
    constructor
    · rintro ⟨b, hb, hu⟩
      cases b
      · have h : active ∧ v = start := hb
        exact Or.inl (by simpa only [inV, if_pos h] using hu)
      · have h : active ∧ v = finish := hb
        exact Or.inr (by simpa only [outV, if_pos h] using hu)
    · rintro (hu | hu)
      · by_cases h : active ∧ v = start
        · exact ⟨false, h, by simpa only [inV, if_pos h] using hu⟩
        · simp only [inV, if_neg h, Finset.notMem_empty] at hu
      · by_cases h : active ∧ v = finish
        · exact ⟨true, h, by simpa only [outV, if_pos h] using hu⟩
        · simp only [outV, if_neg h, Finset.notMem_empty] at hu
  have hInV : inV ⊆ (cell v).finsetCells := by
    by_cases h : active ∧ v = start
    · rw [show inV = input.finsetCells from if_pos h, h.2]
      exact (hFit h.1).1
    · rw [show inV = ∅ from if_neg h]
      exact Finset.empty_subset _
  have hOutV : outV ⊆ (cell v).finsetCells := by
    by_cases h : active ∧ v = finish
    · rw [show outV = output.finsetCells from if_pos h, h.2]
      exact (hFit h.1).2
    · rw [show outV = ∅ from if_neg h]
      exact Finset.empty_subset _
  have hInDis : inV ⊆ input.finsetCells := by
    by_cases h : active ∧ v = start <;> simp [inV, h]
  have hOutDis : outV ⊆ output.finsetCells := by
    by_cases h : active ∧ v = finish <;> simp [outV, h]
  rw [hOld, finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.union_subset hInV hOutV),
    finiteRegionCharge_union _ _ _ (hDis.mono hInDis hOutDis), hCell v]
  have hEmpty : finiteRegionCharge Q (∅ : Finset (Site 3)) = 0 := by simp [finiteRegionCharge]
  have hInQ : finiteRegionCharge Q inV =
      (if active ∧ v = start then finiteRegionCharge Q input.finsetCells else 0) := by
    by_cases h : active ∧ v = start
    · rw [if_pos h, show inV = input.finsetCells from if_pos h]
    · rw [if_neg h, show inV = ∅ from if_neg h, hEmpty]
  have hOutQ : finiteRegionCharge Q outV =
      (if active ∧ v = finish then finiteRegionCharge Q output.finsetCells else 0) := by
    by_cases h : active ∧ v = finish
    · rw [if_pos h, show outV = output.finsetCells from if_pos h]
    · rw [if_neg h, show outV = ∅ from if_neg h, hEmpty]
  rw [hInQ, hOutQ]
  by_cases ha : active
  · have he : finiteRegionCharge Q output.finsetCells = -finiteRegionCharge Q input.finsetCells := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hCancel ha
    dsimp only [q]
    rw [if_pos ha, he]
    have ht (w : V) : (active ∧ v = w) ↔ v = w := ⟨And.right, fun h => ⟨ha, h⟩⟩
    simp only [ht]
    by_cases hs : v = start <;> by_cases hf : v = finish
    · simp only [if_pos hs, if_pos hf, add_neg_cancel, sub_self]
    · simp only [if_pos hs, if_neg hf, add_zero]
    · simp only [if_neg hs, if_pos hf, zero_add, zero_sub, neg_neg, sub_zero]
    · simp only [if_neg hs, if_neg hf, add_zero, sub_zero]
  · simp only [q, ha, false_and, if_false, add_zero, sub_self]
    split <;> split <;> rfl

end ContinuousRectangleTilings
