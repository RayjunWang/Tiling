import Theorems.RectangleTilingsStreamBalance
import Theorems.RectangleTilingsProcessorAlignment

/-! Exact charge balance for each direction and normal start phase. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

private theorem intervalWeight_eq_zero_of_balanced_events {ι A : Type*} [AddCommGroup A]
    (I : Finset ι) (lo : ι → ℤ) (len : ι → ℕ) (weight : ι → A)
    (hEvent : ∀ z : ℤ,
      (∑ r ∈ I.filter (fun r => lo r + (len r : ℤ) = z ∧ 0 < len r), weight r) =
      (∑ r ∈ I.filter (fun r => lo r = z ∧ 0 < len r), weight r)) (z : ℤ) :
    (∑ r ∈ I.filter (fun r => lo r ≤ z ∧ z < lo r + (len r : ℤ)), weight r) = 0 := by
  classical
  let active (t : ℤ) := I.filter fun r => lo r ≤ t ∧ t < lo r + (len r : ℤ)
  let levels := insert z (I.image lo)
  have hLevels : levels.Nonempty := ⟨z, Finset.mem_insert_self _ _⟩
  let low := levels.min' hLevels - 1
  have hLow : low ≤ z := by
    have hh := levels.min'_le z (Finset.mem_insert_self _ _)
    dsimp only [low]
    omega
  have hEmpty : active low = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨h₁, h₂, _⟩ := Finset.mem_filter.mp hr
    have hh := levels.min'_le (lo r) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem lo h₁))
    dsimp only [low] at h₂
    omega
  have hStep (t : ℤ) : (∑ r ∈ active (t + 1), weight r) = ∑ r ∈ active t, weight r := by
    let common := active t ∩ active (t + 1)
    have hOld : active t \ common = I.filter (fun r => lo r + (len r : ℤ) = t + 1 ∧ 0 < len r) := by
      ext r
      simp only [active, common, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hr : r ∈ I
      · simp only [hr, true_and]
        omega
      · simp [hr]
    have hNew : active (t + 1) \ common = I.filter (fun r => lo r = t + 1 ∧ 0 < len r) := by
      ext r
      simp only [active, common, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hr : r ∈ I
      · simp only [hr, true_and]
        omega
      · simp [hr]
    have hEq := hEvent (t + 1)
    rw [← hOld, ← hNew] at hEq
    have hBefore : (∑ r ∈ active t \ common, weight r) + (∑ r ∈ common, weight r) =
        ∑ r ∈ active t, weight r := Finset.sum_sdiff Finset.inter_subset_left
    have hAfter : (∑ r ∈ active (t + 1) \ common, weight r) + (∑ r ∈ common, weight r) =
        ∑ r ∈ active (t + 1), weight r := Finset.sum_sdiff Finset.inter_subset_right
    exact hAfter.symm.trans ((congrArg (fun x => x + ∑ r ∈ common, weight r) hEq.symm).trans hBefore)
  have hAll (k : ℕ) : (∑ r ∈ active (low + (k : ℤ)), weight r) = 0 := by
    induction k with
    | zero => simp [hEmpty]
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, hStep]
      exact ih
  have hz : low + (((z - low).toNat : ℕ) : ℤ) = z := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hLow)]
    omega
  simpa only [hz] using hAll ((z - low).toNat)

/-- Period-divisible stream lengths prevent two different phase classes
from exchanging charge. Each phase class is neutral at every slice. -/
theorem TwoAxisCondition.signed_streams_phase_interval_balance {ι : Type*}
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (streams : Finset ι) (normal : ι → Fin 4) (start : ι → ℤ) (len : ι → ℕ)
    (base : ι → Finset (Site 3)) (coeff : ι → ℤ) (hlen : ∀ r ∈ streams, M ∣ len r)
    (hzero : (∑ r ∈ streams, coeff r •
      finiteRegionCharge P (extrudedRegion (normal r) (start r) (len r) (base r))) = 0)
    (j : Fin 4) (phase z : ℤ) :
    let phaseStreams := streams.filter fun r => normal r = j ∧ start r ≡ phase [ZMOD (M : ℤ)]
    (∑ r ∈ phaseStreams.filter (fun r => start r ≤ z ∧ z < start r + (len r : ℤ)),
      coeff r • finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r)) = 0 := by
  intro phaseStreams
  apply intervalWeight_eq_zero_of_balanced_events
  intro t
  have hLenPhase (r : ι) (hr : r ∈ streams) : start r + (len r : ℤ) ≡ start r [ZMOD (M : ℤ)] := by
    have hd : (M : ℤ) ∣ (len r : ℤ) := by exact_mod_cast hlen r hr
    simpa only [add_zero] using (Int.ModEq.refl (start r)).add (Int.modEq_zero_iff_dvd.mpr hd)
  have hSrc (r : ι) (hr : r ∈ streams) (he : start r + (len r : ℤ) = t) :
      (start r ≡ phase [ZMOD (M : ℤ)]) ↔ (t ≡ phase [ZMOD (M : ℤ)]) := by
    rw [← he]
    exact ⟨fun h => (hLenPhase r hr).trans h, fun h => (hLenPhase r hr).symm.trans h⟩
  by_cases ht : t ≡ phase [ZMOD (M : ℤ)]
  · have hOld : phaseStreams.filter (fun r => start r + (len r : ℤ) = t ∧ 0 < len r) =
        streams.filter (fun r => normal r = j ∧ start r + (len r : ℤ) = t ∧ 0 < len r) := by
      ext r
      simp only [phaseStreams, Finset.mem_filter]
      exact ⟨fun ⟨⟨hr, hn, _⟩, he, hp⟩ => ⟨hr, hn, he, hp⟩,
        fun ⟨hr, hn, he, hp⟩ => ⟨⟨hr, hn, (hSrc r hr he).mpr ht⟩, he, hp⟩⟩
    have hNew : phaseStreams.filter (fun r => start r = t ∧ 0 < len r) =
        streams.filter (fun r => normal r = j ∧ start r = t ∧ 0 < len r) := by
      ext r
      simp only [phaseStreams, Finset.mem_filter]
      exact ⟨fun ⟨⟨hr, hn, _⟩, he, hp⟩ => ⟨hr, hn, he, hp⟩,
        fun ⟨hr, hn, he, hp⟩ => ⟨⟨hr, hn, he.symm ▸ ht⟩, he, hp⟩⟩
    rw [hOld, hNew]
    exact hP.signed_streams_event_balance M hM streams normal start len base coeff hlen hzero j t
  · have hOld : phaseStreams.filter (fun r => start r + (len r : ℤ) = t ∧ 0 < len r) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      simp only [phaseStreams, Finset.mem_filter] at hr
      exact ht ((hSrc r hr.1.1 hr.2.1).mp hr.1.2.2)
    have hNew : phaseStreams.filter (fun r => start r = t ∧ 0 < len r) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      simp only [phaseStreams, Finset.mem_filter] at hr
      exact ht (hr.2.1 ▸ hr.1.2.2)
    rw [hOld, hNew]

/-- The actual disjoint footprint union in a single normal direction and
start phase has zero projected charge on every literal slice. -/
theorem TwoAxisCondition.disjoint_streams_phase_union_charge_zero {ι : Type*}
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (I : Finset ι) (normal : ι → Fin 4) (start : ι → ℤ) (len : ι → ℕ)
    (base : ι → Finset (Site 3)) (hlen : ∀ r ∈ I, M ∣ len r)
    (hdisj : (I : Set ι).PairwiseDisjoint
      (fun r => extrudedRegion (normal r) (start r) (len r) (base r)))
    (hzero : finiteRegionCharge P
      (I.biUnion (fun r => extrudedRegion (normal r) (start r) (len r) (base r))) = 0)
    (j : Fin 4) (phase z : ℤ) :
    let selected := (I.filter fun r => normal r = j ∧ start r ≡ phase [ZMOD (M : ℤ)]).filter
      (fun r => start r ≤ z ∧ z < start r + (len r : ℤ))
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (selected.biUnion base) = 0 := by
  intro selected
  have hSum : (∑ r ∈ I, finiteRegionCharge P (extrudedRegion (normal r) (start r) (len r) (base r))) = 0 := by
    rw [← hzero]
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hdisj]
  have hWeight := hP.signed_streams_phase_interval_balance M hM I normal start len base
    (fun _ => (1 : ℤ)) hlen (by simpa only [one_zsmul] using hSum) j phase z
  have hSelected (r : ι) (hr : r ∈ selected) : r ∈ I ∧ normal r = j ∧
      start r ≤ z ∧ z < start r + (len r : ℤ) := by
    have h := Finset.mem_filter.mp hr
    have h' := Finset.mem_filter.mp h.1
    exact ⟨h'.1, h'.2.1, h.2⟩
  have hProj : (selected : Set ι).PairwiseDisjoint base := by
    intro r hr s hs hrs
    obtain ⟨hrI, hrj, hrlo, hrhi⟩ := hSelected r hr
    obtain ⟨hsI, hsj, hslo, hshi⟩ := hSelected s hs
    apply Finset.disjoint_left.mpr
    intro v hv hw
    let u : Site 4 := Fin.insertNth j z v
    have huR : u ∈ extrudedRegion (normal r) (start r) (len r) (base r) := by
      rw [hrj, mem_extrudedRegion]
      simpa only [u, Fin.insertNth_apply_same, Fin.removeNth_insertNth] using And.intro hrlo ⟨hrhi, hv⟩
    have huS : u ∈ extrudedRegion (normal s) (start s) (len s) (base s) := by
      rw [hsj, mem_extrudedRegion]
      simpa only [u, Fin.insertNth_apply_same, Fin.removeNth_insertNth] using And.intro hslo ⟨hshi, hw⟩
    exact Finset.disjoint_left.mp (hdisj hrI hsI hrs) huR huS
  have hCombine : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (selected.biUnion base) =
      ∑ r ∈ selected, finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hProj
  rw [hCombine]
  simpa only [one_zsmul] using hWeight

end ContinuousRectangleTilings
