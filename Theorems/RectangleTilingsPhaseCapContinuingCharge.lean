import Theorems.RectangleTilingsPhaseStationaryCells
import Theorems.RectangleTilingsPhaseCapWrapperCharge
import Theorems.RectangleTilingsStartingCollarFamilyCharge

/-! A continuing rod keeps its transverse period in each actual phase cap. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.phaseNormalClip_charge_zero_of_transverse {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (E : HalfOpenLatticeBox 3) (axis helper : Fin 3) (hNe : helper ≠ axis)
    (hE : ∀ j, E.lower j ≤ E.upper j) (hPeriod : (M : ℤ) ∣ E.upper helper - E.lower helper)
    (start finish : ℤ) :
    finiteRegionCharge P (phaseNormalClip E axis start finish).finsetCells = 0 := by
  let R := phaseNormalClip E axis start finish
  by_cases he : R.lower axis ≤ R.upper axis
  · have hShape (j : Fin 3) : R.lower j ≤ R.upper j := by
      by_cases hj : j = axis
      · subst j
        exact he
      · simpa [R, phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hE j
    exact hP.finiteRegionCharge_periodicSide_three M hM R hShape helper
      (by simpa [R, phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hNe] using hPeriod)
  · have hEmpty : R.finsetCells = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have h := (R.mem_finsetCells_iff u).mp hu axis
      exact he (h.1.trans h.2.le)
    change finiteRegionCharge P R.finsetCells = 0
    simp [hEmpty, finiteRegionCharge]

theorem TwoAxisCondition.phaseCaps_inter_continuing_charge_zero {P : Finset (Box 3)} {ι : Type}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (A : HalfOpenLatticeBox 3) (axis : Fin 3) (lo hi : ℤ)
    (hSpan : lo ≤ hi)
    (I : Finset ι) (E : ι → HalfOpenLatticeBox 3) (helper : ι → Fin 3)
    (hE : ∀ i ∈ I, (E i).IsNestedIn A)
    (hPeriod : ∀ i ∈ I, helper i ≠ axis ∧ (M : ℤ) ∣ (E i).upper (helper i) - (E i).lower (helper i))
    (hPair : (I : Set ι).PairwiseDisjoint fun i => (E i).finsetCells)
    (middle : Finset (Site 3))
    (hMiddle : Disjoint middle (I.biUnion fun i => (E i).finsetCells)) :
    finiteRegionCharge P ((phaseCapCells A axis lo hi ∪ middle) ∩ I.biUnion fun i => (E i).finsetCells) = 0 := by
  let F := I.biUnion fun i => (E i).finsetCells
  let cap := fun s t => (A.axisSlab axis s t).finsetCells
  have hRead (s t : ℤ) : cap s t ∩ F = I.biUnion (fun i => (phaseNormalClip (E i) axis s t).finsetCells) := by
    ext u
    simp only [cap, F, Finset.mem_inter, Finset.mem_biUnion, mem_phaseNormalClip, A.mem_axisSlab_finsetCells]
    constructor
    · rintro ⟨⟨hl, ht, _⟩, i, hi, hu⟩
      exact ⟨i, hi, hu, hl, ht⟩
    · rintro ⟨i, hi, hu, hl, ht⟩
      have h := (A.mem_finsetCells_iff u).mp ((hE i hi).finsetCells_subset hu)
      exact ⟨⟨hl, ht, fun j _ => h j⟩, i, hi, hu⟩
  have hSide (s t : ℤ) : finiteRegionCharge P (cap s t ∩ F) = 0 := by
    rw [hRead, finiteRegionCharge_biUnion_disjoint]
    · apply Finset.sum_eq_zero
      intro i hi
      exact hP.phaseNormalClip_charge_zero_of_transverse M hM (E i) axis (helper i) (hPeriod i hi).1
        (fun j => (hE i hi j).2.1) (hPeriod i hi).2 s t
    · intro i hi j hj hne
      apply (hPair hi hj hne).mono
      · exact fun u hu => ((mem_phaseNormalClip _ _ _ _ _).mp hu).1
      · exact fun u hu => ((mem_phaseNormalClip _ _ _ _ _).mp hu).1
  have hSep : Disjoint (cap (A.lower axis) lo ∩ F) (cap hi (A.upper axis) ∩ F) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have h := (A.mem_axisSlab_finsetCells axis (A.lower axis) lo u).mp (Finset.mem_inter.mp hu).1
    have h' := (A.mem_axisSlab_finsetCells axis hi (A.upper axis) u).mp (Finset.mem_inter.mp hv).1
    omega
  have hEq : (phaseCapCells A axis lo hi ∪ middle) ∩ F = (cap (A.lower axis) lo ∩ F) ∪ (cap hi (A.upper axis) ∩ F) := by
    ext u
    simp only [phaseCapCells, cap, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨(hl | hh) | hm, hF⟩
      · exact Or.inl ⟨hl, hF⟩
      · exact Or.inr ⟨hh, hF⟩
      · exact (Finset.disjoint_left.mp hMiddle hm hF).elim
    · rintro (⟨hl, hF⟩ | ⟨hh, hF⟩)
      · exact ⟨Or.inl (Or.inl hl), hF⟩
      · exact ⟨Or.inl (Or.inr hh), hF⟩
  change finiteRegionCharge P ((phaseCapCells A axis lo hi ∪ middle) ∩ F) = 0
  rw [hEq, finiteRegionCharge_union _ _ _ hSep, hSide, hSide, add_zero]

end ContinuousRectangleTilings

