import Theorems.RectangleTilingsDirectionalGeometry
import Theorems.RectangleTilingsPhaseInversion
import Theorems.RectangleTilingsTwoAxisBands

/-!
# Positive phase annuli with bounded collars

Round up the carrier widths on its original tile grid. Round the two
outer endpoint distances up on the common phase grid, with clearance for
the normal-band filler. Both successive shells then tile positively.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- The least multiple of positive `M` at or above `x`. -/
def roundUpMultiple (M : ℕ) (x : ℤ) : ℤ := x + (-x) % (M : ℤ)

theorem roundUpMultiple_spec {M : ℕ} (hM : 0 < M) (x : ℤ) :
    (M : ℤ) ∣ roundUpMultiple M x ∧ x ≤ roundUpMultiple M x ∧
      roundUpMultiple M x < x + (M : ℤ) := by
  have hp : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  unfold roundUpMultiple
  refine ⟨⟨-((-x) / (M : ℤ)), ?_⟩, ?_, ?_⟩
  · have h := Int.emod_add_mul_ediv (-x) (M : ℤ)
    rw [mul_neg]
    omega
  · have h := Int.emod_nonneg (-x) hp.ne'
    omega
  · have h := Int.emod_lt_of_pos (-x) hp
    omega

private theorem exists_roundUpMultiple_nat {M : ℕ} (hM : 0 < M) {x : ℤ} (hx : 0 ≤ x) :
    ∃ n : ℕ, roundUpMultiple M x = ((M * n : ℕ) : ℤ) := by
  obtain ⟨⟨z, hz⟩, hlo, _⟩ := roundUpMultiple_spec hM x
  have hp : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hprod : 0 ≤ z * (M : ℤ) := by
    rw [mul_comm, ← hz]
    exact hx.trans hlo
  have hz0 := nonneg_of_mul_nonneg_left hprod hp
  refine ⟨z.toNat, ?_⟩
  rw [Nat.cast_mul, Int.toNat_of_nonneg hz0, hz]

theorem HalfOpenLatticeBox.IsNestedIn.finsetCells_subset {d : ℕ}
    {inner outer : HalfOpenLatticeBox d} (h : inner.IsNestedIn outer) :
    inner.finsetCells ⊆ outer.finsetCells := by
  intro u hu
  apply (outer.mem_finsetCells_iff u).mpr
  intro i
  have hi := (inner.mem_finsetCells_iff u).mp hu i
  exact ⟨(h i).1.trans hi.1, hi.2.trans_le (h i).2.2⟩

theorem FiniteRegionTiling.union_shells {d : ℕ} {P : Finset (Box d)} {U V S : Finset (Site d)}
    (hSV : S ⊆ V) (hVU : V ⊆ U) (hUV : FiniteRegionTiling P (U \ V))
    (hVS : FiniteRegionTiling P (V \ S)) : FiniteRegionTiling P (U \ S) := by
  have hdisj : Disjoint (U \ V) (V \ S) := Finset.disjoint_left.mpr fun _ hu hv =>
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).1
  have hcover : (U \ V) ∪ (V \ S) = U \ S := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hv : u ∈ V
    · simp [hv, hVU hv]
    · have hs : u ∉ S := fun hu => hv (hSV hu)
      simp [hv, hs]
  rw [← hcover]
  exact hUV.union hVS hdisj

/-- A centered carrier on one original tile grid admits a positive phase
annulus. The additional collar is bounded in terms of the palette threshold
and the common side multiple, independently of the carrier dimensions. -/
theorem VolumeGCDOne.exists_positive_phaseAnnulus {d : ℕ} {P : Finset (Box d)}
    (hV : VolumeGCDOne P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R : ↥P, ∀ i, (R.val i : ℕ) ∣ M) :
    ∃ cutoff : ℕ, ∀ (C : HalfOpenLatticeBox d) (R : ↥P),
      (∀ i, C.lower i ≤ 0 ∧ 0 ≤ C.upper i) →
      (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      ∃ (A : HalfOpenLatticeBox d) (negative positive : Fin d → ℕ),
        let W := phaseOuterBox M negative positive
        A.lower = C.lower ∧ C.IsNestedIn A ∧ A.IsNestedIn W ∧
        (∀ i, (M : ℤ) ∣ A.upper i - A.lower i) ∧
        (∀ i, (cutoff : ℤ) ≤ A.lower i - W.lower i ∧ (cutoff : ℤ) ≤ W.upper i - A.upper i) ∧
        (∀ i, C.lower i - W.lower i < (cutoff : ℤ) + (M : ℤ) ∧
          W.upper i - C.upper i < (cutoff : ℤ) + 2 * (M : ℤ)) ∧
        FiniteRegionTiling P (W.finsetCells \ C.finsetCells) ∧
        orthantFragmentCharge P (W.finsetCells \ C.finsetCells) = -orthantFragmentCharge P C.finsetCells := by
  obtain ⟨cutoff, hfill⟩ := hV.exists_alignedShellTiling_threshold
  refine ⟨cutoff, ?_⟩
  intro C R hcenter hCdiv
  let A : HalfOpenLatticeBox d :=
    ⟨C.lower, fun i => C.lower i + roundUpMultiple M (C.upper i - C.lower i)⟩
  have hCA : C.IsNestedIn A := by
    intro i
    refine ⟨le_rfl, (hcenter i).1.trans (hcenter i).2, ?_⟩
    have h := (roundUpMultiple_spec hMpos (C.upper i - C.lower i)).2.1
    change C.upper i ≤ C.lower i + roundUpMultiple M (C.upper i - C.lower i)
    omega
  have hAwidth (i : Fin d) : (M : ℤ) ∣ A.upper i - A.lower i := by
    have he : A.upper i - A.lower i = roundUpMultiple M (C.upper i - C.lower i) := by
      dsimp only [A]
      omega
    rw [he]
    exact (roundUpMultiple_spec hMpos _).1
  have hMI (T : ↥P) (i : Fin d) : (T.val i : ℤ) ∣ (M : ℤ) := by exact_mod_cast hM T i
  have hAalign (T : ↥P) (i : Fin d) : (T.val i : ℤ) ∣ A.upper i - A.lower i :=
    (hMI T i).trans (hAwidth i)
  have hAC : FiniteRegionTiling P (A.finsetCells \ C.finsetCells) := by
    apply alignedSingleTileShellTiling R hCA (hAalign R) hCdiv
    · intro i
      change (R.val i : ℤ) ∣ C.lower i - C.lower i
      simp
    · intro i
      have he : A.upper i - C.upper i =
          (A.upper i - A.lower i) - (C.upper i - C.lower i) := by
        change A.upper i - C.upper i = (A.upper i - C.lower i) - (C.upper i - C.lower i)
        omega
      rw [he]
      exact dvd_sub (hAalign R i) (hCdiv i)
  let lowerTarget (i : Fin d) := (cutoff : ℤ) - A.lower i
  let upperTarget (i : Fin d) := (cutoff : ℤ) + A.upper i
  have hlowTarget (i : Fin d) : 0 ≤ lowerTarget i := by
    have h := (hcenter i).1
    change 0 ≤ (cutoff : ℤ) - C.lower i
    omega
  have hhighTarget (i : Fin d) : 0 ≤ upperTarget i :=
    add_nonneg (Int.natCast_nonneg _) ((hcenter i).2.trans (hCA i).2.2)
  choose negative hnegative using fun i => exists_roundUpMultiple_nat hMpos (hlowTarget i)
  choose positive hpositive using fun i => exists_roundUpMultiple_nat hMpos (hhighTarget i)
  let W := phaseOuterBox M negative positive
  have hWlo (i : Fin d) : W.lower i = -roundUpMultiple M (lowerTarget i) := by
    change -((M * negative i : ℕ) : ℤ) = _
    rw [hnegative i]
  have hWhi (i : Fin d) : W.upper i = roundUpMultiple M (upperTarget i) := (hpositive i).symm
  have hgap (i : Fin d) : (cutoff : ℤ) ≤ A.lower i - W.lower i ∧
      (cutoff : ℤ) ≤ W.upper i - A.upper i := by
    have hl := (roundUpMultiple_spec hMpos (lowerTarget i)).2.1
    have hu := (roundUpMultiple_spec hMpos (upperTarget i)).2.1
    dsimp only [lowerTarget, upperTarget] at hl hu
    rw [hWlo i, hWhi i]
    dsimp only [lowerTarget, upperTarget]
    constructor <;> omega
  have hAW : A.IsNestedIn W := by
    intro i
    have h := hgap i
    obtain ⟨hlo, hmid, hhi⟩ := hCA i
    refine ⟨by omega, hlo.trans (hmid.trans hhi), by omega⟩
  have hcollar (i : Fin d) : C.lower i - W.lower i < (cutoff : ℤ) + (M : ℤ) ∧
      W.upper i - C.upper i < (cutoff : ℤ) + 2 * (M : ℤ) := by
    have hl := (roundUpMultiple_spec hMpos (lowerTarget i)).2.2
    have hu := (roundUpMultiple_spec hMpos (upperTarget i)).2.2
    have ha := (roundUpMultiple_spec hMpos (C.upper i - C.lower i)).2.2
    dsimp only [lowerTarget, upperTarget] at hl hu
    rw [hWlo i, hWhi i]
    dsimp only [lowerTarget, upperTarget]
    have hleft : A.lower i = C.lower i := rfl
    have hright : A.upper i = C.lower i + roundUpMultiple M (C.upper i - C.lower i) := rfl
    constructor <;> omega
  have hWalign (T : ↥P) (i : Fin d) : (T.val i : ℤ) ∣ W.upper i - W.lower i := by
    apply (hMI T i).trans
    change (M : ℤ) ∣ ((M * positive i : ℕ) : ℤ) - -((M * negative i : ℕ) : ℤ)
    simp only [Nat.cast_mul, sub_neg_eq_add]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  have hWA : FiniteRegionTiling P (W.finsetCells \ A.finsetCells) :=
    hfill W A hAW hWalign hAalign (fun i => Or.inr (hgap i).1) (fun i => Or.inr (hgap i).2)
  have hCsub := hCA.finsetCells_subset
  have hAsub := hAW.finsetCells_subset
  have hWC := FiniteRegionTiling.union_shells hCsub hAsub hWA hAC
  have hinv := phase_annulus_fragment_inverse R M (hM R) negative positive C.finsetCells
    (hCsub.trans hAsub)
  exact ⟨A, negative, positive, rfl, hCA, hAW, hAwidth, hgap, hcollar, hWC, hinv⟩

/-- An orthant relative to the cut axes only, with the tangent uncut. -/
def InTangentOrthant {d : ℕ} (j : Fin d) (σ : {i : Fin d // i ≠ j} → Bool)
    (u : Site d) : Prop :=
  ∀ i : {i : Fin d // i ≠ j}, if σ i then 0 ≤ u i.val else u i.val < 0

instance {d : ℕ} (j : Fin d) (σ : {i : Fin d // i ≠ j} → Bool) :
    DecidablePred (InTangentOrthant j σ) := fun u =>
  inferInstanceAs (Decidable (∀ i : {i : Fin d // i ≠ j}, if σ i then 0 ≤ u i.val else u i.val < 0))

def tangentOrthantBox {d : ℕ} (B : HalfOpenLatticeBox d) (j : Fin d)
    (σ : {i : Fin d // i ≠ j} → Bool) : HalfOpenLatticeBox d where
  lower i := if h : i ≠ j then (if σ ⟨i, h⟩ then 0 else B.lower i) else B.lower i
  upper i := if h : i ≠ j then (if σ ⟨i, h⟩ then B.upper i else 0) else B.upper i

theorem tangentOrthantBox_finsetCells {d : ℕ} (B : HalfOpenLatticeBox d) (j : Fin d)
    (hcenter : ∀ i ≠ j, B.lower i ≤ 0 ∧ 0 ≤ B.upper i) (σ : {i : Fin d // i ≠ j} → Bool) :
    (tangentOrthantBox B j σ).finsetCells = B.finsetCells.filter (InTangentOrthant j σ) := by
  ext u
  simp only [Finset.mem_filter, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro hu
    constructor
    · intro i
      have h := hu i
      by_cases hi : i ≠ j
      · have hB := hcenter i hi
        cases hσ : σ ⟨i, hi⟩ <;> simp [tangentOrthantBox, hi, hσ] at h <;> omega
      · have he : i = j := not_ne_iff.mp hi
        subst i
        simpa [tangentOrthantBox] using h
    · intro i
      have h := hu i.val
      cases hσ : σ i
      · simp only [Bool.false_eq_true, if_false]
        exact (show B.lower i.val ≤ u i.val ∧ u i.val < 0 from by
          simpa [tangentOrthantBox, i.property, hσ] using h).2
      · simp only [if_true]
        exact (show 0 ≤ u i.val ∧ u i.val < B.upper i.val from by
          simpa [tangentOrthantBox, i.property, hσ] using h).1
  · rintro ⟨hu, horth⟩ i
    have h := hu i
    by_cases hi : i ≠ j
    · have ho := horth ⟨i, hi⟩
      cases hσ : σ ⟨i, hi⟩ <;>
        simp [tangentOrthantBox, hi, hσ] at ho ⊢ <;> omega
    · have he : i = j := not_ne_iff.mp hi
      subst i
      simpa [tangentOrthantBox] using h

noncomputable def tangentFragmentCharge {d : ℕ} (P : Finset (Box d)) (j : Fin d)
    (region : Finset (Site d)) (σ : {i : Fin d // i ≠ j} → Bool) : RectangleChargeRing P :=
  finiteRegionCharge P (region.filter (InTangentOrthant j σ))

theorem tangentFragmentCharge_biUnion {d : ℕ} {ι : Type*} [DecidableEq ι]
    (P : Finset (Box d)) (j : Fin d) (T : Finset ι) (cells : ι → Finset (Site d))
    (hdisj : (T : Set ι).PairwiseDisjoint cells) (σ : {i : Fin d // i ≠ j} → Bool) :
    tangentFragmentCharge P j (T.biUnion cells) σ =
      ∑ t ∈ T, tangentFragmentCharge P j (cells t) σ := by
  classical
  have hfilter : (T.biUnion cells).filter (InTangentOrthant j σ) =
      T.biUnion (fun t => (cells t).filter (InTangentOrthant j σ)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    aesop
  have hfiltered : (T : Set ι).PairwiseDisjoint
      (fun t => (cells t).filter (InTangentOrthant j σ)) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro u hua hub
    exact Finset.disjoint_left.mp (hdisj ha hb hab)
      (Finset.mem_filter.mp hua).1 (Finset.mem_filter.mp hub).1
  unfold tangentFragmentCharge
  rw [hfilter]
  unfold finiteRegionCharge
  exact Finset.sum_biUnion hfiltered

private theorem tangentFragmentCharge_sdiff {d : ℕ} (P : Finset (Box d)) (j : Fin d)
    (U V : Finset (Site d)) (hVU : V ⊆ U) (σ : {i : Fin d // i ≠ j} → Bool) :
    tangentFragmentCharge P j (U \ V) σ = tangentFragmentCharge P j U σ - tangentFragmentCharge P j V σ := by
  have hfilter : (U \ V).filter (InTangentOrthant j σ) =
      U.filter (InTangentOrthant j σ) \ V.filter (InTangentOrthant j σ) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hsub : V.filter (InTangentOrthant j σ) ⊆ U.filter (InTangentOrthant j σ) := by
    intro u hu
    obtain ⟨hu, h⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hVU hu, h⟩
  unfold tangentFragmentCharge
  rw [hfilter, finiteRegionCharge_sdiff_of_subset P _ _ hsub]

/-- One threshold works for all choices of the second axis at fixed tangent. -/
theorem TwoAxisCondition.exists_uniform_tangentBandTiling_threshold {d : ℕ} {P : Finset (Box d)}
    (hP : TwoAxisCondition P) (j : Fin d) :
    ∃ cutoff : ℕ, ∀ (i : Fin d), i ≠ j → ∀ (B : HalfOpenLatticeBox d),
      (cutoff : ℤ) ≤ B.upper i - B.lower i → (cutoff : ℤ) ≤ B.upper j - B.lower j →
      (∀ k, B.lower k ≤ B.upper k) →
      (∀ R ∈ P, ∀ k ≠ i, k ≠ j → (R k : ℤ) ∣ B.upper k - B.lower k) →
      FiniteRegionTiling P B.finsetCells := by
  classical
  let normals := (Finset.univ : Finset (Fin d)).erase j
  have hlocal (i : ↥normals) := hP.exists_twoAxisBandTiling_threshold
    (Finset.mem_erase.mp i.property).1
  let thresholds (i : ↥normals) := (hlocal i).choose
  let cutoff := normals.attach.sup thresholds
  refine ⟨cutoff, fun i hi B hI hJ horder hdvd => ?_⟩
  let k : ↥normals := ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩
  have hle : thresholds k ≤ cutoff := Finset.le_sup (f := thresholds) (Finset.mem_attach normals k)
  have hle' : ((thresholds k : ℕ) : ℤ) ≤ (cutoff : ℤ) := by exact_mod_cast hle
  exact (hlocal k).choose_spec B (hle'.trans hI) (hle'.trans hJ) horder hdvd

/-- Round the normal intervals on the phase grid while preserving the tangent
interval. Peel normal slabs using the tangent as the second unconstrained
axis. One such pair also tiles each normal orthant of the outer box. -/
theorem TwoAxisCondition.exists_positive_tangentPhaseAnnulus {d : ℕ} {P : Finset (Box d)}
    (hP : TwoAxisCondition P) (j i₀ : Fin d) (hi₀ : i₀ ≠ j)
    (M : ℕ) (hMpos : 0 < M) (hM : ∀ R : ↥P, ∀ i, (R.val i : ℕ) ∣ M) :
    ∃ cutoff : ℕ, ∀ (C : HalfOpenLatticeBox d) (R : ↥P),
      (cutoff : ℤ) ≤ C.upper j - C.lower j →
      (∀ i ≠ j, C.lower i ≤ 0 ∧ 0 < C.upper i) →
      (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      ∃ A W : HalfOpenLatticeBox d, ∃ T : Finset (AnchoredBox P),
        C.IsNestedIn A ∧ A.IsNestedIn W ∧
        A.lower j = C.lower j ∧ A.upper j = C.upper j ∧
        W.lower j = C.lower j ∧ W.upper j = C.upper j ∧
        (∀ i ≠ j, (M : ℤ) ∣ W.lower i ∧ (M : ℤ) ∣ W.upper i) ∧
        (∀ i ≠ j, C.lower i - W.lower i < (cutoff : ℤ) + (M : ℤ) ∧
          W.upper i - C.upper i < (cutoff : ℤ) + 2 * (M : ℤ)) ∧
        (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
        T.biUnion AnchoredBox.finsetCells = W.finsetCells \ C.finsetCells ∧
        (fun σ => ∑ tile ∈ T, tangentFragmentCharge P j tile.finsetCells σ) =
          -tangentFragmentCharge P j C.finsetCells ∧
        (∀ tile ∈ T, ¬ ∀ i ≠ j, tile.anchor i ≤ 0 ∧
          0 < tile.anchor i + ((tile.tile.val i : ℕ) : ℤ)) := by
  classical
  obtain ⟨cutoff, hfill⟩ := hP.exists_uniform_tangentBandTiling_threshold j
  refine ⟨cutoff, ?_⟩
  intro C R hwide hcenter hCdiv
  have hcutNonneg : (0 : ℤ) ≤ (cutoff : ℤ) := Int.natCast_nonneg _
  have hCorder (i : Fin d) : C.lower i ≤ C.upper i := by
    by_cases hi : i = j
    · subst i
      omega
    · exact (hcenter i hi).1.trans (hcenter i hi).2.le
  let A : HalfOpenLatticeBox d :=
    ⟨C.lower, fun i => if i = j then C.upper i else
      C.lower i + roundUpMultiple M (C.upper i - C.lower i)⟩
  have hAlo (i : Fin d) : A.lower i = C.lower i := rfl
  have hAtan : A.upper j = C.upper j := by simp [A]
  have hAhi (i : Fin d) (hi : i ≠ j) :
      A.upper i = C.lower i + roundUpMultiple M (C.upper i - C.lower i) := by simp [A, hi]
  have hCA : C.IsNestedIn A := by
    intro i
    refine ⟨le_rfl, hCorder i, ?_⟩
    by_cases hi : i = j
    · subst i
      exact hAtan.ge
    · rw [hAhi i hi]
      have h := (roundUpMultiple_spec hMpos (C.upper i - C.lower i)).2.1
      omega
  have hAdiv (i : Fin d) (hi : i ≠ j) : (M : ℤ) ∣ A.upper i - A.lower i := by
    rw [hAhi i hi, hAlo i, add_sub_cancel_left]
    exact (roundUpMultiple_spec hMpos _).1
  have hMI (T : ↥P) (i : Fin d) : (T.val i : ℤ) ∣ (M : ℤ) := by exact_mod_cast hM T i
  have hAC : FiniteRegionTiling P (A.finsetCells \ C.finsetCells) := by
    have hAalign (i : Fin d) : (R.val i : ℤ) ∣ A.upper i - A.lower i := by
      by_cases hi : i = j
      · subst i
        rw [hAtan, hAlo]
        exact hCdiv j
      · exact (hMI R i).trans (hAdiv i hi)
    apply alignedSingleTileShellTiling R hCA hAalign hCdiv
    · intro i
      rw [hAlo, sub_self]
      exact dvd_zero _
    · intro i
      have he : A.upper i - C.upper i =
          (A.upper i - A.lower i) - (C.upper i - C.lower i) := by
        rw [hAlo]
        omega
      rw [he]
      exact dvd_sub (hAalign i) (hCdiv i)
  let W : HalfOpenLatticeBox d :=
    ⟨fun i => if i = j then C.lower i else -roundUpMultiple M ((cutoff : ℤ) - A.lower i),
      fun i => if i = j then C.upper i else roundUpMultiple M ((cutoff : ℤ) + A.upper i)⟩
  have hWtanLo : W.lower j = C.lower j := by simp [W]
  have hWtanHi : W.upper j = C.upper j := by simp [W]
  have hWlo (i : Fin d) (hi : i ≠ j) :
      W.lower i = -roundUpMultiple M ((cutoff : ℤ) - A.lower i) := by simp [W, hi]
  have hWhi (i : Fin d) (hi : i ≠ j) :
      W.upper i = roundUpMultiple M ((cutoff : ℤ) + A.upper i) := by simp [W, hi]
  have hWphase (i : Fin d) (hi : i ≠ j) : (M : ℤ) ∣ W.lower i ∧ (M : ℤ) ∣ W.upper i := by
    rw [hWlo i hi, hWhi i hi]
    exact ⟨dvd_neg.mpr (roundUpMultiple_spec hMpos _).1, (roundUpMultiple_spec hMpos _).1⟩
  have hgap (i : Fin d) (hi : i ≠ j) : (cutoff : ℤ) ≤ A.lower i - W.lower i ∧
      (cutoff : ℤ) ≤ W.upper i - A.upper i := by
    rw [hWlo i hi, hWhi i hi]
    have hl := (roundUpMultiple_spec hMpos ((cutoff : ℤ) - A.lower i)).2.1
    have hu := (roundUpMultiple_spec hMpos ((cutoff : ℤ) + A.upper i)).2.1
    constructor <;> omega
  have hAW : A.IsNestedIn W := by
    intro i
    obtain ⟨hlo, hmid, hhi⟩ := hCA i
    refine ⟨?_, hlo.trans (hmid.trans hhi), ?_⟩
    · by_cases hi : i = j
      · subst i
        rw [hWtanLo, hAlo]
      · have h := (hgap i hi).1
        omega
    · by_cases hi : i = j
      · subst i
        rw [hAtan, hWtanHi]
      · have h := (hgap i hi).2
        omega
  have hcollar (i : Fin d) (hi : i ≠ j) :
      C.lower i - W.lower i < (cutoff : ℤ) + (M : ℤ) ∧
      W.upper i - C.upper i < (cutoff : ℤ) + 2 * (M : ℤ) := by
    have hl := (roundUpMultiple_spec hMpos ((cutoff : ℤ) - A.lower i)).2.2
    have hu := (roundUpMultiple_spec hMpos ((cutoff : ℤ) + A.upper i)).2.2
    have ha := (roundUpMultiple_spec hMpos (C.upper i - C.lower i)).2.2
    rw [hWlo i hi, hWhi i hi]
    have hleft := hAlo i
    have hright := hAhi i hi
    constructor <;> omega
  have hWA : FiniteRegionTiling P (W.finsetCells \ A.finsetCells) := by
    apply finiteRegionTiling_shell_of_slabs hAW
    intro i upper
    by_cases hi : i = j
    · subst i
      have hwidth : (shellSlab W A j upper).upper j - (shellSlab W A j upper).lower j = 0 := by
        rw [shellSlab_normal_width, hWtanLo, hWtanHi, hAlo, hAtan]
        cases upper <;> simp
      have hempty : (shellSlab W A j upper).finsetCells = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have h := ((shellSlab W A j upper).mem_finsetCells_iff u).mp hu j
        omega
      rw [hempty]
      exact FiniteRegionTiling.empty P
    · apply hfill i hi (shellSlab W A i upper)
      · rw [shellSlab_normal_width]
        cases upper
        · exact (hgap i hi).1
        · exact (hgap i hi).2
      · rw [shellSlab_transverse_width W A (Ne.symm hi) upper, hAlo, hAtan, hWtanLo, hWtanHi]
        simpa using hwide
      · exact shellSlab_ordered hAW i upper
      · intro tile htile k hki hkj
        rw [shellSlab_transverse_width W A hki upper]
        apply (hMI ⟨tile, htile⟩ k).trans
        split
        · exact hAdiv k hkj
        · exact dvd_sub (hWphase k hkj).2 (hWphase k hkj).1
  have hhalf (i : Fin d) (hi : i ≠ j) :
      (cutoff : ℤ) ≤ -W.lower i ∧ (cutoff : ℤ) ≤ W.upper i := by
    obtain ⟨hl, hu⟩ := hgap i hi
    obtain ⟨hcl, hcu⟩ := hcenter i hi
    have hla := hAlo i
    have hua := (hCA i).2.2
    constructor <;> omega
  have hzero (σ : {i : Fin d // i ≠ j} → Bool) :
      tangentFragmentCharge P j W.finsetCells σ = 0 := by
    let B := tangentOrthantBox W j σ
    have hBt : B.upper j - B.lower j = C.upper j - C.lower j := by
      simp [B, tangentOrthantBox, hWtanHi, hWtanLo]
    have hBn (i : Fin d) (hi : i ≠ j) :
        B.upper i - B.lower i = if σ ⟨i, hi⟩ then W.upper i else -W.lower i := by
      cases hσ : σ ⟨i, hi⟩ <;> simp [B, tangentOrthantBox, hi, hσ]
    have hBwide (i : Fin d) (hi : i ≠ j) : (cutoff : ℤ) ≤ B.upper i - B.lower i := by
      rw [hBn i hi]
      split
      · exact (hhalf i hi).2
      · exact (hhalf i hi).1
    have hBwideT : (cutoff : ℤ) ≤ B.upper j - B.lower j := by rwa [hBt]
    have htile : FiniteRegionTiling P B.finsetCells := by
      apply hfill i₀ hi₀ B (hBwide i₀ hi₀) hBwideT
      · intro i
        apply sub_nonneg.mp
        by_cases hi : i = j
        · subst i
          exact hcutNonneg.trans hBwideT
        · exact hcutNonneg.trans (hBwide i hi)
      · intro tile ht i _ hi
        rw [hBn i hi]
        apply (hMI ⟨tile, ht⟩ i).trans
        split
        · exact (hWphase i hi).2
        · exact dvd_neg.mpr (hWphase i hi).1
    have hWcenter (i : Fin d) (hi : i ≠ j) : W.lower i ≤ 0 ∧ 0 ≤ W.upper i := by
      have h := hhalf i hi
      constructor <;> omega
    have hc := htile.charge_eq_zero
    change finiteRegionCharge P (tangentOrthantBox W j σ).finsetCells = 0 at hc
    rw [tangentOrthantBox_finsetCells W j hWcenter σ] at hc
    exact hc
  have hCsub := hCA.finsetCells_subset
  have hAsub := hAW.finsetCells_subset
  obtain ⟨T, hdisj, hcover⟩ := FiniteRegionTiling.union_shells hCsub hAsub hWA hAC
  refine ⟨A, W, T, hCA, hAW, hAlo j, hAtan, hWtanLo, hWtanHi, hWphase, hcollar,
    hdisj, hcover, ?_, ?_⟩
  · funext σ
    change (∑ tile ∈ T, tangentFragmentCharge P j tile.finsetCells σ) =
      -tangentFragmentCharge P j C.finsetCells σ
    rw [← tangentFragmentCharge_biUnion P j T AnchoredBox.finsetCells hdisj σ, hcover,
      tangentFragmentCharge_sdiff P j _ _ (hCsub.trans hAsub), hzero, zero_sub]
  · intro tile htile hcross
    let cuts := (Finset.univ : Finset (Fin d)).erase j
    have hcut (i : Fin d) (hi : i ∈ cuts) : C.lower i ≤ 0 ∧ 0 < C.upper i :=
      hcenter i (Finset.mem_erase.mp hi).1
    have hsame (i : Fin d) (hi : i ∉ cuts) :
        W.lower i = C.lower i ∧ W.upper i = C.upper i := by
      have he : i = j := by
        by_contra h
        exact hi (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩)
      subst i
      exact ⟨hWtanLo, hWtanHi⟩
    have hsub : tile.finsetCells ⊆ W.finsetCells \ C.finsetCells := by
      rw [← hcover]
      exact fun _ hu => Finset.mem_biUnion.mpr ⟨tile, htile, hu⟩
    exact annular_tile_not_cross_all_cuts W C cuts hcut hsame tile hsub
      (fun i hi => hcross i (Finset.mem_erase.mp hi).1)

/-- The retained coordinate cuts that meet a tile. -/
def AnchoredBox.crossedCoordinateCuts {d : ℕ} {P : Finset (Box d)}
    (tile : AnchoredBox P) (cuts : Finset (Fin d)) : Finset (Fin d) :=
  cuts.filter (fun i => tile.anchor i ≤ 0 ∧ 0 < tile.anchor i + ((tile.tile.val i : ℕ) : ℤ))

/-- A tile missing one cut in the fixed-tangent annulus meets at most
`d - 2` retained cuts, giving at most two cuts in dimension four. -/
theorem AnchoredBox.crossedCoordinateCuts_card_le_sub_two_of_misses_normal
    {d : ℕ} {P : Finset (Box d)} (tile : AnchoredBox P) (j : Fin d)
    (hmiss : ¬ ∀ i ≠ j, tile.anchor i ≤ 0 ∧ 0 < tile.anchor i + ((tile.tile.val i : ℕ) : ℤ)) :
    (tile.crossedCoordinateCuts (Finset.univ.erase j)).card ≤ d - 2 := by
  classical
  let cuts := (Finset.univ : Finset (Fin d)).erase j
  have hstrict : tile.crossedCoordinateCuts cuts ⊂ cuts := by
    apply Finset.filter_ssubset.mpr
    by_contra! h
    exact hmiss (fun i hi => h i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))
  have hlt := Finset.card_lt_card hstrict
  have hcard : cuts.card = d - 1 := by simp [cuts, Finset.card_erase_of_mem]
  change (tile.crossedCoordinateCuts cuts).card ≤ d - 2
  omega

end ContinuousRectangleTilings
