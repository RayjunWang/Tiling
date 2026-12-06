import Theorems.RectangleTilingsFatAnnulus
import Theorems.RectangleTilingsFatTangentAnnulus
import Theorems.RectangleTilingsGlobalRunPlacement

/-!
# Exact compact-packet reduction

A compact carrier may be enlarged on a missed cut's own side. The
guard keeps exact orthant charges, including at literal boundary contact.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Orthants at the literal junction in the owner chart. -/
def InOrthantAt {d : ℕ} (center : Site d) (σ : Fin d → Bool) (u : Site d) : Prop :=
  InCoordinateOrthant σ (u - center)

def orthantChargeAt {d : ℕ} (P : Finset (Box d)) (center : Site d)
    (U : Finset (Site d)) (σ : Fin d → Bool) : RectangleChargeRing P := by
  classical
  exact finiteRegionCharge P (U.filter (InOrthantAt center σ))

@[simp]
theorem orthantChargeAt_zero {d : ℕ} (P : Finset (Box d))
    (U : Finset (Site d)) (σ : Fin d → Bool) :
    orthantChargeAt P 0 U σ = orthantFragmentCharge P U σ := by
  classical
  simp [orthantChargeAt, InOrthantAt, orthantFragmentCharge]

/-- Recentring and then returning to the actual chart transports every
fragment charge by the *same* literal translation monomial. -/
theorem orthantChargeAt_translate {d : ℕ} (P : Finset (Box d)) (g : Site d)
    (U : Finset (Site d)) (σ : Fin d → Bool) :
    orthantChargeAt P g (U.image fun u => g + u) σ =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial g) *
        orthantFragmentCharge P U σ := by
  classical
  have hMem (u : Site d) : InOrthantAt g σ (g + u) ↔ InCoordinateOrthant σ u := by
    simp only [InOrthantAt, add_sub_cancel_left]
  have hFilter : (U.image fun u => g + u).filter (InOrthantAt g σ) =
      (U.filter (InCoordinateOrthant σ)).image (fun u => g + u) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hx⟩
      exact ⟨u, ⟨hu, (hMem u).mp hx⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, (hMem u).mpr hu'⟩
  unfold orthantChargeAt orthantFragmentCharge
  rw [hFilter, finiteRegionCharge_translate_image]

theorem orthantChargeAt_translate_box {d : ℕ} (P : Finset (Box d)) (g : Site d)
    (B : HalfOpenLatticeBox d) (σ : Fin d → Bool) :
    orthantChargeAt P g (B.translate g).finsetCells σ =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial g) *
        orthantFragmentCharge P B.finsetCells σ := by
  rw [HalfOpenLatticeBox.finsetCells_translate_image, orthantChargeAt_translate]

namespace HalfOpenLatticeBox

/-- A strict crossing has lattice cells on both sides of the cut at zero. -/
def CrossesZero {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) : Prop :=
  B.lower i < 0 ∧ 0 < B.upper i

instance {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) : Decidable (B.CrossesZero i) :=
  inferInstanceAs (Decidable (B.lower i < 0 ∧ 0 < B.upper i))

/-- Every missed cut keeps the outer box on the same side as the inner box. -/
def GuardsMissedCuts {d : ℕ} (C W : HalfOpenLatticeBox d) : Prop :=
  ∀ i, (0 ≤ C.lower i → 0 ≤ W.lower i) ∧ (C.upper i ≤ 0 → W.upper i ≤ 0)

theorem GuardsMissedCuts.trans {d : ℕ} {A B C : HalfOpenLatticeBox d}
    (hAB : A.GuardsMissedCuts B) (hBC : B.GuardsMissedCuts C) :
    A.GuardsMissedCuts C := by
  intro i
  exact ⟨(hBC i).1 ∘ (hAB i).1, (hBC i).2 ∘ (hAB i).2⟩

/-- No carrier contained in the guarded outer box introduces an old missed cut. -/
theorem GuardsMissedCuts.not_crosses_of_nested {d : ℕ} {C W B : HalfOpenLatticeBox d}
    (h : C.GuardsMissedCuts W) (hn : B.IsNestedIn W) {i : Fin d}
    (hi : ¬ C.CrossesZero i) : ¬ B.CrossesZero i := by
  intro hB
  by_cases hlo : 0 ≤ C.lower i
  · exact (not_lt_of_ge (((h i).1 hlo).trans (hn i).1)) hB.1
  · have hup : C.upper i ≤ 0 := by
      apply le_of_not_gt
      intro hu
      exact hi ⟨lt_of_not_ge hlo, hu⟩
    exact (not_lt_of_ge ((hn i).2.2.trans ((h i).2 hup))) hB.2

end HalfOpenLatticeBox

private def guardedOrthantBox {d : ℕ} (C W : HalfOpenLatticeBox d) (σ : Fin d → Bool) :
    HalfOpenLatticeBox d :=
  ⟨fun i => if C.CrossesZero i ∧ σ i then 0 else W.lower i,
   fun i => if C.CrossesZero i ∧ ¬ σ i then 0 else W.upper i⟩

private theorem guardedOrthantBox_cells {d : ℕ} (C W : HalfOpenLatticeBox d)
    (hn : C.IsNestedIn W) (σ : Fin d → Bool)
    (hside : ∀ i, ¬ C.CrossesZero i → ∀ u ∈ W.finsetCells,
      if σ i then 0 ≤ u i else u i < 0) :
    (guardedOrthantBox C W σ).finsetCells =
      W.finsetCells.filter (InCoordinateOrthant σ) := by
  ext u
  rw [Finset.mem_filter, (guardedOrthantBox C W σ).mem_finsetCells_iff, W.mem_finsetCells_iff]
  constructor
  · intro hu
    have hw : u ∈ W.cells := by
      intro i
      have hh := hu i
      have hnest := hn i
      by_cases hi : C.CrossesZero i
      · have hl := hi.1
        have hh' := hi.2
        cases he : σ i <;> simp [guardedOrthantBox, hi, he] at hh <;> omega
      · simpa [guardedOrthantBox, hi] using hh
    refine ⟨hw, fun i => ?_⟩
    by_cases hi : C.CrossesZero i
    · have hh := hu i
      cases he : σ i <;> simp [guardedOrthantBox, hi, he] at hh ⊢ <;> omega
    · exact hside i hi u ((W.mem_finsetCells_iff u).mpr hw)
  · rintro ⟨hu, hs⟩ i
    have hh := hu i
    have hs' := hs i
    by_cases hi : C.CrossesZero i
    · cases he : σ i <;> simp [guardedOrthantBox, hi, he] at hs' ⊢ <;> omega
    · simpa [guardedOrthantBox, hi] using hh

private theorem guarded_orthant_zero {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (C W : HalfOpenLatticeBox 4) (hn : C.IsNestedIn W) (hguard : C.GuardsMissedCuts W)
    (j : Fin 4)
    (hphase : ∀ i ≠ j, if C.CrossesZero i then
      (M : ℤ) ∣ W.lower i ∧ (M : ℤ) ∣ W.upper i else (M : ℤ) ∣ W.upper i - W.lower i)
    (σ : Fin 4 → Bool) : orthantFragmentCharge P W.finsetCells σ = 0 := by
  classical
  by_cases hside : ∀ i, ¬ C.CrossesZero i → ∀ u ∈ W.finsetCells,
      if σ i then 0 ≤ u i else u i < 0
  · let B := guardedOrthantBox C W σ
    have hB := guardedOrthantBox_cells C W hn σ hside
    have hwidth (i : Fin 4) (hi : i ≠ j) : (M : ℤ) ∣ B.upper i - B.lower i := by
      have he := hphase i hi
      by_cases hx : C.CrossesZero i
      · rw [if_pos hx] at he
        cases hσ : σ i
        · simpa [B, guardedOrthantBox, hx, hσ] using (dvd_neg.mpr he.1)
        · simpa [B, guardedOrthantBox, hx, hσ] using he.2
      · simpa [B, guardedOrthantBox, hx] using he
    have hordered (i : Fin 4) : B.lower i ≤ B.upper i := by
      have hi := hn i
      by_cases hx : C.CrossesZero i
      · have h := hx
        unfold HalfOpenLatticeBox.CrossesZero at h
        cases hσ : σ i <;> simp [B, guardedOrthantBox, hx, hσ] <;> omega
      · simpa [B, guardedOrthantBox, hx] using (hi.1.trans (hi.2.1.trans hi.2.2))
    obtain ⟨u, v, huv, hu, hv⟩ : ∃ u v : Fin 4, u ≠ v ∧ u ≠ j ∧ v ≠ j := by
      fin_cases j
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    unfold orthantFragmentCharge
    rw [← hB]
    exact hP.latticeBoxCharge_zero_of_two_multiple_sides_four M hM B hordered u v huv
      (hwidth u hu) (hwidth v hv)
  · push Not at hside
    obtain ⟨i, hi, u, hu, hσ⟩ := hside
    have hw := (W.mem_finsetCells_iff u).mp hu i
    have hempty : W.finsetCells.filter (InCoordinateOrthant σ) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hv, hvσ⟩ := Finset.mem_filter.mp hv
      have hvw := (W.mem_finsetCells_iff v).mp hv i
      have hlo : 0 ≤ C.lower i ∨ C.upper i ≤ 0 := by
        unfold HalfOpenLatticeBox.CrossesZero at hi
        omega
      have hvσ' := hvσ i
      cases hs : σ i <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hσ hvσ'
      · rcases hlo with h | h
        · have hh := (hguard i).1 h
          omega
        · have hh := (hguard i).2 h
          omega
      · rcases hlo with h | h
        · have hh := (hguard i).1 h
          omega
        · have hh := (hguard i).2 h
          omega
    simp [orthantFragmentCharge, hempty, finiteRegionCharge]

/-- For an original-grid carrier with a missed cut, enlarge all untethered
unused intervals on their own side and peel in the actual cut coordinates.
The resulting positive shell introduces no old missed cut. -/
theorem TwoAxisCondition.exists_guardedCompactShell {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) (j : Fin 4) :
    ∃ cutoff : ℕ, ∀ (C : HalfOpenLatticeBox 4) (R : ↥P),
      (∀ i, C.lower i ≤ C.upper i) → (cutoff : ℤ) ≤ C.upper j - C.lower j →
      ¬ C.CrossesZero j → (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      ∃ W : HalfOpenLatticeBox 4, C.IsNestedIn W ∧ C.GuardsMissedCuts W ∧
        W.lower j = C.lower j ∧ W.upper j = C.upper j ∧
        (∀ i, C.lower i - W.lower i < (cutoff : ℤ) + 2 * (M : ℤ) ∧
          W.upper i - C.upper i < (cutoff : ℤ) + 2 * (M : ℤ)) ∧
        (∀ i ≠ j, if C.CrossesZero i then
          (M : ℤ) ∣ W.lower i ∧ (M : ℤ) ∣ W.upper i else (M : ℤ) ∣ W.upper i - W.lower i) ∧
        FiniteRegionTiling P (W.finsetCells \ C.finsetCells) ∧
        (∀ σ, orthantFragmentCharge P W.finsetCells σ = 0) := by
  obtain ⟨cutoff, hfill⟩ := hP.exists_uniform_tangentBandTiling_threshold j
  refine ⟨cutoff, ?_⟩
  intro C R hOrd hJ hJmiss hR
  let width (i : Fin 4) := C.upper i - C.lower i
  let r (i : Fin 4) := roundUpMultiple M (width i)
  have hRound (i : Fin 4) := roundUpMultiple_spec hMpos (width i)
  have hPad (i : Fin 4) : 0 ≤ r i - width i ∧ r i - width i < (M : ℤ) := by
    have hh := (hRound i).2
    change width i ≤ r i ∧ r i < width i + (M : ℤ) at hh
    omega
  let left (i : Fin 4) := i ≠ j ∧ C.upper i ≤ 0
  let right (i : Fin 4) := i ≠ j ∧ 0 < C.upper i
  let A : HalfOpenLatticeBox 4 := ⟨
    fun i => if left i then C.lower i - (r i - width i) else C.lower i,
    fun i => if right i then C.upper i + (r i - width i) else C.upper i⟩
  have hCA : C.IsNestedIn A := by
    intro i
    have hh := (hPad i).1
    have ho := hOrd i
    change (if left i then C.lower i - (r i - width i) else C.lower i) ≤ C.lower i ∧
      C.lower i ≤ C.upper i ∧ C.upper i ≤
        (if right i then C.upper i + (r i - width i) else C.upper i)
    constructor
    · split <;> omega
    · exact ⟨ho, by split <;> omega⟩
  have hAwidth (i : Fin 4) (hi : i ≠ j) : A.upper i - A.lower i = r i := by
    have hw : width i = C.upper i - C.lower i := rfl
    by_cases hm : C.upper i ≤ 0
    · have hm' := not_lt_of_ge hm
      simp [A, left, right, hi, hm, hm']
      omega
    · have hm' := lt_of_not_ge hm
      simp [A, left, right, hi, hm, hm']
      omega
  have hAloJ : A.lower j = C.lower j := by simp [A, left]
  have hAhiJ : A.upper j = C.upper j := by simp [A, right]
  have hRdiv (i : Fin 4) : (R.val i : ℤ) ∣ (M : ℤ) := by
    exact_mod_cast hM R.val R.property i
  have hdiff (i : Fin 4) : (R.val i : ℤ) ∣ r i - width i :=
    dvd_sub ((hRdiv i).trans (hRound i).1) (hR i)
  have hAC : FiniteRegionTiling P (A.finsetCells \ C.finsetCells) := by
    refine alignedSingleTileShellTiling R hCA ?_ hR ?_ ?_
    · intro i
      by_cases hi : i = j
      · subst i
        simpa only [hAloJ, hAhiJ] using hR j
      · rw [hAwidth i hi]
        exact (hRdiv i).trans (hRound i).1
    · intro i
      change (R.val i : ℤ) ∣ C.lower i - (if left i then C.lower i - (r i - width i) else C.lower i)
      split
      · convert hdiff i using 1
        ring
      · simp
    · intro i
      change (R.val i : ℤ) ∣
        (if right i then C.upper i + (r i - width i) else C.upper i) - C.upper i
      split
      · simpa only [add_sub_cancel_left] using hdiff i
      · simp
  let n (i : Fin 4) := roundUpMultiple M ((cutoff : ℤ) - A.lower i)
  let p (i : Fin 4) := roundUpMultiple M ((cutoff : ℤ) + A.upper i)
  have hn (i : Fin 4) := roundUpMultiple_spec hMpos ((cutoff : ℤ) - A.lower i)
  have hp (i : Fin 4) := roundUpMultiple_spec hMpos ((cutoff : ℤ) + A.upper i)
  let W : HalfOpenLatticeBox 4 :=
    ⟨fun i => if C.CrossesZero i then -n i else A.lower i,
     fun i => if C.CrossesZero i then p i else A.upper i⟩
  have hMiss (i : Fin 4) (hi : ¬ C.CrossesZero i) :
      W.lower i = A.lower i ∧ W.upper i = A.upper i :=
    ⟨if_neg hi, if_neg hi⟩
  have hCross (i : Fin 4) (hi : C.CrossesZero i) :
      W.lower i = -n i ∧ W.upper i = p i :=
    ⟨if_pos hi, if_pos hi⟩
  have hGaps (i : Fin 4) (hi : C.CrossesZero i) :
      (cutoff : ℤ) ≤ A.lower i - W.lower i ∧ (cutoff : ℤ) ≤ W.upper i - A.upper i := by
    have hlo : (cutoff : ℤ) - A.lower i ≤ n i := (hn i).2.1
    have hhi : (cutoff : ℤ) + A.upper i ≤ p i := (hp i).2.1
    rw [(hCross i hi).1, (hCross i hi).2]
    omega
  have hAW : A.IsNestedIn W := by
    intro i
    have hmid := (hCA i).1.trans ((hCA i).2.1.trans (hCA i).2.2)
    by_cases hi : C.CrossesZero i
    · have h := hGaps i hi
      have hn := Int.natCast_nonneg cutoff
      exact ⟨by omega, hmid, by omega⟩
    · rw [(hMiss i hi).1, (hMiss i hi).2]
      exact ⟨le_rfl, hmid, le_rfl⟩
  have hCW : C.IsNestedIn W := fun i =>
    ⟨(hAW i).1.trans (hCA i).1, hOrd i, (hCA i).2.2.trans (hAW i).2.2⟩
  have hGuard : C.GuardsMissedCuts W := by
    intro i
    constructor
    · intro hlo
      have hx : ¬ C.CrossesZero i := fun hh => (not_lt_of_ge hlo) hh.1
      rw [(hMiss i hx).1]
      by_cases hu : C.upper i ≤ 0
      · have he : C.lower i = C.upper i := by have ho := hOrd i; omega
        have hr : r i - width i = 0 := by
          simp [r, width, he, roundUpMultiple]
        simp [A, hr, hlo]
      · simpa [A, left, hu] using hlo
    · intro hhi
      have hx : ¬ C.CrossesZero i := fun hh => (not_lt_of_ge hhi) hh.2
      rw [(hMiss i hx).2]
      simpa [A, right, not_lt_of_ge hhi] using hhi
  have hWloJ := (hMiss j hJmiss).1.trans hAloJ
  have hWhiJ := (hMiss j hJmiss).2.trans hAhiJ
  have hPhase (i : Fin 4) (hi : i ≠ j) :
      if C.CrossesZero i then (M : ℤ) ∣ W.lower i ∧ (M : ℤ) ∣ W.upper i
      else (M : ℤ) ∣ W.upper i - W.lower i := by
    by_cases hx : C.CrossesZero i
    · rw [if_pos hx, (hCross i hx).1, (hCross i hx).2]
      exact ⟨dvd_neg.mpr (hn i).1, (hp i).1⟩
    · rw [if_neg hx, (hMiss i hx).1, (hMiss i hx).2, hAwidth i hi]
      exact (hRound i).1
  have hWdiv (i : Fin 4) (hi : i ≠ j) : (M : ℤ) ∣ W.upper i - W.lower i := by
    have h := hPhase i hi
    split at h
    · exact dvd_sub h.2 h.1
    · exact h
  have hWA : FiniteRegionTiling P (W.finsetCells \ A.finsetCells) := by
    apply finiteRegionTiling_shell_of_slabs hAW
    intro i upper
    by_cases hx : C.CrossesZero i
    · have hi : i ≠ j := fun h => hJmiss (h ▸ hx)
      apply hfill i hi
      · rw [shellSlab_normal_width]
        cases upper
        · exact (hGaps i hx).1
        · exact (hGaps i hx).2
      · rw [shellSlab_transverse_width W A hi.symm]
        split
        · rwa [hAloJ, hAhiJ]
        · rwa [hWloJ, hWhiJ]
      · exact shellSlab_ordered hAW i upper
      · intro tile ht k hki hkj
        have hTile : (tile k : ℤ) ∣ (M : ℤ) := by exact_mod_cast hM tile ht k
        apply hTile.trans
        rw [shellSlab_transverse_width W A hki]
        split
        · rw [hAwidth k hkj]
          exact (hRound k).1
        · exact hWdiv k hkj
    · have hw : (shellSlab W A i upper).upper i = (shellSlab W A i upper).lower i := by
        have hh := shellSlab_normal_width W A i upper
        rw [(hMiss i hx).1, (hMiss i hx).2] at hh
        simp only [sub_self, ite_self] at hh
        omega
      have hempty : (shellSlab W A i upper).finsetCells = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hh := ((shellSlab W A i upper).mem_finsetCells_iff u).mp hu i
        omega
      rw [hempty]
      exact FiniteRegionTiling.empty P
  refine ⟨W, hCW, hGuard, hWloJ, hWhiJ, ?_, hPhase,
    FiniteRegionTiling.union_shells hCA.finsetCells_subset hAW.finsetCells_subset hWA hAC,
    guarded_orthant_zero hP M hM C W hCW hGuard j hPhase⟩
  intro i
  have hm : (0 : ℤ) < M := by exact_mod_cast hMpos
  have hc := Int.natCast_nonneg cutoff
  have hpad := (hPad i).2
  have hlow : C.lower i - A.lower i < (M : ℤ) := by
    change C.lower i - (if left i then C.lower i - (r i - width i) else C.lower i) < _
    split <;> omega
  have hhigh : A.upper i - C.upper i < (M : ℤ) := by
    change (if right i then C.upper i + (r i - width i) else C.upper i) - C.upper i < _
    split <;> omega
  by_cases hi : C.CrossesZero i
  · have hn' : n i < (cutoff : ℤ) - A.lower i + (M : ℤ) := (hn i).2.2
    have hp' : p i < (cutoff : ℤ) + A.upper i + (M : ℤ) := (hp i).2.2
    rw [(hCross i hi).1, (hCross i hi).2]
    omega
  · rw [(hMiss i hi).1, (hMiss i hi).2]
    omega

private theorem orthantCharge_sdiff {d : ℕ} (P : Finset (Box d))
    (U V : Finset (Site d)) (hv : V ⊆ U) (σ : Fin d → Bool) :
    orthantFragmentCharge P (U \ V) σ =
      orthantFragmentCharge P U σ - orthantFragmentCharge P V σ := by
  classical
  have hf : (U \ V).filter (InCoordinateOrthant σ) =
      U.filter (InCoordinateOrthant σ) \ V.filter (InCoordinateOrthant σ) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  unfold orthantFragmentCharge
  rw [hf, finiteRegionCharge_sdiff_of_subset]
  intro u hu
  obtain ⟨hu, hs⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hv hu, hs⟩

private theorem nested_of_cells_subset_pos {d : ℕ} {B W : HalfOpenLatticeBox d}
    (hB : ∀ i, B.lower i < B.upper i) (hSub : B.finsetCells ⊆ W.finsetCells) :
    B.IsNestedIn W := by
  have hlo : B.lower ∈ B.finsetCells := (B.mem_finsetCells_iff _).mpr
    (fun i => ⟨le_rfl, hB i⟩)
  have htop : (fun i => B.upper i - 1) ∈ B.finsetCells := by
    apply (B.mem_finsetCells_iff _).mpr
    intro i
    change B.lower i ≤ B.upper i - 1 ∧ B.upper i - 1 < B.upper i
    have hi := hB i
    omega
  intro i
  have ha := (W.mem_finsetCells_iff _).mp (hSub hlo) i
  have hb := ((W.mem_finsetCells_iff _).mp (hSub htop) i).2
  change B.upper i - 1 < W.upper i at hb
  exact ⟨ha.1, (hB i).le, by omega⟩

private theorem anchor_bounds_finsetCells {d : ℕ} {P : Finset (Box d)} (A : AnchoredBox P) :
    A.latticeBounds.finsetCells = A.finsetCells := by
  ext u
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, AnchoredBox.mem_finsetCells_iff,
    A.latticeBounds_cells]

/-- Stretch a guarded shell. Its pieces remain original-grid carriers of
the same types, at the exact physical endpoints given by the mesh. -/
theorem stretchedGuardedShell_inverse {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) (a : ℤ)
    (C₀ W₀ : HalfOpenLatticeBox 4) (hNest : C₀.IsNestedIn W₀)
    (j : Fin 4) (hj : ¬ C₀.CrossesZero j)
    (hPhase : ∀ i ≠ j, if C₀.CrossesZero i then
      (M : ℤ) ∣ W₀.lower i ∧ (M : ℤ) ∣ W₀.upper i else (M : ℤ) ∣ W₀.upper i - W₀.lower i)
    (φ : Fin 4 → ℤ → ℤ) (hMod : ∀ i, AdmissibleChargeMesh M (φ i))
    (hMono : ∀ i, StrictMono (φ i)) (hWide : ∀ i t, a ≤ φ i (t + 1) - φ i t)
    (hCross : ∀ i, (stretchedLatticeBox φ C₀).CrossesZero i ↔ C₀.CrossesZero i)
    (hZero : ∀ i, C₀.CrossesZero i → φ i 0 = 0)
    (hGuard : (stretchedLatticeBox φ C₀).GuardsMissedCuts (stretchedLatticeBox φ W₀))
    (hFat : ∀ i t, W₀.lower i ≤ t → t ≤ W₀.upper i → φ i t ≠ 0 → a ≤ |φ i t|)
    (hTile : FiniteRegionTiling P (W₀.finsetCells \ C₀.finsetCells)) :
    let C := stretchedLatticeBox φ C₀
    let W := stretchedLatticeBox φ W₀
    ∃ T : Finset (AnchoredBox P),
      let B := fun D : AnchoredBox P => stretchedLatticeBox φ D.latticeBounds
      T.card ≤ W₀.finsetCells.card ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint (fun D => (B D).finsetCells) ∧
      T.biUnion (fun D => (B D).finsetCells) = W.finsetCells \ C.finsetCells ∧
      (∀ D ∈ T, (B D).IsNestedIn W ∧ ¬ (B D).CrossesZero j ∧
        ∀ i, a ≤ (B D).upper i - (B D).lower i ∧
          ((D.tile.val i : ℤ) ∣ (B D).upper i - (B D).lower i) ∧
          ((B D).lower i ≠ 0 → a ≤ |(B D).lower i|) ∧
          ((B D).upper i ≠ 0 → a ≤ |(B D).upper i|)) ∧
      ∀ σ, (∑ D ∈ T, orthantFragmentCharge P (B D).finsetCells σ) =
        -orthantFragmentCharge P C.finsetCells σ := by
  classical
  dsimp only
  obtain ⟨T, hDisj, hCover⟩ := hTile
  let C := stretchedLatticeBox φ C₀
  let W := stretchedLatticeBox φ W₀
  let B := fun D : AnchoredBox P => stretchedLatticeBox φ D.latticeBounds
  obtain ⟨hDisj', hCover'⟩ := stretchedShell_carrier_partition φ hMono W₀ C₀ T hDisj hCover
  have hNW : C.IsNestedIn W := by
    intro i
    exact ⟨(hMono i).monotone (hNest i).1, (hMono i).monotone (hNest i).2.1,
      (hMono i).monotone (hNest i).2.2⟩
  have hActualPhase (i : Fin 4) (hi : i ≠ j) :
      if C.CrossesZero i then (M : ℤ) ∣ W.lower i ∧ (M : ℤ) ∣ W.upper i
      else (M : ℤ) ∣ W.upper i - W.lower i := by
    have hp := hPhase i hi
    by_cases hx : C₀.CrossesZero i
    · rw [if_pos ((hCross i).mpr hx)]
      rw [if_pos hx] at hp
      have hF (t : ℤ) (ht : (M : ℤ) ∣ t) : (M : ℤ) ∣ φ i t := by
        have ht' : (M : ℤ) ∣ t - 0 := by simpa only [sub_zero] using ht
        have h := (hMod i).dvd_interval (M : ℤ) 0 t (dvd_refl _) ht'
        rwa [hZero i hx, sub_zero] at h
      exact ⟨hF _ hp.1, hF _ hp.2⟩
    · rw [if_neg (fun he => hx ((hCross i).mp he))]
      rw [if_neg hx] at hp
      exact (hMod i).dvd_interval (M : ℤ) _ _ (dvd_refl _) hp
  have hSub (D : AnchoredBox P) (hD : D ∈ T) : D.finsetCells ⊆ W₀.finsetCells := by
    intro u hu
    have h := Finset.mem_biUnion.mpr ⟨D, hD, hu⟩
    rw [hCover] at h
    exact (Finset.mem_sdiff.mp h).1
  have hAnchor (D : AnchoredBox P) : D.anchor ∈ D.finsetCells := by
    rw [← anchor_bounds_finsetCells]
    apply (D.latticeBounds.mem_finsetCells_iff _).mpr
    intro i
    change D.anchor i ≤ D.anchor i ∧ D.anchor i < D.anchor i + (D.tile.val i : ℤ)
    have h : (0 : ℤ) < (D.tile.val i : ℤ) := by exact_mod_cast (D.tile.val i).pos
    exact ⟨le_rfl, by omega⟩
  have hCount : T.card ≤ W₀.finsetCells.card := by
    apply Finset.card_le_card_of_injOn AnchoredBox.anchor
    · intro D hD
      exact hSub D hD (hAnchor D)
    · intro A hA D hD he
      by_contra hne
      exact Finset.disjoint_left.mp (hDisj hA hD hne) (hAnchor A) (he.symm ▸ hAnchor D)
  refine ⟨T, hCount, hDisj', hCover', ?_, ?_⟩
  · intro D hD
    have hp (i : Fin 4) : (0 : ℤ) < (D.tile.val i : ℤ) := by exact_mod_cast (D.tile.val i).pos
    have hDNest : D.latticeBounds.IsNestedIn W₀ := by
      apply nested_of_cells_subset_pos
      · intro i
        change D.anchor i < D.anchor i + (D.tile.val i : ℤ)
        have h := hp i
        omega
      · rw [anchor_bounds_finsetCells]
        exact hSub D hD
    have hb : (B D).IsNestedIn W := by
      intro i
      exact ⟨(hMono i).monotone (hDNest i).1, (hMono i).monotone (hDNest i).2.1,
        (hMono i).monotone (hDNest i).2.2⟩
    refine ⟨hb, hGuard.not_crosses_of_nested hb (fun h => hj ((hCross j).mp h)), ?_⟩
    intro i
    have hBounds := hDNest i
    have hStep : D.latticeBounds.lower i + 1 ≤ D.latticeBounds.upper i := by
      change D.anchor i + 1 ≤ D.anchor i + (D.tile.val i : ℤ)
      have h := hp i
      omega
    have hstep' := (hMono i).monotone hStep
    have hwide := hWide i (D.latticeBounds.lower i)
    have hgrid : (D.tile.val i : ℤ) ∣ D.latticeBounds.upper i - D.latticeBounds.lower i := by
      change (D.tile.val i : ℤ) ∣ D.anchor i + (D.tile.val i : ℤ) - D.anchor i
      simp
    have hgrid' := (hMod i).dvd_interval (D.tile.val i : ℤ) _ _
      (by exact_mod_cast hM D.tile.val D.tile.property i) hgrid
    refine ⟨?_, hgrid', hFat i _ hBounds.1 (hBounds.2.1.trans hBounds.2.2),
      hFat i _ (hBounds.1.trans hBounds.2.1) hBounds.2.2⟩
    change a ≤ φ i (D.latticeBounds.upper i) - φ i (D.latticeBounds.lower i)
    omega
  · intro σ
    rw [← orthantFragmentCharge_biUnion P T (fun D => (B D).finsetCells) hDisj' σ, hCover',
      orthantCharge_sdiff P _ _ hNW.finsetCells_subset σ,
      guarded_orthant_zero hP M hM C W hNW hGuard j hActualPhase σ, zero_sub]

private structure GuardedIntervalMesh (M : ℕ) (a g s t : ℤ) where
  lo : ℤ
  hi : ℤ
  f : ℤ → ℤ
  ordered : lo < hi
  bounded : -(g + (M : ℤ)) < lo ∧ hi < g + (M : ℤ)
  width : g ≤ hi - lo
  residues : Int.ModEq (M : ℤ) (hi - lo) (t - s)
  left_eq : f lo = s
  right_eq : f hi = t
  admissible : AdmissibleChargeMesh M f
  mono : StrictMono f
  increment : ∀ k, a ≤ f (k + 1) - f k
  positive : 0 ≤ s → lo = 0 ∧ f 0 = s
  negative : t ≤ 0 → hi = 0 ∧ f 0 = t
  crosses : s < 0 → 0 < t → lo < 0 ∧ 0 < hi ∧ f 0 = 0
  left_collar : ∀ k ≤ lo, (0 ≤ s → lo ≤ k) → s - f k = a * (lo - k)
  right_collar : ∀ k ≥ hi, (t ≤ 0 → k ≤ hi) → f k - t = a * (k - hi)

private theorem exists_guardedIntervalMesh (M : ℕ) (hM : 0 < M)
    (a g s t : ℤ) (ha : 0 < a) (hg : 0 < g) (haM : Int.ModEq (M : ℤ) a 1)
    (hw : a * (g + (M : ℤ)) ≤ t - s)
    (hc : s < 0 → 0 < t → a * (g + (M : ℤ)) ≤ -s ∧ a * (g + (M : ℤ)) ≤ t) :
    Nonempty (GuardedIntervalMesh M a g s t) := by
  let depth := a * (g + (M : ℤ))
  have hdepth : 0 < depth := mul_pos ha (add_pos_of_pos_of_nonneg hg (Int.natCast_nonneg _))
  let L := if 0 ≤ s then depth else if t ≤ 0 then t-s else -s
  let R := if t ≤ 0 then depth else if 0 ≤ s then t-s else t
  have hL : depth ≤ L := by
    dsimp only [L]
    split
    · rfl
    · rename_i hs
      split
      · exact hw
      · rename_i ht
        exact (hc (by omega) (by omega)).1
  have hR : depth ≤ R := by
    dsimp only [R]
    split
    · rfl
    · rename_i ht
      split
      · exact hw
      · rename_i hs
        exact (hc (by omega) (by omega)).2
  obtain ⟨l, r, hl, hliml, hr, hlimr, hresl, hresr, ψ, hψmod, hψmono, hψw, hψ0,
    hψl, hψr, hψleft, hψright⟩ :=
    exists_bounded_representative_mesh M hM a g L R ha hg haM hL hR
  let lo := if 0 ≤ s then 0 else -l
  let hi := if t ≤ 0 then 0 else r
  let offset := if 0 ≤ s then s else if t ≤ 0 then t else 0
  let φ (k : ℤ) := ψ k + offset
  have hφ0 : φ 0 = offset := by simp [φ, hψ0]
  have hLower : φ lo = s := by
    by_cases hs : 0 ≤ s
    · simp [lo, offset, φ, hs, hψ0]
    · by_cases ht : t ≤ 0
      · simp [lo, offset, φ, hs, ht, L, hψl]
      · simp [lo, offset, φ, hs, ht, L, hψl]
  have hUpper : φ hi = t := by
    by_cases hs : 0 ≤ s
    · have ht : ¬ t ≤ 0 := by change 0 < a * (g + (M : ℤ)) at hdepth; omega
      simp [hi, offset, φ, hs, ht, R, hψr]
    · by_cases ht : t ≤ 0
      · simp [hi, offset, φ, hs, ht, hψ0]
      · simp [hi, offset, φ, hs, ht, R, hψr]
  have hφdiff (x y : ℤ) : φ x - φ y = ψ x - ψ y := by dsimp only [φ]; ring
  have hφwide (k : ℤ) : a ≤ φ (k+1) - φ k := by rw [hφdiff]; exact hψw k
  have hφmod : AdmissibleChargeMesh M φ := by
    intro k
    rw [hφdiff]
    exact hψmod k
  have hφmono : StrictMono φ := fun _ _ h => by
    have hh := hψmono h
    dsimp only [φ]
    omega
  have hord : lo < hi := hφmono.lt_iff_lt.mp (by
    rw [hLower, hUpper]
    change 0 < a * (g + (M : ℤ)) at hdepth
    omega)
  have hres : Int.ModEq (M : ℤ) (hi - lo) (t - s) := by
    by_cases hs : 0 ≤ s
    · have ht : ¬ t ≤ 0 := by change 0 < a * (g + (M : ℤ)) at hdepth; omega
      simpa [lo, hi, R, hs, ht] using hresr
    · by_cases ht : t ≤ 0
      · simpa [lo, hi, L, hs, ht] using hresl
      · simpa [lo, hi, L, R, hs, ht, sub_eq_add_neg] using hresr.add hresl
  refine ⟨⟨lo, hi, φ, hord, ?_, ?_, hres, hLower, hUpper, hφmod, hφmono, hφwide,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hm := Int.natCast_nonneg M
    dsimp only [lo, hi]
    constructor <;> split <;> omega
  · have htpos : s < t := by change 0 < a * (g + (M : ℤ)) at hdepth; omega
    by_cases hs : 0 ≤ s
    · have ht : ¬ t ≤ 0 := by omega
      simpa [lo, hi, hs, ht] using hr
    · by_cases ht : t ≤ 0
      · simpa [lo, hi, hs, ht] using hl
      · simp [lo, hi, hs, ht]
        omega
  · intro hs
    simp [lo, offset, hφ0, hs]
  · intro ht
    have hs : ¬ 0 ≤ s := by change 0 < a * (g + (M : ℤ)) at hdepth; omega
    simp [hi, offset, hφ0, hs, ht]
  · intro hs ht
    have hs' : ¬ 0 ≤ s := by omega
    have ht' : ¬ t ≤ 0 := by omega
    simp [lo, hi, offset, hφ0, hs', ht']
    constructor <;> omega
  · intro k hk hstay
    by_cases hs : 0 ≤ s
    · have he : k = lo := le_antisymm hk (hstay hs)
      simp [he, hLower]
    · have hlo : lo = -l := if_neg hs
      rw [← hLower, hφdiff, hlo]
      exact hψleft _ (hk.trans_eq hlo)
  · intro k hk hstay
    by_cases ht : t ≤ 0
    · have he : k = hi := le_antisymm (hstay ht) hk
      simp [he, hUpper]
    · have hhi : hi = r := if_neg ht
      rw [← hUpper, hφdiff, hhi]
      exact hψright _ (hhi.symm.trans_le hk)

private theorem positive_mesh_endpoint_fat {f : ℤ → ℤ} {a k : ℤ}
    (hMono : StrictMono f) (hWide : a ≤ f 1 - f 0) (hk : 0 ≤ k)
    (hzero : 0 ≤ f 0) (hfat : f 0 ≠ 0 → a ≤ f 0) (hne : f k ≠ 0) :
    a ≤ |f k| := by
  have hn := hzero.trans (hMono.monotone hk)
  rw [abs_of_nonneg hn]
  by_cases hz : f 0 = 0
  · have h1 : 1 ≤ k := by
      by_contra! h
      have he : k = 0 := by omega
      exact hne (he ▸ hz)
    have he := hMono.monotone h1
    omega
  · exact (hfat hz).trans (hMono.monotone hk)

private theorem negative_mesh_endpoint_fat {f : ℤ → ℤ} {a k : ℤ}
    (hMono : StrictMono f) (hWide : a ≤ f 0 - f (-1)) (hk : k ≤ 0)
    (hzero : f 0 ≤ 0) (hfat : f 0 ≠ 0 → a ≤ -f 0) (hne : f k ≠ 0) :
    a ≤ |f k| := by
  have hn := (hMono.monotone hk).trans hzero
  rw [abs_of_nonpos hn]
  by_cases hz : f 0 = 0
  · have h1 : k ≤ -1 := by
      by_contra! h
      have he : k = 0 := by omega
      exact hne (he ▸ hz)
    have he := hMono.monotone h1
    omega
  · have he := hMono.monotone hk
    have hf := hfat hz
    omega

/-- A sufficiently deep carrier with any missed cut admits a bounded
positive fat inverse of its complete sixteen-entry charge vector. -/
theorem TwoAxisCondition.exists_bounded_guardedCompactInverse {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) (j : Fin 4)
    (a : ℤ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) a 1) :
    ∃ (depth : ℤ) (bound : ℕ) (collar : ℤ), a ≤ depth ∧ 0 < collar ∧
      ∀ (C : HalfOpenLatticeBox 4) (R : ↥P), ¬ C.CrossesZero j →
      (∀ i, depth ≤ C.upper i - C.lower i ∧
        (C.CrossesZero i → depth ≤ -C.lower i ∧ depth ≤ C.upper i) ∧
        (C.lower i ≠ 0 → a ≤ |C.lower i|) ∧ (C.upper i ≠ 0 → a ≤ |C.upper i|)) →
      (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      ∃ (W : HalfOpenLatticeBox 4) (T : Finset (AnchoredBox P)) (B : AnchoredBox P → HalfOpenLatticeBox 4),
        C.IsNestedIn W ∧ C.GuardsMissedCuts W ∧ W.lower j = C.lower j ∧ W.upper j = C.upper j ∧
        (∀ i, C.lower i - W.lower i < collar ∧ W.upper i - C.upper i < collar) ∧
        T.card ≤ bound ∧ (T : Set (AnchoredBox P)).PairwiseDisjoint (fun D => (B D).finsetCells) ∧
        T.biUnion (fun D => (B D).finsetCells) = W.finsetCells \ C.finsetCells ∧
        (∀ D ∈ T, (B D).IsNestedIn W ∧ ¬ (B D).CrossesZero j ∧
          ∀ i, a ≤ (B D).upper i - (B D).lower i ∧
            ((D.tile.val i : ℤ) ∣ (B D).upper i - (B D).lower i) ∧
            ((B D).lower i ≠ 0 → a ≤ |(B D).lower i|) ∧
            ((B D).upper i ≠ 0 → a ≤ |(B D).upper i|)) ∧
        ∀ σ, (∑ D ∈ T, orthantFragmentCharge P (B D).finsetCells σ) =
          -orthantFragmentCharge P C.finsetCells σ := by
  classical
  obtain ⟨cutoff, hshell⟩ := hP.exists_guardedCompactShell M hMpos hM j
  let g : ℤ := (cutoff : ℤ) + 1
  let depth := a * (g + (M : ℤ))
  let collar := a * ((cutoff : ℤ) + 2 * (M : ℤ))
  let cap := 2 * cutoff + 3 * M + 2
  have hM' : (0 : ℤ) < M := by exact_mod_cast hMpos
  have hg : 0 < g := by dsimp only [g]; positivity
  have hd : a ≤ depth := by
    have h : (1 : ℤ) ≤ g + (M : ℤ) := by omega
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h ha.le
  have hCol : 0 < collar := by dsimp only [collar]; positivity
  refine ⟨depth, (latticeCube 4 cap).card, collar, hd, hCol, ?_⟩
  intro C R hj hFat hDiv
  have hmesh (i : Fin 4) :=
    exists_guardedIntervalMesh M hMpos a g (C.lower i) (C.upper i) ha hg haM (hFat i).1
      (fun hlo hhi => (hFat i).2.1 ⟨hlo, hhi⟩)
  let ψ (i : Fin 4) := Classical.choice (hmesh i)
  let C₀ : HalfOpenLatticeBox 4 := ⟨fun i => (ψ i).lo, fun i => (ψ i).hi⟩
  let φ (i : Fin 4) := (ψ i).f
  have hCC : stretchedLatticeBox φ C₀ = C := by
    apply HalfOpenLatticeBox.ext
    · exact funext (fun i => (ψ i).left_eq)
    · exact funext (fun i => (ψ i).right_eq)
  have hCross (i : Fin 4) : C.CrossesZero i ↔ C₀.CrossesZero i := by
    constructor
    · intro hi
      have h := (ψ i).crosses hi.1 hi.2
      exact ⟨h.1, h.2.1⟩
    · intro hi
      constructor
      · by_contra! h
        exact (ne_of_lt hi.1) ((ψ i).positive h).1
      · by_contra! h
        exact (ne_of_gt hi.2) ((ψ i).negative h).1
  have hDiv₀ (i : Fin 4) : (R.val i : ℤ) ∣ C₀.upper i - C₀.lower i := by
    have hm : (R.val i : ℤ) ∣ (M : ℤ) := by exact_mod_cast hM R.val R.property i
    have hh := dvd_sub (hDiv i) (hm.trans (ψ i).residues.dvd)
    change (R.val i : ℤ) ∣ C.upper i - C.lower i - (C.upper i - C.lower i - ((ψ i).hi - (ψ i).lo)) at hh
    convert hh using 1
    change (ψ i).hi - (ψ i).lo = _
    ring
  obtain ⟨W₀, hNest₀, hGuard₀, hJlo, hJhi, hCollar₀, hPhase₀, hTile, _⟩ :=
    hshell C₀ R (fun i => (ψ i).ordered.le) (by
      have hw := (ψ j).width
      change (cutoff : ℤ) ≤ (ψ j).hi - (ψ j).lo
      dsimp only [g] at hw
      omega) (fun h => hj ((hCross j).mpr h)) hDiv₀
  let W := stretchedLatticeBox φ W₀
  have hWlo (i : Fin 4) : (0 : ℤ) ≤ C.lower i → 0 ≤ W₀.lower i := fun h =>
    (hGuard₀ i).1 (by rw [show C₀.lower i = (ψ i).lo from rfl, ((ψ i).positive h).1])
  have hWhi (i : Fin 4) : C.upper i ≤ 0 → W₀.upper i ≤ 0 := fun h =>
    (hGuard₀ i).2 (by rw [show C₀.upper i = (ψ i).hi from rfl, ((ψ i).negative h).1])
  have hGuard : C.GuardsMissedCuts W := by
    intro i
    constructor
    · intro h
      have hm := (ψ i).mono.monotone (hWlo i h)
      rw [((ψ i).positive h).2] at hm
      exact h.trans hm
    · intro h
      have hm := (ψ i).mono.monotone (hWhi i h)
      rw [((ψ i).negative h).2] at hm
      exact hm.trans h
  have hActualNest : C.IsNestedIn W := by
    rw [← hCC]
    intro i
    exact ⟨(ψ i).mono.monotone (hNest₀ i).1, (ψ i).mono.monotone (hNest₀ i).2.1,
      (ψ i).mono.monotone (hNest₀ i).2.2⟩
  have hActualCollar (i : Fin 4) : C.lower i - W.lower i < collar ∧ W.upper i - C.upper i < collar := by
    have hl := (ψ i).left_collar (W₀.lower i) (hNest₀ i).1 (fun h => by
      rw [((ψ i).positive h).1]
      exact hWlo i h)
    have hu := (ψ i).right_collar (W₀.upper i) (hNest₀ i).2.2 (fun h => by
      rw [((ψ i).negative h).1]
      exact hWhi i h)
    have hh := hCollar₀ i
    change C.lower i - (ψ i).f (W₀.lower i) < collar ∧ (ψ i).f (W₀.upper i) - C.upper i < collar
    rw [hl, hu]
    exact ⟨mul_lt_mul_of_pos_left hh.1 ha, mul_lt_mul_of_pos_left hh.2 ha⟩
  have hCube : W₀.finsetCells ⊆ latticeCube 4 cap := by
    intro u hu
    apply (mem_latticeCube u).mpr
    intro i
    have hh := (W₀.mem_finsetCells_iff _).mp hu i
    have hb := (ψ i).bounded
    have hc := hCollar₀ i
    change (ψ i).lo - W₀.lower i < (cutoff : ℤ) + 2 * (M : ℤ) ∧
      W₀.upper i - (ψ i).hi < (cutoff : ℤ) + 2 * (M : ℤ) at hc
    rw [abs_le]
    dsimp only [cap, g] at hb ⊢
    constructor <;> omega
  have hMeshFat (i : Fin 4) (k : ℤ) (hkL : W₀.lower i ≤ k) (hkU : k ≤ W₀.upper i)
      (hk : φ i k ≠ 0) : a ≤ |φ i k| := by
    have hp : a ≤ (ψ i).f 1 - (ψ i).f 0 := by simpa using (ψ i).increment 0
    have hn : a ≤ (ψ i).f 0 - (ψ i).f (-1) := by
      simpa using (ψ i).increment (-1)
    by_cases hcl : 0 ≤ C.lower i
    · have h0 := ((ψ i).positive hcl).2
      apply positive_mesh_endpoint_fat (ψ i).mono hp ((hWlo i hcl).trans hkL)
        (h0.symm ▸ hcl) _ hk
      rw [h0]
      simpa only [abs_of_nonneg hcl] using (hFat i).2.2.1
    · by_cases hcu : C.upper i ≤ 0
      · have h0 := ((ψ i).negative hcu).2
        apply negative_mesh_endpoint_fat (ψ i).mono hn (hkU.trans (hWhi i hcu))
          (h0.symm ▸ hcu) _ hk
        rw [h0]
        simpa only [abs_of_nonpos hcu] using (hFat i).2.2.2
      · have h0 : φ i 0 = 0 := ((ψ i).crosses (lt_of_not_ge hcl) (lt_of_not_ge hcu)).2.2
        rcases le_total 0 k with h | h
        · exact positive_mesh_endpoint_fat (ψ i).mono hp h (by rw [h0]) (by simp [h0]) hk
        · exact negative_mesh_endpoint_fat (ψ i).mono hn h (by rw [h0]) (by simp [h0]) hk
  have hCross' (i : Fin 4) : (stretchedLatticeBox φ C₀).CrossesZero i ↔ C₀.CrossesZero i := by
    rw [hCC]
    exact hCross i
  have hGuard' : (stretchedLatticeBox φ C₀).GuardsMissedCuts (stretchedLatticeBox φ W₀) := by
    rwa [hCC]
  obtain ⟨T, hTcard, hDisj, hCover, hBoxes, hInv⟩ :=
    stretchedGuardedShell_inverse hP M hM a C₀ W₀ hNest₀ j (fun h => hj ((hCross j).mpr h))
      hPhase₀ φ (fun i => (ψ i).admissible) (fun i => (ψ i).mono) (fun i => (ψ i).increment)
      hCross' (fun i h => by
        have h' := (hCross i).mpr h
        exact ((ψ i).crosses h'.1 h'.2).2.2) hGuard' hMeshFat hTile
  have hWJlo : W.lower j = C.lower j := (congrArg (φ j) hJlo).trans (ψ j).left_eq
  have hWJhi : W.upper j = C.upper j := (congrArg (φ j) hJhi).trans (ψ j).right_eq
  rw [hCC] at hCover hInv
  exact ⟨W, T, _, hActualNest, hGuard, hWJlo, hWJhi, hActualCollar,
    hTcard.trans (Finset.card_le_card hCube), hDisj, hCover, hBoxes, hInv⟩

/-- A fat original-grid rectangle in coordinates centred at a junction. -/
def IsFatCompactGrid {P : Finset (Box 4)} (a : ℤ) (R : ↥P) (B : HalfOpenLatticeBox 4) : Prop :=
  ∀ i, a ≤ B.upper i - B.lower i ∧ ((R.val i : ℤ) ∣ B.upper i - B.lower i) ∧
    (B.lower i ≠ 0 → a ≤ |B.lower i|) ∧ (B.upper i ≠ 0 → a ≤ |B.upper i|)

theorem IsFatCompactGrid.mono {P : Finset (Box 4)} {a b : ℤ}
    {R : ↥P} {B : HalfOpenLatticeBox 4} (h : IsFatCompactGrid b R B) (hab : a ≤ b) :
    IsFatCompactGrid a R B := by
  intro i
  obtain ⟨hw, hd, hlo, hup⟩ := h i
  exact ⟨hab.trans hw, hd, fun hh => hab.trans (hlo hh), fun hh => hab.trans (hup hh)⟩

theorem IsFatCompactGrid.exists_grid_tiling {P : Finset (Box 4)} {a : ℤ}
    {R : ↥P} {B : HalfOpenLatticeBox 4} (h : IsFatCompactGrid a R B) (ha : 0 ≤ a) :
    ∃ T : Finset (AnchoredBox P), (∀ D ∈ T, D.tile = R) ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
      T.biUnion AnchoredBox.finsetCells = B.finsetCells := by
  apply exists_multipleGridTiling B R
  · intro i
    exact sub_nonneg.mp (ha.trans (h i).1)
  · exact fun i => (h i).2.1

theorem IsFatCompactGrid.fat_orthant_interval {P : Finset (Box 4)} {a : ℤ}
    {R : ↥P} {B : HalfOpenLatticeBox 4} (h : IsFatCompactGrid a R B)
    (i : Fin 4) (side : Bool) :
    let lo := if side then max 0 (B.lower i) else B.lower i
    let hi := if side then B.upper i else min 0 (B.upper i)
    lo < hi → a ≤ hi - lo := by
  dsimp only
  obtain ⟨hfull, _, hLower, hUpper⟩ := h i
  cases side
  · simp only [Bool.false_eq_true, if_false]
    by_cases hU : B.upper i ≤ 0
    · rw [min_eq_right hU]
      exact fun _ => hfull
    · rw [min_eq_left (le_of_lt (lt_of_not_ge hU))]
      intro hL
      simpa only [zero_sub, abs_of_neg hL] using hLower (ne_of_lt hL)
  · simp only [if_true]
    by_cases hL : 0 ≤ B.lower i
    · rw [max_eq_right hL]
      exact fun _ => hfull
    · rw [max_eq_left (le_of_lt (lt_of_not_ge hL))]
      intro hU
      simpa only [sub_zero, abs_of_pos hU] using hUpper (ne_of_gt hU)

theorem HalfOpenLatticeBox.crossesZeroCount_le_three {B : HalfOpenLatticeBox 4}
    (h : ∃ j, ¬ B.CrossesZero j) : (Finset.univ.filter B.CrossesZero).card ≤ 3 := by
  obtain ⟨j, hj⟩ := h
  have hsub : Finset.univ.filter B.CrossesZero ⊆ Finset.univ.erase j := by
    intro i hi
    obtain ⟨hi, hc⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_erase.mpr ⟨fun he => hj (he ▸ hc), hi⟩
  exact (Finset.card_le_card hsub).trans (by simp [Finset.card_erase_of_mem])

/-- Either sign of a full-cut compact packet has an exact representation
by a bounded positive list of fat carriers with at most three cuts.
The index retains multiplicity when inverse shells of different pieces overlap. -/
theorem exists_signedFullCutCompactReduction {P : Finset (Box 4)}
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (M : ℕ) (hMpos : 0 < M) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (a : ℤ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) a 1) :
    ∃ (depth : ℤ) (bound : ℕ) (collar : ℤ), 0 < depth ∧ 0 < collar ∧
      ∀ (C : HalfOpenLatticeBox 4) (R : ↥P) (positive : Bool),
      (∀ i, depth ≤ -C.lower i ∧ depth ≤ C.upper i) →
      (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      ∃ (I : Type) (S : Finset I) (B : I → HalfOpenLatticeBox 4) (tile : I → ↥P),
        S.card ≤ bound ∧
        (∀ D ∈ S, IsFatCompactGrid a (tile D) (B D) ∧ (∃ j, ¬ (B D).CrossesZero j) ∧
          ∀ i, C.lower i - collar < (B D).lower i ∧ (B D).upper i < C.upper i + collar) ∧
        ∀ σ, (∑ D ∈ S, orthantFragmentCharge P (B D).finsetCells σ) =
          if positive then orthantFragmentCharge P C.finsetCells σ
          else -orthantFragmentCharge P C.finsetCells σ := by
  classical
  have localInverse (j : Fin 4) := hP.exists_bounded_guardedCompactInverse M hMpos hM j a ha haM
  choose depth secondBound secondCollar hDepth hSecondCollar secondInverse using localInverse
  let maximumDepth := ∑ j : Fin 4, depth j
  let totalBound := ∑ j : Fin 4, secondBound j
  let totalCollar := ∑ j : Fin 4, secondCollar j
  have hDep (j : Fin 4) : depth j ≤ maximumDepth :=
    Finset.single_le_sum (fun k _ => ha.le.trans (hDepth k)) (Finset.mem_univ j)
  have hBd (j : Fin 4) : secondBound j ≤ totalBound :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hCol (j : Fin 4) : secondCollar j ≤ totalCollar :=
    Finset.single_le_sum (fun k _ => (hSecondCollar k).le) (Finset.mem_univ j)
  let b := roundUpMultiple M maximumDepth + 1
  obtain ⟨hBdvd, hBge, _⟩ := roundUpMultiple_spec hMpos maximumDepth
  have hdb (j : Fin 4) : depth j ≤ b := by
    have h := hDep j
    change depth j ≤ roundUpMultiple M maximumDepth + 1
    omega
  have hab : a ≤ b := (hDepth 0).trans (hdb 0)
  have hb : 0 < b := ha.trans_le hab
  have hbM : Int.ModEq (M : ℤ) b 1 := by
    simpa only [zero_add] using (Int.modEq_zero_iff_dvd.mpr hBdvd).add (Int.ModEq.refl (1 : ℤ))
  obtain ⟨firstBound, firstCollar, firstInverse⟩ := hV.exists_bounded_fat_phaseAnnulus M hMpos hM b hb hbM
  let collar := |firstCollar| + totalCollar
  have hct : 0 < totalCollar := (hSecondCollar 0).trans_le (hCol 0)
  have hc : 0 < collar := by
    have h := abs_nonneg firstCollar
    change 0 < |firstCollar| + totalCollar
    omega
  have hMD : 0 < b * (1 + (M : ℤ)) := mul_pos hb (by positivity)
  refine ⟨b * (1 + (M : ℤ)), firstBound * max 1 totalBound, collar, hMD, hc, ?_⟩
  intro C R positive hInput hDiv
  obtain ⟨W, T, B, _, hWC, hTCount, _, hCover, hPieces, hCharge⟩ := firstInverse C R hInput hDiv
  have hMiss (D : AnchoredBox P) (hD : D ∈ T) : ∃ j, ¬ (B D).CrossesZero j := by
    by_contra! hh
    exact (hPieces D hD).2 (fun i => ⟨(hh i).1.le, (hh i).2⟩)
  have hNest (D : AnchoredBox P) (hD : D ∈ T) : (B D).IsNestedIn W := by
    apply nested_of_cells_subset_pos
    · intro i
      have h := (hPieces D hD).1 i
      omega
    · intro u hu
      have he : u ∈ T.biUnion (fun A => (B A).finsetCells) :=
        Finset.mem_biUnion.mpr ⟨D, hD, hu⟩
      rw [hCover] at he
      exact (Finset.mem_sdiff.mp he).1
  have hFirst : firstCollar ≤ |firstCollar| := le_abs_self _
  cases positive
  · refine ⟨AnchoredBox P, T, B, AnchoredBox.tile, ?_, ?_, ?_⟩
    · exact hTCount.trans (by simpa using Nat.mul_le_mul_left firstBound (le_max_left 1 totalBound))
    · intro D hD
      refine ⟨IsFatCompactGrid.mono (hPieces D hD).1 hab, hMiss D hD, ?_⟩
      intro i
      have hn := hNest D hD i
      have hs := hWC i
      change C.lower i - (|firstCollar| + totalCollar) < (B D).lower i ∧
        (B D).upper i < C.upper i + (|firstCollar| + totalCollar)
      omega
    · simpa using hCharge
  · have hMiss' (D : ↥T) := hMiss D.val D.property
    choose j hj using hMiss'
    have hSecond (D : ↥T) := secondInverse (j D) (B D.val) D.val.tile (hj D)
      (by
        intro i
        obtain ⟨hw, _, hlo, hhi⟩ := (hPieces D.val D.property).1 i
        have hda := hdb (j D)
        refine ⟨hda.trans hw, ?_, fun h => hab.trans (hlo h), fun h => hab.trans (hhi h)⟩
        intro hi
        have hneg := hi.1
        have hpos := hi.2
        exact ⟨hda.trans (by simpa only [abs_of_neg hneg] using hlo (ne_of_lt hneg)),
          hda.trans (by simpa only [abs_of_pos hpos] using hhi (ne_of_gt hpos))⟩)
      (fun i => ((hPieces D.val D.property).1 i).2.1)
    choose X U F hBX hGuard hJlo hJhi hFCol hUCount hFDisj hFCover hFat hInv using hSecond
    let S := T.attach.sigma U
    let newBox (D : Σ _ : ↥T, AnchoredBox P) := F D.1 D.2
    let newTile (D : Σ _ : ↥T, AnchoredBox P) := D.2.tile
    refine ⟨(Σ _ : ↥T, AnchoredBox P), S, newBox, newTile, ?_, ?_, ?_⟩
    · dsimp only [S]
      rw [Finset.card_sigma]
      calc
        (∑ D ∈ T.attach, (U D).card) ≤ ∑ _D ∈ T.attach, totalBound :=
          Finset.sum_le_sum (fun D _ => (hUCount D).trans (hBd (j D)))
        _ = T.card * totalBound := by simp
        _ ≤ firstBound * max 1 totalBound :=
          Nat.mul_le_mul hTCount (le_max_right 1 totalBound)
    · intro D hD
      have hMem : D.2 ∈ U D.1 := (Finset.mem_sigma.mp hD).2
      obtain ⟨hNest', hMiss', hfat⟩ := hFat D.1 D.2 hMem
      refine ⟨hfat, ⟨j D.1, hMiss'⟩, ?_⟩
      intro i
      have ha := hWC i
      have h1 := hNest D.1.val D.1.property i
      have hb := hFCol D.1 i
      have h2 := hNest' i
      have h3 := hCol (j D.1)
      change C.lower i - (|firstCollar| + totalCollar) < (F D.1 D.2).lower i ∧
        (F D.1 D.2).upper i < C.upper i + (|firstCollar| + totalCollar)
      omega
    · intro σ
      change (∑ D ∈ T.attach.sigma U, orthantFragmentCharge P (F D.1 D.2).finsetCells σ) =
        orthantFragmentCharge P C.finsetCells σ
      rw [Finset.sum_sigma]
      simp_rw [hInv]
      have hAttach := Finset.sum_attach T
        (fun A => orthantFragmentCharge P (B A).finsetCells σ)
      rw [Finset.sum_neg_distrib, hAttach, hCharge, neg_neg]

/-- On a work box within the one-level-per-coordinate chart, the literal
assigned coarse fragment is exactly the indicated complete orthant. -/
theorem orthantChargeAt_eq_inter_of_chart {d : ℕ} (P : Finset (Box d)) (g : Site d)
    (work owner : HalfOpenLatticeBox d) (U : Finset (Site d)) (hU : U ⊆ work.finsetCells)
    (σ : Fin d → Bool)
    (hChart : ∀ i, if σ i then owner.lower i = g i ∧ work.upper i ≤ owner.upper i
      else owner.upper i = g i ∧ owner.lower i ≤ work.lower i) :
    orthantChargeAt P g U σ = finiteRegionCharge P (U ∩ owner.finsetCells) := by
  classical
  unfold orthantChargeAt
  apply congrArg (finiteRegionCharge P)
  ext u
  simp only [Finset.mem_filter, Finset.mem_inter]
  apply and_congr_right
  intro hu
  have hw := (work.mem_finsetCells_iff _).mp (hU hu)
  rw [owner.mem_finsetCells_iff]
  change (∀ i, if σ i then 0 ≤ u i - g i else u i - g i < 0) ↔ _
  constructor <;> intro h i
  all_goals
    have hc := hChart i
    have hh := h i
    have hw' := hw i
    cases hs : σ i <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hc hh ⊢ <;> omega

/-- Move the signed packet back to the actual junction and evaluate each
charge on its literal owner region. The work box supplies the chart fit. -/
theorem signedCompactReduction_ownerCharge {d : ℕ} {P : Finset (Box d)} {I : Type}
    (g : Site d) (work owner C : HalfOpenLatticeBox d) (T : Finset I)
    (B : I → HalfOpenLatticeBox d) (positive : Bool) (σ : Fin d → Bool)
    (hChart : ∀ i, if σ i then owner.lower i = g i ∧ work.upper i ≤ owner.upper i
      else owner.upper i = g i ∧ owner.lower i ≤ work.lower i)
    (hC : (C.translate g).IsNestedIn work)
    (hB : ∀ D ∈ T, ((B D).translate g).IsNestedIn work)
    (hCharge : (∑ D ∈ T, orthantFragmentCharge P (B D).finsetCells σ) =
      if positive then orthantFragmentCharge P C.finsetCells σ
      else -orthantFragmentCharge P C.finsetCells σ) :
    (∑ D ∈ T, finiteRegionCharge P (((B D).translate g).finsetCells ∩ owner.finsetCells)) =
      if positive then finiteRegionCharge P ((C.translate g).finsetCells ∩ owner.finsetCells)
      else -finiteRegionCharge P ((C.translate g).finsetCells ∩ owner.finsetCells) := by
  have hCeq := orthantChargeAt_eq_inter_of_chart P g work owner _ hC.finsetCells_subset σ hChart
  rw [← hCeq, orthantChargeAt_translate_box]
  trans ∑ D ∈ T, orthantChargeAt P g ((B D).translate g).finsetCells σ
  · exact Finset.sum_congr rfl (fun D hD =>
      (orthantChargeAt_eq_inter_of_chart P g work owner _ (hB D hD).finsetCells_subset σ hChart).symm)
  · simp_rw [orthantChargeAt_translate_box]
    rw [← Finset.mul_sum, hCharge]
    cases positive
    · exact mul_neg _ _
    · rfl

/-- The common physical work box enclosing all carriers of one compact packet. -/
def compactPacketWorkBox {d : ℕ} (C : HalfOpenLatticeBox d) (collar : ℤ) :
    HalfOpenLatticeBox d :=
  ⟨fun i => C.lower i - collar, fun i => C.upper i + collar⟩

/-- The signed reduction in the actual chart, with the literal junction and
literal intersections against assigned owner cells. -/
theorem exists_signedFullCutCompactReductionAt {P : Finset (Box 4)}
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (M : ℕ) (hMpos : 0 < M) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (a : ℤ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) a 1) :
    ∃ (depth : ℤ) (bound : ℕ) (collar : ℤ), 0 < depth ∧ 0 < collar ∧
      ∀ (C : HalfOpenLatticeBox 4) (R : ↥P) (g : Site 4) (positive : Bool),
      (∀ i, depth ≤ g i - C.lower i ∧ depth ≤ C.upper i - g i) →
      (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      let work := compactPacketWorkBox C collar
      ∃ (I : Type) (S : Finset I) (B : I → HalfOpenLatticeBox 4) (tile : I → ↥P),
        S.card ≤ bound ∧
        (∀ D ∈ S, (B D).IsNestedIn work ∧ IsFatCompactGrid a (tile D) ((B D).translate (-g)) ∧
          (∃ j, ¬ ((B D).translate (-g)).CrossesZero j)) ∧
        ∀ (owner : HalfOpenLatticeBox 4) (σ : Fin 4 → Bool),
          (∀ i, if σ i then owner.lower i = g i ∧ work.upper i ≤ owner.upper i
            else owner.upper i = g i ∧ owner.lower i ≤ work.lower i) →
          (∑ D ∈ S, finiteRegionCharge P ((B D).finsetCells ∩ owner.finsetCells)) =
            if positive then finiteRegionCharge P (C.finsetCells ∩ owner.finsetCells)
            else -finiteRegionCharge P (C.finsetCells ∩ owner.finsetCells) := by
  obtain ⟨depth, bound, collar, hdepth, hcollar, hReduce⟩ :=
    exists_signedFullCutCompactReduction hV hP M hMpos hM a ha haM
  refine ⟨depth, bound, collar, hdepth, hcollar, ?_⟩
  intro C R g positive hFat hDiv
  dsimp only
  let C₀ := C.translate (-g)
  let work := compactPacketWorkBox C collar
  have hC₀ (i : Fin 4) : depth ≤ -C₀.lower i ∧ depth ≤ C₀.upper i := by
    have h := hFat i
    simp only [C₀, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
    omega
  have hC₀div (i : Fin 4) : (R.val i : ℤ) ∣ C₀.upper i - C₀.lower i := by
    have he : C₀.upper i - C₀.lower i = C.upper i - C.lower i := by
      simp only [C₀, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
      ring
    rw [he]
    exact hDiv i
  obtain ⟨I, S, B, tile, hCount, hBoxes, hCharge⟩ := hReduce C₀ R positive hC₀ hC₀div
  have hCancel (D : HalfOpenLatticeBox 4) (z : Site 4) :
      (D.translate z).translate (-z) = D := by
    apply HalfOpenLatticeBox.ext <;> funext i <;>
      simp [HalfOpenLatticeBox.translate]
  have hCeq : C₀.translate g = C := by
    simpa only [C₀, neg_neg] using hCancel C (-g)
  let B' := fun D => (B D).translate g
  have hBwork (D : I) (hD : D ∈ S) : (B' D).IsNestedIn work := by
    intro i
    obtain ⟨hf, _, hb⟩ := hBoxes D hD
    have h := hb i
    have hw := (hf i).1
    simp only [B', C₀, compactPacketWorkBox, work, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply] at h ⊢
    omega
  have hCwork : C.IsNestedIn work := by
    intro i
    have h := hFat i
    change C.lower i - collar ≤ C.lower i ∧ C.lower i ≤ C.upper i ∧ C.upper i ≤ C.upper i + collar
    omega
  refine ⟨I, S, B', tile, hCount, ?_, ?_⟩
  · intro D hD
    have h := hBoxes D hD
    exact ⟨hBwork D hD, by simpa only [B', hCancel] using h.1,
      by simpa only [B', hCancel] using h.2.1⟩
  · intro owner σ hchart
    have h := signedCompactReduction_ownerCharge g work owner C₀ S B positive σ hchart
      (hCeq.symm ▸ hCwork) hBwork (hCharge σ)
    rwa [hCeq] at h

end ContinuousRectangleTilings
