import Theorems.RectangleTilingsProtectedStreamWidths

/-! Prescribed residue-correct outlet neighborhoods for protected primitive families. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

namespace ContinuousRectangleTilings

/-- Protected output windows can start from prescribed residue-correct
baselines. This lets a collar direct its port into the extension away
from the physical footprint before the common family is separated. -/
theorem TwoAxisCondition.exists_protectedPrimitiveExports_at_baselines_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (floor : ℕ) (G : ℤ) (hG : 0 ≤ G) :
    ∃ C : ℕ, ∃ radius : ℤ, 0 < C ∧ floor ≤ C ∧ 0 < radius ∧
    ∀ {ι : Type} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
      (normal : ι → Fin 3) (baseline : ι → Site 3) (movie : Fin 4) (start : ι → ℤ) (height : ι → ℕ),
    ((I : Set ι).PairwiseDisjoint fun p => (B p).cells) →
    (∀ p ∈ I, ∀ j ≠ normal p, (B p).lower j + radius ≤ baseline p j ∧
      baseline p j + radius < (B p).upper j ∧ (M : ℤ) ∣ baseline p j - (B p).lower j) →
    (∀ p ∈ I, (B p).lower (normal p) < (B p).upper (normal p)) →
    (∀ p ∈ I, (M : ℤ) ∣ (B p).upper (normal p) - (B p).lower (normal p)) →
    (∀ p ∈ I, 2 * C + (M : ℕ) ≤ height p) →
    ∃ Q : ι → HalfOpenLatticeBox 4,
      (∀ p ∈ I,
        let axis := movie.succAbove (normal p)
        let full := extrudedRegion movie (start p) (height p) (B p).finsetCells
        (Q p).lower axis = (B p).lower (normal p) ∧
        (Q p).upper axis = (B p).upper (normal p) ∧
        (Q p).upper movie = start p + (height p : ℤ) ∧
        (∀ j ≠ axis, (C : ℤ) ≤ (Q p).upper j - (Q p).lower j ∧
          (Q p).upper j - (Q p).lower j < (C : ℤ) + (M : ℤ)) ∧
        (Q p).finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ (Q p).finsetCells) ∧
        finiteRegionCharge P (Q p).finsetCells = finiteRegionCharge P full ∧
        (∀ j ≠ normal p, baseline p j ≤ (Q p).lower (movie.succAbove j) ∧
          (Q p).upper (movie.succAbove j) ≤ baseline p j + radius)) ∧
      ((I : Set ι).Pairwise fun p q => (projectedLatticeBox (Q p) movie).SeparatedBy
        (projectedLatticeBox (Q q) movie) G) ∧
      (∀ p ∈ I, ∀ j ≠ normal p,
        (B p).lower j + G ≤ (Q p).lower (movie.succAbove j) ∧
        (Q p).upper (movie.succAbove j) + G ≤ (B p).upper j) := by
  classical
  obtain ⟨C, hC, hFloor, build⟩ := hP.exists_primitiveExport_insideChosenWindow_four_withFloor M hM floor
  let guard := max G (C : ℤ)
  let size := (C : ℤ) + (M : ℤ)
  have hM' : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  have hC0 : (0 : ℤ) ≤ C := Int.natCast_nonneg _
  have hSize : 0 ≤ size := by dsimp [size]; omega
  have hGuard : 0 ≤ guard := hG.trans (le_max_left _ _)
  obtain ⟨step, _, _, hStep, hStepWide, _, _, _⟩ :=
    exists_fixed_sourceWindowPalette_parameters (M : ℤ) guard size (C : ℤ) hM' hGuard hSize hC0
  let R := ((2 * guard.toNat : ℕ) : ℤ) * step + size + guard + 2 * (M : ℤ) + 1
  have hR : ((2 * guard.toNat : ℕ) : ℤ) * step + size + guard + 2 * (M : ℤ) ≤ R := by
    dsimp only [R]
    omega
  have hStepPos : 0 < step := by omega
  have hShift : (0 : ℤ) ≤ ((2 * guard.toNat : ℕ) : ℤ) * step :=
    mul_nonneg (Int.natCast_nonneg _) hStepPos.le
  have hRpos : 0 < R := by dsimp only [R]; omega
  refine ⟨C, R, hC, hFloor, hRpos, ?_⟩
  intro ι I B normal baseline movie start height hDis hBase hNormalPos hPeriod hTime
  let axis (p : ι) : Fin 3 := if normal p = 0 then 1 else 0
  let W₀ (p : ι) : HalfOpenLatticeBox 3 :=
    ⟨fun j => if j = normal p then (B p).lower j else baseline p j,
      fun j => if j = normal p then (B p).upper j else baseline p j + size⟩
  have hAxis (p : ι) (_ : p ∈ I) : axis p ≠ normal p := by
    by_cases h : normal p = 0
    · simp [axis, h]
    · intro he
      exact h (by simpa [axis, h] using he.symm)
  have hBaseline (p : ι) (hp : p ∈ I) (j : Fin 3) (hj : j ≠ normal p) :
      (B p).lower j + R ≤ baseline p j ∧ baseline p j + R < (B p).upper j :=
    ⟨(hBase p hp j hj).1, (hBase p hp j hj).2.1⟩
  have hNormal (p : ι) (_ : p ∈ I) :
      (B p).lower (normal p) ≤ (W₀ p).lower (normal p) ∧
        (W₀ p).upper (normal p) ≤ (B p).upper (normal p) := by simp [W₀]
  have hEnvelope (p : ι) (_ : p ∈ I) (j : Fin 3) (hj : j ≠ normal p) :
      baseline p j - (M : ℤ) ≤ (W₀ p).lower j ∧ (W₀ p).upper j ≤ baseline p j + size + (M : ℤ) ∧
        (W₀ p).upper j - (W₀ p).lower j ≤ size := by
    simp only [W₀, if_neg hj]
    exact ⟨by omega, by omega, by omega⟩
  obtain ⟨choice, hProtected, hClear⟩ := exists_protected_sourceWindowPaletteOfClearance I B W₀ normal axis baseline
    guard R step size (M : ℤ) hGuard hSize hM'.le hStepWide hR hDis hNormalPos hBaseline
    hAxis hNormal hEnvelope
  let W (p : ι) := sourceWindowCandidateN (W₀ p) (axis p) step (choice p)
  have hEnds (p : ι) (hp : p ∈ I) :
      (W p).lower (normal p) = (B p).lower (normal p) ∧
        (W p).upper (normal p) = (B p).upper (normal p) := by
    simpa only [W, W₀, if_true] using sourceWindowCandidateN_normal_eq (W₀ p) (axis p) (normal p)
      (hAxis p hp) step (choice p)
  have hW (p : ι) (hp : p ∈ I) (j : Fin 3) (hj : j ≠ normal p) :
      (C : ℤ) ≤ (W p).lower j - (B p).lower j ∧
      (M : ℤ) ∣ (W p).lower j - (B p).lower j := by
    have hP := hProtected p hp j
    change (B p).lower j + (if j = normal p then 0 else guard) ≤ (W p).lower j ∧ _ at hP
    rw [if_neg hj] at hP
    have hG : (C : ℤ) ≤ guard := le_max_right _ _
    refine ⟨by omega, ?_⟩
    have c₀ : (W₀ p).lower j ≡ (B p).lower j [ZMOD (M : ℤ)] := by
      change (if j = normal p then _ else baseline p j) ≡ _ [ZMOD (M : ℤ)]
      rw [if_neg hj]
      exact (Int.modEq_iff_dvd.mpr (hBase p hp j hj).2.2).symm
    have eqP := (sourceWindowCandidateN_endpoint_modEq (W₀ p) (axis p) step (M : ℤ) hStep (choice p) j).1
    exact Int.modEq_iff_dvd.mp (eqP.trans c₀).symm
  have winWidth (p : ι) (j : Fin 3) (h : j ≠ normal p) :
      (W p).upper j - (W p).lower j = size := by
    have h₁ : (W₀ p).upper j = baseline p j + size := if_neg h
    have h₂ : (W₀ p).lower j = baseline p j := if_neg h
    simp only [W, sourceWindowCandidateN, HalfOpenLatticeBox.translate, Pi.add_apply, h₁, h₂]
    change _ + (baseline p j + size) - (_ + baseline p j) = size
    ring
  have tailGap (p : ι) (hp : p ∈ I) (j : Fin 3) (hj : j ≠ normal p) :
      (W p).lower j - (B p).lower j + 2 * (C : ℤ) + (M : ℤ) ≤ (B p).upper j - (B p).lower j := by
    have h := hProtected p hp j
    change _ ∧ (W p).upper j + (if j = normal p then 0 else guard) ≤ (B p).upper j at h
    rw [if_neg hj] at h
    have hw := winWidth p j hj
    have hc : (C : ℤ) ≤ guard := le_max_right _ _
    dsimp only [size] at hw
    omega
  have every (p : ι) (hp : p ∈ I) := build (B p) (W p) (normal p) movie (start p) (height p)
    (hNormalPos p hp) (hPeriod p hp) (hTime p hp)
    (hEnds p hp).1 (hEnds p hp).2
    (fun j hj => ⟨(hW p hp j hj).1, (hW p hp j hj).2, tailGap p hp j hj, (winWidth p j hj).ge⟩)
  choose localPort hLocal using every
  let Q (p : ι) : HalfOpenLatticeBox 4 := if hp : p ∈ I then localPort p hp else ⟨0, 0⟩
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro p hp
    have hRead : Q p = localPort p hp := dif_pos hp
    rw [hRead]
    have h := (hLocal p hp).2
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, ?_⟩
    intro j hj
    have hInside := (hLocal p hp).1 j
    let shift := (Pi.single (axis p) (((choice p).val : ℤ) * step) : Site 3) j
    have hCmax : ((choice p).val : ℤ) ≤ ((2 * guard.toNat : ℕ) : ℤ) := by
      have h := (choice p).isLt
      exact Int.ofNat_le.mpr (by omega)
    have hShiftRange : 0 ≤ shift ∧ shift ≤ ((2 * guard.toNat : ℕ) : ℤ) * step := by
      by_cases h : j = axis p
      · change 0 ≤ (Pi.single (axis p) (((choice p).val : ℤ) * step) : Site 3) j ∧
          (Pi.single (axis p) (((choice p).val : ℤ) * step) : Site 3) j ≤ _
        rw [h, Pi.single_eq_same]
        exact ⟨mul_nonneg (Int.natCast_nonneg _) hStepPos.le,
          mul_le_mul_of_nonneg_right hCmax hStepPos.le⟩
      · simpa [shift, h] using hShift
    have hWlo : (W p).lower j = shift + baseline p j := by
      simp only [W, W₀, sourceWindowCandidateN, HalfOpenLatticeBox.translate, Pi.add_apply, if_neg hj, shift]
    have hWhi : (W p).upper j = shift + (baseline p j + size) := by
      simp only [W, W₀, sourceWindowCandidateN, HalfOpenLatticeBox.translate, Pi.add_apply, if_neg hj, shift]
    change (W p).lower j ≤ (localPort p hp).lower (movie.succAbove j) ∧
      (localPort p hp).lower (movie.succAbove j) ≤ (localPort p hp).upper (movie.succAbove j) ∧
      (localPort p hp).upper (movie.succAbove j) ≤ (W p).upper j at hInside
    rw [hWlo, hWhi] at hInside
    exact ⟨by omega, by omega⟩
  · intro p hp q hq hne
    have hpR : Q p = localPort p hp := dif_pos hp
    have hqR : Q q = localPort q hq := dif_pos hq
    have hP : (projectedLatticeBox (Q p) movie).IsNestedIn (W p) := by
      rw [hpR]
      exact (hLocal p hp).1
    have hQ : (projectedLatticeBox (Q q) movie).IsNestedIn (W q) := by
      rw [hqR]
      exact (hLocal q hq).1
    obtain ⟨j, hj⟩ := hClear p hp q hq hne
    change (W p).upper j + guard ≤ (W q).lower j ∨ (W q).upper j + guard ≤ (W p).lower j at hj
    have hG' : G ≤ guard := le_max_left _ _
    have hL₁ := hP j
    have hL₂ := hQ j
    exact ⟨j, hj.imp (fun h => by omega) (fun h => by omega)⟩
  · intro p hp j hj
    have hRead : Q p = localPort p hp := dif_pos hp
    rw [hRead]
    have hw := hProtected p hp j
    change (B p).lower j + (if j = normal p then 0 else guard) ≤ (W p).lower j ∧
      (W p).upper j + (if j = normal p then 0 else guard) ≤ (B p).upper j at hw
    rw [if_neg hj] at hw
    have hPort := (hLocal p hp).1 j
    change (W p).lower j ≤ (localPort p hp).lower (movie.succAbove j) ∧
      (localPort p hp).lower (movie.succAbove j) ≤ (localPort p hp).upper (movie.succAbove j) ∧
      (localPort p hp).upper (movie.succAbove j) ≤ (W p).upper j at hPort
    have hG' : G ≤ guard := le_max_left _ _
    exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings
