import Theorems.RectangleTilingsExactStretching
import Theorems.RectangleTilingsPositiveAnnulus

/-!
# Bounded fat carrier inverse at a fixed-tangent junction

Stretch the compressed annulus by an admissible mesh. The unchanged
tangent interval and the divisible normal faces allow each actual outer
orthant to be tiled again using the two-axis condition.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- A common phase in the normal directions makes the actual outer
orthants tileable when their tangent and one normal depth are large. -/
theorem TwoAxisCondition.exists_tangentPhase_fragmentCharge_zero_threshold
    {d : ℕ} {P : Finset (Box d)} (hP : TwoAxisCondition P) (j i₀ : Fin d)
    (hi₀ : i₀ ≠ j) (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) :
    ∃ cutoff : ℕ, ∀ (W : HalfOpenLatticeBox d),
      (cutoff : ℤ) ≤ W.upper j - W.lower j →
      (∀ i ≠ j, (cutoff : ℤ) ≤ -W.lower i ∧ (cutoff : ℤ) ≤ W.upper i) →
      (∀ i ≠ j, (M : ℤ) ∣ W.lower i ∧ (M : ℤ) ∣ W.upper i) →
      ∀ σ, tangentFragmentCharge P j W.finsetCells σ = 0 := by
  obtain ⟨cutoff, hfill⟩ := hP.exists_twoAxisBandTiling_threshold hi₀
  refine ⟨cutoff, fun W hwide hhalf hphase σ => ?_⟩
  let B := tangentOrthantBox W j σ
  have hBt : B.upper j - B.lower j = W.upper j - W.lower j := by
    simp [B, tangentOrthantBox]
  have hBn (i : Fin d) (hi : i ≠ j) :
      B.upper i - B.lower i = if σ ⟨i, hi⟩ then W.upper i else -W.lower i := by
    cases hσ : σ ⟨i, hi⟩ <;> simp [B, tangentOrthantBox, hi, hσ]
  have hBnWide (i : Fin d) (hi : i ≠ j) : (cutoff : ℤ) ≤ B.upper i - B.lower i := by
    rw [hBn i hi]
    split
    · exact (hhalf i hi).2
    · exact (hhalf i hi).1
  have hBtWide : (cutoff : ℤ) ≤ B.upper j - B.lower j := by rwa [hBt]
  have htile : FiniteRegionTiling P B.finsetCells := by
    apply hfill B (hBnWide i₀ hi₀) hBtWide
    · intro i
      apply sub_nonneg.mp
      by_cases hi : i = j
      · subst i
        exact (Int.natCast_nonneg _).trans hBtWide
      · exact (Int.natCast_nonneg _).trans (hBnWide i hi)
    · intro tile ht i _ hi
      rw [hBn i hi]
      have hd : (tile i : ℤ) ∣ (M : ℤ) := by exact_mod_cast hM tile ht i
      apply hd.trans
      split
      · exact (hphase i hi).2
      · exact dvd_neg.mpr (hphase i hi).1
  have hcenter (i : Fin d) (hi : i ≠ j) : W.lower i ≤ 0 ∧ 0 ≤ W.upper i := by
    have h := hhalf i hi
    have hnon := Int.natCast_nonneg cutoff
    constructor <;> omega
  have hz := htile.charge_eq_zero
  change finiteRegionCharge P (tangentOrthantBox W j σ).finsetCells = 0 at hz
  rwa [tangentOrthantBox_finsetCells W j hcenter σ] at hz

private theorem tangentFragmentCharge_sdiff' {d : ℕ} (P : Finset (Box d)) (j : Fin d)
    (U V : Finset (Site d)) (hVU : V ⊆ U) (σ : {i : Fin d // i ≠ j} → Bool) :
    tangentFragmentCharge P j (U \ V) σ = tangentFragmentCharge P j U σ -
      tangentFragmentCharge P j V σ := by
  let p := InTangentOrthant j σ
  have hfilter : (U \ V).filter p = U.filter p \ V.filter p := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hsub : V.filter p ⊆ U.filter p := by
    intro u hu
    obtain ⟨hu, hp⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hVU hu, hp⟩
  change finiteRegionCharge P ((U \ V).filter p) =
    finiteRegionCharge P (U.filter p) - finiteRegionCharge P (V.filter p)
  rw [hfilter, finiteRegionCharge_sdiff_of_subset P _ _ hsub]

private theorem stretched_nonzero_endpoint_large {φ : ℤ → ℤ} {a : ℤ}
    (hmono : StrictMono φ) (hw : ∀ t, a ≤ φ (t + 1) - φ t) (hzero : φ 0 = 0)
    (t : ℤ) (ht : φ t ≠ 0) : a ≤ |φ t| := by
  by_cases hn : t < 0
  · have hneg := hmono hn
    rw [hzero] at hneg
    rw [abs_of_neg hneg]
    have hs := hw (-1)
    rw [show (-1 : ℤ) + 1 = 0 by norm_num, hzero] at hs
    have hle := hmono.monotone (show t ≤ -1 by omega)
    omega
  · have hpos : 0 < t := by
      by_contra! h
      have he : t = 0 := by omega
      apply ht
      rw [he, hzero]
    have hpos' := hmono hpos
    rw [hzero] at hpos'
    rw [abs_of_pos hpos']
    have hs := hw 0
    rw [zero_add, hzero] at hs
    have hle := hmono.monotone (show 1 ≤ t by omega)
    omega

/-- Stretching preserves the positive shell partition and the cut reduction.
If each actual outer orthant has charge zero, the stretched carriers give
the exact fragment inverse of the actual inner carrier. -/
theorem stretchedTangentShell_fat_partition {d : ℕ} {P : Finset (Box d)}
    (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) (j : Fin d) (a : ℤ)
    (φ : Fin d → ℤ → ℤ) (hmod : ∀ i, AdmissibleChargeMesh M (φ i))
    (hmono : ∀ i, StrictMono (φ i)) (hw : ∀ i t, a ≤ φ i (t + 1) - φ i t)
    (hφzero : ∀ i ≠ j, φ i 0 = 0)
    (C W : HalfOpenLatticeBox d) (hnested : C.IsNestedIn W)
    (T : Finset (AnchoredBox P))
    (hdisj : (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells)
    (hcover : T.biUnion AnchoredBox.finsetCells = W.finsetCells \ C.finsetCells)
    (hmiss : ∀ D ∈ T, ¬ ∀ i ≠ j, D.anchor i ≤ 0 ∧
      0 < D.anchor i + ((D.tile.val i : ℕ) : ℤ))
    (hzero : ∀ σ, tangentFragmentCharge P j (stretchedLatticeBox φ W).finsetCells σ = 0) :
    let B := fun D : AnchoredBox P => stretchedLatticeBox φ D.latticeBounds
    (T : Set (AnchoredBox P)).PairwiseDisjoint (fun D => (B D).finsetCells) ∧
    T.biUnion (fun D => (B D).finsetCells) =
      (stretchedLatticeBox φ W).finsetCells \ (stretchedLatticeBox φ C).finsetCells ∧
    (∀ D ∈ T, (∀ i, a ≤ (B D).upper i - (B D).lower i ∧
        ((D.tile.val i : ℤ) ∣ (B D).upper i - (B D).lower i)) ∧
      (∀ i ≠ j, ((B D).lower i ≠ 0 → a ≤ |(B D).lower i|) ∧
        ((B D).upper i ≠ 0 → a ≤ |(B D).upper i|)) ∧
      ¬ ∀ i ≠ j, (B D).lower i ≤ 0 ∧ 0 < (B D).upper i) ∧
    ∀ σ, (∑ D ∈ T, tangentFragmentCharge P j (B D).finsetCells σ) =
      -tangentFragmentCharge P j (stretchedLatticeBox φ C).finsetCells σ := by
  classical
  dsimp only
  let B (D : AnchoredBox P) := stretchedLatticeBox φ D.latticeBounds
  obtain ⟨hdisj', hcover'⟩ := stretchedShell_carrier_partition φ hmono W C T hdisj hcover
  refine ⟨hdisj', hcover', ?_, ?_⟩
  · intro D hD
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hstep : D.latticeBounds.lower i + 1 ≤ D.latticeBounds.upper i := by
        change D.anchor i + 1 ≤ D.anchor i + (D.tile.val i : ℤ)
        have hp : (0 : ℤ) < (D.tile.val i : ℤ) := by exact_mod_cast (D.tile.val i).property
        omega
      refine ⟨?_, ?_⟩
      · have hle := (hmono i).monotone hstep
        have hu := hw i (D.latticeBounds.lower i)
        change a ≤ φ i (D.latticeBounds.upper i) - φ i (D.latticeBounds.lower i)
        omega
      · apply (hmod i).dvd_interval (D.tile.val i : ℤ) (D.latticeBounds.lower i)
          (D.latticeBounds.upper i)
        · exact_mod_cast hM _ D.tile.property i
        · change (D.tile.val i : ℤ) ∣ D.anchor i + (D.tile.val i : ℤ) - D.anchor i
          simp
    · intro i hi
      exact ⟨stretched_nonzero_endpoint_large (hmono i) (hw i) (hφzero i hi) _,
        stretched_nonzero_endpoint_large (hmono i) (hw i) (hφzero i hi) _⟩
    · intro hAll
      apply hmiss D hD
      intro i hi
      have h := hAll i hi
      change φ i (D.anchor i) ≤ 0 ∧ 0 < φ i (D.anchor i + (D.tile.val i : ℤ)) at h
      rw [← hφzero i hi] at h
      exact ⟨(hmono i).le_iff_le.mp h.1, (hmono i).lt_iff_lt.mp h.2⟩
  · intro σ
    have hnested' : (stretchedLatticeBox φ C).IsNestedIn (stretchedLatticeBox φ W) := fun i =>
      ⟨(hmono i).monotone (hnested i).1, (hmono i).monotone (hnested i).2.1,
        (hmono i).monotone (hnested i).2.2⟩
    rw [← tangentFragmentCharge_biUnion P j T (fun D => (B D).finsetCells) hdisj' σ, hcover',
      tangentFragmentCharge_sdiff' P j _ _ hnested'.finsetCells_subset, hzero, zero_sub]

private theorem tangentTileCount_le_region {d : ℕ} {P : Finset (Box d)}
    (T : Finset (AnchoredBox P)) (U : Finset (Site d))
    (hdisj : (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells)
    (hsub : ∀ A ∈ T, A.finsetCells ⊆ U) : T.card ≤ U.card := by
  have hmem (A : AnchoredBox P) : A.anchor ∈ A.finsetCells := by
    apply (A.mem_finsetCells_iff _).mpr
    apply (A.mem_cells_iff_bounds _).mpr
    intro i
    have hp : (0 : ℤ) < (A.tile.val i : ℕ) := by exact_mod_cast (A.tile.val i).property
    exact ⟨le_rfl, lt_add_of_pos_right _ hp⟩
  refine Finset.card_le_card_of_injOn AnchoredBox.anchor (fun A hA => hsub A hA (hmem A)) ?_
  intro A hA B hB hab
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj hA hB hne) (hmem A) (hab.symm ▸ hmem B)

/-- Sufficiently deep fixed-tangent carriers admit a bounded fat positive
inverse. The tangent may start anywhere on the lattice. The outer shell
preserves it exactly, and its fragment charges are computed on the actual
stretched boxes. -/
theorem TwoAxisCondition.exists_bounded_fat_tangentPhaseAnnulus {d : ℕ} {P : Finset (Box d)}
    (hP : TwoAxisCondition P) (j i₀ : Fin d) (hi₀ : i₀ ≠ j)
    (M : ℕ) (hM : 0 < M) (hMtile : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (a : ℤ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) a 1) :
    ∃ (depth : ℤ) (bound : ℕ) (collar : ℤ), 0 < depth ∧ 0 < collar ∧
      ∀ (C : HalfOpenLatticeBox d) (R : ↥P),
        depth ≤ C.upper j - C.lower j →
        (∀ i ≠ j, depth ≤ -C.lower i ∧ depth ≤ C.upper i) →
        (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
        ∃ (W : HalfOpenLatticeBox d) (T : Finset (AnchoredBox P)) (B : AnchoredBox P → HalfOpenLatticeBox d),
          C.IsNestedIn W ∧ W.lower j = C.lower j ∧ W.upper j = C.upper j ∧
          (∀ i ≠ j, C.lower i - W.lower i < collar ∧ W.upper i - C.upper i < collar) ∧
          T.card ≤ bound ∧
          (T : Set (AnchoredBox P)).PairwiseDisjoint (fun D => (B D).finsetCells) ∧
          T.biUnion (fun D => (B D).finsetCells) = W.finsetCells \ C.finsetCells ∧
          (∀ D ∈ T, (∀ i, a ≤ (B D).upper i - (B D).lower i ∧
              ((D.tile.val i : ℤ) ∣ (B D).upper i - (B D).lower i)) ∧
            (∀ i ≠ j, ((B D).lower i ≠ 0 → a ≤ |(B D).lower i|) ∧
              ((B D).upper i ≠ 0 → a ≤ |(B D).upper i|)) ∧
            ¬ ∀ i ≠ j, (B D).lower i ≤ 0 ∧ 0 < (B D).upper i) ∧
          (∀ σ, (∑ D ∈ T, tangentFragmentCharge P j (B D).finsetCells σ) =
            -tangentFragmentCharge P j C.finsetCells σ) := by
  classical
  obtain ⟨annCut, hannulus⟩ := hP.exists_positive_tangentPhaseAnnulus j i₀ hi₀ M hM
    (fun R => hMtile R.val R.property)
  obtain ⟨zeroCut, hzero⟩ := hP.exists_tangentPhase_fragmentCharge_zero_threshold j i₀ hi₀ M hMtile
  let g := max annCut zeroCut + 1
  let depth := a * ((g : ℤ) + (M : ℤ))
  let cap := g + annCut + 4 * M + 4
  let collar := a * ((annCut : ℤ) + 2 * (M : ℤ))
  have hg : (0 : ℤ) < g := by
    exact_mod_cast (show 0 < g by simp [g])
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hAnn : (annCut : ℤ) ≤ g := by
    exact_mod_cast (show annCut ≤ g from (le_max_left _ _).trans (Nat.le_add_right _ _))
  have hZero : (zeroCut : ℤ) ≤ g := by
    exact_mod_cast (show zeroCut ≤ g from (le_max_right _ _).trans (Nat.le_add_right _ _))
  have hdepth : 0 < depth := mul_pos ha (add_pos hg hM')
  have hcollarPos : 0 < collar := mul_pos ha (by
    have hn := Int.natCast_nonneg annCut
    omega)
  have hZeroDepth : (zeroCut : ℤ) ≤ depth := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ a by omega)
      (show (0 : ℤ) ≤ (g : ℤ) + M by omega)
    rw [one_mul] at h
    exact hZero.trans ((show (g : ℤ) ≤ (g : ℤ) + M by omega).trans h)
  refine ⟨depth, (latticeCube d cap).card, collar, hdepth, hcollarPos, ?_⟩
  intro C R hTang hNormal hdiv
  let L (i : Fin d) := if i = j then C.upper j - C.lower j else -C.lower i
  let U (i : Fin d) := if i = j then C.upper j - C.lower j else C.upper i
  have hL (i : Fin d) : depth ≤ L i := by
    by_cases hi : i = j
    · simp [L, hi, hTang]
    · simpa [L, hi] using (hNormal i hi).1
  have hU (i : Fin d) : depth ≤ U i := by
    by_cases hi : i = j
    · simp [U, hi, hTang]
    · simpa [U, hi] using (hNormal i hi).2
  have hmesh (i : Fin d) :=
    exists_bounded_representative_mesh M hM a g (L i) (U i) ha hg haM (hL i) (hU i)
  choose l r hl hlM hr hrM hlres hrres hψ using hmesh
  choose ψ hψmod hψmono hψw hψ0 hψl hψr hψleft hψright using hψ
  let φ (i : Fin d) (t : ℤ) := ψ i t + if i = j then C.lower j else 0
  have hφnormal (i : Fin d) (hi : i ≠ j) (t : ℤ) : φ i t = ψ i t := by
    simp [φ, hi]
  have hφzero (i : Fin d) (hi : i ≠ j) : φ i 0 = 0 := by
    rw [hφnormal i hi, hψ0]
  have hφmod (i : Fin d) : AdmissibleChargeMesh M (φ i) := by
    intro t
    have he : φ i (t + 1) - φ i t = ψ i (t + 1) - ψ i t := by dsimp [φ]; ring
    rw [he]
    exact hψmod i t
  have hφmono (i : Fin d) : StrictMono (φ i) := by
    intro u v huv
    have h := hψmono i huv
    dsimp [φ]
    omega
  have hφw (i : Fin d) (t : ℤ) : a ≤ φ i (t + 1) - φ i t := by
    calc
      a ≤ ψ i (t + 1) - ψ i t := hψw i t
      _ = φ i (t + 1) - φ i t := by dsimp [φ]; ring
  let C₀ : HalfOpenLatticeBox d := ⟨fun i => if i = j then 0 else -l i, r⟩
  have hC₀lo : C₀.lower j = 0 := by simp [C₀]
  have hC₀loN (i : Fin d) (hi : i ≠ j) : C₀.lower i = -l i := by simp [C₀, hi]
  have hCC : stretchedLatticeBox φ C₀ = C := by
    apply HalfOpenLatticeBox.ext <;> funext i
    · change φ i (C₀.lower i) = C.lower i
      by_cases hi : i = j
      · subst i
        simp [hC₀lo, φ, hψ0]
      · rw [hC₀loN i hi, hφnormal i hi, hψl]
        simp [L, hi]
    · change φ i (r i) = C.upper i
      by_cases hi : i = j
      · subst i
        simp [φ, hψr, U]
      · rw [hφnormal i hi, hψr]
        simp [U, hi]
  have hCd (i : Fin d) : (R.val i : ℤ) ∣ C₀.upper i - C₀.lower i := by
    have hc : Int.ModEq (M : ℤ) (C₀.upper i - C₀.lower i) (C.upper i - C.lower i) := by
      by_cases hi : i = j
      · subst i
        simpa [C₀, U] using hrres j
      · simpa [C₀, L, U, hi, sub_eq_add_neg] using (hrres i).add (hlres i)
    have hMi : (R.val i : ℤ) ∣ (M : ℤ) := by exact_mod_cast hMtile _ R.property i
    have hd := hMi.trans hc.dvd
    convert dvd_sub (hdiv i) hd using 1
    ring
  have hC₀wide : (annCut : ℤ) ≤ C₀.upper j - C₀.lower j := by
    rw [hC₀lo, sub_zero]
    exact hAnn.trans (hr j)
  have hC₀center (i : Fin d) (hi : i ≠ j) : C₀.lower i ≤ 0 ∧ 0 < C₀.upper i := by
    rw [hC₀loN i hi]
    change -l i ≤ 0 ∧ 0 < r i
    have hli := hl i
    have hri := hr i
    constructor <;> omega
  obtain ⟨A, W₀, T, hCA, hAW, _, _, hW₀lo, hW₀hi, hphase, hbound,
    hdisj, hcover, _, hmiss⟩ := hannulus C₀ R hC₀wide hC₀center hCd
  let W := stretchedLatticeBox φ W₀
  let B (D : AnchoredBox P) := stretchedLatticeBox φ D.latticeBounds
  have hnested₀ : C₀.IsNestedIn W₀ := fun i =>
    ⟨(hAW i).1.trans (hCA i).1, (hCA i).2.1, (hCA i).2.2.trans (hAW i).2.2⟩
  have hnested : C.IsNestedIn W := by
    rw [← hCC]
    exact fun i => ⟨(hφmono i).monotone (hnested₀ i).1,
      (hφmono i).monotone (hnested₀ i).2.1, (hφmono i).monotone (hnested₀ i).2.2⟩
  have hWlo : W.lower j = C.lower j := by
    rw [← hCC]
    exact congrArg (φ j) hW₀lo
  have hWhi : W.upper j = C.upper j := by
    rw [← hCC]
    exact congrArg (φ j) hW₀hi
  have hcollar (i : Fin d) (hi : i ≠ j) :
      C.lower i - W.lower i < collar ∧ W.upper i - C.upper i < collar := by
    have hlo : W₀.lower i ≤ -l i := (hnested₀ i).1.trans_eq (hC₀loN i hi)
    have hhi : r i ≤ W₀.upper i := (hnested₀ i).2.2
    have hclo : ψ i (-l i) = C.lower i := by simpa [L, hi] using hψl i
    have hchi : ψ i (r i) = C.upper i := by simpa [U, hi] using hψr i
    change C.lower i - φ i (W₀.lower i) < collar ∧ φ i (W₀.upper i) - C.upper i < collar
    rw [hφnormal i hi, hφnormal i hi, ← hclo, ← hchi, hψleft i _ hlo, hψright i _ hhi]
    have hle : (annCut : ℤ) + (M : ℤ) ≤ (annCut : ℤ) + 2 * (M : ℤ) := by omega
    have hb := hbound i hi
    rw [hC₀loN i hi] at hb
    exact ⟨mul_lt_mul_of_pos_left (hb.1.trans_le hle) ha, mul_lt_mul_of_pos_left hb.2 ha⟩
  have hWphase (i : Fin d) (hi : i ≠ j) : (M : ℤ) ∣ W.lower i ∧ (M : ℤ) ∣ W.upper i := by
    have hd (t : ℤ) (ht : (M : ℤ) ∣ t) : (M : ℤ) ∣ φ i t := by
      have he := (hφmod i).dvd_interval (M : ℤ) 0 t (dvd_refl _) (by simpa using ht)
      simpa only [hφzero i hi, sub_zero] using he
    exact ⟨hd _ (hphase i hi).1, hd _ (hphase i hi).2⟩
  have hWzero : ∀ σ, tangentFragmentCharge P j W.finsetCells σ = 0 := by
    apply hzero W
    · rw [hWlo, hWhi]
      exact hZeroDepth.trans hTang
    · intro i hi
      obtain ⟨hl, hr⟩ := hNormal i hi
      obtain ⟨hlo, _, hhi⟩ := hnested i
      constructor <;> omega
    · exact hWphase
  have hsub (D : AnchoredBox P) (hD : D ∈ T) : D.finsetCells ⊆ W₀.finsetCells := by
    intro u hu
    have hm := Finset.mem_biUnion.mpr ⟨D, hD, hu⟩
    rw [hcover, Finset.mem_sdiff] at hm
    exact hm.1
  have hcube : W₀.finsetCells ⊆ latticeCube d cap := by
    intro u hu
    apply (mem_latticeCube u).mpr
    intro i
    have hi := (W₀.mem_finsetCells_iff u).mp hu i
    change W₀.lower i ≤ u i ∧ u i < W₀.upper i at hi
    have hri := hrM i
    rw [abs_le]
    dsimp [cap]
    by_cases hij : i = j
    · subst i
      rw [hW₀lo, hW₀hi, hC₀lo] at hi
      change 0 ≤ u j ∧ u j < r j at hi
      constructor <;> omega
    · have hbd := hbound i hij
      rw [hC₀loN i hij] at hbd
      change -l i - W₀.lower i < (annCut : ℤ) + (M : ℤ) ∧
        W₀.upper i - r i < (annCut : ℤ) + 2 * (M : ℤ) at hbd
      have hli := hlM i
      constructor <;> omega
  obtain ⟨hdisj', hcover', hfat', hinv⟩ :=
    stretchedTangentShell_fat_partition M hMtile j a φ hφmod hφmono hφw hφzero C₀ W₀
      hnested₀ T hdisj hcover hmiss hWzero
  rw [hCC] at hcover' hinv
  exact ⟨W, T, B, hnested, hWlo, hWhi, hcollar,
    (tangentTileCount_le_region T _ hdisj hsub).trans (Finset.card_le_card hcube),
    hdisj', hcover', hfat', hinv⟩

end ContinuousRectangleTilings
