import Theorems.RectangleTilingsHeterogeneousNativeCap
import Theorems.RectangleTilingsCompressedNativeInput
import Theorems.RectangleTilingsCompressedCutFamilies
import Theorems.RectangleTilingsAuxiliaryCutAtlasCover

/-! Build the common compressed positive upper cap from the physical charts. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Compress the actual early and late charts before constructing the
auxiliary packet system, then stretch its genuine positive tiling.
The original early clearance precedes the late chart counts. -/
theorem exists_uniformAuxiliaryCover_of_heterogeneousNativeCap
    (M c d : ℕ+) (width : ℕ) (hc : width ≤ c) (hd : width ≤ d) (hcd : Nat.Coprime c d) :
    ∃ D : ℕ, 0 < D ∧ ∀ (period : ℕ+)
      (_hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ))
      (_hM : (M : ℕ) ∣ (period : ℕ)), D ≤ (period : ℕ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (period : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ N arrayCount arrayBound : ℕ, ∃ regularFat regularClear : ℕ,
        0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * period + gap ≤ depth →
      ∀ count : ℕ, ∃ bound : ℕ,
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart regularFat region)
        {κ τ : Type} [Fintype κ] [Fintype τ]
        (input path : κ → Finset (Site 3)) (C : ∀ i, ExteriorFatChart nativeFat (path i))
        (first last : ∀ i, Fin (C i).count)
        (_F : ∀ i, CohortInputBoxChart nativeFat (input i) ((C i).cell (first i)))
        (R S : κ → HalfOpenLatticeBox 3) (axis : κ → Fin 3) (side : κ → Bool)
        (mark : κ ⊕ τ → Fin A.count) (oldCount : τ → ℕ)
        (old : ∀ t, Fin (oldCount t) → HalfOpenLatticeBox 3),
      Function.Injective mark → A.count ≤ N →
      (∀ i, (C i).count ≤ 7) → (∀ i, Disjoint (input i) (path i)) →
      (Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j)) →
      (∀ i, input i ∪ path i ⊆ (R i).finsetCells) →
      (∀ i, Disjoint region (R i).finsetCells) → (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, ((C i).cell (last i)).IsNestedIn (R i) ∧ (S i).IsNestedIn ((C i).cell (last i))) →
      (∀ i, if side i then (S i).lower (axis i) = (R i).lower (axis i)
        else (S i).upper (axis i) = (R i).upper (axis i)) →
      (∀ i, ((a * period + gap : ℕ) : ℤ) ≤ (S i).upper (axis i) - (S i).lower (axis i)) →
      (∀ i j, j ≠ axis i → 2 * ((a * period + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * period + period + gap) : ℕ) : ℤ) ≤ (S i).upper j - (S i).lower j) →
      (∀ i, let B := A.cell (mark (.inl i))
        (depth : ℤ) ≤ B.upper (axis i) - B.lower (axis i)) →
      (∀ i, let B := A.cell (mark (.inl i))
        ∀ j ≠ axis i, B.lower j ≤ (S i).lower j ∧ (S i).upper j ≤ B.upper j) →
      (∀ i, let B := A.cell (mark (.inl i))
        ∀ j ≠ axis i, (R i).lower j ≤ B.lower j ∧ B.upper j ≤ (R i).upper j) →
      (∀ i, let B := A.cell (mark (.inl i))
        if side i then B.upper (axis i) = (R i).lower (axis i)
        else B.lower (axis i) = (R i).upper (axis i)) →
      (∀ t, oldCount t ≤ arrayCount) →
      (∀ t p, (old t p).IsNestedIn (A.cell (mark (.inr t)))) →
      (∀ t p j, (minimum : ℤ) ≤ (old t p).upper j - (old t p).lower j ∧
        (old t p).upper j - (old t p).lower j ≤ (arrayBound : ℤ)) →
      (∀ t p, A.HoleClear regularClear (mark (.inr t)) (old t p)) →
      (∀ t, Pairwise fun p q => (old t p).SeparatedBy (old t q) (regularClear : ℤ)) →
      ∀ levels : Fin 3 → Finset ℤ, (∀ j, (levels j).card ≤ count) →
      (∀ v, UsesCuts levels (A.cell v)) →
      (∀ i v, UsesCuts levels ((C i).cell v)) →
      (∀ i v, UsesCuts levels ((_F i).box v)) →
      (∀ i, UsesCuts levels (R i) ∧ UsesCuts levels (S i)) →
      (∀ t p, UsesCuts levels (old t p)) →
      let arrays := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old t p).finsetCells
      let active := (region \ arrays) ∪ Finset.univ.biUnion (fun i => input i ∪ path i)
      finiteRegionCharge (auxiliaryBarPalette M c d) active = 0 →
      Nonempty (AuxiliaryBasePrimitiveCover M width bound active) := by
  classical
  let H := auxiliaryBarPalette M c d
  let hH := auxiliaryBarPalette_twoAxisCondition M c d hcd
  obtain ⟨D, hD, solve⟩ := hH.exists_positiveHeterogeneousNativeCap_three
  refine ⟨D, hD, fun period hp hMp hDp => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve period hp hDp
  refine ⟨minimum, hMin, fun a ha hMod => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hNFat, hNClear, solve⟩ := solve a ha hMod
  refine ⟨K, nativeFat, nativeClear, hNFat, hNClear, fun N arrayCount arrayBound => ?_⟩
  obtain ⟨regularFat, regularClear, hRFat, hRClear, solve⟩ := solve N arrayCount arrayBound
  refine ⟨regularFat, regularClear, hRFat, hRClear, ?_⟩
  intro gap depth hGap hGap' hDepth count
  let span := 2 * (a * (period : ℕ) + gap) + 2 * gap + K * (a * (period : ℕ) + period + gap)
  let keep := nativeFat + regularFat + regularClear + arrayBound + depth + span + 1
  let bound := (compressedCutAtlasCube period keep count).finsetCells.card
  refine ⟨bound, ?_⟩
  intro region A κ τ _ _ input path C first last F R S axis side mark oldCount old hMark hN hCount hDis hPair
    hFit hOmit hPos hNest hFace hD hW hNormal hTangent hCover hShared hArrayCount hArrayNest hArraySize
    hArrayClear hArraySep levels hLevels hACuts hCCuts hFCuts hRCuts hOldCuts arrays active hZero
  let E (j : Fin 3) := Classical.choice (exists_finiteCutCompression (levels j) period keep (by dsimp [keep]; omega))
  let φ (j : Fin 3) := (E j).stretch
  have hφ (j : Fin 3) : StrictMono (φ j) := (E j).mono
  have hkN : (nativeFat : ℤ) ≤ keep := by dsimp [keep]; omega
  have hkR : (regularFat : ℤ) ≤ keep := by dsimp [keep]; omega
  have hkClear : regularClear ≤ keep := by dsimp [keep]; omega
  have hkDepth : depth ≤ keep := by dsimp [keep]; omega
  have hkSpan : (span : ℤ) ≤ keep := by dsimp [keep]; omega
  have hkArray : (arrayBound : ℤ) ≤ keep := by dsimp [keep]; omega
  have hNF := Int.natCast_pos.mpr hNFat
  have hRF := Int.natCast_pos.mpr hRFat
  let base := Finset.univ.biUnion fun v => (compressCutBox E (A.cell v)).finsetCells
  let inp (i : κ) := Finset.univ.biUnion fun v => (compressCutBox E ((F i).box v)).finsetCells
  let run (i : κ) := Finset.univ.biUnion fun v => (compressCutBox E ((C i).cell v)).finsetCells
  let B : ExteriorFatChart regularFat base := A.compressCuts E hRF hkR hACuts
  let C' (i : κ) : ExteriorFatChart nativeFat (run i) := (C i).compressCuts E hNF hkN (hCCuts i)
  let F' (i : κ) : CohortInputBoxChart nativeFat (inp i) ((C' i).cell (first i)) :=
    (F i).compressCuts E hNF hkN (hFCuts i) (hCCuts i (first i))
  let R' (i : κ) := compressCutBox E (R i)
  let S' (i : κ) := compressCutBox E (S i)
  let hole (t : τ) (p : Fin (oldCount t)) := compressCutBox E (old t p)
  have stretchBase : stretchRegion φ base = region := A.stretch_compressed_chart E hACuts
  have stretchInp (i : κ) : stretchRegion φ (inp i) = input i := (F i).stretch_compressed_input E (hFCuts i)
  have stretchRun (i : κ) : stretchRegion φ (run i) = path i := (C i).stretch_compressed_chart E (hCCuts i)
  have stretchR (i : κ) : stretchRegion φ (R' i).finsetCells = (R i).finsetCells := by
    rw [stretchRegion_box φ hφ, stretched_compressCutBox E _ (hRCuts i).1]
  have stretchBranch (i : κ) : stretchRegion φ (inp i ∪ run i) = input i ∪ path i := by
    rw [stretchRegion_union, stretchInp, stretchRun]
  have hDis' (i : κ) : Disjoint (inp i) (run i) := by
    apply (stretchRegion_disjoint_iff φ hφ _ _).mp
    rw [stretchInp, stretchRun]
    exact hDis i
  have hPair' : Pairwise fun i j => Disjoint (inp i ∪ run i) (inp j ∪ run j) := by
    intro i j hne
    apply (stretchRegion_disjoint_iff φ hφ _ _).mp
    rw [stretchBranch, stretchBranch]
    exact hPair hne
  have hFit' (i : κ) : inp i ∪ run i ⊆ (R' i).finsetCells := by
    apply (stretchRegion_subset_iff φ hφ _ _).mp
    rw [stretchBranch, stretchR]
    exact hFit i
  have hOmit' (i : κ) : Disjoint base (R' i).finsetCells := by
    apply (stretchRegion_disjoint_iff φ hφ _ _).mp
    rw [stretchBase, stretchR]
    exact hOmit i
  have hPos' (i : κ) (j : Fin 3) : (R' i).lower j < (R' i).upper j := by
    have hkeep' : (1 : ℤ) ≤ keep := by dsimp [keep]; omega
    have h := compressCutBox_width_ge E (hRCuts i).1 1 (by decide) hkeep' j (by have := hPos i j; omega)
    change (1 : ℤ) ≤ (R' i).upper j - (R' i).lower j at h
    omega
  have hNest' (i : κ) : ((C' i).cell (last i)).IsNestedIn (R' i) ∧
      (S' i).IsNestedIn ((C' i).cell (last i)) :=
    ⟨compressCutBox_nested E (hCCuts i _) (hRCuts i).1 (hNest i).1,
      compressCutBox_nested E (hRCuts i).2 (hCCuts i _) (hNest i).2⟩
  have hFace' (i : κ) : if side i then (S' i).lower (axis i) = (R' i).lower (axis i)
      else (S' i).upper (axis i) = (R' i).upper (axis i) := by
    have h := hFace i
    cases hs : side i <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢
    all_goals exact congrArg (E (axis i)).compressed h
  have hNeed : ((a * period + gap : ℕ) : ℤ) ≤ keep := by
    have hk := Int.ofNat_le.mpr (hDepth.trans hkDepth)
    exact hk
  have hD' (i : κ) : ((a * period + gap : ℕ) : ℤ) ≤ (S' i).upper (axis i) - (S' i).lower (axis i) :=
    compressCutBox_width_ge E (hRCuts i).2 _ (Int.natCast_nonneg _) hNeed _ (hD i)
  have hSpanCoord (i : κ) (j : Fin 3) (hj : j ≠ axis i) :
      2 * ((a * period + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * period + period + gap) : ℕ) : ℤ) ≤ (S' i).upper j - (S' i).lower j := by
    have hw : (span : ℤ) ≤ (S i).upper j - (S i).lower j := by
      simpa only [span, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hW i j hj
    simpa only [span, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      compressCutBox_width_ge E (hRCuts i).2 span (Int.natCast_nonneg _) hkSpan j hw
  have hNorm (i : κ) := compressCutBox_receiverPlane E (R i) (A.cell (mark (.inl i)))
    (hACuts _) (axis i) (side i) depth hkDepth (hNormal i) (hShared i)
  have hTangent' (i : κ) (j : Fin 3) (hj : j ≠ axis i) :
      (B.cell (mark (.inl i))).lower j ≤ (S' i).lower j ∧ (S' i).upper j ≤ (B.cell (mark (.inl i))).upper j :=
    ⟨((E j).compressed_le_iff (hACuts _ j).1 ((hRCuts i).2 j).1).mpr (hTangent i j hj).1,
      ((E j).compressed_le_iff ((hRCuts i).2 j).2 (hACuts _ j).2).mpr (hTangent i j hj).2⟩
  have hCover' (i : κ) (j : Fin 3) (hj : j ≠ axis i) :
      (R' i).lower j ≤ (B.cell (mark (.inl i))).lower j ∧ (B.cell (mark (.inl i))).upper j ≤ (R' i).upper j :=
    ⟨((E j).compressed_le_iff ((hRCuts i).1 j).1 (hACuts _ j).1).mpr (hCover i j hj).1,
      ((E j).compressed_le_iff (hACuts _ j).2 ((hRCuts i).1 j).2).mpr (hCover i j hj).2⟩
  have hArrayNest' (t : τ) (p : Fin (oldCount t)) : (hole t p).IsNestedIn (B.cell (mark (.inr t))) :=
    compressCutBox_nested E (hOldCuts t p) (hACuts _) (hArrayNest t p)
  have hArraySize' (t : τ) (p : Fin (oldCount t)) (j : Fin 3) :
      (minimum : ℤ) ≤ (hole t p).upper j - (hole t p).lower j ∧
        (hole t p).upper j - (hole t p).lower j ≤ (arrayBound : ℤ) := by
    change (minimum : ℤ) ≤ (compressCutBox E (old t p)).upper j - (compressCutBox E (old t p)).lower j ∧ _
    rw [compressCutBox_width_eq_of_le E (hOldCuts t p) j (hArrayNest t p j).2.1
      ((hArraySize t p j).2.trans hkArray)]
    exact hArraySize t p j
  have hArrayClear' (t : τ) (p : Fin (oldCount t)) : B.HoleClear regularClear (mark (.inr t)) (hole t p) :=
    A.compressCuts_holeClear E hRF hkR hACuts _ _ (hOldCuts t p) regularClear hkClear (hArrayClear t p)
  have hArraySep' (t : τ) : Pairwise fun p q => (hole t p).SeparatedBy (hole t q) (regularClear : ℤ) :=
    fun p q hp => compressCutBox_separated E (hOldCuts t p) (hOldCuts t q)
      (Int.natCast_nonneg _) (Int.ofNat_le.mpr hkClear) (hArraySep t hp)
  let Arr := (t : τ) × Fin (oldCount t)
  let oldBox (s : Arr) := old s.1 s.2
  have hArrays : (Finset.univ : Finset Arr).biUnion (fun s => (oldBox s).finsetCells) = arrays := by
    ext x
    simp only [arrays, Finset.mem_biUnion, Finset.mem_univ, true_and, oldBox]
    exact ⟨fun ⟨⟨t, p⟩, h⟩ => ⟨t, p, h⟩, fun ⟨t, p, h⟩ => ⟨⟨t, p⟩, h⟩⟩
  let arrays' := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (hole t p).finsetCells
  have hArrays' : (Finset.univ : Finset Arr).biUnion (fun s => (compressCutBox E (oldBox s)).finsetCells) = arrays' := by
    ext x
    simp only [arrays', Finset.mem_biUnion, Finset.mem_univ, true_and, oldBox, hole]
    exact ⟨fun ⟨⟨t, p⟩, h⟩ => ⟨t, p, h⟩, fun ⟨t, p, h⟩ => ⟨⟨t, p⟩, h⟩⟩
  have hOldPair : ((Finset.univ : Finset Arr) : Set Arr).PairwiseDisjoint (fun s => (oldBox s).finsetCells) := by
    rintro ⟨t, p⟩ ht ⟨u, q⟩ hu hneq
    by_cases h : t = u
    · subst u
      exact (hArraySep t (fun h => hneq (by cases h; rfl))).disjoint_finsetCells (Int.natCast_nonneg _)
    · have hn : mark (.inr t) ≠ mark (.inr u) := hMark.ne (fun h' => h (Sum.inr.inj h'))
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact Set.disjoint_left.mp (A.disjoint hn)
        (((A.cell (mark (.inr t))).mem_finsetCells_iff x).mp ((hArrayNest t p).finsetCells_subset hx))
        (((A.cell (mark (.inr u))).mem_finsetCells_iff x).mp ((hArrayNest u q).finsetCells_subset hy))
  have hOldInside : ((Finset.univ : Finset Arr).biUnion (fun s => (oldBox s).finsetCells)) ⊆ region := by
    intro x hx
    obtain ⟨⟨t, p⟩, _, hx⟩ := Finset.mem_biUnion.mp hx
    exact A.cell_subset _ ((hArrayNest t p).finsetCells_subset hx)
  have hOldCut (s : Arr) : UsesCuts levels (oldBox s) := hOldCuts s.1 s.2
  have hChargeBase := A.charge_compressCuts_sdiff E hH hp hRF hkR hACuts Finset.univ oldBox
    (fun s _ => hOldCut s) (fun s _ j => (hArrayNest s.1 s.2 j).2.1) hOldPair hOldInside
  change finiteRegionCharge H (base \ _) = finiteRegionCharge H (region \ _) at hChargeBase
  rw [hArrays, hArrays'] at hChargeBase
  have hBranchCharge (i : κ) : finiteRegionCharge H (inp i ∪ run i) = finiteRegionCharge H (input i ∪ path i) := by
    rw [finiteRegionCharge_union _ _ _ (hDis' i), finiteRegionCharge_union _ _ _ (hDis i)]
    exact congrArg₂ (· + ·)
      ((F i).asExteriorChart.charge_compressCuts E hH hp hNF hkN (hFCuts i))
      ((C i).charge_compressCuts E hH hp hNF hkN (hCCuts i))
  have stretchArrays : stretchRegion φ arrays' = arrays := by
    rw [← hArrays', stretch_compressed_cutFamily E Finset.univ oldBox (fun s _ => hOldCut s), hArrays]
  let smaller := (base \ arrays') ∪ Finset.univ.biUnion (fun i => inp i ∪ run i)
  have hReadback : stretchRegion φ smaller = active := by
    rw [show smaller = _ from rfl, stretchRegion_union, stretchRegion_sdiff φ hφ, stretchBase, stretchArrays,
      stretchRegion_biUnion]
    exact congrArg (fun z => (region \ arrays) ∪ z)
      (Finset.biUnion_congr rfl (fun i _ => stretchBranch i))
  have hGlobalDis : Disjoint (region \ arrays) (Finset.univ.biUnion (fun i => input i ∪ path i)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (hOmit i) (Finset.mem_sdiff.mp hx).1 (hFit i hi)
  have hLocalDis : Disjoint (base \ arrays') (Finset.univ.biUnion (fun i => inp i ∪ run i)) := by
    apply (stretchRegion_disjoint_iff φ hφ _ _).mp
    rw [stretchRegion_sdiff φ hφ, stretchBase, stretchArrays, stretchRegion_biUnion]
    have he := Finset.biUnion_congr (rfl : (Finset.univ : Finset κ) = _) (fun i _ => stretchBranch i)
    rw [he]
    exact hGlobalDis
  have hBranchTotal : finiteRegionCharge H (Finset.univ.biUnion (fun i => inp i ∪ run i)) =
      finiteRegionCharge H (Finset.univ.biUnion (fun i => input i ∪ path i)) := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion (fun _ _ _ _ h => hPair' h), Finset.sum_biUnion (fun _ _ _ _ h => hPair h)]
    exact Finset.sum_congr rfl (fun i _ => hBranchCharge i)
  have hZero' : finiteRegionCharge H smaller = 0 := by
    change finiteRegionCharge H ((base \ arrays') ∪ _) = 0
    rw [finiteRegionCharge_union _ _ _ hLocalDis, hChargeBase, hBranchTotal, ← finiteRegionCharge_union _ _ _ hGlobalDis]
    exact hZero
  have hSmall : FiniteRegionTiling H smaller :=
    solve gap depth hGap hGap' hDepth B inp run C' first last F' R' S' axis side mark oldCount hole hMark hN
      hCount hDis' hPair' hFit' hOmit' hPos' hNest' hFace' hD' hSpanCoord
      (fun i => ⟨(hNorm i).1, (hNorm i).2.1⟩) hTangent' hCover' (fun i => (hNorm i).2.2)
      hArrayCount hArrayNest' hArraySize' hArrayClear' hArraySep' hZero'
  have hSmallBounds : smaller ⊆ (compressedCutAtlasCube period keep count).finsetCells := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx).1
      exact compressCutBox_subset_atlasCube E _ (hACuts v) count hLevels hv
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      exact compressCutBox_subset_atlasCube E (R i) (hRCuts i).1 count hLevels (hFit' i hi)
  obtain ⟨W⟩ := exists_auxiliaryPrimitiveCover_of_compressedTiling M c d period E width hc hd hMp smaller
    hSmallBounds hSmall
  exact ⟨W.castRegion hReadback⟩

end ContinuousRectangleTilings
