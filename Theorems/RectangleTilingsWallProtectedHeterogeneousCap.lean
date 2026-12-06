import Theorems.RectangleTilingsWallReservedCohortLedger
import Theorems.RectangleTilingsAutomaticCohortCapCuts

/-! Apply the actual positive auxiliary solver after taking out an early wall reserve. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings

open EarlyWallReserve

/-- The reserve is fixed before the native thresholds and the later counts.
The physical charts keep all terminal cuts and explicitly supply the
surplus needed for the few distances shortened at the two walls. -/
theorem exists_wallProtectedAuxiliaryCover_of_heterogeneousNativeCap
    (M c d : ℕ+) (width : ℕ) (hWide : 0 < width) (hc : width ≤ c) (hd : width ≤ d)
    (hcd : Nat.Coprime c d) :
    ∃ D : ℕ, 0 < D ∧ ∀ (period : ℕ+)
      (_hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ))
      (_hM : (M : ℕ) ∣ (period : ℕ)), D ≤ (period : ℕ) →
      ∀ reserve : ℕ, (period : ℤ) ∣ (reserve : ℤ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (period : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ N arrayCount arrayBound nativeCount arrayGroups : ℕ, ∃ regularFat regularClear : ℕ,
        0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * period + gap ≤ depth →
      ∃ bound : ℕ,
      ∀ (A : HalfOpenLatticeBox 3) {region : Finset (Site 3)}
        (G : ExteriorFatChart ((regularFat : ℤ) + 2 * (reserve : ℤ)) region)
        {κ τ : Type} [Fintype κ] [Fintype τ]
        (input path : κ → Finset (Site 3))
        (C : ∀ i, ExteriorFatChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (path i))
        (first last : ∀ i, Fin (C i).count)
        (F : ∀ i, CohortInputBoxChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (input i) ((C i).cell (first i)))
        (R S : κ → HalfOpenLatticeBox 3) (axis : κ → Fin 3) (side : κ → Bool)
        (mark : κ ⊕ τ → Fin G.count) (oldCount : τ → ℕ)
        (old : ∀ t, Fin (oldCount t) → HalfOpenLatticeBox 3),
      (∀ j, A.lower j + 2 * (reserve : ℤ) < A.upper j) →
      Function.Injective mark → G.count ≤ N → Fintype.card κ ≤ nativeCount → Fintype.card τ ≤ arrayGroups →
      (∀ i, (C i).count ≤ 7) → (∀ i, Disjoint (input i) (path i)) →
      (Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j)) →
      (∀ i, input i ∪ path i ⊆ (R i).finsetCells) →
      (∀ i, Disjoint region (R i).finsetCells) → (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, ((C i).cell (last i)).IsNestedIn (R i) ∧ (S i).IsNestedIn ((C i).cell (last i))) →
      (∀ i, if side i then (S i).lower (axis i) = (R i).lower (axis i)
        else (S i).upper (axis i) = (R i).upper (axis i)) →
      (∀ i, ((a * period + gap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (S i).upper (axis i) - (S i).lower (axis i)) →
      (∀ i j, j ≠ axis i → 2 * ((a * period + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * period + period + gap) : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (S i).upper j - (S i).lower j) →
      (∀ i, let B := G.cell (mark (.inl i))
        (depth : ℤ) + 2 * (reserve : ℤ) ≤ B.upper (axis i) - B.lower (axis i)) →
      (∀ i, let B := G.cell (mark (.inl i))
        ∀ j ≠ axis i, B.lower j ≤ (S i).lower j ∧ (S i).upper j ≤ B.upper j) →
      (∀ i, let B := G.cell (mark (.inl i))
        ∀ j ≠ axis i, (R i).lower j ≤ B.lower j ∧ B.upper j ≤ (R i).upper j) →
      (∀ i, let B := G.cell (mark (.inl i))
        if side i then B.upper (axis i) = (R i).lower (axis i)
        else B.lower (axis i) = (R i).upper (axis i)) →
      (∀ t, oldCount t ≤ arrayCount) →
      (∀ t p j, (minimum : ℤ) ≤ (old t p).upper j - (old t p).lower j ∧
        (old t p).upper j - (old t p).lower j ≤ (arrayBound : ℤ)) →
      (∀ t p j, let B := G.cell (mark (.inr t))
        (regularClear : ℤ) + 2 * (reserve : ℤ) ≤ (old t p).lower j - B.lower j ∧
        (regularClear : ℤ) + 2 * (reserve : ℤ) ≤ B.upper j - (old t p).upper j) →
      (∀ t, Pairwise fun p q => (old t p).SeparatedBy (old t q) ((regularClear : ℤ) + 2 * (reserve : ℤ))) →
      (∀ v, EligibleBox A (G.cell v) reserve) →
      (∀ i v, EligibleBox A ((C i).cell v) reserve) →
      (∀ i v, EligibleBox A ((F i).box v) reserve) →
      (∀ i, EligibleBox A (R i) reserve ∧ EligibleBox A (S i) reserve) →
      (∀ t p j, (A.lower j + (reserve : ℤ) < (old t p).lower j ∧ (old t p).lower j < A.upper j - (reserve : ℤ)) ∧
        (A.lower j + (reserve : ℤ) < (old t p).upper j ∧ (old t p).upper j < A.upper j - (reserve : ℤ))) →
      let arrays := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old t p).finsetCells
      let active := (region \ arrays) ∪ Finset.univ.biUnion (fun i => input i ∪ path i)
      active ⊆ A.finsetCells → finiteRegionCharge (auxiliaryBarPalette M c d) active = 0 →
      ∃ W : AuxiliaryBasePrimitiveCover M width bound active,
        ∀ p, (W.box p).NormalWallMargins A (W.normal p) reserve ∧
          (W.box p).NormalContactWidth A (W.normal p) reserve := by
  classical
  obtain ⟨D, hD, solve⟩ := exists_uniformAuxiliaryCover_of_heterogeneousNativeCap M c d width hc hd hcd
  refine ⟨D, hD, fun period hPeriod hM hDep reserve hrDvd => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve period hPeriod hM hDep
  refine ⟨minimum, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hNat, hNClear, solve⟩ := solve a ha hPhase
  refine ⟨K, nativeFat, nativeClear, hNat, hNClear, fun N arrayCount arrayBound nativeCount arrayGroups => ?_⟩
  obtain ⟨regularFat, regularClear, hReg, hRClear, solve⟩ := solve N arrayCount arrayBound
  refine ⟨regularFat, regularClear, hReg, hRClear, fun gap depth hGN hGR hD => ?_⟩
  let count := 2 * (N + 11 * nativeCount + arrayGroups * arrayCount)
  obtain ⟨bound, solve⟩ := solve gap depth hGN hGR hD count
  refine ⟨bound, ?_⟩
  intro A region G κ τ _ _ input path C first last F R S axis side mark oldCount old hRoom
    hMark hN hNK hNT hCount hDis hPair hFit hOmit hPos hNest hFace hSDep hSPan hGDep hTangent hCover hShared
    hArrayCount hSize hGap hSep hGCut hCCut hFCut hRSCut hOldInset arrays active hActive hZero
  let r := (reserve : ℤ)
  have hr : 0 ≤ r := Int.natCast_nonneg reserve
  have hnf := Int.natCast_pos.mpr hNat
  have hrf := Int.natCast_pos.mpr hReg
  have hrc := Int.natCast_pos.mpr hRClear
  let φ (j : Fin 3) := restore (A.lower j) (A.upper j) r
  have hm (j : Fin 3) : StrictMono (φ j) := restore_strictMono hr
  let cut := shortenBox A r
  let base := Finset.univ.biUnion fun v => (cut (G.cell v)).finsetCells
  let inp (i : κ) := Finset.univ.biUnion fun v => (cut ((F i).box v)).finsetCells
  let run (i : κ) := Finset.univ.biUnion fun v => (cut ((C i).cell v)).finsetCells
  let G' : ExteriorFatChart regularFat base := shortenExteriorChart G hrf hr hRoom hGCut
  let C' (i : κ) : ExteriorFatChart nativeFat (run i) := shortenExteriorChart (C i) hnf hr hRoom (hCCut i)
  let F' (i : κ) : CohortInputBoxChart nativeFat (inp i) ((C' i).cell (first i)) :=
    shortenCohortInput (F i) hnf hr hRoom (hFCut i) (hCCut i (first i))
  let old' (t : τ) (p : Fin (oldCount t)) := cut (old t p)
  have hOldCut (t : τ) (p : Fin (oldCount t)) := eligibleBox_of_interiorCuts (hOldInset t p)
  have hOldOrd (t : τ) (p : Fin (oldCount t)) (j : Fin 3) : (old t p).lower j ≤ (old t p).upper j := by
    have hs := (hSize t p j).1
    have hs' := Int.natCast_nonneg minimum
    omega
  have hOldNest (t : τ) (p : Fin (oldCount t)) : (old t p).IsNestedIn (G.cell (mark (.inr t))) := by
    intro j
    have h := hGap t p j
    exact ⟨by omega, hOldOrd t p j, by omega⟩
  have hOldPair : Pairwise fun p q : Σ t, Fin (oldCount t) =>
      Disjoint (old p.1 p.2).finsetCells (old q.1 q.2).finsetCells := by
    rintro ⟨t, p⟩ ⟨u, q⟩ hn
    by_cases he : t = u
    · subst u
      exact (hSep t (fun he => hn (by cases he; rfl))).disjoint_finsetCells (by omega)
    · have hn' : mark (.inr t) ≠ mark (.inr u) := hMark.ne (fun he' => he (Sum.inr.inj he'))
      exact Finset.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp (G.disjoint hn')
        (((G.cell (mark (.inr t))).mem_finsetCells_iff x).mp ((hOldNest t p).finsetCells_subset hx))
        (((G.cell (mark (.inr u))).mem_finsetCells_iff x).mp ((hOldNest u q).finsetCells_subset hy))
  let holes := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old' t p).finsetCells
  let small := (base \ holes) ∪ Finset.univ.biUnion (fun i => inp i ∪ run i)
  have hLedger : stretchRegion φ small = active ∧
      finiteRegionCharge (auxiliaryBarPalette M c d) small = finiteRegionCharge (auxiliaryBarPalette M c d) active :=
    heterogeneous_shortens_exactly (auxiliaryBarPalette_twoAxisCondition M c d hcd) period hPeriod A r hr hrDvd hRoom
      G input path C first F oldCount old (by omega) (by omega) hGCut hCCut hFCut hOldCut hOldOrd hOldPair
      (fun t p => (hOldNest t p).finsetCells_subset.trans (G.cell_subset _)) hDis hPair
      (fun i => (hOmit i).mono_right (hFit i))
  have hBase : stretchRegion φ base = region :=
    (stretch_shortenBoxes Finset.univ G.cell hr hRoom (fun v _ => hGCut v)).trans G.cover
  have hInp (i : κ) : stretchRegion φ (inp i) = input i :=
    (stretch_shortenBoxes Finset.univ (F i).box hr hRoom (fun v _ => hFCut i v)).trans (F i).union_eq
  have hRun (i : κ) : stretchRegion φ (run i) = path i :=
    (stretch_shortenBoxes Finset.univ (C i).cell hr hRoom (fun v _ => hCCut i v)).trans (C i).cover
  have hBranch (i : κ) : stretchRegion φ (inp i ∪ run i) = input i ∪ path i := by
    rw [stretchRegion_union, hInp, hRun]
  have hR (i : κ) : stretchRegion φ (cut (R i)).finsetCells = (R i).finsetCells := by
    rw [stretchRegion_box φ hm, restore_shortenBox hr hRoom (hRSCut i).1]
  have hNewDis (i : κ) : Disjoint (inp i) (run i) := by
    apply (stretchRegion_disjoint_iff φ hm _ _).mp
    rw [hInp, hRun]
    exact hDis i
  have hNewPair : Pairwise fun i j => Disjoint (inp i ∪ run i) (inp j ∪ run j) := by
    intro i j hn
    apply (stretchRegion_disjoint_iff φ hm _ _).mp
    rw [hBranch, hBranch]
    exact hPair hn
  have hNewFit (i : κ) : inp i ∪ run i ⊆ (cut (R i)).finsetCells := by
    apply (stretchRegion_subset_iff φ hm _ _).mp
    rw [hBranch, hR]
    exact hFit i
  have hNewOmit (i : κ) : Disjoint base (cut (R i)).finsetCells := by
    apply (stretchRegion_disjoint_iff φ hm _ _).mp
    rw [hBase, hR]
    exact hOmit i
  let short (j : Fin 3) := shorten (A.lower j) (A.upper j) r
  have hDepthPos : (0 : ℤ) < depth := by
    have h := Nat.mul_pos (hMin.trans_le ha) period.pos
    exact Int.natCast_pos.mpr (by omega)
  have hSPos : (0 : ℤ) < ((a * period + gap : ℕ) : ℤ) :=
    Int.natCast_pos.mpr (by have h := Nat.mul_pos (hMin.trans_le ha) period.pos; omega)
  have hTWidth (i : κ) (j : Fin 3) (hj : j ≠ axis i) :
      2 * ((a * period + gap : ℕ) : ℤ) + 2 * (gap : ℤ) + ((K * (a * period + period + gap) : ℕ) : ℤ)
        ≤ (cut (S i)).upper j - (cut (S i)).lower j := by
    have h₀ := Int.natCast_nonneg gap
    have h₁ := Int.natCast_nonneg (K * (a * period + period + gap))
    exact shortenBox_width_of_surplus hr (by omega) hRoom (hRSCut i).2 j (hSPan i j hj)
  have hNewGap (t : τ) (p : Fin (oldCount t)) (j : Fin 3) :
      (regularClear : ℤ) ≤ (old' t p).lower j - (G'.cell (mark (.inr t))).lower j ∧
      (regularClear : ℤ) ≤ (G'.cell (mark (.inr t))).upper j - (old' t p).upper j := by
    have h := hGap t p j
    exact ⟨shorten_width_of_boundarySurplus (hRoom j) hr (hGCut _ j).1 (hOldCut t p j).1
        (by omega) (by split_ifs <;> omega),
      shorten_width_of_boundarySurplus (hRoom j) hr (hOldCut t p j).2 (hGCut _ j).2
        (by omega) (by split_ifs <;> omega)⟩
  obtain ⟨levels, hLevels, hACuts, hCCuts, hFCuts, hRCuts, hOldCuts⟩ :=
    exists_heterogeneousCapCuts G' C' first F' (cut ∘ R) (cut ∘ S) oldCount old' N arrayCount hN hCount hArrayCount
  have hCutCount (j : Fin 3) : (levels j).card ≤ count :=
    (hLevels j).trans (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hNK) N) (Nat.mul_le_mul_right _ hNT)))
  obtain ⟨W⟩ :=
    solve G' inp run C' first last F' (cut ∘ R) (cut ∘ S) axis side mark oldCount old' hMark hN hCount
      hNewDis hNewPair hNewFit hNewOmit (fun i j => shortenBox_pos hr hRoom (hRSCut i).1 j (hPos i j))
      (fun i => ⟨shortenBox_isNestedIn hr hRoom (hCCut i (last i)) (hRSCut i).1 (hNest i).1,
        shortenBox_isNestedIn hr hRoom (hRSCut i).2 (hCCut i (last i)) (hNest i).2⟩)
      (fun i => by
        have h := hFace i
        cases hs : side i <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;>
          exact congrArg (short (axis i)) h)
      (fun i => shortenBox_width_of_surplus hr hSPos hRoom (hRSCut i).2 (axis i) (hSDep i))
      hTWidth
      (fun i => shortenBox_width_of_surplus hr hDepthPos hRoom (hGCut _) (axis i) (hGDep i))
      (fun i j hj => ⟨(shorten_le_iff hr (hRoom j) (hGCut _ j).1 (hRSCut i |>.2 j).1).mpr (hTangent i j hj).1,
        (shorten_le_iff hr (hRoom j) (hRSCut i |>.2 j).2 (hGCut _ j).2).mpr (hTangent i j hj).2⟩)
      (fun i j hj => ⟨(shorten_le_iff hr (hRoom j) (hRSCut i |>.1 j).1 (hGCut _ j).1).mpr (hCover i j hj).1,
        (shorten_le_iff hr (hRoom j) (hGCut _ j).2 (hRSCut i |>.1 j).2).mpr (hCover i j hj).2⟩)
      (fun i => by
        have h := hShared i
        cases hs : side i <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;>
          exact congrArg (short (axis i)) h)
      hArrayCount
      (fun t p => shortenBox_isNestedIn hr hRoom (hOldCut t p) (hGCut _) (hOldNest t p))
      (fun t p j => by
        change (minimum : ℤ) ≤ (cut (old t p)).upper j - (cut (old t p)).lower j ∧ _
        rw [shortened_box_width_interior hr j (hOldInset t p j).1 (hOldInset t p j).2]
        exact hSize t p j)
      (fun t p j => ⟨Or.inr (hNewGap t p j).1, Or.inr (hNewGap t p j).2⟩)
      (fun t p q hn => shortenBox_separated hr hrc hRoom (hOldCut t p) (hOldCut t q) (hSep t hn))
      levels hCutCount hACuts hCCuts hFCuts hRCuts hOldCuts (hLedger.2.trans hZero)
  have hAShort : stretchedLatticeBox φ (cut A) = A :=
    restore_shortenBox hr hRoom (fun _ => ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)
  have hShort : small ⊆ (cut A).finsetCells := by
    apply (stretchRegion_subset_iff φ hm _ _).mp
    rw [hLedger.1, stretchRegion_box φ hm, hAShort]
    exact hActive
  have hrM : (M : ℤ) ∣ r := by
    exact (Int.natCast_dvd_natCast.mpr hM).trans hrDvd
  exact exists_restoredAuxiliaryCover W hWide A reserve hrM hRoom hShort hLedger.1

end ContinuousRectangleTilings
