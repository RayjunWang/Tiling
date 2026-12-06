import Theorems.RectangleTilingsSeparatedPrimitiveExports

/-! Protected literal ports above a prescribed transverse width. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_networkPrefixUpperPort_threshold_four_allWidths {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ C : ℕ, cutoff ≤ C → ∀ (normal : Fin 4) (transport : Fin 3)
      (D : HalfOpenLatticeBox 3) (gap : Fin 3 → ℤ) (s : ℤ) (L : ℕ),
      (M : ℕ) ∣ L → 2 * (C : ℤ) + (M : ℤ) ≤ D.upper transport - D.lower transport →
      (∀ j ≠ transport, (C : ℤ) ≤ gap j ∧ (M : ℤ) ∣ gap j ∧
        gap j + 2 * (C : ℤ) + (M : ℤ) ≤ D.upper j - D.lower j) →
      ∃ Q : HalfOpenLatticeBox 3, Q.IsNestedIn D ∧ Q.upper transport = D.upper transport ∧
        (∀ j, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
        (∀ j ≠ transport, Q.lower j - D.lower j = gap j) ∧
        let full := extrudedRegion normal s L D.finsetCells
        let port := extrudedRegion normal s L Q.finsetCells
        port ⊆ full ∧ FiniteRegionTiling P (full \ port) ∧
        finiteRegionCharge P port = finiteRegionCharge P full := by
  obtain ⟨cutoff, hCutoff, hFill⟩ := hP.exists_networkPrefixUpperWindow_threshold_four M hM
  refine ⟨cutoff, hCutoff, ?_⟩
  intro C hCut normal transport D gap s L hL hTop hGap
  have hLe : (cutoff : ℤ) ≤ (C : ℤ) := Int.ofNat_le.mpr hCut
  obtain ⟨Q, hNest, hEnd, hW, hLo, hHi⟩ := exists_networkPrefixUpperResidueWindow M C transport D gap hTop hGap
  have hRight (j : Fin 3) : Q.upper j = D.upper j ∨
      ((C : ℤ) ≤ D.upper j - Q.upper j ∧ (M : ℤ) ∣ D.upper j - Q.upper j) := by
    by_cases he : j = transport
    · exact Or.inl (he.symm ▸ hEnd)
    · exact Or.inr (hHi j he).2
  obtain ⟨hSub, hTile, hCharge, _⟩ := hFill normal transport D Q s L hL hNest hEnd
    (fun j => hLe.trans (hW j).1)
    (fun j => Or.inr ⟨hLe.trans (hLo j).1, (hLo j).2⟩)
    (fun j => (hRight j).imp_right (fun h => ⟨hLe.trans h.1, h.2⟩))
  exact ⟨Q, hNest, hEnd, hW, (fun j hj => (hHi j hj).1), hSub, hTile, hCharge⟩

theorem TwoAxisCondition.exists_networkPrefixUpperPort_threshold_four_withFloor {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (normal : Fin 4) (transport : Fin 3)
      (D : HalfOpenLatticeBox 3) (gap : Fin 3 → ℤ) (s : ℤ) (L : ℕ),
      (M : ℕ) ∣ L → 2 * (C : ℤ) + (M : ℤ) ≤ D.upper transport - D.lower transport →
      (∀ j ≠ transport, (C : ℤ) ≤ gap j ∧ (M : ℤ) ∣ gap j ∧
        gap j + 2 * (C : ℤ) + (M : ℤ) ≤ D.upper j - D.lower j) →
      ∃ Q : HalfOpenLatticeBox 3, Q.IsNestedIn D ∧ Q.upper transport = D.upper transport ∧
        (∀ j, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
        (∀ j ≠ transport, Q.lower j - D.lower j = gap j) ∧
        let full := extrudedRegion normal s L D.finsetCells
        let port := extrudedRegion normal s L Q.finsetCells
        port ⊆ full ∧ FiniteRegionTiling P (full \ port) ∧
        finiteRegionCharge P port = finiteRegionCharge P full := by
  obtain ⟨cutoff, hCutoff, fill⟩ := hP.exists_networkPrefixUpperPort_threshold_four_allWidths M hM
  exact ⟨max cutoff floor, hCutoff.trans_le (le_max_left _ _), le_max_right _ _, fill _ (le_max_left _ _)⟩

theorem TwoAxisCondition.exists_primitiveExportAtWindow_four_allWidths {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ C : ℕ, cutoff ≤ C → ∀ (B : HalfOpenLatticeBox 3) (normal : Fin 3) (movie : Fin 4)
      (start : ℤ) (height : ℕ) (gap : Fin 3 → ℤ),
      B.lower normal ≤ B.upper normal → ((M : ℕ) : ℤ) ∣ B.upper normal - B.lower normal →
      2 * C + (M : ℕ) ≤ height →
      (∀ j ≠ normal, (C : ℤ) ≤ gap j ∧ ((M : ℕ) : ℤ) ∣ gap j ∧
        gap j + 2 * (C : ℤ) + ((M : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
      ∃ Q : HalfOpenLatticeBox 4,
        let support := movie.succAbove normal
        let full := extrudedRegion movie start height B.finsetCells
        Q.lower support = B.lower normal ∧ Q.upper support = B.upper normal ∧
        Q.upper movie = start + (height : ℤ) ∧
        (∀ j ≠ normal, Q.lower (movie.succAbove j) - B.lower j = gap j) ∧
        (∀ j ≠ support, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
        Q.finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ Q.finsetCells) ∧
        finiteRegionCharge P Q.finsetCells = finiteRegionCharge P full := by
  obtain ⟨cutoff, hCutoff, fill⟩ := hP.exists_networkPrefixUpperPort_threshold_four_allWidths M hM
  refine ⟨cutoff, hCutoff, ?_⟩
  intro C hCut B normal movie start height gap hOrdered hPeriod hTime hGap
  let support := movie.succAbove normal
  let W := extrudedBox movie start height B
  let D := projectedLatticeBox W support
  let len := (B.upper normal - B.lower normal).toNat
  have hLen : (len : ℤ) = B.upper normal - B.lower normal := Int.toNat_of_nonneg (sub_nonneg.mpr hOrdered)
  have hLDiv : (M : ℕ) ∣ len := Int.natCast_dvd_natCast.mp (by rw [hLen]; exact hPeriod)
  have hSupport : support ≠ movie := Fin.succAbove_ne movie normal
  obtain ⟨transport, hTransport⟩ := Fin.exists_succAbove_eq hSupport.symm
  have hLoT : D.lower transport = start := by
    change W.lower (support.succAbove transport) = _
    rw [hTransport, extrudedBox_normal_lower]
  have hHiT : D.upper transport = start + (height : ℤ) := by
    change W.upper (support.succAbove transport) = _
    rw [hTransport, extrudedBox_normal_upper]
  have hRead (j : Fin 3) (hj : support.succAbove j ≠ movie) :
      ∃ k : Fin 3, movie.succAbove k = support.succAbove j := Fin.exists_succAbove_eq hj
  let gap' (j : Fin 3) := if hj : support.succAbove j ≠ movie then gap ((hRead j hj).choose) else 0
  have hGap' (j : Fin 3) (hj : j ≠ transport) :
      (C : ℤ) ≤ gap' j ∧ (M : ℤ) ∣ gap' j ∧ gap' j + 2 * (C : ℤ) + (M : ℤ) ≤ D.upper j - D.lower j := by
    have he : support.succAbove j ≠ movie := fun h => hj (Fin.succAbove_right_injective (h.trans hTransport.symm))
    let k := (hRead j he).choose
    have hk : movie.succAbove k = support.succAbove j := (hRead j he).choose_spec
    have hkn : k ≠ normal := fun h => Fin.succAbove_ne support j (hk.symm.trans (congrArg movie.succAbove h))
    unfold gap'
    rw [dif_pos he]
    have hUpper : D.upper j = B.upper k := by
      change W.upper (support.succAbove j) = _
      rw [← hk, extrudedBox_transverse_upper]
    have hLower : D.lower j = B.lower k := by
      change W.lower (support.succAbove j) = _
      rw [← hk, extrudedBox_transverse_lower]
    change (C : ℤ) ≤ gap k ∧ (M : ℤ) ∣ gap k ∧
      gap k + 2 * (C : ℤ) + (M : ℤ) ≤ D.upper j - D.lower j
    rw [hUpper, hLower]
    exact hGap k hkn
  have hRoom : 2 * (C : ℤ) + (M : ℤ) ≤ D.upper transport - D.lower transport := by
    rw [hHiT, hLoT, add_sub_cancel_left]
    exact_mod_cast hTime
  obtain ⟨U, _, hEnd, hSize, hGapOut, hInside, hTile, hCharge⟩ :=
    fill C hCut support transport D gap' (B.lower normal) len hLDiv hRoom hGap'
  let Q := extrudedBox support (B.lower normal) len U
  have hCover : extrudedBox support (B.lower normal) len D = W := by
    apply extrudedBox_projected_eq_of_normal_endpoints
    · exact extrudedBox_transverse_lower movie start height B normal
    · rw [show W.upper support = B.upper normal from extrudedBox_transverse_upper movie start height B normal, hLen]
      omega
  have hFull : extrudedRegion support (B.lower normal) len D.finsetCells = extrudedRegion movie start height B.finsetCells := by
    rw [extrudedRegion_box, extrudedRegion_box, hCover]
  rw [hFull, extrudedRegion_box support (B.lower normal) len U] at hInside hTile hCharge
  refine ⟨Q, extrudedBox_normal_lower _ _ _ _, ?_, ?_, ?_, ?_, hInside, hTile, hCharge⟩
  · rw [extrudedBox_normal_upper, hLen]
    omega
  · rw [← hTransport, extrudedBox_transverse_upper, hEnd, hHiT]
  · intro k hk
    have hNot : movie.succAbove k ≠ support := fun h => hk (Fin.succAbove_right_injective h)
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hNot
    have ht : j ≠ transport := by
      intro h
      subst j
      exact Fin.succAbove_ne movie k (hj.symm.trans hTransport)
    have he : support.succAbove j ≠ movie := hj ▸ Fin.succAbove_ne movie k
    have hChoice : (hRead j he).choose = k :=
      Fin.succAbove_right_injective ((hRead j he).choose_spec.trans hj)
    have hOut := hGapOut j ht
    dsimp only [gap'] at hOut
    rw [dif_pos he, hChoice] at hOut
    change U.lower j - W.lower (support.succAbove j) = gap k at hOut
    rw [hj, extrudedBox_transverse_lower] at hOut
    rw [← hj, extrudedBox_transverse_lower]
    exact hOut
  · intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
    exact hSize k

theorem TwoAxisCondition.exists_primitiveExportAtWindow_four_withFloor {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (B : HalfOpenLatticeBox 3) (normal : Fin 3) (movie : Fin 4)
      (start : ℤ) (height : ℕ) (gap : Fin 3 → ℤ),
      B.lower normal ≤ B.upper normal → ((M : ℕ) : ℤ) ∣ B.upper normal - B.lower normal →
      2 * C + (M : ℕ) ≤ height →
      (∀ j ≠ normal, (C : ℤ) ≤ gap j ∧ ((M : ℕ) : ℤ) ∣ gap j ∧
        gap j + 2 * (C : ℤ) + ((M : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
      ∃ Q : HalfOpenLatticeBox 4,
        let support := movie.succAbove normal
        let full := extrudedRegion movie start height B.finsetCells
        Q.lower support = B.lower normal ∧ Q.upper support = B.upper normal ∧
        Q.upper movie = start + (height : ℤ) ∧
        (∀ j ≠ normal, Q.lower (movie.succAbove j) - B.lower j = gap j) ∧
        (∀ j ≠ support, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
        Q.finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ Q.finsetCells) ∧
        finiteRegionCharge P Q.finsetCells = finiteRegionCharge P full := by
  obtain ⟨cutoff, hCutoff, emit⟩ := hP.exists_primitiveExportAtWindow_four_allWidths M hM
  exact ⟨max cutoff floor, hCutoff.trans_le (le_max_left _ _), le_max_right _ _, emit _ (le_max_left _ _)⟩

theorem TwoAxisCondition.exists_primitiveExport_insideChosenWindow_four_withFloor {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (B W : HalfOpenLatticeBox 3) (normal : Fin 3) (movie : Fin 4)
      (start : ℤ) (height : ℕ),
      B.lower normal < B.upper normal → (M : ℤ) ∣ B.upper normal - B.lower normal →
      2 * C + (M : ℕ) ≤ height →
      W.lower normal = B.lower normal → W.upper normal = B.upper normal →
      (∀ j ≠ normal,
        (C : ℤ) ≤ W.lower j - B.lower j ∧ (M : ℤ) ∣ W.lower j - B.lower j ∧
        W.lower j - B.lower j + 2 * (C : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j ∧
        (C : ℤ) + (M : ℤ) ≤ W.upper j - W.lower j) →
      ∃ Q : HalfOpenLatticeBox 4,
        let axis := movie.succAbove normal
        let full := extrudedRegion movie start height B.finsetCells
        (projectedLatticeBox Q movie).IsNestedIn W ∧
        Q.lower axis = B.lower normal ∧ Q.upper axis = B.upper normal ∧
        Q.upper movie = start + (height : ℤ) ∧
        (∀ j ≠ axis, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
        Q.finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ Q.finsetCells) ∧
        finiteRegionCharge P Q.finsetCells = finiteRegionCharge P full := by
  obtain ⟨C, hC, hFloor, build⟩ := hP.exists_primitiveExportAtWindow_four_withFloor M hM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro B W normal movie start height hN hPeriod hHeight hLo hHi hW
  obtain ⟨Q, hQlo, hQhi, hTop, hOffset, hSize, hSub, hTile, hCharge⟩ :=
    build B normal movie start height (fun j => W.lower j - B.lower j) hN.le hPeriod hHeight
      (fun j hj => ⟨(hW j hj).1, (hW j hj).2.1, (hW j hj).2.2.1⟩)
  refine ⟨Q, ?_, hQlo, hQhi, hTop, hSize, hSub, hTile, hCharge⟩
  intro j
  change W.lower j ≤ Q.lower (movie.succAbove j) ∧
    Q.lower (movie.succAbove j) ≤ Q.upper (movie.succAbove j) ∧ Q.upper (movie.succAbove j) ≤ W.upper j
  by_cases h : j = normal
  · subst j
    rw [hQlo, hQhi, hLo, hHi]
    exact ⟨le_rfl, hN.le, le_rfl⟩
  · have hj : movie.succAbove j ≠ movie.succAbove normal := fun he => h (Fin.succAbove_right_injective he)
    obtain ⟨hS₁, hS₂⟩ := hSize (movie.succAbove j) hj
    have hw := (hW j h).2.2.2
    have he := hOffset j h
    have hc : (0 : ℤ) ≤ C := Int.natCast_nonneg _
    exact ⟨by omega, by omega, by omega⟩

theorem TwoAxisCondition.exists_separatedPrimitiveExports_four_withFloor {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (floor : ℕ) (G : ℤ) (hG : 0 ≤ G) :
    ∃ C : ℕ, ∃ L : ℤ, 0 < C ∧ floor ≤ C ∧ 0 < L ∧
    ∀ {ι : Type} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
      (normal : ι → Fin 3) (movie : Fin 4) (start : ι → ℤ) (height : ι → ℕ),
    ((I : Set ι).PairwiseDisjoint fun p => (B p).cells) →
    (∀ p ∈ I, ∀ j ≠ normal p, L ≤ (B p).upper j - (B p).lower j) →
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
        finiteRegionCharge P (Q p).finsetCells = finiteRegionCharge P full) ∧
      ((I : Set ι).Pairwise fun p q => (projectedLatticeBox (Q p) movie).SeparatedBy
        (projectedLatticeBox (Q q) movie) G) := by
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
  let L := 10 * (R + (C : ℤ) + size) + 1
  have hR : ((2 * guard.toNat : ℕ) : ℤ) * step + size + guard + 2 * (M : ℤ) ≤ R := by
    dsimp only [R]
    omega
  have hStepPos : 0 < step := by omega
  have hShift : (0 : ℤ) ≤ ((2 * guard.toNat : ℕ) : ℤ) * step :=
    mul_nonneg (Int.natCast_nonneg _) hStepPos.le
  have hRpos : 0 < R := by dsimp only [R]; omega
  have hL : 10 * (R + (C : ℤ) + size) < L := by dsimp only [L]; omega
  have hLpos : 0 < L := by omega
  let baseOffset := roundUpMultiple (M : ℕ) R
  obtain ⟨hResidue, hBaseLo, hBaseHi⟩ := roundUpMultiple_spec M.pos R
  change (M : ℤ) ∣ baseOffset at hResidue
  change R ≤ baseOffset at hBaseLo
  change baseOffset < R + (M : ℤ) at hBaseHi
  refine ⟨C, L, hC, hFloor, hLpos, ?_⟩
  intro ι I B normal movie start height hDis hWide hNormalPos hPeriod hTime
  let axis (p : ι) : Fin 3 := if normal p = 0 then 1 else 0
  let baseline (p : ι) (j : Fin 3) := (B p).lower j + baseOffset
  let W₀ (p : ι) : HalfOpenLatticeBox 3 :=
    ⟨fun j => if j = normal p then (B p).lower j else baseline p j,
      fun j => if j = normal p then (B p).upper j else baseline p j + size⟩
  have hAxis (p : ι) (_ : p ∈ I) : axis p ≠ normal p := by
    by_cases h : normal p = 0
    · simp [axis, h]
    · intro he
      exact h (by simpa [axis, h] using he.symm)
  have hBaseline (p : ι) (hp : p ∈ I) (j : Fin 3) (hj : j ≠ normal p) :
      (B p).lower j + R ≤ baseline p j ∧ baseline p j + R < (B p).upper j := by
    have h := hWide p hp j hj
    dsimp only [baseline]
    dsimp only [size] at hL
    omega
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
      simpa only [baseline, add_zero] using (Int.ModEq.refl ((B p).lower j)).add
        (Int.modEq_zero_iff_dvd.mpr hResidue)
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
  refine ⟨Q, ?_, ?_⟩
  · intro p hp
    simpa only [Q, dif_pos hp] using (hLocal p hp).2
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

end ContinuousRectangleTilings
