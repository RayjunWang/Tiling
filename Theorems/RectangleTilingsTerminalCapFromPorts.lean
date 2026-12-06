import Theorems.RectangleTilingsTerminalCapPlacement

/-!
# A positive terminal cap from the physical top ports

Construct the bounded residue patch, its upper-right periodic room, and
the aligned arenas around the literal top footprints. Fill the exterior
of each carrier and retain the exact incoming columns and physical holes.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def terminalCapPatchMargin (M mesh : ℕ) : ℕ := M * (mesh + 1)

private theorem le_terminalCapPatchMargin (M mesh : ℕ) (hM : 0 < M) :
    mesh ≤ terminalCapPatchMargin M mesh := by
  have h := Nat.mul_le_mul_right (mesh + 1) (show 1 ≤ M by omega)
  simp only [one_mul] at h
  exact (Nat.le_succ mesh).trans h

/-- Place the residue patch at a fixed bounded offset from the actual
base corner, with ample room on both sides for the cap grid. -/
theorem exists_terminalCap_anchoredResiduePatch (B : HalfOpenLatticeBox 2)
    (M a mesh minimum : ℕ) (hM : 0 < M) (ha : minimum ≤ a) (hmesh : minimum ≤ mesh)
    (haPhase : Int.ModEq (M : ℤ) (a : ℤ) 1)
    (hB : ∀ i, ((2 * terminalCapPatchMargin M mesh + a * M : ℕ) : ℤ) ≤ B.upper i - B.lower i) :
    ∃ Q : HalfOpenLatticeBox 2, Q.IsNestedIn B ∧
      (∀ i, Q.lower i = B.lower i + (terminalCapPatchMargin M mesh : ℤ)) ∧
      (∀ i, ∃ n : ℕ, 0 < n ∧ n ≤ M ∧ Q.upper i - Q.lower i = ((a * n : ℕ) : ℤ)) ∧
      (∀ i, (minimum : ℤ) ≤ Q.upper i - Q.lower i) ∧
      (∀ i, (mesh : ℤ) ≤ Q.lower i - B.lower i ∧ (M : ℤ) ∣ Q.lower i - B.lower i) ∧
      (∀ i, (mesh : ℤ) ≤ B.upper i - Q.upper i ∧ (M : ℤ) ∣ B.upper i - Q.upper i) ∧
      (∀ i, Q.upper i ≤ B.lower i + (terminalCapPatchMargin M mesh : ℤ) + ((a * M : ℕ) : ℤ)) := by
  let margin := terminalCapPatchMargin M mesh
  have hMargin : (mesh : ℤ) ≤ (margin : ℤ) := by
    exact_mod_cast le_terminalCapPatchMargin M mesh hM
  have hMarginDvd : (M : ℤ) ∣ (margin : ℤ) := by
    exact_mod_cast dvd_mul_right M (mesh + 1)
  have hSmall : M * (minimum + 1) ≤ margin :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ hmesh)
  have hW (i : Fin 2) :
      ((2 * (M * (minimum + 1)) + a * M : ℕ) : ℤ) ≤ B.upper i - B.lower i := by
    have hh : 2 * (M * (minimum + 1)) + a * M ≤ 2 * margin + a * M := by omega
    exact (Int.ofNat_le.mpr hh).trans (hB i)
  obtain ⟨old, _, hgrid, hsize, hlold, huold⟩ :=
    exists_terminalCap_residuePatch B M a minimum hM ha haPhase hW
  let Q : HalfOpenLatticeBox 2 := ⟨fun i => B.lower i + (margin : ℤ),
    fun i => B.lower i + (margin : ℤ) + (old.upper i - old.lower i)⟩
  have he (i : Fin 2) : Q.upper i - Q.lower i = old.upper i - old.lower i := by
    dsimp only [Q]
    omega
  have hOldWidth (i : Fin 2) : old.upper i - old.lower i ≤ ((a * M : ℕ) : ℤ) := by
    obtain ⟨n, _, hn, hnWidth⟩ := hgrid i
    rw [hnWidth]
    exact_mod_cast Nat.mul_le_mul_left a hn
  have hLo (i : Fin 2) : Q.lower i - B.lower i = (margin : ℤ) := by
    dsimp only [Q]
    omega
  have hUp (i : Fin 2) : (mesh : ℤ) ≤ B.upper i - Q.upper i ∧ (M : ℤ) ∣ B.upper i - Q.upper i := by
    have hB' : ((2 * margin + a * M : ℕ) : ℤ) ≤ B.upper i - B.lower i := hB i
    have h2 : ((2 * margin : ℕ) : ℤ) = 2 * (margin : ℤ) := by simp
    rw [Nat.cast_add, h2] at hB'
    have hh := hOldWidth i
    constructor
    · change (mesh : ℤ) ≤ B.upper i - (B.lower i + (margin : ℤ) + (old.upper i - old.lower i))
      omega
    · have h := dvd_sub (dvd_add (huold i).2 (hlold i).2) hMarginDvd
      have hEq : B.upper i - Q.upper i =
          ((B.upper i - old.upper i) + (old.lower i - B.lower i)) - (margin : ℤ) := by
        dsimp only [Q]
        omega
      exact hEq.symm ▸ h
  refine ⟨Q, ?_, fun _ => rfl, ?_, ?_, ?_, hUp, ?_⟩
  · intro i
    have hL := hLo i
    have hR := (hUp i).1
    have hw := (he i).symm ▸ hsize i
    exact ⟨by omega, by omega, by omega⟩
  · intro i
    rw [he]
    exact hgrid i
  · intro i
    rw [he]
    exact hsize i
  · intro i
    rw [hLo]
    exact ⟨hMargin, hMarginDvd⟩
  · intro i
    have h := hOldWidth i
    change B.lower i + (margin : ℤ) + (old.upper i - old.lower i) ≤
      B.lower i + (margin : ℤ) + ((a * M : ℕ) : ℤ)
    omega

def terminalCapUpperRoom (B Q : HalfOpenLatticeBox 2) : HalfOpenLatticeBox 2 :=
  ⟨Q.upper, B.upper⟩

def terminalCapLowerRight (B Q : HalfOpenLatticeBox 2) : HalfOpenLatticeBox 2 :=
  ⟨![Q.upper 0, B.lower 1], ![B.upper 0, Q.upper 1]⟩

theorem terminalCap_rightSlab_split (B Q : HalfOpenLatticeBox 2) (hN : Q.IsNestedIn B) :
    let R := shellSlab B Q 0 true
    let L := terminalCapLowerRight B Q
    let U := terminalCapUpperRoom B Q
    Disjoint L.finsetCells U.finsetCells ∧ L.finsetCells ∪ U.finsetCells = R.finsetCells := by
  let R := shellSlab B Q 0 true
  let L := terminalCapLowerRight B Q
  let U := terminalCapUpperRoom B Q
  have hL : L = R.axisSlab 1 (R.lower 1) (Q.upper 1) := by
    apply HalfOpenLatticeBox.ext <;> funext i <;> fin_cases i <;> rfl
  have hU : U = R.axisSlab 1 (Q.upper 1) (R.upper 1) := by
    apply HalfOpenLatticeBox.ext <;> funext i <;> fin_cases i <;> rfl
  have hlo : R.lower 1 ≤ Q.upper 1 := (hN 1).1.trans (hN 1).2.1
  have hhi : Q.upper 1 ≤ R.upper 1 := (hN 1).2.2
  change Disjoint L.finsetCells U.finsetCells ∧ L.finsetCells ∪ U.finsetCells = R.finsetCells
  rw [hL, hU]
  have he := R.axisSlab_finsetCells_split 1 (R.lower 1) (Q.upper 1) (R.upper 1) hlo hhi
  rw [HalfOpenLatticeBox.axisSlab_eq_self] at he
  exact ⟨R.axisSlab_finsetCells_disjoint 1 _ _ _, he⟩

private theorem terminalCap_rightSlab_fill {P : Finset (Box 3)} (B Q : HalfOpenLatticeBox 2)
    (hN : Q.IsNestedIn B) (reserved : Finset (Site 2))
    (hres : reserved ⊆ (terminalCapUpperRoom B Q).finsetCells) (start : ℤ) (height : ℕ)
    (hL : FiniteRegionTiling P (tailPrismCells start height (terminalCapLowerRight B Q).finsetCells))
    (hU : FiniteRegionTiling P
      (tailPrismCells start height ((terminalCapUpperRoom B Q).finsetCells \ reserved))) :
    FiniteRegionTiling P (tailPrismCells start height ((shellSlab B Q 0 true).finsetCells \ reserved)) := by
  let L := (terminalCapLowerRight B Q).finsetCells
  let U := (terminalCapUpperRoom B Q).finsetCells
  obtain ⟨hd, hcover⟩ := terminalCap_rightSlab_split B Q hN
  change Disjoint L U at hd
  change L ∪ U = _ at hcover
  have he : L ∪ (U \ reserved) = (shellSlab B Q 0 true).finsetCells \ reserved := by
    rw [← hcover]
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have h : v ∈ L → v ∉ reserved := fun hl hr => Finset.disjoint_left.mp hd hl (hres hr)
    constructor
    · rintro (hl | ⟨hu, hn⟩)
      · exact ⟨Or.inl hl, h hl⟩
      · exact ⟨Or.inr hu, hn⟩
    · rintro ⟨hl | hu, hn⟩
      · exact Or.inl hl
      · exact Or.inr ⟨hu, hn⟩
  have hPrism : tailPrismCells start height L ∪ tailPrismCells start height (U \ reserved) =
      tailPrismCells start height ((shellSlab B Q 0 true).finsetCells \ reserved) := by
    rw [← he]
    ext v
    simp only [Finset.mem_union, mem_tailPrismCells]
    constructor
    · rintro (⟨hl, hh, hu⟩ | ⟨hl, hh, hu⟩)
      · exact ⟨hl, hh, Or.inl hu⟩
      · exact ⟨hl, hh, Or.inr hu⟩
    · rintro ⟨hl, hh, hu | hu⟩
      · exact Or.inl ⟨hl, hh, hu⟩
      · exact Or.inr ⟨hl, hh, hu⟩
  rw [← hPrism]
  apply hL.union hU
  apply Finset.disjoint_left.mpr
  intro v hl hu
  exact Finset.disjoint_left.mp hd ((mem_tailPrismCells _ _ _ v).mp hl).2.2
    (Finset.mem_sdiff.mp ((mem_tailPrismCells _ _ _ v).mp hu).2.2).1

theorem terminalTopHoles_rebase {ι : Type*} (ports : Finset ι)
    (footprint : ι → Finset (Site 2)) (depth : ι → ℕ) (start : ℤ) (height total : ℕ)
    (hheight : height ≤ total) (hdepth : ∀ p ∈ ports, depth p ≤ height) :
    terminalTopHoles (start + ((total - height : ℕ) : ℤ)) height ports footprint depth =
      terminalTopHoles start total ports footprint depth := by
  have he (p : ι) (hp : p ∈ ports) :
      terminalTopHole (start + ((total - height : ℕ) : ℤ)) height (depth p) (footprint p) =
        terminalTopHole start total (depth p) (footprint p) := by
    unfold terminalTopHole
    have h := hdepth p hp
    congr 1
    omega
  ext v
  simp only [terminalTopHoles, Finset.mem_biUnion]
  exact ⟨fun ⟨p, hp, hv⟩ => ⟨p, hp, he p hp ▸ hv⟩, fun ⟨p, hp, hv⟩ => ⟨p, hp, (he p hp).symm ▸ hv⟩⟩

set_option maxHeartbeats 800000 in
/-- A positive terminal cap from the given physical top footprints.
The quantitative clearance assumptions are on literal footprint locations
in the original base. No grid enclosure or background decomposition is
assumed. The cap uses the exact full-box charge in the original quotient. -/
theorem TwoAxisCondition.exists_terminalCap_from_physical_ports_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) :
    ∃ cutoff : ℕ, 0 < cutoff ∧
      ∀ {ι : Type} (ports : Finset ι) (B : HalfOpenLatticeBox 2)
        (F : ι → HalfOpenLatticeBox 2) (depth : ι → ℕ) (a mesh padding maxDepth : ℕ),
        cutoff ≤ a → cutoff ≤ mesh → cutoff ≤ padding → M ∣ mesh →
        Int.ModEq (M : ℤ) (a : ℤ) 1 →
        (∀ i, ((2 * terminalCapPatchMargin M mesh + a * M : ℕ) : ℤ) ≤ B.upper i - B.lower i) →
        (∀ p ∈ ports, ∀ i, 0 ≤ (F p).upper i - (F p).lower i ∧
          (F p).upper i - (F p).lower i ≤ ((a * M : ℕ) : ℤ)) →
        (∀ p ∈ ports, ∀ i,
          B.lower i + (terminalCapPatchMargin M mesh : ℤ) + 2 * ((a * M : ℕ) : ℤ) +
              (padding : ℤ) + (mesh : ℤ) ≤ (F p).lower i ∧
          (F p).upper i + (padding : ℤ) + 2 * (mesh : ℤ) +
              2 * ((a * M : ℕ) : ℤ) ≤ B.upper i) →
        (∀ p ∈ ports, ∀ q ∈ ports, p ≠ q →
          sourceWindowsClear (3 * ((a * M : ℕ) : ℤ) + 2 * ((padding : ℤ) + (mesh : ℤ))) (F p) (F q)) →
        (∀ p ∈ ports, depth p ≤ maxDepth) →
        ∀ (start : ℤ) (total : ℕ), cutoff + maxDepth + M ≤ total →
          ∃ (height : ℕ) (Q : HalfOpenLatticeBox 2),
            cutoff + maxDepth ≤ height ∧ height < cutoff + maxDepth + M ∧ height ≤ total ∧
            M ∣ total - height ∧ Q.IsNestedIn B ∧
            (∀ i, ∃ n : ℕ, 0 < n ∧ n ≤ M ∧ Q.upper i - Q.lower i = ((a * n : ℕ) : ℤ)) ∧
            (ports : Set ι).PairwiseDisjoint (fun p => (terminalTopCarrier a M (F p)).finsetCells) ∧
            (∀ p ∈ ports, Disjoint Q.finsetCells (terminalTopCarrier a M (F p)).finsetCells) ∧
            let capStart := start + ((total - height : ℕ) : ℤ)
            let input := terminalTopIncoming capStart height Q.finsetCells ports
              (fun p => (terminalTopCarrier a M (F p)).finsetCells) (fun p => (F p).finsetCells) depth
            let holes := terminalTopHoles start total ports (fun p => (F p).finsetCells) depth
            Disjoint input holes ∧
            FiniteRegionTiling P (tailPrismCells capStart height B.finsetCells \ (input ∪ holes)) ∧
            finiteRegionCharge P input = finiteRegionCharge P (tailPrismCells start total B.finsetCells) -
              finiteRegionCharge P holes := by
  classical
  obtain ⟨cBox, fillBox⟩ := hP.exists_periodicAxisBoxTiling_threshold_three M hM
  obtain ⟨cRoom, fillRoom⟩ := hP.exists_terminalCap_periodicRoom_threshold_three M hM
  obtain ⟨cArena, fillArena⟩ := hP.exists_terminalCap_topArenaShell_threshold_three M hM
  obtain ⟨cShell, fillShell⟩ := hP.exists_terminalCap_shell_with_room_threshold_three M hM
  let cutoff := cBox + cRoom + cArena + cShell + 1
  have hBoxLe : cBox ≤ cutoff := by dsimp [cutoff]; omega
  have hRoomLe : cRoom ≤ cutoff := by dsimp [cutoff]; omega
  have hArenaLe : cArena ≤ cutoff := by dsimp [cutoff]; omega
  have hShellLe : cShell ≤ cutoff := by dsimp [cutoff]; omega
  have hcPos : 0 < cutoff := by dsimp [cutoff]; omega
  refine ⟨cutoff, hcPos, fun {ι} ports B F depth a mesh padding maxDepth ha hmesh hpad hMmesh
    haPhase hB hF hPhysical hSep hDepth start total hTotal => ?_⟩
  obtain ⟨height, htMin, htMax, htTotal, htDvd⟩ := exists_terminalCapHeight M cutoff maxDepth total hMpos hTotal
  obtain ⟨Q, hNest, _, hQMacro, hQSize, hLo, hHi, hQUpper⟩ :=
    exists_terminalCap_anchoredResiduePatch B M a mesh cutoff hMpos ha hmesh haPhase hB
  let capStart := start + ((total - height : ℕ) : ℤ)
  let U := terminalCapUpperRoom B Q
  let L := terminalCapLowerRight B Q
  let C (p : ι) := terminalTopCarrier a M (F p)
  let E (p : ι) := terminalTopArena U (C p) mesh padding
  let lo (p : ι) (i : Fin 2) := terminalArenaLowerCut (U.lower i) ((C p).lower i) mesh padding
  let hi (p : ι) (i : Fin 2) := terminalArenaUpperCut (U.lower i) ((C p).upper i) mesh padding
  have ht : cutoff ≤ height := by omega
  have hd (p : ι) (hp : p ∈ ports) : depth p ≤ height := (hDepth p hp).trans (by omega)
  have hmeshPos : 0 < mesh := hcPos.trans_le hmesh
  have hU (i : Fin 2) : (mesh : ℤ) ≤ U.upper i - U.lower i := (hHi i).1
  have hUper : ∃ i, (M : ℤ) ∣ U.upper i - U.lower i := ⟨0, (hHi 0).2⟩
  have hBuf (p : ι) (hp : p ∈ ports) (i : Fin 2) :
      U.lower i + (padding : ℤ) + (mesh : ℤ) + ((a * M : ℕ) : ℤ) ≤ (F p).lower i ∧
      (F p).upper i + (padding : ℤ) + 2 * (mesh : ℤ) +
        2 * ((a * M : ℕ) : ℤ) ≤ U.upper i := by
    have hu := hQUpper i
    obtain ⟨hl, hh⟩ := hPhysical p hp i
    exact ⟨by change Q.upper i + _ + _ + _ ≤ (F p).lower i; omega, hh⟩
  have hPlace (p : ι) (hp : p ∈ ports) :=
    terminalTopPortArena_spec U (F p) a M mesh padding hmeshPos hMmesh hU (hF p hp) (hBuf p hp)
  have hCarrierSub (p : ι) (hp : p ∈ ports) : (C p).finsetCells ⊆ (E p).finsetCells :=
    (hPlace p hp).2.1.finsetCells_subset
  have hEnclosureSub (p : ι) (hp : p ∈ ports) : (E p).finsetCells ⊆ U.finsetCells :=
    (hPlace p hp).2.2.1.finsetCells_subset
  have hArenaDisj : (ports : Set ι).PairwiseDisjoint (fun p => (E p).finsetCells) := by
    intro p hp q hq hpq
    have hnear := terminalTopPortArenas_pairwiseClear ports U F a M mesh padding 0
      hmeshPos hMmesh hU hF hBuf (by simpa only [zero_add] using hSep) p hp q hq hpq
    exact hnear.disjoint_finsetCells le_rfl
  have hCarrierDisj : (ports : Set ι).PairwiseDisjoint (fun p => (C p).finsetCells) := by
    intro p hp q hq hpq
    exact Finset.disjoint_left.mpr fun _ hp' hq' =>
      Finset.disjoint_left.mp (hArenaDisj hp hq hpq) (hCarrierSub p hp hp') (hCarrierSub q hq hq')
  have hCarU (p : ι) (hp : p ∈ ports) : (C p).finsetCells ⊆ U.finsetCells :=
    (hCarrierSub p hp).trans (hEnclosureSub p hp)
  have hResU : ports.biUnion (fun p => (C p).finsetCells) ⊆ U.finsetCells := by
    intro v hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    exact hCarU p hp hv
  have hQDisj (p : ι) (hp : p ∈ ports) : Disjoint Q.finsetCells (C p).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro v hv hvc
    have hq := (Q.mem_finsetCells_iff v).mp hv 0
    have hu := (U.mem_finsetCells_iff v).mp (hCarU p hp hvc) 0
    exact (not_lt_of_ge hu.1) hq.2
  have hBgU : FiniteRegionTiling P (tailPrismCells capStart height
      (U.finsetCells \ ports.biUnion (fun p => (E p).finsetCells))) :=
    fillRoom ports U mesh lo hi hmeshPos (hRoomLe.trans hmesh) hMmesh hU hUper
      (fun p hp i => (((hPlace p hp).2.2.2.1 i).1).le)
      (fun p hp i => (((hPlace p hp).2.2.2.1 i).2).le) capStart height (hRoomLe.trans ht)
  have hAnn (p : ι) (hp : p ∈ ports) :
      FiniteRegionTiling P (tailPrismCells capStart height ((E p).finsetCells \ (C p).finsetCells)) := by
    have hc := terminalTopCarrier_spec a M (F p) (hF p hp)
    obtain ⟨_, hCE, _, hCut, hCPer, hEPer, _⟩ := hPlace p hp
    have hCfat (i : Fin 2) : (cArena : ℤ) ≤ (C p).upper i - (C p).lower i := by
      have hMul : a ≤ a * M := by
        simpa only [mul_one] using Nat.mul_le_mul_left a (show 1 ≤ M by omega)
      have hh : (cArena : ℤ) ≤ ((a * M : ℕ) : ℤ) := by exact_mod_cast hArenaLe.trans (ha.trans hMul)
      change (cArena : ℤ) ≤ (terminalTopCarrier a M (F p)).upper i - (terminalTopCarrier a M (F p)).lower i
      rw [hc.2.1 i]
      omega
    have hEfat (i : Fin 2) : (cArena : ℤ) ≤ (E p).upper i - (E p).lower i := by
      have h := hCfat i
      obtain ⟨hl, _, hu⟩ := hCE i
      change (E p).lower i ≤ (C p).lower i at hl
      change (C p).upper i ≤ (E p).upper i at hu
      omega
    have hCbuf (i : Fin 2) : U.lower i + (padding : ℤ) + (mesh : ℤ) ≤ (C p).lower i ∧
        (C p).upper i + (padding : ℤ) + 2 * (mesh : ℤ) ≤ U.upper i := by
      obtain ⟨hl, _, hu⟩ := hc.2.2 i
      obtain ⟨hl', hu'⟩ := hBuf p hp i
      change (F p).lower i - (C p).lower i = ((a * M : ℕ) : ℤ) at hl
      change (C p).upper i - (F p).upper i ≤ 2 * ((a * M : ℕ) : ℤ) at hu
      exact ⟨by omega, by omega⟩
    have hOrd (i : Fin 2) : (C p).lower i ≤ (C p).upper i := by
      have := hCfat i
      omega
    have hMargin := (terminalTopArena_spec U (C p) mesh padding hmeshPos hU hOrd hCbuf).2.2.2
    exact fillArena (E p) (C p) hCE (fun i => ⟨hEfat i, hEPer i⟩) (fun i => ⟨hCfat i, hCPer i⟩)
      (fun i => Or.inr ((Int.ofNat_le.mpr (hArenaLe.trans hpad)).trans (hMargin i).1))
      (fun i => Or.inr ((Int.ofNat_le.mpr (hArenaLe.trans hpad)).trans (hMargin i).2.2.1))
      capStart height (hArenaLe.trans ht)
  have hFillU := finiteRegionTiling_capRoom_assemble ports U.finsetCells
    (fun p => (E p).finsetCells) (fun p => (C p).finsetCells)
    hArenaDisj hEnclosureSub hCarrierSub capStart height hBgU hAnn
  have hFillL : FiniteRegionTiling P (tailPrismCells capStart height L.finsetCells) := by
    rw [tailPrismCells_box]
    apply fillBox
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [tailPrismBox] using Int.ofNat_le.mpr (hBoxLe.trans ht)
      · have hj : (cBox : ℤ) ≤ L.upper j - L.lower j := by
          fin_cases j
          · change (cBox : ℤ) ≤ B.upper 0 - Q.upper 0
            exact (Int.ofNat_le.mpr (hBoxLe.trans hmesh)).trans (hHi 0).1
          · change (cBox : ℤ) ≤ Q.upper 1 - B.lower 1
            have hh : (cBox : ℤ) ≤ Q.upper 1 - Q.lower 1 :=
              (Int.ofNat_le.mpr hBoxLe).trans (hQSize 1)
            have hl := (hNest 1).1
            omega
        simpa [tailPrismBox] using hj
    · refine ⟨1, ?_⟩
      change (M : ℤ) ∣ B.upper 0 - Q.upper 0
      exact (hHi 0).2
  have hFillR := terminalCap_rightSlab_fill B Q hNest _ hResU capStart height hFillL hFillU
  have hUsub : U.finsetCells ⊆ (shellSlab B Q 0 true).finsetCells := by
    intro v hv
    exact (terminalCap_rightSlab_split B Q hNest).2 ▸ Finset.mem_union_right L.finsetCells hv
  have hExterior := fillShell B Q hNest
    (fun i => (Int.ofNat_le.mpr hShellLe).trans (hQSize i))
    (fun i => ⟨(Int.ofNat_le.mpr (hShellLe.trans hmesh)).trans (hLo i).1, (hLo i).2⟩)
    (fun i => ⟨(Int.ofNat_le.mpr (hShellLe.trans hmesh)).trans (hHi i).1, (hHi i).2⟩)
    (0, true) _ (hResU.trans hUsub) capStart height (hShellLe.trans ht) hFillR
  have hUB : U.finsetCells ⊆ B.finsetCells := by
    intro v hv
    have hh := (U.mem_finsetCells_iff v).mp hv
    apply (B.mem_finsetCells_iff v).mpr
    exact fun i => ⟨((hNest i).1.trans (hNest i).2.1).trans (hh i).1, (hh i).2⟩
  obtain ⟨hdisj, hT, hC⟩ := terminalCap_assemble_from_background ports B.finsetCells Q.finsetCells
    (fun p => (C p).finsetCells) (fun p => (F p).finsetCells) depth
    hNest.finsetCells_subset (fun p hp => (hCarU p hp).trans hUB)
    (fun p hp => (hPlace p hp).1.finsetCells_subset) hCarrierDisj hQDisj capStart height hd hExterior
  have hholes := terminalTopHoles_rebase ports (fun p => (F p).finsetCells) depth start height total htTotal hd
  have hwhole := hP.terminalCap_charge_eq_whole_three M hM B
    (fun i => (hNest i).1.trans ((hNest i).2.1.trans (hNest i).2.2)) start (total - height) height htDvd
  rw [Nat.sub_add_cancel htTotal] at hwhole
  change finiteRegionCharge P (tailPrismCells capStart height B.finsetCells) = _ at hwhole
  change terminalTopHoles capStart height ports (fun p => (F p).finsetCells) depth = _ at hholes
  rw [hholes] at hdisj hT hC
  rw [hwhole] at hC
  exact ⟨height, Q, htMin, htMax, htTotal, htDvd, hNest, hQMacro, hCarrierDisj, hQDisj, hdisj, hT, hC⟩

private theorem regularIntervalCut_macro (origin : ℤ) (a n k : ℕ) (ha : 0 < a) (hk : k ≤ n) :
    regularIntervalCut origin (a * n) a k = origin + ((k * a : ℕ) : ℤ) := by
  rw [regularIntervalCut, Nat.mul_div_cancel_left n ha]
  split
  · rfl
  · have he : k = n := by omega
    rw [he, Nat.mul_comm a n]

theorem regularBoxCell_width_of_macro_multiple {d : ℕ} (B : HalfOpenLatticeBox d)
    (a : ℕ) (ha : 0 < a)
    (hSide : ∀ i, ∃ n : ℕ, B.upper i - B.lower i = ((a * n : ℕ) : ℤ))
    (k : RegularBoxCellIndex B a) (i : Fin d) :
    (regularBoxCell B a k).upper i - (regularBoxCell B a k).lower i = (a : ℤ) := by
  obtain ⟨n, hSide⟩ := hSide i
  have hWidth : regularBoxWidth B i = a * n := by simp only [regularBoxWidth, hSide, Int.toNat_natCast]
  let r : ℕ := (k i).val
  have hk : r < regularBoxWidth B i / a := (k i).isLt
  rw [hWidth, Nat.mul_div_cancel_left n ha] at hk
  change regularIntervalCut (B.lower i) (regularBoxWidth B i) a (r + 1) -
    regularIntervalCut (B.lower i) (regularBoxWidth B i) a r = (a : ℤ)
  rw [hWidth, regularIntervalCut_macro _ _ _ _ ha (Nat.succ_le_of_lt hk),
    regularIntervalCut_macro _ _ _ _ ha hk.le, Nat.succ_mul, Nat.cast_add]
  omega

def terminalMacroType (footprint : Finset (Site 2)) (height depth : ℕ)
    (C : HalfOpenLatticeBox 2) : ℕ :=
  if C.finsetCells ⊆ footprint then height - depth else height

/-- Tile the incoming reserved region by its actual macro-particles.
Every macro square has one literal input type according to membership
in the top footprint. Each prism ends at the assigned input height. -/
theorem terminalTopPrefix_macroGrid (B : HalfOpenLatticeBox 2) (footprint : Finset (Site 2))
    (a height depth : ℕ) (ha : 0 < a) (hdepth : depth < height)
    (hFat : ∀ i, (a : ℤ) ≤ B.upper i - B.lower i)
    (hSide : ∀ i, ∃ n : ℕ, B.upper i - B.lower i = ((a * n : ℕ) : ℤ))
    (hF : footprint ⊆ B.finsetCells)
    (hWhole : ∀ k : RegularBoxCellIndex B a, ∀ v ∈ (regularBoxCell B a k).finsetCells,
      v ∈ footprint → (regularBoxCell B a k).finsetCells ⊆ footprint)
    (start : ℤ) :
    let cell := fun k : RegularBoxCellIndex B a => regularBoxCell B a k
    let kind := fun k => terminalMacroType footprint height depth (cell k)
    let prisms := fun k => tailPrismCells start (kind k) (cell k).finsetCells
    (∀ k i, (cell k).upper i - (cell k).lower i = (a : ℤ)) ∧
    (∀ k, 0 < kind k ∧ kind k ≤ height) ∧
    (∀ k, ((cell k).finsetCells ⊆ footprint ∧ kind k = height - depth) ∨
      (Disjoint (cell k).finsetCells footprint ∧ kind k = height)) ∧
    (Set.univ : Set (RegularBoxCellIndex B a)).PairwiseDisjoint prisms ∧
    (Finset.univ : Finset (RegularBoxCellIndex B a)).biUnion prisms =
      terminalTopPrefix start height depth B.finsetCells footprint := by
  classical
  let cell (k : RegularBoxCellIndex B a) := regularBoxCell B a k
  let kind (k : RegularBoxCellIndex B a) := terminalMacroType footprint height depth (cell k)
  let prisms (k : RegularBoxCellIndex B a) := tailPrismCells start (kind k) (cell k).finsetCells
  have hKind (k : RegularBoxCellIndex B a) :
      ((cell k).finsetCells ⊆ footprint ∧ kind k = height - depth) ∨
        (Disjoint (cell k).finsetCells footprint ∧ kind k = height) := by
    by_cases hin : (cell k).finsetCells ⊆ footprint
    · exact Or.inl ⟨hin, if_pos hin⟩
    · refine Or.inr ⟨Finset.disjoint_left.mpr ?_, if_neg hin⟩
      exact fun v hv hf => hin (hWhole k v hv hf)
  refine ⟨regularBoxCell_width_of_macro_multiple B a ha hSide, ?_, hKind, ?_, ?_⟩
  · intro k
    change 0 < kind k ∧ kind k ≤ height
    rcases hKind k with ⟨_, he⟩ | ⟨_, he⟩
    · rw [he]
      constructor <;> omega
    · rw [he]
      exact ⟨by omega, le_rfl⟩
  · intro k _ l _ hkl
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hd := regularBoxCells_pairwiseDisjoint B a ha hFat (Set.mem_univ k) (Set.mem_univ l) hkl
    exact Finset.disjoint_left.mp hd ((mem_tailPrismCells _ _ _ u).mp hu).2.2
      ((mem_tailPrismCells _ _ _ u).mp hv).2.2
  · change (Finset.univ : Finset (RegularBoxCellIndex B a)).biUnion prisms =
      terminalTopPrefix start height depth B.finsetCells footprint
    ext u
    let v : Site 2 := fun i => u i.succ
    constructor
    · intro hu
      obtain ⟨k, _, huk⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp huk
      rcases hKind k with ⟨hsub, he⟩ | ⟨hdisj, he⟩
      · exact Finset.mem_union_right _ ((mem_tailPrismCells _ _ _ u).mpr ⟨hl, he ▸ hh, hsub hv⟩)
      · have hvB := regularBoxCell_subset B a ha hFat k hv
        have hvF : v ∉ footprint := fun hF' => Finset.disjoint_left.mp hdisj hv hF'
        exact Finset.mem_union_left _ ((mem_tailPrismCells _ _ _ u).mpr
          ⟨hl, he ▸ hh, Finset.mem_sdiff.mpr ⟨hvB, hvF⟩⟩)
    · intro hu
      rcases Finset.mem_union.mp hu with hout | hin
      · obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp hout
        obtain ⟨hvB, hvF⟩ := Finset.mem_sdiff.mp hv
        obtain ⟨k, hk, _⟩ := existsUnique_regularBoxCell B a ha hFat v hvB
        obtain ⟨_, he⟩ := (hKind k).resolve_left (fun h => hvF (h.1 hk))
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, (mem_tailPrismCells _ _ _ u).mpr
          ⟨hl, he.symm ▸ hh, hk⟩⟩
      · obtain ⟨hl, hh, hvF⟩ := (mem_tailPrismCells _ _ _ u).mp hin
        obtain ⟨k, hk, _⟩ := existsUnique_regularBoxCell B a ha hFat v (hF hvF)
        have hWhole' := hWhole k v hk hvF
        have he : kind k = height - depth := if_pos hWhole'
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, (mem_tailPrismCells _ _ _ u).mpr
          ⟨hl, he.symm ▸ hh, hk⟩⟩

theorem terminalTopCarrier_macroWidth (F : HalfOpenLatticeBox 2) (a M : ℕ) (i : Fin 2) :
    (terminalTopCarrier a M F).upper i - (terminalTopCarrier a M F).lower i =
      ((a * (3 * M) : ℕ) : ℤ) := by
  dsimp only [terminalTopCarrier]
  push_cast
  ring

theorem terminalTopCarrier_macroGrid_whole (F : HalfOpenLatticeBox 2) (a M : ℕ)
    (ha : 0 < a) (hM : 0 < M)
    (hF : ∀ i, ∃ n : ℕ, n ≤ M ∧ F.upper i - F.lower i = ((a * n : ℕ) : ℤ)) :
    let C := terminalTopCarrier a M F
    ∀ k : RegularBoxCellIndex C a, ∀ v ∈ (regularBoxCell C a k).finsetCells,
      v ∈ F.finsetCells → (regularBoxCell C a k).finsetCells ⊆ F.finsetCells := by
  let C := terminalTopCarrier a M F
  obtain ⟨count, hn, hFgrid⟩ := terminalTopCarrier_macroGrid_footprint F a M ha hM hF
  have hWidth (i : Fin 2) : regularBoxWidth C i = a * (3 * M) := by
    simp only [regularBoxWidth, C, terminalTopCarrier_macroWidth, Int.toNat_natCast]
  have hQuot (i : Fin 2) : regularBoxWidth C i / a = 3 * M := by
    rw [hWidth, Nat.mul_div_cancel_left _ ha]
  have hlo (i : Fin 2) : (fun _ : Fin 2 => M) i ≤ regularBoxWidth C i / a := by
    rw [hQuot]
    change M ≤ 3 * M
    omega
  have hhi (i : Fin 2) : (fun i => M + count i) i ≤ regularBoxWidth C i / a := by
    rw [hQuot]
    have ht := hn i
    change M + count i ≤ 3 * M
    omega
  change ∀ k : RegularBoxCellIndex C a, ∀ v ∈ (regularBoxCell C a k).finsetCells,
    v ∈ F.finsetCells → (regularBoxCell C a k).finsetCells ⊆ F.finsetCells
  intro k v hv hfv
  have hf : v ∈ (regularBoxEnclosure C a (fun _ => M) (fun i => M + count i)).finsetCells :=
    hFgrid ▸ hfv
  have hsub := regularBoxCell_meets_enclosure_subset C a ha (fun _ => M) (fun i => M + count i) hlo hhi k
    ⟨v, Finset.mem_inter.mpr ⟨hv, hf⟩⟩
  exact hFgrid.symm ▸ hsub

set_option maxHeartbeats 800000 in
/-- The actual cap input is a finite inventory of disjoint macro squares
with literal types `height` and `height - depth p`. Its finite-region
charge is the sum of the physical input prisms in the original quotient. -/
theorem terminalCap_input_macroInventory_of_carriers {ι : Type}
    (ports : Finset ι) (Q : HalfOpenLatticeBox 2) (F C : ι → HalfOpenLatticeBox 2)
    (depth : ι → ℕ) (a height : ℕ) (start : ℤ)
    (ha : 0 < a) (hHeight : 0 < height)
    (hDepth : ∀ p ∈ ports, depth p < height)
    (hQ : ∀ i, ∃ n : ℕ, 0 < n ∧ Q.upper i - Q.lower i = ((a * n : ℕ) : ℤ))
    (hC : ∀ p ∈ ports, ∀ i, ∃ n : ℕ, 0 < n ∧ (C p).upper i - (C p).lower i = ((a * n : ℕ) : ℤ))
    (hFootSub : ∀ p ∈ ports, (F p).finsetCells ⊆ (C p).finsetCells)
    (hWholeFoot : ∀ p ∈ ports, ∀ k : RegularBoxCellIndex (C p) a,
      ∀ v ∈ (regularBoxCell (C p) a k).finsetCells, v ∈ (F p).finsetCells →
        (regularBoxCell (C p) a k).finsetCells ⊆ (F p).finsetCells)
    (hDisj : (ports : Set ι).PairwiseDisjoint (fun p => (C p).finsetCells))
    (hPatch : ∀ p ∈ ports, Disjoint Q.finsetCells (C p).finsetCells) :
    let input := terminalTopIncoming start height Q.finsetCells ports (fun p => (C p).finsetCells)
      (fun p => (F p).finsetCells) depth
    ∃ (κ : Type) (inventory : Finset κ) (piece : κ → HalfOpenLatticeBox 2) (kind : κ → ℕ),
      (∀ k ∈ inventory, ∀ i, (piece k).upper i - (piece k).lower i = (a : ℤ)) ∧
      (∀ k ∈ inventory, 0 < kind k ∧ kind k ≤ height) ∧
      (∀ k ∈ inventory, ((piece k).finsetCells ⊆ Q.finsetCells ∧ kind k = height) ∨
        ∃ p ∈ ports, (piece k).finsetCells ⊆ (C p).finsetCells ∧
          (((piece k).finsetCells ⊆ (F p).finsetCells ∧ kind k = height - depth p) ∨
            (Disjoint (piece k).finsetCells (F p).finsetCells ∧ kind k = height))) ∧
      (inventory : Set κ).PairwiseDisjoint (fun k => (piece k).finsetCells) ∧
      (inventory : Set κ).PairwiseDisjoint
        (fun k => tailPrismCells start (kind k) (piece k).finsetCells) ∧
      inventory.biUnion (fun k => tailPrismCells start (kind k) (piece k).finsetCells) = input ∧
      ∀ P : Finset (Box 3), finiteRegionCharge P input =
        ∑ k ∈ inventory, finiteRegionCharge P (tailPrismCells start (kind k) (piece k).finsetCells) := by
  classical
  let host (s : Option ↥ports) : HalfOpenLatticeBox 2 :=
    match s with | none => Q | some p => C p.val
  let foot (s : Option ↥ports) : Finset (Site 2) :=
    match s with | none => ∅ | some p => (F p.val).finsetCells
  let dep (s : Option ↥ports) : ℕ := match s with | none => 0 | some p => depth p.val
  let idx (s : Option ↥ports) := RegularBoxCellIndex (host s) a
  let κ := Σ s : Option ↥ports, idx s
  let inventory : Finset κ := Finset.univ
  let piece (k : κ) := regularBoxCell (host k.1) a k.2
  let kind (k : κ) := terminalMacroType (foot k.1) height (dep k.1) (piece k)
  let prism (k : κ) := tailPrismCells start (kind k) (piece k).finsetCells
  let input := terminalTopIncoming start height Q.finsetCells ports
    (fun p => (C p).finsetCells) (fun p => (F p).finsetCells) depth
  have hHost (s : Option ↥ports) (i : Fin 2) :
      ∃ n : ℕ, 0 < n ∧ (host s).upper i - (host s).lower i = ((a * n : ℕ) : ℤ) := by
    cases s with
    | none => exact hQ i
    | some p => exact hC p.val p.property i
  have hFat (s : Option ↥ports) (i : Fin 2) : (a : ℤ) ≤ (host s).upper i - (host s).lower i := by
    obtain ⟨n, hn, he⟩ := hHost s i
    rw [he]
    exact_mod_cast (show a ≤ a * n by
      simpa only [mul_one] using Nat.mul_le_mul_left a (show 1 ≤ n from hn))
  have hDep (s : Option ↥ports) : dep s < height := by
    cases s with
    | none => exact hHeight
    | some p => exact hDepth p.val p.property
  have hFoot (s : Option ↥ports) : foot s ⊆ (host s).finsetCells := by
    cases s with
    | none => exact Finset.empty_subset _
    | some p => exact hFootSub p.val p.property
  have hWhole (s : Option ↥ports) : ∀ k : idx s, ∀ v ∈ (regularBoxCell (host s) a k).finsetCells,
      v ∈ foot s → (regularBoxCell (host s) a k).finsetCells ⊆ foot s := by
    cases s with
    | none => intro k v _ hv; exact (Finset.notMem_empty v hv).elim
    | some p => exact hWholeFoot p.val p.property
  have hLocal (s : Option ↥ports) := terminalTopPrefix_macroGrid (host s) (foot s) a height (dep s)
    ha (hDep s) (hFat s) (fun i => let ⟨n, _, he⟩ := hHost s i; ⟨n, he⟩) (hFoot s) (hWhole s) start
  have hHostDisj {s t : Option ↥ports} (hne : s ≠ t) :
      Disjoint (host s).finsetCells (host t).finsetCells := by
    cases s with
    | none =>
      cases t with
      | none => exact (hne rfl).elim
      | some q => exact hPatch q.val q.property
    | some p =>
      cases t with
      | none => exact (hPatch p.val p.property).symm
      | some q =>
        have hne' : p.val ≠ q.val := fun he => hne (congrArg some (Subtype.ext he))
        exact hDisj p.property q.property hne'
  have hBaseDisj : (inventory : Set κ).PairwiseDisjoint (fun k => (piece k).finsetCells) := by
    rintro ⟨s, k⟩ _ ⟨t, l⟩ _ hne
    by_cases he : s = t
    · subst t
      exact regularBoxCells_pairwiseDisjoint (host s) a ha (hFat s) (Set.mem_univ k) (Set.mem_univ l)
        (fun h => hne (by cases h; rfl))
    · apply Finset.disjoint_left.mpr
      intro u hu hv
      exact Finset.disjoint_left.mp (hHostDisj he)
        (regularBoxCell_subset (host s) a ha (hFat s) k hu)
        (regularBoxCell_subset (host t) a ha (hFat t) l hv)
  have hPrismDisj : (inventory : Set κ).PairwiseDisjoint prism := by
    intro k hk l hl hkl
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hBaseDisj hk hl hkl)
      ((mem_tailPrismCells _ _ _ u).mp hu).2.2 ((mem_tailPrismCells _ _ _ u).mp hv).2.2
  have hCover (s : Option ↥ports) :
      (Finset.univ : Finset (idx s)).biUnion (fun k => prism ⟨s, k⟩) =
        terminalTopPrefix start height (dep s) (host s).finsetCells (foot s) := (hLocal s).2.2.2.2
  have hNone : terminalTopPrefix start height (dep none) (host none).finsetCells (foot none) =
      tailPrismCells start height Q.finsetCells := by
    ext u
    simp [dep, host, foot, terminalTopPrefix, mem_tailPrismCells]
  have hEq : inventory.biUnion prism = input := by
    ext u
    constructor
    · intro hu
      obtain ⟨⟨s, k⟩, _, hu⟩ := Finset.mem_biUnion.mp hu
      have hx : u ∈ (Finset.univ : Finset (idx s)).biUnion (fun k => prism ⟨s, k⟩) :=
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hu⟩
      rw [hCover s] at hx
      cases s with
      | none =>
        rw [hNone] at hx
        exact Finset.mem_union_left _ hx
      | some p => exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.val, p.property, hx⟩)
    · intro hu
      have hlift (s : Option ↥ports) (hs : u ∈ terminalTopPrefix start height (dep s) (host s).finsetCells (foot s)) :
          u ∈ inventory.biUnion prism := by
        rw [← hCover s] at hs
        obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hs
        exact Finset.mem_biUnion.mpr ⟨⟨s, k⟩, Finset.mem_univ _, hk⟩
      rcases Finset.mem_union.mp hu with hq | hports
      · exact hlift none (hNone.symm ▸ hq)
      · obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hports
        exact hlift (some ⟨p, hp⟩) hx
  refine ⟨κ, inventory, piece, kind, ?_, ?_, ?_, hBaseDisj, hPrismDisj, hEq, ?_⟩
  · rintro ⟨s, k⟩ _ i
    exact (hLocal s).1 k i
  · rintro ⟨s, k⟩ _
    exact (hLocal s).2.1 k
  · rintro ⟨s, k⟩ _
    have hsub := regularBoxCell_subset (host s) a ha (hFat s) k
    cases s with
    | none =>
      apply Or.inl
      refine ⟨hsub, ?_⟩
      simp [kind, terminalMacroType, dep]
    | some p =>
      exact Or.inr ⟨p.val, p.property, hsub, (hLocal (some p)).2.2.1 k⟩
  · intro P
    change finiteRegionCharge P input = ∑ k ∈ inventory, finiteRegionCharge P (prism k)
    rw [← hEq]
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hPrismDisj

set_option maxHeartbeats 800000 in
/-- The actual cap input is a finite inventory of disjoint macro squares
with literal types `height` and `height - depth p`. Its finite-region
charge is the sum of the physical input prisms in the original quotient. -/
theorem terminalCap_input_macroInventory {ι : Type}
    (ports : Finset ι) (Q : HalfOpenLatticeBox 2) (F : ι → HalfOpenLatticeBox 2)
    (depth : ι → ℕ) (a M height : ℕ) (start : ℤ)
    (ha : 0 < a) (hM : 0 < M) (hHeight : 0 < height)
    (hDepth : ∀ p ∈ ports, depth p < height)
    (hQ : ∀ i, ∃ n : ℕ, 0 < n ∧ Q.upper i - Q.lower i = ((a * n : ℕ) : ℤ))
    (hF : ∀ p ∈ ports, ∀ i, ∃ n : ℕ, n ≤ M ∧ (F p).upper i - (F p).lower i = ((a * n : ℕ) : ℤ))
    (hDisj : (ports : Set ι).PairwiseDisjoint (fun p => (terminalTopCarrier a M (F p)).finsetCells))
    (hPatch : ∀ p ∈ ports, Disjoint Q.finsetCells (terminalTopCarrier a M (F p)).finsetCells) :
    let C := fun p => terminalTopCarrier a M (F p)
    let input := terminalTopIncoming start height Q.finsetCells ports (fun p => (C p).finsetCells)
      (fun p => (F p).finsetCells) depth
    ∃ (κ : Type) (inventory : Finset κ) (piece : κ → HalfOpenLatticeBox 2) (kind : κ → ℕ),
      (∀ k ∈ inventory, ∀ i, (piece k).upper i - (piece k).lower i = (a : ℤ)) ∧
      (∀ k ∈ inventory, 0 < kind k ∧ kind k ≤ height) ∧
      (∀ k ∈ inventory, ((piece k).finsetCells ⊆ Q.finsetCells ∧ kind k = height) ∨
        ∃ p ∈ ports, (piece k).finsetCells ⊆ (C p).finsetCells ∧
          (((piece k).finsetCells ⊆ (F p).finsetCells ∧ kind k = height - depth p) ∨
            (Disjoint (piece k).finsetCells (F p).finsetCells ∧ kind k = height))) ∧
      (inventory : Set κ).PairwiseDisjoint (fun k => (piece k).finsetCells) ∧
      (inventory : Set κ).PairwiseDisjoint
        (fun k => tailPrismCells start (kind k) (piece k).finsetCells) ∧
      inventory.biUnion (fun k => tailPrismCells start (kind k) (piece k).finsetCells) = input ∧
      ∀ P : Finset (Box 3), finiteRegionCharge P input =
        ∑ k ∈ inventory, finiteRegionCharge P (tailPrismCells start (kind k) (piece k).finsetCells) := by
  apply terminalCap_input_macroInventory_of_carriers ports Q F (fun p => terminalTopCarrier a M (F p))
    depth a height start ha hHeight hDepth hQ _ _ _ hDisj hPatch
  · exact fun p _ i => ⟨3 * M, by omega, terminalTopCarrier_macroWidth (F p) a M i⟩
  · intro p hp
    have hBounds (i : Fin 2) : 0 ≤ (F p).upper i - (F p).lower i ∧
        (F p).upper i - (F p).lower i ≤ ((a * M : ℕ) : ℤ) := by
      obtain ⟨n, hn, he⟩ := hF p hp i
      rw [he]
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.mul_le_mul_left a hn⟩
    exact (terminalTopCarrier_spec a M (F p) hBounds).1.finsetCells_subset
  · exact fun p hp => terminalTopCarrier_macroGrid_whole (F p) a M ha hM (hF p hp)

end ContinuousRectangleTilings
