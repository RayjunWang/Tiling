import Theorems.RectangleTilingsPrivateCollectorGridEdges

/-! The private collector mesh can respect any previously chosen lateral
alignment, without altering the original packet period or baseline. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition

theorem TwoAxisCondition.exists_alignedPrivateCollector_edges_three {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldCount oldBound : ℕ, ∃ _K oldFat oldClear : ℕ, 0 < oldFat ∧ 0 < oldClear ∧
      ∀ N : ℕ, ∀ alignment : ℕ+, ∃ mesh : ℕ+, (M : ℕ) ∣ (mesh : ℕ) ∧ (alignment : ℕ) ∣ (mesh : ℕ) ∧
      ∀ {κ ι : Type} [Fintype κ] {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
        {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
        {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {rodCount width gap margin length : ℕ}
        {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
        (_S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase
          N rodCount mesh width mesh gap margin length q y level spineY),
      ∀ left right : ℤ, (mesh : ℤ) ≤ right - left →
      (∀ i, left ≤ q i 0 ∧ q i 0 + (mesh : ℤ) ≤ right) →
      (∀ i, (mesh : ℕ) ≤ height i) → (mesh : ℕ) ≤ length → (mesh : ℕ) ≤ gap →
      (∀ i v, v ∈ live mesh (T i) (q i) (y i) → ∀ j,
        (mesh : ℤ) ≤ (primitive mesh (T i) (q i) (y i) v).upper j - (primitive mesh (T i) (q i) (y i) v).lower j) →
      ∀ (oldN : κ → ℕ) (old : ∀ i, Fin (oldN i) → HalfOpenLatticeBox 3),
      (∀ i, oldN i ≤ oldCount) → (∀ i p, (old i p).IsNestedIn (tailPrismBox (start i) (height i) (T i))) →
      (∀ i p j, (minimum : ℤ) ≤ (old i p).upper j - (old i p).lower j ∧
        (old i p).upper j - (old i p).lower j ≤ (oldBound : ℤ)) →
      (∀ i p, (old i p).lower 0 = start i ∨ (oldClear : ℤ) ≤ (old i p).lower 0 - start i) →
      (∀ i p, (old i p).upper 0 = start i + (height i : ℤ) ∨
        (oldClear : ℤ) ≤ start i + (height i : ℤ) - (old i p).upper 0) →
      (∀ i p j, (oldClear : ℤ) ≤ (old i p).lower j.succ - (T i).lower j ∧
        (oldClear : ℤ) ≤ (T i).upper j - (old i p).upper j.succ) →
      (∀ i, Pairwise fun p r => (old i p).SeparatedBy (old i r) (oldClear : ℤ)) →
      let arena := PrivateWrapper.arena mesh T q y start height level length
        left right spineY
      let holes := Finset.univ.biUnion fun i => Finset.univ.biUnion fun p => (old i p).finsetCells
      finiteRegionCharge P (arena \ holes) = 0 → FiniteRegionTiling P (arena \ holes) := by
  classical
  obtain ⟨Dn, hDn, nativeInit⟩ := hP.exists_oneSidedNativeOutlets_three
  obtain ⟨Db, hDb, bulkInit⟩ := hP.exists_privateCollectorBulk_edges_three
  refine ⟨Dn + Db + 1, by omega, fun M hM hDM => ?_⟩
  obtain ⟨mn, hmn, nativeInit⟩ := nativeInit M hM (by omega)
  obtain ⟨mb, hmb, bulkInit⟩ := bulkInit M hM (by omega)
  let minimum := mn + mb + 1
  refine ⟨minimum, by dsimp [minimum]; omega, fun a ha haM oldCount oldBound => ?_⟩
  have han : mn ≤ a := by dsimp [minimum] at ha; omega
  have hab : mb ≤ a := by dsimp [minimum] at ha; omega
  obtain ⟨K, oldFat, oldClear, hOldFat, hOldClear, nativeInit⟩ := nativeInit a han haM oldCount oldBound
  refine ⟨K, oldFat, oldClear, hOldFat, hOldClear, fun N alignment => ?_⟩
  obtain ⟨bulkFat, bulkClear, hBulkFat, hBulkClear, bulkInit⟩ := bulkInit a N K hab
  let packetGap := oldClear + bulkClear + 1
  let packetHeight := a * (M : ℕ) + packetGap
  let span := 2 * (a * (M : ℕ) + packetGap) + 2 * packetGap + K * (a * (M : ℕ) + M + packetGap)
  let size := oldFat + bulkFat + packetHeight + span + 1
  let meshNat := (M : ℕ) * ((alignment : ℕ) * (size + 1))
  have hAlignSize : size + 1 ≤ (alignment : ℕ) * (size + 1) := Nat.le_mul_of_pos_left _ alignment.pos
  have hSize : size ≤ meshNat := (Nat.le_succ size).trans
    (hAlignSize.trans (Nat.le_mul_of_pos_left _ M.pos))
  have hMeshPos : 0 < meshNat := Nat.mul_pos M.pos (Nat.mul_pos alignment.pos (Nat.succ_pos _))
  let mesh : ℕ+ := ⟨meshNat, hMeshPos⟩
  have hOldFatMesh : oldFat ≤ (mesh : ℕ) := by change oldFat ≤ meshNat; dsimp [size] at hSize; omega
  have hBulkFatMesh : bulkFat ≤ (mesh : ℕ) := by change bulkFat ≤ meshNat; dsimp [size] at hSize; omega
  have hPacketMesh : packetHeight ≤ (mesh : ℕ) := by change packetHeight ≤ meshNat; dsimp [size] at hSize; omega
  have hSpanMesh : span ≤ (mesh : ℕ) := by change span ≤ meshNat; dsimp [size] at hSize; omega
  have hOldGap : oldClear ≤ packetGap := by dsimp [packetGap]; omega
  have hBulkGap : bulkClear ≤ packetGap := by dsimp [packetGap]; omega
  refine ⟨mesh, dvd_mul_right (M : ℕ) ((alignment : ℕ) * (size + 1)), ?_, ?_⟩
  · change (alignment : ℕ) ∣ (M : ℕ) * ((alignment : ℕ) * (size + 1))
    exact ⟨(M : ℕ) * (size + 1), by ring⟩
  intro κ ι _ J T R normal own start height B lower upper phase rodCount width gap margin length
    q y level spineY S left right hSpineWidth hColumnRange hHeight hLength hGap hLive oldN old hCount hNested hOldWidth hLower hUpper hLateral hSep
    arena holes hWhole
  have hPositiveHeight (i : κ) : 0 < height i := mesh.pos.trans_le (hHeight i)
  have hSourceClear (i : κ) : (T i).upper 0 + (mesh : ℤ) ≤ q i 0 ∨
      q i 0 + (mesh : ℤ) + mesh ≤ (T i).lower 0 := by
    have hh := S.native.terminalClear i (Finset.mem_univ _) i (Finset.mem_univ _) 0
    have hg := Int.ofNat_le.mpr hGap
    rcases hh with hh | hh
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  choose X hX using fun i : κ => nativeInit packetGap packetHeight mesh hOldGap le_rfl hOldFatMesh hSpanMesh
    (T i) (q i) (y i) (start i) (height i) (hHeight i) (S.sourceFat i) (hSourceClear i) (hLive i)
    (oldN i) (old i) (hCount i) (hNested i)
    (fun p j => ⟨(Int.ofNat_le.mpr (show mn ≤ minimum by dsimp [minimum]; omega)).trans (hOldWidth i p j).1,
      (hOldWidth i p j).2⟩) (hLower i) (hUpper i) (hLateral i) (hSep i)
    (decide (level + (length : ℤ) ≤ start i))
  have hOutputHeight (i : κ) : (X i).height ≤ gap := by
    rw [(hX i).2.2.2.1]
    exact hPacketMesh.trans hGap
  obtain ⟨hOutput, hOutputPair, hBulk⟩ := bulkInit mesh packetGap hBulkFatMesh hBulkGap S X left right hSpineWidth hColumnRange
    hPositiveHeight hLength hGap (fun i => (hX i).2.1) (fun i => (hX i).2.2.1)
    hOutputHeight (fun i => (hX i).2.2.2.2.1)
  have hOldSub (i : κ) : (Finset.univ.biUnion fun p => (old i p).finsetCells) ⊆
      PrivateWrapper.localArena mesh T q y start height i := by
    intro u hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
    have hn := (hNested i p).finsetCells_subset hp
    rw [← tailPrismCells_box] at hn
    obtain ⟨hl, hh, ht⟩ := (mem_tailPrismCells _ _ _ u).mp hn
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh,
      piece_subset_cells mesh (T i) (q i) (y i) 0 (source_mem mesh (T i) (y i) ht)⟩
  exact S.close_groupedNativeBranches_edges left right X (fun i => Finset.univ.biUnion fun p => (old i p).finsetCells)
    hOldSub (fun i => (hX i).2.2.2.2.2.1) hOutput hOutputPair hBulk hWhole

end ContinuousRectangleTilings

