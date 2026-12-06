import Theorems.RectangleTilingsWholeFingerGroupedOutlets
import Theorems.RectangleTilingsPrivateCollectorBulk

/-! One common collector handles original physical sources and fixed cap
packet groups together. Actual ambient contacts use the whole-source chart;
there is no second wrapper or bound on already routed native arms. -/

set_option autoImplicit false
set_option maxHeartbeats 7200000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_positiveWholeGroupedCollector_three {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldCount oldBound : ℕ, ∃ _K oldFat oldClear : ℕ, 0 < oldFat ∧ 0 < oldClear ∧
      ∀ N : ℕ, ∃ mesh : ℕ+, (M : ℕ) ∣ (mesh : ℕ) ∧
      ∀ {κ ι : Type} [Fintype κ] {ambient : HalfOpenLatticeBox 3}
        {physical room : κ → HalfOpenLatticeBox 3} {roomBound capDepth normalPeriod : ℕ} {lo hi phase : ℤ}
        (_G : RawWholeFingerGeometry mesh roomBound capDepth ambient physical room lo hi phase normalPeriod)
        {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
        {rodCount gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
        (_S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
          (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
          N rodCount mesh (wholeFingerWidth roomBound mesh capDepth) mesh gap margin length q y level spineY),
      (mesh : ℕ) ≤ length → (mesh : ℕ) ≤ gap → ambient.lower 0 ≤ lo → hi ≤ ambient.upper 0 →
      ∀ (oldN : κ → ℕ) (old : ∀ i, Fin (oldN i) → HalfOpenLatticeBox 3),
      (∀ i, oldN i ≤ oldCount) → (∀ i p, (old i p).IsNestedIn (physical i)) →
      (∀ i p j, (physical i).lower j = ambient.lower j → (old i p).lower j = (physical i).lower j) →
      (∀ i p j, (physical i).upper j = ambient.upper j → (old i p).upper j = (physical i).upper j) →
      (∀ i p j, (minimum : ℤ) ≤ (old i p).upper j - (old i p).lower j ∧
        (old i p).upper j - (old i p).lower j ≤ (oldBound : ℤ)) →
      (∀ i, Pairwise fun p r => (old i p).SeparatedBy (old i r) (oldClear : ℤ)) →
      let arena := PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room)
        (nativeRoomHeight room) level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
        (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY
      let holes := Finset.univ.biUnion fun i => Finset.univ.biUnion fun p => (old i p).finsetCells
      finiteRegionCharge P (arena \ holes) = 0 → FiniteRegionTiling P (arena \ holes) := by
  classical
  obtain ⟨Dn, hDn, nativeInit⟩ := hP.exists_wholeFingerGroupedOutlets_three
  obtain ⟨Db, hDb, bulkInit⟩ := hP.exists_privateCollectorBulk_three
  refine ⟨Dn + Db + 1, by omega, fun M hM hDM => ?_⟩
  obtain ⟨mn, hmn, nativeInit⟩ := nativeInit M hM (by omega)
  obtain ⟨mb, hmb, bulkInit⟩ := bulkInit M hM (by omega)
  let minimum := mn + mb + 1
  refine ⟨minimum, by dsimp [minimum]; omega, fun a ha haM oldCount oldBound => ?_⟩
  have han : mn ≤ a := by dsimp [minimum] at ha; omega
  have hab : mb ≤ a := by dsimp [minimum] at ha; omega
  obtain ⟨K, oldFat, oldClear, hOldFat, hOldClear, nativeInit⟩ := nativeInit a han haM oldCount oldBound
  refine ⟨K, oldFat, oldClear, hOldFat, hOldClear, fun N => ?_⟩
  obtain ⟨bulkFat, bulkClear, hBulkFat, hBulkClear, bulkInit⟩ := bulkInit a N K hab
  let packetGap := oldClear + bulkClear + 1
  let packetHeight := a * (M : ℕ) + packetGap
  let span := 2 * (a * (M : ℕ) + packetGap) + 2 * packetGap + K * (a * (M : ℕ) + M + packetGap)
  let size := oldFat + oldClear + bulkFat + packetHeight + span + 1
  let meshNat := (M : ℕ) * (size + 1)
  have hSize : size ≤ meshNat := (Nat.le_succ size).trans (Nat.le_mul_of_pos_left (size + 1) M.pos)
  have hMeshPos : 0 < meshNat := Nat.mul_pos M.pos (Nat.succ_pos _)
  let mesh : ℕ+ := ⟨meshNat, hMeshPos⟩
  have hOldFatMesh : oldFat ≤ (mesh : ℕ) := by change oldFat ≤ meshNat; dsimp [size] at hSize; omega
  have hOldClearMesh : oldClear ≤ (mesh : ℕ) := by change oldClear ≤ meshNat; dsimp [size] at hSize; omega
  have hBulkFatMesh : bulkFat ≤ (mesh : ℕ) := by change bulkFat ≤ meshNat; dsimp [size] at hSize; omega
  have hPacketMesh : packetHeight ≤ (mesh : ℕ) := by change packetHeight ≤ meshNat; dsimp [size] at hSize; omega
  have hSpanMesh : span ≤ (mesh : ℕ) := by change span ≤ meshNat; dsimp [size] at hSize; omega
  have hOldGap : oldClear ≤ packetGap := by dsimp [packetGap]; omega
  have hBulkGap : bulkClear ≤ packetGap := by dsimp [packetGap]; omega
  refine ⟨mesh, dvd_mul_right (M : ℕ) (size + 1), ?_⟩
  intro κ ι _ ambient physical room roomBound capDepth normalPeriod lo hi phase G J R normal own
    rodCount gap margin length q y level spineY S hLength hGap hLo hHi oldN old hCount hNested
    hLower hUpper hWidth hSep arena holes hWhole
  choose X hX using fun i : κ => nativeInit packetGap packetHeight mesh hOldGap le_rfl hOldFatMesh
    hOldClearMesh hPacketMesh hSpanMesh G S hGap hLo hHi oldN old hCount hNested hLower hUpper
    (fun i p j => ⟨(Int.ofNat_le.mpr (show mn ≤ minimum by dsimp [minimum]; omega)).trans (hWidth i p j).1,
      (hWidth i p j).2⟩) hSep i (decide (level + (length : ℤ) ≤ nativeRoomStart room i))
  have hPositiveHeight (i : κ) : 0 < nativeRoomHeight room i := by
    have hh := G.fat i 0
    rw [← G.source_height_cast i] at hh
    exact_mod_cast mesh.pos.trans_le (Int.ofNat_le.mp hh)
  have hOutputHeight (i : κ) : (X i).height ≤ gap := by
    rw [(hX i).2.2.2.1]
    exact hPacketMesh.trans hGap
  obtain ⟨hOutput, hOutputPair, hBulk⟩ := bulkInit mesh packetGap hBulkFatMesh hBulkGap S X
    hPositiveHeight hLength hGap (fun i => (hX i).2.1) (fun i => (hX i).2.2.1)
    hOutputHeight (fun i => (hX i).2.2.2.2.1)
  have hOldSub (i : κ) : (Finset.univ.biUnion fun p => (old i p).finsetCells) ⊆
      PrivateWrapper.localArena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room) i := by
    intro u hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
    have hn := (hNested i p).finsetCells_subset hp
    have hRoom := (G.contains i).finsetCells_subset hn
    have hOrder : ∀ i, (room i).lower 0 ≤ (room i).upper 0 := fun i => (G.inside i 0).2.1
    rw [← nativeRoom_prism_eq room hOrder i, ← tailPrismCells_box] at hRoom
    obtain ⟨hl, hh, ht⟩ := (mem_tailPrismCells _ _ _ u).mp hRoom
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh,
      TerminalEscapes.piece_subset_cells mesh (nativeRoomBase room i) (q i) (y i) 0
        (TerminalEscapes.source_mem mesh (nativeRoomBase room i) (y i) ht)⟩
  exact S.close_groupedNativeBranches X (fun i => Finset.univ.biUnion fun p => (old i p).finsetCells)
    hOldSub (fun i => (hX i).2.2.2.2.2.1) hOutput hOutputPair hBulk hWhole

end ContinuousRectangleTilings
