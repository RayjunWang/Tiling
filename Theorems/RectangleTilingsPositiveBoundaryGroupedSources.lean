import Theorems.RectangleTilingsGroupedBoundaryRoomPlacement
import Theorems.RectangleTilingsPositiveGroupedTargetExterior

/-! The actual grouped input configuration at the two movie faces is
positively filled. Native room placement, local fillers, outgoing packets
and the common positive bulk are all constructed, preserving every input. -/

set_option autoImplicit false
set_option maxHeartbeats 11500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours ProjectedRodExterior
open scoped Classical

theorem TwoAxisCondition.exists_positiveBoundaryGroupedSources_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldCount oldBound : ℕ, ∃ K oldFat oldClear : ℕ, 0 < oldFat ∧ 0 < oldClear ∧
    ∀ nativeCount carrierCount : ℕ, ∃ fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
    ∀ (packetGap packetHeight C frameBound : ℕ) (mesh : ℕ+),
    oldClear ≤ packetGap → clear ≤ packetGap → a * M + packetGap ≤ packetHeight →
    packetHeight ≤ C → 27 * fat < C → oldFat ≤ mesh →
    2 * (a * M + packetGap) + 2 * packetGap + K * (a * M + M + packetGap) ≤ mesh →
    oldBound + oldClear ≤ mesh → frameBound + 8 * C ≤ mesh →
    ∀ {V ι : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3)
      (I J : Finset ι) (foreign : ι → HalfOpenLatticeBox 3)
      (F : ↥J → HalfOpenLatticeBox 2) (upper : ↥J → Bool)
      (oldN : ↥J → ℕ) (old : ∀ r, Fin (oldN r) → HalfOpenLatticeBox 3),
    J ⊆ I → Fintype.card V ≤ nativeCount → I.card ≤ carrierCount →
    (∀ j : Fin 2, ((5 * (mesh : ℕ) + 8 * C : ℕ) : ℤ) ≤ B.upper j.succ - B.lower j.succ) →
    ((2 * (mesh : ℕ) + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0 →
    (∀ v, HasRegularEndpoints B C (W v)) →
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))) →
    (B.finsetCells \ Finset.univ.biUnion (fun v => (W v).finsetCells)).Nonempty →
    (∀ r ∈ I \ J, (foreign r).IsNestedIn B) →
    (∀ r ∈ I \ J, ∀ j, (C : ℤ) ≤ (foreign r).upper j - (foreign r).lower j) →
    (∀ r ∈ I \ J, NonspanningTwo B (foreign r)) →
    (∀ r ∈ I \ J, ∀ j, (foreign r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (foreign r).lower j - B.lower j) →
    (∀ r ∈ I \ J, ∀ j, (foreign r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (foreign r).upper j) →
    (((I \ J : Finset ι) : Set ι).Pairwise fun r t => (foreign r).SeparatedBy (foreign t) (6 * (C : ℤ) + 1)) →
    (∀ r ∈ I \ J, ∀ v, (foreign r).SeparatedBy (W v) (3 * (C : ℤ) + 1)) →
    (∀ r, (F r).IsNestedIn (tailLatticeBox B)) →
    (∀ r j, (F r).upper j - (F r).lower j ≤ (frameBound : ℤ)) →
    (Pairwise fun r s => upper r = upper s → (F r).SeparatedBy (F s) (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1)) →
    (∀ s r, r ∈ I \ J → (F s).SeparatedBy (tailLatticeBox (foreign r)) (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1)) →
    (∀ s v, (F s).SeparatedBy (tailLatticeBox (W v)) (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1)) →
    (∀ r, oldN r ≤ oldCount) →
    (∀ r j, (old r j).IsNestedIn B) →
    (∀ r j, if upper r then (old r j).upper 0 = B.upper 0 else (old r j).lower 0 = B.lower 0) →
    (∀ r j k, (minimum : ℤ) ≤ (old r j).upper k - (old r j).lower k ∧
      (old r j).upper k - (old r j).lower k ≤ (oldBound : ℤ)) →
    (∀ r j k, (oldClear : ℤ) ≤ (old r j).lower k.succ - (F r).lower k ∧
      (oldClear : ℤ) ≤ (F r).upper k - (old r j).upper k.succ) →
    (∀ r, Pairwise fun j k => (old r j).SeparatedBy (old r k) (oldClear : ℤ)) →
    let reserved := (Finset.univ.biUnion fun v => (W v).finsetCells) ∪ (I \ J).biUnion fun r => (foreign r).finsetCells
    let holes := Finset.univ.biUnion fun r => Finset.univ.biUnion fun j => (old r j).finsetCells
    finiteRegionCharge P (B.finsetCells \ (reserved ∪ holes)) = 0 →
    FiniteRegionTiling P (B.finsetCells \ (reserved ∪ holes)) := by
  classical
  obtain ⟨Dn, hDn, nativeInit⟩ := hP.exists_bidirectionalGroupedNativeOutlets_three
  obtain ⟨Db, hDb, bulkInit⟩ := hP.exists_positiveCentralReceiverExterior_three
  refine ⟨Dn + Db + 1, by omega, fun M hM hDM => ?_⟩
  obtain ⟨mn, hmn, nativeInit⟩ := nativeInit M hM (by omega)
  obtain ⟨mb, hmb, bulkInit⟩ := bulkInit M hM (by omega)
  let minimum := mn + mb + 1
  refine ⟨minimum, by dsimp [minimum]; omega, fun a ha haM oldCount oldBound => ?_⟩
  have han : mn ≤ a := by dsimp [minimum] at ha; omega
  have hab : mb ≤ a := by dsimp [minimum] at ha; omega
  obtain ⟨K, oldFat, oldClear, hOldFat, hOldClear, nativeInit⟩ := nativeInit a han haM oldCount oldBound
  refine ⟨K, oldFat, oldClear, hOldFat, hOldClear, fun nativeCount carrierCount => ?_⟩
  obtain ⟨fat, clear, hFat, hClear, bulkInit⟩ := bulkInit a K nativeCount carrierCount hab
  refine ⟨fat, clear, hFat, hClear, ?_⟩
  intro packetGap packetHeight C frameBound mesh hOldGap hGap hPacketHeight hPacketC hCoarse hOldMesh hSpan hOldFits hFrameFits
    V ι inst B W I J foreign F upper oldN old hJI hNV hNR hLateral hMovie hRegular hConnected hNE
    hForeignNest hForeignInner hForeignNS hForeignLower hForeignUpper hForeignPair hForeignAvoid
    hFrameNest hFrameWidth hFramePair hFrameForeign hFrameW hCount hOldNest hOldFace hOldWidth hOldLateral hOldSep
    reserved holes hWhole
  obtain ⟨p, backwards, G, hNativePair, hNativeNS⟩ :=
    exists_simultaneous_boundaryNativeRooms C mesh frameBound mesh.pos B F upper hFrameNest hFrameWidth hFrameFits
      hLateral hMovie hFramePair
  let node (r : ↥J) := bidirectionalNativeRoom mesh (p r) (backwards r) (boundaryNativeStart B mesh (upper r)) mesh
  let R (r : ι) := if hr : r ∈ J then node ⟨r, hr⟩ else foreign r
  have hSource (r : ↥J) : R r = node r := by simp [R]
  have hForeign (r : ι) (hr : r ∉ J) : R r = foreign r := by simp [R, hr]
  have hCMesh : C ≤ (mesh : ℕ) := by omega
  have hCz := Int.ofNat_le.mpr hCMesh
  have hNodeInner (r : ↥J) (j : Fin 3) : (C : ℤ) ≤ (node r).upper j - (node r).lower j := by
    have hw := (G r).widths j
    change (node r).upper j - (node r).lower j = _ at hw
    split_ifs at hw <;> omega
  have hRInside (r : ι) (hr : r ∈ I) : (R r).IsNestedIn B := by
    by_cases hj : r ∈ J
    · rw [hSource ⟨r, hj⟩]
      exact (G ⟨r, hj⟩).inside
    · rw [hForeign r hj]
      exact hForeignNest r (Finset.mem_sdiff.mpr ⟨hr, hj⟩)
  have hRInner (r : ι) (hr : r ∈ I) (j : Fin 3) : (C : ℤ) ≤ (R r).upper j - (R r).lower j := by
    by_cases hj : r ∈ J
    · rw [hSource ⟨r, hj⟩]
      exact hNodeInner ⟨r, hj⟩ j
    · rw [hForeign r hj]
      exact hForeignInner r (Finset.mem_sdiff.mpr ⟨hr, hj⟩) j
  have hRNS (r : ι) (hr : r ∈ I) : NonspanningTwo B (R r) := by
    by_cases hj : r ∈ J
    · rw [hSource ⟨r, hj⟩]
      exact hNativeNS ⟨r, hj⟩
    · rw [hForeign r hj]
      exact hForeignNS r (Finset.mem_sdiff.mpr ⟨hr, hj⟩)
  have hRLower (r : ι) (hr : r ∈ I) (j : Fin 3) : (R r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (R r).lower j - B.lower j := by
    by_cases hj : r ∈ J
    · rw [hSource ⟨r, hj⟩]
      exact (G ⟨r, hj⟩).lower_clear j
    · rw [hForeign r hj]
      exact hForeignLower r (Finset.mem_sdiff.mpr ⟨hr, hj⟩) j
  have hRUpper (r : ι) (hr : r ∈ I) (j : Fin 3) : (R r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (R r).upper j := by
    by_cases hj : r ∈ J
    · rw [hSource ⟨r, hj⟩]
      exact (G ⟨r, hj⟩).upper_clear j
    · rw [hForeign r hj]
      exact hForeignUpper r (Finset.mem_sdiff.mpr ⟨hr, hj⟩) j
  have hRPair : (I : Set ι).Pairwise fun r s => (R r).SeparatedBy (R s) (6 * (C : ℤ) + 1) := by
    intro r hr s hs hrs
    by_cases hj : r ∈ J <;> by_cases hk : s ∈ J
    · rw [hSource ⟨r, hj⟩, hSource ⟨s, hk⟩]
      exact hNativePair (fun h => hrs (congrArg Subtype.val h))
    · rw [hSource ⟨r, hj⟩, hForeign s hk]
      exact (G ⟨r, hj⟩).separated_of_lateral_guard (by
        simpa only [add_assoc] using hFrameForeign ⟨r, hj⟩ s (Finset.mem_sdiff.mpr ⟨hs, hk⟩))
    · rw [hForeign r hj, hSource ⟨s, hk⟩]
      exact ((G ⟨s, hk⟩).separated_of_lateral_guard (by
        simpa only [add_assoc] using hFrameForeign ⟨s, hk⟩ r (Finset.mem_sdiff.mpr ⟨hr, hj⟩))).symm
    · rw [hForeign r hj, hForeign s hk]
      exact hForeignPair (Finset.mem_sdiff.mpr ⟨hr, hj⟩) (Finset.mem_sdiff.mpr ⟨hs, hk⟩) hrs
  have hRAvoid (r : ι) (hr : r ∈ I) (v : V) : (R r).SeparatedBy (W v) (3 * (C : ℤ) + 1) := by
    by_cases hj : r ∈ J
    · rw [hSource ⟨r, hj⟩]
      exact (G ⟨r, hj⟩).separated_of_lateral_guard (by simpa only [add_assoc] using hFrameW ⟨r, hj⟩ v)
    · rw [hForeign r hj]
      exact hForeignAvoid r (Finset.mem_sdiff.mpr ⟨hr, hj⟩) v
  have hOldData (r : ↥J) := (G r).old_input_data (old r) (hOldNest r) (hOldFace r)
    (fun j => (hOldWidth r j 0).2) (hOldLateral r) hOldFits
  have getReceiver (r : ↥J) : ∃ X : ExteriorReceiver P M a K packetGap (R r),
      X.axis = 0 ∧ X.reflected = upper r ∧ X.height = packetHeight ∧
      FiniteRegionTiling P (((R r).finsetCells \ Finset.univ.biUnion (fun j => (old r j).finsetCells)) ∪ X.output) := by
    rw [hSource r]
    obtain ⟨X, _, hAxis, hRef, hH, _, hTile, _⟩ := nativeInit packetGap packetHeight mesh hOldGap hPacketHeight hOldMesh hSpan
      (p r) (backwards r) (boundaryNativeStart B mesh (upper r)) mesh (oldN r) (old r)
      le_rfl (hCount r) (hOldData r).1
      (fun j k => ⟨(Int.ofNat_le.mpr (show mn ≤ minimum by dsimp [minimum]; omega)).trans (hOldWidth r j k).1,
        (hOldWidth r j k).2⟩) (hOldData r).2.1 (hOldData r).2.2.1 (hOldData r).2.2.2 (hOldSep r) (upper r)
    exact ⟨X, hAxis, hRef, hH, hTile⟩
  choose X hAxis hRef hH hNative using getReceiver
  have hReceive (r : ↥J) : (X r).height ≤ C ∧
      if (X r).reflected then B.lower (X r).axis < (R r).lower (X r).axis
        else (R r).upper (X r).axis < B.upper (X r).axis := by
    refine ⟨(hH r).trans_le hPacketC, ?_⟩
    rw [hAxis r, hRef r, hSource r]
    exact (G r).free_end
  have hB (j : Fin 3) : (C : ℤ) ≤ B.upper j - B.lower j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · have hh := hMovie
      push_cast at hh
      omega
    · have hh := hLateral k
      push_cast at hh
      omega
  obtain ⟨hOutput, hOutputPair, hBulk⟩ := bulkInit packetGap C hGap hCoarse B W I J R X hJI hNV hNR
    hB hRegular hConnected hNE hRInside hRInner hRNS hRLower hRUpper hRPair hRAvoid hReceive
  have hReserved : (I \ J).biUnion (fun r => (R r).finsetCells) = (I \ J).biUnion (fun r => (foreign r).finsetCells) := by
    apply Finset.biUnion_congr rfl
    intro r hr
    rw [hForeign r (Finset.mem_sdiff.mp hr).2]
  have hWhole' : finiteRegionCharge P
      (B.finsetCells \ (((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ (I \ J).biUnion fun r => (R r).finsetCells) ∪ holes)) = 0 := by
    simpa only [hReserved] using hWhole
  have hFinish := FiniteRegionTiling.close_groupedReceiverExterior B.finsetCells
    (Finset.univ.biUnion fun v => (W v).finsetCells) I J (fun r => (R r).finsetCells)
    (fun r => Finset.univ.biUnion fun j => (old r j).finsetCells) (fun r => (X r).output)
    hJI (fun r hr => (hRInside r hr).finsetCells_subset)
    (fun r hr s hs hrs => (hRPair hr hs hrs).disjoint_finsetCells (by positivity))
    (fun r hr => by
      apply Finset.disjoint_left.mpr
      intro u hu hw
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hw
      exact Finset.disjoint_left.mp ((hRAvoid r hr v).disjoint_finsetCells (by positivity)) hu hv)
    (fun r u hu => by
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
      have hp := ((hOldData r).1 j).finsetCells_subset hj
      rw [← tailPrismCells_box] at hp
      obtain ⟨hl, hh, ht⟩ := (mem_tailPrismCells _ _ _ u).mp hp
      change u ∈ (R r).finsetCells
      rw [hSource r]
      change u ∈ (bidirectionalNativeRoom mesh (p r) (backwards r) (boundaryNativeStart B mesh (upper r)) mesh).finsetCells
      rw [bidirectionalNativeRoom, ← tailPrismCells_box, ← bidirectionalNative_cells]
      exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh,
        TerminalEscapes.piece_subset_cells mesh (square mesh (p r)) (bidirectionalNativeTarget mesh (p r) (backwards r)) (p r 1) 0
          (TerminalEscapes.source_mem mesh (square mesh (p r)) (p r 1) ht)⟩)
    hNative hOutput hOutputPair hBulk hWhole'
  simpa only [hReserved] using hFinish

end ContinuousRectangleTilings
