import Theorems.RectangleTilingsStraightGroupedNativeOutlets
import Theorems.RectangleTilingsNativePacketBulkJoin

/-! Fixed input fragments are grouped by their original packet. Their local
clearance is chosen before the number of packet rooms. Only the literal
rectangular rooms and continuing foreign carriers need late clearance. -/

set_option autoImplicit false
set_option maxHeartbeats 7200000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours ProjectedRodExterior
open scoped Classical

theorem FiniteRegionTiling.close_groupedReceiverExterior
    {d : ℕ} {P : Finset (Box d)} {ι : Type}
    (B W : Finset (Site d)) (I J : Finset ι) (R : ι → Finset (Site d))
    (old output : ↥J → Finset (Site d))
    (hJI : J ⊆ I) (hNest : ∀ r ∈ I, R r ⊆ B)
    (hPair : (I : Set ι).PairwiseDisjoint R)
    (hAvoid : ∀ r ∈ I, Disjoint (R r) W)
    (hOld : ∀ r, old r ⊆ R r)
    (hNative : ∀ r : ↥J, FiniteRegionTiling P ((R r \ old r) ∪ output r))
    (hOutput : (Finset.univ.biUnion output) ⊆ B \ (W ∪ I.biUnion R))
    (hOutputPair : Pairwise fun r s => Disjoint (output r) (output s))
    (hBulk : finiteRegionCharge P ((B \ (W ∪ I.biUnion R)) \ Finset.univ.biUnion output) = 0 →
      FiniteRegionTiling P ((B \ (W ∪ I.biUnion R)) \ Finset.univ.biUnion output))
    (hWhole : finiteRegionCharge P (B \ ((W ∪ (I \ J).biUnion R) ∪ Finset.univ.biUnion old)) = 0) :
    FiniteRegionTiling P (B \ ((W ∪ (I \ J).biUnion R) ∪ Finset.univ.biUnion old)) := by
  classical
  let reserved := W ∪ (I \ J).biUnion R
  have hSplit : reserved ∪ (Finset.univ : Finset ↥J).biUnion (fun r => R r) = W ∪ I.biUnion R := by
    ext u
    simp only [reserved, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_sdiff, true_and]
    constructor
    · rintro ((h | ⟨r, ⟨hr, _⟩, hu⟩) | ⟨r, hu⟩)
      · exact Or.inl h
      · exact Or.inr ⟨r, hr, hu⟩
      · exact Or.inr ⟨r.val, hJI r.property, hu⟩
    · rintro (h | ⟨r, hr, hu⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hj : r ∈ J
        · exact Or.inr ⟨⟨r, hj⟩, hu⟩
        · exact Or.inl (Or.inr ⟨r, ⟨hr, hj⟩, hu⟩)
  apply FiniteRegionTiling.close_nativePacketBulk (Finset.univ : Finset ↥J) B reserved
    (fun r => R r) old output ?_ (fun r _ => hOld r) ?_ ?_ ?_
    (fun r _ => hNative r) ?_ hWhole
  · intro r _ u hu
    refine Finset.mem_sdiff.mpr ⟨hNest r (hJI r.property) hu, ?_⟩
    intro hx
    rcases Finset.mem_union.mp hx with hw | ht
    · exact Finset.disjoint_left.mp (hAvoid r (hJI r.property)) hu hw
    · obtain ⟨s, hs, hsU⟩ := Finset.mem_biUnion.mp ht
      exact Finset.disjoint_left.mp (hPair (hJI r.property) (Finset.mem_sdiff.mp hs).1
        (fun h => (Finset.mem_sdiff.mp hs).2 (h ▸ r.property))) hu hsU
  · intro r _ s _ hrs
    exact hPair (hJI r.property) (hJI s.property) (fun h => hrs (Subtype.ext h))
  · intro r _ u hu
    rw [hSplit]
    exact hOutput (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hu⟩)
  · intro r _ s _ hrs
    exact hOutputPair hrs
  · simpa only [hSplit] using hBulk

theorem TwoAxisCondition.exists_uniform_positiveGroupedTargetExterior_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldCount oldBound : ℕ, ∃ K oldFat oldClear : ℕ, 0 < oldFat ∧ 0 < oldClear ∧
    ∀ nativeCount carrierCount : ℕ, ∃ fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
    ∀ (packetGap packetHeight C : ℕ) (mesh : ℕ+),
    oldClear ≤ packetGap → clear ≤ packetGap → a * M + packetGap ≤ packetHeight →
    packetHeight ≤ C → 27 * fat < C → oldFat ≤ mesh →
    2 * (a * M + packetGap) + 2 * packetGap + K * (a * M + M + packetGap) ≤ mesh →
    ∀ {V ι : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3)
      (I J : Finset ι) (R : ι → HalfOpenLatticeBox 3)
      (p : ↥J → Site 2) (start : ↥J → ℤ) (height : ↥J → ℕ)
      (oldN : ↥J → ℕ) (old : ∀ r, Fin (oldN r) → HalfOpenLatticeBox 3) (reflected : ↥J → Bool),
    J ⊆ I → Fintype.card V ≤ nativeCount → I.card ≤ carrierCount →
    (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
    (∀ v, HasRegularEndpoints B C (W v)) →
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))) →
    (B.finsetCells \ Finset.univ.biUnion (fun v => (W v).finsetCells)).Nonempty →
    (∀ r ∈ I, (R r).IsNestedIn B) →
    (∀ r ∈ I, ∀ j, (C : ℤ) ≤ (R r).upper j - (R r).lower j) →
    (∀ r ∈ I, NonspanningTwo B (R r)) →
    (∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (R r).lower j - B.lower j) →
    (∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (R r).upper j) →
    ((I : Set ι).Pairwise fun r t => (R r).SeparatedBy (R t) (6 * (C : ℤ) + 1)) →
    (∀ r ∈ I, ∀ v, (R r).SeparatedBy (W v) (3 * (C : ℤ) + 1)) →
    (∀ r : ↥J, R r = straightNativeRoom mesh (p r) (start r) (height r)) →
    (∀ r, (mesh : ℕ) ≤ height r) →
    (∀ r, if reflected r then B.lower 0 < start r else start r + (height r : ℤ) < B.upper 0) →
    (∀ r, oldN r ≤ oldCount) →
    (∀ r j, (old r j).IsNestedIn (tailPrismBox (start r) (height r) (square mesh (p r)))) →
    (∀ r j k, (minimum : ℤ) ≤ (old r j).upper k - (old r j).lower k ∧
      (old r j).upper k - (old r j).lower k ≤ (oldBound : ℤ)) →
    (∀ r j, (old r j).lower 0 = start r ∨ (oldClear : ℤ) ≤ (old r j).lower 0 - start r) →
    (∀ r j, (old r j).upper 0 = start r + (height r : ℤ) ∨ (oldClear : ℤ) ≤ start r + (height r : ℤ) - (old r j).upper 0) →
    (∀ r j k, (oldClear : ℤ) ≤ (old r j).lower k.succ - p r k ∧
      (oldClear : ℤ) ≤ p r k + (mesh : ℤ) - (old r j).upper k.succ) →
    (∀ r, Pairwise fun j k => (old r j).SeparatedBy (old r k) (oldClear : ℤ)) →
    let reserved := (Finset.univ.biUnion fun v => (W v).finsetCells) ∪ (I \ J).biUnion fun r => (R r).finsetCells
    let holes := Finset.univ.biUnion fun r => Finset.univ.biUnion fun j => (old r j).finsetCells
    finiteRegionCharge P (B.finsetCells \ (reserved ∪ holes)) = 0 →
    FiniteRegionTiling P (B.finsetCells \ (reserved ∪ holes)) := by
  classical
  obtain ⟨Dn, hDn, nativeInit⟩ := hP.exists_straightGroupedNativeOutlets_three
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
  intro packetGap packetHeight C mesh hOldGap hGap hPacketHeight hPacketC hCoarse hOldMesh hSpan
    V ι inst B W I J R p start height oldN old reflected hJI hNV hNR hB hRegular hConnected hNE
    hNest hInner hNS hLower hUpper hPair hAvoid hRoom hHeight hSide hCount hOldNest hOldWidth
    hOldLower hOldUpper hLateral hOldSep reserved holes hWhole
  have getReceiver (r : ↥J) : ∃ X : ExteriorReceiver P M a K packetGap (R r),
      X.axis = 0 ∧ X.reflected = reflected r ∧ X.height = packetHeight ∧
      FiniteRegionTiling P (((R r).finsetCells \ Finset.univ.biUnion (fun j => (old r j).finsetCells)) ∪ X.output) := by
    rw [hRoom r]
    obtain ⟨X, _, hAxis, hRef, hH, _, hTile, _⟩ := nativeInit packetGap packetHeight mesh hOldGap hPacketHeight hOldMesh hSpan
      (p r) (start r) (height r) (oldN r) (old r) (hHeight r) (hCount r) (hOldNest r)
      (fun j k => ⟨(Int.ofNat_le.mpr (show mn ≤ minimum by dsimp [minimum]; omega)).trans (hOldWidth r j k).1,
        (hOldWidth r j k).2⟩) (hOldLower r) (hOldUpper r) (hLateral r) (hOldSep r) (reflected r)
    exact ⟨X, hAxis, hRef, hH, hTile⟩
  choose X hAxis hRef hH hNative using getReceiver
  have hReceive (r : ↥J) : (X r).height ≤ C ∧
      if (X r).reflected then B.lower (X r).axis < (R r).lower (X r).axis
        else (R r).upper (X r).axis < B.upper (X r).axis := by
    refine ⟨(hH r).trans_le hPacketC, ?_⟩
    rw [hAxis r, hRef r, hRoom r]
    exact hSide r
  obtain ⟨hOutput, hOutputPair, hBulk⟩ := bulkInit packetGap C hGap hCoarse B W I J R X hJI hNV hNR
    hB hRegular hConnected hNE hNest hInner hNS hLower hUpper hPair hAvoid hReceive
  apply FiniteRegionTiling.close_groupedReceiverExterior B.finsetCells
    (Finset.univ.biUnion fun v => (W v).finsetCells) I J (fun r => (R r).finsetCells)
    (fun r => Finset.univ.biUnion fun j => (old r j).finsetCells) (fun r => (X r).output)
    hJI (fun r hr => (hNest r hr).finsetCells_subset) ?_ ?_ ?_ hNative hOutput hOutputPair hBulk hWhole
  · intro r hr t ht hrt
    exact (hPair hr ht hrt).disjoint_finsetCells (by positivity)
  · intro r hr
    apply Finset.disjoint_left.mpr
    intro u hu hw
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hw
    exact Finset.disjoint_left.mp ((hAvoid r hr v).disjoint_finsetCells (by positivity)) hu hv
  · intro r u hu
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
    have hp := (hOldNest r j).finsetCells_subset hj
    change u ∈ (R r).finsetCells
    rw [hRoom r, straightNativeRoom, ← tailPrismCells_box]
    rw [← tailPrismCells_box] at hp
    obtain ⟨hl, hh, hb⟩ := (mem_tailPrismCells _ _ _ u).mp hp
    refine (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, ?_⟩
    have hn := ((square (mesh : ℕ) (p r)).mem_finsetCells_iff _).mp hb
    apply ((straightNativeBase mesh (p r)).mem_finsetCells_iff _).mpr
    intro k
    have hk := hn k
    fin_cases k <;> simp [square, straightNativeBase] at hk ⊢ <;> omega

end ContinuousRectangleTilings
