import Theorems.RectangleTilingsPrivateCollectorInventories
import Theorems.RectangleTilingsNativeDepartureBulk
import Theorems.RectangleTilingsNativePacketBulkJoin

/-! The private comb positively closes actual one-sided native branches,
retaining all incoming old receiver groups in their original source cells. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_privateCollectorBulk_three {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a N K : ℕ, minimum ≤ a → ∃ fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ (mesh : ℕ+) (packetGap : ℕ), fat ≤ mesh → clear ≤ packetGap →
      ∀ {κ ι : Type} [Fintype κ] {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
        {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
        {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {rodCount width gap margin length : ℕ}
        {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
        (S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase
          N rodCount mesh width mesh gap margin length q y level spineY)
        (X : ∀ i, ExteriorReceiver P M a K packetGap (PrivateWrapper.branchEnclosure mesh T q y start height i)),
      (∀ i, 0 < height i) → (mesh : ℕ) ≤ length → (mesh : ℕ) ≤ gap →
      (∀ i, (X i).axis = 0) → (∀ i, (X i).reflected = decide (level + (length : ℤ) ≤ start i)) →
      (∀ i, (X i).height ≤ gap) →
      (∀ i j, q i j ≤ (X i).frame.frame.box.lower j.succ ∧ (X i).frame.frame.box.upper j.succ ≤ q i j + (mesh : ℤ)) →
      let remainder := PrivateWrapper.arena mesh T q y start height level length
        (PrivateWrapper.leftEdge B margin) (PrivateWrapper.rightEdge B margin) spineY \
          Finset.univ.biUnion (PrivateWrapper.localArena mesh T q y start height)
      (∀ i, (X i).output ⊆ remainder) ∧
      (Pairwise fun i j => Disjoint (X i).output (X j).output) ∧
      (finiteRegionCharge P (remainder \ Finset.univ.biUnion (fun i => (X i).output)) = 0 →
        FiniteRegionTiling P (remainder \ Finset.univ.biUnion (fun i => (X i).output))) := by
  classical
  obtain ⟨D, hD, init⟩ := hP.exists_positiveMarkedFaceHoleFamilies_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, init⟩ := init M hM hDM
  refine ⟨minimum, hMinimum, fun a N K ha => ?_⟩
  obtain ⟨fat, clear, hFat, hClear, fill⟩ := init (2 * N + 1) K (2 * (a * M))
  refine ⟨fat, clear, hFat, hClear, ?_⟩
  intro mesh packetGap hMesh hPacketGap κ ι _ J T R normal own start height B lower upper phase
    rodCount width gap margin length q y level spineY S X hHeight hLength hGap hAxis hReflected hOutputHeight hFrame remainder
  have haPos : 0 < a := hMinimum.trans_le ha
  have hT (i : κ) (j : Fin 2) : (T i).lower j ≤ (T i).upper j := (S.sourceInside i j).2.1
  obtain ⟨A₀, mark, hMark, hCount, hCell⟩ := S.exists_remainderChart hT hLength hGap
  let A := A₀.lowerFat fat (Int.ofNat_le.mpr hMesh)
  choose H hLiteral hNested hWidths hHoleClear hSeparated using fun i =>
    S.outlet_inventory_in_privateCollector hHeight A (Int.natCast_pos.mpr hFat) i (mark i) (hCell i)
      (X i) haPos (hAxis i) (hReflected i) (hOutputHeight i) hPacketGap (hFrame i)
  have hOutput (i : κ) : (X i).output ⊆ (A.cell (mark i)).finsetCells := by
    intro u hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp ((hLiteral i).symm ▸ hu)
    exact (hNested i p).finsetCells_subset hp
  have hPair : Pairwise fun i j => Disjoint (X i).output (X j).output := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro u hi hj
    exact Set.disjoint_left.mp (A.disjoint (fun he => hij (hMark he)))
      (((A.cell (mark i)).mem_finsetCells_iff u).mp (hOutput i hi))
      (((A.cell (mark j)).mem_finsetCells_iff u).mp (hOutput j hj))
  refine ⟨fun i => (hOutput i).trans (A.cell_subset _), hPair, ?_⟩
  have hExact : (Finset.univ.biUnion fun i => Finset.univ.biUnion fun p => (H i p).finsetCells) =
      Finset.univ.biUnion (fun i => (X i).output) := Finset.biUnion_congr rfl (fun i _ => hLiteral i)
  have hFill := fill A mark (fun i => (X i).packet.count) H hMark hCount
    (fun i => (X i).packet.count_le) hNested
    (fun i p j => ⟨(Int.ofNat_le.mpr ha).trans (hWidths i p j).1,
      by simpa only [Nat.cast_mul] using (hWidths i p j).2⟩) hHoleClear hSeparated
  rw [hExact] at hFill
  exact hFill

theorem PrivateWrapper.SelectedPlacement.close_groupedNativeBranches {κ ι : Type} [Fintype κ]
    {mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N rodCount width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase
      N rodCount mesh width mesh gap margin length q y level spineY)
    {P : Finset (Box 3)} {M a K packetGap : ℕ}
    (X : ∀ i, ExteriorReceiver P M a K packetGap (PrivateWrapper.branchEnclosure mesh T q y start height i))
    (old : κ → Finset (Site 3))
    (hOld : ∀ i, old i ⊆ PrivateWrapper.localArena mesh T q y start height i)
    (hNative : ∀ i, FiniteRegionTiling P ((PrivateWrapper.localArena mesh T q y start height i \ old i) ∪ (X i).output)) :
    let arena := PrivateWrapper.arena mesh T q y start height level length (PrivateWrapper.leftEdge B margin)
      (PrivateWrapper.rightEdge B margin) spineY
    let native := Finset.univ.biUnion (PrivateWrapper.localArena mesh T q y start height)
    (∀ i, (X i).output ⊆ arena \ native) →
    (Pairwise fun i j => Disjoint (X i).output (X j).output) →
    (finiteRegionCharge P ((arena \ native) \ Finset.univ.biUnion (fun i => (X i).output)) = 0 →
      FiniteRegionTiling P ((arena \ native) \ Finset.univ.biUnion (fun i => (X i).output))) →
    finiteRegionCharge P (arena \ Finset.univ.biUnion old) = 0 →
    FiniteRegionTiling P (arena \ Finset.univ.biUnion old) := by
  classical
  intro arena native hOutput hPair hFill hWhole
  have hT (i : κ) (j : Fin 2) : (T i).lower j ≤ (T i).upper j := (S.sourceInside i j).2.1
  have hResult := FiniteRegionTiling.close_nativePacketBulk (P := P) Finset.univ arena ∅
    (PrivateWrapper.localArena mesh T q y start height) old (fun i => (X i).output)
    (fun i _ => by
      rw [Finset.sdiff_empty]
      exact PrivateWrapper.local_subset_arena mesh T q y start height level length
        (PrivateWrapper.leftEdge B margin) (PrivateWrapper.rightEdge B margin) spineY hT S.sourceX i)
    (fun i _ => hOld i) (fun i _ j _ hij => S.local_disjoint hij)
    (fun i _ => by simpa only [Finset.empty_union] using hOutput i)
    (fun i _ j _ hij => hPair hij) (fun i _ => hNative i)
    (fun hz => by simpa only [Finset.empty_union] using hFill (by simpa only [Finset.empty_union] using hz))
    (by simpa only [Finset.empty_union] using hWhole)
  simpa only [Finset.empty_union] using hResult

end ContinuousRectangleTilings
