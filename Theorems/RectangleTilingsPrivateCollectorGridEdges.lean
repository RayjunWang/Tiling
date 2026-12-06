import Theorems.RectangleTilingsPositiveWholeGroupedCollector
import Theorems.RectangleTilingsPrivateSpineGridEnds
import Theorems.RectangleTilingsPositivePrivateCollector

/-! Positive private collectors with independently chosen literal spine ends.
The original source rooms, columns, stems and outgoing packets are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open SparseDetours TerminalEscapes

theorem SelectedPlacement.arena_sdiff_native_edges {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (left right : ℤ)
    (hT : ∀ i j, (T i).lower j ≤ (T i).upper j) :
    arena a T q y start height level length left right spineY \
      Finset.univ.biUnion (localArena a T q y start height) =
    coreArena a q (fun i => departure (start i) (height i) level length) (fun _ => 0)
      level length left right spineY := by
  classical
  let native := Finset.univ.biUnion (localArena a T q y start height)
  have hSide (F : HalfOpenLatticeBox 2) : Disjoint (tailPrismBox level length F).finsetCells native := by
    apply Finset.disjoint_left.mpr
    intro u hu hn
    rw [← tailPrismCells_box] at hu
    obtain ⟨hl, hh, _⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨hs, he, _⟩ := (mem_tailPrismCells _ _ _ u).mp hi
    rcases S.commonNative i with hc | hc <;> omega
  have hCell (v : PrivateColumnComb.Index κ) :
      (coreCell a q start height level length left right spineY v).finsetCells \ native =
      (coreCell a q (fun i => departure (start i) (height i) level length) (fun _ => 0)
        level length left right spineY v).finsetCells := by
    cases v with
    | inl i =>
      let C := coreCell a q start height level length left right spineY (.inl i)
      let Q := (tailPrismBox (start i) (height i) (square a (q i))).finsetCells
      have hOwn : localArena a T q y start height i ∩ C.finsetCells = Q :=
        native_inter_column a T q y start height level length left right spineY i
      have hInter : C.finsetCells ∩ native = Q := by
        ext u
        constructor
        · rintro hu
          obtain ⟨hc, hn⟩ := Finset.mem_inter.mp hu
          obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hn
          by_cases he : i = k
          · subst k
            exact hOwn ▸ Finset.mem_inter.mpr ⟨hk, hc⟩
          · exact (Finset.disjoint_left.mp (S.local_foreign_column_disjoint k i (Ne.symm he)) hk hc).elim
        · intro hu
          have hi := native_q_subset_column a q start height level length left
            right spineY i hu
          have hn : u ∈ localArena a T q y start height i := by
            have hh : u ∈ localArena a T q y start height i ∩ C.finsetCells := hOwn.symm ▸ hu
            exact (Finset.mem_inter.mp hh).1
          exact Finset.mem_inter.mpr ⟨hi, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hn⟩⟩
      have hRemove : C.finsetCells \ native = C.finsetCells \ Q := by
        ext u
        have he : (u ∈ C.finsetCells ∧ u ∈ native) ↔ u ∈ Q := by
          simpa only [Finset.mem_inter] using Finset.ext_iff.mp hInter u
        simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨hc, hn⟩
          exact ⟨hc, fun hq => hn (he.mpr hq).2⟩
        · rintro ⟨hc, hq⟩
          exact ⟨hc, fun hn => hq (he.mp ⟨hc, hn⟩)⟩
      refine hRemove.trans ?_
      exact column_sdiff_native a (q i) (start i) level (height i) length (by
        rcases S.commonNative i with hc | hc
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))
    | inr v =>
      cases v with
      | inl i => exact Finset.sdiff_eq_self_of_disjoint (hSide (PrivateColumnComb.stem a (q i) spineY))
      | inr v =>
        exact Finset.sdiff_eq_self_of_disjoint
          (hSide (PrivateColumnComb.spine a left right spineY))
  change arena a T q y start height level length left right spineY \ native = _
  rw [arena_eq a T q y start height level length left right spineY hT S.sourceX]
  change (coreArena a q start height level length left right spineY ∪ native) \ native = _
  rw [Finset.union_sdiff_distrib, Finset.sdiff_self, Finset.union_empty]
  have hDistrib : coreArena a q start height level length left right spineY \ native =
      Finset.univ.biUnion (fun v =>
        (coreCell a q start height level length left right spineY v).finsetCells \ native) := by
    ext u
    constructor
    · rintro hu
      obtain ⟨hc, hn⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hc
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hv, hn⟩⟩
    · rintro hu
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hc, hn⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hc⟩, hn⟩
  rw [hDistrib]
  exact Finset.biUnion_congr rfl (fun v _ => hCell v)

theorem SelectedPlacement.exists_remainderChart_edges {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (left right : ℤ) (hWidth : (a : ℤ) ≤ right - left)
    (hX : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hT : ∀ i j, (T i).lower j ≤ (T i).upper j) (hLength : a ≤ length) (hGap : a ≤ gap) :
    ∃ A : ExteriorFatChart a
        (arena a T q y start height level length left right spineY \
          Finset.univ.biUnion (localArena a T q y start height)),
      ∃ mark : κ → Fin A.count, Function.Injective mark ∧ A.count ≤ 2 * N + 1 ∧
        ∀ i, A.cell (mark i) =
          tailPrismBox (columnStart (fun k => departure (start k) (height k) level length) level i)
            (columnHeight (fun k => departure (start k) (height k) level length) (fun _ => 0) level length i)
            (SparseDetours.square a (q i)) := by
  classical
  let dep := fun i => departure (start i) (height i) level length
  let cstart := columnStart dep level
  let cheight := columnHeight dep (fun _ => 0) level length
  let C := PrivateColumnComb.cell a q cstart cheight level length left right spineY
  have hNormal := column_contains_common dep (fun _ => 0) level length
  have hY : ∀ i, q i 1 + (a : ℤ) + a ≤ spineY ∨ spineY + (a : ℤ) + a ≤ q i 1 := by
    intro i
    have hh := S.spineColumns i
    have hg := Int.ofNat_le.mpr hGap
    rcases hh with hh | hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hY0 : ∀ i, q i 1 + (a : ℤ) ≤ spineY ∨ spineY + (a : ℤ) ≤ q i 1 := by
    intro i
    rcases hY i with hh | hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hPair : Pairwise fun i k => q i 0 + (a : ℤ) ≤ q k 0 ∨ q k 0 + (a : ℤ) ≤ q i 0 := by
    intro i k hik
    have hh := S.native.columnPair i (Finset.mem_univ _) k (Finset.mem_univ _) hik 0
    rcases hh with hh | hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hFat := PrivateColumnComb.cells_fat a q cstart cheight level length left
    right spineY hLength hNormal hWidth hY
  have hDisjoint := PrivateColumnComb.cells_disjoint a q cstart cheight level length left
    right spineY hPair hY0
  have hConnected := PrivateColumnComb.connected a q cstart cheight level length left
    right spineY hLength hNormal hX hY0
  let e : Fin (Fintype.card (PrivateColumnComb.Index κ)) ≃ PrivateColumnComb.Index κ :=
    (Fintype.equivFin _).symm
  let cell := fun v => C (e v)
  have hCover : (Finset.univ.biUnion fun v => (cell v).finsetCells) =
      coreArena a q dep (fun _ => 0) level length left right spineY := by
    ext x
    simp only [coreArena, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ => ⟨e v, hv⟩, fun ⟨v, hv⟩ => ⟨e.symm v, by
      simpa only [cell, Equiv.apply_symm_apply] using hv⟩⟩
  have hPaths (v) : Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent a (cell u) (cell v))
      (e.symm (.inr (.inr ()))) v := by
    have hp : Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent a (cell u) (cell v))
        (e.symm (.inr (.inr ()))) (e.symm (e v)) :=
      Relation.ReflTransGen.lift e.symm (fun _ _ h => by
        simpa only [cell, Equiv.apply_symm_apply] using h) (hConnected (e v))
    simpa only [Equiv.symm_apply_apply] using hp
  let A : ExteriorFatChart a
      (arena a T q y start height level length left right spineY \
        Finset.univ.biUnion (localArena a T q y start height)) :=
    ⟨_, cell, e.symm (.inr (.inr ())), hCover.trans (S.arena_sdiff_native_edges left right hT).symm,
      (fun v w hvw => by
        apply Set.disjoint_left.mpr
        intro x hx hy
        exact Finset.disjoint_left.mp (hDisjoint (fun he => hvw (e.injective he)))
          (((cell v).mem_finsetCells_iff x).mpr hx) (((cell w).mem_finsetCells_iff x).mpr hy)),
      (fun v j => hFat (e v) j), hPaths⟩
  refine ⟨A, (fun i => e.symm (.inl i)), ?_, ?_, ?_⟩
  · intro i k he
    exact Sum.inl.inj (e.symm.injective he)
  · change Fintype.card (PrivateColumnComb.Index κ) ≤ 2 * N + 1
    rw [PrivateColumnComb.index_card]
    have hh := S.nativeCount
    omega
  · intro i
    change C (e (e.symm (.inl i))) = _
    rw [Equiv.apply_symm_apply]
    rfl


theorem SelectedPlacement.outlet_inventory_in_privateCollector_edges {κ ι : Type} [Fintype κ]
    {mesh : ℕ+} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N rodCount width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N rodCount mesh width mesh gap margin length q y level spineY)
    (left right : ℤ)
    (hHeight : ∀ i, 0 < height i)
    {fat : ℤ} (A : ExteriorFatChart fat
      (arena mesh T q y start height level length left right spineY \
        Finset.univ.biUnion (localArena mesh T q y start height))) (hFat : 0 < fat)
    (i : κ) (mark : Fin A.count)
    (hCell : A.cell mark = departureColumn mesh q start height level length i)
    {P : Finset (Box 3)} {M a K packetGap clear : ℕ}
    (X : ExteriorReceiver P M a K packetGap (branchEnclosure mesh T q y start height i)) (ha : 0 < a)
    (hAxis : X.axis = 0) (hReflected : X.reflected = decide (level + (length : ℤ) ≤ start i))
    (hOutputHeight : X.height ≤ gap) (hGap : clear ≤ packetGap)
    (hFrame : ∀ j : Fin 2, q i j ≤ X.frame.frame.box.lower j.succ ∧ X.frame.frame.box.upper j.succ ≤ q i j + (mesh : ℤ)) :
    ∃ H : Fin X.packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = X.output ∧
      (∀ p, (H p).IsNestedIn (A.cell mark)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p, A.HoleClear clear mark (H p)) ∧
      Pairwise (fun p r => (H p).SeparatedBy (H r) (clear : ℤ)) := by
  classical
  let old := tailPrismBox (start i) (height i) (square mesh (q i))
  have hFit := outlet_normal_fits_departure i X (hHeight i) hAxis hReflected hOutputHeight (S.commonNative i)
  have hFA : X.frame.frame.axis = 0 := X.frame_axis.trans hAxis
  have hOldSub : old.finsetCells ⊆ localArena mesh T q y start height i := by
    intro u hu
    rw [show old = tailPrismBox (start i) (height i) (square mesh (q i)) from rfl, ← tailPrismCells_box] at hu
    obtain ⟨hl, hh, hp⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh,
      piece_subset_cells mesh (T i) (q i) (y i) 2 (target_mem mesh (T i) (q i) (y i) hp)⟩
  have hOmit : Disjoint (arena mesh T q y start height level length left right spineY \
      Finset.univ.biUnion (localArena mesh T q y start height)) old.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu ho
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hOldSub ho⟩)
  have hOldPos (j : Fin 3) : old.lower j < old.upper j := by
    refine Fin.cases ?_ (fun j => ?_) j
    · change start i < start i + (height i : ℤ)
      have hp := Int.natCast_pos.mpr (hHeight i)
      omega
    · change q i j < q i j + (mesh : ℤ)
      have hp := Int.natCast_pos.mpr mesh.pos
      omega
  have hClose : A.closedFace mark 0 X.reflected := by
    apply A.closedFace_of_full_obstacle hFat mark old 0 X.reflected hOmit hOldPos
    · intro j hj
      rw [hCell]
      fin_cases j
      · exact (hj rfl).elim
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨le_rfl, le_rfl⟩
    · rw [hCell]
      have hh := hFit.2.2.1
      cases hb : X.reflected <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hh ⊢ <;> exact hh
  apply X.packet.exists_closedFaceWindowInventory X.frame ha A mark X.reflected hGap
  · change (A.cell mark).lower X.frame.frame.axis ≤ X.receivingBox.lower X.frame.frame.axis ∧
      X.receivingBox.upper X.frame.frame.axis ≤ (A.cell mark).upper X.frame.frame.axis
    rw [hFA, hCell]
    exact ⟨hFit.1, hFit.2.1⟩
  · intro j hj
    rw [hFA] at hj
    rw [hCell]
    fin_cases j
    · exact (hj rfl).elim
    · exact hFrame 0
    · exact hFrame 1
  · change X.frame.frame.level = if X.reflected then X.receivingBox.upper X.frame.frame.axis else X.receivingBox.lower X.frame.frame.axis
    rw [X.frame_level, hFA, hAxis]
    cases hb : X.reflected <;> simp [hb, ExteriorReceiver.receivingBox, hAxis, branchEnclosure,
      HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, tailPrismBox]
  · change if X.reflected then X.receivingBox.upper X.frame.frame.axis = (A.cell mark).upper X.frame.frame.axis
      else X.receivingBox.lower X.frame.frame.axis = (A.cell mark).lower X.frame.frame.axis
    rw [hFA, hCell]
    exact hFit.2.2.2
  · simpa only [hFA] using hClose
  · change X.receivingBox.lower X.frame.frame.axis < X.receivingBox.upper X.frame.frame.axis
    rw [hFA]
    have hh := Int.natCast_pos.mpr X.height_pos
    cases hb : X.reflected <;> simp [ExteriorReceiver.receivingBox, hAxis, hb,
      HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab] <;> omega


end ContinuousRectangleTilings.PrivateWrapper

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition

theorem TwoAxisCondition.exists_privateCollectorBulk_edges_three {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a N K : ℕ, minimum ≤ a → ∃ fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ (mesh : ℕ+) (packetGap : ℕ), fat ≤ mesh → clear ≤ packetGap →
      ∀ {κ ι : Type} [Fintype κ] {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
        {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
        {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {rodCount width gap margin length : ℕ}
        {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
        (_S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase
          N rodCount mesh width mesh gap margin length q y level spineY)
        (X : ∀ i, ExteriorReceiver P M a K packetGap (PrivateWrapper.branchEnclosure mesh T q y start height i)),
      ∀ left right : ℤ, (mesh : ℤ) ≤ right - left →
      (∀ i, left ≤ q i 0 ∧ q i 0 + (mesh : ℤ) ≤ right) →
      (∀ i, 0 < height i) → (mesh : ℕ) ≤ length → (mesh : ℕ) ≤ gap →
      (∀ i, (X i).axis = 0) → (∀ i, (X i).reflected = decide (level + (length : ℤ) ≤ start i)) →
      (∀ i, (X i).height ≤ gap) →
      (∀ i j, q i j ≤ (X i).frame.frame.box.lower j.succ ∧ (X i).frame.frame.box.upper j.succ ≤ q i j + (mesh : ℤ)) →
      let remainder := PrivateWrapper.arena mesh T q y start height level length
        left right spineY \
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
    rodCount width gap margin length q y level spineY S X left right hSpineWidth hColumnRange hHeight hLength hGap hAxis hReflected hOutputHeight hFrame remainder
  have haPos : 0 < a := hMinimum.trans_le ha
  have hT (i : κ) (j : Fin 2) : (T i).lower j ≤ (T i).upper j := (S.sourceInside i j).2.1
  obtain ⟨A₀, mark, hMark, hCount, hCell⟩ := S.exists_remainderChart_edges left right hSpineWidth hColumnRange hT hLength hGap
  let A := A₀.lowerFat fat (Int.ofNat_le.mpr hMesh)
  choose H hLiteral hNested hWidths hHoleClear hSeparated using fun i =>
    S.outlet_inventory_in_privateCollector_edges left right hHeight A (Int.natCast_pos.mpr hFat) i (mark i) (hCell i)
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

theorem PrivateWrapper.SelectedPlacement.close_groupedNativeBranches_edges {κ ι : Type} [Fintype κ]
    {mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N rodCount width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (_S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase
      N rodCount mesh width mesh gap margin length q y level spineY)
    (left right : ℤ)
    {P : Finset (Box 3)} {M a K packetGap : ℕ}
    (X : ∀ i, ExteriorReceiver P M a K packetGap (PrivateWrapper.branchEnclosure mesh T q y start height i))
    (old : κ → Finset (Site 3))
    (hOld : ∀ i, old i ⊆ PrivateWrapper.localArena mesh T q y start height i)
    (hNative : ∀ i, FiniteRegionTiling P ((PrivateWrapper.localArena mesh T q y start height i \ old i) ∪ (X i).output)) :
    let arena := PrivateWrapper.arena mesh T q y start height level length left
      right spineY
    let native := Finset.univ.biUnion (PrivateWrapper.localArena mesh T q y start height)
    (∀ i, (X i).output ⊆ arena \ native) →
    (Pairwise fun i j => Disjoint (X i).output (X j).output) →
    (finiteRegionCharge P ((arena \ native) \ Finset.univ.biUnion (fun i => (X i).output)) = 0 →
      FiniteRegionTiling P ((arena \ native) \ Finset.univ.biUnion (fun i => (X i).output))) →
    finiteRegionCharge P (arena \ Finset.univ.biUnion old) = 0 →
    FiniteRegionTiling P (arena \ Finset.univ.biUnion old) := by
  classical
  intro arena native hOutput hPair hFill hWhole
  have hT (i : κ) (j : Fin 2) : (T i).lower j ≤ (T i).upper j := (_S.sourceInside i j).2.1
  have hResult := FiniteRegionTiling.close_nativePacketBulk (P := P) Finset.univ arena ∅
    (PrivateWrapper.localArena mesh T q y start height) old (fun i => (X i).output)
    (fun i _ => by
      rw [Finset.sdiff_empty]
      exact PrivateWrapper.local_subset_arena mesh T q y start height level length
        left right spineY hT _S.sourceX i)
    (fun i _ => hOld i) (fun i _ j _ hij => _S.local_disjoint hij)
    (fun i _ => by simpa only [Finset.empty_union] using hOutput i)
    (fun i _ j _ hij => hPair hij) (fun i _ => hNative i)
    (fun hz => by simpa only [Finset.empty_union] using hFill (by simpa only [Finset.empty_union] using hz))
    (by simpa only [Finset.empty_union] using hWhole)
  simpa only [Finset.empty_union] using hResult

theorem TwoAxisCondition.exists_positiveWholeGroupedCollector_edges_three {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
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
      ∀ left right : ℤ, (mesh : ℤ) ≤ right - left →
      (∀ i, left ≤ q i 0 ∧ q i 0 + (mesh : ℤ) ≤ right) →
      (mesh : ℕ) ≤ length → (mesh : ℕ) ≤ gap → ambient.lower 0 ≤ lo → hi ≤ ambient.upper 0 →
      ∀ (oldN : κ → ℕ) (old : ∀ i, Fin (oldN i) → HalfOpenLatticeBox 3),
      (∀ i, oldN i ≤ oldCount) → (∀ i p, (old i p).IsNestedIn (physical i)) →
      (∀ i p j, (physical i).lower j = ambient.lower j → (old i p).lower j = (physical i).lower j) →
      (∀ i p j, (physical i).upper j = ambient.upper j → (old i p).upper j = (physical i).upper j) →
      (∀ i p j, (minimum : ℤ) ≤ (old i p).upper j - (old i p).lower j ∧
        (old i p).upper j - (old i p).lower j ≤ (oldBound : ℤ)) →
      (∀ i, Pairwise fun p r => (old i p).SeparatedBy (old i r) (oldClear : ℤ)) →
      let arena := PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room)
        (nativeRoomHeight room) level length left
        right spineY
      let holes := Finset.univ.biUnion fun i => Finset.univ.biUnion fun p => (old i p).finsetCells
      finiteRegionCharge P (arena \ holes) = 0 → FiniteRegionTiling P (arena \ holes) := by
  classical
  obtain ⟨Dn, hDn, nativeInit⟩ := hP.exists_wholeFingerGroupedOutlets_three
  obtain ⟨Db, hDb, bulkInit⟩ := hP.exists_privateCollectorBulk_edges_three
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
    rodCount gap margin length q y level spineY S left right hSpineWidth hColumnRange hLength hGap hLo hHi oldN old hCount hNested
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
  obtain ⟨hOutput, hOutputPair, hBulk⟩ := bulkInit mesh packetGap hBulkFatMesh hBulkGap S X left right hSpineWidth hColumnRange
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
  exact S.close_groupedNativeBranches_edges left right X (fun i => Finset.univ.biUnion fun p => (old i p).finsetCells)
    hOldSub (fun i => (hX i).2.2.2.2.2.1) hOutput hOutputPair hBulk hWhole


theorem TwoAxisCondition.exists_positivePrivateCollector_edges_three {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldCount oldBound : ℕ, ∃ _K oldFat oldClear : ℕ, 0 < oldFat ∧ 0 < oldClear ∧
      ∀ N : ℕ, ∃ mesh : ℕ+, (M : ℕ) ∣ (mesh : ℕ) ∧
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
  refine ⟨K, oldFat, oldClear, hOldFat, hOldClear, fun N => ?_⟩
  obtain ⟨bulkFat, bulkClear, hBulkFat, hBulkClear, bulkInit⟩ := bulkInit a N K hab
  let packetGap := oldClear + bulkClear + 1
  let packetHeight := a * (M : ℕ) + packetGap
  let span := 2 * (a * (M : ℕ) + packetGap) + 2 * packetGap + K * (a * (M : ℕ) + M + packetGap)
  let size := oldFat + bulkFat + packetHeight + span + 1
  let meshNat := (M : ℕ) * (size + 1)
  have hSize : size ≤ meshNat := (Nat.le_succ size).trans (Nat.le_mul_of_pos_left (size + 1) M.pos)
  have hMeshPos : 0 < meshNat := Nat.mul_pos M.pos (Nat.succ_pos _)
  let mesh : ℕ+ := ⟨meshNat, hMeshPos⟩
  have hOldFatMesh : oldFat ≤ (mesh : ℕ) := by change oldFat ≤ meshNat; dsimp [size] at hSize; omega
  have hBulkFatMesh : bulkFat ≤ (mesh : ℕ) := by change bulkFat ≤ meshNat; dsimp [size] at hSize; omega
  have hPacketMesh : packetHeight ≤ (mesh : ℕ) := by change packetHeight ≤ meshNat; dsimp [size] at hSize; omega
  have hSpanMesh : span ≤ (mesh : ℕ) := by change span ≤ meshNat; dsimp [size] at hSize; omega
  have hOldGap : oldClear ≤ packetGap := by dsimp [packetGap]; omega
  have hBulkGap : bulkClear ≤ packetGap := by dsimp [packetGap]; omega
  refine ⟨mesh, dvd_mul_right (M : ℕ) (size + 1), ?_⟩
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


theorem PrivateWrapper.SelectedPlacement.close_producerFamily_edges {κ ι : Type} [Fintype κ]
    {mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N rodCount width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (_S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase
      N rodCount mesh width mesh gap margin length q y level spineY)
    (left right : ℤ)
    {P : Finset (Box 3)} (producer old packet : κ → Finset (Site 3))
    (hOld : ∀ i, old i ⊆ producer i)
    (hPacket : ∀ i, packet i ⊆ (tailPrismBox (start i) (height i) (T i)).finsetCells)
    (hProducerPair : Pairwise fun i j => Disjoint (producer i) (producer j))
    (hProducer : ∀ i, FiniteRegionTiling P ((producer i \ old i) ∪ packet i)) :
    let arena := PrivateWrapper.arena mesh T q y start height level length left right spineY
    let producers := Finset.univ.biUnion producer
    let packets := Finset.univ.biUnion packet
    let wrapper := arena ∪ producers
    Disjoint arena producers →
    (finiteRegionCharge P (arena \ packets) = 0 → FiniteRegionTiling P (arena \ packets)) →
    finiteRegionCharge P (wrapper \ Finset.univ.biUnion old) = 0 →
    FiniteRegionTiling P (wrapper \ Finset.univ.biUnion old) := by
  classical
  intro arena producers packets wrapper hApart hCollector hWhole
  have hT (i : κ) (j : Fin 2) : (T i).lower j ≤ (T i).upper j := (_S.sourceInside i j).2.1
  have hPacketInside (i : κ) : packet i ⊆ arena :=
    (hPacket i).trans ((PrivateWrapper.nativeRoom_subset_localArena mesh T q y start height i).trans
      (PrivateWrapper.local_subset_arena mesh T q y start height level length left right spineY hT _S.sourceX i))
  have hPacketPair : Pairwise fun i j => Disjoint (packet i) (packet j) :=
    _S.port_families_pairwise_disjoint packet hPacket
  have hRemainder : wrapper \ (∅ ∪ producers) = arena := by
    simp only [Finset.empty_union, wrapper, Finset.union_sdiff_distrib, Finset.sdiff_self,
      Finset.union_empty]
    ext u
    simp only [Finset.mem_sdiff]
    exact ⟨And.left, fun hu => ⟨hu, fun hp => Finset.disjoint_left.mp hApart hu hp⟩⟩
  have hResult := FiniteRegionTiling.close_nativePacketBulk (P := P) Finset.univ wrapper ∅ producer old packet
    (fun i _ => by
      rw [Finset.sdiff_empty]
      exact (Finset.subset_biUnion_of_mem producer (Finset.mem_univ i)).trans Finset.subset_union_right)
    (fun i _ => hOld i) (fun i _ j _ hij => hProducerPair hij)
    (fun i _ => by rw [hRemainder]; exact hPacketInside i)
    (fun i _ j _ hij => hPacketPair hij) (fun i _ => hProducer i)
    (fun hz => by
      rw [hRemainder] at hz ⊢
      exact hCollector hz)
    (by simpa only [Finset.empty_union] using hWhole)
  simpa only [Finset.empty_union] using hResult


end ContinuousRectangleTilings

