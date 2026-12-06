import Theorems.RectangleTilingsProjectedWindowOutlet

/-! Positive outlets retaining a fixed finite family of whole physical holes. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

attribute [local irreducible] boundedChargeSumCatalogue boxChargeCatalogueThree

private noncomputable def finitePhysicalOutletAlphabet (P : Finset (Box 3)) (M N oldCount : ℕ) :
    Finset (RectangleChargeRing P) := by
  classical
  exact ((boundedChargeSumCatalogue (boxChargeCatalogueThree P M) N).product
    (boundedChargeSumCatalogue (boxChargeCatalogueThree P M) oldCount)).image (fun p => p.2 - p.1)

/-- The minimum thickness of the physical old hole is chosen before its
bound and before the late packet separation. The old hole is never cut. -/
theorem TwoAxisCondition.exists_positiveFinitePhysicalWindowOutlet_disjointFarLayer_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ N oldCount oldBound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {U : Finset (Site 3)} (R : HalfOpenLatticeBox 3) (A : ExteriorFatChart fat U)
        (oldMark sourceMark : Fin A.count) (oldN : ℕ) (old : Fin oldN → HalfOpenLatticeBox 3)
        (source : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool),
      oldMark ≠ sourceMark → oldN ≤ oldCount → A.count ≤ N →
      Disjoint U (R.farLayerBox i reflected height).finsetCells →
      (∀ p, (old p).IsNestedIn (A.cell oldMark)) →
      (∀ p j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
        (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
      (∀ p, A.HoleClear clear oldMark (old p)) →
      Pairwise (fun p q => (old p).SeparatedBy (old q) (clear : ℤ)) →
      (A.cell sourceMark).IsNestedIn R → source.IsNestedIn (A.cell sourceMark) →
      (if reflected then source.lower i = R.lower i else source.upper i = R.upper i) →
      ((a * M + gap : ℕ) : ℤ) ≤ source.upper i - source.lower i →
      (∀ j ≠ i, 2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ source.upper j - source.lower j) →
      ∃ X : ExteriorReceiver P M a K gap R,
        X.source = source ∧ X.axis = i ∧ X.reflected = reflected ∧ X.height = height ∧
        (∀ j ≠ i, source.lower j ≤ X.frame.frame.box.lower j ∧ X.frame.frame.box.upper j ≤ source.upper j) ∧
        FiniteRegionTiling P ((U \ (Finset.univ.biUnion fun p => (old p).finsetCells)) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P (U \ (Finset.univ.biUnion fun p => (old p).finsetCells)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hP.exists_positiveMarkedFaceHoleFamilies_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a hMinA haM N oldCount oldBound => ?_⟩
  have ha : 0 < a := hMin.trans_le hMinA
  let alphabet := finitePhysicalOutletAlphabet P M N oldCount
  obtain ⟨K, packets⟩ :=
    hP.exists_uniform_directedFacePackets_with_margin M a M.pos ha haM hM alphabet
  obtain ⟨fat, clear, hFat, hClear, fill⟩ := fill N (max K oldCount) (max oldBound (2 * (a * M)))
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hg hh U R A w v oldN old source i reflected hNe hOldCount hN hFar hOldNest hOldWidth hOldClear
    hOldSep hNest hSource hFace hDepth hWidth
  let oldRegion := Finset.univ.biUnion fun p => (old p).finsetCells
  have hOldDisjoint : (Set.univ : Set (Fin oldN)).PairwiseDisjoint (fun p => (old p).finsetCells) := by
    intro p _ r _ hpr
    exact (hOldSep hpr).disjoint_finsetCells (Int.natCast_nonneg clear)
  let C := R.farLayerBox i reflected height
  let cell (b : Bool) := if b then C else source
  have hSourceR : source.IsNestedIn R := fun j =>
    ⟨(hNest j).1.trans (hSource j).1, (hSource j).2.1, (hSource j).2.2.trans (hNest j).2.2⟩
  obtain ⟨W, hAxis, hLevel, hWin⟩ :=
    R.exists_partialFarLayerFrame source i reflected height (a * M + gap) hSourceR hFace hDepth hh
  let q := finiteRegionCharge P oldRegion - finiteRegionCharge P U
  have hMem : q ∈ alphabet := by
    apply Finset.mem_image.mpr
    refine ⟨(finiteRegionCharge P U, finiteRegionCharge P oldRegion), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨A.charge_mem_boundedCatalogue hP M M.pos hM hN,
      hP.boxUnion_charge_mem_boundedCatalogue_three M M.pos hM hOldCount old hOldDisjoint⟩
  have hWide (j : Fin 3) (hj : j ≠ W.frame.axis) :
      2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ W.frame.box.upper j - W.frame.box.lower j := by
    have hj' : j ≠ i := by simpa only [hAxis] using hj
    rw [hWin j hj']
    have h := hWidth j hj'
    omega
  obtain ⟨packet, _⟩ := packets cell gap W q hMem hWide
  have hH : 0 < height := (Nat.mul_pos ha M.pos).trans_le ((Nat.le_add_right _ _).trans hh)
  let out : ExteriorReceiver P M a K gap R := ⟨source, i, reflected, height, hH, W, q, packet, hAxis, hLevel⟩
  have hFrame (j : Fin 3) (hj : j ≠ W.frame.axis) :
      source.lower j ≤ W.frame.box.lower j ∧ W.frame.box.upper j ≤ source.upper j := by
    have hi := W.frame.inset j hj
    have hD : (0 : ℤ) ≤ ((a * M + gap : ℕ) : ℤ) := Int.natCast_nonneg _
    rcases (W.key_pair false).mpr (Or.inl rfl) with he | he
    · rw [← he] at hi
      change source.lower j + _ ≤ _ ∧ _ ∧ _ ≤ source.upper j ∧ _ at hi
      omega
    · rw [← he] at hi
      change _ ∧ source.lower j + _ ≤ _ ∧ _ ∧ _ ≤ source.upper j at hi
      omega
  have hDisj : Disjoint U C.finsetCells := hFar
  have hCpos (j : Fin 3) : C.lower j < C.upper j := by
    by_cases hj : j = i
    · subst j
      have hp : (0 : ℤ) < height := Int.natCast_pos.mpr hH
      cases reflected <;> simp [C] <;> omega
    · have hF : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
      have hn := hNest j
      have hw := A.width v j
      change (R.farLayerBox i reflected height).lower j < (R.farLayerBox i reflected height).upper j
      simp [HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
      omega
  have hHostFace : if reflected then (A.cell v).lower i = R.lower i else (A.cell v).upper i = R.upper i := by
    have hn := hNest i
    have hs := hSource i
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace ⊢ <;> omega
  have hClose : A.closedFace v i (!reflected) := by
    apply A.closedFace_of_full_obstacle (Int.natCast_pos.mpr hFat) v C i (!reflected) hDisj hCpos
    · intro j hj
      simpa [C, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
        using And.intro (hNest j).1 (hNest j).2.2
    · cases reflected <;> simpa [C] using hHostFace
  have hActual : W.frame.level = if !reflected then source.upper W.frame.axis else source.lower W.frame.axis := by
    rw [hAxis]
    cases reflected <;> simp at hLevel hFace ⊢ <;> omega
  have hShared : if !reflected then source.upper W.frame.axis = (A.cell v).upper W.frame.axis
      else source.lower W.frame.axis = (A.cell v).lower W.frame.axis := by
    rw [hAxis]
    cases reflected <;> simp at hFace hHostFace ⊢ <;> omega
  have hSrcPos : source.lower W.frame.axis < source.upper W.frame.axis := by
    rw [hAxis]
    have hapos : (0 : ℤ) < a * (M : ℕ) := by exact_mod_cast Nat.mul_pos ha M.pos
    have hgpos : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
    push_cast at hDepth
    omega
  obtain ⟨H, hUnion, hNested, hThickness, hHoleClear, hSep⟩ :=
    packet.exists_closedFaceSourceWindowInventory W ha A v (!reflected) hg
      ⟨(hSource W.frame.axis).1, (hSource W.frame.axis).2.2⟩
      (fun j hj => ⟨(hSource j).1.trans (hFrame j hj).1, (hFrame j hj).2.trans (hSource j).2.2⟩)
      hActual hShared (hAxis.symm ▸ hClose) hSrcPos
  let incoming := source.finsetCells ∩ packet.region
  change (Finset.univ.biUnion fun p => (H p).finsetCells) = incoming at hUnion
  have hSourceU : source.finsetCells ⊆ U := hSource.finsetCells_subset.trans (A.cell_subset v)
  have hIn : incoming ⊆ U := Finset.inter_subset_left.trans hSourceU
  have hOldIn : oldRegion ⊆ U := by
    intro x hx
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
    exact (A.cell_subset w) ((hOldNest p).finsetCells_subset hp)
  have hIO : Disjoint incoming oldRegion := by
    apply Finset.disjoint_left.mpr
    intro x hx ho
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp ho
    exact Set.disjoint_left.mp (A.disjoint hNe.symm)
      (((A.cell v).mem_finsetCells_iff x).mp
        (hSource.finsetCells_subset (Finset.mem_inter.mp hx).1))
      (((A.cell w).mem_finsetCells_iff x).mp ((hOldNest p).finsetCells_subset hp))
  let mark : Bool → Fin A.count := fun b => if b then v else w
  let n : Bool → ℕ := fun b => if b then packet.count else oldN
  let holes : ∀ b : Bool, Fin (n b) → HalfOpenLatticeBox 3 := fun b =>
    match b with
    | false => old
    | true => H
  have hExact : (Finset.univ.biUnion fun b => Finset.univ.biUnion fun p => (holes b p).finsetCells) =
      oldRegion ∪ incoming := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨b, p, hp⟩
      cases b
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩)
      · exact Or.inr (hUnion ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩)
    · rintro (ho | hin)
      · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp ho
        exact ⟨false, p, hp⟩
      · rw [← hUnion] at hin
        obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hin
        exact ⟨true, p, hp⟩
  have hMarkInj : Function.Injective mark := by
    intro b c he
    cases b <;> cases c
    · rfl
    · exact (hNe he).elim
    · exact (hNe he.symm).elim
    · rfl
  have hFill := fill A mark n holes hMarkInj hN
    (fun b => by cases b; exact hOldCount.trans (le_max_right _ _); exact packet.count_le.trans (le_max_left _ _))
    (fun b => by cases b; exact hOldNest; exact hNested)
    (fun b => by
      cases b
      · intro p j
        exact ⟨(hOldWidth p j).1, (hOldWidth p j).2.trans (Int.ofNat_le.mpr (le_max_left _ _))⟩
      · intro p j
        exact ⟨(Int.ofNat_le.mpr hMinA).trans (hThickness p j).1,
          (hThickness p j).2.trans (Int.ofNat_le.mpr (le_max_right _ _))⟩)
    (fun b => by cases b; exact hOldClear; exact hHoleClear)
    (fun b => by
      cases b
      · exact hOldSep
      · exact hSep)
  rw [hExact] at hFill
  have hZero : finiteRegionCharge P (U \ (oldRegion ∪ incoming)) = 0 := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.union_subset hOldIn hIn),
      finiteRegionCharge_union _ _ _ hIO.symm]
    have hc : finiteRegionCharge P incoming = -q := packet.sourceCharge
    rw [hc]
    dsimp [q]
    ring
  have hApart : Disjoint (U \ (oldRegion ∪ incoming)) packet.region := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    have hU := (Finset.mem_sdiff.mp hx).1
    rcases Finset.mem_union.mp (packet.incident hp) with he | he
    · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he, hp⟩))
    · exact Finset.disjoint_left.mp hDisj hU he
  have hPacketOld : Disjoint packet.region oldRegion := by
    apply Finset.disjoint_left.mpr
    intro x hp ho
    rcases Finset.mem_union.mp (packet.incident hp) with hs | hc
    · exact Finset.disjoint_left.mp hIO (Finset.mem_inter.mpr ⟨hs, hp⟩) ho
    · exact Finset.disjoint_left.mp hDisj (hOldIn ho) hc
  have hPartition : (U \ (oldRegion ∪ incoming)) ∪ packet.region =
      (U \ oldRegion) ∪ out.output := by
    ext x
    have hI : x ∈ packet.region → x ∈ source.finsetCells ∨ x ∈ C.finsetCells :=
      fun h => Finset.mem_union.mp (packet.incident h)
    have hB : x ∈ source.finsetCells → x ∈ U := fun hx => hSourceU hx
    have hO : x ∈ packet.region → x ∉ oldRegion := fun hp ho => Finset.disjoint_left.mp hPacketOld hp ho
    change _ ↔ x ∈ (U \ oldRegion) ∪ (C.finsetCells ∩ packet.region)
    simp only [incoming, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro (⟨hU, hNot⟩ | hp)
      · exact Or.inl ⟨hU, fun ho => hNot (Or.inl ho)⟩
      · rcases hI hp with hs | hc
        · exact Or.inl ⟨hB hs, hO hp⟩
        · exact Or.inr ⟨hc, hp⟩
    · rintro (⟨hU, hNot⟩ | ⟨_, hp⟩)
      · by_cases hp : x ∈ packet.region
        · exact Or.inr hp
        · exact Or.inl ⟨hU, fun h => h.elim hNot (fun hs => hp hs.2)⟩
      · exact Or.inr hp
  refine ⟨out, rfl, rfl, rfl, rfl, fun j hj => hFrame j (by simpa only [hAxis] using hj),
    hPartition ▸ (hFill hZero).union packet.positive hApart, ?_⟩
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hOldIn]
  exact packet.targetCharge.trans (by dsimp [q]; ring)

theorem TwoAxisCondition.exists_positiveFinitePhysicalWindowOutlet_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ N oldCount oldBound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {U : Finset (Site 3)} (R : HalfOpenLatticeBox 3) (A : ExteriorFatChart fat U)
        (oldMark sourceMark : Fin A.count) (oldN : ℕ) (old : Fin oldN → HalfOpenLatticeBox 3)
        (source : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool),
      oldMark ≠ sourceMark → oldN ≤ oldCount → A.count ≤ N → U ⊆ R.finsetCells →
      (∀ p, (old p).IsNestedIn (A.cell oldMark)) →
      (∀ p j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
        (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
      (∀ p, A.HoleClear clear oldMark (old p)) →
      Pairwise (fun p q => (old p).SeparatedBy (old q) (clear : ℤ)) →
      (A.cell sourceMark).IsNestedIn R → source.IsNestedIn (A.cell sourceMark) →
      (if reflected then source.lower i = R.lower i else source.upper i = R.upper i) →
      ((a * M + gap : ℕ) : ℤ) ≤ source.upper i - source.lower i →
      (∀ j ≠ i, 2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ source.upper j - source.lower j) →
      ∃ X : ExteriorReceiver P M a K gap R,
        X.source = source ∧ X.axis = i ∧ X.reflected = reflected ∧ X.height = height ∧
        (∀ j ≠ i, source.lower j ≤ X.frame.frame.box.lower j ∧ X.frame.frame.box.upper j ≤ source.upper j) ∧
        FiniteRegionTiling P ((U \ (Finset.univ.biUnion fun p => (old p).finsetCells)) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P (U \ (Finset.univ.biUnion fun p => (old p).finsetCells)) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_positiveFinitePhysicalWindowOutlet_disjointFarLayer_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a ha haM N oldCount oldBound => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := fill a ha haM N oldCount oldBound
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hGap hHeight U R A head tail n old source i direction hMark hCount hN hSub
  exact fill gap height hGap hHeight R A head tail n old source i direction
    hMark hCount hN ((R.disjoint_farLayerBox i direction height).mono_left hSub)

end ContinuousRectangleTilings


