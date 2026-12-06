import Theorems.RectangleTilingsCentralReceiverExterior
import Theorems.RectangleTilingsMarkedChartHoleFamilies

/-! A positive outlet from a marked tall cell while all other chart apertures stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

/-- A smaller emitting box shares its complete face with the far layer.
The normal cut and the tangential window are both literal. -/
theorem HalfOpenLatticeBox.exists_partialFarLayerFrame
    (R B : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool) (height D : ℕ)
    (hInside : B.IsNestedIn R)
    (hFace : if reflected then B.lower i = R.lower i else B.upper i = R.upper i)
    (hDepth : (D : ℤ) ≤ B.upper i - B.lower i) (hHeight : D ≤ height) :
    let C := R.farLayerBox i reflected height
    ∃ W : OrientedFatFaceFrame (fun b : Bool => if b then C else B) D false true,
      W.frame.axis = i ∧ W.frame.level = (if reflected then R.lower i else R.upper i) ∧
      ∀ j ≠ i, W.frame.box.upper j - W.frame.box.lower j = B.upper j - B.lower j - 2 * (D : ℤ) := by
  intro C
  let cell (b : Bool) := if b then C else B
  have hTangent (j : Fin 3) (hj : j ≠ i) : C.lower j = R.lower j ∧ C.upper j = R.upper j := by
    simp [C, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  have hHeight' : (D : ℤ) ≤ (height : ℤ) := Int.ofNat_le.mpr hHeight
  cases reflected
  · have hPlane : B.upper i = R.upper i := hFace
    have hCPlane : C.lower i = R.upper i := by simp [C]
    let F : FatFaceFrame cell D := FatFaceFrame.of_sharedFace false true i (R.upper i) hPlane hCPlane
      (by change B.lower i ≤ R.upper i - (D : ℤ); omega)
      (by change R.upper i + (D : ℤ) ≤ C.upper i; simp [C, add_le_add_iff_left, hHeight'])
    refine ⟨⟨F, Or.inl ⟨rfl, rfl⟩⟩, rfl, rfl, fun j hj => ?_⟩
    have hn := hInside j
    simp only [F, FatFaceFrame.of_sharedFace, if_neg hj, cell, Bool.false_eq_true, if_false,
      if_true, (hTangent j hj).1, (hTangent j hj).2, min_eq_left hn.2.2, max_eq_left hn.1]
    omega
  · have hPlane : B.lower i = R.lower i := hFace
    have hCPlane : C.upper i = R.lower i := by simp [C]
    let F : FatFaceFrame cell D := FatFaceFrame.of_sharedFace true false i (R.lower i) hCPlane hPlane
      (by change C.lower i ≤ R.lower i - (D : ℤ); simp [C]; omega)
      (by change R.lower i + (D : ℤ) ≤ B.upper i; omega)
    refine ⟨⟨F, Or.inr ⟨rfl, rfl⟩⟩, rfl, rfl, fun j hj => ?_⟩
    have hn := hInside j
    simp only [F, FatFaceFrame.of_sharedFace, if_neg hj, cell, Bool.false_eq_true, if_false,
      if_true, (hTangent j hj).1, (hTangent j hj).2, min_eq_right hn.2.2, max_eq_right hn.1]
    omega

theorem HalfOpenLatticeBox.disjoint_farLayerBox (R : HalfOpenLatticeBox 3)
    (i : Fin 3) (reflected : Bool) (height : ℕ) : Disjoint R.finsetCells (R.farLayerBox i reflected height).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hr := (R.mem_finsetCells_iff x).mp hx i
  have hc := ((R.farLayerBox i reflected height).mem_finsetCells_iff x).mp hy i
  cases reflected <;> simp at hc <;> omega

theorem DirectedFacePacket.exists_closedFaceSourceInventory
    {P : Finset (Box 3)} {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {M a K gap clear : ℕ} {src dst : V}
    (W : OrientedFatFaceFrame cell (a * M + gap) src dst)
    {q : RectangleChargeRing P}
    (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) q gap) (ha : 0 < a)
    {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (v : Fin A.count) (upper : Bool) (hGap : clear ≤ gap) (hFat : 0 ≤ fat)
    (hCell : cell src = A.cell v)
    (hLevel : W.frame.level = if upper then (cell src).upper W.frame.axis
      else (cell src).lower W.frame.axis)
    (hClosed : A.closedFace v W.frame.axis upper)
    (hPos : (cell src).lower W.frame.axis < (cell src).upper W.frame.axis) :
    ∃ H : Fin packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = (cell src).finsetCells ∩ packet.region ∧
      (∀ p, (H p).IsNestedIn (A.cell v)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p, A.HoleClear clear v (H p)) ∧
      (Pairwise fun p r => (H p).SeparatedBy (H r) (clear : ℤ)) := by
  let X : OrientedFatFaceFrame cell (a * M + gap) dst src := ⟨W.frame, W.incident.symm⟩
  let Q : DirectedFacePacket (K := K) P (X.trim (a * M) gap le_rfl) (-q) gap :=
    { count := packet.count
      count_le := packet.count_le
      boxes := packet.boxes
      disjoint := packet.disjoint
      separated := packet.separated
      thickness := packet.thickness
      cross := packet.cross
      inside := packet.inside
      incident := by rw [Finset.union_comm]; exact packet.incident
      positive := packet.positive
      sourceCharge := by rw [neg_neg]; exact packet.targetCharge
      targetCharge := packet.sourceCharge }
  exact Q.exists_closedFaceTargetInventory X ha A v upper hGap (by rw [hCell]; exact fun j =>
    ⟨le_rfl, sub_nonneg.mp (hFat.trans (A.width v j)), le_rfl⟩)
    hLevel (by rw [hCell]; split <;> rfl) hClosed hPos

attribute [local irreducible] boundedChargeSumCatalogue boxChargeCatalogueThree

private noncomputable def outletAlphabet (P : Finset (Box 3)) (M N : ℕ) :
    Finset (RectangleChargeRing P) := by
  classical
  exact (boundedChargeSumCatalogue (boxChargeCatalogueThree P M) N).image Neg.neg

/-- Choose the local chart fatness using only its fixed count. One
marked wide cell then exports a packet with any later requested gap.
The fill consumes exactly the chart and the physical receiving fragment. -/
theorem TwoAxisCondition.exists_positiveProjectedMarkedOutlet_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ N : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {U : Finset (Site 3)} (R : HalfOpenLatticeBox 3) (A : ExteriorFatChart fat U)
        (v : Fin A.count) (i : Fin 3) (reflected : Bool),
      A.count ≤ N → U ⊆ R.finsetCells → (A.cell v).IsNestedIn R →
      (if reflected then (A.cell v).lower i = R.lower i else (A.cell v).upper i = R.upper i) →
      ((a * M + gap : ℕ) : ℤ) ≤ (A.cell v).upper i - (A.cell v).lower i →
      (∀ j ≠ i, 2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ (A.cell v).upper j - (A.cell v).lower j) →
      ∃ X : ExteriorReceiver P M a K gap R,
        X.axis = i ∧ X.reflected = reflected ∧ X.height = height ∧
        FiniteRegionTiling P (U ∪ X.output) ∧ finiteRegionCharge P X.output = -finiteRegionCharge P U := by
  classical
  obtain ⟨D, hD, fill⟩ := hP.exists_positiveMarkedFaceHoleFamilies_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a hMinA haM N => ?_⟩
  have ha : 0 < a := hMin.trans_le hMinA
  let alphabet := outletAlphabet P M N
  obtain ⟨K, packets⟩ :=
    hP.exists_uniform_directedFacePackets_with_margin M a M.pos ha haM hM alphabet
  obtain ⟨fat, clear, hFat, hClear, fill⟩ := fill N K (2 * (a * M))
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hg hh U R A v i reflected hN hSub hNest hFace hDepth hWidth
  let B := A.cell v
  let C := R.farLayerBox i reflected height
  let cell (b : Bool) := if b then C else B
  obtain ⟨W, hAxis, hLevel, hWin⟩ :=
    R.exists_partialFarLayerFrame B i reflected height (a * M + gap) hNest hFace hDepth hh
  let q := -finiteRegionCharge P U
  have hMem : q ∈ alphabet :=
    Finset.mem_image.mpr ⟨finiteRegionCharge P U, A.charge_mem_boundedCatalogue hP M M.pos hM hN, rfl⟩
  have hWide (j : Fin 3) (hj : j ≠ W.frame.axis) :
      2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ W.frame.box.upper j - W.frame.box.lower j := by
    have hj' : j ≠ i := by simpa only [hAxis] using hj
    rw [hWin j hj']
    have h := hWidth j hj'
    change _ ≤ B.upper j - B.lower j at h
    omega
  obtain ⟨packet, _⟩ := packets cell gap W q hMem hWide
  have hH : 0 < height := (Nat.mul_pos ha M.pos).trans_le ((Nat.le_add_right _ _).trans hh)
  let out : ExteriorReceiver P M a K gap R := ⟨B, i, reflected, height, hH, W, q, packet, hAxis, hLevel⟩
  have hDisj : Disjoint U C.finsetCells := (R.disjoint_farLayerBox i reflected height).mono_left hSub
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
  have hClose : A.closedFace v i (!reflected) := by
    apply A.closedFace_of_full_obstacle (Int.natCast_pos.mpr hFat) v C i (!reflected) hDisj hCpos
    · intro j hj
      simpa [C, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
        using And.intro (hNest j).1 (hNest j).2.2
    · cases reflected <;> simpa [C] using hFace
  have hActual : W.frame.level = if !reflected then (A.cell v).upper W.frame.axis
      else (A.cell v).lower W.frame.axis := by
    rw [hAxis]
    cases reflected <;> simp at hLevel hFace ⊢ <;> omega
  have hSrcPos : B.lower W.frame.axis < B.upper W.frame.axis := by
    have hw := A.width v W.frame.axis
    have hf : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
    change (A.cell v).lower W.frame.axis < (A.cell v).upper W.frame.axis
    omega
  obtain ⟨H, hUnion, hNested, hThickness, hHoleClear, hSep⟩ :=
    packet.exists_closedFaceSourceInventory W ha A v (!reflected) hg (Int.natCast_nonneg fat) rfl hActual
      (hAxis.symm ▸ hClose) hSrcPos
  let incoming := B.finsetCells ∩ packet.region
  have hExact : (Finset.univ.biUnion fun _ : Unit => Finset.univ.biUnion fun p => (H p).finsetCells) = incoming := by
    simp only [Finset.univ_unique, Finset.singleton_biUnion]
    exact hUnion
  have hIn : incoming ⊆ U := Finset.inter_subset_left.trans (A.cell_subset v)
  have hZero : finiteRegionCharge P (U \ incoming) = 0 := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hIn]
    have hc : finiteRegionCharge P incoming = -q := packet.sourceCharge
    simp [hc, q]
  have hFill := fill A (fun _ : Unit => v) (fun _ => packet.count) (fun _ => H)
    (fun _ _ _ => Subsingleton.elim _ _) hN (fun _ => packet.count_le)
    (fun _ => hNested) (fun _ p j => ⟨(Int.ofNat_le.mpr hMinA).trans (hThickness p j).1, by
      simpa only [Nat.cast_mul] using (hThickness p j).2⟩) (fun _ => hHoleClear) (fun _ => hSep)
  rw [hExact] at hFill
  have hApart : Disjoint (U \ incoming) packet.region := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    have hU := (Finset.mem_sdiff.mp hx).1
    rcases Finset.mem_union.mp (packet.incident hp) with he | he
    · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨he, hp⟩)
    · exact Finset.disjoint_left.mp hDisj hU he
  have hPartition : (U \ incoming) ∪ packet.region = U ∪ out.output := by
    ext x
    have hI : x ∈ packet.region → x ∈ B.finsetCells ∨ x ∈ C.finsetCells :=
      fun h => Finset.mem_union.mp (packet.incident h)
    have hB : x ∈ B.finsetCells → x ∈ U := fun hx => A.cell_subset v hx
    change _ ↔ x ∈ U ∪ (C.finsetCells ∩ packet.region)
    simp only [incoming, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  exact ⟨out, rfl, rfl, rfl, hPartition ▸ (hFill hZero).union packet.positive hApart, packet.targetCharge⟩

end ContinuousRectangleTilings
