import Theorems.RectangleTilingsProjectedMarkedOutlet
import Theorems.RectangleTilingsSourceWindowInventory

/-! Positive native outlets in a prescribed proper subwindow of one marked cell. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

attribute [local irreducible] boundedChargeSumCatalogue boxChargeCatalogueThree

private noncomputable def windowOutletAlphabet (P : Finset (Box 3)) (M N : ℕ) :
    Finset (RectangleChargeRing P) := by
  classical
  exact (boundedChargeSumCatalogue (boxChargeCatalogueThree P M) N).image Neg.neg

/-- The early native chart and its count stay fixed. A later emitting
subbox `S` of the marked cell steers the outgoing packet into an actual
coarse receiver window. The source fragments are installed in the
original whole marked cell, with its original internal fatness. -/
theorem TwoAxisCondition.exists_positiveProjectedWindowOutlet_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ N : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {U : Finset (Site 3)} (R : HalfOpenLatticeBox 3) (A : ExteriorFatChart fat U)
        (v : Fin A.count) (S : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool),
      A.count ≤ N → U ⊆ R.finsetCells → (A.cell v).IsNestedIn R → S.IsNestedIn (A.cell v) →
      (if reflected then S.lower i = R.lower i else S.upper i = R.upper i) →
      ((a * M + gap : ℕ) : ℤ) ≤ S.upper i - S.lower i →
      (∀ j ≠ i, 2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ S.upper j - S.lower j) →
      ∃ X : ExteriorReceiver P M a K gap R,
        X.source = S ∧ X.axis = i ∧ X.reflected = reflected ∧ X.height = height ∧
        (∀ j ≠ i, S.lower j ≤ X.frame.frame.box.lower j ∧ X.frame.frame.box.upper j ≤ S.upper j) ∧
        FiniteRegionTiling P (U ∪ X.output) ∧ finiteRegionCharge P X.output = -finiteRegionCharge P U := by
  classical
  obtain ⟨D, hD, fill⟩ := hP.exists_positiveMarkedFaceHoleFamilies_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a hMinA haM N => ?_⟩
  have ha : 0 < a := hMin.trans_le hMinA
  let alphabet := windowOutletAlphabet P M N
  obtain ⟨K, packets⟩ :=
    hP.exists_uniform_directedFacePackets_with_margin M a M.pos ha haM hM alphabet
  obtain ⟨fat, clear, hFat, hClear, fill⟩ := fill N K (2 * (a * M))
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hg hh U R A v S i reflected hN hSub hNest hSource hFace hDepth hWidth
  let C := R.farLayerBox i reflected height
  let cell (b : Bool) := if b then C else S
  have hSourceR : S.IsNestedIn R := fun j => ⟨(hNest j).1.trans (hSource j).1,
    (hSource j).2.1, (hSource j).2.2.trans (hNest j).2.2⟩
  obtain ⟨W, hAxis, hLevel, hWin⟩ :=
    R.exists_partialFarLayerFrame S i reflected height (a * M + gap) hSourceR hFace hDepth hh
  let q := -finiteRegionCharge P U
  have hMem : q ∈ alphabet :=
    Finset.mem_image.mpr ⟨finiteRegionCharge P U, A.charge_mem_boundedCatalogue hP M M.pos hM hN, rfl⟩
  have hWide (j : Fin 3) (hj : j ≠ W.frame.axis) :
      2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ W.frame.box.upper j - W.frame.box.lower j := by
    have hj' : j ≠ i := by simpa only [hAxis] using hj
    rw [hWin j hj']
    have h := hWidth j hj'
    omega
  obtain ⟨packet, _⟩ := packets cell gap W q hMem hWide
  have hH : 0 < height := (Nat.mul_pos ha M.pos).trans_le ((Nat.le_add_right _ _).trans hh)
  let out : ExteriorReceiver P M a K gap R := ⟨S, i, reflected, height, hH, W, q, packet, hAxis, hLevel⟩
  have hFrame (j : Fin 3) (hj : j ≠ W.frame.axis) :
      S.lower j ≤ W.frame.box.lower j ∧ W.frame.box.upper j ≤ S.upper j := by
    have hi := W.frame.inset j hj
    have hD : (0 : ℤ) ≤ ((a * M + gap : ℕ) : ℤ) := Int.natCast_nonneg _
    rcases (W.key_pair false).mpr (Or.inl rfl) with he | he
    · rw [← he] at hi
      change S.lower j + _ ≤ _ ∧ _ ∧ _ ≤ S.upper j ∧ _ at hi
      omega
    · rw [← he] at hi
      change _ ∧ S.lower j + _ ≤ _ ∧ _ ∧ _ ≤ S.upper j at hi
      omega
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
  have hHostFace : if reflected then (A.cell v).lower i = R.lower i
      else (A.cell v).upper i = R.upper i := by
    have hn := hNest i
    have hs := hSource i
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace ⊢ <;> omega
  have hClose : A.closedFace v i (!reflected) := by
    apply A.closedFace_of_full_obstacle (Int.natCast_pos.mpr hFat) v C i (!reflected) hDisj hCpos
    · intro j hj
      simpa [C, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
        using And.intro (hNest j).1 (hNest j).2.2
    · cases reflected <;> simpa [C] using hHostFace
  have hActual : W.frame.level = if !reflected then S.upper W.frame.axis else S.lower W.frame.axis := by
    rw [hAxis]
    cases reflected <;> simp at hLevel hFace ⊢ <;> omega
  have hShared : if !reflected then S.upper W.frame.axis = (A.cell v).upper W.frame.axis
      else S.lower W.frame.axis = (A.cell v).lower W.frame.axis := by
    rw [hAxis]
    cases reflected <;> simp at hFace hHostFace ⊢ <;> omega
  have hSrcPos : S.lower W.frame.axis < S.upper W.frame.axis := by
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
  let incoming := S.finsetCells ∩ packet.region
  have hExact : (Finset.univ.biUnion fun _ : Unit => Finset.univ.biUnion fun p => (H p).finsetCells) = incoming := by
    simp only [Finset.univ_unique, Finset.singleton_biUnion]
    exact hUnion
  have hSourceU : S.finsetCells ⊆ U := hSource.finsetCells_subset.trans (A.cell_subset v)
  have hIn : incoming ⊆ U := Finset.inter_subset_left.trans hSourceU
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
    have hI : x ∈ packet.region → x ∈ S.finsetCells ∨ x ∈ C.finsetCells :=
      fun h => Finset.mem_union.mp (packet.incident h)
    have hB : x ∈ S.finsetCells → x ∈ U := fun hx => hSourceU hx
    change _ ↔ x ∈ U ∪ (C.finsetCells ∩ packet.region)
    simp only [incoming, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  exact ⟨out, rfl, rfl, rfl, rfl, fun j hj => hFrame j (by simpa only [hAxis] using hj),
    hPartition ▸ (hFill hZero).union packet.positive hApart, packet.targetCharge⟩

end ContinuousRectangleTilings
