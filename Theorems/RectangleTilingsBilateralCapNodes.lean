import Theorems.RectangleTilingsBilateralBoundaryReceivers
import Theorems.RectangleTilingsBoundaryCapFamilyJoin

/-! Literal lower and upper cap nodes have an exact finite disjoint ownership ledger. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

@[ext] structure BilateralCapIndex {coarse : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart coarse region)
    (ambient : HalfOpenLatticeBox 3) where
  side : Bool
  owner : Fin A.count
  face : owner ∈ boundaryHostCells A ambient 0 side

noncomputable instance {coarse : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart coarse region)
    (ambient : HalfOpenLatticeBox 3) : Fintype (BilateralCapIndex A ambient) :=
  Fintype.ofInjective (fun v : BilateralCapIndex A ambient => (v.side, v.owner))
    (fun _ _ h => BilateralCapIndex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

theorem bilateralCapIndex_card_le {coarse : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart coarse region) (ambient : HalfOpenLatticeBox 3) :
    Fintype.card (BilateralCapIndex A ambient) ≤ 2 * A.count := by
  have hh := Fintype.card_le_of_injective (fun v : BilateralCapIndex A ambient => (v.side, v.owner))
    (fun _ _ h => BilateralCapIndex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using hh

def bilateralCapSource {coarse : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart coarse region)
    (ambient : HalfOpenLatticeBox 3) (oldHeight buffer wing : ℕ) (capHeight : Bool → ℕ)
    (v : BilateralCapIndex A ambient) : HalfOpenLatticeBox 3 :=
  boundaryFullCap (A.cell v.owner) 0 v.side oldHeight buffer wing (capHeight v.side)

def bilateralCapPrefix {coarse : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart coarse region)
    (ambient : HalfOpenLatticeBox 3) (wing depth : ℕ) (v : BilateralCapIndex A ambient) : HalfOpenLatticeBox 3 :=
  bilateralReceiverPrefix (A.cell v.owner) (bilateralReceiverInner (A.cell v.owner) wing) v.side depth

theorem bilateralCapPrefix_nested {coarse : ℕ} {region : Finset (Site 3)}
    (A : ExteriorFatChart coarse region) (ambient : HalfOpenLatticeBox 3) (wing depth : ℕ)
    (hDepth : depth ≤ coarse) (hWing : 2 * wing ≤ coarse) (v : BilateralCapIndex A ambient) :
    (bilateralCapPrefix A ambient wing depth v).IsNestedIn (A.cell v.owner) := by
  intro j
  have hw := A.width v.owner j
  have hd := Int.ofNat_le.mpr hDepth
  have hg := Int.ofNat_le.mpr hWing
  push_cast at hg
  by_cases hj : j = 0
  · subst j
    have hw0 := A.width v.owner 0
    cases hs : v.side <;> simp only [bilateralCapPrefix, bilateralReceiverPrefix, HalfOpenLatticeBox.axisSlab,
      Function.update_self, hs, Bool.false_eq_true, if_false, if_true] <;> exact ⟨by omega, by omega, by omega⟩
  · simp only [bilateralCapPrefix, bilateralReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
      bilateralReceiverInner, if_neg hj]
    exact ⟨by omega, by omega, by omega⟩

theorem bilateralCapSource_disjoint_region {coarse : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart coarse region) (ambient : HalfOpenLatticeBox 3) (hInside : region ⊆ ambient.finsetCells)
    (oldHeight buffer wing : ℕ) (capHeight : Bool → ℕ) (v : BilateralCapIndex A ambient) :
    Disjoint (bilateralCapSource A ambient oldHeight buffer wing capHeight v).finsetCells region := by
  apply Finset.disjoint_left.mpr
  intro u hc hu
  have ha := (ambient.mem_finsetCells_iff u).mp (hInside hu) 0
  have hf := (mem_boundaryHostCells A ambient 0 v.side v.owner).mp v.face
  change u ∈ (boundaryFullCap (A.cell v.owner) 0 v.side oldHeight buffer wing (capHeight v.side)).finsetCells at hc
  rw [boundaryFullCap_as_slab] at hc
  have hn := ((A.cell v.owner).mem_axisSlab_finsetCells 0 _ _ u).mp hc
  cases hs : v.side <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hf hn <;> omega

theorem bilateralCapSources_pairwise_disjoint {coarse : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart coarse region) (hCoarse : 0 < coarse)
    (ambient : HalfOpenLatticeBox 3) (hInside : region ⊆ ambient.finsetCells)
    (oldHeight buffer wing : ℕ) (capHeight : Bool → ℕ)
    (hSpan : ambient.lower 0 ≤ ambient.upper 0) :
    Pairwise fun v w : BilateralCapIndex A ambient =>
      Disjoint (bilateralCapSource A ambient oldHeight buffer wing capHeight v).finsetCells
        (bilateralCapSource A ambient oldHeight buffer wing capHeight w).finsetCells := by
  intro v w hNe
  apply Finset.disjoint_left.mpr
  intro u hv hw
  have hV := hv
  have hW := hw
  change u ∈ (boundaryFullCap (A.cell v.owner) 0 v.side oldHeight buffer wing (capHeight v.side)).finsetCells at hV
  change u ∈ (boundaryFullCap (A.cell w.owner) 0 w.side oldHeight buffer wing (capHeight w.side)).finsetCells at hW
  rw [boundaryFullCap_as_slab] at hV hW
  have hV' := ((A.cell v.owner).mem_axisSlab_finsetCells 0 _ _ u).mp hV
  have hW' := ((A.cell w.owner).mem_axisSlab_finsetCells 0 _ _ u).mp hW
  by_cases hs : v.side = w.side
  · have hOwner : (v.owner : Fin A.count) ≠ w.owner := by
      intro he
      apply hNe
      exact BilateralCapIndex.ext hs he
    have hVhost := (A.boundaryHost_update_mem hCoarse ambient 0 v.side v.owner v.face u).mpr hV'.2.2
    have hWhost := (A.boundaryHost_update_mem hCoarse ambient 0 w.side w.owner w.face u).mpr hW'.2.2
    rw [← hs] at hWhost
    exact Set.disjoint_left.mp (A.disjoint hOwner)
      (((A.cell v.owner).mem_finsetCells_iff _).mp hVhost) (((A.cell w.owner).mem_finsetCells_iff _).mp hWhost)
  · have hfV := (mem_boundaryHostCells A ambient 0 v.side v.owner).mp v.face
    have hfW := (mem_boundaryHostCells A ambient 0 w.side w.owner).mp w.face
    by_cases hvT : v.side = true
    · have hwF : w.side = false := by
        cases hw : w.side
        · rfl
        · exact (hs (hvT.trans hw.symm)).elim
      simp only [if_pos hvT] at hfV hV'
      simp only [hwF, Bool.false_eq_true, if_false] at hfW hW'
      omega
    · have hvF : v.side = false := by
        cases hv : v.side
        · rfl
        · exact (hvT hv).elim
      have hwT : w.side = true := by
        cases hw : w.side
        · exact (hs (hvF.trans hw.symm)).elim
        · rfl
      simp only [if_neg hvT] at hfV hV'
      simp only [if_pos hwT] at hfW hW'
      omega

theorem bilateralCapPrefixes_pairwise_disjoint {coarse : ℕ} {region : Finset (Site 3)}
    (A : ExteriorFatChart coarse region) (ambient : HalfOpenLatticeBox 3) (wing depth : ℕ)
    (hDepth : 2 * depth ≤ coarse) (hWing : 2 * wing ≤ coarse) :
    Pairwise fun v w : BilateralCapIndex A ambient => Disjoint
      (bilateralCapPrefix A ambient wing depth v).finsetCells (bilateralCapPrefix A ambient wing depth w).finsetCells := by
  intro v w hNe
  by_cases hOwner : (v.owner : Fin A.count) = w.owner
  · have hs : v.side ≠ w.side := by
      intro he
      apply hNe
      exact BilateralCapIndex.ext he hOwner
    apply Finset.disjoint_left.mpr
    intro u hv hw
    have hV := ((bilateralCapPrefix A ambient wing depth v).mem_finsetCells_iff u).mp hv 0
    have hW := ((bilateralCapPrefix A ambient wing depth w).mem_finsetCells_iff u).mp hw 0
    have hWidth := A.width v.owner 0
    have hD := Int.ofNat_le.mpr hDepth
    push_cast at hD
    simp only [bilateralCapPrefix, bilateralReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_self] at hV hW
    rw [← hOwner] at hW
    by_cases hvT : v.side = true
    · have hwF : w.side = false := by
        cases hw : w.side
        · rfl
        · exact (hs (hvT.trans hw.symm)).elim
      simp only [if_pos hvT] at hV
      simp only [hwF, Bool.false_eq_true, if_false] at hW
      omega
    · have hvF : v.side = false := by
        cases hv : v.side
        · rfl
        · exact (hvT hv).elim
      have hwT : w.side = true := by
        cases hw : w.side
        · exact (hs (hvF.trans hw.symm)).elim
        · rfl
      simp only [if_neg hvT] at hV
      simp only [if_pos hwT] at hW
      omega
  · apply Finset.disjoint_left.mpr
    intro u hv hw
    have hDV : depth ≤ coarse := by omega
    exact Set.disjoint_left.mp (A.disjoint hOwner)
      (((A.cell v.owner).mem_finsetCells_iff u).mp ((bilateralCapPrefix_nested A ambient wing depth hDV hWing v).finsetCells_subset hv))
      (((A.cell w.owner).mem_finsetCells_iff u).mp ((bilateralCapPrefix_nested A ambient wing depth hDV hWing w).finsetCells_subset hw))

theorem bilateralCapNodes_pairwise_disjoint {coarse : ℕ} {region : Finset (Site 3)}
    (A : ExteriorFatChart coarse region) (hCoarse : 0 < coarse)
    (ambient : HalfOpenLatticeBox 3) (hInside : region ⊆ ambient.finsetCells)
    (oldHeight buffer wing depth : ℕ) (capHeight : Bool → ℕ)
    (hSpan : ambient.lower 0 ≤ ambient.upper 0) (hDepth : 2 * depth ≤ coarse) (hWing : 2 * wing ≤ coarse) :
    Pairwise fun v w : BilateralCapIndex A ambient => Disjoint
      ((bilateralCapSource A ambient oldHeight buffer wing capHeight v).finsetCells ∪ (bilateralCapPrefix A ambient wing depth v).finsetCells)
      ((bilateralCapSource A ambient oldHeight buffer wing capHeight w).finsetCells ∪ (bilateralCapPrefix A ambient wing depth w).finsetCells) := by
  intro v w hNe
  have hDepth' : depth ≤ coarse := by omega
  have hPrefix (v : BilateralCapIndex A ambient) : (bilateralCapPrefix A ambient wing depth v).finsetCells ⊆ region :=
    (bilateralCapPrefix_nested A ambient wing depth hDepth' hWing v).finsetCells_subset.trans (A.cell_subset v.owner)
  apply Finset.disjoint_left.mpr
  intro u hv hw
  rcases Finset.mem_union.mp hv with hv | hv <;> rcases Finset.mem_union.mp hw with hw | hw
  · exact Finset.disjoint_left.mp (bilateralCapSources_pairwise_disjoint A (Int.natCast_pos.mpr hCoarse) ambient hInside
      oldHeight buffer wing capHeight hSpan hNe) hv hw
  · exact Finset.disjoint_left.mp (bilateralCapSource_disjoint_region A ambient hInside oldHeight buffer wing capHeight v) hv (hPrefix w hw)
  · exact Finset.disjoint_left.mp (bilateralCapSource_disjoint_region A ambient hInside oldHeight buffer wing capHeight w) hw (hPrefix v hv)
  · exact Finset.disjoint_left.mp (bilateralCapPrefixes_pairwise_disjoint A ambient wing depth hDepth hWing hNe) hv hw

theorem bilateralCapSources_union {coarse : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart coarse region) (ambient : HalfOpenLatticeBox 3)
    (oldHeight buffer wing : ℕ) (capHeight : Bool → ℕ) :
    (Finset.univ.biUnion fun v : BilateralCapIndex A ambient =>
      (bilateralCapSource A ambient oldHeight buffer wing capHeight v).finsetCells) =
      boundaryFullCaps A ambient 0 false oldHeight buffer wing (capHeight false) ∪
        boundaryFullCaps A ambient 0 true oldHeight buffer wing (capHeight true) := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨v, _, hu⟩ := Finset.mem_biUnion.mp hu
    by_cases hs : v.side = true
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨v.owner, ?_, ?_⟩
      · simpa only [hs] using v.face
      · simpa only [bilateralCapSource, hs] using hu
    · have hf : v.side = false := by cases hv : v.side; rfl; exact (hs hv).elim
      apply Finset.mem_union_left
      apply Finset.mem_biUnion.mpr
      refine ⟨v.owner, ?_, ?_⟩
      · simpa only [hf] using v.face
      · simpa only [bilateralCapSource, hf] using hu
  · intro hu
    rcases Finset.mem_union.mp hu with hl | hh
    · obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp hl
      exact Finset.mem_biUnion.mpr ⟨⟨false, v, hv⟩, Finset.mem_univ _, hu⟩
    · obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp hh
      exact Finset.mem_biUnion.mpr ⟨⟨true, v, hv⟩, Finset.mem_univ _, hu⟩

theorem bilateralCapPrefixes_union {coarse : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart coarse region) (ambient : HalfOpenLatticeBox 3) (wing depth : ℕ) :
    (Finset.univ.biUnion fun v : BilateralCapIndex A ambient => (bilateralCapPrefix A ambient wing depth v).finsetCells) =
      Finset.univ.biUnion (fun v =>
        (bilateralReceiverPrefix (A.cell v) (bilateralReceiverInner (A.cell v) wing) false
          (if v ∈ boundaryHostCells A ambient 0 false then depth else 0)).finsetCells ∪
        (bilateralReceiverPrefix (A.cell v) (bilateralReceiverInner (A.cell v) wing) true
          (if v ∈ boundaryHostCells A ambient 0 true then depth else 0)).finsetCells) := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨v, _, hu⟩ := Finset.mem_biUnion.mp hu
    apply Finset.mem_biUnion.mpr
    refine ⟨v.owner, Finset.mem_univ _, ?_⟩
    by_cases hs : v.side = true
    · have hf : v.owner ∈ boundaryHostCells A ambient 0 true := by simpa only [hs] using v.face
      exact Finset.mem_union_right _ (by simpa only [if_pos hf, bilateralCapPrefix, hs] using hu)
    · have hs' : v.side = false := by cases hv : v.side; rfl; exact (hs hv).elim
      have hf : v.owner ∈ boundaryHostCells A ambient 0 false := by simpa only [hs'] using v.face
      exact Finset.mem_union_left _ (by simpa only [if_pos hf, bilateralCapPrefix, hs'] using hu)
  · intro hu
    obtain ⟨v, _, hu⟩ := Finset.mem_biUnion.mp hu
    rcases Finset.mem_union.mp hu with hl | hh
    · by_cases hv : v ∈ boundaryHostCells A ambient 0 false
      · exact Finset.mem_biUnion.mpr ⟨⟨false, v, hv⟩, Finset.mem_univ _, by simpa only [if_pos hv] using hl⟩
      · simp only [if_neg hv, bilateralReceiverPrefix_zero] at hl
        exact (Finset.notMem_empty _ hl).elim
    · by_cases hv : v ∈ boundaryHostCells A ambient 0 true
      · exact Finset.mem_biUnion.mpr ⟨⟨true, v, hv⟩, Finset.mem_univ _, by simpa only [if_pos hv] using hh⟩
      · simp only [if_neg hv, bilateralReceiverPrefix_zero] at hh
        exact (Finset.notMem_empty _ hh).elim

end ContinuousRectangleTilings
