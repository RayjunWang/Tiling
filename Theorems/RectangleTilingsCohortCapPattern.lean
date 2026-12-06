import Theorems.RectangleTilingsPhysicalCohortConverter

/-!
# Local upper cap patterns inside a periodic cohort core

Unchanged core boxes give upper primitives directly. A supplied
cap pattern need cover only the chosen core pieces together with the
physical terminals, with the selected array footprints removed.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

namespace AuxiliaryBasePrimitiveCover

variable {M width : ℕ} {U : Finset (Site 3)} {B : ℕ}

def ofIndexed {ι : Type*} [Fintype ι] (box : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3)
    (hCount : Fintype.card ι ≤ B)
    (hPrim : ∀ t, AuxiliaryPeriodicPrimitive M width (box t) (normal t))
    (hDisj : Pairwise (fun t s => Disjoint (box t).finsetCells (box s).finsetCells))
    (hCover : (Finset.univ.biUnion fun t => (box t).finsetCells) = U) :
    AuxiliaryBasePrimitiveCover M width B U := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, hCount, box ∘ e, normal ∘ e, fun t => hPrim (e t), ?_, ?_⟩
  · intro a b h
    exact hDisj (fun h' => h (e.injective h'))
  · rw [← hCover]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨t, ht⟩ => ⟨e t, ht⟩, fun ⟨t, ht⟩ => ⟨e.symm t, by simpa using ht⟩⟩

theorem box_subset (C : AuxiliaryBasePrimitiveCover M width B U) (t : Fin C.count) :
    (C.box t).finsetCells ⊆ U := by
  intro u hu
  have hm : u ∈ Finset.univ.biUnion (fun t => (C.box t).finsetCells) :=
    Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hu⟩
  exact C.cover ▸ hm

def union {V : Finset (Site 3)} {B₂ : ℕ} (C : AuxiliaryBasePrimitiveCover M width B U)
    (D : AuxiliaryBasePrimitiveCover M width B₂ V) (hUV : Disjoint U V) :
    AuxiliaryBasePrimitiveCover M width (B + B₂) (U ∪ V) := by
  let box : Fin C.count ⊕ Fin D.count → HalfOpenLatticeBox 3 := Sum.elim C.box D.box
  let normal : Fin C.count ⊕ Fin D.count → Fin 3 := Sum.elim C.normal D.normal
  apply ofIndexed box normal
  · simp only [Fintype.card_sum, Fintype.card_fin]
    exact Nat.add_le_add C.count_le D.count_le
  · intro t
    rcases t with a | b
    · exact C.geometry a
    · exact D.geometry b
  · intro t s h
    rcases t with a | b <;> rcases s with c | d
    · exact C.disjoint (fun e => h (congrArg Sum.inl e))
    · exact hUV.mono (C.box_subset a) (D.box_subset d)
    · exact hUV.symm.mono (D.box_subset b) (C.box_subset c)
    · exact D.disjoint (fun e => h (congrArg Sum.inr e))
  · apply Eq.trans _ (congrArg₂ (· ∪ ·) C.cover D.cover)
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨t, ht⟩
      rcases t with a | b
      · exact Or.inl ⟨a, ht⟩
      · exact Or.inr ⟨b, ht⟩
    · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
      · exact ⟨.inl a, ha⟩
      · exact ⟨.inr b, hb⟩

def castRegion (C : AuxiliaryBasePrimitiveCover M width B U) {V : Finset (Site 3)}
    (h : U = V) : AuxiliaryBasePrimitiveCover M width B V := { C with cover := C.cover.trans h }

/-- A supplied positive tiling by sufficiently fat auxiliary bars
already is a whole-primitive cover, keeping the actual anchors and
the designated period side of each tile. -/
def ofAuxiliaryTiles (period c d : ℕ+) (width : ℕ) (hc : width ≤ c) (hd : width ≤ d)
    (tiles : Finset (AnchoredBox (auxiliaryBarPalette period c d)))
    (hDisj : (tiles : Set (AnchoredBox (auxiliaryBarPalette period c d))).PairwiseDisjoint
      AnchoredBox.finsetCells) :
    AuxiliaryBasePrimitiveCover period width tiles.card (tiles.biUnion AnchoredBox.finsetCells) := by
  classical
  have hs (a : ↥tiles) := auxiliaryBarPalette_shape a.val.tile.property
  choose normal hNorm hOther using hs
  have hCells (a : ↥tiles) : a.val.latticeBounds.finsetCells = a.val.finsetCells := by
    ext u
    rw [HalfOpenLatticeBox.mem_finsetCells_iff, a.val.latticeBounds_cells, a.val.mem_finsetCells_iff]
  have hWidths (a : ↥tiles) (j : Fin 3) :
      a.val.latticeBounds.upper j - a.val.latticeBounds.lower j = (a.val.tile.val j : ℕ) := by
    simp [AnchoredBox.latticeBounds]
  apply ofIndexed (fun a : ↥tiles => a.val.latticeBounds) normal
    (by rw [Fintype.card_coe])
  · intro a
    refine ⟨?_, ?_, ?_⟩
    · apply sub_pos.mp
      rw [hWidths, hNorm]
      exact Int.ofNat_lt.mpr period.pos
    · rw [hWidths, hNorm]
    · intro j hj
      rw [hWidths]
      rcases hOther a j hj with h | h
      · rw [h]
        exact_mod_cast hc
      · rw [h]
        exact_mod_cast hd
  · intro a b hne
    rw [hCells, hCells]
    exact hDisj a.property b.property (fun h => hne (Subtype.ext h))
  · ext u
    simp only [hCells, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ => ⟨a.val, a.property, ha⟩, fun ⟨a, ha, hu⟩ => ⟨⟨a, ha⟩, hu⟩⟩

theorem exists_ofAuxiliaryTiling (period c d : ℕ+) (width : ℕ) (hc : width ≤ c) (hd : width ≤ d)
    (U : Finset (Site 3)) (hU : FiniteRegionTiling (auxiliaryBarPalette period c d) U) :
    ∃ count, Nonempty (AuxiliaryBasePrimitiveCover period width count U) := by
  obtain ⟨tiles, hDisj, he⟩ := hU
  exact ⟨tiles.card, ⟨(ofAuxiliaryTiles period c d width hc hd tiles hDisj).castRegion he⟩⟩

end AuxiliaryBasePrimitiveCover

namespace CohortCoreCover

variable {M width : ℕ} {U : Finset (Site 3)} (C : CohortCoreCover M width U)

def pieces (J : Finset (Fin C.count)) : Finset (Site 3) :=
  J.biUnion fun t => (C.box t).finsetCells

theorem pieces_subset (J : Finset (Fin C.count)) : C.pieces J ⊆ U := by
  intro u hu
  obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hu
  exact C.box_subset t ht

theorem pieces_disjoint_complement (J : Finset (Fin C.count)) :
    Disjoint (C.pieces J) (C.pieces (Finset.univ \ J)) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨t, ht, htu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨s, hs, hsu⟩ := Finset.mem_biUnion.mp hv
  exact Finset.disjoint_left.mp (C.disjoint (fun (he : t = s) =>
    (Finset.mem_sdiff.mp hs).2 (by simpa only [← he] using ht))) htu hsu

theorem pieces_union_complement (J : Finset (Fin C.count)) :
    C.pieces J ∪ C.pieces (Finset.univ \ J) = U := by
  apply Eq.trans _ C.cover
  ext u
  simp only [pieces, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
  constructor
  · rintro (⟨t, _, h⟩ | ⟨t, _, h⟩) <;> exact ⟨t, h⟩
  · rintro ⟨t, h⟩
    by_cases ht : t ∈ J
    · exact Or.inl ⟨t, ht, h⟩
    · exact Or.inr ⟨t, ht, h⟩

def pieces_auxiliaryCover (hw : 0 < width) (J : Finset (Fin C.count)) :
    AuxiliaryBasePrimitiveCover M width J.card (C.pieces J) := by
  classical
  have h (t : ↥J) : ∃ j, AuxiliaryPeriodicPrimitive M width (C.box t.val) j := by
    obtain ⟨free, hp⟩ := C.periodic t.val
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ free := by
      by_cases h : free = 0
      · exact ⟨1, by rw [h]; decide⟩
      · exact ⟨0, Ne.symm h⟩
    refine ⟨j, ⟨?_, hp j hj, fun k _ => C.fat t.val k⟩⟩
    exact sub_pos.mp ((Int.ofNat_lt.mpr hw).trans_le (C.fat t.val j))
  choose normal hnormal using h
  apply AuxiliaryBasePrimitiveCover.ofIndexed (fun t : ↥J => C.box t.val) normal
    (by rw [Fintype.card_coe]) hnormal
  · intro t s h
    exact C.disjoint (fun he => h (Subtype.ext he))
  · ext u
    simp only [pieces, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨t, ht⟩ => ⟨t.val, t.property, ht⟩, fun ⟨t, hJ, ht⟩ => ⟨⟨t, hJ⟩, ht⟩⟩

/-- Only the selected core pieces participate in the cap pattern.
Its upper cover joins the unchanged periodic pieces exactly. -/
def assemble_auxiliaryCover_from_localPattern (hw : 0 < width)
    (J : Finset (Fin C.count)) {F T : Finset (Site 3)} {capBound : ℕ}
    (hDisj : Disjoint F U) (hT : T ⊆ F ∪ C.pieces J)
    (cap : AuxiliaryBasePrimitiveCover M width capBound ((F ∪ C.pieces J) \ T)) :
    AuxiliaryBasePrimitiveCover M width (capBound + (Finset.univ \ J).card) ((F ∪ U) \ T) := by
  let V := C.pieces J
  let W := C.pieces (Finset.univ \ J)
  have hs : Disjoint (F ∪ V) W := Finset.disjoint_union_left.mpr
    ⟨hDisj.mono_right (C.pieces_subset _), C.pieces_disjoint_complement J⟩
  have hUnion : V ∪ W = U := C.pieces_union_complement J
  apply (cap.union (C.pieces_auxiliaryCover hw (Finset.univ \ J))
    (hs.mono_left Finset.sdiff_subset)).castRegion
  change ((F ∪ V) \ T) ∪ W = (F ∪ U) \ T
  rw [← hUnion]
  ext u
  simp only [Finset.mem_union, Finset.mem_sdiff]
  have hn : u ∈ W → u ∉ T := fun h hw' => Finset.disjoint_left.mp hs (hT hw') h
  tauto

open ProjectedArray in
/-- Compile the actual array-cap room pattern together with all
unchanged periodic cells, preserving the original upper region. -/
def assemble_auxiliaryCover_from_localArrayPattern
    {P : Finset (Box 4)} {period : ℕ+} (core : CohortCoreCover period width U)
    (hw : 0 < width) (J : Finset (Fin core.count)) {F : Finset (Site 3)}
    {i : Fin 4} {O : HalfOpenLatticeBox 3} {scale gap front arrayBound capBound : ℕ}
    (A : PhysicalCohortArrayPattern P period i F O scale gap front arrayBound)
    (hDisj : Disjoint F U) (hO : O.finsetCells ⊆ core.pieces J)
    (cap : AuxiliaryBasePrimitiveCover period width capBound ((F ∪ core.pieces J) \ A.region)) :
    AuxiliaryBasePrimitiveCover period width (capBound + (Finset.univ \ J).card) ((F ∪ U) \ A.region) :=
  core.assemble_auxiliaryCover_from_localPattern hw J hDisj
    (A.region_subset_room.trans (hO.trans Finset.subset_union_right)) cap

end CohortCoreCover

open ProjectedArray in
/-- A supplied actual cap tiling by auxiliary bars is sufficient for
the positive original converter. Only the marked core pieces and
the physical input terminals occur in this auxiliary tiling. -/
theorem TwoAxisCondition.exists_positiveLiteralCohortConverter_from_localAuxiliaryTiling
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ lower upper : ℕ, 0 < lower ∧ 0 < upper ∧
      ∀ (i : Fin 4) (start cut : ℤ) (height scale gap K : ℕ)
        (D F N : Finset (Site 3)) (O : HalfOpenLatticeBox 3)
        (core : CohortCoreCover M (max lower upper) N)
        (marked : Finset (Fin core.count))
        (A : PhysicalCohortArrayPattern P M i F O scale gap (cut - start).toNat K),
        start + (lower : ℤ) ≤ cut → cut + (upper : ℤ) ≤ start + (height : ℤ) →
        (M : ℕ) ∣ height → F ∪ N ⊆ D → Disjoint F N → O.finsetCells ⊆ core.pieces marked →
        FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P i) (D \ (F ∪ N)) →
        ∀ (c d : ℕ+), upper ≤ c → upper ≤ d →
        FiniteRegionTiling (auxiliaryBarPalette M c d) ((F ∪ core.pieces marked) \ A.region) →
        ∃ bound, ∃ cover : AuxiliaryBasePrimitiveCover M upper bound ((F ∪ N) \ A.region),
          ∃ exports : Fin cover.count → HalfOpenLatticeBox 4,
            let top := start + (height : ℤ)
            let ports := Finset.univ.biUnion fun t => (exports t).finsetCells
            (∀ t, let support := i.succAbove (cover.normal t)
              (exports t).lower support = (cover.box t).lower (cover.normal t) ∧
              (exports t).upper support = (cover.box t).upper (cover.normal t) ∧
              (exports t).upper i = top ∧
              ∀ j ≠ support, 0 < (exports t).upper j - (exports t).lower j ∧
                (exports t).upper j - (exports t).lower j ≤ (upper : ℤ)) ∧
            Pairwise (fun t s => Disjoint (exports t).finsetCells (exports s).finsetCells) ∧
            ports ⊆ literalTailRegion i cut top ((F ∪ N) \ A.region) ∧
            FiniteRegionTiling P (extrudedRegion i start height D \
              ((literalPrefixRegion i start cut F ∪ literalTailRegion i cut top A.region) ∪ ports)) ∧
            finiteRegionCharge P ports = finiteRegionCharge P (literalTailRegion i cut top ((F ∪ N) \ A.region)) := by
  obtain ⟨L, U, hL, hU, hFill⟩ := hP.exists_positiveLiteralCohortConverter_threshold_four M hM
  refine ⟨L, U, hL, hU, ?_⟩
  intro i start cut height scale gap K D F N O core marked A hF hR hDiv hFit hDisj hO hExterior c d hc hd hCap
  let low := core.weakenWidth (le_max_left L U)
  let high := core.weakenWidth (le_max_right L U)
  have hSub : O.finsetCells ⊆ high.pieces marked := hO
  obtain ⟨capBound, ⟨cap⟩⟩ := AuxiliaryBasePrimitiveCover.exists_ofAuxiliaryTiling M c d U
    hc hd ((F ∪ high.pieces marked) \ A.region) hCap
  let cover := CohortCoreCover.assemble_auxiliaryCover_from_localArrayPattern high hU marked A hDisj hSub cap
  have hArray : A.region ⊆ F ∪ N :=
    A.region_subset_room.trans ((hO.trans (core.pieces_subset marked)).trans Finset.subset_union_right)
  exact ⟨_, cover, hFill i start cut height _ D F N A.region low cover hF hR hDiv hFit hDisj hArray hExterior⟩

end ContinuousRectangleTilings

