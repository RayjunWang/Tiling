import Theorems.RectangleTilingsAtlasEndpointGaps
import Theorems.RectangleTilingsForeignGridAttachment

/-! Keep whole owner cells while the stationary atlas removes long rods. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical

def ExteriorFatChart.of_box (B : HalfOpenLatticeBox 3) (fat : ℤ)
    (h : ∀ j, fat ≤ B.upper j - B.lower j) : ExteriorFatChart fat B.finsetCells where
  count := 1
  cell := fun _ => B
  root := 0
  cover := by simp
  disjoint := fun _ _ hn => (hn (Subsingleton.elim _ _)).elim
  width := fun _ => h
  connected := fun v => (Subsingleton.elim 0 v) ▸ Relation.ReflTransGen.refl

/-- The omitted shapes are the actual `J \ K` boxes. The retained
enclosures in `K` rejoin as whole cells, regardless of unrelated
coarse cuts crossing their interiors. Each has a free outside face. -/
theorem exists_retainedEnclosureAtlas {ι : Type} (B : HalfOpenLatticeBox 3)
    (J K : Finset ι) (E : ι → HalfOpenLatticeBox 3) (fat : ℕ)
    (hKeep : K ⊆ J) (hB : ∀ j, B.lower j < B.upper j)
    (hGaps : EndpointGaps J B E fat)
    (hNest : ∀ p ∈ J, (E p).IsNestedIn B)
    (hPos : ∀ p ∈ J, ∀ j, (E p).lower j < (E p).upper j)
    (hSpan : ∀ p ∈ J, NonspanningTwo B (E p))
    (hPair : (J : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) 1) :
    ∃ A : ExteriorFatChart fat (cohortCommonExterior B (J \ K) E),
      A.count ≤ ((2 * J.card + 2) * (2 * J.card + 2)) ^ 3 + K.card ∧
      ∀ p ∈ K, ∃ v, A.cell v = E p := by
  let level := endpointLevels J B E
  have hAmbient (j : Fin 3) : B.lower j ∈ level j ∧ B.upper j ∈ level j := by
    simp [level, endpointLevels]
  have hEndpoints (p : ι) (hp : p ∈ J) (j : Fin 3) :
      (E p).lower j ∈ level j ∧ (E p).upper j ∈ level j := by
    simp only [level, endpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨p, hp, rfl⟩))⟩
  have hSite (p : ι) (hp : p ∈ J) : ∃ axis reflected,
      enclosureFaceNeighborSite (E p) axis reflected ∈ cohortCommonExterior B J E := by
    obtain ⟨axis, _, _, hSide, _⟩ := hSpan p hp
    rcases hSide with h | h
    · exact ⟨axis, true, enclosureFaceNeighborSite_mem_exterior B J E p hp (E p) rfl axis true
        (hNest p hp) (hPos p hp) h (fun q hq hn => hPair hp hq hn.symm)⟩
    · exact ⟨axis, false, enclosureFaceNeighborSite_mem_exterior B J E p hp (E p) rfl axis false
        (hNest p hp) (hPos p hp) h (fun q hq hn => hPair hp hq hn.symm)⟩
  have hNonempty : (cohortCommonExterior B J E).Nonempty := by
    by_cases empty : J = ∅
    · refine ⟨B.lower, ?_⟩
      simpa only [cohortCommonExterior, empty, Finset.biUnion_empty, Finset.sdiff_empty] using
        (B.mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hB j⟩)
    · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨axis, reflected, point⟩ := hSite p hp
      exact ⟨_, point⟩
  obtain ⟨n, cells, root, hn, hCover, hDisj, hWidth, hGrid, hPath⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid level B J E (2 * J.card + 2) fat
      (endpointLevels_card J B E) hAmbient hEndpoints hGaps
      (connected_exterior J B E hNest hPos hSpan hPair) hNonempty
  let coarse : ExteriorFatChart fat (cohortCommonExterior B J E) :=
    ⟨n, cells, root, hCover, hDisj, hWidth, hPath⟩
  let pieces (p : ↥K) := (E p.val).finsetCells
  let patch (p : ↥K) : ExteriorFatChart fat (pieces p) := ExteriorFatChart.of_box (E p.val) fat
    (fun j => hGaps j _ _ (hEndpoints p.val (hKeep p.property) j).1
      (hEndpoints p.val (hKeep p.property) j).2 (hPos p.val (hKeep p.property) j))
  have hAway (p : ↥K) : Disjoint (cohortCommonExterior B J E) (pieces p) := by
    exact Finset.disjoint_left.mpr (fun _ hu hp => (Finset.mem_sdiff.mp hu).2
      (Finset.mem_biUnion.mpr ⟨p.val, hKeep p.property, hp⟩))
  have hDistinct : Pairwise fun p q : ↥K => Disjoint (pieces p) (pieces q) :=
    fun p q hn => (hPair (hKeep p.property) (hKeep q.property) (fun he => hn (Subtype.ext he))).disjoint_finsetCells
      (by norm_num)
  have hJoin (p : ↥K) : ∃ v w, FatRectangularFaceAdjacent fat (coarse.cell v) ((patch p).cell w) := by
    have hp := hKeep p.property
    obtain ⟨axis, reflected, hs⟩ := hSite p.val hp
    obtain ⟨v, hMeet, hTan⟩ := coarse.enclosure_face_grid_neighbor level hGrid (E p.val) axis reflected
      (hEndpoints p.val hp) (hPos p.val hp) hs
    refine ⟨v, (patch p).root, axis, ?_, ?_⟩
    · change (coarse.cell v).upper axis = (E p.val).lower axis ∨
        (E p.val).upper axis = (coarse.cell v).lower axis
      cases reflected
      · exact Or.inr hMeet
      · exact Or.inl hMeet.symm
    · intro j hj
      simpa only [patch, ExteriorFatChart.of_box, min_comm, max_comm] using hTan j hj
  obtain ⟨A, hA, _, hCells⟩ := coarse.attach_preserving pieces patch hAway hDistinct hJoin
  have hExact : cohortCommonExterior B J E ∪ Finset.univ.biUnion pieces =
      cohortCommonExterior B (J \ K) E := by
    ext u
    simp only [cohortCommonExterior, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
      Finset.mem_univ, true_and, pieces]
    constructor
    · rintro (⟨hU, hNo⟩ | ⟨p, hU⟩)
      · exact ⟨hU, fun ⟨p, hp, hu⟩ => hNo ⟨p, hp.1, hu⟩⟩
      · refine ⟨(hNest p.val (hKeep p.property)).finsetCells_subset hU, ?_⟩
        rintro ⟨q, ⟨hq, hNo⟩, hv⟩
        have hn : p.val ≠ q := by
          intro he
          exact hNo (he ▸ p.property)
        exact Finset.disjoint_left.mp ((hPair (hKeep p.property) hq hn).disjoint_finsetCells
          (by norm_num)) hU hv
    · rintro ⟨hU, hNo⟩
      by_cases ha : ∃ p ∈ J, u ∈ (E p).finsetCells
      · obtain ⟨p, hp, hu⟩ := ha
        have hk : p ∈ K := by
          by_contra h
          exact hNo ⟨p, ⟨hp, h⟩, hu⟩
        exact Or.inr ⟨⟨p, hk⟩, hu⟩
      · exact Or.inl ⟨hU, ha⟩
  have hFinal : ∃ A' : ExteriorFatChart fat (cohortCommonExterior B J E ∪ Finset.univ.biUnion pieces),
      A'.count ≤ ((2 * J.card + 2) * (2 * J.card + 2)) ^ 3 + K.card ∧
      ∀ p ∈ K, ∃ v, A'.cell v = E p := by
    refine ⟨A, ?_, fun p hp => hCells ⟨p, hp⟩ (patch ⟨p, hp⟩).root⟩
    rw [hA]
    change n + (∑ _ : ↥K, (1 : ℕ)) ≤ _
    simpa using Nat.add_le_add_right hn K.card
  exact hExact ▸ hFinal

end ContinuousRectangleTilings
