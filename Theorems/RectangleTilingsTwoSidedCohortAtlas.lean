import Theorems.RectangleTilingsTwoSidedCohortNetwork
import Theorems.RectangleTilingsAuxiliaryPrimitiveBoundary
import Theorems.RectangleTilingsSparsePaletteSeparation

/-! Literal cuts and positive lattice gaps for the regular cohort atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem HalfOpenLatticeBox.separatedBy_one_of_disjoint_rightHalo {d : ℕ}
    {A B : HalfOpenLatticeBox d} (hA : ∀ j, A.lower j < A.upper j)
    (hB : ∀ j, B.lower j < B.upper j)
    (h : Disjoint A.finsetCells (paletteHalo B 1).finsetCells) :
    A.SeparatedBy B 1 := by
  have h' : Disjoint A.cells (paletteHalo B 1).cells := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp h ((A.mem_finsetCells_iff x).mpr hx)
      (((paletteHalo B 1).mem_finsetCells_iff x).mpr hy)
  obtain ⟨j, hj | hj⟩ := HalfOpenLatticeBox.separatedBy_zero_of_disjoint hA
    (fun j => by have hj := hB j; change B.lower j - 1 < B.upper j + 1; omega) h'
  · exact ⟨j, Or.inl (by change A.upper j + 0 ≤ B.lower j - 1 at hj; omega)⟩
  · exact ⟨j, Or.inr (by change B.upper j + 1 + 0 ≤ A.lower j at hj; omega)⟩

theorem placedGridRoom_separated_of_distinct_sites (T : ℕ) (hT : 0 < T)
    {p q : Site 3} (h : p ≠ q) :
    (placedGridRoom T p).SeparatedBy (placedGridRoom T q) (T : ℤ) := by
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ q j := by
    by_contra! he
    exact h (funext he)
  have hp : 0 < gridPitch T := by unfold gridPitch; positivity
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have h := mul_le_mul_of_nonneg_right (show p j + 1 ≤ q j by omega) hp.le
    rw [add_mul, one_mul] at h
    exact ⟨j, Or.inl (by change p j * gridPitch T + 3 * (T : ℤ) + T ≤ q j * gridPitch T
                         linarith [show gridPitch T = 4 * (T : ℤ) from rfl])⟩
  · have h := mul_le_mul_of_nonneg_right (show q j + 1 ≤ p j by omega) hp.le
    rw [add_mul, one_mul] at h
    exact ⟨j, Or.inr (by change q j * gridPitch T + 3 * (T : ℤ) + T ≤ p j * gridPitch T
                         linarith [show gridPitch T = 4 * (T : ℤ) from rfl])⟩

theorem ProtectedNetworkLayout.rooms_separated_of_grid_sites {V E : Type} {T : ℕ}
    (L : ProtectedNetworkLayout V E (T : ℤ)) (hT : 0 < T)
    (p : V → Site 3) (hSites : ∀ v, L.room v = placedGridRoom T (p v)) :
    Pairwise fun v u => (L.room v).SeparatedBy (L.room u) (T : ℤ) := by
  intro v u hn
  rw [hSites v, hSites u]
  apply placedGridRoom_separated_of_distinct_sites T hT
  intro hp
  have hBox : L.room v = L.room u := by rw [hSites v, hSites u, hp]
  have hd := L.outer_disjoint (show (Sum.inl v : V ⊕ E) ≠ Sum.inl u from
    fun h => hn (Sum.inl.inj h))
  change Disjoint (L.room v).finsetCells (L.room u).finsetCells at hd
  have hAnchor : (L.room v).lower ∈ (L.room v).finsetCells := by
    apply ((L.room v).mem_finsetCells_iff _).mpr
    intro j
    refine ⟨le_rfl, ?_⟩
    rw [hSites v]
    have ht := Int.natCast_pos.mpr hT
    simp only [placedGridRoom]
    omega
  exact Finset.disjoint_left.mp hd hAnchor (by rw [← hBox]; exact hAnchor)

namespace LiteralCohortTags

open PrivateCohortComb

variable {ι : Type} {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ}
  (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
  (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
    ↥(cohortCombMembers S level len start top z))
  (side : Slot S level len start top → Bool)

theorem twoSidedCohortLayout_meshEndpoints (T : ℕ) (hT : 0 < T)
    (z : Cut S level len start top) :
    let L := twoSidedCohortLayout S level len start top W order side T hT z
    (∀ v j, ((T : ℤ) ∣ (L.room v).lower j) ∧ ((T : ℤ) ∣ (L.room v).upper j) ∧
      ((T : ℤ) ∣ (L.roomCore v).lower j) ∧ ((T : ℤ) ∣ (L.roomCore v).upper j)) ∧
    ∀ t j, ((T : ℤ) ∣ (L.corridor t).lower j) ∧ ((T : ℤ) ∣ (L.corridor t).upper j) ∧
      ((T : ℤ) ∣ (L.corridorCore t).lower j) ∧ ((T : ℤ) ∣ (L.corridorCore t).upper j) := by
  intro L
  let e := cohortRoutingAxes.symm
  refine ⟨?_, ?_⟩
  · intro v j
    have hR := placedGridRoom_meshEndpoints T ((W z).roomSite v) (e j)
    have hC := placedGridCore_meshEndpoints T ((W z).roomSite v) (e j)
    exact ⟨hR.1, hR.2, hC.1, hC.2⟩
  · intro t j
    have h := (W z).skeleton.placedLink_meshEndpoints T t (e j)
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

theorem commonTwoSidedCohortLayout_avoids (T : ℕ) (hT : 0 < T)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena)
    (R : HalfOpenLatticeBox 3)
    (hAvoid : ∀ z, Disjoint ((W z).physical T hT).arena (R.reindex cohortRoutingAxes).finsetCells) :
    Disjoint (commonTwoSidedCohortLayout S level len start top W order side T hT hPair).arena R.finsetCells := by
  classical
  unfold commonTwoSidedCohortLayout
  rw [ProtectedNetworkLayout.sigmaFamily_arena]
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨z, _, hZ⟩ := Finset.mem_biUnion.mp hx
  have ht := disjoint_reindexRegion cohortRoutingAxes.symm (hAvoid z)
  rw [← twoSidedCohortLayout_arena S level len start top W order side T hT z,
    HalfOpenLatticeBox.reindex_finsetCells, reindexRegion_symm_reindex] at ht
  exact Finset.disjoint_left.mp ht hZ hy

theorem commonTwoSidedCohortLayout_within (T fat : ℕ) (hT : 0 < T)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena)
    (B grid : HalfOpenLatticeBox 3)
    (hGrid : ∀ j, (B.reindex cohortRoutingAxes).lower j + (fat : ℤ) ≤ grid.lower j * gridPitch T ∧
      grid.upper j * gridPitch T + (fat : ℤ) ≤ (B.reindex cohortRoutingAxes).upper j)
    (hFits : ∀ z, ((W z).physical T hT).arena ⊆
      (stretchedLatticeBox (fun _ t => t * gridPitch T) grid).finsetCells) :
    (commonTwoSidedCohortLayout S level len start top W order side T hT hPair).arena ⊆
      (⟨fun j => B.lower j + (fat : ℤ), fun j => B.upper j - (fat : ℤ)⟩ :
        HalfOpenLatticeBox 3).finsetCells := by
  classical
  unfold commonTwoSidedCohortLayout
  rw [ProtectedNetworkLayout.sigmaFamily_arena]
  intro x hx
  obtain ⟨z, _, hZ⟩ := Finset.mem_biUnion.mp hx
  rw [twoSidedCohortLayout_arena, mem_reindexRegion] at hZ
  have h := ((stretchedLatticeBox (fun _ t => t * gridPitch T) grid).mem_finsetCells_iff _).mp
    (hFits z hZ)
  apply (HalfOpenLatticeBox.mem_finsetCells_iff _ x).mpr
  intro j
  have hb := hGrid (cohortRoutingAxes.symm j)
  have hh := h (cohortRoutingAxes.symm j)
  simp only [HalfOpenLatticeBox.reindex, reindexSite_apply, Equiv.apply_symm_apply] at hb
  change grid.lower (cohortRoutingAxes.symm j) * gridPitch T ≤
      ((reindexSite cohortRoutingAxes.symm).symm x) (cohortRoutingAxes.symm j) ∧
    ((reindexSite cohortRoutingAxes.symm).symm x) (cohortRoutingAxes.symm j) <
      grid.upper (cohortRoutingAxes.symm j) * gridPitch T at hh
  have he : ((reindexSite cohortRoutingAxes.symm).symm x) (cohortRoutingAxes.symm j) = x j := by
    change x (cohortRoutingAxes (cohortRoutingAxes.symm j)) = x j
    rw [Equiv.apply_symm_apply]
  rw [he] at hh
  change B.lower j + (fat : ℤ) ≤ x j ∧ x j < B.upper j - (fat : ℤ)
  omega

theorem commonTwoSidedCohortLayout_roomSites (T : ℕ) (hT : 0 < T)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena)
    (v : CohortRooms S level len start top) :
    (commonTwoSidedCohortLayout S level len start top W order side T hT hPair).room v =
      placedGridRoom T (reindexSite cohortRoutingAxes.symm ((W v.1).roomSite v.2)) := rfl

theorem commonTwoSidedCohortLayout_rooms_separated (T : ℕ) (hT : 0 < T)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena) :
    Pairwise fun v u => ((commonTwoSidedCohortLayout S level len start top W order side T hT hPair).room v).SeparatedBy
      ((commonTwoSidedCohortLayout S level len start top W order side T hT hPair).room u) (T : ℤ) :=
  (commonTwoSidedCohortLayout S level len start top W order side T hT hPair).rooms_separated_of_grid_sites hT
    (fun v => reindexSite cohortRoutingAxes.symm ((W v.1).roomSite v.2))
    (commonTwoSidedCohortLayout_roomSites W order side T hT hPair)

theorem commonTwoSidedCohortLayout_meshEndpoints (T : ℕ) (hT : 0 < T)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena) :
    let L := commonTwoSidedCohortLayout S level len start top W order side T hT hPair
    (∀ v j, ((T : ℤ) ∣ (L.room v).lower j) ∧ ((T : ℤ) ∣ (L.room v).upper j) ∧
      ((T : ℤ) ∣ (L.roomCore v).lower j) ∧ ((T : ℤ) ∣ (L.roomCore v).upper j)) ∧
    ∀ t j, ((T : ℤ) ∣ (L.corridor t).lower j) ∧ ((T : ℤ) ∣ (L.corridor t).upper j) ∧
      ((T : ℤ) ∣ (L.corridorCore t).lower j) ∧ ((T : ℤ) ∣ (L.corridorCore t).upper j) :=
  ⟨fun v j => (twoSidedCohortLayout_meshEndpoints W order side T hT v.1).1 v.2 j,
    fun t j => (twoSidedCohortLayout_meshEndpoints W order side T hT t.1).2 t.2 j⟩

end LiteralCohortTags

end ContinuousRectangleTilings

