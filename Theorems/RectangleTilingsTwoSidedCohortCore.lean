import Theorems.RectangleTilingsTwoSidedCohortAtlas
import Theorems.RectangleTilingsRegularLeadCohortCore
import Theorems.RectangleTilingsPlacedLeadUpperCohort
import Theorems.RectangleTilingsRefinedCohortArrayChoice

/-! Literal cap and lead attachments inside each actual placed cohort. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open PrivateCohortComb RectilinearNetworkSkeleton

variable {ι : Type} {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ}
  (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
  (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
    ↥(cohortCombMembers S level len start top z))
  (side : Slot S level len start top → Bool)

abbrev CohortNative (z : Cut S level len start top) := ↥(groups S level len start top z)

def localCohortNativeRoom (z : Cut S level len start top) (t : CohortNative z) :
    Room (CohortSize S level len start top z) :=
  terminal ((order z).symm ⟨.inl t.val, (inl_mem_cohortCombMembers S level len start top).mpr
    ((mem_groups S level len start top).mp t.property)⟩)

def localCohortOutputRoom (z : Cut S level len start top) :
    Room (CohortSize S level len start top z) :=
  terminal (cohortOutputIndex S level len start top order z)

theorem twoSidedCohortLayout_nativeRoom
    (q : Slot S level len start top → Site 3) (array : Cut S level len start top → Site 3)
    (hRead : ∀ z j, (W z).roomSite (terminal j) =
      reindexSite cohortRoutingAxes ((order z j).val.elim q array))
    (T : ℕ) (hT : 0 < T) (z : Cut S level len start top) (t : CohortNative z) :
    let L := twoSidedCohortLayout S level len start top W order side T hT z
    let into := localCohortNativeRoom order z t
    L.room into = placedGridRoom T (q t.val) ∧ L.roomCore into = placedGridCore T (q t.val) ∧
      annularArmIndex 2 (side t.val) ∈ L.arms into := by
  intro L into
  let j := (order z).symm ⟨.inl t.val, (inl_mem_cohortCombMembers S level len start top).mpr
    ((mem_groups S level len start top).mp t.property)⟩
  have hTag : (order z j).val = .inl t.val := by unfold j; rw [Equiv.apply_symm_apply]
  have hSite := hRead z j
  rw [hTag] at hSite
  refine ⟨?_, ?_, ?_⟩
  · change (placedGridRoom T ((W z).roomSite (terminal j))).reindex cohortRoutingAxes.symm = _
    rw [hSite]
    apply HalfOpenLatticeBox.ext <;> funext k <;>
      simp [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridRoom]
  · change (placedGridCore T ((W z).roomSite (terminal j))).reindex cohortRoutingAxes.symm = _
    rw [hSite]
    apply HalfOpenLatticeBox.ext <;> funext k <;>
      simp [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridCore]
  · let localSide (k : Fin (CohortSize S level len start top z + 1)) := (order z k).val.elim side (fun _ => false)
    have hArm := ((W z).physicalWithEntrances T hT (fun _ => cohortRoutingAxes.symm 2) localSide).reindex_arm
      cohortRoutingAxes.symm ((W z).physicalWithEntrances_has_arm T hT (fun _ => cohortRoutingAxes.symm 2) localSide j)
    have hSide : localSide j = side t.val := by simp [localSide, hTag]
    change annularArmIndex 2 (side t.val) ∈ ((W z).physicalTransverse T hT cohortRoutingAxes localSide).arms (terminal j)
    simpa only [Equiv.symm_symm, Equiv.apply_symm_apply, hSide, TwoSidedCohortComb.physicalTransverse] using hArm

theorem twoSidedCohortLayout_outputRoom
    (q : Slot S level len start top → Site 3) (array : Cut S level len start top → Site 3)
    (hRead : ∀ z j, (W z).roomSite (terminal j) =
      reindexSite cohortRoutingAxes ((order z j).val.elim q array))
    (T : ℕ) (hT : 0 < T) (z : Cut S level len start top) :
    let L := twoSidedCohortLayout S level len start top W order side T hT z
    let cap := localCohortOutputRoom order z
    L.room cap = placedGridRoom T (array z) ∧ L.roomCore cap = placedGridCore T (array z) := by
  intro L cap
  let j := cohortOutputIndex S level len start top order z
  have hTag : (order z j).val = .inr z := by unfold j cohortOutputIndex; rw [Equiv.apply_symm_apply]
  have hSite := hRead z j
  rw [hTag] at hSite
  constructor
  · change (placedGridRoom T ((W z).roomSite (terminal j))).reindex cohortRoutingAxes.symm = _
    rw [hSite]
    apply HalfOpenLatticeBox.ext <;> funext k <;>
      simp [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridRoom]
  · change (placedGridCore T ((W z).roomSite (terminal j))).reindex cohortRoutingAxes.symm = _
    rw [hSite]
    apply HalfOpenLatticeBox.ext <;> funext k <;>
      simp [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridCore]

/-- Assemble the actual microscopic tracks, the full straight leads and
all regular inner primitives into one positive periodic core cover. -/
def twoSidedCohortCoreCover (T : ℕ) (hT : 0 < T) (M width : ℕ)
    (hWidth : width ≤ T) (hPeriod : M ∣ T)
    (R : Slot S level len start top → HalfOpenLatticeBox 3)
    (q : Slot S level len start top → Site 3)
    (path : Slot S level len start top → Finset (Site 3))
    (z : Cut S level len start top)
    (hPath : ∀ t : CohortNative z, CohortCoreCover M width (path t.val))
    (hLength : ∀ t : CohortNative z, (T : ℤ) ≤
      (nativeWideLeadEnds (R t.val) T (q t.val) (side t.val)).2 -
      (nativeWideLeadEnds (R t.val) T (q t.val) (side t.val)).1) :
    let L := twoSidedCohortLayout S level len start top W order side T hT z
    let lead (t : CohortNative z) := nativeWideLeadTube (R t.val) T (q t.val) (side t.val) true
    (∀ t : CohortNative z, Disjoint L.innerNetwork (lead t).finsetCells) →
    (Pairwise fun t u : CohortNative z => Disjoint (lead t).finsetCells (lead u).finsetCells) →
    (Pairwise fun t u : CohortNative z => Disjoint (path t.val) (path u.val)) →
    (∀ t : CohortNative z, Disjoint (path t.val)
      (L.innerNetwork ∪ Finset.univ.biUnion fun u : CohortNative z => (lead u).finsetCells)) →
    CohortCoreCover M width ((Finset.univ.biUnion fun t : CohortNative z => path t.val) ∪
      (L.innerNetwork ∪ Finset.univ.biUnion fun t : CohortNative z => (lead t).finsetCells)) := by
  intro L lead hOuter hPair hPathPair hOut
  have hDiv : (M : ℤ) ∣ (T : ℤ) := by exact_mod_cast hPeriod
  obtain ⟨hRooms, hLinks⟩ := twoSidedCohortLayout_meshEndpoints W order side T hT z
  exact L.cohortCoreCover_withLeads (Int.natCast_pos.mpr hT) M width (Int.ofNat_le.mpr hWidth)
    (fun t : CohortNative z => nativeWideLeadTube (R t.val) T (q t.val) (side t.val) false) lead
    (fun _ => 2) (fun t : CohortNative z => path t.val) hPath
    (fun v j => hDiv.trans (dvd_sub (hRooms v j).2.2.2 (hRooms v j).2.2.1))
    (fun e j _ => hDiv.trans (dvd_sub (hLinks e j).2.2.2 (hLinks e j).2.2.1))
    (fun t => nativeWideLead_shell (R t.val) T (q t.val) (side t.val) (hLength t))
    (fun t j hj => by
      change (M : ℤ) ∣ (nativeWideLeadTube (R t.val) T (q t.val) (side t.val) true).upper j -
        (nativeWideLeadTube (R t.val) T (q t.val) (side t.val) true).lower j
      have hp := placedGridCore_meshEndpoints T (q t.val) j
      simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using
        hDiv.trans (dvd_sub hp.2 hp.1))
    hOuter hPair hPathPair hOut

end ContinuousRectangleTilings.LiteralCohortTags

