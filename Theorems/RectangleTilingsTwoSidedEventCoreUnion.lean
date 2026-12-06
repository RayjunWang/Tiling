import Theorems.RectangleTilingsTwoSidedCohortCore
import Theorems.RectangleTilingsRefinedEventExteriorReadback

/-! Read back the complete core union of the physical two-sided event. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type} {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ}

theorem cohortNativeCutUnion (f : Slot S level len start top → Finset (Site 3)) :
    (Finset.univ.biUnion fun z : Cut S level len start top =>
      Finset.univ.biUnion fun t : CohortNative z => f t.val) = Finset.univ.biUnion f := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨t.val, Finset.mem_univ _, ht⟩
  · intro hx
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨slotCohortCut S level len start top t, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨⟨t, (mem_groups S level len start top).mpr rfl⟩, Finset.mem_univ _, ht⟩⟩

private theorem biUnion_union_pointwise {J : Type} {R : Type} [DecidableEq R] (I : Finset J) (f g : J → Finset R) :
    (I.biUnion fun p => f p ∪ g p) = I.biUnion f ∪ I.biUnion g := by
  classical
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨i, hi, h | h⟩
    · exact Or.inl ⟨i, hi, h⟩
    · exact Or.inr ⟨i, hi, h⟩
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, hi, Or.inl h⟩
    · exact ⟨i, hi, Or.inr h⟩

theorem actualTwoSidedCohortCores_cover
    (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
    (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
      ↥(cohortCombMembers S level len start top z))
    (side : Slot S level len start top → Bool)
    (T : ℕ) (hT : 0 < T)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena)
    (R : Slot S level len start top → HalfOpenLatticeBox 3) (q : Slot S level len start top → Site 3)
    (path : Slot S level len start top → Finset (Site 3)) :
    let L := commonTwoSidedCohortLayout S level len start top W order side T hT hPair
    let localLayout := twoSidedCohortLayout S level len start top W order side T hT
    let leads (t : Slot S level len start top) := (nativeWideLeadTube (R t) T (q t) (side t) true).finsetCells
    let core (z : Cut S level len start top) :=
      (Finset.univ.biUnion fun t : CohortNative z => path t.val) ∪
        ((localLayout z).innerNetwork ∪ Finset.univ.biUnion (fun t : CohortNative z => leads t.val))
    Finset.univ.biUnion core =
      (Finset.univ.biUnion path) ∪ (L.innerNetwork ∪ Finset.univ.biUnion leads) := by
  classical
  intro L localLayout leads core
  dsimp only [core]
  rw [biUnion_union_pointwise, biUnion_union_pointwise, cohortNativeCutUnion path, cohortNativeCutUnion leads]
  rw [show L.innerNetwork = Finset.univ.biUnion (fun z => (localLayout z).innerNetwork) from by
    exact ProtectedNetworkLayout.sigmaFamily_innerNetwork _ _]

/-- The same paths grouped by the literal physical owner cover their
entire support. This is the form used by the projected omission ledger. -/
theorem actualOwnerNativePath_cover [DecidableEq ι]
    (path : Slot S level len start top → Finset (Site 3)) :
    S.biUnion (fun p => (Finset.univ.filter fun t : Slot S level len start top => port S level len start top t = p).biUnion path)
      = Finset.univ.biUnion path := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ht⟩
  · intro hx
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_biUnion.mpr ⟨port S level len start top t, (mem_tags.mp t.property).1, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ht⟩

end ContinuousRectangleTilings.LiteralCohortTags

