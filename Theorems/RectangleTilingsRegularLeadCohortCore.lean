import Theorems.RectangleTilingsNativeCoreFamilies
import Theorems.RectangleTilingsRegularInnerLeadChart
import Theorems.RectangleTilingsPhysicalCohortConverter

/-! The exact lower-core and upper-charge ledger of a regular lead cohort. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- Assemble the literal early tracks, incoming lead cores and late
room/corridor cores. Every primitive carries its own two periodic
transverse directions, including a lead whose length is not periodic. -/
def ProtectedNetworkLayout.cohortCoreCover_withLeads
    {κ V E : Type} [Fintype κ] [Fintype V] [Fintype E] {g : ℤ}
    (L : ProtectedNetworkLayout V E g) (hg : 0 < g) (M width : ℕ) (hw : (width : ℤ) ≤ g)
    (outer lead : κ → HalfOpenLatticeBox 3) (axis : κ → Fin 3) (path : κ → Finset (Site 3))
    (native : ∀ i, CohortCoreCover M width (path i))
    (hRoom : ∀ v j, (M : ℤ) ∣ (L.roomCore v).upper j - (L.roomCore v).lower j)
    (hLink : ∀ e j, j ≠ L.axis e → (M : ℤ) ∣ (L.corridorCore e).upper j - (L.corridorCore e).lower j)
    (hShell : ∀ i, StraightCorridorShell (outer i) (lead i) (axis i) g)
    (hLead : ∀ i j, j ≠ axis i → (M : ℤ) ∣ (lead i).upper j - (lead i).lower j)
    (hLOut : ∀ i, Disjoint L.innerNetwork (lead i).finsetCells)
    (hLDis : Pairwise fun i j => Disjoint (lead i).finsetCells (lead j).finsetCells)
    (hPDis : Pairwise fun i j => Disjoint (path i) (path j))
    (hPOut : ∀ i, Disjoint (path i) (L.innerNetwork ∪ Finset.univ.biUnion fun j => (lead j).finsetCells)) :
    CohortCoreCover M width (Finset.univ.biUnion path ∪
      (L.innerNetwork ∪ Finset.univ.biUnion fun i => (lead i).finsetCells)) := by
  classical
  let V := (Finset.univ : Finset κ)
  let leads (i : κ) := (lead i).finsetCells
  let nativeCover := CohortCoreCover.biUnion V path (fun i => native i) (fun _ _ _ _ h => hPDis h)
  let leadCover := CohortCoreCover.biUnion V leads (fun i => (hShell i).coreCohortCover hw (hLead i))
    (fun _ _ _ _ h => hLDis h)
  have hLate : Disjoint L.innerNetwork (V.biUnion leads) := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hb
    exact Finset.disjoint_left.mp (hLOut i) ha hi
  let lateCover := (L.innerCohortCoreCover hg hw hRoom hLink).union leadCover hLate
  have hOuter : Disjoint (V.biUnion path) (L.innerNetwork ∪ V.biUnion leads) := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    exact Finset.disjoint_left.mp (hPOut i) hi hb
  exact nativeCover.union lateCover hOuter

/-- The same actual upper complement can be expressed either by the
auxiliary receiver split or by the physical cohort and its fixed row. -/
theorem regularLeadCohort_active_eq {κ : Type} [Fintype κ]
    (input path : κ → Finset (Site 3)) (late arrays : Finset (Site 3))
    (hArray : arrays ⊆ late) (hDis : ∀ i, Disjoint (input i ∪ path i) late) :
    ((late \ arrays) ∪ Finset.univ.biUnion (fun i => input i ∪ path i)) =
      ((Finset.univ.biUnion input ∪ (Finset.univ.biUnion path ∪ late)) \ arrays) := by
  classical
  have hRead : Finset.univ.biUnion (fun i => input i ∪ path i) =
      Finset.univ.biUnion input ∪ Finset.univ.biUnion path := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i, h | h⟩
      · exact Or.inl ⟨i, h⟩
      · exact Or.inr ⟨i, h⟩
    · rintro (⟨i, h⟩ | ⟨i, h⟩)
      · exact ⟨i, Or.inl h⟩
      · exact ⟨i, Or.inr h⟩
  ext x
  have hm (i : κ) (hi : x ∈ input i ∪ path i) : x ∉ arrays :=
    fun h => Finset.disjoint_left.mp (hDis i) hi (hArray h)
  simp only [← Finset.union_assoc, ← hRead, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨hl, ha⟩ | ⟨i, hi⟩)
    · exact ⟨Or.inr hl, ha⟩
    · exact ⟨Or.inl ⟨i, hi⟩, hm i (Finset.mem_union.mpr hi)⟩
  · rintro ⟨(⟨i, hi⟩ | hl), ha⟩
    · exact Or.inr ⟨i, hi⟩
    · exact Or.inl ⟨hl, ha⟩

/-- The actual array inventory cancels the upper auxiliary charge
in the physical receiver split. No new arithmetic certificate for the
network is needed after the lower periodic cover has been produced. -/
theorem ProjectedArray.PhysicalCohortArrayPattern.regularLeadActive_charge_zero
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {κ : Type} [Fintype κ]
    (input path : κ → Finset (Site 3)) (late : Finset (Site 3))
    {O : HalfOpenLatticeBox 3} {scale gap front bound width : ℕ}
    (A : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input) O scale gap front bound)
    (C : CohortCoreCover M width (Finset.univ.biUnion path ∪ late))
    (c d : ℕ+) (hcd : Nat.Coprime c d) (hO : O.finsetCells ⊆ late)
    (hCore : Disjoint (Finset.univ.biUnion input) (Finset.univ.biUnion path ∪ late))
    (hDis : ∀ i, Disjoint (input i ∪ path i) late) :
    finiteRegionCharge (auxiliaryBarPalette M c d)
      ((late \ A.region) ∪ Finset.univ.biUnion (fun i => input i ∪ path i)) = 0 := by
  rw [regularLeadCohort_active_eq input path late A.region (A.region_subset_room.trans hO) hDis]
  exact A.complement_auxiliaryCharge_zero C c d hcd (hO.trans Finset.subset_union_right) hCore

end ContinuousRectangleTilings
