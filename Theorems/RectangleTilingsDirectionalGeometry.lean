import Theorems.RectangleTilingsAxisBands
import Mathlib.Data.Finset.Max

/-!
# Axis peeling for nested half-open boxes

Each site outside the inner box has a first coordinate outside its inner
interval. The sign of that failure selects the lower or upper slab. The
result also handles boundary contact through slabs with zero width.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- Coordinatewise nesting, allowing coincident endpoints and zero widths. -/
def HalfOpenLatticeBox.IsNestedIn {d : ℕ} (inner outer : HalfOpenLatticeBox d) : Prop :=
  ∀ i, outer.lower i ≤ inner.lower i ∧ inner.lower i ≤ inner.upper i ∧ inner.upper i ≤ outer.upper i

/-- At the cut axis take the lower gap for `upper = false` and the upper
gap for `upper = true`. Earlier axes use the inner intervals. -/
def shellSlab {d : ℕ} (outer inner : HalfOpenLatticeBox d) (i : Fin d) (upper : Bool) :
    HalfOpenLatticeBox d where
  lower j := if j = i then (if upper then inner.upper j else outer.lower j)
    else if j < i then inner.lower j else outer.lower j
  upper j := if j = i then (if upper then outer.upper j else inner.lower j)
    else if j < i then inner.upper j else outer.upper j

theorem shellSlab_normal_width {d : ℕ} (outer inner : HalfOpenLatticeBox d)
    (i : Fin d) (upper : Bool) :
    (shellSlab outer inner i upper).upper i - (shellSlab outer inner i upper).lower i =
      if upper then outer.upper i - inner.upper i else inner.lower i - outer.lower i := by
  cases upper <;> simp [shellSlab]

theorem shellSlab_transverse_width {d : ℕ} (outer inner : HalfOpenLatticeBox d)
    {i j : Fin d} (hji : j ≠ i) (upper : Bool) :
    (shellSlab outer inner i upper).upper j - (shellSlab outer inner i upper).lower j =
      if j < i then inner.upper j - inner.lower j else outer.upper j - outer.lower j := by
  by_cases h : j < i <;> simp [shellSlab, hji, h]

theorem shellSlab_ordered {d : ℕ} {outer inner : HalfOpenLatticeBox d}
    (hnest : inner.IsNestedIn outer) (i : Fin d) (upper : Bool) (j : Fin d) :
    (shellSlab outer inner i upper).lower j ≤ (shellSlab outer inner i upper).upper j := by
  obtain ⟨hlo, hi, hhi⟩ := hnest j
  rcases lt_trichotomy j i with hji | rfl | hij
  · simpa [shellSlab, ne_of_lt hji, hji] using hi
  · cases upper
    · simpa [shellSlab] using hlo
    · simpa [shellSlab] using hhi
  · simpa [shellSlab, ne_of_gt hij, not_lt_of_ge hij.le] using hlo.trans (hi.trans hhi)

theorem mem_shellSlab_cells_iff {d : ℕ} {outer inner : HalfOpenLatticeBox d}
    (hnest : inner.IsNestedIn outer) (i : Fin d) (upper : Bool) (u : Site d) :
    u ∈ (shellSlab outer inner i upper).cells ↔
      u ∈ outer.cells ∧ (∀ j < i, inner.lower j ≤ u j ∧ u j < inner.upper j) ∧
        (if upper then inner.upper i ≤ u i else u i < inner.lower i) := by
  constructor
  · intro hu
    have hbefore (j : Fin d) (hji : j < i) : inner.lower j ≤ u j ∧ u j < inner.upper j := by
      simpa [shellSlab, ne_of_lt hji, hji] using hu j
    have hside : if upper then inner.upper i ≤ u i else u i < inner.lower i := by
      cases upper
      · exact (show outer.lower i ≤ u i ∧ u i < inner.lower i from by simpa [shellSlab] using hu i).2
      · exact (show inner.upper i ≤ u i ∧ u i < outer.upper i from by simpa [shellSlab] using hu i).1
    refine ⟨?_, hbefore, hside⟩
    intro j
    obtain ⟨hlo, hi, hhi⟩ := hnest j
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact ⟨hlo.trans (hbefore j hji).1, (hbefore j hji).2.trans_le hhi⟩
    · have hur := hu j
      cases upper <;> simp [shellSlab] at hur <;> omega
    · simpa [shellSlab, ne_of_gt hij, not_lt_of_ge hij.le] using hu j
  · rintro ⟨hu, hbefore, hside⟩ j
    rcases lt_trichotomy j i with hji | rfl | hij
    · simpa [shellSlab, ne_of_lt hji, hji] using hbefore j hji
    · have hur := hu j
      cases upper <;> simp [shellSlab] at hside ⊢ <;> omega
    · simpa [shellSlab, ne_of_gt hij, not_lt_of_ge hij.le] using hu j

/-- Distinct signed cut axes give disjoint slabs of the shell. -/
theorem shellSlabs_pairwiseDisjoint {d : ℕ} {outer inner : HalfOpenLatticeBox d}
    (hnest : inner.IsNestedIn outer) :
    (Set.univ : Set (Fin d × Bool)).PairwiseDisjoint
      (fun p => (shellSlab outer inner p.1 p.2).finsetCells) := by
  rintro ⟨i, upper⟩ _ ⟨j, upper'⟩ _ hne
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hi := (mem_shellSlab_cells_iff hnest i upper u).mp
    ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hu)
  have hj := (mem_shellSlab_cells_iff hnest j upper' u).mp
    ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hv)
  have hnot_i : ¬ (inner.lower i ≤ u i ∧ u i < inner.upper i) := by
    have h := hi.2.2
    cases upper <;> simp at h <;> omega
  have hnot_j : ¬ (inner.lower j ≤ u j ∧ u j < inner.upper j) := by
    have h := hj.2.2
    cases upper' <;> simp at h <;> omega
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hnot_i (hj.2.1 i hij)
  · have hwidth := (hnest i).2.1
    have his := hi.2.2
    have hjs := hj.2.2
    cases upper <;> cases upper' <;> simp at his hjs
    · exact hne rfl
    · omega
    · omega
    · exact hne rfl
  · exact hnot_j (hi.2.1 j hji)

/-- The finite shell is the exact union of its signed-axis slabs. -/
theorem shellSlabs_finsetCells {d : ℕ} {outer inner : HalfOpenLatticeBox d}
    (hnest : inner.IsNestedIn outer) :
    (Finset.univ : Finset (Fin d × Bool)).biUnion
      (fun p => (shellSlab outer inner p.1 p.2).finsetCells) =
      outer.finsetCells \ inner.finsetCells := by
  classical
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
    HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · rintro ⟨⟨i, upper⟩, hmem⟩
    have hs := (mem_shellSlab_cells_iff hnest i upper u).mp hmem
    refine ⟨hs.1, ?_⟩
    intro hu
    have hi := hu i
    have hside := hs.2.2
    cases upper <;> simp at hside <;> omega
  · rintro ⟨hu, hunot⟩
    let bad : Finset (Fin d) := Finset.univ.filter (fun i => ¬ (inner.lower i ≤ u i ∧ u i < inner.upper i))
    have hbad : bad.Nonempty := by
      by_contra hn
      apply hunot
      intro i
      by_contra hi
      exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i := bad.min' hbad
    have hi : ¬ (inner.lower i ≤ u i ∧ u i < inner.upper i) :=
      (Finset.mem_filter.mp (Finset.min'_mem bad hbad)).2
    have hbefore (j : Fin d) (hji : j < i) : inner.lower j ≤ u j ∧ u j < inner.upper j := by
      by_contra hj
      have hmem : j ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      exact (not_lt_of_ge (bad.min'_le j hmem)) hji
    by_cases hside : inner.upper i ≤ u i
    · exact ⟨(i, true), (mem_shellSlab_cells_iff hnest i true u).mpr ⟨hu, hbefore, hside⟩⟩
    · have hlo : u i < inner.lower i := by omega
      exact ⟨(i, false), (mem_shellSlab_cells_iff hnest i false u).mpr ⟨hu, hbefore, hlo⟩⟩

open scoped BigOperators

theorem finiteRegionCharge_shellSlabs {d : ℕ} (P : Finset (Box d))
    {outer inner : HalfOpenLatticeBox d} (hnest : inner.IsNestedIn outer) :
    finiteRegionCharge P (outer.finsetCells \ inner.finsetCells) =
      ∑ p : Fin d × Bool, finiteRegionCharge P (shellSlab outer inner p.1 p.2).finsetCells := by
  classical
  rw [← shellSlabs_finsetCells hnest]
  unfold finiteRegionCharge
  exact Finset.sum_biUnion (by simpa using shellSlabs_pairwiseDisjoint hnest)

/-- Finite tilings of pairwise disjoint regions combine into a tiling of their union. -/
theorem FiniteRegionTiling.biUnion {d : ℕ} {P : Finset (Box d)} {ι : Type*}
    (indices : Finset ι) (U : ι → Finset (Site d))
    (hdisj : (indices : Set ι).PairwiseDisjoint U)
    (htile : ∀ i ∈ indices, FiniteRegionTiling P (U i)) : FiniteRegionTiling P (indices.biUnion U) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simpa using FiniteRegionTiling.empty P
  | @insert i s hi ih =>
    have hsub : (s : Set ι) ⊆ (insert i s : Finset ι) :=
      fun _ h => Finset.mem_insert_of_mem h
    have hiDisj : Disjoint (U i) (s.biUnion U) := by
      apply Finset.disjoint_left.mpr
      intro u hui hu
      obtain ⟨j, hj, huj⟩ := Finset.mem_biUnion.mp hu
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      exact Finset.disjoint_left.mp (hdisj (Finset.mem_insert_self i s) (hsub hj) hne) hui huj
    have hs := ih (fun _ hj _ hk hne => hdisj (hsub hj) (hsub hk) hne)
      (fun j hj => htile j (hsub hj))
    rw [Finset.biUnion_insert]
    exact (htile i (Finset.mem_insert_self i s)).union hs hiDisj

theorem finiteRegionTiling_shell_of_slabs {d : ℕ} {P : Finset (Box d)}
    {outer inner : HalfOpenLatticeBox d} (hnest : inner.IsNestedIn outer)
    (htile : ∀ i upper, FiniteRegionTiling P (shellSlab outer inner i upper).finsetCells) :
    FiniteRegionTiling P (outer.finsetCells \ inner.finsetCells) := by
  rw [← shellSlabs_finsetCells hnest]
  apply FiniteRegionTiling.biUnion
  · simpa using shellSlabs_pairwiseDisjoint hnest
  · rintro ⟨i, upper⟩ _
    exact htile i upper

/-- A shell whose widths and endpoint gaps are divisible by the sides of
one palette tile can be filled with copies of that tile. -/
theorem alignedSingleTileShellTiling {d : ℕ} {P : Finset (Box d)}
    {outer inner : HalfOpenLatticeBox d} (R : ↥P) (hnest : inner.IsNestedIn outer)
    (houter : ∀ i, (R.val i : ℤ) ∣ outer.upper i - outer.lower i)
    (hinner : ∀ i, (R.val i : ℤ) ∣ inner.upper i - inner.lower i)
    (hlower : ∀ i, (R.val i : ℤ) ∣ inner.lower i - outer.lower i)
    (hupper : ∀ i, (R.val i : ℤ) ∣ outer.upper i - inner.upper i) :
    FiniteRegionTiling P (outer.finsetCells \ inner.finsetCells) := by
  apply finiteRegionTiling_shell_of_slabs hnest
  intro i upper
  have hdvd (j : Fin d) : (R.val j : ℤ) ∣
      (shellSlab outer inner i upper).upper j - (shellSlab outer inner i upper).lower j := by
    by_cases hji : j = i
    · subst j
      rw [shellSlab_normal_width]
      cases upper
      · exact hlower i
      · exact hupper i
    · rw [shellSlab_transverse_width outer inner hji upper]
      split
      · exact hinner j
      · exact houter j
  obtain ⟨T, _, hDisj, hcover⟩ := exists_multipleGridTiling (shellSlab outer inner i upper)
    R (shellSlab_ordered hnest i upper) hdvd
  exact ⟨T, hDisj, hcover⟩

/-- An aligned shell tiles positively once each of its nonzero gaps exceeds a
fixed threshold. Both boxes have transverse widths divisible by the palette. -/
theorem VolumeGCDOne.exists_alignedShellTiling_threshold {d : ℕ} {P : Finset (Box d)}
    (hV : VolumeGCDOne P) :
    ∃ cutoff : ℕ, ∀ (outer inner : HalfOpenLatticeBox d), inner.IsNestedIn outer →
      (∀ R : ↥P, ∀ j, (R.val j : ℤ) ∣ outer.upper j - outer.lower j) →
      (∀ R : ↥P, ∀ j, (R.val j : ℤ) ∣ inner.upper j - inner.lower j) →
      (∀ i, inner.lower i - outer.lower i = 0 ∨ (cutoff : ℤ) ≤ inner.lower i - outer.lower i) →
      (∀ i, outer.upper i - inner.upper i = 0 ∨ (cutoff : ℤ) ≤ outer.upper i - inner.upper i) →
      FiniteRegionTiling P (outer.finsetCells \ inner.finsetCells) := by
  obtain ⟨cutoff, hfill⟩ := hV.exists_axisBandTiling_threshold
  refine ⟨cutoff, fun outer inner hnest houter hinner hlower hupper => ?_⟩
  apply finiteRegionTiling_shell_of_slabs hnest
  · intro i upper
    let B := shellSlab outer inner i upper
    have hwidth : B.upper i - B.lower i = 0 ∨ (cutoff : ℤ) ≤ B.upper i - B.lower i := by
      dsimp only [B]
      rw [shellSlab_normal_width]
      cases upper
      · simpa using hlower i
      · simpa using hupper i
    rcases hwidth with hzero | hlarge
    · have hempty : B.finsetCells = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hb := (B.mem_finsetCells_iff u).mp hu i
        omega
      change FiniteRegionTiling P B.finsetCells
      rw [hempty]
      exact FiniteRegionTiling.empty P
    · refine hfill B i hlarge (fun j _ => shellSlab_ordered hnest i upper j) ?_
      intro R j hj
      dsimp only [B]
      rw [shellSlab_transverse_width outer inner hj upper]
      split
      · exact hinner R j
      · exact houter R j

end ContinuousRectangleTilings
