import Theorems.RectangleTilingsSignedPositiveCorrections

/-!
# Actual finite endpoint atoms and full normal-owner strata

Atoms are cut by literal endpoints of nearby assigned coarse boxes. Their
positive widths are consequences of regulated level separation. The atom
containing a reference coordinate can be chosen inside that reference's
actual coarse owner, so its reach is at most three coarse scales.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def actualEndpointLevels {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (A : ℕ) (center : Site d) (i : Fin d) : Finset ℤ :=
  (nearbyAssignedBoxes F x A center).image (fun B => B.lower i) ∪
    (nearbyAssignedBoxes F x A center).image (fun B => B.upper i)

theorem mem_actualEndpointLevels {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ)
    (center : Site d) (i : Fin d) (a : ℤ) :
    a ∈ actualEndpointLevels F x A center i ↔
      ∃ B ∈ nearbyAssignedBoxes F x A center, a = B.lower i ∨ a = B.upper i := by
  simp only [actualEndpointLevels, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩)
    · exact ⟨B, hB, Or.inl rfl⟩
    · exact ⟨B, hB, Or.inr rfl⟩
  · rintro ⟨B, hB, h | h⟩
    · exact Or.inl ⟨B, hB, h.symm⟩
    · exact Or.inr ⟨B, hB, h.symm⟩

theorem actualEndpointLevels_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ)
    (center : Site d) (i : Fin d) :
    (actualEndpointLevels F x A center i).card ≤ 2 * actualCoarseChartBound d A := by
  have h₁ := Finset.card_image_le (s := nearbyAssignedBoxes F x A center) (f := fun B => B.lower i)
  have h₂ := Finset.card_image_le (s := nearbyAssignedBoxes F x A center) (f := fun B => B.upper i)
  have h₃ := nearbyAssignedBoxes_card_le F x A center
  have h₄ := Finset.card_union_le
    ((nearbyAssignedBoxes F x A center).image (fun B => B.lower i))
    ((nearbyAssignedBoxes F x A center).image (fun B => B.upper i))
  change _ ≤ _ at h₄
  unfold actualEndpointLevels
  omega

theorem nearbyAssignedBoxes_site_witness {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ)
    (center : Site d) {B : HalfOpenLatticeBox d} (hB : B ∈ nearbyAssignedBoxes F x A center) :
    ∃ w, F.boxAt x w = B ∧ CoordinateDistLE (A * F.scale) w center := by
  obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hB
  obtain ⟨delta, hd, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨center + delta, he, ?_⟩
  intro i
  simpa only [Pi.add_apply, add_sub_cancel_left] using (mem_latticeCube delta).mp hd i

theorem actualEndpointLevels_separated {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ)
    (center : Site d) (hA : 2 * A ≤ nearFactor) (i : Fin d)
    {a b : ℤ} (ha : a ∈ actualEndpointLevels F x A center i)
    (hb : b ∈ actualEndpointLevels F x A center i) (hne : a ≠ b) :
    (gap : ℤ) < |a - b| := by
  obtain ⟨B, hB, ha⟩ := (mem_actualEndpointLevels F x A center i a).mp ha
  obtain ⟨C, hC, hb⟩ := (mem_actualEndpointLevels F x A center i b).mp hb
  obtain ⟨u, hu, huc⟩ := nearbyAssignedBoxes_site_witness F x A center hB
  obtain ⟨v, hv, hvc⟩ := nearbyAssignedBoxes_site_witness F x A center hC
  have hclose : CoordinateDistLE (nearFactor * F.scale) v u :=
    (hvc.triangle huc.symm).mono (by nlinarith)
  rw [← hu] at ha
  rw [← hv] at hb
  exact F.boxAt_levels_separated x hclose ha hb hne

structure FiniteEndpointAtom (levels : Finset ℤ) (lo hi : ℤ) : Prop where
  lower_mem : lo ∈ levels
  upper_mem : hi ∈ levels
  positive : lo < hi
  no_interior : ∀ z ∈ levels, ¬ (lo < z ∧ z < hi)

theorem exists_finiteEndpointAtom (levels : Finset ℤ) (lower upper point : ℤ)
    (hl : lower ∈ levels) (hu : upper ∈ levels) (hlp : lower ≤ point) (hpu : point < upper) :
    ∃ lo hi, FiniteEndpointAtom levels lo hi ∧ lower ≤ lo ∧ lo ≤ point ∧
      point < hi ∧ hi ≤ upper := by
  let below := levels.filter (fun z => z ≤ point)
  let above := levels.filter (fun z => point < z)
  have hbelow : below.Nonempty := ⟨lower, Finset.mem_filter.mpr ⟨hl, hlp⟩⟩
  have habove : above.Nonempty := ⟨upper, Finset.mem_filter.mpr ⟨hu, hpu⟩⟩
  let lo := below.max' hbelow
  let hi := above.min' habove
  have hlo := Finset.mem_filter.mp (Finset.max'_mem below hbelow)
  have hhi := Finset.mem_filter.mp (Finset.min'_mem above habove)
  have hlower : lower ≤ lo := Finset.le_max' below lower (Finset.mem_filter.mpr ⟨hl, hlp⟩)
  have hupper : hi ≤ upper := Finset.min'_le above upper (Finset.mem_filter.mpr ⟨hu, hpu⟩)
  refine ⟨lo, hi, ⟨hlo.1, hhi.1, by omega, ?_⟩, hlower, hlo.2, hhi.2, hupper⟩
  intro z hz hbetween
  by_cases hp : z ≤ point
  · have hle : z ≤ lo := Finset.le_max' below z (Finset.mem_filter.mpr ⟨hz, hp⟩)
    omega
  · have hle : hi ≤ z := Finset.min'_le above z (Finset.mem_filter.mpr ⟨hz, by omega⟩)
    omega

theorem FiniteEndpointAtom.full_interval {levels : Finset ℤ} {lo hi lower upper point : ℤ}
    (h : FiniteEndpointAtom levels lo hi) (hl : lower ∈ levels) (hu : upper ∈ levels)
    (hpoint : lo ≤ point ∧ point < hi) (howner : lower ≤ point ∧ point < upper) :
    lower ≤ lo ∧ hi ≤ upper := by
  have h₁ := h.no_interior lower hl
  have h₂ := h.no_interior upper hu
  constructor <;> omega

theorem FiniteEndpointAtom.width_gt_gap {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ)
    (center : Site d) (hA : 2 * A ≤ nearFactor) (i : Fin d) {lo hi : ℤ}
    (h : FiniteEndpointAtom (actualEndpointLevels F x A center i) lo hi) :
    (gap : ℤ) < hi - lo := by
  have hs := actualEndpointLevels_separated F x A center hA i h.lower_mem h.upper_mem (ne_of_lt h.positive)
  rw [abs_of_neg (sub_neg.mpr h.positive)] at hs
  omega

/-- The actual owner at the reference point bounds the chosen atom, even
though other nearby coarse endpoints may subdivide that owner interval. -/
theorem exists_actualEndpointAtom {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (A : ℕ) (center : Site d) (i : Fin d) :
    ∃ lo hi, FiniteEndpointAtom (actualEndpointLevels F x A center i) lo hi ∧
      (F.boxAt x center).lower i ≤ lo ∧ lo ≤ center i ∧ center i < hi ∧
        hi ≤ (F.boxAt x center).upper i := by
  have hb := nearbyAssignedBoxes_mem F x A center center (CoordinateDistLE.refl _ _)
  have hl : (F.boxAt x center).lower i ∈ actualEndpointLevels F x A center i :=
    (mem_actualEndpointLevels F x A center i _).mpr ⟨_, hb, Or.inl rfl⟩
  have hu : (F.boxAt x center).upper i ∈ actualEndpointLevels F x A center i :=
    (mem_actualEndpointLevels F x A center i _).mpr ⟨_, hb, Or.inr rfl⟩
  exact exists_finiteEndpointAtom _ _ _ _ hl hu (F.boxAt_contains x center i).1
    (F.boxAt_contains x center i).2

/-- A box has one such atom in each free coordinate; cut coordinates retain
their literal old interval. -/
structure ActualAtomicStratum {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (B : HalfOpenLatticeBox d) (cuts : Finset (Fin d)) where
  box : HalfOpenLatticeBox d
  cut_interval : ∀ i ∈ cuts, box.lower i = B.lower i ∧ box.upper i = B.upper i
  free_atom : ∀ i ∉ cuts, FiniteEndpointAtom (actualEndpointLevels F x 3 B.lower i)
    (box.lower i) (box.upper i)
  nested : B.IsNestedIn box
  near : ∀ u ∈ box.cells, CoordinateDistLE (3 * F.scale) u B.lower

theorem exists_actualAtomicStratum {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (B : HalfOpenLatticeBox d) (cuts : Finset (Fin d))
    (hB : ∀ i, B.lower i < B.upper i)
    (hwidth : ∀ i, B.upper i - B.lower i ≤ 3 * (F.scale : ℤ))
    (hfree : ∀ i ∉ cuts, ∀ level ∈ actualEndpointLevels F x 3 B.lower i,
      ¬ (B.lower i < level ∧ level < B.upper i)) :
    Nonempty (ActualAtomicStratum F x B cuts) := by
  choose lo hi hatom hlo hpoint hhigh hhi using
    (fun i => exists_actualEndpointAtom F x 3 B.lower i)
  let W : HalfOpenLatticeBox d :=
    ⟨fun i => if i ∈ cuts then B.lower i else lo i,
      fun i => if i ∈ cuts then B.upper i else hi i⟩
  have hn : B.IsNestedIn W := by
    intro i
    by_cases hc : i ∈ cuts
    · simpa only [W, if_pos hc] using (show B.lower i ≤ B.lower i ∧ B.lower i ≤ B.upper i ∧
        B.upper i ≤ B.upper i from ⟨le_rfl, (hB i).le, le_rfl⟩)
    · have hg := hfree i hc (hi i) (hatom i).upper_mem
      have hh := hhigh i
      simp only [W, if_neg hc]
      exact ⟨hpoint i, (hB i).le, by omega⟩
  refine ⟨⟨W, ?_, ?_, hn, ?_⟩⟩
  · intro i hi
    simp only [W, if_pos hi, and_self]
  · intro i hi
    simpa only [W, if_neg hi] using hatom i
  · intro u hu i
    have h := hu i
    rw [abs_le]
    change -(3 * (F.scale : ℤ)) ≤ u i - B.lower i ∧ u i - B.lower i ≤ 3 * (F.scale : ℤ)
    by_cases hc : i ∈ cuts
    · simp only [W, if_pos hc] at h
      have hw := hwidth i
      constructor <;> omega
    · simp only [W, if_neg hc] at h
      have hw := (F.boxAt_width x B.lower i).2
      have hp := F.boxAt_contains x B.lower i
      have hl := hlo i
      have hh := hhi i
      constructor <;> omega

theorem ActualAtomicStratum.full_normal_owner_interval {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {B : HalfOpenLatticeBox d} {cuts : Finset (Fin d)}
    (S : ActualAtomicStratum F x B cuts) (i : Fin d) (hi : i ∉ cuts)
    {E : HalfOpenLatticeBox d} (hE : E ∈ actualCarrierSlots F x (runGeometryCells S.box)) :
    E.lower i ≤ S.box.lower i ∧ S.box.upper i ≤ E.upper i := by
  obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hE
  have hu' := (mem_runGeometryCells _ _).mp hu
  have hc := nearbyAssignedBoxes_mem F x 3 B.lower u (S.near u hu')
  rw [he] at hc
  have hl : E.lower i ∈ actualEndpointLevels F x 3 B.lower i :=
    (mem_actualEndpointLevels F x 3 B.lower i _).mpr ⟨_, hc, Or.inl rfl⟩
  have hh : E.upper i ∈ actualEndpointLevels F x 3 B.lower i :=
    (mem_actualEndpointLevels F x 3 B.lower i _).mpr ⟨_, hc, Or.inr rfl⟩
  have howner : E.lower i ≤ u i ∧ u i < E.upper i := by
    simpa only [he] using F.boxAt_contains x u i
  exact (S.free_atom i hi).full_interval hl hh (hu' i) howner

theorem ActualAtomicStratum.free_width_gt_gap {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {B : HalfOpenLatticeBox d} {cuts : Finset (Fin d)}
    (S : ActualAtomicStratum F x B cuts) (hnear : 6 ≤ nearFactor) (i : Fin d) (hi : i ∉ cuts) :
    (gap : ℤ) < S.box.upper i - S.box.lower i :=
  (S.free_atom i hi).width_gt_gap F x 3 B.lower hnear i

def actualCoreCuts {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (B : HalfOpenLatticeBox d) : Finset (Fin d) :=
  Finset.univ.filter (fun i => ∃ level ∈ actualEndpointLevels F x 3 B.lower i,
    B.lower i < level ∧ level < B.upper i)

theorem exists_actualAtomicStratum_canonical {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (B : HalfOpenLatticeBox d)
    (hB : ∀ i, B.lower i < B.upper i)
    (hwidth : ∀ i, B.upper i - B.lower i ≤ 3 * (F.scale : ℤ)) :
    Nonempty (ActualAtomicStratum F x B (actualCoreCuts F x B)) := by
  apply exists_actualAtomicStratum F x B _ hB hwidth
  intro i hi level hl hcross
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, level, hl, hcross⟩)

/-- If the compact work box sees only the displayed actual plane in each
coordinate, its actual crossing set is exactly its junction crossing set. -/
theorem actualCoreCuts_eq_junctionCuts {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (B : HalfOpenLatticeBox 4) (junction : Site 4) (hnear : 6 ≤ nearFactor)
    (hplane : ∀ i, junction i ∈ actualEndpointLevels F x 3 B.lower i)
    (hreach : ∀ i, |B.lower i - junction i| ≤ (gap : ℤ) ∧
      |B.upper i - junction i| ≤ (gap : ℤ)) :
    actualCoreCuts F x B = Finset.univ.filter (B.translate (-junction)).CrossesZero := by
  ext i
  simp only [actualCoreCuts, Finset.mem_filter, Finset.mem_univ, true_and,
    HalfOpenLatticeBox.CrossesZero, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
  constructor
  · rintro ⟨level, hl, hBl, hlB⟩
    have he : level = junction i := by
      by_contra hn
      have hs := actualEndpointLevels_separated F x 3 B.lower hnear i hl (hplane i) hn
      have hr₁ := abs_le.mp (hreach i).1
      have hr₂ := abs_le.mp (hreach i).2
      have hbound : |level - junction i| ≤ (gap : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      omega
    constructor <;> omega
  · rintro ⟨hlo, hhi⟩
    exact ⟨junction i, hplane i, by omega, by omega⟩

theorem actualCoreCuts_card_le_three {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (B : HalfOpenLatticeBox 4) (junction : Site 4) (hnear : 6 ≤ nearFactor)
    (hplane : ∀ i, junction i ∈ actualEndpointLevels F x 3 B.lower i)
    (hreach : ∀ i, |B.lower i - junction i| ≤ (gap : ℤ) ∧
      |B.upper i - junction i| ≤ (gap : ℤ))
    (hmiss : ∃ i, ¬ (B.translate (-junction)).CrossesZero i) :
    (actualCoreCuts F x B).card ≤ 3 := by
  rw [actualCoreCuts_eq_junctionCuts F x B junction hnear hplane hreach]
  exact HalfOpenLatticeBox.crossesZeroCount_le_three hmiss

end ContinuousRectangleTilings
