import Theorems.RectangleTilingsMacroFaceWitnesses

/-!
# Fat intersections of completed macrogrid carriers

The marking rule reads adjacent coarse-box sites within physical reach.
A completed cluster cannot have a marked edge leading to an outside cell.
For a cluster with at most two cells per axis, reach `3*M` suffices to
detect each coarse face strictly inside its physical carrier and near an
outer parallel endpoint. Here `M` bounds every macrogrid side.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

def macroCarrierBox {d : ℕ} (R : Box d) (phase : Offset R) (B : MacroIndexBlock d) :
    HalfOpenLatticeBox d :=
  ⟨periodicGridAnchor R phase B.lower,
    fun i => offsetVector phase i + (B.upper i + 1) * (R i : ℤ)⟩

def macroLowerBoundaryOrigin {d : ℕ} (B : MacroIndexBlock d) (i : Fin d) : Site d :=
  Function.update B.lower i (B.lower i - 1)

def macroUpperBoundaryOrigin {d : ℕ} (B : MacroIndexBlock d) (i : Fin d) : Site d :=
  Function.update B.lower i (B.upper i)

private theorem macro_edge_contains_lower {d : ℕ} (u : Site d) (i : Fin d) :
    (MacroIndexBlock.edge u i).Contains u := by
  intro j
  change u j ≤ u j ∧ u j ≤ Function.update u i (u i + 1) j
  by_cases hji : j = i
  · subst j; simp
  · simp [Function.update_of_ne hji]

private theorem macro_edge_contains_upper {d : ℕ} (u : Site d) (i : Fin d) :
    (MacroIndexBlock.edge u i).Contains (Function.update u i (u i + 1)) := by
  intro j
  change u j ≤ Function.update u i (u i + 1) j ∧
    Function.update u i (u i + 1) j ≤ Function.update u i (u i + 1) j
  by_cases hji : j = i
  · subst j; simp
  · simp [Function.update_of_ne hji]

private theorem macro_block_valid {d : ℕ} {mark : Site d → Fin d → Prop}
    {center : Site d} {B : MacroIndexBlock d}
    (hclass : ∀ u, B.Contains u ↔ MacroMergeEquivalent mark center u) :
    ∀ i, B.lower i ≤ B.upper i := by
  have hc := (hclass center).mpr (MacroMergeEquivalent.refl mark center)
  intro i
  exact (hc i).1.trans (hc i).2

theorem macro_final_block_lower_boundary_unmarked {d : ℕ}
    {mark : Site d → Fin d → Prop} {center : Site d} {B : MacroIndexBlock d}
    (hclass : ∀ u, B.Contains u ↔ MacroMergeEquivalent mark center u) (i : Fin d) :
    ¬ mark (macroLowerBoundaryOrigin B i) i := by
  intro hm
  let u := macroLowerBoundaryOrigin B i
  have hnext : Function.update u i (u i + 1) = B.lower := by
    funext j
    by_cases hji : j = i
    · subst j; simp [u, macroLowerBoundaryOrigin]
    · simp [u, macroLowerBoundaryOrigin, Function.update_of_ne hji]
  have hedge : MacroMergeEquivalent mark u B.lower := by
    rw [← hnext]
    exact ⟨.edge u i, .edge u i hm, macro_edge_contains_lower u i, macro_edge_contains_upper u i⟩
  have hlo : B.Contains B.lower := fun j => ⟨le_rfl, macro_block_valid hclass j⟩
  have hu := (hclass u).mpr (((hclass B.lower).mp hlo).trans hedge.symm)
  have hi := (hu i).1
  change B.lower i ≤ Function.update B.lower i (B.lower i - 1) i at hi
  simp only [Function.update_self] at hi
  omega

theorem macro_final_block_upper_boundary_unmarked {d : ℕ}
    {mark : Site d → Fin d → Prop} {center : Site d} {B : MacroIndexBlock d}
    (hclass : ∀ u, B.Contains u ↔ MacroMergeEquivalent mark center u) (i : Fin d) :
    ¬ mark (macroUpperBoundaryOrigin B i) i := by
  intro hm
  let u := macroUpperBoundaryOrigin B i
  have hu : B.Contains u := by
    intro j
    by_cases hji : j = i
    · subst j; simp [u, macroUpperBoundaryOrigin, macro_block_valid hclass]
    · simp [u, macroUpperBoundaryOrigin, Function.update_of_ne hji, macro_block_valid hclass]
  have hedge : MacroMergeEquivalent mark u (Function.update u i (u i + 1)) :=
    ⟨.edge u i, .edge u i hm, macro_edge_contains_lower u i, macro_edge_contains_upper u i⟩
  have hnext := (hclass _).mpr (((hclass u).mp hu).trans hedge)
  have hi := (hnext i).2
  simp only [Function.update_self] at hi
  change Function.update B.lower i (B.upper i) i + 1 ≤ B.upper i at hi
  simp only [Function.update_self] at hi
  omega

theorem macroCarrierBox_point_near_lower {d M : ℕ} (R : Box d) (phase : Offset R)
    {B : MacroIndexBlock d} (hwidth : B.WidthAtMost 1)
    (hmesh : ∀ i, (R i : ℕ) ≤ M) {w : Site d}
    (hw : w ∈ (macroCarrierBox R phase B).cells) :
    CoordinateDistLE (2 * M) w (periodicGridAnchor R phase B.lower) := by
  intro i
  have hwi := hw i
  have hwidthi := hwidth i
  have hmesh' : (R i : ℤ) ≤ (M : ℤ) := by exact_mod_cast hmesh i
  have hpos : 0 < (R i : ℤ) := by exact_mod_cast (R i).property
  change offsetVector phase i + B.lower i * (R i : ℤ) ≤ w i ∧
    w i < offsetVector phase i + (B.upper i + 1) * (R i : ℤ) at hwi
  change |w i - (offsetVector phase i + B.lower i * (R i : ℤ))| ≤ ((2 * M : ℕ) : ℤ)
  rw [abs_of_nonneg (by omega), Nat.cast_mul]
  have hmul := mul_le_mul_of_nonneg_right hwidthi hpos.le
  norm_num at hmul ⊢
  nlinarith

private theorem macro_lower_origin_near {d : ℕ} (B : MacroIndexBlock d) (i : Fin d) :
    CoordinateDistLE 1 (macroLowerBoundaryOrigin B i) B.lower := by
  intro j
  by_cases hji : j = i
  · subst j; simp [macroLowerBoundaryOrigin]
  · simp [macroLowerBoundaryOrigin, Function.update_of_ne hji]

private theorem macro_upper_origin_near {d : ℕ} {B : MacroIndexBlock d}
    (hvalid : ∀ i, B.lower i ≤ B.upper i) (hwidth : B.WidthAtMost 1) (i : Fin d) :
    CoordinateDistLE 1 (macroUpperBoundaryOrigin B i) B.lower := by
  intro j
  by_cases hji : j = i
  · subst j
    simp only [macroUpperBoundaryOrigin, Function.update_self]
    rw [abs_of_nonneg (sub_nonneg.mpr (hvalid i))]
    exact hwidth i
  · simp [macroUpperBoundaryOrigin, Function.update_of_ne hji]

theorem macroCarrierBox_point_near_origin {d M : ℕ} (R : Box d) (phase : Offset R)
    {B : MacroIndexBlock d} (hwidth : B.WidthAtMost 1)
    (hmesh : ∀ i, (R i : ℕ) ≤ M) {w origin : Site d}
    (hw : w ∈ (macroCarrierBox R phase B).cells)
    (horigin : CoordinateDistLE 1 origin B.lower) :
    CoordinateDistLE (3 * M) w (periodicGridAnchor R phase origin) := by
  have hpoint := macroCarrierBox_point_near_lower R phase hwidth hmesh hw
  have hanchors := periodicGridAnchor_distance R phase hmesh horigin
  have hnear := hpoint.triangle hanchors.symm
  simpa only [Nat.one_mul, show 2 * M + M = 3 * M by omega] using hnear

theorem macroCarrierBox_inside_face_witness {d : ℕ}
    (boxes : Site d → HalfOpenLatticeBox d)
    (hboxes : ∀ s w, w ∈ (boxes s).cells → boxes w = boxes s)
    (R : Box d) (phase : Offset R) (B : MacroIndexBlock d)
    {s z : Site d} (hzC : z ∈ (boxes s).cells)
    (hzP : z ∈ (macroCarrierBox R phase B).cells) (i : Fin d) (upper : Bool)
    (hin : (macroCarrierBox R phase B).lower i < coarseFaceLevel boxes s i upper ∧
      coarseFaceLevel boxes s i upper < (macroCarrierBox R phase B).upper i) :
    ∃ w : Site d, CoarseFaceAdjacent boxes w i upper ∧
      w ∈ (macroCarrierBox R phase B).cells ∧
      coarseFaceLevel boxes w i upper = coarseFaceLevel boxes s i upper := by
  let q : ℤ := if upper then (boxes s).upper i - 1 else (boxes s).lower i
  let w : Site d := Function.update z i q
  have hqC : (boxes s).lower i ≤ q ∧ q < (boxes s).upper i := by
    have hz := hzC i
    cases upper <;> dsimp [q] <;> omega
  have hqrange : coarseFaceLevel boxes s i upper - 1 ≤ q ∧
      q ≤ coarseFaceLevel boxes s i upper := by
    cases upper <;> simp [q, coarseFaceLevel]
  have hqP : (macroCarrierBox R phase B).lower i ≤ q ∧
      q < (macroCarrierBox R phase B).upper i := by omega
  have hwC : w ∈ (boxes s).cells := by
    intro j
    by_cases hji : j = i
    · subst j; simpa only [w, Function.update_self] using hqC
    · simpa only [w, Function.update_of_ne hji] using hzC j
  have hwP : w ∈ (macroCarrierBox R phase B).cells := by
    intro j
    by_cases hji : j = i
    · subst j; simpa only [w, Function.update_self] using hqP
    · simpa only [w, Function.update_of_ne hji] using hzP j
  have hbox : boxes w = boxes s := hboxes s w hwC
  refine ⟨w, ⟨by simpa only [hbox] using hwC, ?_⟩, hwP, ?_⟩
  · rw [hbox]
    cases upper <;> simp [w, q]
  · simp only [coarseFaceLevel, hbox]

theorem macro_lower_boundary_plane {d : ℕ} (R : Box d) (phase : Offset R)
    (B : MacroIndexBlock d) (i : Fin d) :
    offsetVector phase i + (macroLowerBoundaryOrigin B i i + 1) * (R i : ℤ) =
      (macroCarrierBox R phase B).lower i := by
  simp [macroLowerBoundaryOrigin, macroCarrierBox, periodicGridAnchor]

theorem macro_upper_boundary_plane {d : ℕ} (R : Box d) (phase : Offset R)
    (B : MacroIndexBlock d) (i : Fin d) :
    offsetVector phase i + (macroUpperBoundaryOrigin B i i + 1) * (R i : ℤ) =
      (macroCarrierBox R phase B).upper i := by
  simp [macroUpperBoundaryOrigin, macroCarrierBox]

/-- A coarse endpoint strictly inside a completed carrier is farther than
the marking margin from either parallel outer endpoint. -/
theorem macro_final_block_inside_face_far {d M reach margin : ℕ}
    (boxes : Site d → HalfOpenLatticeBox d)
    (hboxes : ∀ s w, w ∈ (boxes s).cells → boxes w = boxes s)
    (R : Box d) (phase : Offset R) {center : Site d} {B : MacroIndexBlock d}
    (hclass : ∀ u, B.Contains u ↔
      MacroMergeEquivalent (MacroGridFaceMarked boxes R phase reach margin) center u)
    (hwidth : B.WidthAtMost 1) (hmesh : ∀ i, (R i : ℕ) ≤ M)
    (hreach : 3 * M ≤ reach) {s z : Site d}
    (hzC : z ∈ (boxes s).cells) (hzP : z ∈ (macroCarrierBox R phase B).cells)
    (i : Fin d) (upper : Bool)
    (hin : (macroCarrierBox R phase B).lower i < coarseFaceLevel boxes s i upper ∧
      coarseFaceLevel boxes s i upper < (macroCarrierBox R phase B).upper i) :
    (margin : ℤ) < coarseFaceLevel boxes s i upper - (macroCarrierBox R phase B).lower i ∧
      (margin : ℤ) < (macroCarrierBox R phase B).upper i - coarseFaceLevel boxes s i upper := by
  obtain ⟨w, hadj, hwP, hlevel⟩ :=
    macroCarrierBox_inside_face_witness boxes hboxes R phase B hzC hzP i upper hin
  constructor
  · by_contra hbad
    apply macro_final_block_lower_boundary_unmarked hclass i
    refine ⟨w, upper, hadj, ?_, ?_⟩
    · exact (macroCarrierBox_point_near_origin R phase hwidth hmesh hwP
        (macro_lower_origin_near B i)).mono hreach
    · rw [macro_lower_boundary_plane, hlevel, abs_of_pos (sub_pos.mpr hin.1)]
      omega
  · by_contra hbad
    apply macro_final_block_upper_boundary_unmarked hclass i
    refine ⟨w, upper, hadj, ?_, ?_⟩
    · exact (macroCarrierBox_point_near_origin R phase hwidth hmesh hwP
        (macro_upper_origin_near (macro_block_valid hclass) hwidth i)).mono hreach
    · rw [macro_upper_boundary_plane, hlevel, abs_sub_comm,
        abs_of_pos (sub_pos.mpr hin.2)]
      omega

theorem macroCarrierBox_width_lower {d : ℕ} (R : Box d) (phase : Offset R)
    {B : MacroIndexBlock d} (hvalid : ∀ i, B.lower i ≤ B.upper i) (i : Fin d) :
    (R i : ℤ) ≤ (macroCarrierBox R phase B).upper i -
      (macroCarrierBox R phase B).lower i := by
  have hmul := mul_le_mul_of_nonneg_right (hvalid i) (show 0 ≤ (R i : ℤ) from Nat.cast_nonneg _)
  change (R i : ℤ) ≤ (offsetVector phase i + (B.upper i + 1) * (R i : ℤ)) -
    (offsetVector phase i + B.lower i * (R i : ℤ))
  nlinarith

/-- Every nonempty intersection with a coarse box has width at least the
margin on every axis. Only the original coarse-box and macrocell minimum
widths are used in addition to the proved outer-face clearance. -/
theorem macro_final_block_intersection_width {d M reach margin : ℕ}
    (boxes : Site d → HalfOpenLatticeBox d)
    (hboxes : ∀ s w, w ∈ (boxes s).cells → boxes w = boxes s)
    (R : Box d) (phase : Offset R) {center : Site d} {B : MacroIndexBlock d}
    (hclass : ∀ u, B.Contains u ↔
      MacroMergeEquivalent (MacroGridFaceMarked boxes R phase reach margin) center u)
    (hwidth : B.WidthAtMost 1) (hmesh : ∀ i, (R i : ℕ) ≤ M)
    (hminmesh : ∀ i, margin ≤ (R i : ℕ)) (hreach : 3 * M ≤ reach)
    {s z : Site d} (hcoarse : ∀ i, (margin : ℤ) ≤ (boxes s).upper i - (boxes s).lower i)
    (hzC : z ∈ (boxes s).cells) (hzP : z ∈ (macroCarrierBox R phase B).cells) :
    ∀ i : Fin d, (margin : ℤ) ≤
      min ((macroCarrierBox R phase B).upper i) ((boxes s).upper i) -
        max ((macroCarrierBox R phase B).lower i) ((boxes s).lower i) := by
  intro i
  have hziC := hzC i
  have hziP := hzP i
  have hwhole : (margin : ℤ) ≤ (macroCarrierBox R phase B).upper i -
      (macroCarrierBox R phase B).lower i := by
    have hmin : (margin : ℤ) ≤ (R i : ℤ) := by exact_mod_cast hminmesh i
    exact hmin.trans (macroCarrierBox_width_lower R phase (macro_block_valid hclass) i)
  have hcoarsei := hcoarse i
  by_cases hlo : (boxes s).lower i ≤ (macroCarrierBox R phase B).lower i
  · by_cases hhi : (boxes s).upper i < (macroCarrierBox R phase B).upper i
    · have hin : (macroCarrierBox R phase B).lower i < coarseFaceLevel boxes s i true ∧
          coarseFaceLevel boxes s i true < (macroCarrierBox R phase B).upper i := by
        simp only [coarseFaceLevel, ↓reduceIte]
        constructor <;> omega
      have hfar := macro_final_block_inside_face_far boxes hboxes R phase hclass hwidth
        hmesh hreach hzC hzP i true hin
      have hgap : (margin : ℤ) < (boxes s).upper i - (macroCarrierBox R phase B).lower i := by
        simpa only [coarseFaceLevel, ↓reduceIte] using hfar.1
      omega
    · omega
  · by_cases hhi : (boxes s).upper i ≤ (macroCarrierBox R phase B).upper i
    · omega
    · have hin : (macroCarrierBox R phase B).lower i < coarseFaceLevel boxes s i false ∧
          coarseFaceLevel boxes s i false < (macroCarrierBox R phase B).upper i := by
        simp only [coarseFaceLevel, Bool.false_eq_true, ↓reduceIte]
        constructor <;> omega
      have hfar := macro_final_block_inside_face_far boxes hboxes R phase hclass hwidth
        hmesh hreach hzC hzP i false hin
      have hgap : (margin : ℤ) < (macroCarrierBox R phase B).upper i - (boxes s).lower i := by
        simpa only [coarseFaceLevel, Bool.false_eq_true, ↓reduceIte] using hfar.2
      omega

/-- End-to-end fat-block consequence for an actual regulated coarse-box
family, retaining the finite closure certificate and its exact class. -/
theorem RegulatedFaceFamily.exists_fat_macro_block
    {d nearFactor gap M reach margin : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R)
    (hmesh : ∀ i, (R i : ℕ) ≤ M) (hmargin : ∀ i, 2 * margin < (R i : ℕ))
    (hgap : 2 * M + 2 * margin < gap)
    (hcomparison : reach + 2 * M + reach ≤ nearFactor * F.scale)
    (hreach : 3 * M ≤ reach) (center : Site d) :
    ∃ B : MacroIndexBlock d,
      MacroMergeCluster (MacroGridFaceMarked (F.boxAt x) R phase reach margin) B ∧
      B.WidthAtMost 1 ∧
      (∀ u, B.Contains u ↔
        MacroMergeEquivalent (MacroGridFaceMarked (F.boxAt x) R phase reach margin) center u) ∧
      ∀ (s z : Site d), z ∈ (F.boxAt x s).cells →
        z ∈ (macroCarrierBox R phase B).cells → ∀ i : Fin d,
          (margin : ℤ) ≤ min ((macroCarrierBox R phase B).upper i) ((F.boxAt x s).upper i) -
            max ((macroCarrierBox R phase B).lower i) ((F.boxAt x s).lower i) := by
  have hexcl := F.macroGridFaceMarked_exclusion x R phase hmesh hmargin hgap hcomparison
  obtain ⟨B, hB, hwidth, hclass⟩ := macroMergeClass_is_finite_block hexcl center
  refine ⟨B, hB, hwidth, hclass, ?_⟩
  intro s z hzC hzP
  apply macro_final_block_intersection_width (F.boxAt x)
    (fun _ _ hw => F.boxAt_agrees_on_box x hw) R phase hclass hwidth hmesh
    (fun i => by have hi := hmargin i; omega) hreach ?_ hzC hzP
  intro i
  have hwide := (F.boxAt_width x s i).1
  have hgap' : (margin : ℤ) ≤ (gap : ℤ) := by exact_mod_cast (show margin ≤ gap by omega)
  omega

end ContinuousRectangleTilings
