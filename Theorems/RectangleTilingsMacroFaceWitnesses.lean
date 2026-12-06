import Theorems.RectangleTilingsMacroMerging
import Theorems.RectangleTilingsMacroGrid
import Theorems.RectangleTilingsCoarsePartition

/-!
# Physical coarse-face witnesses for macrogrid merging

A marked grid edge has a lattice site in its assigned coarse box adjacent
to the chosen parallel face. Its physical distance to the lower macrocell
anchor and the normal distance of the face level to the grid plane are
bounded separately. These explicit bounds let the regulated coarse-box
level theorem imply `MarkedPlaneExclusion`.

The remaining geometric choice is the physical reach: a tangential
marking rule must supply a witness satisfying the displayed full-distance
bound. No fragment-fatness assertion is made here.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

def coarseFaceLevel {d : ℕ} (boxes : Site d → HalfOpenLatticeBox d)
    (w : Site d) (i : Fin d) (upper : Bool) : ℤ :=
  if upper then (boxes w).upper i else (boxes w).lower i

/-- An integer cell of the assigned coarse box abutting the chosen face. -/
def CoarseFaceAdjacent {d : ℕ} (boxes : Site d → HalfOpenLatticeBox d)
    (w : Site d) (i : Fin d) (upper : Bool) : Prop :=
  w ∈ (boxes w).cells ∧
    if upper then w i + 1 = (boxes w).upper i else w i = (boxes w).lower i

theorem coarseFaceLevel_is_endpoint {d : ℕ} (boxes : Site d → HalfOpenLatticeBox d)
    (w : Site d) (i : Fin d) (upper : Bool) :
    coarseFaceLevel boxes w i upper = (boxes w).lower i ∨
      coarseFaceLevel boxes w i upper = (boxes w).upper i := by
  cases upper <;> simp [coarseFaceLevel]

/-- A witness to a marked edge between cells indexed by `u` and `u+e_i`.
`reach` is a full coordinate-distance bound in physical lattice units. -/
def MacroGridFaceMarked {d : ℕ} (boxes : Site d → HalfOpenLatticeBox d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (u : Site d) (i : Fin d) : Prop :=
  ∃ (w : Site d) (upper : Bool), CoarseFaceAdjacent boxes w i upper ∧
    CoordinateDistLE reach w (periodicGridAnchor R phase u) ∧
    |coarseFaceLevel boxes w i upper -
      (offsetVector phase i + (u i + 1) * (R i : ℤ))| ≤ (margin : ℤ)

theorem periodicGridAnchor_distance {d N M : ℕ} (R : Box d) (phase : Offset R)
    (hmesh : ∀ i, (R i : ℕ) ≤ M) {u v : Site d} (huv : CoordinateDistLE N u v) :
    CoordinateDistLE (N * M) (periodicGridAnchor R phase u) (periodicGridAnchor R phase v) := by
  intro i
  change |offsetVector phase i + u i * (R i : ℤ) -
    (offsetVector phase i + v i * (R i : ℤ))| ≤ ((N * M : ℕ) : ℤ)
  rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ (R i : ℤ) from Nat.cast_nonneg _), Nat.cast_mul]
  have hmesh' : (R i : ℤ) ≤ (M : ℤ) := by exact_mod_cast hmesh i
  exact (mul_le_mul_of_nonneg_right (huv i) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hmesh' (Nat.cast_nonneg _))

/-- The physical bridge for any actual coarse-box assignment satisfying
the exact regulated level-separation predicate. -/
theorem markedPlaneExclusion_of_coarse_faces {d comparison gap M reach margin : ℕ}
    (boxes : Site d → HalfOpenLatticeBox d) (R : Box d) (phase : Offset R)
    (hmesh : ∀ i, (R i : ℕ) ≤ M)
    (hmargin : ∀ i, 2 * margin < (R i : ℕ))
    (hgap : 2 * M + 2 * margin < gap)
    (hcomparison : reach + 2 * M + reach ≤ comparison)
    (hlevels : ∀ w z : Site d, CoordinateDistLE comparison z w →
      ∀ (i : Fin d) (a b : ℤ),
        (a = (boxes w).lower i ∨ a = (boxes w).upper i) →
        (b = (boxes z).lower i ∨ b = (boxes z).upper i) →
        a ≠ b → (gap : ℤ) < |a - b|) :
    MarkedPlaneExclusion (MacroGridFaceMarked boxes R phase reach margin) := by
  intro u v i hmu hmv hclose
  obtain ⟨w, upper, _hadj, hw, hwlevel⟩ := hmu
  obtain ⟨z, upper', _hadj', hz, hzlevel⟩ := hmv
  have hanchors := periodicGridAnchor_distance R phase hmesh hclose
  have hzw : CoordinateDistLE comparison z w :=
    ((hz.triangle hanchors.symm).triangle hw.symm).mono hcomparison
  have hseparated : coarseFaceLevel boxes w i upper = coarseFaceLevel boxes z i upper' ∨
      (gap : ℤ) < |coarseFaceLevel boxes w i upper - coarseFaceLevel boxes z i upper'| := by
    by_cases heq : coarseFaceLevel boxes w i upper = coarseFaceLevel boxes z i upper'
    · exact Or.inl heq
    · exact Or.inr (hlevels w z hzw i _ _
        (coarseFaceLevel_is_endpoint boxes w i upper)
        (coarseFaceLevel_is_endpoint boxes z i upper') heq)
  have hmargin' : 2 * (margin : ℤ) < (R i : ℤ) := by exact_mod_cast hmargin i
  have hgap' : 2 * (R i : ℤ) + 2 * (margin : ℤ) < (gap : ℤ) := by
    have h := lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hmesh i))
      (2 * margin)) hgap
    exact_mod_cast h
  have heq := grid_plane_indices_eq_of_separated_witnesses (Nat.cast_nonneg margin)
    hmargin' hgap'
    (show |(u i + 1) - (v i + 1)| ≤ 2 by simpa using hclose i)
    hwlevel hzlevel hseparated
  omega

theorem RegulatedFaceFamily.macroGridFaceMarked_exclusion
    {d nearFactor gap M reach margin : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R)
    (hmesh : ∀ i, (R i : ℕ) ≤ M)
    (hmargin : ∀ i, 2 * margin < (R i : ℕ))
    (hgap : 2 * M + 2 * margin < gap)
    (hcomparison : reach + 2 * M + reach ≤ nearFactor * F.scale) :
    MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin) := by
  apply markedPlaneExclusion_of_coarse_faces (F.boxAt x) R phase hmesh hmargin hgap hcomparison
  intro w z hnear i a b ha hb hab
  exact F.boxAt_levels_separated x hnear ha hb hab

/-- The regulated partition construction supplies an actual common coarse
box family for every phase, with all numerical thresholds explicit. -/
theorem exists_macrogrid_mergeable_face_family (d : ℕ) (R : Box d)
    (M reach margin : ℕ) (hmesh : ∀ i, (R i : ℕ) ≤ M)
    (hmargin : ∀ i, 2 * margin < (R i : ℕ)) :
    ∃ F : RegulatedFaceFamily d (2 * reach + 2 * M) (2 * M + 2 * margin + 1),
      ∀ (x : FreeBinaryShift d) (phase : Offset R),
        MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin) := by
  obtain ⟨F⟩ := exists_regulatedFaceFamily d (2 * reach + 2 * M) (2 * M + 2 * margin + 1)
  refine ⟨F, fun x phase => ?_⟩
  apply F.macroGridFaceMarked_exclusion x R phase hmesh hmargin (by omega)
  have hm := Nat.mul_le_mul_left (2 * reach + 2 * M) (show 1 ≤ F.scale by
    have hp := F.scale_pos; omega)
  simpa only [Nat.mul_one, show reach + 2 * M + reach = 2 * reach + 2 * M by omega] using hm

/-- One coarse partition works for all macro types with the same mesh
upper bound and normal-margin bound, and for all their phases. -/
theorem exists_uniform_macrogrid_mergeable_face_family (d M reach margin : ℕ) :
    ∃ F : RegulatedFaceFamily d (2 * reach + 2 * M) (2 * M + 2 * margin + 1),
      ∀ (x : FreeBinaryShift d) (R : Box d) (phase : Offset R),
        (∀ i, (R i : ℕ) ≤ M) → (∀ i, 2 * margin < (R i : ℕ)) →
        MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin) := by
  obtain ⟨F⟩ := exists_regulatedFaceFamily d (2 * reach + 2 * M) (2 * M + 2 * margin + 1)
  refine ⟨F, fun x R phase hmesh hmargin => ?_⟩
  apply F.macroGridFaceMarked_exclusion x R phase hmesh hmargin (by omega)
  have hm := Nat.mul_le_mul_left (2 * reach + 2 * M) (show 1 ≤ F.scale by
    have hp := F.scale_pos; omega)
  simpa only [Nat.mul_one, show reach + 2 * M + reach = 2 * reach + 2 * M by omega] using hm

end ContinuousRectangleTilings
