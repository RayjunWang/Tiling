import Theorems.RectangleTilingsLocallyFiniteCover
import Mathlib.Tactic.Linarith

/-!
# Bounded rectangular-hull closure of marked grid edges

Grid cells are indexed by integer vectors. `MarkedPlaneExclusion` says
that two marked edges in the same direction, whose lower cell indices
are within distance two, cross the same coordinate plane. Under this
explicit hypothesis every finite cluster obtained from marked edges by
merging overlapping rectangular hulls has at most two cells per axis.

The geometric bridge still required by the archive is to attach an actual
coarse-face witness to each marked edge and derive this exclusion from
the witness-distance and separated-level estimates. This module does not
assume or assert any fragment-fatness conclusion.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- Inclusive bounds for a rectangular block of macrogrid cell indices. -/
structure MacroIndexBlock (d : ℕ) where
  lower : Site d
  upper : Site d

namespace MacroIndexBlock

def Contains {d : ℕ} (B : MacroIndexBlock d) (u : Site d) : Prop :=
  ∀ i, B.lower i ≤ u i ∧ u i ≤ B.upper i

def WidthAtMost {d : ℕ} (B : MacroIndexBlock d) (N : ℕ) : Prop :=
  ∀ i, B.upper i - B.lower i ≤ (N : ℤ)

def singleton {d : ℕ} (u : Site d) : MacroIndexBlock d := ⟨u, u⟩

def edge {d : ℕ} (u : Site d) (i : Fin d) : MacroIndexBlock d :=
  ⟨u, Function.update u i (u i + 1)⟩

def hull {d : ℕ} (B C : MacroIndexBlock d) : MacroIndexBlock d :=
  ⟨fun i => min (B.lower i) (C.lower i), fun i => max (B.upper i) (C.upper i)⟩

theorem contains_hull_left {d : ℕ} {B C : MacroIndexBlock d} {u : Site d}
    (hu : B.Contains u) : (B.hull C).Contains u := by
  intro i
  have hi := hu i
  exact ⟨(min_le_left _ _).trans hi.1, hi.2.trans (le_max_left _ _)⟩

theorem contains_hull_right {d : ℕ} {B C : MacroIndexBlock d} {u : Site d}
    (hu : C.Contains u) : (B.hull C).Contains u := by
  intro i
  have hi := hu i
  exact ⟨(min_le_right _ _).trans hi.1, hi.2.trans (le_max_right _ _)⟩

theorem distance_of_width {d N : ℕ} {B : MacroIndexBlock d}
    (hwidth : B.WidthAtMost N) {u v : Site d} (hu : B.Contains u) (hv : B.Contains v) :
    CoordinateDistLE N u v := by
  intro i
  have hwi := hwidth i
  have hui := hu i
  have hvi := hv i
  rw [abs_le]
  constructor <;> omega

theorem hull_width_two {d : ℕ} {B C : MacroIndexBlock d}
    (hB : B.WidthAtMost 1) (hC : C.WidthAtMost 1) {p : Site d}
    (hpB : B.Contains p) (hpC : C.Contains p) : (B.hull C).WidthAtMost 2 := by
  intro i
  have hb := hB i
  have hc := hC i
  have hp := hpB i
  have hq := hpC i
  change max (B.upper i) (C.upper i) - min (B.lower i) (C.lower i) ≤ (2 : ℤ)
  omega

/-- Every internal coordinate plane has an actual marked edge witness
whose lower cell is inside the block. Hulls cannot create endpoint levels. -/
def Witnessed {d : ℕ} (mark : Site d → Fin d → Prop) (B : MacroIndexBlock d) : Prop :=
  ∀ (i : Fin d) (k : ℤ), B.lower i < k → k ≤ B.upper i →
    ∃ u : Site d, B.Contains u ∧ mark u i ∧ u i + 1 = k

theorem witnessed_hull {d : ℕ} {mark : Site d → Fin d → Prop}
    {B C : MacroIndexBlock d} (hB : Witnessed mark B) (hC : Witnessed mark C)
    {p : Site d} (hpB : B.Contains p) (hpC : C.Contains p) : Witnessed mark (B.hull C) := by
  intro i k hlo hhi
  have hp := hpB i
  have hq := hpC i
  change min (B.lower i) (C.lower i) < k at hlo
  change k ≤ max (B.upper i) (C.upper i) at hhi
  have hcases : (B.lower i < k ∧ k ≤ B.upper i) ∨
      (C.lower i < k ∧ k ≤ C.upper i) := by omega
  rcases hcases with h | h
  · obtain ⟨u, hu, hm, he⟩ := hB i k h.1 h.2
    exact ⟨u, contains_hull_left hu, hm, he⟩
  · obtain ⟨u, hu, hm, he⟩ := hC i k h.1 h.2
    exact ⟨u, contains_hull_right hu, hm, he⟩

end MacroIndexBlock

/-- Nearby parallel marked edges may not cross distinct grid planes. -/
def MarkedPlaneExclusion {d : ℕ} (mark : Site d → Fin d → Prop) : Prop :=
  ∀ (u v : Site d) (i : Fin d), mark u i → mark v i →
    CoordinateDistLE 2 u v → u i = v i

/-- A finite closure derivation. Marked edges and singleton cells are atoms;
overlapping clusters merge by taking their full rectangular hull. This
also admits every newly incident marked join after a hull has expanded. -/
inductive MacroMergeCluster {d : ℕ} (mark : Site d → Fin d → Prop) :
    MacroIndexBlock d → Prop
  | singleton (u : Site d) : MacroMergeCluster mark (.singleton u)
  | edge (u : Site d) (i : Fin d) (hm : mark u i) : MacroMergeCluster mark (.edge u i)
  | merge {B C : MacroIndexBlock d} (hB : MacroMergeCluster mark B)
      (hC : MacroMergeCluster mark C) (p : Site d)
      (hpB : B.Contains p) (hpC : C.Contains p) : MacroMergeCluster mark (B.hull C)

theorem MacroMergeCluster.witnessed {d : ℕ} {mark : Site d → Fin d → Prop}
    {B : MacroIndexBlock d} (hB : MacroMergeCluster mark B) : B.Witnessed mark := by
  induction hB with
  | singleton u =>
      intro i k hlo hhi
      change u i < k at hlo
      change k ≤ u i at hhi
      omega
  | edge u i hm =>
      intro j k hlo hhi
      change u j < k at hlo
      change k ≤ Function.update u i (u i + 1) j at hhi
      by_cases hji : j = i
      · subst j
        simp only [Function.update_self] at hhi
        refine ⟨u, ?_, hm, by omega⟩
        intro j
        change u j ≤ u j ∧ u j ≤ Function.update u i (u i + 1) j
        by_cases hj : j = i
        · subst j; simp
        · simp [Function.update_of_ne hj]
      · rw [Function.update_of_ne hji] at hhi
        omega
  | merge _ _ _ hpB hpC ihB ihC =>
      exact MacroIndexBlock.witnessed_hull ihB ihC hpB hpC

theorem MacroIndexBlock.width_one_of_witness_exclusion {d : ℕ}
    {mark : Site d → Fin d → Prop} (hexcl : MarkedPlaneExclusion mark)
    {B : MacroIndexBlock d} (hwidth : B.WidthAtMost 2) (hwitness : B.Witnessed mark) :
    B.WidthAtMost 1 := by
  intro i
  by_contra hbad
  have hspan : B.lower i + 2 ≤ B.upper i := by omega
  obtain ⟨u, hu, hmu, hku⟩ := hwitness i (B.lower i + 1) (by omega) (by omega)
  obtain ⟨v, hv, hmv, hkv⟩ := hwitness i (B.lower i + 2) (by omega) hspan
  have heq := hexcl u v i hmu hmv (MacroIndexBlock.distance_of_width hwidth hu hv)
  omega

/-- Every finite rectangular-hull closure occupies at most two consecutive
macrogrid cells in each coordinate. -/
theorem MacroMergeCluster.width_one {d : ℕ} {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) {B : MacroIndexBlock d}
    (hB : MacroMergeCluster mark B) : B.WidthAtMost 1 := by
  induction hB with
  | singleton u => intro i; simp [MacroIndexBlock.singleton]
  | edge u i hm =>
      intro j
      change Function.update u i (u i + 1) j - u j ≤ (1 : ℤ)
      by_cases hji : j = i
      · subst j; simp
      · simp [Function.update_of_ne hji]
  | merge hB hC p hpB hpC ihB ihC =>
      exact MacroIndexBlock.width_one_of_witness_exclusion hexcl
        (MacroIndexBlock.hull_width_two ihB ihC hpB hpC)
        (MacroIndexBlock.witnessed_hull hB.witnessed hC.witnessed hpB hpC)

/-- The equivalence generated by all finite hull-closure derivations. -/
def MacroMergeEquivalent {d : ℕ} (mark : Site d → Fin d → Prop) (u v : Site d) : Prop :=
  ∃ B : MacroIndexBlock d, MacroMergeCluster mark B ∧ B.Contains u ∧ B.Contains v

theorem MacroMergeEquivalent.refl {d : ℕ} (mark : Site d → Fin d → Prop) (u : Site d) :
    MacroMergeEquivalent mark u u :=
  ⟨.singleton u, .singleton u, fun _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨le_rfl, le_rfl⟩⟩

theorem MacroMergeEquivalent.symm {d : ℕ} {mark : Site d → Fin d → Prop}
    {u v : Site d} (h : MacroMergeEquivalent mark u v) : MacroMergeEquivalent mark v u := by
  obtain ⟨B, hB, hu, hv⟩ := h
  exact ⟨B, hB, hv, hu⟩

theorem MacroMergeEquivalent.trans {d : ℕ} {mark : Site d → Fin d → Prop}
    {u v w : Site d} (huv : MacroMergeEquivalent mark u v)
    (hvw : MacroMergeEquivalent mark v w) : MacroMergeEquivalent mark u w := by
  obtain ⟨B, hB, hu, hv⟩ := huv
  obtain ⟨C, hC, hv', hw⟩ := hvw
  exact ⟨B.hull C, .merge hB hC v hv hv',
    MacroIndexBlock.contains_hull_left hu, MacroIndexBlock.contains_hull_right hw⟩

theorem MacroMergeEquivalent.distance_one {d : ℕ} {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) {u v : Site d} (h : MacroMergeEquivalent mark u v) :
    CoordinateDistLE 1 u v := by
  obtain ⟨B, hB, hu, hv⟩ := h
  exact MacroIndexBlock.distance_of_width (hB.width_one hexcl) hu hv

/-- The entire completed cluster, not only any finite stage, lies in a
single block with two consecutive cell indices on each axis. -/
theorem macroMergeClass_in_two_cell_block {d : ℕ} {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (center : Site d) :
    ∃ lower : Site d, ∀ u : Site d, MacroMergeEquivalent mark center u →
      ∀ i, lower i ≤ u i ∧ u i ≤ lower i + 1 := by
  classical
  let lower : Site d := fun i =>
    if ∃ v : Site d, MacroMergeEquivalent mark center v ∧ v i < center i
      then center i - 1 else center i
  refine ⟨lower, ?_⟩
  intro u hu i
  have hdist := abs_le.mp (hu.distance_one hexcl i)
  dsimp only [lower]
  split_ifs with hbelow
  · obtain ⟨v, hv, hvi⟩ := hbelow
    have huv := abs_le.mp ((hu.symm.trans hv).distance_one hexcl i)
    constructor <;> omega
  · have hui : center i ≤ u i := by
      by_contra hlt
      exact hbelow ⟨u, hu, by omega⟩
    constructor <;> omega

theorem macroMergeClass_finite {d : ℕ} {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (center : Site d) :
    Set.Finite {u : Site d | MacroMergeEquivalent mark center u} := by
  classical
  apply ((latticeCube d 1).image (fun v : Site d => center + v)).finite_toSet.subset
  intro u hu
  apply Finset.mem_image.mpr
  refine ⟨u - center, ?_, by abel⟩
  exact (coordinateDistLE_iff_sub_mem_cube u center).mp (hu.symm.distance_one hexcl)

private theorem finite_set_in_merge_cluster {d : ℕ} {mark : Site d → Fin d → Prop}
    (center : Site d) (S : Finset (Site d))
    (hS : ∀ u ∈ S, MacroMergeEquivalent mark center u) :
    ∃ B : MacroIndexBlock d, MacroMergeCluster mark B ∧ B.Contains center ∧
      ∀ u ∈ S, B.Contains u := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨.singleton center, .singleton center, fun _ => ⟨le_rfl, le_rfl⟩, by simp⟩
  | @insert u S hu ih =>
      obtain ⟨B, hB, hcenter, hcontains⟩ := ih (fun v hv => hS v (Finset.mem_insert_of_mem hv))
      obtain ⟨C, hC, hcenter', huC⟩ := hS u (Finset.mem_insert_self u S)
      refine ⟨B.hull C, .merge hB hC center hcenter hcenter',
        MacroIndexBlock.contains_hull_left hcenter, ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact MacroIndexBlock.contains_hull_right huC
      · exact MacroIndexBlock.contains_hull_left (hcontains v hv)

/-- The completed equivalence class is itself a single finitely derived
rectangular block. In particular the closure really terminates; its
coordinate span is bounded without an assumed stopping rule. -/
theorem macroMergeClass_is_finite_block {d : ℕ} {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (center : Site d) :
    ∃ B : MacroIndexBlock d, MacroMergeCluster mark B ∧ B.WidthAtMost 1 ∧
      ∀ u : Site d, B.Contains u ↔ MacroMergeEquivalent mark center u := by
  classical
  let S := (macroMergeClass_finite hexcl center).toFinset
  have hS : ∀ u ∈ S, MacroMergeEquivalent mark center u := by
    intro u hu
    exact (macroMergeClass_finite hexcl center).mem_toFinset.mp hu
  obtain ⟨B, hB, hcenter, hcontains⟩ := finite_set_in_merge_cluster center S hS
  refine ⟨B, hB, hB.width_one hexcl, ?_⟩
  intro u
  constructor
  · intro hu
    exact ⟨B, hB, hcenter, hu⟩
  · intro hu
    exact hcontains u ((macroMergeClass_finite hexcl center).mem_toFinset.mpr hu)

theorem MacroMergeCluster.transport {d : ℕ} {mark other : Site d → Fin d → Prop}
    {B : MacroIndexBlock d} (hB : MacroMergeCluster mark B)
    (hmarks : ∀ u : Site d, B.Contains u → ∀ i, mark u i → other u i) :
    MacroMergeCluster other B := by
  induction hB with
  | singleton u => exact .singleton u
  | edge u i hm =>
      apply MacroMergeCluster.edge u i
      apply hmarks u _ i hm
      intro j
      change u j ≤ u j ∧ u j ≤ Function.update u i (u i + 1) j
      by_cases hji : j = i
      · subst j; simp
      · simp [Function.update_of_ne hji]
  | merge hB hC p hpB hpC ihB ihC =>
      exact .merge
        (ihB (fun u hu => hmarks u (MacroIndexBlock.contains_hull_left hu)))
        (ihC (fun u hu => hmarks u (MacroIndexBlock.contains_hull_right hu))) p hpB hpC

/-- Within the class of inputs satisfying exclusion, a cluster at `center`
is determined by the finitely many edge marks within one index step of
that center. No unbounded search through a marked component is required. -/
theorem macroMergeEquivalent_iff_of_local_marks {d : ℕ}
    {mark other : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (hother : MarkedPlaneExclusion other)
    (center : Site d)
    (hmarks : ∀ u : Site d, CoordinateDistLE 1 center u → ∀ i, mark u i ↔ other u i)
    (v : Site d) : MacroMergeEquivalent mark center v ↔ MacroMergeEquivalent other center v := by
  constructor
  · rintro ⟨B, hB, hc, hv⟩
    refine ⟨B, hB.transport ?_, hc, hv⟩
    intro u hu i hm
    exact (hmarks u (MacroIndexBlock.distance_of_width (hB.width_one hexcl) hc hu) i).mp hm
  · rintro ⟨B, hB, hc, hv⟩
    refine ⟨B, hB.transport ?_, hc, hv⟩
    intro u hu i hm
    exact (hmarks u (MacroIndexBlock.distance_of_width (hB.width_one hother) hc hu) i).mpr hm

/-- The normal-coordinate part of the coarse-face bridge. Two grid planes
at most two meshes apart cannot have distinct well-separated witnesses;
one witness level cannot be close to two different grid planes either. -/
theorem grid_plane_indices_eq_of_separated_witnesses
    {mesh margin separation phase n m w z : ℤ}
    (hmargin : 0 ≤ margin) (hmesh : 2 * margin < mesh)
    (hseparation : 2 * mesh + 2 * margin < separation)
    (hindices : |n - m| ≤ 2)
    (hw : |w - (phase + n * mesh)| ≤ margin)
    (hz : |z - (phase + m * mesh)| ≤ margin)
    (hwz : w = z ∨ separation < |w - z|) : n = m := by
  have hmesh0 : 0 ≤ mesh := by omega
  have hnm := abs_le.mp hindices
  have hnmlow := mul_le_mul_of_nonneg_right hnm.1 hmesh0
  have hnmhigh := mul_le_mul_of_nonneg_right hnm.2 hmesh0
  have hw' := abs_le.mp hw
  have hz' := abs_le.mp hz
  have hwz_bound : |w - z| ≤ 2 * mesh + 2 * margin := by
    rw [abs_le]
    constructor <;> nlinarith
  have heq : w = z := by
    rcases hwz with heq | hfar
    · exact heq
    · omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep := mul_le_mul_of_nonneg_right (show n + 1 ≤ m by omega) hmesh0
    nlinarith
  · have hstep := mul_le_mul_of_nonneg_right (show m + 1 ≤ n by omega) hmesh0
    nlinarith

/-- A usable arithmetic adapter from actual normal-level witnesses to the
combinatorial exclusion. `hlevels` must still be proved geometrically by
placing the two witness faces in one regulated comparison neighborhood. -/
theorem markedPlaneExclusion_of_level_witnesses {d : ℕ}
    {mark : Site d → Fin d → Prop} (mesh phase : Site d)
    (margin separation : ℤ) (level : Site d → Fin d → ℤ)
    (hmargin : 0 ≤ margin) (hmesh : ∀ i, 2 * margin < mesh i)
    (hseparation : ∀ i, 2 * mesh i + 2 * margin < separation)
    (hwitness : ∀ u i, mark u i →
      |level u i - (phase i + (u i + 1) * mesh i)| ≤ margin)
    (hlevels : ∀ u v i, mark u i → mark v i → CoordinateDistLE 2 u v →
      level u i = level v i ∨ separation < |level u i - level v i|) :
    MarkedPlaneExclusion mark := by
  intro u v i hmu hmv hclose
  have heq := grid_plane_indices_eq_of_separated_witnesses hmargin (hmesh i)
    (hseparation i)
    (show |(u i + 1) - (v i + 1)| ≤ 2 by simpa using hclose i)
    (hwitness u i hmu) (hwitness v i hmv) (hlevels u v i hmu hmv hclose)
  omega

end ContinuousRectangleTilings
