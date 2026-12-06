import Theorems.RectangleTilingsCoarseChartPacking

/-!
# Uniform actual carrier intersections on refined anchor classes

The geometric refinement cuts at the indices of the two coarse interval
endpoints and their successors. A nonsingleton index class cannot contain
a partial one-step fringe. Intersections therefore retain fixed fringes
on stationary axes and full grid steps on genuinely variable axes.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def carrierEndpointCuts (origin mesh lower upper : ℤ) : Finset ℤ :=
  { (lower - origin) / mesh, (lower - origin) / mesh + 1,
    (upper - origin) / mesh, (upper - origin) / mesh + 1 }

theorem anchorIntervalRank_compare (cuts : Finset ℤ) {n m : ℤ}
    (heq : anchorIntervalRank cuts n = anchorIntervalRank cuts m)
    {a : ℤ} (ha : a ∈ cuts) : a ≤ n ↔ a ≤ m := by
  have hp : anchorIntervalProfile (fun _ : Fin 1 => cuts) (fun _ => n) =
      anchorIntervalProfile (fun _ : Fin 1 => cuts) (fun _ => m) := by
    funext i
    apply Fin.ext
    exact heq
  exact anchorIntervalProfile_compare _ hp (0 : Fin 1) ha

private theorem rank_isolates_endpoint (cuts : Finset ℤ) {n m q : ℤ}
    (heq : anchorIntervalRank cuts n = anchorIntervalRank cuts m)
    (hq : q ∈ cuts) (hq1 : q + 1 ∈ cuts) (hn : n = q) : m = q := by
  have h₁ := anchorIntervalRank_compare cuts heq hq
  have h₂ := anchorIntervalRank_compare cuts heq hq1
  omega

theorem grid_floor_bounds (origin mesh a : ℤ) (hmesh : 0 < mesh) :
    origin + ((a - origin) / mesh) * mesh ≤ a ∧
      a < origin + ((a - origin) / mesh + 1) * mesh := by
  have hlo := (Int.le_ediv_iff_mul_le hmesh).mp (le_rfl : (a - origin) / mesh ≤ (a - origin) / mesh)
  have hhi := (Int.ediv_lt_iff_lt_mul hmesh).mp
    (show (a - origin) / mesh < (a - origin) / mesh + 1 by omega)
  constructor <;> nlinarith

/-- Exact one-dimensional fringe lemma. If an endpoint-refined class has
two different indices, any nonempty intersection forces the whole grid
step to lie inside the coarse interval at every index of that class. -/
theorem full_step_intersection_profile_uniform (origin mesh lower upper : ℤ)
    (hmesh : 0 < mesh) {n m : ℤ} (hne : n ≠ m)
    (hprofile : anchorIntervalRank (carrierEndpointCuts origin mesh lower upper) n =
      anchorIntervalRank (carrierEndpointCuts origin mesh lower upper) m)
    (hoverlap : ∃ z : ℤ, origin + n * mesh ≤ z ∧ z < origin + (n + 1) * mesh ∧
      lower ≤ z ∧ z < upper) :
    ∀ p : ℤ, anchorIntervalRank (carrierEndpointCuts origin mesh lower upper) p =
      anchorIntervalRank (carrierEndpointCuts origin mesh lower upper) n →
      lower ≤ origin + p * mesh ∧ origin + (p + 1) * mesh ≤ upper := by
  let qa := (lower - origin) / mesh
  let qb := (upper - origin) / mesh
  have hqa : qa ∈ carrierEndpointCuts origin mesh lower upper := by simp [qa, carrierEndpointCuts]
  have hqa1 : qa + 1 ∈ carrierEndpointCuts origin mesh lower upper := by simp [qa, carrierEndpointCuts]
  have hqb : qb ∈ carrierEndpointCuts origin mesh lower upper := by simp [qb, carrierEndpointCuts]
  have hqb1 : qb + 1 ∈ carrierEndpointCuts origin mesh lower upper := by simp [qb, carrierEndpointCuts]
  have hboundsA := grid_floor_bounds origin mesh lower hmesh
  have hboundsB := grid_floor_bounds origin mesh upper hmesh
  change origin + qa * mesh ≤ lower ∧ lower < origin + (qa + 1) * mesh at hboundsA
  change origin + qb * mesh ≤ upper ∧ upper < origin + (qb + 1) * mesh at hboundsB
  have hnqa : n ≠ qa := by
    intro heq
    have hm := rank_isolates_endpoint _ hprofile hqa hqa1 heq
    exact hne (heq.trans hm.symm)
  have hnqb : n ≠ qb := by
    intro heq
    have hm := rank_isolates_endpoint _ hprofile hqb hqb1 heq
    exact hne (heq.trans hm.symm)
  obtain ⟨z, hnz, hzn, haz, hzb⟩ := hoverlap
  have hqa_n : qa < n := by
    by_contra hbad
    have hstep := mul_le_mul_of_nonneg_right (show n + 1 ≤ qa by omega) hmesh.le
    nlinarith
  have hn_qb : n < qb := by
    by_contra hbad
    have hstep := mul_le_mul_of_nonneg_right (show qb + 1 ≤ n by omega) hmesh.le
    nlinarith
  intro p hp
  have hcmpA := anchorIntervalRank_compare _ hp hqa1
  have hcmpB := anchorIntervalRank_compare _ hp hqb
  have hap : qa + 1 ≤ p := by omega
  have hpb : p + 1 ≤ qb := by omega
  have hmulA := mul_le_mul_of_nonneg_right hap hmesh.le
  have hmulB := mul_le_mul_of_nonneg_right hpb hmesh.le
  constructor <;> nlinarith

namespace AlignedAnchorClass

variable {d : ℕ} (C : AlignedAnchorClass d)

def zeroIndex : Offset C.count := fun i => ⟨0, (C.count i).property⟩

def indexVector (t : Offset C.count) : Site d := fun i => ((t i).val : ℤ)

def incidenceCuts (D : HalfOpenLatticeBox d) (i : Fin d) : Finset ℤ :=
  carrierEndpointCuts (C.origin i) (C.step i : ℤ) (D.lower i) (D.upper i)

/-- The extra geometric endpoint refinement, beyond the actual mark
profile. It isolates every possible partial one-step intersection. -/
def RefinesIncidence (D : HalfOpenLatticeBox d) : Prop :=
  ∀ t : Offset C.count, anchorIntervalProfile (C.incidenceCuts D) (C.indexVector t) =
    anchorIntervalProfile (C.incidenceCuts D) 0

theorem incidence_rank_eq {D : HalfOpenLatticeBox d} (hrefine : C.RefinesIncidence D)
    (t : Offset C.count) (i : Fin d) :
    anchorIntervalRank (C.incidenceCuts D i) ((t i).val : ℤ) =
      anchorIntervalRank (C.incidenceCuts D i) 0 := by
  exact congrArg Fin.val (congrFun (hrefine t) i)

theorem variable_axis_covered {D : HalfOpenLatticeBox d} (hrefine : C.RefinesIncidence D)
    (i : Fin d) (hcount : 1 < (C.count i : ℕ)) (t₀ : Offset C.count)
    (hoverlap : ∃ z : ℤ, C.copyAnchor t₀ i ≤ z ∧ z < C.copyAnchor t₀ i + (C.fringe i : ℤ) ∧
      D.lower i ≤ z ∧ z < D.upper i) :
    ∀ t : Offset C.count, D.lower i ≤ C.copyAnchor t i ∧
      C.copyAnchor t i + (C.fringe i : ℤ) ≤ D.upper i := by
  have hfull : C.fringe i = C.step i := by
    rcases C.stationary_or_full i with hone | hfull
    · omega
    · exact hfull
  have hmesh : 0 < (C.step i : ℤ) := by exact_mod_cast (C.step i).property
  let n : ℤ := ((t₀ i).val : ℤ)
  let one : Offset C.count := Function.update C.zeroIndex i ⟨1, hcount⟩
  have hnrank := C.incidence_rank_eq hrefine t₀ i
  have h1rank : anchorIntervalRank (C.incidenceCuts D i) 1 =
      anchorIntervalRank (C.incidenceCuts D i) 0 := by
    simpa only [one, Function.update_self] using C.incidence_rank_eq hrefine one i
  have hoverlap' : ∃ z : ℤ, C.origin i + n * (C.step i : ℤ) ≤ z ∧
      z < C.origin i + (n + 1) * (C.step i : ℤ) ∧ D.lower i ≤ z ∧ z < D.upper i := by
    obtain ⟨z, hlo, hhi, hDlo, hDhi⟩ := hoverlap
    change C.origin i + n * (C.step i : ℤ) ≤ z at hlo
    change z < C.origin i + n * (C.step i : ℤ) + (C.fringe i : ℤ) at hhi
    rw [hfull] at hhi
    exact ⟨z, hlo, by nlinarith, hDlo, hDhi⟩
  have huniform : ∀ p : ℤ, anchorIntervalRank (C.incidenceCuts D i) p =
      anchorIntervalRank (C.incidenceCuts D i) n →
      D.lower i ≤ C.origin i + p * (C.step i : ℤ) ∧
        C.origin i + (p + 1) * (C.step i : ℤ) ≤ D.upper i := by
    by_cases hn0 : (t₀ i).val = 0
    · apply full_step_intersection_profile_uniform (C.origin i) (C.step i : ℤ)
        (D.lower i) (D.upper i) hmesh (n := n) (m := 1) (by dsimp [n]; omega)
        (hnrank.trans h1rank.symm) hoverlap'
    · exact full_step_intersection_profile_uniform (C.origin i) (C.step i : ℤ)
        (D.lower i) (D.upper i) hmesh (n := n) (m := 0) (by dsimp [n]; omega) hnrank hoverlap'
  intro t
  have ht := huniform ((t i).val : ℤ) ((C.incidence_rank_eq hrefine t i).trans hnrank.symm)
  change D.lower i ≤ C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) ∧
    C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ) ≤ D.upper i
  rw [hfull]
  constructor <;> nlinarith

theorem base_intersection_positive_of_copy {D : HalfOpenLatticeBox d}
    (hrefine : C.RefinesIncidence D) {t : Offset C.count} {z : Site d}
    (hzC : z ∈ (C.copyBox t).cells) (hzD : z ∈ D.cells) :
    ∀ i, max (C.origin i) (D.lower i) < min (C.origin i + (C.fringe i : ℤ)) (D.upper i) := by
  intro i
  have hziC := hzC i
  have hziD := hzD i
  by_cases hone : (C.count i : ℕ) = 1
  · have hti : (t i).val = 0 := by have ht := (t i).isLt; omega
    change C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) ≤ z i ∧
      z i < C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ) at hziC
    simp only [hti, Nat.cast_zero, zero_mul, add_zero] at hziC
    omega
  · have hcount : 1 < (C.count i : ℕ) := by
      have hp : 0 < (C.count i : ℕ) := (C.count i).property
      omega
    have hcover := C.variable_axis_covered hrefine i hcount t
      ⟨z i, hziC.1, hziC.2, hziD.1, hziD.2⟩ C.zeroIndex
    simp only [copyAnchor, zeroIndex, Nat.cast_zero, zero_mul, add_zero] at hcover
    have hpositive : 0 < (C.fringe i : ℤ) := by exact_mod_cast (C.fringe i).property
    omega

def intersectionOrigin (D : HalfOpenLatticeBox d) : Site d := fun i => max (C.origin i) (D.lower i)

def intersectionUpper (D : HalfOpenLatticeBox d) : Site d :=
  fun i => min (C.origin i + (C.fringe i : ℤ)) (D.upper i)

/-- The common actual fringe, with the original grid step and index block.
Nonemptiness of any slot supplies positive fringe widths. -/
def intersectedClass (D : HalfOpenLatticeBox d) (hrefine : C.RefinesIncidence D)
    {t : Offset C.count} {z : Site d} (hzC : z ∈ (C.copyBox t).cells) (hzD : z ∈ D.cells) :
    AlignedAnchorClass d where
  origin := C.intersectionOrigin D
  step := C.step
  count := C.count
  fringe := fun i => ⟨(C.intersectionUpper D i - C.intersectionOrigin D i).toNat, by
    have hp := C.base_intersection_positive_of_copy hrefine hzC hzD i
    dsimp [intersectionUpper, intersectionOrigin]
    omega⟩
  stationary_or_full i := by
    by_cases hone : (C.count i : ℕ) = 1
    · exact Or.inl hone
    · have hcount : 1 < (C.count i : ℕ) := by
        have hp : 0 < (C.count i : ℕ) := (C.count i).property
        omega
      have hfull : C.fringe i = C.step i := by
        rcases C.stationary_or_full i with hone' | hfull
        · exact False.elim (hone hone')
        · exact hfull
      have hcover := C.variable_axis_covered hrefine i hcount t
        ⟨z i, (hzC i).1, (hzC i).2, (hzD i).1, (hzD i).2⟩ C.zeroIndex
      simp only [copyAnchor, zeroIndex, Nat.cast_zero, zero_mul, add_zero] at hcover
      apply Or.inr
      apply Subtype.ext
      change (min (C.origin i + (C.fringe i : ℤ)) (D.upper i) -
        max (C.origin i) (D.lower i)).toNat = (C.step i : ℕ)
      rw [min_eq_left hcover.2, max_eq_left hcover.1, add_sub_cancel_left, Int.toNat_natCast]
      exact congrArg PNat.val hfull

theorem intersectedClass_endpoints {D : HalfOpenLatticeBox d} (hrefine : C.RefinesIncidence D)
    {t : Offset C.count} {z : Site d} (hzC : z ∈ (C.copyBox t).cells) (hzD : z ∈ D.cells)
    (s : Offset C.count) (i : Fin d) :
    ((C.intersectedClass D hrefine hzC hzD).copyBox s).lower i =
        max ((C.copyBox s).lower i) (D.lower i) ∧
      ((C.intersectedClass D hrefine hzC hzD).copyBox s).upper i =
        min ((C.copyBox s).upper i) (D.upper i) := by
  let E := C.intersectedClass D hrefine hzC hzD
  have hp := C.base_intersection_positive_of_copy hrefine hzC hzD i
  have hwidth : (E.fringe i : ℤ) = C.intersectionUpper D i - C.intersectionOrigin D i := by
    change (((C.intersectionUpper D i - C.intersectionOrigin D i).toNat : ℕ) : ℤ) = _
    exact Int.toNat_of_nonneg (by dsimp [intersectionUpper, intersectionOrigin]; omega)
  change C.intersectionOrigin D i + ((s i).val : ℤ) * (C.step i : ℤ) =
      max (C.origin i + ((s i).val : ℤ) * (C.step i : ℤ)) (D.lower i) ∧
    C.intersectionOrigin D i + ((s i).val : ℤ) * (C.step i : ℤ) + (E.fringe i : ℤ) =
      min (C.origin i + ((s i).val : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ)) (D.upper i)
  rw [hwidth]
  dsimp only [intersectionOrigin, intersectionUpper]
  by_cases hone : (C.count i : ℕ) = 1
  · have hsi : (s i).val = 0 := by have hs := (s i).isLt; omega
    simp only [hsi, Nat.cast_zero, zero_mul, add_zero]
    constructor
    · trivial
    · change max (C.origin i) (D.lower i) +
        (min (C.origin i + (C.fringe i : ℤ)) (D.upper i) - max (C.origin i) (D.lower i)) =
          min (C.origin i + (C.fringe i : ℤ)) (D.upper i)
      omega
  · have hcount : 1 < (C.count i : ℕ) := by
      have hp : 0 < (C.count i : ℕ) := (C.count i).property
      omega
    have hoverlap : ∃ w : ℤ, C.copyAnchor t i ≤ w ∧ w < C.copyAnchor t i + (C.fringe i : ℤ) ∧
        D.lower i ≤ w ∧ w < D.upper i :=
      ⟨z i, (hzC i).1, (hzC i).2, (hzD i).1, (hzD i).2⟩
    have hzero := C.variable_axis_covered hrefine i hcount t hoverlap C.zeroIndex
    have hs := C.variable_axis_covered hrefine i hcount t hoverlap s
    simp only [copyAnchor, zeroIndex, Nat.cast_zero, zero_mul, add_zero] at hzero
    change D.lower i ≤ C.origin i + ((s i).val : ℤ) * (C.step i : ℤ) ∧
      C.origin i + ((s i).val : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ) ≤ D.upper i at hs
    constructor <;> omega

/-- Every actual slot intersection is a translate of the same fringe;
genuinely variable directions remain full grid steps. -/
theorem intersectedClass_copy_cells {D : HalfOpenLatticeBox d} (hrefine : C.RefinesIncidence D)
    {t : Offset C.count} {z : Site d} (hzC : z ∈ (C.copyBox t).cells) (hzD : z ∈ D.cells)
    (s : Offset C.count) :
    ((C.intersectedClass D hrefine hzC hzD).copyBox s).cells = (C.copyBox s).cells ∩ D.cells := by
  ext w
  constructor
  · intro hw
    constructor <;> intro i
    all_goals
      have hi := hw i
      rw [(C.intersectedClass_endpoints hrefine hzC hzD s i).1,
        (C.intersectedClass_endpoints hrefine hzC hzD s i).2] at hi
      constructor <;> omega
  · rintro ⟨hC, hD⟩ i
    have hCi := hC i
    have hDi := hD i
    rw [(C.intersectedClass_endpoints hrefine hzC hzD s i).1,
      (C.intersectedClass_endpoints hrefine hzC hzD s i).2]
    constructor <;> omega

theorem intersectedClass_copy_finset {D : HalfOpenLatticeBox d} (hrefine : C.RefinesIncidence D)
    {t : Offset C.count} {z : Site d} (hzC : z ∈ (C.copyBox t).cells) (hzD : z ∈ D.cells)
    (s : Offset C.count) :
    runGeometryCells ((C.intersectedClass D hrefine hzC hzD).copyBox s) =
      runGeometryCells (C.copyBox s) ∩ runGeometryCells D := by
  ext w
  simp only [Finset.mem_inter, mem_runGeometryCells, C.intersectedClass_copy_cells hrefine hzC hzD s,
    Set.mem_inter_iff]

/-- Direct aggregation of the disjoint actual intersections into their
contiguous grouped rectangle, retaining the exact translated charge. -/
theorem actual_intersections_charge_aggregate {palette : Finset (Box d)}
    {D : HalfOpenLatticeBox d} (hrefine : C.RefinesIncidence D)
    {t : Offset C.count} {z : Site d} (hzC : z ∈ (C.copyBox t).cells) (hzD : z ∈ D.cells) :
    (∑ s : Offset C.count, finiteRegionCharge palette
      (runGeometryCells (C.copyBox s) ∩ runGeometryCells D)) =
      finiteRegionCharge palette
        (runGeometryCells (C.intersectedClass D hrefine hzC hzD).assembledBox) := by
  rw [(C.intersectedClass D hrefine hzC hzD).finiteRegionCharge_eq_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [C.intersectedClass_copy_finset hrefine hzC hzD s]

theorem base_intersection_nonempty_of_copy {D : HalfOpenLatticeBox d}
    (hrefine : C.RefinesIncidence D) {t : Offset C.count} {z : Site d}
    (hzC : z ∈ (C.copyBox t).cells) (hzD : z ∈ D.cells) :
    ∃ w : Site d, w ∈ (C.copyBox C.zeroIndex).cells ∧ w ∈ D.cells := by
  let w : Site d := C.intersectionOrigin D
  refine ⟨w, ?_, ?_⟩
  · intro i
    have hp := C.base_intersection_positive_of_copy hrefine hzC hzD i
    change C.origin i + (0 : ℤ) * (C.step i : ℤ) ≤ max (C.origin i) (D.lower i) ∧
      max (C.origin i) (D.lower i) < C.origin i + (0 : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ)
    constructor <;> omega
  · intro i
    have hp := C.base_intersection_positive_of_copy hrefine hzC hzD i
    change D.lower i ≤ max (C.origin i) (D.lower i) ∧ max (C.origin i) (D.lower i) < D.upper i
    constructor <;> omega

/-- Each real coarse-box slot is empty on the entire class or has the
same positive fringe at every grid position of the class. -/
theorem actual_intersections_empty_or_uniform (D : HalfOpenLatticeBox d)
    (hrefine : C.RefinesIncidence D) :
    (∀ t : Offset C.count, Disjoint (C.copyBox t).cells D.cells) ∨
      ∃ (w : Site d) (hwC : w ∈ (C.copyBox C.zeroIndex).cells) (hwD : w ∈ D.cells),
        ∀ s : Offset C.count,
          ((C.intersectedClass D hrefine hwC hwD).copyBox s).cells = (C.copyBox s).cells ∩ D.cells := by
  classical
  by_cases hnonempty : ∃ (t : Offset C.count) (z : Site d), z ∈ (C.copyBox t).cells ∧ z ∈ D.cells
  · obtain ⟨t, z, hzC, hzD⟩ := hnonempty
    obtain ⟨w, hwC, hwD⟩ := C.base_intersection_nonempty_of_copy hrefine hzC hzD
    exact Or.inr ⟨w, hwC, hwD, fun s => C.intersectedClass_copy_cells hrefine hwC hwD s⟩
  · apply Or.inl
    intro t
    apply Set.disjoint_left.mpr
    intro z hzC hzD
    exact hnonempty ⟨t, z, hzC, hzD⟩

/-- Compression of actual coarse-box intersections, with the fatness bound
supplied by the already-proved macro-carrier intersection theorem. -/
theorem actual_intersections_charge_compress {palette : Finset (Box 4)}
    (C : AlignedAnchorClass 4) (hP : TwoAxisCondition palette)
    {D : HalfOpenLatticeBox 4} (hrefine : C.RefinesIncidence D)
    {t : Offset C.count} {z : Site 4} (hzC : z ∈ (C.copyBox t).cells) (hzD : z ∈ D.cells)
    (M base h0 : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ palette, ∀ i : Fin 4, (R i : ℕ) ∣ M) (hbase : h0 ≤ base)
    (hfat : ∀ i, (h0 : ℤ) ≤ C.intersectionUpper D i - C.intersectionOrigin D i) :
    ∃ r q : Fin 4 → ℕ,
      (∀ i, h0 ≤ r i ∧ r i < base + M + h0 ∧ (q i = 0 ∨ h0 ≤ M * q i)) ∧
      (∑ s : Offset C.count, finiteRegionCharge palette
        (runGeometryCells (C.copyBox s) ∩ runGeometryCells D)) =
        finiteRegionCharge palette (runGeometryCells (runGeometryBox (C.intersectionOrigin D) r)) +
          ∑ i : Fin 4, finiteRegionCharge palette
            (runGeometryCells (runGeometryRod (C.intersectionOrigin D) r (fun j => M * q j) i)) := by
  let E := C.intersectedClass D hrefine hzC hzD
  have hfatNat : ∀ i, h0 ≤ (E.fringe i : ℕ) := by
    intro i
    have hi := hfat i
    change h0 ≤ (C.intersectionUpper D i - C.intersectionOrigin D i).toNat
    omega
  obtain ⟨r, q, hbounds, _, hcharge⟩ :=
    hP.aligned_anchor_class_compression E M base h0 hMpos hM hbase hfatNat
  refine ⟨r, q, hbounds, ?_⟩
  calc
    _ = finiteRegionCharge palette (runGeometryCells E.assembledBox) :=
      C.actual_intersections_charge_aggregate hrefine hzC hzD
    _ = ∑ s : Offset E.count, finiteRegionCharge palette (runGeometryCells (E.copyBox s)) :=
      E.finiteRegionCharge_eq_sum
    _ = _ := hcharge

def chartIncidenceCuts (chart : Finset (HalfOpenLatticeBox d)) (i : Fin d) : Finset ℤ :=
  chart.biUnion (fun D => C.incidenceCuts D i)

def RefinesChartIncidence (chart : Finset (HalfOpenLatticeBox d)) : Prop :=
  ∀ t : Offset C.count, anchorIntervalProfile (C.chartIncidenceCuts chart) (C.indexVector t) =
    anchorIntervalProfile (C.chartIncidenceCuts chart) 0

theorem refinesIncidence_of_chart {chart : Finset (HalfOpenLatticeBox d)}
    (hrefine : C.RefinesChartIncidence chart) {D : HalfOpenLatticeBox d} (hD : D ∈ chart) :
    C.RefinesIncidence D := by
  intro t
  funext i
  apply Fin.ext
  change ((C.incidenceCuts D i).filter (fun q => q ≤ C.indexVector t i)).card =
    ((C.incidenceCuts D i).filter (fun q => q ≤ (0 : Site d) i)).card
  congr 1
  apply Finset.filter_congr
  intro q hq
  exact anchorIntervalProfile_compare (C.chartIncidenceCuts chart) (hrefine t) i
    (Finset.mem_biUnion.mpr ⟨D, hD, hq⟩)

theorem incidenceCuts_card_le (D : HalfOpenLatticeBox d) (i : Fin d) :
    (C.incidenceCuts D i).card ≤ 4 := by
  let a := (D.lower i - C.origin i) / (C.step i : ℤ)
  let b := (D.upper i - C.origin i) / (C.step i : ℤ)
  change ({a, a + 1, b, b + 1} : Finset ℤ).card ≤ 4
  have h₁ := Finset.card_insert_le a ({a + 1, b, b + 1} : Finset ℤ)
  have h₂ := Finset.card_insert_le (a + 1) ({b, b + 1} : Finset ℤ)
  have h₃ := Finset.card_insert_le b ({b + 1} : Finset ℤ)
  simp only [Finset.card_singleton] at h₃
  omega

theorem chartIncidenceCuts_card_le (chart : Finset (HalfOpenLatticeBox d)) (i : Fin d) :
    (C.chartIncidenceCuts chart i).card ≤ chart.card * 4 := by
  apply Finset.card_biUnion_le_card_mul
  intro D _
  exact C.incidenceCuts_card_le D i

/-- The additional geometric refinement costs a uniformly bounded number
of labels for one fixed actual coarse chart. -/
theorem chartIncidenceProfile_card_le (chart : Finset (HalfOpenLatticeBox d)) :
    Fintype.card ((i : Fin d) → Fin ((C.chartIncidenceCuts chart i).card + 1)) ≤
      (4 * chart.card + 1) ^ d := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∏ _i : Fin d, (4 * chart.card + 1) := by
      apply Finset.prod_le_prod
      · intro i _
        exact Nat.zero_le _
      · intro i _
        have hcard := C.chartIncidenceCuts_card_le chart i
        omega
    _ = _ := by simp

/-- The geometric endpoint refinement applies simultaneously to every
coarse-box slot in the real chart. -/
theorem chart_actual_intersections_empty_or_uniform (chart : Finset (HalfOpenLatticeBox d))
    (hrefine : C.RefinesChartIncidence chart) :
    ∀ (D : HalfOpenLatticeBox d) (hD : D ∈ chart),
      let hd := C.refinesIncidence_of_chart hrefine hD
      (∀ t : Offset C.count, Disjoint (C.copyBox t).cells D.cells) ∨
        ∃ (w : Site d) (hwC : w ∈ (C.copyBox C.zeroIndex).cells) (hwD : w ∈ D.cells),
          ∀ s : Offset C.count,
            ((C.intersectedClass D hd hwC hwD).copyBox s).cells = (C.copyBox s).cells ∩ D.cells := by
  intro D hD
  exact C.actual_intersections_empty_or_uniform D (C.refinesIncidence_of_chart hrefine hD)

end AlignedAnchorClass

end ContinuousRectangleTilings
