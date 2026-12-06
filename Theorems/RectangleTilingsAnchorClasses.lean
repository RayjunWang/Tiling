import Theorems.RectangleTilingsRunGeometry

/-!
# Aligned anchor classes with a uniform fringe profile

A rectangular index block of grid positions is grouped geometrically.
On each axis either there is a single position, or the retained fringe
fills one complete grid step. Under exactly this condition the disjoint
union of the copies is one contiguous rectangle. This supplies the
geometric input to the bounded core-and-rods compression.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

structure AlignedAnchorClass (d : ℕ) where
  origin : Site d
  step : Box d
  fringe : Box d
  count : Box d
  stationary_or_full : ∀ i, (count i : ℕ) = 1 ∨ fringe i = step i

namespace AlignedAnchorClass

variable {d : ℕ} (C : AlignedAnchorClass d)

def copyAnchor (t : Offset C.count) : Site d :=
  fun i => C.origin i + ((t i).val : ℤ) * (C.step i : ℤ)

def copyBox (t : Offset C.count) : HalfOpenLatticeBox d :=
  runGeometryBox (C.copyAnchor t) (fun i => (C.fringe i : ℕ))

def assembledBox : HalfOpenLatticeBox d :=
  runGeometryBox C.origin (fun i => (C.fringe i : ℕ) * (C.count i : ℕ))

theorem indexStep_eq_fringe (t : Offset C.count) (i : Fin d) :
    ((t i).val : ℤ) * (C.step i : ℤ) = ((t i).val : ℤ) * (C.fringe i : ℤ) := by
  rcases C.stationary_or_full i with hone | hfull
  · have ht : (t i).val = 0 := by have hi := (t i).isLt; omega
    simp only [ht, Nat.cast_zero, zero_mul]
  · rw [hfull]

theorem copyBox_subset (t : Offset C.count) : (C.copyBox t).cells ⊆ C.assembledBox.cells := by
  intro u hu i
  have hi := hu i
  change C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) ≤ u i ∧
    u i < C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ) at hi
  rw [C.indexStep_eq_fringe t i] at hi
  have ht : ((t i).val : ℤ) + 1 ≤ (C.count i : ℤ) := by exact_mod_cast (t i).isLt
  have ht0 : 0 ≤ ((t i).val : ℤ) := Nat.cast_nonneg _
  have hw0 : 0 ≤ (C.fringe i : ℤ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_right ht hw0
  change C.origin i ≤ u i ∧ u i < C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ)
  rw [Nat.cast_mul]
  constructor <;> nlinarith

theorem exists_copyBox {u : Site d} (hu : u ∈ C.assembledBox.cells) :
    ∃ t : Offset C.count, u ∈ (C.copyBox t).cells := by
  have hnonneg : ∀ i, 0 ≤ u i - C.origin i := by
    intro i
    exact sub_nonneg.mpr (hu i).1
  have hnat : ∀ i, (u i - C.origin i).toNat < (C.count i : ℕ) * (C.fringe i : ℕ) := by
    intro i
    apply (Int.toNat_lt (hnonneg i)).mpr
    have hi := (hu i).2
    change u i < C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ) at hi
    rw [Nat.cast_mul] at hi ⊢
    nlinarith
  let t : Offset C.count := fun i =>
    ⟨(u i - C.origin i).toNat / (C.fringe i : ℕ),
      (Nat.div_lt_iff_lt_mul (C.fringe i).property).mpr (hnat i)⟩
  refine ⟨t, ?_⟩
  intro i
  have he := congrArg (fun n : ℕ => (n : ℤ))
    (Nat.mod_add_div (u i - C.origin i).toNat (C.fringe i : ℕ))
  simp only [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (hnonneg i)] at he
  have hrem0 : 0 ≤ (((u i - C.origin i).toNat % (C.fringe i : ℕ) : ℕ) : ℤ) := Nat.cast_nonneg _
  have hrem : (((u i - C.origin i).toNat % (C.fringe i : ℕ) : ℕ) : ℤ) < (C.fringe i : ℤ) := by
    exact_mod_cast Nat.mod_lt (u i - C.origin i).toNat (C.fringe i).property
  change C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) ≤ u i ∧
    u i < C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ)
  rw [C.indexStep_eq_fringe t i]
  change C.origin i + (((u i - C.origin i).toNat / (C.fringe i : ℕ) : ℕ) : ℤ) *
      (C.fringe i : ℤ) ≤ u i ∧
    u i < C.origin i + (((u i - C.origin i).toNat / (C.fringe i : ℕ) : ℕ) : ℤ) *
      (C.fringe i : ℤ) + (C.fringe i : ℤ)
  constructor <;> nlinarith

theorem copyBox_unique {u : Site d} {t s : Offset C.count}
    (ht : u ∈ (C.copyBox t).cells) (hs : u ∈ (C.copyBox s).cells) : t = s := by
  funext i
  apply Fin.ext
  by_contra hne
  have ht' := ht i
  have hs' := hs i
  change C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) ≤ u i ∧
    u i < C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ) at ht'
  change C.origin i + ((s i).val : ℤ) * (C.step i : ℤ) ≤ u i ∧
    u i < C.origin i + ((s i).val : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ) at hs'
  rw [C.indexStep_eq_fringe t i] at ht'
  rw [C.indexStep_eq_fringe s i] at hs'
  have hw0 : 0 ≤ (C.fringe i : ℤ) := Nat.cast_nonneg _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : ((t i).val : ℤ) + 1 ≤ ((s i).val : ℤ) := by exact_mod_cast hlt
    have hm := mul_le_mul_of_nonneg_right hstep hw0
    nlinarith
  · have hstep : ((s i).val : ℤ) + 1 ≤ ((t i).val : ℤ) := by exact_mod_cast hgt
    have hm := mul_le_mul_of_nonneg_right hstep hw0
    nlinarith

/-- All copies in one aligned class form one literal contiguous rectangle. -/
theorem partition (u : Site d) : u ∈ C.assembledBox.cells ↔
    ∃! t : Offset C.count, u ∈ (C.copyBox t).cells := by
  constructor
  · intro hu
    obtain ⟨t, ht⟩ := C.exists_copyBox hu
    exact ⟨t, ht, fun s hs => C.copyBox_unique hs ht⟩
  · rintro ⟨t, ht, _⟩
    exact C.copyBox_subset t ht

theorem cells_partition :
    Finset.univ.biUnion (fun t : Offset C.count => runGeometryCells (C.copyBox t)) =
      runGeometryCells C.assembledBox := by
  classical
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_runGeometryCells]
  exact ⟨fun ⟨t, ht⟩ => C.copyBox_subset t ht, C.exists_copyBox⟩

theorem cells_pairwiseDisjoint :
    (Set.univ : Set (Offset C.count)).PairwiseDisjoint
      (fun t => runGeometryCells (C.copyBox t)) := by
  intro t _ s _ hne
  apply Finset.disjoint_left.mpr
  intro u ht hs
  exact hne (C.copyBox_unique ((mem_runGeometryCells _ _).mp ht) ((mem_runGeometryCells _ _).mp hs))

theorem finiteRegionCharge_eq_sum {palette : Finset (Box d)} :
    finiteRegionCharge palette (runGeometryCells C.assembledBox) =
      ∑ t : Offset C.count, finiteRegionCharge palette (runGeometryCells (C.copyBox t)) := by
  rw [← C.cells_partition]
  unfold finiteRegionCharge
  exact Finset.sum_biUnion (by simpa only [Finset.coe_univ] using C.cells_pairwiseDisjoint)

theorem assembled_width_lower (i : Fin d) :
    (C.fringe i : ℤ) ≤ C.assembledBox.upper i - C.assembledBox.lower i := by
  have hcount : 1 ≤ (C.count i : ℤ) := by exact_mod_cast (C.count i).property
  have hw0 : 0 ≤ (C.fringe i : ℤ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hcount hw0
  change (C.fringe i : ℤ) ≤ (C.origin i +
    (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ)) - C.origin i
  rw [Nat.cast_mul]
  nlinarith

end AlignedAnchorClass

/-- The grouped actual geometric class admits the bounded core-and-rods
compression, while retaining the exact original anchor. -/
theorem TwoAxisCondition.aligned_anchor_class_compression {palette : Finset (Box 4)}
    (hP : TwoAxisCondition palette) (C : AlignedAnchorClass 4) (M base h0 : ℕ)
    (hMpos : 0 < M) (hM : ∀ R ∈ palette, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (hbase : h0 ≤ base) (hfat : ∀ i, h0 ≤ (C.fringe i : ℕ)) :
    ∃ r q : Fin 4 → ℕ,
      (∀ i, h0 ≤ r i ∧ r i < base + M + h0 ∧ (q i = 0 ∨ h0 ≤ M * q i)) ∧
      C.assembledBox = runGeometryBox C.origin (fun i => r i + M * q i) ∧
      (∑ t : Offset C.count, finiteRegionCharge palette (runGeometryCells (C.copyBox t))) =
        finiteRegionCharge palette (runGeometryCells (runGeometryBox C.origin r)) +
          ∑ i : Fin 4, finiteRegionCharge palette
            (runGeometryCells (runGeometryRod C.origin r (fun j => M * q j) i)) := by
  have hwide : ∀ i, (h0 : ℤ) ≤ C.assembledBox.upper i - C.assembledBox.lower i := by
    intro i
    have hfat' : (h0 : ℤ) ≤ (C.fringe i : ℤ) := by exact_mod_cast hfat i
    exact hfat'.trans (C.assembled_width_lower i)
  obtain ⟨r, q, hbounds, hbox, hcharge⟩ :=
    hP.exists_bounded_run_geometry M base h0 hMpos hM hbase C.assembledBox hwide
  refine ⟨r, q, hbounds, hbox, ?_⟩
  rw [← C.finiteRegionCharge_eq_sum]
  exact hcharge

def anchorIntervalRank (cuts : Finset ℤ) (n : ℤ) : ℕ :=
  (cuts.filter (fun a => a ≤ n)).card

theorem anchorIntervalRank_le (cuts : Finset ℤ) (n : ℤ) :
    anchorIntervalRank cuts n ≤ cuts.card := Finset.card_filter_le _ _

theorem anchorIntervalRank_mono (cuts : Finset ℤ) : Monotone (anchorIntervalRank cuts) := by
  intro n m hnm
  apply Finset.card_le_card
  intro a ha
  obtain ⟨ha, han⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨ha, han.trans hnm⟩

def anchorIntervalProfile {d : ℕ} (cuts : Fin d → Finset ℤ) (u : Site d) :
    (i : Fin d) → Fin ((cuts i).card + 1) :=
  fun i => ⟨anchorIntervalRank (cuts i) (u i), Nat.lt_succ_of_le (anchorIntervalRank_le _ _)⟩

/-- Each endpoint-interval profile has a rectangular index fiber. -/
theorem anchorIntervalProfile_rectangular {d : ℕ} (cuts : Fin d → Finset ℤ)
    {u v w : Site d} (heq : anchorIntervalProfile cuts u = anchorIntervalProfile cuts v)
    (hw : ∀ i, min (u i) (v i) ≤ w i ∧ w i ≤ max (u i) (v i)) :
    anchorIntervalProfile cuts w = anchorIntervalProfile cuts u := by
  funext i
  apply Fin.ext
  have hi := congrArg Fin.val (congrFun heq i)
  change anchorIntervalRank (cuts i) (u i) = anchorIntervalRank (cuts i) (v i) at hi
  change anchorIntervalRank (cuts i) (w i) = anchorIntervalRank (cuts i) (u i)
  have hwi := hw i
  by_cases huv : u i ≤ v i
  · have huw : u i ≤ w i := by simpa only [min_eq_left huv] using hwi.1
    have hwv : w i ≤ v i := by simpa only [max_eq_right huv] using hwi.2
    have h₁ := anchorIntervalRank_mono (cuts i) huw
    have h₂ := anchorIntervalRank_mono (cuts i) hwv
    omega
  · have hvu : v i ≤ u i := by omega
    have hvw : v i ≤ w i := by simpa only [min_eq_right hvu] using hwi.1
    have hwu : w i ≤ u i := by simpa only [max_eq_left hvu] using hwi.2
    have h₁ := anchorIntervalRank_mono (cuts i) hvw
    have h₂ := anchorIntervalRank_mono (cuts i) hwu
    omega

/-- Physical endpoints from an actual finite interacting cover have a
cardinality bound independent of all coarse-box side lengths. -/
theorem interactingBoxLevels_card_le {d : ℕ} {ι : Type*} (cover : Finset ι)
    (boxes : ι → HalfOpenLatticeBox d) (owner : ι) (i : Fin d) :
    (interactingBoxLevels cover boxes owner i).card ≤ 2 * cover.card + 2 := by
  classical
  let nearby := cover.filter (fun j => ((boxes owner).cells ∩ (boxes j).cells).Nonempty)
  let levels := nearby.biUnion (fun j => {(boxes j).lower i, (boxes j).upper i})
  have hnear : nearby.card ≤ cover.card := Finset.card_filter_le _ _
  have hlevels : levels.card ≤ nearby.card * 2 := by
    apply Finset.card_biUnion_le_card_mul
    intro j _
    exact (Finset.card_insert_le _ _).trans (by simp)
  have h₁ := Finset.card_insert_le ((boxes owner).upper i) levels
  have h₂ := Finset.card_insert_le ((boxes owner).lower i)
    (insert ((boxes owner).upper i) levels)
  change (insert ((boxes owner).lower i) (insert ((boxes owner).upper i) levels)).card ≤ _
  omega

/-- Index cuts induced by both ends of a fixed fringe interval and the
actual nearby coarse face levels. Consecutive cuts also isolate an exact
integer endpoint when it lies on the grid. -/
def faceAnchorIndexCuts {d : ℕ} {ι : Type*} (cover : Finset ι)
    (boxes : ι → HalfOpenLatticeBox d) (owner : ι) (origin : Site d)
    (step fringe : Box d) (i : Fin d) : Finset ℤ :=
  (interactingBoxLevels cover boxes owner i).biUnion (fun a =>
    { (a - origin i) / (step i : ℤ), (a - origin i) / (step i : ℤ) + 1,
      (a - origin i - (fringe i : ℤ)) / (step i : ℤ),
      (a - origin i - (fringe i : ℤ)) / (step i : ℤ) + 1 })

theorem faceAnchorIndexCuts_card_le {d : ℕ} {ι : Type*} (cover : Finset ι)
    (boxes : ι → HalfOpenLatticeBox d) (owner : ι) (origin : Site d)
    (step fringe : Box d) (i : Fin d) :
    (faceAnchorIndexCuts cover boxes owner origin step fringe i).card ≤ 8 * cover.card + 8 := by
  classical
  have hcuts : (faceAnchorIndexCuts cover boxes owner origin step fringe i).card ≤
      (interactingBoxLevels cover boxes owner i).card * 4 := by
    apply Finset.card_biUnion_le_card_mul
    intro a _
    exact (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans ((Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) 1))) 1))
  have hlevels := interactingBoxLevels_card_le cover boxes owner i
  omega

/-- The endpoint-interval classification has uniformly finitely many
possible labels, using actual finite-cover data. Uniform fringe/incidence
profiles are a further hypothesis of `AlignedAnchorClass`, not inferred
merely from this count. -/
theorem faceAnchorIntervalProfile_card_le {d : ℕ} {ι : Type*} (cover : Finset ι)
    (boxes : ι → HalfOpenLatticeBox d) (owner : ι) (origin : Site d) (step fringe : Box d) :
    Fintype.card ((i : Fin d) → Fin
      ((faceAnchorIndexCuts cover boxes owner origin step fringe i).card + 1)) ≤
      (8 * cover.card + 9) ^ d := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∏ _i : Fin d, (8 * cover.card + 9) := by
      apply Finset.prod_le_prod
      · intro i _
        exact Nat.zero_le _
      · intro i _
        have hi := faceAnchorIndexCuts_card_le cover boxes owner origin step fringe i
        omega
    _ = _ := by simp

end ContinuousRectangleTilings
