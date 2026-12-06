import Theorems.RectangleTilingsMultiplesTiling

/-!
# Exact phase-annulus inversion of fragment charges

The outer phase box has M-divisible half-lengths, so every orthant piece
has an explicit original-tile grid tiling. Its annulus therefore has exactly
the negative of the inner region's complete fragment vector. Positive
annulus tilings also inherit the geometric reduction in the number of cuts.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- The orthant convention assigns points on a cut plane to its positive side. -/
def InCoordinateOrthant {d : ℕ} (σ : Fin d → Bool) (u : Site d) : Prop :=
  ∀ i, if σ i then 0 ≤ u i else u i < 0

instance {d : ℕ} (σ : Fin d → Bool) : DecidablePred (InCoordinateOrthant σ) :=
  fun u => inferInstanceAs (Decidable (∀ i : Fin d, if σ i then 0 ≤ u i else u i < 0))

/-- All exact orthant fragment charges, including fragments of arbitrary finite regions. -/
def orthantFragmentCharge {d : ℕ} (P : Finset (Box d)) (region : Finset (Site d))
    (σ : Fin d → Bool) : RectangleChargeRing P := by
  classical
  exact finiteRegionCharge P (region.filter (InCoordinateOrthant σ))

/-- A box whose negative and positive half-lengths are M-multiples. -/
def phaseOuterBox {d : ℕ} (M : ℕ) (negative positive : Fin d → ℕ) : HalfOpenLatticeBox d :=
  ⟨fun i => -((M * negative i : ℕ) : ℤ), fun i => ((M * positive i : ℕ) : ℤ)⟩

def phaseOrthantBox {d : ℕ} (M : ℕ) (negative positive : Fin d → ℕ)
    (σ : Fin d → Bool) : HalfOpenLatticeBox d :=
  ⟨fun i => if σ i then 0 else -((M * negative i : ℕ) : ℤ),
    fun i => if σ i then ((M * positive i : ℕ) : ℤ) else 0⟩

theorem phaseOrthantBox_finsetCells {d : ℕ} (M : ℕ) (negative positive : Fin d → ℕ)
    (σ : Fin d → Bool) :
    (phaseOrthantBox M negative positive σ).finsetCells =
      (phaseOuterBox M negative positive).finsetCells.filter (InCoordinateOrthant σ) := by
  classical
  ext u
  simp only [Finset.mem_filter, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro hu
    constructor
    · intro i
      have h := hu i
      have hn := Int.natCast_nonneg (M * negative i)
      have hp := Int.natCast_nonneg (M * positive i)
      cases hσ : σ i <;> simp only [phaseOrthantBox, phaseOuterBox, hσ, Bool.false_eq_true,
        if_false, if_true] at h ⊢ <;> omega
    · intro i
      have h := hu i
      cases hσ : σ i with
      | false =>
        simp only [phaseOrthantBox, hσ, Bool.false_eq_true, if_false] at h
        simpa only [hσ, Bool.false_eq_true, if_false] using h.2
      | true =>
        simp only [phaseOrthantBox, hσ, if_true] at h
        simpa only [hσ, if_true] using h.1
  · rintro ⟨hu, horth⟩ i
    have h := hu i
    have ho := horth i
    cases hσ : σ i <;> simp only [phaseOrthantBox, phaseOuterBox, hσ,
      Bool.false_eq_true, if_false, if_true] at h ho ⊢ <;> omega

/-- Every orthant portion of a phase box has a positive tiling by any
single palette tile whose sides divide M. -/
theorem exists_phaseOrthantGridTiling {d : ℕ} {P : Finset (Box d)} (R : ↥P)
    (M : ℕ) (hM : ∀ i, (R.val i : ℕ) ∣ M) (negative positive : Fin d → ℕ)
    (σ : Fin d → Bool) :
    ∃ T : Finset (AnchoredBox P), (∀ C ∈ T, C.tile = R) ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
      T.biUnion AnchoredBox.finsetCells = (phaseOrthantBox M negative positive σ).finsetCells := by
  apply exists_multipleGridTiling
  · intro i
    have hn := Int.natCast_nonneg (M * negative i)
    have hp := Int.natCast_nonneg (M * positive i)
    cases hσ : σ i <;> simp only [phaseOrthantBox, hσ, Bool.false_eq_true, if_false, if_true] <;> omega
  · intro i
    have hn : (R.val i : ℤ) ∣ ((M * negative i : ℕ) : ℤ) := by
      exact_mod_cast dvd_mul_of_dvd_left (hM i) (negative i)
    have hp : (R.val i : ℤ) ∣ ((M * positive i : ℕ) : ℤ) := by
      exact_mod_cast dvd_mul_of_dvd_left (hM i) (positive i)
    cases hσ : σ i with
    | false => simpa only [phaseOrthantBox, hσ, Bool.false_eq_true, if_false, zero_sub, neg_neg] using hn
    | true => simpa only [phaseOrthantBox, hσ, if_true, sub_zero] using hp

theorem phaseOuterBox_fragmentCharge_eq_zero {d : ℕ} {P : Finset (Box d)} (R : ↥P)
    (M : ℕ) (hM : ∀ i, (R.val i : ℕ) ∣ M) (negative positive : Fin d → ℕ)
    (σ : Fin d → Bool) :
    orthantFragmentCharge P (phaseOuterBox M negative positive).finsetCells σ = 0 := by
  classical
  obtain ⟨T, _, hdisj, hcover⟩ := exists_phaseOrthantGridTiling R M hM negative positive σ
  unfold orthantFragmentCharge
  rw [← phaseOrthantBox_finsetCells, ← hcover]
  exact finiteRegionCharge_tile_union T hdisj

theorem finiteRegionCharge_sdiff_of_subset {d : ℕ} (P : Finset (Box d))
    (A B : Finset (Site d)) (hBA : B ⊆ A) :
    finiteRegionCharge P (A \ B) = finiteRegionCharge P A - finiteRegionCharge P B := by
  have hdisj : Disjoint (A \ B) B := Finset.disjoint_left.mpr
    (fun u hu huB => (Finset.mem_sdiff.mp hu).2 huB)
  have h := finiteRegionCharge_union P (A \ B) B hdisj
  rw [Finset.sdiff_union_of_subset hBA] at h
  exact eq_sub_iff_add_eq.mpr h.symm

/-- The exact complete incidence-vector inverse furnished by the phase annulus. -/
theorem phase_annulus_fragment_inverse {d : ℕ} {P : Finset (Box d)} (R : ↥P)
    (M : ℕ) (hM : ∀ i, (R.val i : ℕ) ∣ M) (negative positive : Fin d → ℕ)
    (inner : Finset (Site d)) (hinner : inner ⊆ (phaseOuterBox M negative positive).finsetCells) :
    orthantFragmentCharge P ((phaseOuterBox M negative positive).finsetCells \ inner) =
      -orthantFragmentCharge P inner := by
  classical
  funext σ
  have hfilter :
      ((phaseOuterBox M negative positive).finsetCells \ inner).filter (InCoordinateOrthant σ) =
        (phaseOuterBox M negative positive).finsetCells.filter (InCoordinateOrthant σ) \
          inner.filter (InCoordinateOrthant σ) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hsub : inner.filter (InCoordinateOrthant σ) ⊆
      (phaseOuterBox M negative positive).finsetCells.filter (InCoordinateOrthant σ) := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨hinner (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  change finiteRegionCharge P (((phaseOuterBox M negative positive).finsetCells \ inner).filter
    (InCoordinateOrthant σ)) = -finiteRegionCharge P (inner.filter (InCoordinateOrthant σ))
  rw [hfilter, finiteRegionCharge_sdiff_of_subset P _ _ hsub]
  have hzero := phaseOuterBox_fragmentCharge_eq_zero R M hM negative positive σ
  change finiteRegionCharge P ((phaseOuterBox M negative positive).finsetCells.filter
    (InCoordinateOrthant σ)) = 0 at hzero
  rw [hzero, zero_sub]

theorem orthantFragmentCharge_biUnion {d : ℕ} {ι : Type*} [DecidableEq ι]
    (P : Finset (Box d)) (T : Finset ι) (cells : ι → Finset (Site d))
    (hdisj : (T : Set ι).PairwiseDisjoint cells) (σ : Fin d → Bool) :
    orthantFragmentCharge P (T.biUnion cells) σ =
      ∑ t ∈ T, orthantFragmentCharge P (cells t) σ := by
  classical
  have hfilter : (T.biUnion cells).filter (InCoordinateOrthant σ) =
      T.biUnion (fun t => (cells t).filter (InCoordinateOrthant σ)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    aesop
  have hfiltered : (T : Set ι).PairwiseDisjoint
      (fun t => (cells t).filter (InCoordinateOrthant σ)) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro u hui huj
    exact Finset.disjoint_left.mp (hdisj hi hj hij)
      (Finset.mem_filter.mp hui).1 (Finset.mem_filter.mp huj).1
  unfold orthantFragmentCharge
  rw [hfilter]
  unfold finiteRegionCharge
  exact Finset.sum_biUnion hfiltered

/-- Any positive finite tiling of this annulus realizes the exact negative
fragment vector, with coefficient one on every translated original tile. -/
theorem phase_annulus_positive_fragment_inverse {d : ℕ} {P : Finset (Box d)} (R : ↥P)
    (M : ℕ) (hM : ∀ i, (R.val i : ℕ) ∣ M) (negative positive : Fin d → ℕ)
    (inner : Finset (Site d)) (hinner : inner ⊆ (phaseOuterBox M negative positive).finsetCells)
    (T : Finset (AnchoredBox P))
    (hdisj : (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells)
    (hcover : T.biUnion AnchoredBox.finsetCells =
      (phaseOuterBox M negative positive).finsetCells \ inner) :
    (fun σ => ∑ t ∈ T, orthantFragmentCharge P t.finsetCells σ) = -orthantFragmentCharge P inner := by
  classical
  funext σ
  rw [← orthantFragmentCharge_biUnion P T AnchoredBox.finsetCells hdisj σ, hcover]
  exact congrFun (phase_annulus_fragment_inverse R M hM negative positive inner hinner) σ

/-- Keeping the unused intervals unchanged puts the entire retained-cut
common line inside the inner box. -/
theorem cut_line_mem_inner {d : ℕ} (outer inner : HalfOpenLatticeBox d) (cuts : Finset (Fin d))
    (hcut : ∀ i ∈ cuts, inner.lower i ≤ 0 ∧ 0 < inner.upper i)
    (hsame : ∀ i ∉ cuts, outer.lower i = inner.lower i ∧ outer.upper i = inner.upper i)
    (u : Site d) (hu : u ∈ outer.cells) (hzero : ∀ i ∈ cuts, u i = 0) : u ∈ inner.cells := by
  intro i
  by_cases hi : i ∈ cuts
  · rw [hzero i hi]
    exact hcut i hi
  · rw [← (hsame i hi).1, ← (hsame i hi).2]
    exact hu i

/-- No nonempty rectangular piece of an annulus can cross every retained
cut when their common line already lies inside the removed region. -/
theorem annular_box_not_cross_all_cuts {d : ℕ} (outer inner B : HalfOpenLatticeBox d)
    (cuts : Finset (Fin d))
    (hline : ∀ u ∈ outer.cells, (∀ i ∈ cuts, u i = 0) → u ∈ inner.cells)
    (hB : B.cells.Nonempty) (hsub : B.cells ⊆ outer.cells \ inner.cells) :
    ¬ ∀ i ∈ cuts, B.lower i ≤ 0 ∧ 0 < B.upper i := by
  classical
  intro hcross
  obtain ⟨u, hu⟩ := hB
  let v : Site d := fun i => if i ∈ cuts then 0 else u i
  have hv : v ∈ B.cells := by
    intro i
    by_cases hi : i ∈ cuts
    · simpa only [v, if_pos hi] using hcross i hi
    · simpa only [v, if_neg hi] using hu i
  have hout := hsub hv
  apply hout.2
  exact hline v hout.1 (fun i hi => by simp only [v, if_pos hi])

/-- The half-open bounds of a literal translated palette tile. -/
def AnchoredBox.latticeBounds {d : ℕ} {P : Finset (Box d)} (B : AnchoredBox P) :
    HalfOpenLatticeBox d :=
  ⟨B.anchor, fun i => B.anchor i + ((B.tile.val i : ℕ) : ℤ)⟩

theorem AnchoredBox.latticeBounds_cells {d : ℕ} {P : Finset (Box d)} (B : AnchoredBox P) :
    B.latticeBounds.cells = B.cells := by
  ext u
  exact (B.mem_cells_iff_bounds u).symm

/-- Every original tile in an annulus misses at least one selected cut. -/
theorem annular_tile_not_cross_all_cuts {d : ℕ} {P : Finset (Box d)}
    (outer inner : HalfOpenLatticeBox d) (cuts : Finset (Fin d))
    (hcut : ∀ i ∈ cuts, inner.lower i ≤ 0 ∧ 0 < inner.upper i)
    (hsame : ∀ i ∉ cuts, outer.lower i = inner.lower i ∧ outer.upper i = inner.upper i)
    (B : AnchoredBox P) (hsub : B.finsetCells ⊆ outer.finsetCells \ inner.finsetCells) :
    ¬ ∀ i ∈ cuts, B.anchor i ≤ 0 ∧ 0 < B.anchor i + ((B.tile.val i : ℕ) : ℤ) := by
  apply annular_box_not_cross_all_cuts outer inner B.latticeBounds cuts
    (cut_line_mem_inner outer inner cuts hcut hsame)
  · refine ⟨B.anchor, ?_⟩
    intro i
    have hpos : (0 : ℤ) < (B.tile.val i : ℕ) := by exact_mod_cast (B.tile.val i).property
    change B.anchor i ≤ B.anchor i ∧ B.anchor i < B.anchor i + ((B.tile.val i : ℕ) : ℤ)
    omega
  · intro u hu
    have huB : u ∈ B.finsetCells := B.mem_finsetCells_iff u |>.mpr (by
      rwa [B.latticeBounds_cells] at hu)
    have hout := Finset.mem_sdiff.mp (hsub huB)
    exact ⟨(outer.mem_finsetCells_iff u).mp hout.1,
      fun huin => hout.2 ((inner.mem_finsetCells_iff u).mpr huin)⟩

end ContinuousRectangleTilings
