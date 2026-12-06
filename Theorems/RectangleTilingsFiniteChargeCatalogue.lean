import Theorems.RectangleTilingsIncidenceRouting
import Theorems.RectangleTilingsPositiveFaceCharges

/-!
# Finite charge catalogues for projected carriers

In dimension three, a box charge is determined by the anchor and width
residues. A finite collection of charges gives a single finite catalogue
of face-routing weights.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem exists_pos_common_side_multiple {d : ℕ} (P : Finset (Box d)) :
    ∃ M : ℕ, 0 < M ∧ ∀ R ∈ P, ∀ i : Fin d, (R i : ℕ) ∣ M := by
  refine ⟨∏ R ∈ P, volume R, ?_, ?_⟩
  · apply Finset.prod_pos
    intro R _
    apply Finset.prod_pos
    exact fun i _ => (R i).property
  · intro R hR i
    exact (side_dvd_volume R i).trans (Finset.dvd_prod_of_mem volume hR)

noncomputable def boxChargeCatalogueThree (P : Finset (Box 3)) (M : ℕ) :
    Finset (RectangleChargeRing P) := by
  classical
  let phases := (Fin 3 → Fin M) × (Fin 3 → Fin M)
  exact insert 0 ((Finset.univ : Finset phases).image fun r =>
    boxFactorCharge P (fun i => (r.1 i).val) (fun i => (r.2 i).val))

/-- The charge of every literal three-dimensional box belongs to the
same finite catalogue, including when the box is empty. -/
theorem TwoAxisCondition.latticeBoxCharge_mem_catalogue_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M) (B : HalfOpenLatticeBox 3) :
    finiteRegionCharge P B.finsetCells ∈ boxChargeCatalogueThree P M := by
  classical
  by_cases hordered : ∀ i, B.lower i ≤ B.upper i
  · have hMp : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hMpos
    let lowerPhase (i : Fin 3) : Fin M := ⟨(B.lower i % (M : ℤ)).toNat, by
      have he := Int.toNat_of_nonneg (Int.emod_nonneg (B.lower i) hMp.ne')
      have hk := Int.emod_lt_of_pos (B.lower i) hMp
      rw [← he] at hk
      exact_mod_cast hk⟩
    let length := latticeBoxSideLengths B
    let widthPhase (i : Fin 3) : Fin M := ⟨length i % M, Nat.mod_lt _ hMpos⟩
    have ha (i : Fin 3) : Int.ModEq (M : ℤ) (B.lower i) ((lowerPhase i).val : ℤ) := by
      have hz := Int.toNat_of_nonneg (Int.emod_nonneg (B.lower i) hMp.ne')
      simpa only [lowerPhase, hz] using (Int.mod_modEq (B.lower i) (M : ℤ)).symm
    have hside (i : Fin 3) : Nat.ModEq M (length i) (widthPhase i).val :=
      (Nat.mod_modEq _ _).symm
    have hmod := hP.boxFactorCharge_eq_of_modEq_three M hM B.lower
      (fun i => ((lowerPhase i).val : ℤ)) length (fun i => (widthPhase i).val) ha hside
    have he := finiteRegionCharge_eq_boxFactorCharge P B.lower length
    rw [runGeometryBox_sideLengths_eq B hordered] at he
    change finiteRegionCharge P B.finsetCells = _ at he
    rw [he, hmod]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨(lowerPhase, widthPhase), Finset.mem_univ _, rfl⟩
  · push Not at hordered
    obtain ⟨i, hi⟩ := hordered
    have hempty : B.finsetCells = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have h := (B.mem_finsetCells_iff u).mp hu i
      omega
    rw [hempty]
    simp [finiteRegionCharge, boxChargeCatalogueThree]

/-- Sums of at most `N` entries from a fixed finite alphabet. -/
noncomputable def boundedChargeSumCatalogue {A : Type*} [AddCommMonoid A]
    (W : Finset A) (N : ℕ) : Finset A := by
  classical
  exact (Finset.range (N + 1)).biUnion fun n =>
    (Fintype.piFinset fun _ : Fin n => W).image (fun q => ∑ j, q j)

theorem sum_mem_boundedChargeSumCatalogue {A : Type*} [AddCommMonoid A]
    (W : Finset A) {N n : ℕ} (hn : n ≤ N) (q : Fin n → A) (hq : ∀ j, q j ∈ W) :
    (∑ j, q j) ∈ boundedChargeSumCatalogue W N := by
  classical
  rw [boundedChargeSumCatalogue]
  exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (by omega),
    Finset.mem_image.mpr ⟨q, Fintype.mem_piFinset.mpr hq, rfl⟩⟩

theorem TwoAxisCondition.boxUnion_charge_mem_boundedCatalogue_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    {N n : ℕ} (hn : n ≤ N) (boxes : Fin n → HalfOpenLatticeBox 3)
    (hdis : (Set.univ : Set (Fin n)).PairwiseDisjoint (fun j => (boxes j).finsetCells)) :
    finiteRegionCharge P (Finset.univ.biUnion fun j => (boxes j).finsetCells) ∈
      boundedChargeSumCatalogue (boxChargeCatalogueThree P M) N := by
  classical
  have hs : finiteRegionCharge P (Finset.univ.biUnion fun j => (boxes j).finsetCells) =
      ∑ j, finiteRegionCharge P (boxes j).finsetCells := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion (by simpa using hdis)
  rw [hs]
  exact sum_mem_boundedChargeSumCatalogue _ hn _ fun j =>
    hP.latticeBoxCharge_mem_catalogue_three M hMpos hM (boxes j)

/-- Intersect a lattice box with the coordinate half-spaces of an orthant. -/
def boxOrthantFragment {d : ℕ} (B : HalfOpenLatticeBox d) (σ : Fin d → Bool) :
    HalfOpenLatticeBox d :=
  ⟨fun i => if σ i then max (B.lower i) 0 else B.lower i,
    fun i => if σ i then B.upper i else min (B.upper i) 0⟩

theorem boxOrthantFragment_finsetCells {d : ℕ} (B : HalfOpenLatticeBox d) (σ : Fin d → Bool) :
    (boxOrthantFragment B σ).finsetCells = B.finsetCells.filter (InCoordinateOrthant σ) := by
  ext u
  simp only [Finset.mem_filter, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro hu
    constructor
    · intro i
      have hu' := hu i
      cases hs : σ i <;> simp [boxOrthantFragment, hs] at hu' ⊢ <;> tauto
    · intro i
      have hu' := hu i
      cases hs : σ i <;> simp [boxOrthantFragment, hs] at hu' ⊢ <;> tauto
  · rintro ⟨hu, hs⟩ i
    have hu' := hu i
    have hs' := hs i
    cases hσ : σ i <;> simp [boxOrthantFragment, hσ] at hu' hs' ⊢ <;> tauto

theorem TwoAxisCondition.orthantFragmentCharge_mem_catalogue_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 3) (σ : Fin 3 → Bool) :
    orthantFragmentCharge P B.finsetCells σ ∈ boxChargeCatalogueThree P M := by
  classical
  unfold orthantFragmentCharge
  rw [← boxOrthantFragment_finsetCells]
  exact hP.latticeBoxCharge_mem_catalogue_three M hMpos hM _

/-- Balancing any vector from a fixed finite catalogue uses face weights
from a single finite catalogue fixed before the input vector. -/
theorem orthant_face_routing_finite_catalogue {d : ℕ} {A : Type*} [AddCommGroup A]
    (catalogue : Finset A) :
    ∃ weights : Finset A, ∀ charge : (Fin d → Bool) → A,
      (∀ v, charge v ∈ catalogue) → (∑ v, charge v) = 0 →
      ∃ f : (Fin d → Bool) → (Fin d → Bool) → A,
        (∀ u v, f u v ≠ 0 → OrthantsAdjacent u v) ∧
        (∀ v, (∑ u, f u v) - (∑ u, f v u) = charge v) ∧
        (∀ u v, f u v ∈ weights) := by
  classical
  let V := Fin d → Bool
  let vectors : Finset (V → A) :=
    (Fintype.piFinset fun _ : V => catalogue).filter (fun q => (∑ v, q v) = 0)
  let route (q : V → A) : V → V → A :=
    if h : (∑ v, q v) = 0 then (orthant_face_routing q h).choose else 0
  let weights := vectors.biUnion (fun q => (Finset.univ : Finset (V × V)).image
    (fun e => route q e.1 e.2))
  refine ⟨weights, fun q hq hzero => ?_⟩
  have hmem : q ∈ vectors := Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hq, hzero⟩
  have hroute : route q = (orthant_face_routing q hzero).choose := dif_pos hzero
  obtain ⟨hface, hbal⟩ := (orthant_face_routing q hzero).choose_spec
  refine ⟨route q, hroute.symm ▸ hface, hroute.symm ▸ hbal, ?_⟩
  intro u v
  exact Finset.mem_biUnion.mpr ⟨q, hmem,
    Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩⟩

end ContinuousRectangleTilings

