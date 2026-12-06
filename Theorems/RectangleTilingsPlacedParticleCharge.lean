import Theorems.RectangleTilingsParticlePresentation

/-!
# Charges of literal particle columns

At a period-aligned stage bottom, a physical square of side congruent to
one has exactly the charge of its primitive canonical column. This
identifies disjoint geometric prefix columns with the positive inventory.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle

theorem modEq_phase (M : ℕ+) (z : ℤ) : z ≡ ((phase M z).val : ℤ) [ZMOD (M : ℕ)] := by
  change z % (M : ℕ) = ((phase M z).val : ℤ) % (M : ℕ)
  rw [phase_coe, Int.emod_emod]

def particleSides (side height : ℕ) : Fin 3 → ℕ :=
  Fin.cons (α := fun _ : Fin 3 => ℕ) height (fun _ => side)

def PlacedParticle.prefix (a : ℕ) (start : ℤ) (p : Site 2) (height : ℕ) : HalfOpenLatticeBox 3 :=
  runGeometryBox (anchorAtHeight p start) (particleSides a height)

theorem particlePrefix_eq_tailPrismBox (a : ℕ) (start : ℤ) (p : Site 2) (height : ℕ) :
    PlacedParticle.prefix a start p height = tailPrismBox start height (runGeometryBox p fun _ => a) := by
  apply HalfOpenLatticeBox.ext <;> funext i <;>
    refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [PlacedParticle.prefix, tailPrismBox, particleSides, runGeometryBox]

private theorem primitive_columnCells (p : Site 2) (n : ℕ) :
    (PlacedParticle.prefix 1 0 p n).finsetCells =
      (Finset.range n).image (fun k : ℕ => anchorAtHeight p (k : ℤ)) := by
  rw [particlePrefix_eq_tailPrismBox, ← tailPrismCells_box]
  ext u
  rw [mem_tailPrismCells, Finset.mem_image]
  have hunit : (fun j => u j.succ) ∈ (runGeometryBox p fun _ => 1).finsetCells ↔ tailAnchor u = p := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    constructor
    · intro h
      funext j
      have hj := h j
      change p j ≤ u j.succ ∧ u j.succ < p j + 1 at hj
      change u j.succ = p j
      omega
    · intro h j
      have h' : u j.succ = p j := congrFun h j
      change p j ≤ u j.succ ∧ u j.succ < p j + 1
      omega
  rw [hunit, zero_add]
  constructor
  · rintro ⟨hlo, hupper, hp⟩
    have hnat := Int.toNat_of_nonneg hlo
    refine ⟨(u 0).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    rw [hnat, ← hp, anchorAtHeight_tailAnchor]
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Int.natCast_nonneg k, Int.ofNat_lt.mpr (Finset.mem_range.mp hk), rfl⟩

theorem charge_primitive_column (P : Finset (Box 3)) (M : ℕ+) (t : TypeAtPeriod M) :
    finiteRegionCharge P
      (PlacedParticle.prefix 1 0 (fun i => ((t i.succ).val : ℤ)) (t 0).val).finsetCells =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (columnPolynomial M t) := by
  rw [primitive_columnCells]
  unfold finiteRegionCharge columnPolynomial
  rw [map_sum, Finset.sum_image]
  intro a _ b _ he
  have h : (a : ℤ) = (b : ℤ) := congrFun he 0
  exact Int.ofNat_inj.mp h

/-- The actual prefix in a periodic-height stage has the precise canonical
particle charge, while the region retains its physical sides and endpoints. -/
theorem placed_prefix_charge {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ))
    (a : ℕ) (ha : Nat.ModEq (M : ℕ) a 1) (start : ℤ) (hstart : start ≡ 0 [ZMOD (M : ℕ)])
    (p : Site 2) (height : ℕ) :
    finiteRegionCharge P (PlacedParticle.prefix a start p height).finsetCells =
      Ideal.Quotient.mk (rectangleChargeIdeal P)
        (columnPolynomial M (atom M (anchorAtHeight p (height : ℤ)))) := by
  let t := atom M (anchorAtHeight p (height : ℤ))
  rw [← charge_primitive_column P M t]
  apply hP.finiteRegionCharge_eq_of_box_modEq_three (M : ℕ) hM
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hstart
    · exact modEq_phase M (p j)
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · apply Int.natCast_modEq_iff.mp
      exact modEq_phase M (height : ℤ)
    · exact ha

structure PlacedParticle where
  anchor : Site 2
  height : ℕ

def PlacedParticle.kind (M : ℕ+) (p : PlacedParticle) : TypeAtPeriod M :=
  atom M (anchorAtHeight p.anchor (p.height : ℤ))

def placedInventory {ι : Type*} (M : ℕ+) (indices : Finset ι) (placed : ι → PlacedParticle) :
    Inventory M :=
  indices.val.map (fun i => (placed i).kind M)

def placedPrefixRegion {ι : Type*} (a : ℕ) (start : ℤ)
    (indices : Finset ι) (placed : ι → PlacedParticle) : Finset (Site 3) :=
  indices.biUnion fun i => (PlacedParticle.prefix a start (placed i).anchor (placed i).height).finsetCells

/-- Disjoint literal prefixes have exactly the sum of the charges of
their associated positive inventory, with multiplicities retained. -/
theorem placed_inventory_charge {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) {ι : Type*}
    (a : ℕ) (ha : Nat.ModEq (M : ℕ) a 1) (start : ℤ) (hstart : start ≡ 0 [ZMOD (M : ℕ)])
    (indices : Finset ι) (placed : ι → PlacedParticle)
    (hdisj : (indices : Set ι).PairwiseDisjoint
      (fun i => (PlacedParticle.prefix a start (placed i).anchor (placed i).height).finsetCells)) :
    finiteRegionCharge P (placedPrefixRegion a start indices placed) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (placedInventory M indices placed)) := by
  have h : finiteRegionCharge P (placedPrefixRegion a start indices placed) =
      ∑ i ∈ indices,
        finiteRegionCharge P (PlacedParticle.prefix a start (placed i).anchor (placed i).height).finsetCells := by
    unfold placedPrefixRegion finiteRegionCharge
    exact Finset.sum_biUnion hdisj
  rw [h]
  simp_rw [placed_prefix_charge hP M hM a ha start hstart]
  unfold inventoryPolynomial placedInventory
  change (∑ i ∈ indices, _) =
    Ideal.Quotient.mk (rectangleChargeIdeal P) ((indices.val.map _).map _).sum
  rw [Multiset.map_map, ← Multiset.sum_hom, Multiset.map_map]
  rfl

/-- If two literal boundary states have equal finite-region charge,
their canonical inventories are connected by the geometric replacement types. -/
theorem contextPath_of_equal_placed_charge {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) {ι κ : Type*}
    (a : ℕ) (ha : Nat.ModEq (M : ℕ) a 1) (start₁ start₂ : ℤ)
    (hs₁ : start₁ ≡ 0 [ZMOD (M : ℕ)]) (hs₂ : start₂ ≡ 0 [ZMOD (M : ℕ)])
    (I : Finset ι) (p : ι → PlacedParticle) (J : Finset κ) (q : κ → PlacedParticle)
    (hI : (I : Set ι).PairwiseDisjoint
      (fun i => (PlacedParticle.prefix a start₁ (p i).anchor (p i).height).finsetCells))
    (hJ : (J : Set κ).PairwiseDisjoint
      (fun j => (PlacedParticle.prefix a start₂ (q j).anchor (q j).height).finsetCells))
    (he : finiteRegionCharge P (placedPrefixRegion a start₁ I p) =
      finiteRegionCharge P (placedPrefixRegion a start₂ J q)) :
    Relation.ReflTransGen (ContextReplacement (Replacement P M)) (placedInventory M I p) (placedInventory M J q) := by
  rw [placed_inventory_charge hP M hM a ha start₁ hs₁ _ _ hI,
    placed_inventory_charge hP M hM a ha start₂ hs₂ _ _ hJ] at he
  exact contextPath_of_equal_charge M _ _ he

end ContinuousRectangleTilings.TypedParticle
