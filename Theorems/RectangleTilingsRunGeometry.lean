import Theorems.RectangleTilingsRunCompression
import Theorems.RectangleTilingsMacroWeights
import Theorems.RectangleTilingsRegionCharge
import Theorems.RectangleTilingsLocallyFiniteCover

/-!
# Geometric core and run decomposition

Each axis is cut at a bounded residue-core endpoint. The resulting 2^d
half-open boxes form an actual disjoint partition, including empty pieces.
In dimension four all pieces with two M-divisible tail axes have zero
charge under P. The surviving pieces are the bounded core and literal
single-axis rods, at their exact translated positions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- A bounded core with a zero or sufficiently long M-divisible tail.
Short intervals are retained whole in the bounded core catalogue. -/
theorem exists_bounded_run_split (M base h0 N : ℕ) (hM : 0 < M)
    (hbase : h0 ≤ base) (hN : h0 ≤ N) :
    ∃ r q : ℕ, N = r + M * q ∧ h0 ≤ r ∧ r < base + M + h0 ∧
      (q = 0 ∨ h0 ≤ M * q) := by
  by_cases hshort : N < base + M + h0
  · exact ⟨N, 0, by simp, hN, hshort, Or.inl rfl⟩
  · have hbaseN : base ≤ N := by omega
    let r := base + (N - base) % M
    let q := (N - base) / M
    have hr : base ≤ r ∧ r < base + M := by
      have hmod := Nat.mod_lt (N - base) hM
      dsimp [r]
      omega
    have hdecomp : N = r + M * q := by
      have he := Nat.mod_add_div (N - base) M
      dsimp [r, q]
      omega
    exact ⟨r, q, hdecomp, hbase.trans hr.1, by omega, Or.inr (by omega)⟩

theorem run_core_dvd_of_dvd {n N r M q : ℕ} (heq : N = r + M * q)
    (hnN : n ∣ N) (hnM : n ∣ M) : n ∣ r := by
  have htail : n ∣ M * q := hnM.trans (dvd_mul_right M q)
  have hsub := Nat.dvd_sub hnN htail
  have he : N - M * q = r := by omega
  simpa only [he] using hsub

def runGeometryBox {d : ℕ} (anchor : Site d) (side : Fin d → ℕ) : HalfOpenLatticeBox d :=
  ⟨anchor, fun i => anchor i + (side i : ℤ)⟩

def runGeometryCells {d : ℕ} (B : HalfOpenLatticeBox d) : Finset (Site d) :=
  Fintype.piFinset (fun i => Finset.Ico (B.lower i) (B.upper i))

@[simp] theorem mem_runGeometryCells {d : ℕ} (B : HalfOpenLatticeBox d) (u : Site d) :
    u ∈ runGeometryCells B ↔ u ∈ B.cells := by
  simp [runGeometryCells, Fintype.mem_piFinset, HalfOpenLatticeBox.cells]

def runPieceAnchor {d : ℕ} (anchor : Site d) (r : Fin d → ℕ) (e : MacroVariant d) : Site d :=
  fun i => if e i then anchor i + (r i : ℤ) else anchor i

def runPieceSides {d : ℕ} (r tail : Fin d → ℕ) (e : MacroVariant d) : Fin d → ℕ :=
  fun i => if e i then tail i else r i

def runGeometryPiece {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ) (e : MacroVariant d) :
    HalfOpenLatticeBox d := runGeometryBox (runPieceAnchor anchor r e) (runPieceSides r tail e)

theorem runGeometryPiece_subset {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ)
    (e : MacroVariant d) :
    (runGeometryPiece anchor r tail e).cells ⊆
      (runGeometryBox anchor (fun i => r i + tail i)).cells := by
  intro u hu i
  have hi := hu i
  cases he : e i <;>
    simp [runGeometryPiece, runGeometryBox, runPieceAnchor, runPieceSides, he, Nat.cast_add] at hi ⊢ <;>
    omega

theorem exists_runGeometryPiece {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ)
    {u : Site d} (hu : u ∈ (runGeometryBox anchor (fun i => r i + tail i)).cells) :
    ∃ e : MacroVariant d, u ∈ (runGeometryPiece anchor r tail e).cells := by
  classical
  let e : MacroVariant d := fun i => decide (anchor i + (r i : ℤ) ≤ u i)
  refine ⟨e, ?_⟩
  intro i
  have hi := hu i
  by_cases hcut : anchor i + (r i : ℤ) ≤ u i
  · simp [runGeometryPiece, runGeometryBox, runPieceAnchor, runPieceSides, e, hcut,
      Nat.cast_add] at hi ⊢
    omega
  · simp [runGeometryPiece, runGeometryBox, runPieceAnchor, runPieceSides, e, hcut,
      Nat.cast_add] at hi ⊢
    omega

theorem runGeometryPiece_unique {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ)
    {e f : MacroVariant d} {u : Site d}
    (he : u ∈ (runGeometryPiece anchor r tail e).cells)
    (hf : u ∈ (runGeometryPiece anchor r tail f).cells) : e = f := by
  funext i
  have hei := he i
  have hfi := hf i
  cases he' : e i <;> cases hf' : f i <;> try rfl
  all_goals
    simp [runGeometryPiece, runGeometryBox, runPieceAnchor, runPieceSides, he', hf'] at hei hfi
    omega

/-- The geometric expansion is an exact disjoint partition, not merely a
polynomial identity. Each point belongs to exactly one binary side choice. -/
theorem runGeometry_partition {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ) (u : Site d) :
    u ∈ (runGeometryBox anchor (fun i => r i + tail i)).cells ↔
      ∃! e : MacroVariant d, u ∈ (runGeometryPiece anchor r tail e).cells := by
  constructor
  · intro hu
    obtain ⟨e, he⟩ := exists_runGeometryPiece anchor r tail hu
    exact ⟨e, he, fun f hf => runGeometryPiece_unique anchor r tail hf he⟩
  · rintro ⟨e, he, _⟩
    exact runGeometryPiece_subset anchor r tail e he

theorem runGeometryCells_partition {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ) :
    Finset.univ.biUnion (fun e : MacroVariant d => runGeometryCells (runGeometryPiece anchor r tail e)) =
      runGeometryCells (runGeometryBox anchor (fun i => r i + tail i)) := by
  classical
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_runGeometryCells]
  exact ⟨fun ⟨e, he⟩ => runGeometryPiece_subset anchor r tail e he,
    exists_runGeometryPiece anchor r tail⟩

theorem runGeometryCells_pairwiseDisjoint {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ) :
    (Set.univ : Set (MacroVariant d)).PairwiseDisjoint
      (fun e => runGeometryCells (runGeometryPiece anchor r tail e)) := by
  intro e _ f _ hef
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact hef (runGeometryPiece_unique anchor r tail
    ((mem_runGeometryCells _ _).mp hu) ((mem_runGeometryCells _ _).mp hv))

theorem finiteRegionCharge_runGeometry_partition {d : ℕ} (palette : Finset (Box d))
    (anchor : Site d) (r tail : Fin d → ℕ) :
    finiteRegionCharge palette (runGeometryCells (runGeometryBox anchor (fun i => r i + tail i))) =
      ∑ e : MacroVariant d,
        finiteRegionCharge palette (runGeometryCells (runGeometryPiece anchor r tail e)) := by
  rw [← runGeometryCells_partition]
  unfold finiteRegionCharge
  exact Finset.sum_biUnion (by simpa only [Finset.coe_univ] using
    runGeometryCells_pairwiseDisjoint anchor r tail)

abbrev RunOffset {d : ℕ} (side : Fin d → ℕ) := (i : Fin d) → Fin (side i)

def runOffsetVector {d : ℕ} {side : Fin d → ℕ} (o : RunOffset side) : Site d :=
  fun i => ((o i).val : ℤ)

def runOffsetCells {d : ℕ} (anchor : Site d) (side : Fin d → ℕ) : Finset (Site d) :=
  Finset.univ.map {
    toFun := fun o : RunOffset side => anchor + runOffsetVector o
    inj' := by
      intro a b hab
      have h := add_left_cancel hab
      funext i
      apply Fin.ext
      exact Int.ofNat_inj.mp (congrFun h i) }

theorem runGeometryCells_eq_offsetCells {d : ℕ} (anchor : Site d) (side : Fin d → ℕ) :
    runGeometryCells (runGeometryBox anchor side) = runOffsetCells anchor side := by
  classical
  ext u
  simp only [mem_runGeometryCells, runOffsetCells, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · intro hu
    let o : RunOffset side := fun i => ⟨(u i - anchor i).toNat, by
      have hi := hu i
      change anchor i ≤ u i ∧ u i < anchor i + (side i : ℤ) at hi
      exact (Int.toNat_lt (by omega : 0 ≤ u i - anchor i)).mpr (by omega)⟩
    refine ⟨o, ?_⟩
    funext i
    have hi := (hu i).1
    change anchor i ≤ u i at hi
    change anchor i + (((u i - anchor i).toNat : ℕ) : ℤ) = u i
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  · rintro ⟨o, rfl⟩
    intro i
    have hpos : 0 ≤ ((o i).val : ℤ) := Nat.cast_nonneg _
    have hlt : ((o i).val : ℤ) < (side i : ℤ) := by exact_mod_cast (o i).isLt
    change anchor i ≤ anchor i + ((o i).val : ℤ) ∧
      anchor i + ((o i).val : ℤ) < anchor i + (side i : ℤ)
    constructor <;> omega

private theorem run_offsetVector_eq_sum {d : ℕ} {side : Fin d → ℕ} (o : RunOffset side) :
    runOffsetVector o = ∑ i : Fin d, Pi.single i ((o i).val : ℤ) := by
  funext j
  simp [runOffsetVector, Finset.sum_apply, Pi.single_apply]

private theorem run_coordinateMonomial_pow {d : ℕ} (i : Fin d) (n : ℕ) :
    (coordinateMonomial i : LaurentRing d) ^ n = latticeMonomial (Pi.single i (n : ℤ)) := by
  change latticeMonomial (Pi.single i (1 : ℤ)) ^ n = _
  unfold latticeMonomial
  rw [← map_pow, ← ofAdd_nsmul]
  have h : n • (Pi.single i (1 : ℤ) : Site d) = Pi.single i (n : ℤ) := by
    funext j
    by_cases hj : j = i <;> simp [Pi.single_apply, hj]
  rw [h]

theorem rectangleLaurentPolynomial_eq_sum_runOffsets {d : ℕ} (side : Fin d → ℕ) :
    rectangleLaurentPolynomial side = ∑ o : RunOffset side, latticeMonomial (runOffsetVector o) := by
  unfold rectangleLaurentPolynomial geometricFactor
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp_rw [run_coordinateMonomial_pow]
  rw [run_offsetVector_eq_sum]
  unfold latticeMonomial
  rw [ofAdd_sum, map_prod]

/-- Literal finite-region charge of an arbitrary translated half-open
integer box, allowing zero side lengths. -/
theorem finiteRegionCharge_runGeometryBox {d : ℕ} (palette : Finset (Box d))
    (anchor : Site d) (side : Fin d → ℕ) :
    finiteRegionCharge palette (runGeometryCells (runGeometryBox anchor side)) =
      Ideal.Quotient.mk (rectangleChargeIdeal palette) (latticeMonomial anchor) *
        rectangleCharge palette side := by
  rw [runGeometryCells_eq_offsetCells]
  unfold finiteRegionCharge runOffsetCells
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, latticeMonomial_add, map_mul]
  rw [← Finset.mul_sum, ← map_sum, ← rectangleLaurentPolynomial_eq_sum_runOffsets]
  rfl

theorem TwoAxisCondition.rectangleCharge_eq_zero_of_two_multiple_sides
    {palette : Finset (Box 4)} (hP : TwoAxisCondition palette) (M : ℕ)
    (hM : ∀ R ∈ palette, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (side : Fin 4 → ℕ) (i j : Fin 4) (hij : i ≠ j)
    (hi : M ∣ side i) (hj : M ∣ side j) : rectangleCharge palette side = 0 := by
  classical
  let f (k : Fin 4) : RectangleChargeRing palette :=
    geometricFactor (chargeCoordinate palette k : RectangleChargeRing palette) (side k)
  have hpair : f i * f j = 0 := by
    obtain ⟨u, hu⟩ := geometricFactor_dvd_of_dvd
      (chargeCoordinate palette i : RectangleChargeRing palette) hi
    obtain ⟨v, hv⟩ := geometricFactor_dvd_of_dvd
      (chargeCoordinate palette j : RectangleChargeRing palette) hj
    dsimp [f]
    rw [hu, hv]
    calc
      _ = (geometricFactor (chargeCoordinate palette i : RectangleChargeRing palette) M *
          geometricFactor (chargeCoordinate palette j : RectangleChargeRing palette) M) * (u * v) := by ring
      _ = 0 := by rw [hP.twoAxisCharge_eq_zero_of_ne i j hij M hM, zero_mul]
  rw [rectangleCharge_eq_prod]
  change (∏ k : Fin 4, f k) = 0
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) f
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  rw [← mul_assoc, hpair, zero_mul]

/-- Every multi-axis tail piece in the disjoint geometric partition has
zero actual translated region charge in dimension four. -/
theorem TwoAxisCondition.runGeometry_multi_tail_charge_zero {palette : Finset (Box 4)}
    (hP : TwoAxisCondition palette) (M : ℕ)
    (hM : ∀ R ∈ palette, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (anchor : Site 4) (r k : Fin 4 → ℕ) (e : MacroVariant 4)
    (i j : Fin 4) (hij : i ≠ j) (hi : e i = true) (hj : e j = true) :
    finiteRegionCharge palette
      (runGeometryCells (runGeometryPiece anchor r (fun l => M * k l) e)) = 0 := by
  unfold runGeometryPiece
  rw [finiteRegionCharge_runGeometryBox,
    hP.rectangleCharge_eq_zero_of_two_multiple_sides M hM _ i j hij]
  · exact mul_zero _
  · simp only [runPieceSides, hi, ↓reduceIte]
    exact dvd_mul_right M (k i)
  · simp only [runPieceSides, hj, ↓reduceIte]
    exact dvd_mul_right M (k j)

def runSingleVariant {d : ℕ} (i : Fin d) : MacroVariant d := fun j => decide (j = i)

def runGeometryRod {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ) (i : Fin d) :
    HalfOpenLatticeBox d :=
  runGeometryBox (anchor + Pi.single i (r i : ℤ)) (Function.update r i (tail i))

theorem runGeometryPiece_core {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ) :
    runGeometryPiece anchor r tail (fun _ => false) = runGeometryBox anchor r := rfl

theorem runGeometryPiece_single {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ) (i : Fin d) :
    runGeometryPiece anchor r tail (runSingleVariant i) = runGeometryRod anchor r tail i := by
  have ha : runPieceAnchor anchor r (runSingleVariant i) = anchor + Pi.single i (r i : ℤ) := by
    funext j
    by_cases hji : j = i
    · subst j; simp [runPieceAnchor, runSingleVariant]
    · simp [runPieceAnchor, runSingleVariant, hji]
  have hs : runPieceSides r tail (runSingleVariant i) = Function.update r i (tail i) := by
    funext j
    by_cases hji : j = i
    · subst j; simp [runPieceSides, runSingleVariant]
    · simp [runPieceSides, runSingleVariant, hji]
  unfold runGeometryPiece runGeometryRod
  rw [ha, hs]

private theorem run_chargeMonomial_single {d : ℕ} (palette : Finset (Box d)) (i : Fin d) (n : ℕ) :
    Ideal.Quotient.mk (rectangleChargeIdeal palette) (latticeMonomial (Pi.single i (n : ℤ))) =
      (chargeCoordinate palette i : RectangleChargeRing palette) ^ n := by
  rw [← run_coordinateMonomial_pow, map_pow]
  rfl

/-- The actual translated box charge is the bounded core charge plus the
four literal single-axis rods. All phases and rod endpoints are retained. -/
theorem TwoAxisCondition.finiteRegionCharge_core_add_rods {palette : Finset (Box 4)}
    (hP : TwoAxisCondition palette) (M : ℕ)
    (hM : ∀ R ∈ palette, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (anchor : Site 4) (r k : Fin 4 → ℕ) :
    finiteRegionCharge palette
      (runGeometryCells (runGeometryBox anchor (fun i => r i + M * k i))) =
      finiteRegionCharge palette (runGeometryCells (runGeometryBox anchor r)) +
        ∑ i : Fin 4, finiteRegionCharge palette
          (runGeometryCells (runGeometryRod anchor r (fun j => M * k j) i)) := by
  simp only [runGeometryRod, finiteRegionCharge_runGeometryBox]
  rw [hP.rectangleCharge_core_add_runCharges M hM r k, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [latticeMonomial_add, map_mul, run_chargeMonomial_single]
  ring

theorem runPieceSides_dvd_original {d : ℕ} (original : Box d)
    (N r q : Fin d → ℕ) (M : ℕ) (heq : ∀ i, N i = r i + M * q i)
    (hN : ∀ i, (original i : ℕ) ∣ N i) (hM : ∀ i, (original i : ℕ) ∣ M)
    (e : MacroVariant d) (i : Fin d) :
    (original i : ℕ) ∣ runPieceSides r (fun j => M * q j) e i := by
  cases hei : e i <;> simp only [runPieceSides, hei, ↓reduceIte]
  · exact run_core_dvd_of_dvd (heq i) (hN i) (hM i)
  · exact (hM i).trans (dvd_mul_right M (q i))

def runSideLengths {d : ℕ} (B : HalfOpenLatticeBox d) : Fin d → ℕ :=
  fun i => (B.upper i - B.lower i).toNat

theorem runGeometryBox_sideLengths {d : ℕ} (B : HalfOpenLatticeBox d)
    (hvalid : ∀ i, B.lower i ≤ B.upper i) :
    B = runGeometryBox B.lower (runSideLengths B) := by
  apply HalfOpenLatticeBox.ext
  · rfl
  · funext i
    change B.upper i = B.lower i + ((B.upper i - B.lower i).toNat : ℤ)
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hvalid i))]
    omega

theorem exists_bounded_run_split_vector {d : ℕ} (M base h0 : ℕ) (N : Fin d → ℕ)
    (hM : 0 < M) (hbase : h0 ≤ base) (hN : ∀ i, h0 ≤ N i) :
    ∃ r q : Fin d → ℕ, ∀ i, N i = r i + M * q i ∧ h0 ≤ r i ∧
      r i < base + M + h0 ∧ (q i = 0 ∨ h0 ≤ M * q i) := by
  let hex := fun i => exists_bounded_run_split M base h0 (N i) hM hbase (hN i)
  let r := fun i => Classical.choose (hex i)
  let q := fun i => Classical.choose (Classical.choose_spec (hex i))
  exact ⟨r, q, fun i => Classical.choose_spec (Classical.choose_spec (hex i))⟩

/-- Every fat half-open box admits the bounded geometric compression at
its exact original anchor. The geometric 16-piece partition is disjoint;
its multi-tail pieces have zero charge, leaving the displayed five terms. -/
theorem TwoAxisCondition.exists_bounded_run_geometry {palette : Finset (Box 4)}
    (hP : TwoAxisCondition palette) (M base h0 : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ palette, ∀ i : Fin 4, (R i : ℕ) ∣ M) (hbase : h0 ≤ base)
    (B : HalfOpenLatticeBox 4) (hfat : ∀ i, (h0 : ℤ) ≤ B.upper i - B.lower i) :
    ∃ r q : Fin 4 → ℕ,
      (∀ i, h0 ≤ r i ∧ r i < base + M + h0 ∧ (q i = 0 ∨ h0 ≤ M * q i)) ∧
      B = runGeometryBox B.lower (fun i => r i + M * q i) ∧
      finiteRegionCharge palette (runGeometryCells B) =
        finiteRegionCharge palette (runGeometryCells (runGeometryBox B.lower r)) +
          ∑ i : Fin 4, finiteRegionCharge palette
            (runGeometryCells (runGeometryRod B.lower r (fun j => M * q j) i)) := by
  have hvalid : ∀ i, B.lower i ≤ B.upper i := by intro i; have hi := hfat i; omega
  have hN : ∀ i, h0 ≤ runSideLengths B i := by
    intro i
    have hi := hfat i
    dsimp [runSideLengths]
    omega
  obtain ⟨r, q, hsplit⟩ := exists_bounded_run_split_vector M base h0 (runSideLengths B) hMpos hbase hN
  have heq : runSideLengths B = fun i => r i + M * q i := funext (fun i => (hsplit i).1)
  have hbox : B = runGeometryBox B.lower (fun i => r i + M * q i) := by
    exact (runGeometryBox_sideLengths B hvalid).trans (by rw [heq])
  refine ⟨r, q, fun i => (hsplit i).2, hbox, ?_⟩
  calc
    _ = finiteRegionCharge palette
        (runGeometryCells (runGeometryBox B.lower (fun i => r i + M * q i))) :=
      congrArg (fun C => finiteRegionCharge palette (runGeometryCells C)) hbox
    _ = _ := hP.finiteRegionCharge_core_add_rods M hM B.lower r q

end ContinuousRectangleTilings
