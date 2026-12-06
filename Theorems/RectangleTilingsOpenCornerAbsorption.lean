import Theorems.RectangleTilingsNetworkPrefixPositivePieces
import Theorems.RectangleTilingsPrefixOutputArrays

/-!
# Open-corner absorption arenas

The two actual terminals of a hole use disjoint open arms. The
orientation can change independently on each base coordinate, allowing
literal contact at mixed upper and lower outer faces.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

def openCornerCoordinate (anchor : Site 3) (reverse : Fin 3 → Bool) (u : Site 3) : Site 3 :=
  fun j => if reverse j then anchor j - 1 - u j else u j - anchor j

def openCornerBox (anchor : Site 3) (reverse : Fin 3 → Bool) (lo hi : Site 3) : HalfOpenLatticeBox 3 :=
  ⟨fun j => if reverse j then anchor j - hi j else anchor j + lo j,
    fun j => if reverse j then anchor j - lo j else anchor j + hi j⟩

theorem mem_openCornerBox (anchor : Site 3) (reverse : Fin 3 → Bool) (lo hi u : Site 3) :
    u ∈ (openCornerBox anchor reverse lo hi).finsetCells ↔
      ∀ j, lo j ≤ openCornerCoordinate anchor reverse u j ∧ openCornerCoordinate anchor reverse u j < hi j := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  apply forall_congr'
  intro j
  cases h : reverse j <;> simp [openCornerBox, openCornerCoordinate, h] <;> omega

theorem openCornerBox_width (anchor : Site 3) (reverse : Fin 3 → Bool) (lo hi : Site 3) (j : Fin 3) :
    (openCornerBox anchor reverse lo hi).upper j - (openCornerBox anchor reverse lo hi).lower j = hi j - lo j := by
  cases h : reverse j <;> simp [openCornerBox, h]

def openCornerRect (anchor : Site 3) (reverse : Fin 3 → Bool) (x₁ x₂ y₁ y₂ z₁ z₂ : ℤ) :
    HalfOpenLatticeBox 3 :=
  openCornerBox anchor reverse ![x₁, y₁, z₁] ![x₂, y₂, z₂]

theorem mem_openCornerRect (anchor : Site 3) (reverse : Fin 3 → Bool) (x₁ x₂ y₁ y₂ z₁ z₂ : ℤ) (u : Site 3) :
    u ∈ (openCornerRect anchor reverse x₁ x₂ y₁ y₂ z₁ z₂).finsetCells ↔
    let v := openCornerCoordinate anchor reverse u
    (x₁ ≤ v 0 ∧ v 0 < x₂) ∧ (y₁ ≤ v 1 ∧ v 1 < y₂) ∧ (z₁ ≤ v 2 ∧ v 2 < z₂) := by
  rw [openCornerRect, mem_openCornerBox]
  simp [Fin.forall_fin_succ]

structure OpenCornerArenas where
  footprint : HalfOpenLatticeBox 3
  carrier : HalfOpenLatticeBox 3
  fArena : HalfOpenLatticeBox 3
  gCell : Fin 2 → HalfOpenLatticeBox 3
  gPiece : Fin 2 → HalfOpenLatticeBox 3
  fArm : HalfOpenLatticeBox 3
  gArm : HalfOpenLatticeBox 3

def openCornerArenas (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ) : OpenCornerArenas where
  footprint := openCornerRect anchor reverse 0 (f 0) 0 (f 1) 0 (f 2)
  carrier := openCornerRect anchor reverse 0 (f 0) 0 (L 1) 0 (L 2)
  fArena := openCornerRect anchor reverse 0 (L 0) 0 (f 1) 0 (f 2)
  gCell := ![openCornerRect anchor reverse 0 (f 0) (f 1) ((L 1 : ℤ) + f 1) 0 (f 2),
    openCornerRect anchor reverse 0 (f 0) 0 (L 1) (f 2) (L 2)]
  gPiece := ![openCornerRect anchor reverse 0 (f 0) (f 1) (L 1) 0 (f 2),
    openCornerRect anchor reverse 0 (f 0) 0 (L 1) (f 2) (L 2)]
  fArm := openCornerRect anchor reverse (f 0) (L 0) 0 (f 1) 0 (f 2)
  gArm := openCornerRect anchor reverse 0 (f 0) (L 1) ((L 1 : ℤ) + f 1) 0 (f 2)

namespace OpenCornerArenas

def gArena (A : OpenCornerArenas) : Finset (Site 3) := (A.gCell 0).finsetCells ∪ (A.gCell 1).finsetCells

def gTerminal (A : OpenCornerArenas) : Finset (Site 3) := (A.gPiece 0).finsetCells ∪ (A.gPiece 1).finsetCells

def terminalBoxes (A : OpenCornerArenas) : Fin 3 → HalfOpenLatticeBox 3 :=
  ![A.footprint, A.gPiece 0, A.gPiece 1]

structure Partitions (A : OpenCornerArenas) : Prop where
  footprint_inCarrier : A.footprint.finsetCells ⊆ A.carrier.finsetCells
  gTerminal_eq : A.gTerminal = A.carrier.finsetCells \ A.footprint.finsetCells
  gPiece_disjoint : Disjoint (A.gPiece 0).finsetCells (A.gPiece 1).finsetCells
  gCell_disjoint : Disjoint (A.gCell 0).finsetCells (A.gCell 1).finsetCells
  fArena_split : A.footprint.finsetCells ∪ A.fArm.finsetCells = A.fArena.finsetCells
  fSplit_disjoint : Disjoint A.footprint.finsetCells A.fArm.finsetCells
  gArena_split : A.gTerminal ∪ A.gArm.finsetCells = A.gArena
  gSplit_disjoint : Disjoint A.gTerminal A.gArm.finsetCells
  arenas_disjoint : Disjoint A.fArena.finsetCells A.gArena

theorem Partitions.fArena_difference {A : OpenCornerArenas} (h : A.Partitions) :
    A.fArena.finsetCells \ A.footprint.finsetCells = A.fArm.finsetCells := by
  rw [← h.fArena_split]
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun ⟨hu, hn⟩ => hu.resolve_left hn,
    fun hu => ⟨Or.inr hu, fun hv => Finset.disjoint_left.mp h.fSplit_disjoint hv hu⟩⟩

theorem Partitions.gArena_difference {A : OpenCornerArenas} (h : A.Partitions) :
    A.gArena \ A.gTerminal = A.gArm.finsetCells := by
  rw [← h.gArena_split]
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun ⟨hu, hn⟩ => hu.resolve_left hn,
    fun hu => ⟨Or.inr hu, fun hv => Finset.disjoint_left.mp h.gSplit_disjoint hv hu⟩⟩

set_option maxHeartbeats 600000 in
theorem Partitions.terminalBoxes_disjoint {A : OpenCornerArenas} (h : A.Partitions) :
    (Set.univ : Set (Fin 3)).PairwiseDisjoint (fun k => (A.terminalBoxes k).finsetCells) := by
  have hfg : Disjoint A.footprint.finsetCells A.gTerminal := by
    rw [h.gTerminal_eq]
    exact Finset.disjoint_left.mpr fun _ hu hv => (Finset.mem_sdiff.mp hv).2 hu
  have h0 := hfg.mono_right (Finset.subset_union_left (s₁ := (A.gPiece 0).finsetCells)
    (s₂ := (A.gPiece 1).finsetCells))
  have h1 := hfg.mono_right (Finset.subset_union_right (s₁ := (A.gPiece 0).finsetCells)
    (s₂ := (A.gPiece 1).finsetCells))
  intro i _ j _ hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h0
  · exact h1
  · exact h0.symm
  · exact (hij rfl).elim
  · exact h.gPiece_disjoint
  · exact h1.symm
  · exact h.gPiece_disjoint.symm
  · exact (hij rfl).elim

end OpenCornerArenas

/-- The exact open-corner formulas give the physical carrier, both
terminal decompositions, and all required disjointness. -/
theorem openCornerArenas_partitions (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) : (openCornerArenas anchor reverse f L).Partitions := by
  have hy : (f 1 : ℤ) ≤ L 1 := Int.ofNat_le.mpr (hL 1)
  have hz : (f 2 : ℤ) ≤ L 2 := Int.ofNat_le.mpr (hL 2)
  have hx : (f 0 : ℤ) ≤ L 0 := Int.ofNat_le.mpr (hL 0)
  have hy0 : (0 : ℤ) ≤ f 1 := Int.natCast_nonneg _
  constructor
  · intro u hu
    simp [openCornerArenas, mem_openCornerRect] at hu ⊢
    omega
  · ext u
    simp [OpenCornerArenas.gTerminal, openCornerArenas, Finset.mem_sdiff, mem_openCornerRect]
    omega
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp [openCornerArenas, mem_openCornerRect] at hu hv
    omega
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp [openCornerArenas, mem_openCornerRect] at hu hv
    omega
  · ext u
    simp [openCornerArenas, mem_openCornerRect]
    omega
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp [openCornerArenas, mem_openCornerRect] at hu hv
    omega
  · ext u
    simp [OpenCornerArenas.gTerminal, OpenCornerArenas.gArena, openCornerArenas, mem_openCornerRect]
    omega
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp [OpenCornerArenas.gTerminal, openCornerArenas, mem_openCornerRect] at hu hv
    omega
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp [OpenCornerArenas.gArena, openCornerArenas, mem_openCornerRect] at hu hv
    omega

def openCornerAnchor (F : HalfOpenLatticeBox 3) (reverse : Fin 3 → Bool) : Site 3 :=
  fun j => if reverse j then F.upper j else F.lower j

def openCornerReach (f L : Fin 3 → ℕ) : Fin 3 → ℕ := ![L 0, L 1 + f 1, L 2]

def openCornerHull (anchor : Site 3) (reverse : Fin 3 → Bool) (reach : Fin 3 → ℕ) : HalfOpenLatticeBox 3 :=
  openCornerBox anchor reverse 0 (fun j => (reach j : ℤ))

theorem openCornerArenas_recovers_footprint (F : HalfOpenLatticeBox 3) (reverse : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hf : ∀ j, F.upper j - F.lower j = (f j : ℤ)) :
    (openCornerArenas (openCornerAnchor F reverse) reverse f L).footprint = F := by
  have he : (![f 0, f 1, f 2] : Site 3) = fun j => (f j : ℤ) := by
    funext j
    fin_cases j <;> rfl
  change openCornerBox (openCornerAnchor F reverse) reverse ![0, 0, 0]
    (![f 0, f 1, f 2] : Site 3) = F
  rw [he]
  apply HalfOpenLatticeBox.ext <;> funext j
  · have h := hf j
    have hZero : (![0, 0, 0] : Site 3) j = 0 := by fin_cases j <;> rfl
    cases hr : reverse j
    · simp [openCornerBox, openCornerAnchor, hr, hZero]
    · simp [openCornerBox, openCornerAnchor, hr]
      omega
  · have h := hf j
    have hZero : (![0, 0, 0] : Site 3) j = 0 := by fin_cases j <;> rfl
    cases hr : reverse j
    · simp [openCornerBox, openCornerAnchor, hr]
      omega
    · simp [openCornerBox, openCornerAnchor, hr, hZero]

/-- A wide original base supplies one inward direction on each axis.
At a physical boundary contact that direction is forced, so mixed upper
and lower outer corners use the same literal formulas. -/
theorem exists_openCorner_inward_hull (B F : HalfOpenLatticeBox 3)
    (f reach : Fin 3 → ℕ) (hn : F.IsNestedIn B)
    (hf : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hReach : ∀ j, f j < reach j)
    (hB : ∀ j, 2 * (reach j : ℤ) - (f j : ℤ) ≤ B.upper j - B.lower j) :
    ∃ reverse : Fin 3 → Bool,
      (openCornerHull (openCornerAnchor F reverse) reverse reach).IsNestedIn B ∧
      (∀ j, F.lower j = B.lower j → reverse j = false) ∧
      (∀ j, F.upper j = B.upper j → reverse j = true) := by
  let reverse (j : Fin 3) := decide (B.upper j < F.lower j + (reach j : ℤ))
  refine ⟨reverse, ?_, ?_, ?_⟩
  · intro j
    have hw := hB j
    have h := hf j
    obtain ⟨hl, ho, hu⟩ := hn j
    have hNonneg : (0 : ℤ) ≤ reach j := Int.natCast_nonneg _
    by_cases hroom : B.upper j < F.lower j + (reach j : ℤ)
    · simp [openCornerHull, openCornerBox, openCornerAnchor, reverse, hroom]
      omega
    · simp [openCornerHull, openCornerBox, openCornerAnchor, reverse, hroom]
      omega
  · intro j hcontact
    have h := hB j
    have hf' : (f j : ℤ) < reach j := Int.ofNat_lt.mpr (hReach j)
    have hn' : ¬ B.upper j < F.lower j + (reach j : ℤ) := by omega
    simp [reverse, hn']
  · intro j hcontact
    have h := hf j
    have hf' : (f j : ℤ) < reach j := Int.ofNat_lt.mpr (hReach j)
    have hp : B.upper j < F.lower j + (reach j : ℤ) := by omega
    simp [reverse, hp]

theorem openCornerArenas_hull_cover (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) :
    let A := openCornerArenas anchor reverse f L
    let H := openCornerHull anchor reverse (openCornerReach f L)
    A.carrier.finsetCells ⊆ H.finsetCells ∧ A.fArena.finsetCells ⊆ H.finsetCells ∧ A.gArena ⊆ H.finsetCells := by
  have hy : (f 1 : ℤ) ≤ L 1 := Int.ofNat_le.mpr (hL 1)
  have hz : (f 2 : ℤ) ≤ L 2 := Int.ofNat_le.mpr (hL 2)
  have hx : (f 0 : ℤ) ≤ L 0 := Int.ofNat_le.mpr (hL 0)
  have hy0 : (0 : ℤ) ≤ f 1 := Int.natCast_nonneg _
  have he : openCornerHull anchor reverse (openCornerReach f L) =
      openCornerRect anchor reverse 0 (L 0) 0 ((L 1 : ℤ) + f 1) 0 (L 2) := by
    unfold openCornerHull openCornerRect
    congr 1
    · funext j
      fin_cases j <;> rfl
    · funext j
      fin_cases j <;> simp [openCornerReach]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rw [he]
    simp [openCornerArenas, mem_openCornerRect] at hu ⊢
    omega
  · intro u hu
    rw [he]
    simp [openCornerArenas, mem_openCornerRect] at hu ⊢
    omega
  · intro u hu
    rw [he]
    simp [OpenCornerArenas.gArena, openCornerArenas, mem_openCornerRect] at hu ⊢
    omega

/-- Enlarge each original width by a prescribed margin and round the
new length upward to the original period. -/
theorem exists_openCorner_periodicLengths (M : ℕ+) (f : Fin 3 → ℕ) (margin : ℕ) :
    ∃ L : Fin 3 → ℕ, ∀ j, (M : ℕ) ∣ L j ∧ f j + margin ≤ L j ∧ L j < f j + margin + M := by
  let L (j : Fin 3) := (roundUpMultiple M ((f j + margin : ℕ) : ℤ)).toNat
  refine ⟨L, fun j => ?_⟩
  obtain ⟨hD, hLo, hHi⟩ := roundUpMultiple_spec M.pos ((f j + margin : ℕ) : ℤ)
  have hc : (L j : ℤ) = roundUpMultiple M ((f j + margin : ℕ) : ℤ) :=
    Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans hLo)
  refine ⟨Int.natCast_dvd_natCast.mp (hc.symm ▸ hD), Int.ofNat_le.mp ?_, Int.ofNat_lt.mp ?_⟩
  · rwa [hc]
  · rwa [hc, Nat.cast_add]

theorem openCornerRect_width (anchor : Site 3) (reverse : Fin 3 → Bool)
    (x₁ x₂ y₁ y₂ z₁ z₂ : ℤ) (j : Fin 3) :
    (openCornerRect anchor reverse x₁ x₂ y₁ y₂ z₁ z₂).upper j -
      (openCornerRect anchor reverse x₁ x₂ y₁ y₂ z₁ z₂).lower j =
      (![x₂ - x₁, y₂ - y₁, z₂ - z₁] : Site 3) j := by
  rw [openCornerRect, openCornerBox_width]
  fin_cases j <;> rfl

private theorem openCornerRect_ordered (anchor : Site 3) (reverse : Fin 3 → Bool)
    (x₁ x₂ y₁ y₂ z₁ z₂ : ℤ) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hz : z₁ ≤ z₂) :
    ∀ j, (openCornerRect anchor reverse x₁ x₂ y₁ y₂ z₁ z₂).lower j ≤
      (openCornerRect anchor reverse x₁ x₂ y₁ y₂ z₁ z₂).upper j := by
  intro j
  apply sub_nonneg.mp
  rw [openCornerRect_width]
  fin_cases j
  · exact sub_nonneg.mpr hx
  · exact sub_nonneg.mpr hy
  · exact sub_nonneg.mpr hz

private theorem openCorner_charge_zero_of_width {Q : Finset (Box 3)} (M : ℕ+)
    (hFactor : ∀ j, geometricFactor (chargeCoordinate Q j : RectangleChargeRing Q) (M : ℕ) = 0)
    (B : HalfOpenLatticeBox 3) (hB : ∀ j, B.lower j ≤ B.upper j) (j : Fin 3)
    (hDvd : (M : ℤ) ∣ B.upper j - B.lower j) : finiteRegionCharge Q B.finsetCells = 0 := by
  have hcast : ((latticeBoxSideLengths B j : ℕ) : ℤ) = B.upper j - B.lower j :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hB j))
  have hd : (M : ℕ) ∣ latticeBoxSideLengths B j :=
    Int.natCast_dvd_natCast.mp (hcast.symm ▸ hDvd)
  have hBcharge := finiteRegionCharge_runGeometryBox Q B.lower (latticeBoxSideLengths B)
  rw [runGeometryBox_sideLengths_eq B hB, rectangleCharge_eq_prod] at hBcharge
  change finiteRegionCharge Q B.finsetCells = _ at hBcharge
  rw [hBcharge]
  have hd' := geometricFactor_dvd_of_dvd (chargeCoordinate Q j : RectangleChargeRing Q) hd
  obtain ⟨a, he⟩ := hd'
  rw [hFactor j, zero_mul] at he
  rw [Finset.prod_eq_zero (Finset.mem_univ j) he, mul_zero]

/-- The carrier and the two open arenas are neutral in any charge
quotient that kills the original-period axis factors. -/
theorem openCornerArenas_neutral (M : ℕ+) {Q : Finset (Box 3)}
    (hFactor : ∀ j, geometricFactor (chargeCoordinate Q j : RectangleChargeRing Q) (M : ℕ) = 0)
    (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) (hPeriod : ∀ j, (M : ℕ) ∣ L j) :
    let A := openCornerArenas anchor reverse f L
    finiteRegionCharge Q A.carrier.finsetCells = 0 ∧ finiteRegionCharge Q A.fArena.finsetCells = 0 ∧
      finiteRegionCharge Q A.gArena = 0 ∧
      finiteRegionCharge Q A.gTerminal = -finiteRegionCharge Q A.footprint.finsetCells := by
  let A := openCornerArenas anchor reverse f L
  let x (j : Fin 3) : ℤ := f j
  let w (j : Fin 3) : ℤ := L j
  have hx (j : Fin 3) : 0 ≤ x j := Int.natCast_nonneg _
  have hw (j : Fin 3) : 0 ≤ w j := Int.natCast_nonneg _
  have hLe (j : Fin 3) : x j ≤ w j := Int.ofNat_le.mpr (hL j)
  have hP (j : Fin 3) : (M : ℤ) ∣ w j := Int.natCast_dvd_natCast.mpr (hPeriod j)
  have hCarry : finiteRegionCharge Q A.carrier.finsetCells = 0 := by
    apply openCorner_charge_zero_of_width M hFactor _ (openCornerRect_ordered _ _ _ _ _ _ _ _ (hx 0) (hw 1) (hw 2)) 1
    change (M : ℤ) ∣ (openCornerRect anchor reverse 0 (x 0) 0 (w 1) 0 (w 2)).upper 1 -
      (openCornerRect anchor reverse 0 (x 0) 0 (w 1) 0 (w 2)).lower 1
    rw [openCornerRect_width]
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] using hP 1
  have hF : finiteRegionCharge Q A.fArena.finsetCells = 0 := by
    apply openCorner_charge_zero_of_width M hFactor _ (openCornerRect_ordered _ _ _ _ _ _ _ _ (hw 0) (hx 1) (hx 2)) 0
    change (M : ℤ) ∣ (openCornerRect anchor reverse 0 (w 0) 0 (x 1) 0 (x 2)).upper 0 -
      (openCornerRect anchor reverse 0 (w 0) 0 (x 1) 0 (x 2)).lower 0
    rw [openCornerRect_width]
    simpa only [Matrix.cons_val_zero, sub_zero] using hP 0
  have hG₀ : finiteRegionCharge Q (A.gCell 0).finsetCells = 0 := by
    apply openCorner_charge_zero_of_width M hFactor _
      (openCornerRect_ordered _ _ _ _ _ _ _ _ (hx 0) (by have := hw 1; omega) (hx 2)) 1
    change (M : ℤ) ∣ (openCornerRect anchor reverse 0 (x 0) (x 1) (w 1 + x 1) 0 (x 2)).upper 1 -
      (openCornerRect anchor reverse 0 (x 0) (x 1) (w 1 + x 1) 0 (x 2)).lower 1
    rw [openCornerRect_width]
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, add_sub_cancel_right] using hP 1
  have hG₁ : finiteRegionCharge Q (A.gCell 1).finsetCells = 0 := by
    apply openCorner_charge_zero_of_width M hFactor _ (openCornerRect_ordered _ _ _ _ _ _ _ _ (hx 0) (hw 1) (hLe 2)) 1
    change (M : ℤ) ∣ (openCornerRect anchor reverse 0 (x 0) 0 (w 1) (x 2) (w 2)).upper 1 -
      (openCornerRect anchor reverse 0 (x 0) 0 (w 1) (x 2) (w 2)).lower 1
    rw [openCornerRect_width]
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] using hP 1
  have hPart : A.Partitions := openCornerArenas_partitions anchor reverse f L hL
  have hG : finiteRegionCharge Q A.gArena = 0 := by
    unfold OpenCornerArenas.gArena
    rw [finiteRegionCharge_union _ _ _ hPart.gCell_disjoint, hG₀, hG₁, zero_add]
  have hTerm : finiteRegionCharge Q A.gTerminal = -finiteRegionCharge Q A.footprint.finsetCells := by
    rw [hPart.gTerminal_eq, finiteRegionCharge_sdiff_of_subset _ _ _ hPart.footprint_inCarrier]
    rw [hCarry, zero_sub]
  exact ⟨hCarry, hF, hG, hTerm⟩

/-- The actual two-periodic-side carrier tiles below the event. Its
union with the physical hole is exactly the two disjoint input prefixes. -/
theorem TwoAxisCondition.exists_openCornerOverlay_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
      (i : Fin 4) (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ)
      (start : ℤ) (front len : ℕ),
      (∀ j, f j ≤ L j) → (∀ j, (M : ℕ) ∣ L j) → C ≤ f 0 → (front = 0 ∨ C ≤ front) →
      let A := openCornerArenas anchor reverse f L
      let below := extrudedRegion i start front A.carrier.finsetCells
      let physicalHole := extrudedRegion i (start + (front : ℤ)) len A.footprint.finsetCells
      let gPrefix := extrudedRegion i start front A.gTerminal
      let fPrefix := extrudedRegion i start (front + len) A.footprint.finsetCells
      FiniteRegionTiling P below ∧ Disjoint below physicalHole ∧ Disjoint gPrefix fPrefix ∧
        below ∪ physicalHole = gPrefix ∪ fPrefix := by
  obtain ⟨C, hC, hFill⟩ := hP.exists_networkPrefixPrism_threshold_four
  refine ⟨C, hC, ?_⟩
  intro M hM i anchor reverse f L start front len hL hDiv hx hFront
  let A := openCornerArenas anchor reverse f L
  let B := openCornerRect anchor reverse 0 (f 0) 0 (L 1) 0 (L 2)
  have hPart : A.Partitions := openCornerArenas_partitions anchor reverse f L hL
  have hTile : FiniteRegionTiling P (extrudedRegion i start front A.carrier.finsetCells) := by
    rcases hFront with he | hfront
    · subst front
      have hEmpty : extrudedRegion i start 0 A.carrier.finsetCells = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨hl, hh, _⟩ := (mem_extrudedRegion _ _ _ _ u).mp hu
        simp only [Nat.cast_zero, add_zero] at hh
        exact (not_lt_of_ge hl) hh
      rw [hEmpty]
      exact FiniteRegionTiling.empty P
    · apply hFill M hM i 0 B start front hfront
      · dsimp only [B]
        rw [openCornerRect_width]
        simpa only [Matrix.cons_val_zero, sub_zero] using Int.ofNat_le.mpr hx
      · exact openCornerRect_ordered _ _ _ _ _ _ _ _ (Int.natCast_nonneg _)
          (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      · intro j hj
        dsimp only [B]
        rw [openCornerRect_width]
        fin_cases j
        · exact (hj rfl).elim
        · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] using
            Int.natCast_dvd_natCast.mpr (hDiv 1)
        · simpa only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] using
            Int.natCast_dvd_natCast.mpr (hDiv 2)
  obtain ⟨hDisj, hSplit, hEq⟩ := interiorEvent_prefixes i start front len
    A.footprint.finsetCells A.carrier.finsetCells hPart.footprint_inCarrier
  rw [← hPart.gTerminal_eq] at hSplit hEq
  exact ⟨hTile, hDisj, hSplit, hEq⟩

def openCornerEntry (B : HalfOpenLatticeBox 3) (reverse : Fin 3 → Bool) (j : Fin 3) : ℤ :=
  if reverse j then B.upper j else B.lower j

def openCornerExit (B : HalfOpenLatticeBox 3) (reverse : Fin 3 → Bool) (j : Fin 3) : ℤ :=
  if reverse j then B.lower j else B.upper j

def openCornerFWindow (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (off : Fin 3 → ℕ) (length : ℕ) : HalfOpenLatticeBox 3 :=
  openCornerRect anchor reverse (f 0) (L 0) (off 1) ((off 1 : ℤ) + length)
    (off 2) ((off 2 : ℤ) + length)

def openCornerGWindow (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (off : Fin 3 → ℕ) (length : ℕ) : HalfOpenLatticeBox 3 :=
  openCornerRect anchor reverse (off 0) ((off 0 : ℤ) + length) (L 1) ((L 1 : ℤ) + f 1)
    (off 2) ((off 2 : ℤ) + length)

/-- A centered lattice window leaves the prescribed margins and the
left and right unused lengths differ by at most one site. -/
theorem exists_openCorner_centeredOffset (margin length width : ℕ) (hFit : length + 2 * margin ≤ width) :
    ∃ off : ℕ, margin ≤ off ∧ off + length + margin ≤ width ∧
      off ≤ width - (off + length) ∧ width - (off + length) ≤ off + 1 := by
  exact ⟨(width - length) / 2, by omega, by omega, by omega, by omega⟩

/-- The F and G windows lie in their respective open arms. They keep
the original entry and exit cuts, including in each reflected direction.
The G window may be chosen near one end of an arbitrarily long footprint. -/
theorem openCornerArenas_exitWindows
    (anchor : Site 3) (reverse : Fin 3 → Bool) (f L offF offG : Fin 3 → ℕ) (length : ℕ)
    (hL : ∀ j, f j ≤ L j)
    (hF : ∀ j ≠ 0, offF j + length ≤ f j)
    (hG : ∀ j ≠ 1, offG j + length ≤ f j) :
    let A := openCornerArenas anchor reverse f L
    let FW := openCornerFWindow anchor reverse f L offF length
    let GW := openCornerGWindow anchor reverse f L offG length
    FW.finsetCells ⊆ A.fArm.finsetCells ∧ GW.finsetCells ⊆ A.gArm.finsetCells ∧
    Disjoint FW.finsetCells GW.finsetCells ∧
    openCornerEntry FW reverse 0 = openCornerExit A.footprint reverse 0 ∧
    openCornerExit FW reverse 0 = openCornerExit A.fArena reverse 0 ∧
    openCornerEntry GW reverse 1 = openCornerExit (A.gPiece 0) reverse 1 ∧
    openCornerExit GW reverse 1 = openCornerExit A.gArm reverse 1 ∧
    (∀ j ≠ 0, FW.upper j - FW.lower j = (length : ℤ)) ∧
    (∀ j ≠ 1, GW.upper j - GW.lower j = (length : ℤ)) := by
  let A := openCornerArenas anchor reverse f L
  let FW := openCornerFWindow anchor reverse f L offF length
  let GW := openCornerGWindow anchor reverse f L offG length
  have hf₁ : (offF 1 : ℤ) + length ≤ f 1 := by exact_mod_cast hF 1 (by decide)
  have hf₂ : (offF 2 : ℤ) + length ≤ f 2 := by exact_mod_cast hF 2 (by decide)
  have hg₀ : (offG 0 : ℤ) + length ≤ f 0 := by exact_mod_cast hG 0 (by decide)
  have hg₂ : (offG 2 : ℤ) + length ≤ f 2 := by exact_mod_cast hG 2 (by decide)
  have hFW : FW.finsetCells ⊆ A.fArm.finsetCells := by
    intro u hu
    simp [FW, openCornerFWindow, A, openCornerArenas, mem_openCornerRect] at hu ⊢
    omega
  have hGW : GW.finsetCells ⊆ A.gArm.finsetCells := by
    intro u hu
    simp [GW, openCornerGWindow, A, openCornerArenas, mem_openCornerRect] at hu ⊢
    omega
  have hPart : A.Partitions := openCornerArenas_partitions anchor reverse f L hL
  have hDisj : Disjoint FW.finsetCells GW.finsetCells := by
    apply hPart.arenas_disjoint.mono
    · rw [← hPart.fArena_split]
      exact hFW.trans Finset.subset_union_right
    · rw [← hPart.gArena_split]
      exact hGW.trans Finset.subset_union_right
  refine ⟨hFW, hGW, hDisj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hr : reverse 0 <;>
      simp [openCornerFWindow, openCornerArenas, openCornerEntry, openCornerExit,
        openCornerRect, openCornerBox, hr]
  · cases hr : reverse 0 <;>
      simp [openCornerFWindow, openCornerArenas, openCornerExit, openCornerRect, openCornerBox, hr]
  · cases hr : reverse 1 <;>
      simp [openCornerGWindow, openCornerArenas, openCornerEntry, openCornerExit,
        openCornerRect, openCornerBox, hr]
  · cases hr : reverse 1 <;>
      simp [openCornerGWindow, openCornerArenas, openCornerExit, openCornerRect, openCornerBox, hr]
  · intro j hj
    simp only [openCornerFWindow, openCornerRect_width]
    fin_cases j
    · exact (hj rfl).elim
    · simp
    · simp
  · intro j hj
    simp only [openCornerGWindow, openCornerRect_width]
    fin_cases j
    · simp
    · exact (hj rfl).elim
    · simp

/-- A finite family of disjoint carrier projections gives one positive
physical overlay. Arbitrarily close or equal event heights require no
additional height band. -/
theorem TwoAxisCondition.exists_openCornerFamilyOverlay_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (ports : Finset ι) (M : ℕ+)
      (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
      (i : Fin 4) (start : ℤ) (anchor : ι → Site 3) (reverse : ι → Fin 3 → Bool)
      (f L : ι → Fin 3 → ℕ) (front len : ι → ℕ),
      let A := fun p => openCornerArenas (anchor p) (reverse p) (f p) (L p)
      (ports : Set ι).PairwiseDisjoint (fun p => (A p).carrier.finsetCells) →
      (∀ p ∈ ports, ∀ j, f p j ≤ L p j) → (∀ p ∈ ports, ∀ j, (M : ℕ) ∣ L p j) →
      (∀ p ∈ ports, C ≤ f p 0 ∧ (front p = 0 ∨ C ≤ front p)) →
      let below := fun p => extrudedRegion i start (front p) (A p).carrier.finsetCells
      let physical := fun p => extrudedRegion i (start + (front p : ℤ)) (len p) (A p).footprint.finsetCells
      let g := fun p => extrudedRegion i start (front p) (A p).gTerminal
      let f := fun p => extrudedRegion i start (front p + len p) (A p).footprint.finsetCells
      FiniteRegionTiling P (ports.biUnion below) ∧
      Disjoint (ports.biUnion below) (ports.biUnion physical) ∧
      Disjoint (ports.biUnion g) (ports.biUnion f) ∧
      ports.biUnion below ∪ ports.biUnion physical = ports.biUnion g ∪ ports.biUnion f := by
  obtain ⟨C, hC, hFill⟩ := hP.exists_openCornerOverlay_threshold_four
  refine ⟨C, hC, ?_⟩
  intro ι ports M hM i start anchor reverse f L front len
  dsimp only
  intro hDisj hL hPer hWidth
  let A (p : ι) := openCornerArenas (anchor p) (reverse p) (f p) (L p)
  let below (p : ι) := extrudedRegion i start (front p) (A p).carrier.finsetCells
  let physical (p : ι) := extrudedRegion i (start + (front p : ℤ)) (len p) (A p).footprint.finsetCells
  let G (p : ι) := extrudedRegion i start (front p) (A p).gTerminal
  let F (p : ι) := extrudedRegion i start (front p + len p) (A p).footprint.finsetCells
  have hLocal (p : ι) (hp : p ∈ ports) :
      FiniteRegionTiling P (below p) ∧ Disjoint (below p) (physical p) ∧ Disjoint (G p) (F p) ∧
        below p ∪ physical p = G p ∪ F p :=
    hFill M hM i (anchor p) (reverse p) (f p) (L p) start (front p) (len p)
      (hL p hp) (hPer p hp) (hWidth p hp).1 (hWidth p hp).2
  have hPart (p : ι) (hp : p ∈ ports) : (A p).Partitions :=
    openCornerArenas_partitions (anchor p) (reverse p) (f p) (L p) (hL p hp)
  have hOnFoot (p : ι) (hp : p ∈ ports) {s : ℤ} {n : ℕ} {u : Site 4}
      (hu : u ∈ extrudedRegion i s n (A p).footprint.finsetCells) :
      Fin.removeNth i u ∈ (A p).carrier.finsetCells :=
    (hPart p hp).footprint_inCarrier ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2
  have hOnG (p : ι) (hp : p ∈ ports) {u : Site 4} (hu : u ∈ G p) :
      Fin.removeNth i u ∈ (A p).carrier.finsetCells := by
    have ht := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2
    rw [(hPart p hp).gTerminal_eq] at ht
    exact (Finset.mem_sdiff.mp ht).1
  change FiniteRegionTiling P (ports.biUnion below) ∧
    Disjoint (ports.biUnion below) (ports.biUnion physical) ∧ Disjoint (ports.biUnion G) (ports.biUnion F) ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply FiniteRegionTiling.biUnion
    · intro p hp q hq hne
      apply Finset.disjoint_left.mpr
      intro u hu hv
      exact Finset.disjoint_left.mp (hDisj hp hq hne)
        ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2
    · exact fun p hp => (hLocal p hp).1
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    by_cases he : p = q
    · subst q
      exact Finset.disjoint_left.mp (hLocal p hp).2.1 hu hv
    · exact Finset.disjoint_left.mp (hDisj hp hq he)
        ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2 (hOnFoot q hq hv)
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    by_cases he : p = q
    · subst q
      exact Finset.disjoint_left.mp (hLocal p hp).2.2.1 hu hv
    · exact Finset.disjoint_left.mp (hDisj hp hq he) (hOnG p hp hu) (hOnFoot q hq hv)
  · change ports.biUnion below ∪ ports.biUnion physical = ports.biUnion G ∪ ports.biUnion F
    rw [← Finset.biUnion_union, ← Finset.biUnion_union]
    exact Finset.biUnion_congr rfl (fun p hp => (hLocal p hp).2.2.2)

/-- An ending hole contributes its F rectangle. A starting hole
contributes its two disjoint G rectangles. Empty holes contribute nothing. -/
def openCornerEndpointTags {ι : Type*} (ports : Finset ι)
    (level : ι → ℤ) (len : ι → ℕ) (z : ℤ) : Finset (ι × Fin 3) :=
  (ports.product Finset.univ).filter fun p =>
    0 < len p.1 ∧ if p.2 = 0 then level p.1 + (len p.1 : ℤ) = z else level p.1 = z

theorem openCornerEndpointTags_card {ι : Type*} (ports : Finset ι)
    (level : ι → ℤ) (len : ι → ℕ) (z : ℤ) :
    (openCornerEndpointTags ports level len z).card ≤ ports.card * 3 := by
  unfold openCornerEndpointTags
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The actual three-rectangle terminal list is disjoint and its union
is exactly the sum of the ending F and starting G regions. -/
theorem openCornerEndpointTags_exact {ι : Type*} (ports : Finset ι) (A : ι → OpenCornerArenas)
    (level : ι → ℤ) (len : ι → ℕ) (z : ℤ)
    (hPart : ∀ p ∈ ports, (A p).Partitions)
    (hDisj : (ports : Set ι).PairwiseDisjoint (fun p => (A p).carrier.finsetCells)) :
    let tags := openCornerEndpointTags ports level len z
    let box := fun t : ι × Fin 3 => ((A t.1).terminalBoxes t.2).finsetCells
    let ending := (ports.filter fun p => level p + (len p : ℤ) = z ∧ 0 < len p).biUnion
      (fun p => (A p).footprint.finsetCells)
    let starting := (ports.filter fun p => level p = z ∧ 0 < len p).biUnion
      (fun p => (A p).gTerminal)
    (tags : Set (ι × Fin 3)).PairwiseDisjoint box ∧ tags.biUnion box = ending ∪ starting ∧
      Disjoint ending starting := by
  classical
  let tags := openCornerEndpointTags ports level len z
  let box (t : ι × Fin 3) := ((A t.1).terminalBoxes t.2).finsetCells
  let finish := ports.filter fun p => level p + (len p : ℤ) = z ∧ 0 < len p
  let begin := ports.filter fun p => level p = z ∧ 0 < len p
  have htag (p : ι) (k : Fin 3) :
      (p, k) ∈ tags ↔ p ∈ ports ∧ 0 < len p ∧
        (if k = 0 then level p + (len p : ℤ) = z else level p = z) := by
    simp [tags, openCornerEndpointTags]
  have hG (p : ι) (hp : p ∈ ports) : (A p).gTerminal ⊆ (A p).carrier.finsetCells := by
    rw [(hPart p hp).gTerminal_eq]
    exact Finset.sdiff_subset
  have hSub (p : ι) (hp : p ∈ ports) (k : Fin 3) : box (p, k) ⊆ (A p).carrier.finsetCells := by
    fin_cases k
    · exact (hPart p hp).footprint_inCarrier
    · exact Finset.subset_union_left.trans (hG p hp)
    · exact Finset.subset_union_right.trans (hG p hp)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, k⟩ hp ⟨q, j⟩ hq hne
    have hp' := (htag p k).mp hp
    have hq' := (htag q j).mp hq
    by_cases he : p = q
    · subst q
      exact (hPart p hp'.1).terminalBoxes_disjoint trivial trivial (fun h => hne (by cases h; rfl))
    · exact (hDisj hp'.1 hq'.1 he).mono (hSub p hp'.1 k) (hSub q hq'.1 j)
  · change tags.biUnion box = finish.biUnion _ ∪ begin.biUnion _
    ext u
    constructor
    · intro hu
      obtain ⟨⟨p, k⟩, hp, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hP, hLen, he⟩ := (htag p k).mp hp
      fin_cases k
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨hP, by simpa using he, hLen⟩, hu⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨hP, by simpa using he, hLen⟩, Finset.mem_union_left _ hu⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨hP, by simpa using he, hLen⟩, Finset.mem_union_right _ hu⟩)
    · intro hu
      rcases Finset.mem_union.mp hu with he | hs
      · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp he
        obtain ⟨hp', hTime, hLen⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_biUnion.mpr ⟨(p, 0), (htag p 0).mpr ⟨hp', hLen, by simpa using hTime⟩, hu⟩
      · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hs
        obtain ⟨hp', hTime, hLen⟩ := Finset.mem_filter.mp hp
        rcases Finset.mem_union.mp hu with hu | hu
        · exact Finset.mem_biUnion.mpr ⟨(p, 1), (htag p 1).mpr ⟨hp', hLen, by simpa using hTime⟩, hu⟩
        · exact Finset.mem_biUnion.mpr ⟨(p, 2), (htag p 2).mpr ⟨hp', hLen, by simpa using hTime⟩, hu⟩
  · change Disjoint (finish.biUnion _) (begin.biUnion _)
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    have hp' := (Finset.mem_filter.mp hp).1
    have hq' := (Finset.mem_filter.mp hq).1
    by_cases he : p = q
    · subst q
      have h := (hPart p hp').gTerminal_eq ▸ hv
      exact (Finset.mem_sdiff.mp h).2 hu
    · exact Finset.disjoint_left.mp (hDisj hp' hq' he) ((hPart p hp').footprint_inCarrier hu) (hG q hq' hv)

/-- The projected event equation applies to the actual rectangular
terminal family, including both G slabs rather than a nominal G atom. -/
theorem openCornerEndpointTags_projectedNeutral {ι : Type*} (P : Finset (Box 4)) (i : Fin 4)
    (ports : Finset ι) (A : ι → OpenCornerArenas) (level : ι → ℤ) (len : ι → ℕ)
    (base : Finset (Site 3)) (start z : ℤ) (height : ℕ)
    (hPart : ∀ p ∈ ports, (A p).Partitions)
    (hDisj : (ports : Set ι).PairwiseDisjoint (fun p => (A p).carrier.finsetCells))
    (hNeutral : ∀ p ∈ ports, finiteRegionCharge (deleteAxisPalette P i) (A p).carrier.finsetCells = 0)
    (hSub : ports.biUnion (fun p => extrudedRegion i (level p) (len p) (A p).footprint.finsetCells) ⊆
      extrudedRegion i start height base)
    (hZero : finiteRegionCharge P (extrudedRegion i start height base \
      ports.biUnion (fun p => extrudedRegion i (level p) (len p) (A p).footprint.finsetCells)) = 0)
    (hz : start < z ∧ z < start + (height : ℤ)) :
    finiteRegionCharge (deleteAxisPalette P i) ((openCornerEndpointTags ports level len z).biUnion
      (fun t => ((A t.1).terminalBoxes t.2).finsetCells)) = 0 := by
  let Q := deleteAxisPalette P i
  let F (p : ι) := (A p).footprint.finsetCells
  let C (p : ι) := (A p).carrier.finsetCells
  let G (p : ι) := (A p).gTerminal
  let ending := ports.filter fun p => level p + (len p : ℤ) = z ∧ 0 < len p
  let starting := ports.filter fun p => level p = z ∧ 0 < len p
  have hF (p : ι) (hp : p ∈ ports) : F p ⊆ C p := (hPart p hp).footprint_inCarrier
  have hG (p : ι) (hp : p ∈ ports) : G p ⊆ C p := by
    change (A p).gTerminal ⊆ (A p).carrier.finsetCells
    rw [(hPart p hp).gTerminal_eq]
    exact Finset.sdiff_subset
  have hHoles : (ports : Set ι).PairwiseDisjoint (fun p => extrudedRegion i (level p) (len p) (F p)) := by
    intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hDisj hp hq hne)
      (hF p hp ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2)
      (hF q hq ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2)
  have hb := projectedEvent_prefixCharges_eq_zero P i start z height base ports level len F C
    hHoles hSub hZero hz (fun p hp _ _ => ⟨hF p hp, hNeutral p hp⟩)
  have hEq : (∑ p ∈ starting, finiteRegionCharge Q (C p \ F p)) =
      ∑ p ∈ starting, finiteRegionCharge Q (G p) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [show G p = C p \ F p from (hPart p (Finset.mem_filter.mp hp).1).gTerminal_eq]
  change (∑ p ∈ ending, finiteRegionCharge Q (F p)) + (∑ p ∈ starting, finiteRegionCharge Q (C p \ F p)) = 0 at hb
  rw [hEq] at hb
  obtain ⟨_, hCover, hSep⟩ := openCornerEndpointTags_exact ports A level len z hPart hDisj
  have hEnd : finiteRegionCharge Q (ending.biUnion F) = ∑ p ∈ ending, finiteRegionCharge Q (F p) := by
    unfold finiteRegionCharge
    apply Finset.sum_biUnion
    intro p hp q hq hne
    have hp' := (Finset.mem_filter.mp hp).1
    have hq' := (Finset.mem_filter.mp hq).1
    exact (hDisj hp' hq' hne).mono (hF p hp') (hF q hq')
  have hStart : finiteRegionCharge Q (starting.biUnion G) = ∑ p ∈ starting, finiteRegionCharge Q (G p) := by
    unfold finiteRegionCharge
    apply Finset.sum_biUnion
    intro p hp q hq hne
    have hp' := (Finset.mem_filter.mp hp).1
    have hq' := (Finset.mem_filter.mp hq).1
    exact (hDisj hp' hq' hne).mono (hG p hp') (hG q hq')
  rw [hCover]
  change finiteRegionCharge Q (ending.biUnion F ∪ starting.biUnion G) = 0
  rw [finiteRegionCharge_union Q _ _ hSep, hEnd, hStart]
  exact hb

/-- The endpoint terminal family in the exact `Fin n` input format
used by the bounded output-array catalogue. -/
theorem openCornerEndpointTags_finiteCatalogue {ι : Type*} (ports : Finset ι)
    (A : ι → OpenCornerArenas) (level : ι → ℤ) (len : ι → ℕ) (z : ℤ)
    (hPart : ∀ p ∈ ports, (A p).Partitions)
    (hDisj : (ports : Set ι).PairwiseDisjoint (fun p => (A p).carrier.finsetCells)) :
    ∃ n ≤ ports.card * 3, ∃ B : Fin n → HalfOpenLatticeBox 3,
      (Set.univ : Set (Fin n)).PairwiseDisjoint (fun k => (B k).finsetCells) ∧
      (Finset.univ : Finset (Fin n)).biUnion (fun k => (B k).finsetCells) =
        (openCornerEndpointTags ports level len z).biUnion (fun t => ((A t.1).terminalBoxes t.2).finsetCells) := by
  classical
  let tags := openCornerEndpointTags ports level len z
  let e : Fin tags.card ≃ ↥tags := (Fintype.equivFinOfCardEq (Fintype.card_coe tags)).symm
  let B (k : Fin tags.card) := (A (e k).val.1).terminalBoxes (e k).val.2
  obtain ⟨hPair, _, _⟩ := openCornerEndpointTags_exact ports A level len z hPart hDisj
  refine ⟨tags.card, openCornerEndpointTags_card ports level len z, B, ?_, ?_⟩
  · intro k _ j _ hne
    exact hPair (e k).property (e j).property (fun h => hne (e.injective (Subtype.ext h)))
  · ext u
    constructor
    · intro hu
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨(e k).val, (e k).property, hk⟩
    · intro hu
      obtain ⟨k, hk, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨j, hj⟩ := e.surjective ⟨k, hk⟩
      have he : B j = (A k.1).terminalBoxes k.2 := by simp [B, hj]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, he.symm ▸ hu⟩

/-- Construct the actual local geometry from a physical footprint in a
wide ambient base, choosing the periodic lengths and all inward signs. -/
theorem exists_openCornerArenas_from_footprint (M : ℕ+) (B F : HalfOpenLatticeBox 3)
    (f : Fin 3 → ℕ) (margin : ℕ) (hMargin : 0 < margin)
    (hNest : F.IsNestedIn B) (hF : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hRoom : ∀ j, 2 * (openCornerReach f (fun k => f k + margin + M) j : ℤ) - (f j : ℤ) ≤
      B.upper j - B.lower j) :
    ∃ (L : Fin 3 → ℕ) (reverse : Fin 3 → Bool),
      let anchor := openCornerAnchor F reverse
      let A := openCornerArenas anchor reverse f L
      (∀ j, (M : ℕ) ∣ L j ∧ f j + margin ≤ L j ∧ L j < f j + margin + M) ∧
      A.footprint = F ∧ A.Partitions ∧
      (openCornerHull anchor reverse (openCornerReach f L)).IsNestedIn B ∧
      A.carrier.finsetCells ⊆ B.finsetCells ∧ A.fArena.finsetCells ⊆ B.finsetCells ∧
      A.gArena ⊆ B.finsetCells ∧
      (∀ j, F.lower j = B.lower j → reverse j = false) ∧
      (∀ j, F.upper j = B.upper j → reverse j = true) := by
  obtain ⟨L, hLen⟩ := exists_openCorner_periodicLengths M f margin
  have hGrow (j : Fin 3) : f j < L j := by have := (hLen j).2.1; omega
  have hReach (j : Fin 3) : f j < openCornerReach f L j := by
    fin_cases j
    · exact hGrow 0
    · change f 1 < L 1 + f 1
      have := hGrow 1
      omega
    · exact hGrow 2
  have hReachBound (j : Fin 3) : openCornerReach f L j ≤ openCornerReach f (fun k => f k + margin + M) j := by
    fin_cases j
    · exact (hLen 0).2.2.le
    · exact Nat.add_le_add_right (hLen 1).2.2.le (f 1)
    · exact (hLen 2).2.2.le
  have hRoom' (j : Fin 3) : 2 * (openCornerReach f L j : ℤ) - (f j : ℤ) ≤ B.upper j - B.lower j := by
    have ha := Int.ofNat_le.mpr (hReachBound j)
    have hb := hRoom j
    omega
  obtain ⟨reverse, hHull, hLower, hUpper⟩ :=
    exists_openCorner_inward_hull B F f (openCornerReach f L) hNest hF hReach hRoom'
  have hBase : ∀ j, f j ≤ L j := fun j => (hGrow j).le
  obtain ⟨hC, hFA, hGA⟩ := openCornerArenas_hull_cover (openCornerAnchor F reverse) reverse f L hBase
  exact ⟨L, reverse, hLen, openCornerArenas_recovers_footprint F reverse f L hF,
    openCornerArenas_partitions _ reverse f L hBase, hHull,
    hC.trans hHull.finsetCells_subset, hFA.trans hHull.finsetCells_subset, hGA.trans hHull.finsetCells_subset,
    hLower, hUpper⟩

/-- In particular the original projected palette makes the two-side
carrier and both local arenas neutral, supplying the endpoint equation. -/
theorem openCornerArenas_projectedNeutral {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (i : Fin 4)
    (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) (hPeriod : ∀ j, (M : ℕ) ∣ L j) :
    let Q := deleteAxisPalette P i
    let A := openCornerArenas anchor reverse f L
    finiteRegionCharge Q A.carrier.finsetCells = 0 ∧ finiteRegionCharge Q A.fArena.finsetCells = 0 ∧
      finiteRegionCharge Q A.gArena = 0 ∧
      finiteRegionCharge Q A.gTerminal = -finiteRegionCharge Q A.footprint.finsetCells := by
  apply openCornerArenas_neutral M _ anchor reverse f L hL hPeriod
  intro j
  apply (hP.deleteAxisPalette i).singleAxisCharge_eq_zero j M
  intro R hR k
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
  exact hM S hS (i.succAbove k)

end ContinuousRectangleTilings

