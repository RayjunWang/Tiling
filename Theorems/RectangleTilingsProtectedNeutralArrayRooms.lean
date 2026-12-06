import Theorems.RectangleTilingsProtectedNeutralArrayBirth
import Theorems.RectangleTilingsGroupedArrayStreams

/-! Uniform protected birth rooms for all actual rows at once. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators Classical

structure ProtectedNeutralArrayRowFamily (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (scale C upper bound : ℕ) (G : ℤ) {κ : Type} [Fintype κ]
    (n : κ → ℕ) (a : ∀ q, Fin (n q) → Atom P) (B : κ → HalfOpenLatticeBox 3)
    (start : κ → ℤ) (k H : κ → ℕ) where
  array : κ → ArrayBoundary P movie scale
  ports : ∀ q, GroupedArrayTopExports P M movie upper bound (start q + (k q : ℤ)) (start q + (H q : ℤ))
    ((B q).finsetCells \ arrayRowBase movie scale (a q))
  count : ∀ q, (array q).carriers.card = n q
  atoms : ∀ q j, ((a q j).tile, (a q j).anchor) ∈ (array q).carriers ∧
    (array q).atom ((a q j).tile, (a q j).anchor) = a q j
  height : ∀ q p, p ∈ (array q).carriers → (array q).height p = k q
  positive : ∀ q, PositiveArrayStage (B q).finsetCells (ArrayBoundary.empty P movie scale) (array q)
    (ports q).region (start q) (H q)
  widths : ∀ q t j, j ≠ movie.succAbove ((ports q).cover.normal t) →
    (C : ℤ) ≤ ((ports q).box t).upper j - ((ports q).box t).lower j ∧
      ((ports q).box t).upper j - ((ports q).box t).lower j < (C : ℤ) + (M : ℤ)
  separated : Pairwise fun p q : Σ r : κ, Fin (ports r).cover.count =>
    (projectedLatticeBox ((ports p.1).box p.2) movie).SeparatedBy
      (projectedLatticeBox ((ports q.1).box q.2) movie) G
  port_count : Fintype.card (Σ q : κ, Fin (ports q).cover.count) ≤ Fintype.card κ * bound
  mapped_charge : ∀ q, regionChargeToArrayLaurent P M movie (finiteRegionCharge P (ports q).region) = 0

/-- Raw covers are constructed from the actual prescribed arrays. A
single joint protected selection then compiles every neutral row.
The processor floor is retained, and no port location or supplied
primitive cover is an input to this uniform theorem. -/
theorem exists_positiveProtectedNeutralArrayRows_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (floor : ℕ) (G : ℤ) (hG : 0 ≤ G) :
    ∃ C lower upper minScale : ℕ, 0 < C ∧ floor ≤ C ∧ 0 < lower ∧ 0 < upper ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ margin room bound : ℕ, 0 < margin ∧
    ∀ {κ : Type} [Fintype κ] (n : κ → ℕ) (a : ∀ q, Fin (n q) → Atom P)
      (B : κ → HalfOpenLatticeBox 3) (start : κ → ℤ) (k H : κ → ℕ),
    (∀ q, n q ≤ maxCount) → (∀ q j, (a q j).height = k q) →
    (∀ q, inventoryCharge M movie (indexedArrayInventory (a q)) = 0) →
    (∀ q, lower ≤ k q) → (∀ q, k q + upper ≤ H q) →
    (∀ q j, (room : ℤ) ≤ (B q).upper j - (B q).lower j) →
    (∀ q j, (M : ℤ) ∣ (B q).upper j - (B q).lower j) →
    (∀ q j t, (B q).lower t + (margin : ℤ) ≤ (arrayFootprint movie (a q j) scale).lower t ∧
      (arrayFootprint movie (a q j) scale).upper t + (margin : ℤ) ≤ (B q).upper t) →
    (∀ q, Pairwise fun j t => (arrayFootprint movie (a q j) scale).SeparatedBy
      (arrayFootprint movie (a q t) scale) (margin : ℤ)) →
    (Pairwise fun q r => Disjoint (B q).finsetCells (B r).finsetCells) →
    Nonempty (ProtectedNeutralArrayRowFamily P M movie scale C upper bound G n a B start k H) := by
  obtain ⟨C, upper, hC, hFloor, hUpper, exportRows⟩ := exists_jointProtectedRowExports_four_withFloor hP M hM movie floor G hG
  obtain ⟨lower, minScale, hLower, hMinScale, makeRaw⟩ := exists_rawPrescribedNeutralArrayRows_four hP M movie hM upper
  refine ⟨C, lower, upper, minScale, hC, hFloor, hLower, hUpper, hMinScale, ?_⟩
  intro scale hs hScale maxCount
  obtain ⟨margin, room, bound, hMargin, makeRaw⟩ := makeRaw scale hs hScale maxCount
  refine ⟨margin, room, bound, hMargin, ?_⟩
  intro κ _ n a B start k H hCount hHeight hZero hFront hRear hRoom hPeriod hInside hSep hRooms
  have hRaw (q : κ) := makeRaw (hCount q) (a q) (B q) (k q) (hHeight q) (hZero q) (hFront q)
    (hRoom q) (hPeriod q) (hInside q) (hSep q)
  choose raw hPrefix using hRaw
  have hScalePos : 0 < scale := hMinScale.trans_le hs
  have hk (q : κ) : k q ≤ H q := by have h := hRear q; omega
  have hRear' (q : κ) : upper ≤ H q - k q := by have h := hRear q; omega
  have hArrayInside (q : κ) (j : Fin (n q)) :
      (arrayFootprint movie (a q j) scale).finsetCells ⊆ (B q).finsetCells := by
    intro u hu
    apply ((B q).mem_finsetCells_iff u).mpr
    intro t
    have hh := ((arrayFootprint movie (a q j) scale).mem_finsetCells_iff u).mp hu t
    have hm := hInside q j t
    have hg := Int.natCast_nonneg margin
    omega
  have hPair (q : κ) : Pairwise fun j t => Disjoint (arrayFootprint movie (a q j) scale).finsetCells
      (arrayFootprint movie (a q t) scale).finsetCells :=
    fun _ _ hn => (hSep q hn).disjoint_finsetCells (Int.natCast_nonneg _)
  obtain ⟨A, R, hRows, hWidths, hSeparate, hPortCount⟩ := protectedNeutralArrayBirth_of_rawFamily exportRows n a B start k H raw
    hScalePos hHeight hk hRear' hRooms hArrayInside hPair (fun q => hPrefix q (start q))
  exact ⟨{
    array := A
    ports := R
    count q := (hRows q).1
    atoms q := (hRows q).2.1
    height q := (hRows q).2.2.1
    positive q := (hRows q).2.2.2
    widths := hWidths
    separated := hSeparate
    port_count := hPortCount
    mapped_charge q := (R q).mappedCharge_eq_zero }⟩

end ContinuousRectangleTilings.ProjectedArray
