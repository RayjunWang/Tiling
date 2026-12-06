import Theorems.RectangleTilingsDiagonalFootprintPlacement
import Theorems.RectangleTilingsStationaryArrayHold
import Theorems.RectangleTilingsNativeForeignClearance

/-! Select the actual cap atoms in the prescribed shared room before
choosing their outer lattice enclosures. The number and scale of the
literal arrays both precede the late outlet separation. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

def capArraySelectionBound {P : Finset (Box 4)} (M : ℕ+) (movie : Fin 4)
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)) (capCount : ℕ) : ℕ :=
  (exists_uniform_outerCapArrays_diagonal_in_room.{0} M movie hM capCount).choose

structure SelectedCapArrayStock {P : Finset (Box 4)} (M : ℕ+) (movie : Fin 4)
    (scale height gap countBound : ℕ) (room : HalfOpenLatticeBox 3) (core : Finset (Site 3)) where
  count : ℕ
  count_le : count ≤ countBound
  atom : Fin count → Atom P
  boundary : ArrayBoundary P movie scale
  exactAtom : ∀ q : Fin count, ((atom q).tile, (atom q).anchor) ∈ boundary.carriers ∧ boundary.atom ((atom q).tile, (atom q).anchor) = atom q
  exhaust : ∀ p ∈ boundary.carriers, ∃ q, boundary.atom p = atom q
  arrayCount : boundary.carriers.card ≤ countBound
  height_eq : ∀ p ∈ boundary.carriers, boundary.height p = height
  inset : ∀ q j, room.lower j + (gap : ℤ) ≤ (arrayFootprint movie (atom q) scale).lower j ∧
    (arrayFootprint movie (atom q) scale).upper j + (gap : ℤ) ≤ room.upper j
  ordered : ∀ p q : Fin count, p.val < q.val → ∀ j, (arrayFootprint movie (atom p) scale).upper j + (gap : ℤ) ≤
    (arrayFootprint movie (atom q) scale).lower j
  support : (Finset.univ.biUnion fun q => (arrayFootprint movie (atom q) scale).finsetCells) = boundary.footprintSupport
  subset_core : boundary.footprintSupport ⊆ core
  neutral_complement : finiteRegionCharge (periodPalette M) (core \ boundary.footprintSupport) = 0

theorem selectActualCapArrayStock
    {P : Finset (Box 4)} (M : ℕ+) (movie : Fin 4)
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)) (capCount : ℕ)
    {ι : Type} (B : HalfOpenLatticeBox 3) (I : Finset ι) (hole : ι → HalfOpenLatticeBox 3)
    (hCount : I.card ≤ capCount) (hNest : ∀ p ∈ I, (hole p).IsNestedIn B)
    (hApart : (I : Set ι).PairwiseDisjoint fun p => (hole p).finsetCells)
    (scale height gap : ℕ) (hScale : 0 < scale) (hPhase : Nat.ModEq (M : ℕ) scale 1)
    (room : HalfOpenLatticeBox 3) :
    let core := B.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)
    let bound := capArraySelectionBound M movie hM capCount
    finiteRegionCharge (deleteAxisPalette P movie) core = 0 →
    (∀ j, (footprintPackingWidth (M : ℕ) scale gap bound : ℤ) ≤ room.upper j - room.lower j) →
    room.finsetCells ⊆ core →
    Nonempty (SelectedCapArrayStock (P := P) M movie scale height gap bound room core) := by
  intro core bound hZero hRoom hInside
  let select := exists_uniform_outerCapArrays_diagonal_in_room.{0} M movie hM capCount
  obtain ⟨n, hn, A, hHeight, hInset, hOrder, hCharge⟩ := select.choose_spec
    B I hole hCount hNest hApart hZero scale gap height room hPhase hRoom hInside
  let boxes (p : Fin n) := arrayFootprint movie (A p) scale
  have hPair : Pairwise fun p q : Fin n => (boxes p).SeparatedBy (boxes q) (gap : ℤ) := by
    intro p q hne
    have hne' : p.val ≠ q.val := fun he => hne (Fin.ext he)
    rcases lt_or_gt_of_ne hne' with h | h
    · exact ⟨0, Or.inl (hOrder p q h 0)⟩
    · exact ⟨0, Or.inr (hOrder q p h 0)⟩
  obtain ⟨U, hCard, hTo, _, _, hFrom⟩ := ArrayBoundary.exists_of_placed Finset.univ A hScale
    (fun _ _ _ _ hpq => (hPair hpq).disjoint_finsetCells (Int.natCast_nonneg _))
  have hRead : (Finset.univ.biUnion fun p => (boxes p).finsetCells) = U.footprintSupport := by
    ext x
    simp only [ArrayBoundary.footprintSupport, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨hp, he⟩ := hTo q (Finset.mem_univ q)
      exact ⟨((A q).tile, (A q).anchor), hp, by rw [he]; exact hq⟩
    · rintro ⟨p, hp, hx⟩
      obtain ⟨q, _, he⟩ := hFrom p hp
      exact ⟨q, by rw [he] at hx; exact hx⟩
  have hSub : U.footprintSupport ⊆ core := by
    rw [← hRead]
    apply Finset.biUnion_subset.mpr
    intro p _ x hx
    apply hInside
    apply (room.mem_finsetCells_iff x).mpr
    intro j
    have hm := hInset p j
    have hs := ((boxes p).mem_finsetCells_iff x).mp hx j
    change room.lower j + (gap : ℤ) ≤ (boxes p).lower j ∧ (boxes p).upper j + (gap : ℤ) ≤ room.upper j at hm
    have hg := Int.natCast_nonneg gap
    omega
  have hRest : finiteRegionCharge (periodPalette M) (core \ U.footprintSupport) = 0 := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub, ← hRead]
    exact sub_eq_zero.mpr hCharge.symm
  refine ⟨⟨n, hn, A, U, fun q => hTo q (Finset.mem_univ _), ?_, ?_, ?_, hInset, hOrder, hRead, hSub, hRest⟩⟩
  · intro p hp
    obtain ⟨q, _, he⟩ := hFrom p hp
    exact ⟨q, he⟩
  · exact hCard.trans_le (by simpa only [Finset.card_univ, Fintype.card_fin] using hn)
  · intro p hp
    obtain ⟨q, _, he⟩ := hFrom p hp
    exact (congrArg Atom.height he).trans (hHeight q)


namespace SelectedCapArrayStock

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {scale height gap countBound : ℕ} {room : HalfOpenLatticeBox 3} {core : Finset (Site 3)}
  (X : SelectedCapArrayStock (P := P) M movie scale height gap countBound room core)

theorem placed (p : ArrayCarrier P) (hp : p ∈ X.boundary.carriers) :
    (arrayFootprint movie (X.boundary.atom p) scale).IsNestedIn room := by
  obtain ⟨q, he⟩ := X.exhaust p hp
  rw [he]
  intro j
  have hm := X.inset q j
  have hGap : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
  exact ⟨by omega, arrayFootprint_ordered _ _ _ _, by omega⟩

theorem boundaryMargins (p : ArrayCarrier P) (hp : p ∈ X.boundary.carriers) (j : Fin 3) :
    room.lower j + (gap : ℤ) ≤ (arrayFootprint movie (X.boundary.atom p) scale).lower j ∧
    (arrayFootprint movie (X.boundary.atom p) scale).upper j + (gap : ℤ) ≤ room.upper j := by
  obtain ⟨q, he⟩ := X.exhaust p hp
  exact he ▸ X.inset q j

theorem boundaryPair :
    (X.boundary.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (X.boundary.atom p) scale).SeparatedBy
        (arrayFootprint movie (X.boundary.atom q) scale) (gap : ℤ) := by
  intro p hp q hq hne
  obtain ⟨a, ha⟩ := X.exhaust p hp
  obtain ⟨b, hb⟩ := X.exhaust q hq
  have hab : a.val ≠ b.val := by
    intro h
    have hAtoms := ha.trans ((congrArg X.atom (Fin.ext h)).trans hb.symm)
    exact hne (Prod.ext (congrArg Atom.tile hAtoms) (congrArg Atom.anchor hAtoms))
  rw [ha, hb]
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨0, Or.inl (X.ordered a b h 0)⟩
  · exact ⟨0, Or.inr (X.ordered b a h 0)⟩

end SelectedCapArrayStock

end ContinuousRectangleTilings.ProjectedArray
