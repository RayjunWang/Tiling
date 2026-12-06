import Theorems.RectangleTilingsFlexibleLateCapCollar
import Theorems.RectangleTilingsSpacedPeriodicEnclosures
import Theorems.RectangleTilingsTwoPeriodicCapAnnulus
import Theorems.RectangleTilingsAuxiliaryPrimitiveBoundary
import Theorems.RectangleTilingsCapWideEarlyCutoff

/-! The positive collar layer has a finite outlet catalogue indexed by
the actual emitting owners and their nonempty literal faces. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StationaryColumnCollar
open scoped Classical

variable {ι : Type} {I : Finset ι} {B : HalfOpenLatticeBox 3} {X : ι → HalfOpenLatticeBox 3}
  {fixed : Fin 3 → Finset ℤ} {M : ℕ+} {margin spacing budget : ℕ}
  (R : SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget)

abbrev SpacedPeriodicEnclosureRoster.CollarKey (emitting : ι → Bool) :=
  Σ p : ↥(I.filter fun q => emitting q = true), ↥(availableFaces (R.outer p.val) (X p.val))

abbrev SpacedPeriodicEnclosureRoster.collarLayer (movie : Fin 4) (start : ℤ) (height : ℕ) :=
  Finset.univ.biUnion (fun p : ↥I =>
    extrudedRegion movie start height ((R.outer p.val).finsetCells \ (X p.val).finsetCells))

theorem SpacedPeriodicEnclosureRoster.collarKey_card_le (emitting : ι → Bool) :
    Fintype.card (R.CollarKey emitting) ≤ 6 * I.card := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _p : ↥(I.filter fun q => emitting q = true), 6 :=
      Finset.sum_le_sum (fun p _ => Fintype.card_coe _ ▸ availableFaces_card_le _ _)
    _ = 6 * (I.filter fun q => emitting q = true).card := by simp [Nat.mul_comm]
    _ ≤ 6 * I.card := Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)

theorem SpacedPeriodicEnclosureRoster.exists_positive_spacedCapCollarCatalogue_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    {C : ℕ} (hC : 0 < C) (emit : PrimitiveCapOutletEmitter P M C) :
    ∀ (emitting : ι → Bool) (movie : Fin 4) (start : ℤ) (height early late : ℕ),
    let cutoff := capWideEarlyCutoff hP M hM hC emit
    max cutoff (2 * C + (M : ℕ)) ≤ height →
    (∀ p ∈ I, ∀ j, (cutoff : ℤ) ≤ (X p).upper j - (X p).lower j) →
    (∀ p ∈ I, emitting p = true → ∀ j,
      2 * (max early C : ℕ) + 2 * (C : ℤ) + 2 * (M : ℤ) ≤ (X p).upper j - (X p).lower j) →
    (∀ p ∈ I, emitting p = true → ∀ j, ∃ b : Bool, (j, b) ∈ availableFaces (R.outer p) (X p)) →
    (∀ p ∈ I, emitting p = false → ∃ i j : Fin 3, i ≠ j ∧
      (M : ℤ) ∣ (X p).upper i - (X p).lower i ∧ (M : ℤ) ∣ (X p).upper j - (X p).lower j) →
    (I : Set ι).Pairwise (fun p q => (R.outer p).SeparatedBy (R.outer q) (late : ℤ)) →
    max (cutoff : ℤ) (3 * (max late (max early C) : ℕ) + 4 * (C : ℤ) + 4 * (M : ℤ)) ≤ (margin : ℤ) →
    ∃ Q : R.CollarKey emitting → HalfOpenLatticeBox 4,
      (∀ f, let p := f.1.val
        let n := f.2.val.1
        let i := movie.succAbove n
        let a := annularGridInterval (R.outer p) (X p) n (some f.2.val.2)
        (Q f).lower i = a.1 ∧ (Q f).upper i = a.2 ∧ (margin : ℤ) ≤ (Q f).upper i - (Q f).lower i ∧
        (M : ℤ) ∣ (Q f).upper i - (Q f).lower i ∧ (Q f).upper movie = start + (height : ℤ) ∧
        (∀ j ≠ i, (C : ℤ) ≤ (Q f).upper j - (Q f).lower j ∧ (Q f).upper j - (Q f).lower j < (C : ℤ) + (M : ℤ))) ∧
      (∀ f j, j ≠ f.2.val.1 → (R.outer f.1.val).lower j + (early : ℤ) ≤ (Q f).lower (movie.succAbove j) ∧
        (Q f).upper (movie.succAbove j) + (early : ℤ) ≤ (R.outer f.1.val).upper j) ∧
      (∀ f, let j := nextAxis f.2.val.1
        (R.outer f.1.val).lower j + (late : ℤ) ≤ (Q f).lower (movie.succAbove j) ∧
        (Q f).upper (movie.succAbove j) + (late : ℤ) ≤ (R.outer f.1.val).upper j) ∧
      (∀ f, (projectedLatticeBox (Q f) movie).IsNestedIn (R.outer f.1.val)) ∧
      (∀ f p, p ∈ I → (projectedLatticeBox (Q f) movie).SeparatedBy (X p) (late : ℤ)) ∧
      Pairwise (fun p q => (projectedLatticeBox (Q p) movie).SeparatedBy (projectedLatticeBox (Q q) movie) (late : ℤ)) ∧
      Finset.univ.biUnion (fun f => (Q f).finsetCells) ⊆ R.collarLayer movie start height ∧
      FiniteRegionTiling P (R.collarLayer movie start height \ Finset.univ.biUnion (fun f => (Q f).finsetCells)) := by
  let a := (exists_flexibleLateCapCollar_four hP M hM hC emit).choose
  let make := (exists_flexibleLateCapCollar_four hP M hM hC emit).choose_spec
  let b := (hP.exists_positive_twoPeriodicCapAnnulus_four M hM).choose
  let neutral := (hP.exists_positive_twoPeriodicCapAnnulus_four M hM).choose_spec
  intro emitting movie start height early late d hTime hStock hThin hFace hNeutral hPair hMargin
  let J := I.filter fun p => emitting p = true
  let owner (p : ↥J) : ↥I := ⟨p.val, (Finset.mem_filter.mp p.property).1⟩
  let room (p : ↥I) := extrudedRegion movie start height ((R.outer p.val).finsetCells \ (X p.val).finsetCells)
  have hGap (p : ι) (hp : p ∈ I) (j : Fin 3) (face : Bool) :
      let x := annularGridInterval (R.outer p) (X p) j (some face)
      x.2 - x.1 = 0 ∨ (margin : ℤ) ≤ x.2 - x.1 ∧ (M : ℤ) ∣ x.2 - x.1 := by
    cases face
    · rcases R.lower_pad p hp j with h | h
      · exact Or.inl (by simp [annularGridInterval, h.1, h.2])
      · exact Or.inr h
    · rcases R.upper_pad p hp j with h | h
      · exact Or.inl (by simp [annularGridInterval, h.1, h.2])
      · exact Or.inr h
  have hMarginA : max (a : ℤ) (3 * (max late (max early C) : ℕ) + 4 * (C : ℤ) + 4 * (M : ℤ)) ≤ (margin : ℤ) :=
    (max_le_max (Int.ofNat_le.mpr (le_max_left _ _)) le_rfl).trans hMargin
  have hA (p : ↥J) := make (R.outer p.val) (X p.val) early late movie start height margin
    (R.enclosed p.val (owner p).property).1
    ((max_le_max (le_max_left _ _) le_rfl).trans hTime)
    (fun j => (Int.ofNat_le.mpr (le_max_left _ _)).trans (hStock p.val (owner p).property j))
    (hThin p.val (owner p).property (Finset.mem_filter.mp p.property).2)
    (hGap p.val (owner p).property)
    (hFace p.val (owner p).property (Finset.mem_filter.mp p.property).2) hMarginA
  choose box hBox hEarly hLate hOwn hLocal _ _ hBoxSub hBoxTile using hA
  let Q (f : R.CollarKey emitting) := box f.1 f.2
  have hPiece (f : R.CollarKey emitting) : (Q f).finsetCells ⊆ room (owner f.1) :=
    (Finset.subset_biUnion_of_mem (fun g => (box f.1 g).finsetCells) (Finset.mem_univ f.2)).trans (hBoxSub f.1)
  have hNested (f : R.CollarKey emitting) : (projectedLatticeBox (Q f) movie).IsNestedIn (R.outer f.1.val) := by
    have h := hBox f.1 f.2
    have hNe : movie ≠ movie.succAbove f.2.val.1 := Ne.symm (Fin.succAbove_ne _ _)
    have hTimePos : (Q f).lower movie < (Q f).upper movie :=
      sub_pos.mp ((Int.ofNat_lt.mpr hC).trans_le (h.2.2.2.2.2 movie hNe).1)
    have hContain := projectedLatticeBox_cells_subset_of_extruded movie start height _ hTimePos (hPiece f)
    apply HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset _ (hContain.trans Finset.sdiff_subset)
    intro j
    change (Q f).lower (movie.succAbove j) < (Q f).upper (movie.succAbove j)
    by_cases hj : j = f.2.val.1
    · rw [hj]
      have hM' := (le_max_right (a : ℤ) (3 * (max late (max early C) : ℕ) + 4 * (C : ℤ) + 4 * (M : ℤ))).trans hMarginA
      have hm : (0 : ℤ) < M := Int.ofNat_lt.mpr M.pos
      have hw := h.2.2.1
      change (margin : ℤ) ≤ (Q f).upper (movie.succAbove f.2.val.1) - (Q f).lower (movie.succAbove f.2.val.1) at hw
      omega
    · exact sub_pos.mp ((Int.ofNat_lt.mpr hC).trans_le
        (h.2.2.2.2.2 _ (fun he => hj (Fin.succAbove_right_injective he))).1)
  have hSubBox {V W V' W' : HalfOpenLatticeBox 3} (h : V.SeparatedBy W (late : ℤ))
      (hV : V'.IsNestedIn V) (hW : W'.IsNestedIn W) : V'.SeparatedBy W' (late : ℤ) := by
    obtain ⟨j, hj | hj⟩ := h
    · have hv := (hV j).2.2
      have hw := (hW j).1
      exact ⟨j, Or.inl (by omega)⟩
    · have hv := (hV j).1
      have hw := (hW j).2.2
      exact ⟨j, Or.inr (by omega)⟩
  have hCross (f : R.CollarKey emitting) (p : ι) (hp : p ∈ I) :
      (projectedLatticeBox (Q f) movie).SeparatedBy (X p) (late : ℤ) := by
    by_cases he : f.1.val = p
    · subst p
      exact hOwn f.1 f.2
    · exact hSubBox (hPair (owner f.1).property hp he) (hNested f) (R.enclosed p hp).1
  have hAllPair : Pairwise (fun f g : R.CollarKey emitting =>
      (projectedLatticeBox (Q f) movie).SeparatedBy (projectedLatticeBox (Q g) movie) (late : ℤ)) := by
    intro f g hne
    rcases f with ⟨p, s⟩
    rcases g with ⟨q, t⟩
    by_cases eq : p = q
    · subst q
      exact hLocal p (fun he : s = t => hne (by cases he; rfl))
    · exact hSubBox (hPair (owner p).property (owner q).property (fun he => eq (Subtype.ext he)))
        (hNested ⟨p, s⟩) (hNested ⟨q, t⟩)
  let sources := Finset.univ.biUnion (fun f => (Q f).finsetCells)
  have hSource : sources ⊆ R.collarLayer movie start height := Finset.biUnion_subset.mpr fun f _ =>
    (hPiece f).trans (Finset.subset_biUnion_of_mem room (Finset.mem_univ (owner f.1)))
  refine ⟨Q, fun f => hBox f.1 f.2, fun f => hEarly f.1 f.2, fun f => hLate f.1 f.2,
    hNested, hCross, hAllPair, hSource, ?_⟩
  let group (p : ↥I) (hp : emitting p.val = true) : ↥J := ⟨p.val, Finset.mem_filter.mpr ⟨p.property, hp⟩⟩
  let stock (p : ↥I) : Finset (Site 4) :=
    if hp : emitting p.val = true then Finset.univ.biUnion (fun f => (box (group p hp) f).finsetCells) else ∅
  have hGroup (p : ↥J) : group (owner p) (Finset.mem_filter.mp p.property).2 = p := Subtype.ext rfl
  have hStockSub (p : ↥I) : stock p ⊆ room p := by
    by_cases hp : emitting p.val = true
    · rw [show stock p = _ from dif_pos hp]
      exact hBoxSub (group p hp)
    · simpa only [stock, dif_neg hp] using Finset.empty_subset (room p)
  have hRoomPair : Pairwise fun p q : ↥I => Disjoint (room p) (room q) := by
    intro p q hn
    apply extrudedRegion_disjoint
    exact ((hPair p.property q.property (fun he => hn (Subtype.ext he))).disjoint_finsetCells
      (Int.natCast_nonneg _)).mono Finset.sdiff_subset Finset.sdiff_subset
  have hTile (p : ↥I) : FiniteRegionTiling P (room p \ stock p) := by
    cases h : emitting p.val
    · have he : emitting p.val ≠ true := by rw [h]; decide
      rw [show stock p = ∅ from dif_neg he, Finset.sdiff_empty]
      obtain ⟨i, j, hij, hi, hj⟩ := hNeutral p.val p.property h
      apply neutral movie start height (R.outer p.val) (X p.val) i j
        ((le_max_right _ _).trans ((le_max_left _ _).trans hTime)) hij (R.enclosed p.val p.property).1
        (fun k => (Int.ofNat_le.mpr (le_max_right _ _)).trans (hStock p.val p.property k))
      · intro k f
        have hd : (d : ℤ) ≤ margin := (le_max_left (d : ℤ) _).trans hMargin
        exact (hGap p.val p.property k f).imp_right (fun hh =>
          ((Int.ofNat_le.mpr (le_max_right a b)).trans hd).trans hh.1)
      · intro k hk c
        cases c with
        | none =>
          rcases hk with rfl | rfl
          · exact hi
          · exact hj
        | some f =>
          rcases hGap p.val p.property k f with hz | hPer
          · dsimp only at hz ⊢
            rw [hz]
            exact dvd_zero _
          · exact hPer.2
    · rw [show stock p = _ from dif_pos h]
      exact hBoxTile (group p h)
  have hStocks : (Finset.univ.biUnion stock) = sources := by
    ext u
    simp only [sources, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hu⟩
      by_cases he : emitting p.val = true
      · rw [show stock p = _ from dif_pos he] at hu
        obtain ⟨f, _, hf⟩ := Finset.mem_biUnion.mp hu
        exact ⟨⟨group p he, f⟩, hf⟩
      · simp only [stock, dif_neg he, Finset.notMem_empty] at hu
    · rintro ⟨⟨p, f⟩, hu⟩
      refine ⟨owner p, ?_⟩
      rw [show stock (owner p) = _ from dif_pos (Finset.mem_filter.mp p.property).2, hGroup]
      exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, hu⟩
  have hRead : (Finset.univ.biUnion fun p : ↥I => room p \ stock p) =
      R.collarLayer movie start height \ sources := by
    rw [← hStocks]
    change (Finset.univ.biUnion fun p : ↥I => room p \ stock p) =
      Finset.univ.biUnion room \ Finset.univ.biUnion stock
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨p, hu, hn⟩
      refine ⟨⟨p, hu⟩, ?_⟩
      rintro ⟨q, hq⟩
      by_cases he : p = q
      · exact hn (he.symm ▸ hq)
      · exact Finset.disjoint_left.mp (hRoomPair he) hu (hStockSub q hq)
    · rintro ⟨⟨p, hu⟩, hn⟩
      exact ⟨p, hu, fun he => hn ⟨p, he⟩⟩
  rw [← hRead]
  exact FiniteRegionTiling.biUnion Finset.univ _
    (fun _ _ _ _ hne => (hRoomPair hne).mono Finset.sdiff_subset Finset.sdiff_subset) (fun p _ => hTile p)

end ContinuousRectangleTilings
