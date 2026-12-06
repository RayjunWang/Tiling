import Theorems.RectangleTilingsOrdinaryHeldStationaryRegistry
import Theorems.RectangleTilingsPreselectedTransverseLanes
import Theorems.RectangleTilingsEventRecodingProjectedCharge
import Theorems.RectangleTilingsUniformPeriods

/-! Every address is a stationary obstacle during a birth. An unused
address has an empty literal reserve and an occupied address remembers
its one actual parked rod, with a positive projected complement. -/

set_option autoImplicit false
set_option maxHeartbeats 7600000
noncomputable section

namespace ContinuousRectangleTilings.PreselectedTransverseLanes

open LiteralCohortTags
open scoped Classical

def occupiedFootprint {M : ℕ+} {movie : Fin 4} (X : Option (PeriodicMovieClip M movie)) : Finset (Site 3) :=
  X.elim ∅ (fun R => R.footprint.finsetCells)

theorem exists_positiveFixedParkingBankAtlas_three {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {τ κ : Type} {mesh : ℕ+} {phase : Site 3} {B : HalfOpenLatticeBox 3}
      {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side guard margin : ℕ}
      (L : PreselectedTransverseLanes mesh phase B I J O side guard margin) (fat slack : ℕ)
      (clip : ↥(I.product (Finset.univ : Finset (Fin 3))) → Option (PeriodicMovieClip M movie)),
    let slot := ↥(I.product (Finset.univ : Finset (Fin 3)))
    let normal (p : slot) := p.val.2
    let box (p : slot) := L.box p.val
    minimum ≤ side → minimum ≤ slack → fat ≤ margin → 0 < margin → 0 < guard → (M : ℕ) ∣ side →
    (∀ j, (minimum : ℤ) ≤ B.upper j - B.lower j) →
    (∀ p X, clip p = some X → X.normal = normal p ∧ X.footprint.IsNestedIn (box p) ∧
      (∀ j, (minimum : ℤ) ≤ X.footprint.upper j - X.footprint.lower j) ∧
      (X.footprint.lower (normal p) = B.lower (normal p) ∨
        (minimum : ℤ) ≤ X.footprint.lower (normal p) - B.lower (normal p)) ∧
      (X.footprint.upper (normal p) = B.upper (normal p) ∨
        (minimum : ℤ) ≤ B.upper (normal p) - X.footprint.upper (normal p)) ∧
      (∀ j ≠ normal p, (box p).lower j + (slack : ℤ) ≤ X.footprint.lower j ∧
        X.footprint.upper j + (slack : ℤ) ≤ (box p).upper j)) →
    ∃ E : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase mesh fat (side + 2)
      (fun p => occupiedFootprint (clip p)) normal, E.box = box := by
  let Q := deleteAxisPalette P movie
  obtain ⟨annulus, hAnnulus, fillAnnulus⟩ := (hP.deleteAxisPalette movie).exists_largeHoleFiller_three
  obtain ⟨rectangle, fillRectangle⟩ := (hP.deleteAxisPalette movie).exists_periodicAxisBoxTiling_uniform_threshold_three
  let minimum := max annulus rectangle
  have ha : annulus ≤ minimum := le_max_left _ _
  have hb : rectangle ≤ minimum := le_max_right _ _
  refine ⟨minimum, hAnnulus.trans_le ha, ?_⟩
  intro M hM τ κ mesh phase B I J O side guard margin L fat slack clip slot normal box
    hSide hSlack hFat hMargin hGuard hPeriod hWide hClip
  have hQ (T : Box 3) (hT : T ∈ Q) (j : Fin 3) : (T j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hT
    exact hM R hR (movie.succAbove j)
  have hKey (p : slot) : p.val.1 ∈ I := (Finset.mem_product.mp p.property).1
  have hNest (p : slot) : (box p).IsNestedIn B := L.nested p.val (hKey p)
  have hShort (p : slot) (j : Fin 3) (hj : j ≠ normal p) : (box p).upper j - (box p).lower j = (side : ℤ) :=
    L.transverse_width p.val (hKey p) j hj
  have hSize (p : slot) (j : Fin 3) : (minimum : ℤ) ≤ (box p).upper j - (box p).lower j := by
    by_cases hj : j = normal p
    · subst j
      change (minimum : ℤ) ≤ (L.box p.val).upper p.val.2 - (L.box p.val).lower p.val.2
      rw [L.normal_lower p.val (hKey p), L.normal_upper p.val (hKey p)]
      exact hWide _
    · rw [hShort p j hj]
      exact Int.ofNat_le.mpr hSide
  have hTile (p : slot) : FiniteRegionTiling Q ((box p).finsetCells \ occupiedFootprint (clip p)) := by
    let a := (normal p).succAbove (0 : Fin 2)
    let b := (normal p).succAbove (1 : Fin 2)
    have ha' : a ≠ normal p := Fin.succAbove_ne _ _
    have hb' : b ≠ normal p := Fin.succAbove_ne _ _
    have hab : a ≠ b := fun h => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective h)
    have hPer : (M : ℤ) ∣ (box p).upper a - (box p).lower a := by
      rw [hShort p a ha']
      exact Int.natCast_dvd_natCast.mpr hPeriod
    cases he : clip p with
    | none =>
        simpa only [occupiedFootprint, Option.elim_none, Finset.sdiff_empty] using
          fillRectangle M hQ (box p) (fun j => (Int.ofNat_le.mpr hb).trans (hSize p j)) ⟨a, hPer⟩
    | some X =>
        obtain ⟨_, hX, hXSize, hXL, hXU, hMargins⟩ := hClip p X he
        change FiniteRegionTiling Q ((box p).finsetCells \ X.footprint.finsetCells)
        have hLeft (j : Fin 3) : X.footprint.lower j = (box p).lower j ∨
            (annulus : ℤ) ≤ X.footprint.lower j - (box p).lower j := by
          by_cases hj : j = normal p
          · subst j
            change X.footprint.lower p.val.2 = (L.box p.val).lower p.val.2 ∨ _
            rw [L.normal_lower p.val (hKey p)]
            exact hXL.imp_right ((Int.ofNat_le.mpr ha).trans ·)
          · refine Or.inr ((Int.ofNat_le.mpr (ha.trans hSlack)).trans ?_)
            have h := (hMargins j hj).1
            omega
        have hRight (j : Fin 3) : X.footprint.upper j = (box p).upper j ∨
            (annulus : ℤ) ≤ (box p).upper j - X.footprint.upper j := by
          by_cases hj : j = normal p
          · subst j
            change X.footprint.upper p.val.2 = (L.box p.val).upper p.val.2 ∨ _
            rw [L.normal_upper p.val (hKey p)]
            exact hXU.imp_right ((Int.ofNat_le.mpr ha).trans ·)
          · exact Or.inr ((Int.ofNat_le.mpr (ha.trans hSlack)).trans (by have h := (hMargins j hj).2; omega))
        have hStrict (j : Fin 3) (hj : j ≠ normal p) : X.footprint.lower j ≠ (box p).lower j := by
          have h := (hMargins j hj).1
          have hs := Int.natCast_pos.mpr ((hAnnulus.trans_le ha).trans_le hSlack)
          omega
        apply fillAnnulus (box p) X.footprint hX (fun j => (Int.ofNat_le.mpr ha).trans (hXSize j))
          hLeft hRight ⟨a, b, hab, Or.inl (hStrict a ha'), Or.inl (hStrict b hb')⟩
        have hBoxZero := (hP.deleteAxisPalette movie).latticeBoxCharge_zero_of_one_multiple_side_three M hQ
          (box p) (fun j => (hNest p j).2.1) a hPer
        rw [finiteRegionCharge_sdiff_of_subset _ _ _ hX.finsetCells_subset, hBoxZero, X.footprint_neutral hP hM, sub_zero]
  refine ⟨{
    box := box
    contains := ?_
    nested := hNest
    positive := fun p j => lt_of_sub_pos ((Int.natCast_pos.mpr (hAnnulus.trans_le ha)).trans_le (hSize p j))
    nonspanning := ?_
    cuts := ?_
    short := ?_
    separated := ?_
    tiling := hTile }, rfl⟩
  · intro p
    cases he : clip p with
    | none => exact Finset.empty_subset _
    | some X => exact ((hClip p X he).2.1).finsetCells_subset
  · intro p
    let a := (normal p).succAbove (0 : Fin 2)
    let b := (normal p).succAbove (1 : Fin 2)
    have strict (j : Fin 3) (hj : j ≠ normal p) : B.lower j < (box p).lower j :=
      (lt_add_of_pos_right _ (Int.natCast_pos.mpr hMargin)).trans_le (L.transverse_margin p.val (hKey p) j hj).1
    exact ⟨a, b, fun h => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective h),
      Or.inl (strict a (Fin.succAbove_ne _ _)), Or.inl (strict b (Fin.succAbove_ne _ _))⟩
  · intro p j
    by_cases hj : j = normal p
    · subst j
      exact ⟨Or.inl (L.normal_lower p.val (hKey p)), Or.inr (Or.inl (L.normal_upper p.val (hKey p)))⟩
    · obtain ⟨hl, hu⟩ := L.transverse_phase p.val (hKey p) j hj
      obtain ⟨hl', hu'⟩ := L.transverse_margin p.val (hKey p) j hj
      have hn := (hNest p j).2.1
      have hf := Int.ofNat_le.mpr hFat
      change B.lower j + (margin : ℤ) ≤ (box p).lower j at hl'
      change (box p).upper j + (margin : ℤ) ≤ B.upper j at hu'
      exact ⟨Or.inr (Or.inr ⟨hl, by omega, by omega⟩), Or.inr (Or.inr ⟨hu, by omega, by omega⟩)⟩
  · intro p j hj
    have h := hShort p j hj
    change (box p).upper j + 1 - ((box p).lower j - 1) ≤ ((side + 2 : ℕ) : ℤ)
    push_cast
    omega
  · intro p q hn
    exact (L.separated p.property q.property (fun h => hn (Subtype.ext h))).lower_gap (Int.ofNat_le.mpr hGuard)

end ContinuousRectangleTilings.PreselectedTransverseLanes
