import Theorems.RectangleTilingsPositiveCoarseHeldRoomAtlas
import Theorems.RectangleTilingsRestrictedHeldRoomAtlas
import Theorems.RectangleTilingsAttachedCapRoomReservations

/-! Each actual cap array has a bounded positive grid enclosure. The cap
outlets can pass through their shared compartment while clearing every
array enclosure used by the attached ordinary birth. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray
open scoped Classical

theorem exists_actualCapHeldAtlas_four {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ scale ≥ minimum,
    ∃ capGap depth : ℕ,
    ∀ {ι : Type} {B : HalfOpenLatticeBox 3} {events : ℕ}
      {I : Finset ι} {obs : ι → HalfOpenLatticeBox 3} {side width depth' margin outerMargin guard : ℕ}
      (G : SharedMovieEndpointGrid M events B I obs side width depth' margin outerMargin guard)
      (tag : MovieEndpointTag M events) (U : ArrayBoundary P movie scale) (mesh : ℕ+) (fat : ℕ),
    let extra := max capGap (mesh : ℕ)
    let grow := extra + (mesh : ℕ)
    let short := scale * (M : ℕ) + 2 * grow
    let actual (p : ↥U.carriers) := (arrayFootprint movie (U.atom p.val) scale).finsetCells
    (M : ℕ) ∣ (mesh : ℕ) → fat ≤ (mesh : ℕ) → depth ≤ (mesh : ℕ) → grow ≤ margin → max fat 1 ≤ outerMargin →
    (∀ p ∈ U.carriers, (arrayFootprint movie (U.atom p) scale).IsNestedIn (G.room tag)) →
    ((U.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (U.atom p) scale).SeparatedBy (arrayFootprint movie (U.atom q) scale)
        ((2 * grow + 1 : ℕ) : ℤ)) →
    ∃ T : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B 0 mesh fat (short + 2) actual (fun _ => 0),
      Finset.univ.biUnion actual = U.footprintSupport ∧
      (∀ p, (T.box p).IsNestedIn G.machine) ∧
      (∀ p t, t ≠ tag → ∀ δ : ℕ, δ + grow ≤ margin → (G.room t).SeparatedBy (T.box p) (δ : ℤ)) ∧
      (∀ p (R : HalfOpenLatticeBox 3) (δ : ℕ),
        R.SeparatedBy (arrayFootprint movie (U.atom p.val) scale) ((δ + grow : ℕ) : ℤ) →
        R.SeparatedBy (T.box p) (δ : ℤ)) := by
  obtain ⟨threshold, hThreshold, plan⟩ := exists_positiveCoarseHeldRoomAtlas_three hP movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hTM
  obtain ⟨minimum, hMinimum, plan⟩ := plan M hM hTM
  refine ⟨minimum, hMinimum, ?_⟩
  intro scale hScale
  obtain ⟨capGap, depth, compile⟩ := plan scale hScale 1
  refine ⟨capGap, depth, ?_⟩
  intro ι B events I obs side width depth' margin outerMargin guard G tag U mesh fat extra grow short actual
    hMeshM hFat hDepth hMargin hOuter hHeld hPair
  let box (p : ↥U.carriers) := arrayFootprint movie (U.atom p.val) scale
  have roomAt (p : ↥U.carriers) := exists_zeroPhaseCoarseHeldEnclosure mesh extra (box p) G.machine
    (fun j => (hHeld p.val p.property j).2.1) (fun j => by
      have hg := G.room_inner_margin tag j
      have hh := hHeld p.val p.property j
      have hm : (extra : ℤ) + (mesh : ℤ) ≤ margin := by exact_mod_cast hMargin
      dsimp only [box]
      exact ⟨by omega, by omega⟩)
  choose room hBox hMachine hGrid hClear hGrow using roomAt
  let single (p : ↥U.carriers) := U.restrictKeys {p.val}
  have hLocal (p : ↥U.carriers) : (single p).carriers = {p.val} :=
    Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr p.property)
  have hLocalMask (p : ↥U.carriers) : (single p).footprintSupport = actual p := by
    unfold ArrayBoundary.footprintSupport
    rw [hLocal, Finset.singleton_biUnion]
    rfl
  have hGrowInt : (grow : ℤ) = (extra : ℤ) + (mesh : ℤ) := by simp [grow]
  have hBoxGrow (p : ↥U.carriers) (j : Fin 3) :
      (box p).lower j - (room p).lower j ≤ (grow : ℤ) ∧
      (room p).upper j - (box p).upper j ≤ (grow : ℤ) := by
    rw [hGrowInt]
    exact ⟨(hGrow p j).1.le, (hGrow p j).2.le⟩
  have hApart : Pairwise fun p q => (room p).SeparatedBy (room q) 1 := by
    intro p q hn
    have hp := hPair p.property q.property (fun he => hn (Subtype.ext he))
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := (grow : ℤ)) (budgetC := (grow : ℤ))
      (B := box p) (C := box q) _ (hBoxGrow p) (hBoxGrow q)
    exact hp.lower_gap (by push_cast; omega)
  have hWidthBox (p : ↥U.carriers) (j : Fin 3) : (box p).upper j - (box p).lower j ≤ (scale * (M : ℕ) : ℕ) := by
    change (arrayFootprint movie (U.atom p.val) scale).upper j - (arrayFootprint movie (U.atom p.val) scale).lower j ≤ _
    rw [arrayFootprint_width]
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_left _ (Nat.le_of_dvd M.pos
      (hM _ (U.atom p.val).tile.property (movie.succAbove j))))
  have hWidth (p : ↥U.carriers) (j : Fin 3) :
      (mesh : ℤ) ≤ (room p).upper j - (room p).lower j ∧
      (room p).upper j - (room p).lower j ≤ (short : ℤ) := by
    have h := hClear p j
    have hInner := (hBox p j).2.1
    have hex : (mesh : ℤ) ≤ (extra : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
    have hWidth := hWidthBox p j
    have hBounds := hBoxGrow p j
    change (mesh : ℤ) ≤ _ ∧ (room p).upper j - (room p).lower j ≤ (((scale * (M : ℕ)) + 2 * grow : ℕ) : ℤ)
    push_cast
    omega
  obtain ⟨T, hT⟩ := compile B 0 mesh fat extra short room single (fun _ => 0)
    mesh.pos hFat hMeshM (le_max_left _ _) hDepth (fun p => by rw [hLocal]; simp)
    (fun p q hq j => by
      have heq : q = p.val := Finset.mem_singleton.mp (hLocal p ▸ hq)
      subst q
      exact ⟨by have h := (hClear p j).1; change _ ≤ (box p).lower j; omega,
        by have h := (hClear p j).2; change (box p).upper j + _ ≤ _; omega⟩)
    (fun p q hq r hr hn => (hn ((Finset.mem_singleton.mp (hLocal p ▸ hq)).trans (Finset.mem_singleton.mp (hLocal p ▸ hr)).symm)).elim)
    hWidth (fun p j => ⟨Int.modEq_zero_iff_dvd.mpr (hGrid p j).1, Int.modEq_zero_iff_dvd.mpr (hGrid p j).2⟩)
    (fun p j => by
      have h := hMachine p j
      have hb := G.wall j
      have ho := Int.ofNat_le.mpr hOuter
      exact ⟨by omega, by omega⟩) hApart
  let T' : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B 0 mesh fat (short + 2) actual (fun _ => 0) :=
    { T with
      contains := fun p => hLocalMask p ▸ T.contains p
      tiling := fun p => hLocalMask p ▸ T.tiling p }
  have hEq : T'.box = room := hT
  have hApply (p : ↥U.carriers) (R : HalfOpenLatticeBox 3) (δ : ℕ)
      (h : R.SeparatedBy (box p) ((δ + grow : ℕ) : ℤ)) : R.SeparatedBy (T'.box p) (δ : ℤ) := by
    rw [hEq]
    exact HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := 0) (budgetC := (grow : ℤ))
      (by push_cast at h; simpa only [zero_add] using h) (fun _ => by simp) (hBoxGrow p)
  refine ⟨T', ?_, fun p => by rw [hEq]; exact hMachine p, ?_, hApply⟩
  · ext x
    simp only [ArrayBoundary.footprintSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, actual]
    exact ⟨fun ⟨p, hp⟩ => ⟨p.val, p.property, hp⟩, fun ⟨p, hp, hx⟩ => ⟨⟨p, hp⟩, hx⟩⟩
  · intro p t ht δ hδ
    exact hApply p (G.room t) δ ((((G.roomPair ht).symm.subbox_left (hHeld p.val p.property)).symm).lower_gap (Int.ofNat_le.mpr hδ))

end ContinuousRectangleTilings.LiteralCohortTags
