import Theorems.RectangleTilingsGuardedArrayStripCore
import Theorems.RectangleTilingsGuardedPrescribedBirthRow
import Theorems.RectangleTilingsProtectedCapEventPorts
import Theorems.RectangleTilingsLiteralMoviePortsProtection

/-! Compile the true outward array ports with a late guard around every
live track, and restore the original full machine room. -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem exists_guardedArrayGridStrips_countFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ floor : ℕ, ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ pad minScale : ℕ, 0 < pad ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ countBound : ℕ, ∃ bound : ℕ, ∀ space : ℕ, ∃ gap room : ℕ,
    ∀ {ι : Type} (I : Finset ι) (a : ι → Atom P) (B : HalfOpenLatticeBox 3) (axis : Fin 3)
      (width rows : ℕ) (label : ι → Fin rows) (mode : Fin rows → Option ℕ) (start : ℤ) (H : ℕ),
    let Q (q : Fin rows) := arrayGridStrip B axis width q.val
    let row (q : Fin rows) := I.filter (fun p => label p = q)
    let key := fun p => (a p).carrier
    I.card ≤ countBound → 0 < width → (M : ℤ) ∣ (width : ℤ) →
    B.upper axis = B.lower axis + (rows : ℤ) * (width : ℤ) →
    (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
    (∀ q j, (room : ℤ) ≤ (Q q).upper j - (Q q).lower j) →
    (M : ℕ) ∣ H →
    (∀ p ∈ I, (mode (label p)).getD (a p).height ≤ H) →
    (∀ p ∈ I, ∀ j, (Q (label p)).lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ (Q (label p)).upper j) →
    ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
      (arrayFootprint movie (a q) scale) (gap : ℤ)) →
    (∀ q k, mode q = some k → 0 < k → pad ≤ k ∧ k + pad ≤ H ∧
      (∑ p ∈ row q, footprintCharge M movie (a p)) = 0) →
    Set.InjOn key (I : Set ι) →
    ∃ A Z : ArrayBoundary P movie scale, ∃ U : Finset (Site 4),
      A.carriers = (I.filter fun p => mode (label p) = none).image key ∧
      Z.carriers = I.image key ∧
      (∀ p ∈ I, mode (label p) = none → A.height (key p) = (a p).height) ∧
      (∀ p ∈ I, Z.height (key p) = (mode (label p)).getD (a p).height) ∧
      PositiveArrayStage B.finsetCells A Z U start H ∧
      ∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) (C + (M : ℕ)) (rows * bound) true U,
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
          (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
        (∀ p q, q ∈ I → (S.footprint p).SeparatedBy (arrayFootprint movie (a q) scale) (space : ℤ)) := by
  obtain ⟨D, hD, old⟩ := exists_positiveParallelArrayStrip_four hP movie
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨oldPad, oldUpper, oldMin, hOldPad, _, hOldMin, old⟩ := old M hM hDM
  obtain ⟨C, hC, hFloor, birth⟩ := exists_guardedPrescribedBirthRow_countFirst_four hP M hM movie floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨newPad, newMin, _, _, birth⟩ := birth guard hGuard
  let pad := max oldPad newPad
  let minimum := max oldMin newMin
  refine ⟨pad, minimum, hOldPad.trans_le (le_max_left _ _),
    hOldMin.trans_le (le_max_left _ _), ?_⟩
  intro scale hs hMod maxCount
  obtain ⟨oldGap, oldRoom, _, old⟩ := old scale ((le_max_left _ _).trans hs) hMod maxCount
  obtain ⟨bound, birth⟩ := birth scale ((le_max_right _ _).trans hs) hMod maxCount
  refine ⟨bound, ?_⟩
  intro space
  obtain ⟨newGap, newRoom, birth⟩ := birth space
  let rim := max guard.toNat space * (M : ℕ)
  have hRimG : guard ≤ (rim : ℤ) := by
    rw [← Int.toNat_of_nonneg hGuard]
    exact Int.ofNat_le.mpr ((le_max_left _ _).trans (Nat.le_mul_of_pos_right _ M.pos))
  have hRimS : (space : ℤ) ≤ (rim : ℤ) :=
    Int.ofNat_le.mpr ((le_max_right _ _).trans (Nat.le_mul_of_pos_right _ M.pos))
  have hRim : (M : ℤ) ∣ (rim : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)
  let gap := max oldGap (rim + newGap)
  let room := max oldRoom (2 * rim + newRoom)
  refine ⟨gap, room, ?_⟩
  intro ι I a B axis width rows label mode start H Q row key hCount hw hWM hOuter hBP hRoom hH hFit
    hMargin hApart hNeutral hInj
  have hScale : 0 < scale := (hOldMin.trans_le (le_max_left _ _)).trans_le hs
  have margin (g : ℕ) (hg : g ≤ gap) (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (Q (label p)).lower j + (g : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (g : ℤ) ≤ (Q (label p)).upper j := by
    have hh := hMargin p hp j
    have hg' : (g : ℤ) ≤ gap := Int.ofNat_le.mpr hg
    omega
  have apart (g : ℕ) (hg : g ≤ gap) :
      ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
        (arrayFootprint movie (a q) scale) (g : ℤ)) :=
    fun _ hp _ hq hne => (hApart hp hq hne).lower_gap (Int.ofNat_le.mpr hg)
  let E (q : Fin rows) := guardedArrayStripCore (Q q) axis rim
  let F (p : ι) := arrayFootprint movie (a p) scale
  have hPeriodic (q : Fin rows) := arrayGridStrip_periodic B axis M width q.val hWM hBP
  have hRimRoom (q : Fin rows) (j : Fin 3) :
      (2 * (rim : ℤ) + (newRoom : ℤ)) ≤ (Q q).upper j - (Q q).lower j := by
    have hh := (Int.ofNat_le.mpr (le_max_right oldRoom (2 * rim + newRoom))).trans (hRoom q j)
    push_cast at hh
    exact hh
  have hQOrdered (q : Fin rows) (j : Fin 3) : (Q q).lower j ≤ (Q q).upper j := by
    have h := hRimRoom q j
    have h₁ : (0 : ℤ) ≤ rim := Int.natCast_nonneg _
    have h₂ : (0 : ℤ) ≤ newRoom := Int.natCast_nonneg _
    omega
  have hRimFits (q : Fin rows) : 2 * (rim : ℤ) ≤ (Q q).upper axis - (Q q).lower axis := by
    have hh := hRimRoom q axis
    have hd : (0 : ℤ) ≤ newRoom := Int.natCast_nonneg _
    omega
  have hNested (p : ι) (hp : p ∈ I) : (F p).IsNestedIn (Q (label p)) := by
    intro j
    have hm := margin 0 (Nat.zero_le _) p hp j
    have hF : (F p).lower j ≤ (F p).upper j := by
      have h := arrayFootprint_width movie (a p) scale j
      change (F p).upper j - (F p).lower j = _ at h
      rw [← sub_nonneg]
      rw [h]
      positivity
    simpa only [F, Nat.cast_zero, add_zero] using And.intro hm.1 (And.intro hF hm.2)
  let Outlet (U : Finset (Site 4)) := LiteralMoviePorts M movie (start + (H : ℤ)) (C + (M : ℕ)) bound true U
  have localRow (q : Fin rows) :
      ∃ A Z : ArrayBoundary P movie scale, ∃ U : Finset (Site 4), ∃ S : Outlet U,
        A.carriers = (if (mode q).isSome then ∅ else (row q).image key) ∧
        Z.carriers = (row q).image key ∧
        (∀ p ∈ row q, mode q = none → A.height (key p) = (a p).height) ∧
        (∀ p ∈ row q, Z.height (key p) = (mode q).getD (a p).height) ∧
        PositiveArrayStage (Q q).finsetCells A Z U start H ∧
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
          (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun p t => (S.footprint p).SeparatedBy (S.footprint t) guard) ∧
        (∀ p, (S.footprint p).IsNestedIn (E q)) ∧
        (∀ p t, t ∈ row q → (S.footprint p).SeparatedBy (F t) (space : ℤ)) := by
    by_cases ha : ∃ k, mode q = some k ∧ 0 < k
    · obtain ⟨k, hMode, hk⟩ := ha
      obtain ⟨hPad, hHpad, hCharge⟩ := hNeutral q k hMode hk
      let n := (row q).card
      let e : Fin n ≃ ↥(row q) := (row q).equivFin.symm
      let b (j : Fin n) : Atom P := {a (e j).val with height := k}
      have hCharge' : (∑ j, footprintCharge M movie (b j)) = 0 := by
        change (∑ j, footprintCharge M movie (a (e j).val)) = 0
        rw [e.sum_comp (fun p : ↥(row q) => footprintCharge M movie (a p.val))]
        exact (Finset.sum_attach _ _).trans hCharge
      have hB (j : Fin 3) : (newRoom : ℤ) ≤ (E q).upper j - (E q).lower j := by
        rw [guardedArrayStripCore_width]
        have hh := hRimRoom q j
        have hp : (0 : ℤ) ≤ rim := Int.natCast_nonneg _
        split <;> omega
      have hr (t : ↥(row q)) := Finset.mem_filter.mp t.property
      obtain ⟨Z, U, S, hCard, hAtoms, hHeight, hStage, hWidths, hSep, hClear, hFoot⟩ :=
        birth b (E q) start k H ((Finset.card_filter_le _ _).trans hCount) (fun _ => rfl)
          (neutral_row_of_footprintCharge_zero M b (fun _ => rfl) hCharge')
          ((le_max_right _ _).trans hPad)
          ((Nat.add_le_add_left (le_max_right oldPad newPad) k).trans hHpad)
          hB (guardedArrayStripCore_periodic M (Q q) axis rim hRim (hPeriodic q))
          (fun p j => guardedArrayStripCore_margin (Q q) axis rim (F (e p).val) newGap
            (by simpa only [(hr (e p)).2] using margin (rim + newGap) (le_max_right _ _) _ (hr (e p)).1) j)
          (fun p t hpt => apart newGap ((Nat.le_add_left _ _).trans (le_max_right _ _))
            (hr (e p)).1 (hr (e t)).1 (fun h => hpt (e.injective (Subtype.ext h))))
      have hZ : Z.carriers = (row q).image key := by
        apply Z.carriers_eq_image_of_indexed (row q) key hCard (hInj.mono (Finset.filter_subset _ _))
        intro p hp
        have hh := (hAtoms (e.symm ⟨p, hp⟩)).1
        simpa only [b, Equiv.apply_symm_apply] using hh
      have hStage' := hStage.inWholeBase hScale
        (guardedArrayStripCore_nested (Q q) axis rim (hQOrdered q) (hRimFits q)).finsetCells_subset
        (physical := ∅) (Finset.empty_subset _)
        (by simpa only [Finset.sdiff_empty] using (guardedArrayStripCore_positive_rims hP M hM movie start H hH (Q q) axis rim hRim
            (hQOrdered q) (hRimFits q) (hPeriodic q)))
      rw [Finset.union_empty] at hStage'
      refine ⟨ArrayBoundary.empty P movie scale, Z, U, S, by simp [hMode, ArrayBoundary.empty], hZ,
        ?_, ?_, hStage', hWidths, hSep, ?_, ?_⟩
      · intro _ _ h
        rw [hMode] at h
        cases h
      · intro p hp
        rw [hMode, Option.getD_some]
        exact hHeight _ (hZ.symm ▸ Finset.mem_image_of_mem _ hp)
      · intro p
        exact HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (S.footprint_positive p) (hFoot p)
      · intro p t ht
        have hh := hClear p (e.symm ⟨t, ht⟩)
        simpa only [b, F, Equiv.apply_symm_apply] using hh
    · obtain ⟨A, Z, U, hA, hZ, hRA, hRZ, hStage, hPort⟩ := old (row q) a (Q q) (mode q) start H
        ((Finset.card_filter_le _ _).trans hCount)
        (fun j => (Int.ofNat_le.mpr (le_max_left oldRoom _)).trans (hRoom q j))
        (hPeriodic q) hH
        (fun p hp => by have hh := Finset.mem_filter.mp hp; simpa only [hh.2] using hFit p hh.1)
        (fun p hp j => by
          have hh := Finset.mem_filter.mp hp
          simpa only [hh.2] using margin oldGap (le_max_left _ _) p hh.1 j)
        ((apart oldGap (le_max_left _ _)).mono (Finset.filter_subset _ _))
        (fun k hmode hk => (ha ⟨k, hmode, hk⟩).elim)
        (hInj.mono (Finset.filter_subset _ _))
      obtain rfl | ⟨k, hk, hp, _⟩ := hPort
      · exact ⟨A, Z, ∅, LiteralMoviePorts.empty M movie _ _ _ true, hA, hZ, hRA, hRZ, hStage,
          fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩
      · exact (ha ⟨k, hk, hp⟩).elim
  choose A Z ports S hA hZ hRA hRZ hStage hWidth hSep hInside hClear using localRow
  obtain ⟨Aall, Zall, hAall, hZall, hRAall, hRZall, hAll⟩ :=
    exists_indexedProtectedArrayGridJoin I a B axis width rows label mode start H A Z ports
      hScale hw hOuter hA hZ hRA hRZ hStage
  have hDis : Pairwise fun q r => Disjoint (ports q) (ports r) := by
    intro q r hne
    exact (extrudedRegion_disjoint movie start H (arrayGridStrips_pairwiseDisjoint B axis width rows hne)).mono
      (hStage q).reserveSubset (hStage r).reserveSubset
  let R := LiteralMoviePorts.biUnion ports S hDis
  let e : Fin R.count ≃ (Σ q : Fin rows, Fin (S q).count) := (Fintype.equivFin _).symm
  have hRead (p : Fin R.count) : R.footprint p = (S (e p).1).footprint (e p).2 := rfl
  have hBox (p : Fin R.count) : R.box p = (S (e p).1).box (e p).2 := rfl
  have hNormal (p : Fin R.count) : R.normal p = (S (e p).1).normal (e p).2 := rfl
  have hBound : Fintype.card (Fin rows) * bound = rows * bound := by rw [Fintype.card_fin]
  have hPacks : ∃ T : LiteralMoviePorts M movie (start + (H : ℤ))
      (C + (M : ℕ)) (Fintype.card (Fin rows) * bound) true (Finset.univ.biUnion ports),
      (∀ p j, j ≠ T.normal p → (C : ℤ) ≤ (T.box p).upper j - (T.box p).lower j ∧
        (T.box p).upper j - (T.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
      Pairwise (fun p q => (T.footprint p).SeparatedBy (T.footprint q) guard) ∧
      (∀ p q, q ∈ I → (T.footprint p).SeparatedBy (F q) (space : ℤ)) := by
    refine ⟨R, ?_, ?_, ?_⟩
    · intro p j hj
      rw [hNormal] at hj
      rw [hBox]
      exact hWidth (e p).1 (e p).2 j hj
    · intro p q hpq
      rw [hRead, hRead]
      generalize h1 : e p = u
      generalize h2 : e q = v
      have hv : u ≠ v := fun he => hpq (e.injective (h1.trans (he.trans h2.symm)))
      rcases u with ⟨i, p⟩
      rcases v with ⟨j, q⟩
      by_cases hij : i = j
      · subst j
        exact hSep i (fun he => hv (by cases he; rfl))
      · exact guardedArrayStrips_separated B axis rim width i.val j.val
          (fun h => hij (Fin.ext h)) guard hRimG _ _ (hInside i p)
          (fun t => let a := hInside j q t; let b := guardedArrayStripCore_nested (Q j) axis rim (hQOrdered j) (hRimFits j) t; ⟨b.1.trans a.1, a.2.1, a.2.2.trans b.2.2⟩)
    · intro p t ht
      rw [hRead]
      by_cases he : label t = (e p).1
      · exact hClear _ _ _ (Finset.mem_filter.mpr ⟨ht, he⟩)
      · exact guardedArrayStrips_separated B axis rim width (e p).1.val (label t).val
          (fun h => he (Fin.ext h).symm) _ hRimS _ _ (hInside _ _) (hNested t ht)
  rw [hBound] at hPacks
  exact ⟨Aall, Zall, _, hAall, hZall, hRAall, hRZall, hAll, hPacks⟩

theorem exists_guardedArrayGridStrips_widthFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ floor : ℕ, ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ pad minScale : ℕ, 0 < pad ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ countBound space : ℕ, ∃ gap room bound : ℕ,
    ∀ {ι : Type} (I : Finset ι) (a : ι → Atom P) (B : HalfOpenLatticeBox 3) (axis : Fin 3)
      (width rows : ℕ) (label : ι → Fin rows) (mode : Fin rows → Option ℕ) (start : ℤ) (H : ℕ),
    let Q (q : Fin rows) := arrayGridStrip B axis width q.val
    let row (q : Fin rows) := I.filter (fun p => label p = q)
    let key := fun p => (a p).carrier
    I.card ≤ countBound → 0 < width → (M : ℤ) ∣ (width : ℤ) →
    B.upper axis = B.lower axis + (rows : ℤ) * (width : ℤ) →
    (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
    (∀ q j, (room : ℤ) ≤ (Q q).upper j - (Q q).lower j) →
    (M : ℕ) ∣ H →
    (∀ p ∈ I, (mode (label p)).getD (a p).height ≤ H) →
    (∀ p ∈ I, ∀ j, (Q (label p)).lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ (Q (label p)).upper j) →
    ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
      (arrayFootprint movie (a q) scale) (gap : ℤ)) →
    (∀ q k, mode q = some k → 0 < k → pad ≤ k ∧ k + pad ≤ H ∧
      (∑ p ∈ row q, footprintCharge M movie (a p)) = 0) →
    Set.InjOn key (I : Set ι) →
    ∃ A Z : ArrayBoundary P movie scale, ∃ U : Finset (Site 4),
      A.carriers = (I.filter fun p => mode (label p) = none).image key ∧
      Z.carriers = I.image key ∧
      (∀ p ∈ I, mode (label p) = none → A.height (key p) = (a p).height) ∧
      (∀ p ∈ I, Z.height (key p) = (mode (label p)).getD (a p).height) ∧
      PositiveArrayStage B.finsetCells A Z U start H ∧
      ∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) (C + (M : ℕ)) (rows * bound) true U,
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
          (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
        (∀ p q, q ∈ I → (S.footprint p).SeparatedBy (arrayFootprint movie (a q) scale) (space : ℤ)) := by
  obtain ⟨D, hD, compile⟩ := exists_guardedArrayGridStrips_countFirst_four hP movie
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨C, hC, hFloor, build⟩ := compile M hM hDM floor
  refine ⟨C, hC, hFloor, fun guard hGuard => ?_⟩
  obtain ⟨pad, minimum, hPad, hMin, build⟩ := build guard hGuard
  refine ⟨pad, minimum, hPad, hMin, fun scale hs ha countBound space => ?_⟩
  obtain ⟨bound, build⟩ := build scale hs ha countBound
  obtain ⟨gap, room, build⟩ := build space
  exact ⟨gap, room, bound, build⟩

theorem exists_guardedArrayGridStrips_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ (floor : ℕ) (guard : ℤ), 0 ≤ guard →
    ∃ pad C minScale : ℕ, 0 < pad ∧ 0 < C ∧ floor ≤ C ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ countBound space : ℕ, ∃ gap room bound : ℕ,
    ∀ {ι : Type} (I : Finset ι) (a : ι → Atom P) (B : HalfOpenLatticeBox 3) (axis : Fin 3)
      (width rows : ℕ) (label : ι → Fin rows) (mode : Fin rows → Option ℕ) (start : ℤ) (H : ℕ),
    let Q (q : Fin rows) := arrayGridStrip B axis width q.val
    let row (q : Fin rows) := I.filter (fun p => label p = q)
    let key := fun p => (a p).carrier
    I.card ≤ countBound → 0 < width → (M : ℤ) ∣ (width : ℤ) →
    B.upper axis = B.lower axis + (rows : ℤ) * (width : ℤ) →
    (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
    (∀ q j, (room : ℤ) ≤ (Q q).upper j - (Q q).lower j) →
    (M : ℕ) ∣ H →
    (∀ p ∈ I, (mode (label p)).getD (a p).height ≤ H) →
    (∀ p ∈ I, ∀ j, (Q (label p)).lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ (Q (label p)).upper j) →
    ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
      (arrayFootprint movie (a q) scale) (gap : ℤ)) →
    (∀ q k, mode q = some k → 0 < k → pad ≤ k ∧ k + pad ≤ H ∧
      (∑ p ∈ row q, footprintCharge M movie (a p)) = 0) →
    Set.InjOn key (I : Set ι) →
    ∃ A Z : ArrayBoundary P movie scale, ∃ U : Finset (Site 4),
      A.carriers = (I.filter fun p => mode (label p) = none).image key ∧
      Z.carriers = I.image key ∧
      (∀ p ∈ I, mode (label p) = none → A.height (key p) = (a p).height) ∧
      (∀ p ∈ I, Z.height (key p) = (mode (label p)).getD (a p).height) ∧
      PositiveArrayStage B.finsetCells A Z U start H ∧
      ∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) (C + (M : ℕ)) (rows * bound) true U,
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
          (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
        (∀ p q, q ∈ I → (S.footprint p).SeparatedBy (arrayFootprint movie (a q) scale) (space : ℤ)) := by
  obtain ⟨D, hD, compile⟩ := exists_guardedArrayGridStrips_widthFirst_four hP movie
  refine ⟨D, hD, fun M hM hDM floor guard hGuard => ?_⟩
  obtain ⟨C, hC, hFloor, build⟩ := compile M hM hDM floor
  obtain ⟨pad, minScale, hPad, hScale, build⟩ := build guard hGuard
  exact ⟨pad, C, minScale, hPad, hC, hFloor, hScale, build⟩

end ContinuousRectangleTilings.ProjectedArray

