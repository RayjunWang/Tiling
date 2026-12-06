import Theorems.RectangleTilingsIndexedNeutralArrayRooms

/-! Compile the waiting and neutral birth strips with one set of constants. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

theorem exists_positiveParallelArrayStrip_four
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ pad upper minScale : ℕ, 0 < pad ∧ 0 < upper ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ gap room bound : ℕ,
    ∀ {ι : Type} (I : Finset ι) (a : ι → Atom P) (B : HalfOpenLatticeBox 3)
      (mode : Option ℕ) (start : ℤ) (H : ℕ),
      I.card ≤ maxCount →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (M : ℕ) ∣ H →
      (∀ p ∈ I, mode.getD (a p).height ≤ H) →
      (∀ p ∈ I, ∀ j, B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
        (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ B.upper j) →
      ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
        (arrayFootprint movie (a q) scale) (gap : ℤ)) →
      (∀ k, mode = some k → 0 < k → pad ≤ k ∧ k + pad ≤ H ∧
        (∑ p ∈ I, footprintCharge M movie (a p)) = 0) →
      let key := fun p => ((a p).tile, (a p).anchor)
      Set.InjOn key (I : Set ι) →
      ∃ A B' : ArrayBoundary P movie scale, ∃ ports : Finset (Site 4),
        A.carriers = (if mode.isSome then ∅ else I.image key) ∧
        B'.carriers = I.image key ∧
        (∀ p ∈ I, mode = none → A.height (key p) = (a p).height) ∧
        (∀ p ∈ I, B'.height (key p) = mode.getD (a p).height) ∧
        PositiveArrayStage B.finsetCells A B' ports start H ∧
        (ports = ∅ ∨ ∃ k : ℕ, mode = some k ∧ 0 < k ∧
          ∃ R : GroupedArrayTopExports P M movie upper bound (start + (k : ℤ)) (start + (H : ℤ))
            (B.finsetCells \ arrayRowBase movie scale (fun j => a (I.equivFin.symm j).val)), ports = R.region) := by
  classical
  obtain ⟨D, hD, wait⟩ := TwoAxisCondition.exists_periodicWaitingArrayRoom_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨mWait, hmWait, wait⟩ := wait M hM hDM
  obtain ⟨pad, upper, mBirth, hPad, hu, hmBirth, birth⟩ :=
    exists_positiveIndexedNeutralArrayRowStages_four hP M movie hM
  let minimum := max mWait mBirth
  refine ⟨pad, upper, minimum, hPad, hu, hmWait.trans_le (le_max_left _ _), ?_⟩
  intro scale hs hPhase maxCount
  obtain ⟨gWait, rWait, wait⟩ := wait scale ((le_max_left _ _).trans hs) maxCount
  obtain ⟨gBirth, rBirth, bound, _, birth⟩ := birth scale ((le_max_right _ _).trans hs) hPhase maxCount
  let gap := max gWait gBirth
  let room := max rWait rBirth
  refine ⟨gap, room, bound, ?_⟩
  intro ι I a B mode start H hCount hRoom hPeriodic hH hFit hLocation hSeparate hNeutral key hInjective
  have smallLocation (g : ℕ) (hg : g ≤ gap) (p : ι) (hp : p ∈ I) (j : Fin 3) :
      B.lower j + (g : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (g : ℤ) ≤ B.upper j := by
    have h := hLocation p hp j
    have hg' : (g : ℤ) ≤ gap := Int.ofNat_le.mpr hg
    omega
  have smallSeparation (g : ℕ) (hg : g ≤ gap) :
      ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
        (arrayFootprint movie (a q) scale) (g : ℤ)) := by
    intro p hp q hq hne
    obtain ⟨j, hj⟩ := hSeparate hp hq hne
    have hg' : (g : ℤ) ≤ gap := Int.ofNat_le.mpr hg
    exact ⟨j, hj.imp (fun h => by omega) (fun h => by omega)⟩
  have hWaitWidth (j : Fin 3) : (rWait : ℤ) ≤ B.upper j - B.lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hRoom j)
  have hBirthWidth (j : Fin 3) : (rBirth : ℤ) ≤ B.upper j - B.lower j :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans (hRoom j)
  cases mode with
  | none =>
    obtain ⟨A, hCard, hAtoms, _, hStage⟩ := wait I a B start H hCount hWaitWidth hPeriodic hH hFit
      (smallLocation _ (le_max_left _ _)) (smallSeparation _ (le_max_left _ _))
    have hKeys := A.carriers_eq_image_of_indexed I key hCard hInjective (fun p hp => (hAtoms p hp).1)
    have hh (p : ι) (hp : p ∈ I) : A.height (key p) = (a p).height :=
      congrArg Atom.height (hAtoms p hp).2
    exact ⟨A, A, ∅, hKeys, hKeys, fun p hp _ => hh p hp, hh, hStage, Or.inl rfl⟩
  | some k =>
    by_cases hz : k = 0
    · subst k
      let c (p : ι) := { a p with height := 0 }
      obtain ⟨A, hCard, hAtoms, hRead, hStage⟩ := wait I c B start H hCount hWaitWidth hPeriodic hH
        (fun _ _ => Nat.zero_le _) (smallLocation _ (le_max_left _ _)) (smallSeparation _ (le_max_left _ _))
      have hAll : ∀ p ∈ A.carriers, A.height p = 0 := by
        intro p hp
        obtain ⟨j, _, he⟩ := hRead p hp
        exact congrArg Atom.height he
      have hKeys := A.carriers_eq_image_of_indexed I key hCard hInjective (fun p hp => (hAtoms p hp).1)
      exact ⟨ArrayBoundary.empty P movie scale, A, ∅, rfl, hKeys, by simp, fun p hp => hAll _ (hAtoms p hp).1,
        hStage.emptyInput_of_zeroHeight hAll, Or.inl rfl⟩
    · have hk := Nat.pos_of_ne_zero hz
      obtain ⟨hLower, hHigher, hQ⟩ := hNeutral k rfl hk
      obtain ⟨⟨A, R, hCard, hAtoms, hStage⟩, _⟩ := birth I hCount a B start k H hQ hLower hHigher hH
        hBirthWidth hPeriodic (smallLocation _ (le_max_right _ _)) (smallSeparation _ (le_max_right _ _))
      have hKeys := A.carriers_eq_image_of_indexed I key hCard hInjective (fun p hp => (hAtoms p hp).1)
      exact ⟨ArrayBoundary.empty P movie scale, A, R.region, rfl, hKeys, by simp,
        fun p hp => (hAtoms p hp).2, hStage, Or.inr ⟨k, rfl, hk, R, rfl⟩⟩

end ContinuousRectangleTilings.ProjectedArray

