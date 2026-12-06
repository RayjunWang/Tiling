import Theorems.RectangleTilingsFixedRunParkingReadiness

/-! Reserve both sets of actual destinations together. Each side keeps
its own source keys and avoids the original sources on the other side. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem exists_uniform_bilateralFixedRunParking (M : ℕ+) (movie : Fin 4)
    (leftCount rightCount obstacleCount sourceBound obstacleBound gap margin : ℕ) :
    ∃ room : ℕ, 0 < room ∧
    ∀ {ι κ ν : Type} (A : HalfOpenLatticeBox 3)
      (I : Finset ι) (L : ι → PeriodicMovieClip M movie)
      (J : Finset κ) (R : κ → PeriodicMovieClip M movie) (K : Finset ν) (O : ν → HalfOpenLatticeBox 3),
    I.card ≤ leftCount → J.card ≤ rightCount → K.card ≤ obstacleCount →
    (∀ j, (room : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, (L p).footprint.IsNestedIn A) → (∀ p ∈ J, (R p).footprint.IsNestedIn A) →
    (∀ p ∈ I, ∀ j ≠ (L p).normal, (L p).footprint.upper j - (L p).footprint.lower j ≤ (sourceBound : ℤ)) →
    (∀ p ∈ J, ∀ j ≠ (R p).normal, (R p).footprint.upper j - (R p).footprint.lower j ≤ (sourceBound : ℤ)) →
    (∀ r ∈ K, ∃ n : Fin 3, ∀ j ≠ n, (O r).upper j - (O r).lower j ≤ (obstacleBound : ℤ)) →
    ∃ X : FixedRunParking M movie A I L K O gap margin,
    ∃ Y : FixedRunParking M movie A J R K O gap margin,
      (∀ p ∈ I, ∀ q ∈ J, (X.parked p).footprint.SeparatedBy (Y.parked q).footprint (gap : ℤ)) ∧
      (∀ p ∈ I, ∀ q ∈ J, (X.parked p).footprint.SeparatedBy (R q).footprint (gap : ℤ)) ∧
      (∀ p ∈ I, ∀ q ∈ J, (Y.parked q).footprint.SeparatedBy (L p).footprint (gap : ℤ)) := by
  obtain ⟨room, hRoom, place⟩ :=
    exists_uniform_fixedRunParking M movie (leftCount + rightCount) obstacleCount sourceBound obstacleBound gap margin
  refine ⟨room, hRoom, ?_⟩
  intro ι κ ν A I L J R K O hI hJ hK hWide hL hR hLS hRS hO
  have hCard : (I.disjSum J).card ≤ leftCount + rightCount := by
    rw [Finset.card_disjSum]
    exact Nat.add_le_add hI hJ
  have hNest (p : ι ⊕ κ) (hp : p ∈ I.disjSum J) : ((Sum.elim L R) p).footprint.IsNestedIn A := by
    cases p with
    | inl p => exact hL p (Finset.inl_mem_disjSum.mp hp)
    | inr p => exact hR p (Finset.inr_mem_disjSum.mp hp)
  have hWidth (p : ι ⊕ κ) (hp : p ∈ I.disjSum J) (j : Fin 3) (hj : j ≠ ((Sum.elim L R) p).normal) :
      ((Sum.elim L R) p).footprint.upper j - ((Sum.elim L R) p).footprint.lower j ≤ (sourceBound : ℤ) := by
    cases p with
    | inl p => exact hLS p (Finset.inl_mem_disjSum.mp hp) j hj
    | inr p => exact hRS p (Finset.inr_mem_disjSum.mp hp) j hj
  obtain ⟨S⟩ := place A (I.disjSum J) (Sum.elim L R) K O hCard hK hNest hWidth hO hWide
  have hLeft (p : ι) (hp : p ∈ I) : Sum.inl p ∈ I.disjSum J := Finset.inl_mem_disjSum.mpr hp
  have hRight (p : κ) (hp : p ∈ J) : Sum.inr p ∈ I.disjSum J := Finset.inr_mem_disjSum.mpr hp
  let X : FixedRunParking M movie A I L K O gap margin := {
    shift := fun i => S.shift (.inl i)
    shift_periodic := fun i hi => S.shift_periodic _ (hLeft i hi)
    normal_fixed := fun i hi => S.normal_fixed _ (hLeft i hi)
    nested := fun i hi => S.nested _ (hLeft i hi)
    transverse_margin := fun i hi => S.transverse_margin _ (hLeft i hi)
    clears_obstacles := fun i hi => S.clears_obstacles _ (hLeft i hi)
    clears_sources := fun i hi j hj => S.clears_sources _ (hLeft i hi) _ (hLeft j hj)
    separated := by
      intro i hi j hj hn
      exact S.separated (hLeft i hi) (hLeft j hj) (fun he => hn (Sum.inl.inj he)) }
  let Y : FixedRunParking M movie A J R K O gap margin := {
    shift := fun i => S.shift (.inr i)
    shift_periodic := fun i hi => S.shift_periodic _ (hRight i hi)
    normal_fixed := fun i hi => S.normal_fixed _ (hRight i hi)
    nested := fun i hi => S.nested _ (hRight i hi)
    transverse_margin := fun i hi => S.transverse_margin _ (hRight i hi)
    clears_obstacles := fun i hi => S.clears_obstacles _ (hRight i hi)
    clears_sources := fun i hi j hj => S.clears_sources _ (hRight i hi) _ (hRight j hj)
    separated := by
      intro i hi j hj hn
      exact S.separated (hRight i hi) (hRight j hj) (fun he => hn (Sum.inr.inj he)) }
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · intro p hp q hq
    exact S.separated (hLeft p hp) (hRight q hq) (by simp)
  · intro p hp q hq
    exact S.clears_sources _ (hLeft p hp) _ (hRight q hq)
  · intro p hp q hq
    exact S.clears_sources _ (hRight q hq) _ (hLeft p hp)

end ContinuousRectangleTilings

