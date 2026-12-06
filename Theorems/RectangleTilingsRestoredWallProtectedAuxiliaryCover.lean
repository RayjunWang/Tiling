import Theorems.RectangleTilingsWallReserveCharts
import Theorems.RectangleTilingsWallProtectedStretchedCover
import Theorems.RectangleTilingsChargeStretching

/-! Restore the physical positive H-cover from its actual reduced cap chart. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings.EarlyWallReserve

theorem finiteRegionCharge_shortenBox_eq {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    (period : ℕ+) (hPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ))
    {A B : HalfOpenLatticeBox 3} {reserve : ℤ}
    (hReserve : 0 ≤ reserve) (hDvd : (period : ℤ) ∣ reserve)
    (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hB : EligibleBox A B reserve) (hOrd : ∀ j, B.lower j ≤ B.upper j) :
    finiteRegionCharge Q (shortenBox A reserve B).finsetCells = finiteRegionCharge Q B.finsetCells := by
  let D := shortenBox A reserve B
  have hShort (j : Fin 3) : D.lower j ≤ D.upper j :=
    (shorten_le_iff hReserve (hRoom j) (hB j).1 (hB j).2).mpr (hOrd j)
  have hPhysLower (j : Fin 3) : B.lower j ≡ D.lower j [ZMOD (period : ℤ)] := by
    have h := restore_phase (lo := A.lower j) (hi := A.upper j) hDvd (D.lower j)
    rw [show restore (A.lower j) (A.upper j) reserve (D.lower j) = B.lower j from
      recover_of_eligible (hRoom j) hReserve (hB j).1] at h
    exact h
  have hPhysUpper (j : Fin 3) : B.upper j ≡ D.upper j [ZMOD (period : ℤ)] := by
    have h := restore_phase (lo := A.lower j) (hi := A.upper j) hDvd (D.upper j)
    rw [show restore (A.lower j) (A.upper j) reserve (D.upper j) = B.upper j from
      recover_of_eligible (hRoom j) hReserve (hB j).2] at h
    exact h
  have hSide (j : Fin 3) : Nat.ModEq (period : ℕ) (latticeBoxSideLengths D j) (latticeBoxSideLengths B j) := by
    apply Int.natCast_modEq_iff.mp
    have h₁ : ((latticeBoxSideLengths D j : ℕ) : ℤ) = D.upper j - D.lower j :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hShort j))
    have h₂ : ((latticeBoxSideLengths B j : ℕ) : ℤ) = B.upper j - B.lower j :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hOrd j))
    rw [h₁, h₂]
    exact ((hPhysUpper j).sub (hPhysLower j)).symm
  have h := hQ.finiteRegionCharge_eq_of_box_modEq_three period hPeriod D.lower B.lower
    (latticeBoxSideLengths D) (latticeBoxSideLengths B) (fun j => (hPhysLower j).symm) hSide
  rw [runGeometryBox_sideLengths_eq D hShort, runGeometryBox_sideLengths_eq B hOrd] at h
  exact h

theorem stretch_shortenBoxes {ι : Type*} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    {A : HalfOpenLatticeBox 3} {reserve : ℤ}
    (hReserve : 0 ≤ reserve) (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hB : ∀ t ∈ I, EligibleBox A (B t) reserve) :
    stretchRegion (fun j => restore (A.lower j) (A.upper j) reserve)
      (I.biUnion fun t => (shortenBox A reserve (B t)).finsetCells) = I.biUnion (fun t => (B t).finsetCells) := by
  rw [stretchRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro t ht
  rw [stretchRegion_box _ (fun _ => restore_strictMono hReserve), restore_shortenBox hReserve hRoom (hB t ht)]

theorem finiteRegionCharge_shortenBoxes_eq {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    (period : ℕ+) (hPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ))
    {ι : Type*} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    {A : HalfOpenLatticeBox 3} {reserve : ℤ}
    (hReserve : 0 ≤ reserve) (hDvd : (period : ℤ) ∣ reserve)
    (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hB : ∀ t ∈ I, EligibleBox A (B t) reserve) (hOrd : ∀ t ∈ I, ∀ j, (B t).lower j ≤ (B t).upper j)
    (hPair : (I : Set ι).PairwiseDisjoint fun t => (B t).finsetCells) :
    finiteRegionCharge Q (I.biUnion fun t => (shortenBox A reserve (B t)).finsetCells) =
      finiteRegionCharge Q (I.biUnion fun t => (B t).finsetCells) := by
  have hp : (I : Set ι).PairwiseDisjoint fun t => (shortenBox A reserve (B t)).finsetCells := by
    intro i hi j hj hne
    let φ k := restore (A.lower k) (A.upper k) reserve
    have hm (k : Fin 3) : StrictMono (φ k) := restore_strictMono hReserve
    apply (stretchRegion_disjoint_iff φ hm _ _).mp
    rw [stretchRegion_box φ hm, stretchRegion_box φ hm, restore_shortenBox hReserve hRoom (hB i hi),
      restore_shortenBox hReserve hRoom (hB j hj)]
    exact hPair hi hj hne
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion hp, Finset.sum_biUnion hPair]
  exact Finset.sum_congr rfl fun t ht => finiteRegionCharge_shortenBox_eq hQ period hPeriod
    hReserve hDvd hRoom (hB t ht) (hOrd t ht)

/-- The real wall reserve survives any further compression or solving
inside the shortened ambient. Restore the physical H cover at the end. -/
theorem exists_restoredAuxiliaryCover {M transverse bound : ℕ} {V U : Finset (Site 3)}
    (C : AuxiliaryBasePrimitiveCover M transverse bound V) (hWide : 0 < transverse)
    (A : HalfOpenLatticeBox 3) (reserve : ℕ)
    (hDvd : (M : ℤ) ∣ (reserve : ℤ)) (hRoom : ∀ j, A.lower j + 2 * (reserve : ℤ) < A.upper j)
    (hSub : V ⊆ (shortenBox A reserve A).finsetCells)
    (hRead : stretchRegion (fun j => restore (A.lower j) (A.upper j) reserve) V = U) :
    ∃ D : AuxiliaryBasePrimitiveCover M transverse bound U,
      ∀ p, (D.box p).NormalWallMargins A (D.normal p) reserve ∧
        (D.box p).NormalContactWidth A (D.normal p) reserve := by
  let B := shortenBox A reserve A
  let φ (j : Fin 3) := restore (A.lower j) (A.upper j) reserve
  have hr := Int.natCast_nonneg reserve
  have hB : stretchedLatticeBox φ B = A :=
    restore_shortenBox hr hRoom (fun _ => ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)
  have hLo (j : Fin 3) : φ j (B.lower j) + reserve ≤ φ j (B.lower j + 1) := by
    have he : B.lower j = A.lower j := by
      change shorten (A.lower j) (A.upper j) reserve (A.lower j) = A.lower j
      simp [shorten]
    change restore _ _ _ (B.lower j) + reserve ≤ restore _ _ _ (B.lower j + 1)
    rw [he]
    unfold restore
    split_ifs <;> omega
  have hHi (j : Fin 3) : φ j (B.upper j - 1) + reserve ≤ φ j (B.upper j) := by
    have he : B.upper j = A.upper j - 2 * (reserve : ℤ) := by
      change shorten (A.lower j) (A.upper j) reserve (A.upper j) = _
      have h := hRoom j
      simp [shorten, show ¬A.upper j ≤ A.lower j by omega]
    have h := hRoom j
    change restore _ _ _ (B.upper j - 1) + reserve ≤ restore _ _ _ (B.upper j)
    rw [he]
    unfold restore
    split_ifs <;> omega
  obtain ⟨D, hD⟩ := C.exists_stretch_with_wallMargins hWide B hSub φ
    (fun _ => restore_strictMono hr) (fun _ _ => restore_phase hDvd _) reserve hLo hHi
  rw [hB] at hD
  exact ⟨D.castRegion hRead, hD⟩

end ContinuousRectangleTilings.EarlyWallReserve
