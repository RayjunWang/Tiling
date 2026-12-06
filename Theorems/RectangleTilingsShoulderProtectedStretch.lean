import Theorems.RectangleTilingsOrdinaryArrayShoulderTemplate

/-! The original wall reserve survives enlargement in the interior. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover

theorem exists_stretch_preservingNormalProtection
    {M width bound reserve : ℕ} {U : Finset (Site 3)}
    (C : AuxiliaryBasePrimitiveCover M width bound U) (hWidth : 0 < width)
    (A : HalfOpenLatticeBox 3) (hU : U ⊆ A.finsetCells)
    (f : Fin 3 → ℤ → ℤ) (hMono : ∀ j, StrictMono (f j))
    (hPhase : ∀ j u, f j u ≡ u [ZMOD (M : ℤ)])
    (hWall : ∀ p, (C.box p).NormalWallMargins A (C.normal p) reserve ∧
      (C.box p).NormalContactWidth A (C.normal p) reserve) :
    ∃ D : AuxiliaryBasePrimitiveCover M width bound (stretchRegion f U),
      ∀ p, (D.box p).NormalWallMargins (stretchedLatticeBox f A) (D.normal p) reserve ∧
        (D.box p).NormalContactWidth (stretchedLatticeBox f A) (D.normal p) reserve := by
  classical
  let B (p : Fin C.count) := stretchedLatticeBox f (C.box p)
  have hPositive (p : Fin C.count) (j : Fin 3) : (C.box p).lower j < (C.box p).upper j := by
    by_cases hj : j = C.normal p
    · subst j
      exact (C.geometry p).supportPositive
    · exact sub_pos.mp ((Int.natCast_pos.mpr hWidth).trans_le ((C.geometry p).transverseFat j hj))
  have hPrim (p : Fin C.count) : AuxiliaryPeriodicPrimitive M width (B p) (C.normal p) := by
    refine ⟨hMono _ (C.geometry p).supportPositive, ?_, ?_⟩
    · let j := C.normal p
      have h := (hPhase j ((C.box p).upper j)).sub (hPhase j ((C.box p).lower j))
      exact Int.modEq_zero_iff_dvd.mp (h.trans (Int.modEq_zero_iff_dvd.mpr (C.geometry p).supportPeriod))
    · intro j hj
      exact ((C.geometry p).transverseFat j hj).trans (intervalLength_le_of_strictMono _ (hMono j) (hPositive p j).le)
  have hDisjoint : Pairwise fun p q => Disjoint (B p).finsetCells (B q).finsetCells := by
    intro p q hpq
    change Disjoint (stretchedLatticeBox f (C.box p)).finsetCells (stretchedLatticeBox f (C.box q)).finsetCells
    rw [← stretchRegion_box f hMono, ← stretchRegion_box f hMono]
    exact wireGridLiftCells_disjoint f hMono (C.disjoint hpq)
  have hCover : Finset.univ.biUnion (fun p => (B p).finsetCells) = stretchRegion f U := by
    calc
      _ = Finset.univ.biUnion (fun p => stretchRegion f (C.box p).finsetCells) :=
        Finset.biUnion_congr rfl (fun p _ => (stretchRegion_box f hMono (C.box p)).symm)
      _ = stretchRegion f (Finset.univ.biUnion (fun p => (C.box p).finsetCells)) :=
        (stretchRegion_biUnion f _ _).symm
      _ = _ := congrArg (stretchRegion f) C.cover
  let D : AuxiliaryBasePrimitiveCover M width bound (stretchRegion f U) :=
    ⟨C.count, C.count_le, B, C.normal, hPrim, hDisjoint, hCover⟩
  refine ⟨D, fun p => ?_⟩
  let j := C.normal p
  have hEnd := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset (hPositive p) ((C.box_subset p).trans hU) j
  obtain ⟨⟨hl, hu⟩, hw⟩ := hWall p
  constructor
  · constructor
    · exact hl.imp (congrArg (f j)) (fun h => h.trans (intervalLength_le_of_strictMono _ (hMono j) hEnd.1))
    · exact hu.imp (congrArg (f j)) (fun h => h.trans (intervalLength_le_of_strictMono _ (hMono j) hEnd.2))
  · intro hContact
    change f j ((C.box p).lower j) = f j (A.lower j) ∨
      f j ((C.box p).upper j) = f j (A.upper j) at hContact
    have hOld : (C.box p).lower j = A.lower j ∨ (C.box p).upper j = A.upper j :=
      hContact.imp (fun h => (hMono j).injective h) (fun h => (hMono j).injective h)
    exact (hw hOld).trans (intervalLength_le_of_strictMono _ (hMono j) (hPositive p j).le)

end ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.finiteRegionCharge_stretchRegion_exact_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (f : Fin 3 → ℤ → ℤ) (hMono : ∀ j, StrictMono (f j))
    (hPhase : ∀ j u, f j u ≡ u [ZMOD (M : ℤ)])
    (U : Finset (Site 3)) :
    finiteRegionCharge P (stretchRegion f U) = finiteRegionCharge P U := by
  have hDis : (U : Set (Site 3)).PairwiseDisjoint (fun p => (wireGridBlock f p).finsetCells) := by
    intro p _ q _ hne
    exact Finset.disjoint_left.mpr fun x hp hq =>
      Set.disjoint_left.mp (wireGridBlock_cells_disjoint f hMono hne)
        (((wireGridBlock f p).mem_finsetCells_iff x).mp hp)
        (((wireGridBlock f q).mem_finsetCells_iff x).mp hq)
  have hUnit (p : Site 3) :
      finiteRegionCharge P (wireGridBlock f p).finsetCells = finiteRegionCharge P {p} := by
    let B : HalfOpenLatticeBox 3 := ⟨p, fun j => p j + 1⟩
    let C := wireGridBlock f p
    have hB (j : Fin 3) : B.lower j ≤ B.upper j := by change p j ≤ p j + 1; omega
    have hC (j : Fin 3) : C.lower j ≤ C.upper j := (hMono j).monotone (hB j)
    have hWidth (j : Fin 3) :
        Nat.ModEq (M : ℕ) (latticeBoxSideLengths C j) (latticeBoxSideLengths B j) := by
      apply Int.natCast_modEq_iff.mp
      change (↑((C.upper j - C.lower j).toNat) : ℤ) ≡
        (↑((B.upper j - B.lower j).toNat) : ℤ) [ZMOD (M : ℤ)]
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hC j)), Int.toNat_of_nonneg (sub_nonneg.mpr (hB j))]
      exact (hPhase j (p j + 1)).sub (hPhase j (p j))
    have h := hP.finiteRegionCharge_eq_of_box_modEq_three M hM C.lower B.lower
      (latticeBoxSideLengths C) (latticeBoxSideLengths B) (fun j => hPhase j (p j)) hWidth
    rw [runGeometryBox_sideLengths_eq C hC, runGeometryBox_sideLengths_eq B hB] at h
    have hS : B.finsetCells = {p} := by
      ext q
      rw [B.mem_finsetCells_iff, Finset.mem_singleton]
      refine ⟨fun h => funext fun j => ?_, fun h => h ▸ fun j => ⟨le_rfl, by change p j < p j + 1; omega⟩⟩
      obtain ⟨hL, hR⟩ := h j
      change p j ≤ q j at hL
      change q j < p j + 1 at hR
      omega
    rwa [← hS]
  change finiteRegionCharge P (U.biUnion (fun p => (wireGridBlock f p).finsetCells)) = _
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion hDis]
  exact Finset.sum_congr rfl (fun p _ => by simpa [finiteRegionCharge] using hUnit p)

end ContinuousRectangleTilings
