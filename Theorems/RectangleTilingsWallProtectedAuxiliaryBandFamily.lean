import Theorems.RectangleTilingsWallProtectedAuxiliaryBandWidthFirst

/-! Select all ordinary cut outlets together, preserving the literal per-cut positive covers. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_wallProtectedAuxiliaryBandFamily_widthFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard → ∃ transverse : ℕ, 0 < transverse ∧
    let time := 2 * C + (M : ℕ)
    ∀ {κ : Type} [Fintype κ] (A : HalfOpenLatticeBox 3) (U : κ → Finset (Site 3)) (bound : κ → ℕ)
      (cover : ∀ z, AuxiliaryBasePrimitiveCover M transverse (bound z) (U z))
      (movie : Fin 4) (start : κ → ℤ) (height : κ → ℕ),
    (∀ z, U z ⊆ A.finsetCells) → (∀ z, time ≤ height z) →
    Pairwise (fun z u => Disjoint (U z) (U u)) →
    ∃ b : ∀ z, Fin (cover z).count → HalfOpenLatticeBox 4,
      (∀ z, let I : Finset (Fin (cover z).count) := Finset.univ
        let ports := I.biUnion fun p => (b z p).finsetCells
        let full := extrudedRegion movie (start z) (height z) (U z)
        (∀ p, let normal := (cover z).normal p
          (b z p).lower (movie.succAbove normal) = ((cover z).box p).lower normal ∧
          (b z p).upper (movie.succAbove normal) = ((cover z).box p).upper normal ∧
          (b z p).upper movie = start z + (height z : ℤ) ∧
          (∀ j ≠ movie.succAbove normal, (C : ℤ) ≤ (b z p).upper j - (b z p).lower j ∧
            (b z p).upper j - (b z p).lower j < (C : ℤ) + (M : ℤ)) ∧
          ∀ j ≠ normal, guard ≤ (b z p).lower (movie.succAbove j) - A.lower j ∧
            guard ≤ A.upper j - (b z p).upper (movie.succAbove j)) ∧
        Pairwise (fun p q => Disjoint (b z p).finsetCells (b z q).finsetCells) ∧
        ports ⊆ full ∧ FiniteRegionTiling P (full \ ports) ∧
        finiteRegionCharge P ports = finiteRegionCharge P full) ∧
      Pairwise (fun p q : Σ z, Fin (cover z).count =>
        (projectedLatticeBox (b p.1 p.2) movie).SeparatedBy (projectedLatticeBox (b q.1 q.2) movie) guard) := by
  classical
  obtain ⟨C, hC, hFloor, select⟩ := hP.exists_wallProtectedPrimitiveExports_widthFirst_four M hM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨L, hL, select⟩ := select guard hGuard
  let transverse := L.toNat
  have hLNat : (transverse : ℤ) = L := Int.toNat_of_nonneg hL.le
  refine ⟨transverse, Int.natCast_pos.mp (hLNat.symm ▸ hL), ?_⟩
  intro time κ _ A U bound cover movie start height hWall hTime hCross
  let Key := Σ z, Fin (cover z).count
  let I : Finset Key := Finset.univ
  let B (p : Key) := (cover p.1).box p.2
  let normal (p : Key) := (cover p.1).normal p.2
  have hPrimitive (p : Key) : (B p).finsetCells ⊆ U p.1 := by
    intro x hx
    have h : x ∈ Finset.univ.biUnion (fun q => ((cover p.1).box q).finsetCells) :=
      Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _, hx⟩
    rwa [(cover p.1).cover] at h
  have hWide (p : Key) (j : Fin 3) (hj : j ≠ normal p) : L ≤ (B p).upper j - (B p).lower j :=
    hLNat ▸ ((cover p.1).geometry p.2).transverseFat j hj
  have hPos (p : Key) (j : Fin 3) : (B p).lower j < (B p).upper j := by
    by_cases hj : j = normal p
    · subst j
      exact ((cover p.1).geometry p.2).supportPositive
    · exact sub_pos.mp (hL.trans_le (hWide p j hj))
  have hNest (p : Key) : (B p).IsNestedIn A := fun j => by
    obtain ⟨hl, hu⟩ := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset (hPos p) ((hPrimitive p).trans (hWall p.1)) j
    exact ⟨hl, (hPos p j).le, hu⟩
  have hPair : Pairwise fun p q : Key => Disjoint (B p).finsetCells (B q).finsetCells := by
    rintro ⟨p, i⟩ ⟨q, j⟩ h
    by_cases he : p = q
    · subst q
      exact (cover p).disjoint (fun hj => h (congrArg (Sigma.mk p) hj))
    · exact (hCross he).mono (hPrimitive ⟨p, i⟩) (hPrimitive ⟨q, j⟩)
  have hCells : (I : Set Key).PairwiseDisjoint fun p => (B p).cells := by
    intro p _ q _ hn
    apply Set.disjoint_left.mpr
    intro x hp hq
    exact Finset.disjoint_left.mp (hPair hn) (((B p).mem_finsetCells_iff _).mpr hp)
      (((B q).mem_finsetCells_iff _).mpr hq)
  obtain ⟨ports, hAt, hMargin, hSeparate⟩ := select I A B normal movie (fun p => start p.1) (fun p => height p.1)
    hCells (fun p _ => hNest p) (fun p _ => hWide p) (fun p _ => hPos p (normal p))
    (fun p _ => ((cover p.1).geometry p.2).supportPeriod) (fun p _ => hTime p.1)
  let out (z : κ) (p : Fin (cover z).count) := ports ⟨z, p⟩
  refine ⟨out, ?_, fun {_ _} h => hSeparate (Finset.mem_univ _) (Finset.mem_univ _) h⟩
  intro z localKeys kept full
  let piece (p : Fin (cover z).count) := extrudedRegion movie (start z) (height z) ((cover z).box p).finsetCells
  have info (p : Fin (cover z).count) := hAt (⟨z, p⟩ : Key) (Finset.mem_univ _)
  have hCover : localKeys.biUnion piece = full := by
    dsimp only [localKeys, full, piece]
    rw [← extrudedRegion_biUnion, (cover z).cover]
  have hSub (p : Fin (cover z).count) : (out z p).finsetCells ⊆ piece p := (info p).2.2.2.2.1
  have hLocal (p : Fin (cover z).count) : FiniteRegionTiling P (piece p \ (out z p).finsetCells) :=
    (info p).2.2.2.2.2.1
  have hPiecePairs : Pairwise fun p q => Disjoint (piece p) (piece q) :=
    fun _ _ h => extrudedRegion_disjoint _ _ _ ((cover z).disjoint h)
  have hPortPairs : Pairwise fun p q => Disjoint (out z p).finsetCells (out z q).finsetCells :=
    fun p q h => (hPiecePairs h).mono (hSub p) (hSub q)
  have hKept : kept ⊆ full := hCover ▸ Finset.biUnion_mono (fun p _ => hSub p)
  have hPositive : FiniteRegionTiling P (full \ kept) := by
    rw [← hCover]
    exact FiniteRegionTiling.biUnion_relative localKeys piece (fun p => (out z p).finsetCells)
      (fun _ _ _ _ h => hPiecePairs h) (fun p _ => hSub p) (fun p _ => hLocal p)
  have hCharge := finiteRegionCharge_sdiff_of_subset P full kept hKept
  rw [hPositive.charge_eq_zero] at hCharge
  refine ⟨?_, hPortPairs, hKept, hPositive, (sub_eq_zero.mp hCharge.symm).symm⟩
  intro p
  obtain ⟨hl, hu, hf, hw, _, _, _⟩ := info p
  exact ⟨hl, hu, hf, hw, hMargin (⟨z, p⟩ : Key) (Finset.mem_univ _)⟩

end ContinuousRectangleTilings
