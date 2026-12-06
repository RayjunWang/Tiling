import Theorems.RectangleTilingsRawNeutralArrayRows
import Theorems.RectangleTilingsJointProtectedRowExports
import Theorems.RectangleTilingsProtectedStreamWidths
import Theorems.RectangleTilingsPrescribedArrayBirthStage

/-! Assemble actual neutral rows after one joint protected export selection. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators Classical

theorem exists_jointProtectedRowExports_four_withFloor {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor : ℕ) (G : ℤ) (hG : 0 ≤ G) :
    ∃ C minimum : ℕ, 0 < C ∧ floor ≤ C ∧ 0 < minimum ∧
      JointProtectedRowExportCompiler P M movie G C minimum := by
  obtain ⟨C, L, hC, hFloor, hL, build⟩ := hP.exists_separatedPrimitiveExports_four_withFloor M hM floor G hG
  obtain ⟨minimum, hMin, compile⟩ := exists_jointProtectedRowExports_of_exporter M movie G C L hC hL build
  exact ⟨C, minimum, hC, hFloor, hMin, compile⟩

namespace GroupedArrayTopExports

def castTop {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {upper bound : ℕ}
    {cut top : ℤ} {U : Finset (Site 3)}
    (R : GroupedArrayTopExports P M movie upper bound cut top U) (top' : ℤ) (hTop : top = top') :
    GroupedArrayTopExports P M movie upper bound cut top' U where
  cover := R.cover
  box := R.box
  support t := ⟨(R.support t).1, (R.support t).2.1, (R.support t).2.2.1.trans hTop, (R.support t).2.2.2⟩
  disjoint := R.disjoint
  contained := by rw [← hTop]; exact R.contained
  charge := by rw [← hTop]; exact R.charge

end GroupedArrayTopExports

/-- The original lower filling and the now-selected protected upper
filling are glued on their literal common cut. No old port is erased or
replaced by an algebraic charge assertion. -/
theorem positiveArrayBirthStage_of_lower_upper {P : Finset (Box 4)} {M : ℕ+}
    {movie : Fin 4} {scale upper bound n k H : ℕ}
    (a : Fin n → Atom P) (B : HalfOpenLatticeBox 3) (start : ℤ)
    (R : GroupedArrayTopExports P M movie upper bound (start + (k : ℤ)) (start + (H : ℤ))
      (B.finsetCells \ arrayRowBase movie scale a))
    (hScale : 0 < scale) (hHeight : ∀ j, (a j).height = k) (hk : k ≤ H)
    (hInside : ∀ j, (arrayFootprint movie (a j) scale).finsetCells ⊆ B.finsetCells)
    (hPair : Pairwise fun p q => Disjoint (arrayFootprint movie (a p) scale).finsetCells
      (arrayFootprint movie (a q) scale).finsetCells)
    (hLower : FiniteRegionTiling P (extrudedRegion movie start k B.finsetCells))
    (hUpper : FiniteRegionTiling P
      (literalTailRegion movie (start + (k : ℤ)) (start + (H : ℤ))
        (B.finsetCells \ arrayRowBase movie scale a) \ R.region)) :
    ∃ A : ArrayBoundary P movie scale,
      A.carriers.card = n ∧
      (∀ j, ((a j).tile, (a j).anchor) ∈ A.carriers ∧ A.atom ((a j).tile, (a j).anchor) = a j) ∧
      (∀ p ∈ A.carriers, A.height p = k) ∧
      PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) A R.region start H := by
  let arrays := arrayRowBase movie scale a
  have hArrays : arrays ⊆ B.finsetCells := Finset.biUnion_subset.mpr fun j _ => hInside j
  have hTail : literalTailRegion movie (start + (k : ℤ)) (start + (H : ℤ)) (B.finsetCells \ arrays) =
      extrudedRegion movie (start + (k : ℤ)) (H - k) (B.finsetCells \ arrays) := by
    simp only [literalTailRegion, add_sub_add_left_eq_sub, ← Nat.cast_sub hk, Int.toNat_natCast]
  have hSub : R.region ⊆ extrudedRegion movie (start + (k : ℤ)) (H - k) (B.finsetCells \ arrays) := by
    rw [← hTail]
    exact R.contained
  have hUpper' : FiniteRegionTiling P
      (extrudedRegion movie (start + (k : ℤ)) (H - k) (B.finsetCells \ arrays) \ R.region) := by
    rw [← hTail]
    exact hUpper
  have hEmpty (s : ℤ) (len : ℕ) : extrudedRegion movie s len ∅ = ∅ := by
    ext u
    simp [mem_extrudedRegion]
  have hOuter : FiniteRegionTiling P (extrudedRegion movie start (k + (H - k)) (B.finsetCells \ B.finsetCells)) := by
    simpa only [Finset.sdiff_self, hEmpty] using FiniteRegionTiling.empty P
  have hLower' : FiniteRegionTiling P (extrudedRegion movie start k (B.finsetCells \ (∅ : Finset (Site 3)))) := by
    simpa only [Finset.sdiff_empty] using hLower
  have hJoined := networkPrefix_assemble_with_exports movie start k (H - k) B.finsetCells B.finsetCells ∅ arrays R.region
    (Finset.Subset.refl _) (Finset.empty_subset _) hArrays hSub hOuter hLower' hUpper'
  have hRead : extrudedRegion movie (start + (k : ℤ)) (H - k) arrays =
      arrayOutputTail Finset.univ movie scale start H a := by
    have hh := row_literalTail_eq movie scale H start a hHeight hk
    simpa only [literalTailRegion, add_sub_add_left_eq_sub, ← Nat.cast_sub hk, Int.toNat_natCast] using hh
  have hWhole : FiniteRegionTiling P (extrudedRegion movie start H B.finsetCells \
      (arrayOutputTail Finset.univ movie scale start H a ∪ R.region)) := by
    simpa only [Nat.add_sub_of_le hk, hEmpty, Finset.empty_union, hRead] using hJoined
  exact positiveArrayBirthStage_of_prescribed a B start R hScale hHeight hk hInside hPair hWhole

/-- All raw rows use one protected selection before their positive
lower and upper pieces are joined. The count bound and exact two-sided
width bound survive into the actual array stages. -/
theorem protectedNeutralArrayBirth_of_rawFamily {P : Finset (Box 4)} {M : ℕ+}
    {movie : Fin 4} {scale lower minimum bound C : ℕ} {G : ℤ}
    (compiler : JointProtectedRowExportCompiler P M movie G C minimum)
    {κ : Type} [Fintype κ] (n : κ → ℕ) (a : ∀ q, Fin (n q) → Atom P)
    (B : κ → HalfOpenLatticeBox 3) (start : κ → ℤ) (k H : κ → ℕ)
    (raw : ∀ q, RawPrescribedNeutralArrayRow (M : ℕ) lower minimum bound movie scale (B q) (a q))
    (hScale : 0 < scale) (hHeight : ∀ q j, (a q j).height = k q) (hk : ∀ q, k q ≤ H q)
    (hRear : ∀ q, minimum ≤ H q - k q)
    (hRooms : Pairwise fun q r => Disjoint (B q).finsetCells (B r).finsetCells)
    (hInside : ∀ q j, (arrayFootprint movie (a q j) scale).finsetCells ⊆ (B q).finsetCells)
    (hPair : ∀ q, Pairwise fun p r => Disjoint (arrayFootprint movie (a q p) scale).finsetCells
      (arrayFootprint movie (a q r) scale).finsetCells)
    (hLower : ∀ q, FiniteRegionTiling P (extrudedRegion movie (start q) (k q) (B q).finsetCells)) :
    ∃ A : κ → ArrayBoundary P movie scale,
    ∃ R : ∀ q, GroupedArrayTopExports P M movie minimum bound (start q + (k q : ℤ)) (start q + (H q : ℤ))
      ((B q).finsetCells \ arrayRowBase movie scale (a q)),
      (∀ q, (A q).carriers.card = n q ∧
        (∀ j, ((a q j).tile, (a q j).anchor) ∈ (A q).carriers ∧
          (A q).atom ((a q j).tile, (a q j).anchor) = a q j) ∧
        (∀ p ∈ (A q).carriers, (A q).height p = k q) ∧
        PositiveArrayStage (B q).finsetCells (ArrayBoundary.empty P movie scale) (A q) (R q).region (start q) (H q)) ∧
      (∀ q t j, j ≠ movie.succAbove ((R q).cover.normal t) →
        (C : ℤ) ≤ ((R q).box t).upper j - ((R q).box t).lower j ∧
          ((R q).box t).upper j - ((R q).box t).lower j < (C : ℤ) + (M : ℤ)) ∧
      (Pairwise fun p q : Σ r : κ, Fin (R r).cover.count =>
        (projectedLatticeBox ((R p.1).box p.2) movie).SeparatedBy
          (projectedLatticeBox ((R q.1).box q.2) movie) G) ∧
      Fintype.card (Σ q : κ, Fin (R q).cover.count) ≤ Fintype.card κ * bound := by
  let U (q : κ) := (B q).finsetCells \ arrayRowBase movie scale (a q)
  let cover (q : κ) := (raw q).upperCover
  have hBases : Pairwise fun q r => Disjoint (U q) (U r) :=
    fun _ _ hn => (hRooms hn).mono Finset.sdiff_subset Finset.sdiff_subset
  obtain ⟨R₀, hBounds, hApart, hUpper, hCard⟩ := compiler bound U cover
    (fun q => start q + (k q : ℤ)) (fun q => H q - k q) hBases hRear
  have hTop (q : κ) : start q + (k q : ℤ) + ((H q - k q : ℕ) : ℤ) = start q + (H q : ℤ) := by
    rw [Nat.cast_sub (hk q)]
    ring
  let R (q : κ) := (R₀ q).castTop (start q + (H q : ℤ)) (hTop q)
  have hRetile (q : κ) : FiniteRegionTiling P
      (literalTailRegion movie (start q + (k q : ℤ)) (start q + (H q : ℤ)) (U q) \ (R q).region) := by
    have hh := hUpper q
    have he := congrArg (fun z => literalTailRegion movie (start q + (k q : ℤ)) z (U q)) (hTop q)
    dsimp only at he
    rw [he] at hh
    exact hh
  have hLocal (q : κ) := positiveArrayBirthStage_of_lower_upper (a q) (B q) (start q) (R q)
    hScale (hHeight q) (hk q) (hInside q) (hPair q) (hLower q) (hRetile q)
  choose A hCount hAtoms hHeights hStages using hLocal
  exact ⟨A, R, fun q => ⟨hCount q, hAtoms q, hHeights q, hStages q⟩, hBounds, hApart, hCard⟩

end ContinuousRectangleTilings.ProjectedArray
