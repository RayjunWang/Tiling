import Theorems.RectangleTilingsProtectedNeutralArrayBirth

/-! Prescribed neutral array births with literal outlets from an independently
chosen positive upper filling. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem positiveArrayBirthStage_of_literalPorts {n k height : ℕ}
    (a : Fin n → Atom P) (B : HalfOpenLatticeBox 3) (start : ℤ)
    (U : Finset (Site 4))
    (hPart : U ⊆ extrudedRegion movie (start + (k : ℤ))
      (height - k) (B.finsetCells \ arrayRowBase movie scale a))
    (hScale : 0 < scale) (hHeight : ∀ j, (a j).height = k) (hk : k ≤ height)
    (hInside : ∀ j, (arrayFootprint movie (a j) scale).finsetCells ⊆ B.finsetCells)
    (hPair : Pairwise fun p q => Disjoint (arrayFootprint movie (a p) scale).finsetCells
      (arrayFootprint movie (a q) scale).finsetCells)
    (hTile : FiniteRegionTiling P (extrudedRegion movie start height B.finsetCells \
      (arrayOutputTail Finset.univ movie scale start height a ∪ U))) :
    ∃ A : ArrayBoundary P movie scale,
      A.carriers.card = n ∧
      (∀ j, ((a j).tile, (a j).anchor) ∈ A.carriers ∧
        A.atom ((a j).tile, (a j).anchor) = a j) ∧
      (∀ p ∈ A.carriers, A.height p = k) ∧
      PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) A U start height := by
  classical
  obtain ⟨A, hCard, hAtom, _, hTail, hRead⟩ :=
    ArrayBoundary.exists_of_placed (movie := movie) (Finset.univ : Finset (Fin n)) a hScale (fun {_} _ {_} _ hd => hPair hd)
  have hFit : A.Fits B.finsetCells height := by
    intro p hp
    obtain ⟨q, _, hEq⟩ := hRead p hp
    exact ⟨(congrArg Atom.height hEq).trans_le ((hHeight q).trans_le hk), by simpa only [hEq] using hInside q⟩
  have hPort : U ⊆ extrudedRegion movie start height (B.finsetCells \ arrayRowBase movie scale a) := by
    intro u hu
    have hm := hPart hu
    have h := (mem_extrudedRegion _ _ _ _ _).mp hm
    have hK : (k : ℤ) ≤ height := by exact_mod_cast hk
    refine (mem_extrudedRegion _ _ _ _ _).mpr ⟨?_, ?_, h.2.2⟩
    · have := h.1
      omega
    · have hh := h.2.1
      rw [Nat.cast_sub hk] at hh
      omega
  have hPortSub : U ⊆ extrudedRegion movie start height B.finsetCells := by
    intro u hu
    obtain ⟨hlo, hhi, hx⟩ := (mem_extrudedRegion _ _ _ _ _).mp (hPort hu)
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hlo, hhi, (Finset.mem_sdiff.mp hx).1⟩
  have hDis : Disjoint U (A.above start height) := by
    rw [hTail start height]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have h := (mem_extrudedRegion _ _ _ _ _).mp (hPort hu)
    obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_sdiff.mp h.2.2).2 (Finset.mem_biUnion.mpr
      ⟨j, hj, (mem_extrudedRegion _ _ _ _ _).mp hv |>.2.2⟩)
  have hEmpty : (ArrayBoundary.empty P movie scale).below start = ∅ := by
    simp [ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]
  refine ⟨A, by simpa using hCard, (fun j => hAtom j (Finset.mem_univ _)), ?_,
    by simp [ArrayBoundary.Fits, ArrayBoundary.empty], hFit, hPortSub, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, _, he⟩ := hRead p hp
    exact (congrArg Atom.height he).trans (hHeight j)
  · rw [hEmpty]
    simp
  · rwa [hEmpty, Finset.empty_union]
  · rw [hEmpty, Finset.empty_union, hTail start height, Finset.union_comm]
    exact hTile


theorem positiveArrayBirthStage_of_extrudedTail {P : Finset (Box 4)} 
    {movie : Fin 4} {scale n k H : ℕ}
    (a : Fin n → Atom P) (B : HalfOpenLatticeBox 3) (start : ℤ)
    (U : Finset (Site 4))
    (hU : U ⊆ extrudedRegion movie (start + (k : ℤ))
      (H - k) (B.finsetCells \ arrayRowBase movie scale a))
    (hScale : 0 < scale) (hHeight : ∀ j, (a j).height = k) (hk : k ≤ H)
    (hInside : ∀ j, (arrayFootprint movie (a j) scale).finsetCells ⊆ B.finsetCells)
    (hPair : Pairwise fun p q => Disjoint (arrayFootprint movie (a p) scale).finsetCells
      (arrayFootprint movie (a q) scale).finsetCells)
    (hLower : FiniteRegionTiling P (extrudedRegion movie start k B.finsetCells))
    (hUpper : FiniteRegionTiling P
      (extrudedRegion movie (start + (k : ℤ)) (H - k)
        (B.finsetCells \ arrayRowBase movie scale a) \ U)) :
    ∃ A : ArrayBoundary P movie scale,
      A.carriers.card = n ∧
      (∀ j, ((a j).tile, (a j).anchor) ∈ A.carriers ∧ A.atom ((a j).tile, (a j).anchor) = a j) ∧
      (∀ p ∈ A.carriers, A.height p = k) ∧
      PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) A U start H := by
  let arrays := arrayRowBase movie scale a
  have hArrays : arrays ⊆ B.finsetCells := Finset.biUnion_subset.mpr fun j _ => hInside j
  have hSub := hU
  have hUpper' := hUpper
  have hEmpty (s : ℤ) (len : ℕ) : extrudedRegion movie s len ∅ = ∅ := by
    ext u
    simp [mem_extrudedRegion]
  have hOuter : FiniteRegionTiling P (extrudedRegion movie start (k + (H - k)) (B.finsetCells \ B.finsetCells)) := by
    simpa only [Finset.sdiff_self, hEmpty] using FiniteRegionTiling.empty P
  have hLower' : FiniteRegionTiling P (extrudedRegion movie start k (B.finsetCells \ (∅ : Finset (Site 3)))) := by
    simpa only [Finset.sdiff_empty] using hLower
  have hJoined := networkPrefix_assemble_with_exports movie start k (H - k) B.finsetCells B.finsetCells ∅ arrays U
    (Finset.Subset.refl _) (Finset.empty_subset _) hArrays hSub hOuter hLower' hUpper'
  have hRead : extrudedRegion movie (start + (k : ℤ)) (H - k) arrays =
      arrayOutputTail Finset.univ movie scale start H a := by
    have hh := row_literalTail_eq movie scale H start a hHeight hk
    simpa only [literalTailRegion, add_sub_add_left_eq_sub, ← Nat.cast_sub hk, Int.toNat_natCast] using hh
  have hWhole : FiniteRegionTiling P (extrudedRegion movie start H B.finsetCells \
      (arrayOutputTail Finset.univ movie scale start H a ∪ U)) := by
    simpa only [Nat.add_sub_of_le hk, hEmpty, Finset.empty_union, hRead] using hJoined
  exact positiveArrayBirthStage_of_literalPorts a B start U hU hScale hHeight hk hInside hPair hWhole

end ContinuousRectangleTilings.ProjectedArray
