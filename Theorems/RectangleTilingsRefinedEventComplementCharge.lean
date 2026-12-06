import Theorems.RectangleTilingsStartingCutPartition
import Theorems.RectangleTilingsStartingCollarFamilyCharge
import Theorems.RectangleTilingsNativeEventProjectedBalance

/-! Zero charge of the refined projected exterior from the literal final slice. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- The complete direct starting collar has zero charge in the actual
projected palette, by its period-bar cover and the quotient map. -/
theorem StartingColumnCollar.directBase_projectedCharge_zero
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) (M : ℕ+)
    (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (C : StartingColumnCollar) (hCollar : ∀ k, (M : ℕ) ∣ C.collarWidth k) :
    finiteRegionCharge Q C.directBase = 0 := by
  have hFace (k : Fin 2) (j : Fin 3) : (C.face k).lower j ≤ (C.face k).upper j := by
    apply sub_nonneg.mp
    fin_cases k <;> fin_cases j <;>
      simp [StartingColumnCollar.face, openCornerRect_width, Nat.cast_add] <;> positivity
  obtain ⟨_, hCorner, _⟩ := C.positivePiece_widths 0
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
  have hz : finiteRegionCharge (periodPalette M) C.directBase =
      finiteRegionCharge (periodPalette M) ∅ := by
    rw [(FiniteRegionTiling.empty (periodPalette M)).charge_eq_zero]
    exact C.collar_charge_zero M hCollar hFace (fun j => sub_nonneg.mp (hCorner j))
  exact (finiteRegionCharge_eq_of_ideal_le (periodChargeIdeal_le_three hQ M hM) hz).trans
    (FiniteRegionTiling.empty Q).charge_eq_zero

namespace LiteralCohortTags

/-- Consecutive physical slice balance gives the raw cut charges.
Trimming protected starting collars leaves those charges unchanged.
The literal final slice then gives zero charge after deleting every
ordinary and direct arena, even when no stationary tiling was used. -/
theorem refinedCompilerExterior_charge_zero_of_finalSlice
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) (M : ℕ+)
    (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (F carrier : ι → Finset (Site 3)) (available : Finset (Site 3)) (width : ℕ)
    (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
    (core : Cut S level len start top → Finset (Site 3))
    (cover : ∀ z, CohortCoreCover M width (core z))
    (hFinal : finiteRegionCharge Q available = 0)
    (hRaw : ∀ z, finiteRegionCharge Q (cohortPrefixBase S level len start top F carrier z) = 0)
    (hRead : ∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val)
    (hPeriod : ∀ t k, (M : ℕ) ∣ (C t).collarWidth k)
    (hY : ∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1)
    (hZ : ∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) :
    let T := Cut S level len start top
    let D := ↥(startingCollarSlots S level len start top)
    let U := slotRawInput S level len start top F carrier
    let V := slotTrimmedInput S level len start top F carrier C
    let input (z : T) := (groups S level len start top z).biUnion V
    let arena (z : T) := input z ∪ core z
    let direct (t : D) := (C t).directBase
    let pieces : T ⊕ D → Finset (Site 3) := Sum.elim arena direct
    (∀ z : T, ((groups S level len start top z : Finset _) : Set _).PairwiseDisjoint U) →
    (∀ z : T, ((groups S level len start top z : Finset _) : Set _).PairwiseDisjoint V) →
    (∀ z, Disjoint (input z) (core z)) →
    (∀ x, pieces x ⊆ available) → Pairwise (fun x y => Disjoint (pieces x) (pieces y)) →
    finiteRegionCharge Q (available \ Finset.univ.biUnion pieces) = 0 := by
  classical
  intro T D U V input arena direct pieces hU hV hCore hInside hPair
  have hInput (z : T) : finiteRegionCharge Q (input z) = 0 := by
    rw [StartingColumnCollar.family_trimmed_projectedCharge_eq hQ M hM
      (groups S level len start top z) U V (hU z) (hV z) ?_]
    · exact hRaw z
    · intro t _
      by_cases ht : t ∈ startingCollarSlots S level len start top
      · let i : D := ⟨t, ht⟩
        exact Or.inr ⟨C i, (hRead i).symm, by simp [V, slotTrimmedInput, ht, i],
          hPeriod i, hY i, hZ i⟩
      · exact Or.inl (by simp [V, U, slotTrimmedInput, ht])
  have hz (p : T ⊕ D) : finiteRegionCharge Q (pieces p) = 0 := by
    cases p with
    | inl z =>
      change finiteRegionCharge Q (input z ∪ core z) = 0
      rw [finiteRegionCharge_union _ _ _ (hCore z), hInput z, (cover z).projected_charge_zero hQ hM, add_zero]
    | inr t =>
      exact (C t).directBase_projectedCharge_zero hQ M hM (hPeriod t)
  have hSub : Finset.univ.biUnion pieces ⊆ available :=
    Finset.biUnion_subset.mpr fun p _ => hInside p
  have hZero : finiteRegionCharge Q (Finset.univ.biUnion pieces) = 0 := by
    rw [finiteRegionCharge_biUnion_disjoint _ _ _ (fun _ ha _ hb hn => hPair hn)]
    exact Finset.sum_eq_zero (fun p _ => hz p)
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub, hFinal, hZero, sub_zero]

end LiteralCohortTags
end ContinuousRectangleTilings
