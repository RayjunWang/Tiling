import Theorems.RectangleTilingsMixedCohortExteriorFill

/-! Positive cap filling by a routed bounded-hole chart of actual array footprints. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule ProjectedArray

/-- With the output arrays placed in one protected core room, the
literal upper cap is filled positively from its zero total charge.
The local fillers and crossing packets come from the proved D3 theorem. -/
theorem TwoAxisCondition.exists_positive_actualCohortCapFromMacroArrays {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ aMin : ℕ, 0 < aMin ∧
      ∀ a : ℕ, aMin ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ (Moriginal : ℕ+) (N maxArrays : ℕ), ∃ G margin : ℕ, 0 < G ∧
      ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
        {g : ℤ} {L : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch L}
        (X : ProtectedCohortExterior L branch)
        (chart : ∀ t, CohortInputBoxChart g (branch t).input (branch t).window),
        Fintype.card (X.UpperSlot chart) ≤ N → (G : ℤ) ≤ g →
        ∀ (root cap : V), (∀ v, Relation.ReflTransGen L.roomAdjacent root v) →
        ∀ {P : Finset (Box 4)} (i : Fin 4) (front clearance : ℕ),
          (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (Moriginal : ℕ)) → margin ≤ clearance →
          ∀ A : PhysicalCohortArrayPattern P Moriginal i X.physicalInput (L.roomCore cap) a clearance front maxArrays,
          finiteRegionCharge Q (X.inner \ A.region) = 0 → FiniteRegionTiling Q (X.inner \ A.region) := by
  obtain ⟨D, hD, hRoute⟩ := hQ.exists_routedFatComplex_macroHole_fill_three
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨aMin, ha, hRoute⟩ := hRoute M hM hDM
  refine ⟨aMin, ha, ?_⟩
  intro a hA haM Moriginal N maxArrays
  let macroBound := 2 * (M : ℕ) * (Moriginal : ℕ)
  let C := puncturedBoxChargeCatalogueThree Q M maxArrays
  have hMacroPos : 0 < macroBound := Nat.mul_pos (Nat.mul_pos (by decide) M.pos) Moriginal.pos
  have hMacroDiv : (M : ℕ) ∣ macroBound := (dvd_mul_left (M : ℕ) 2).trans (dvd_mul_right _ _)
  have hMacroBig : 2 * (M : ℕ) ≤ macroBound := by
    have hOne : 1 ≤ (Moriginal : ℕ) := Moriginal.pos
    simpa only [macroBound, mul_one] using Nat.mul_le_mul_left (2 * (M : ℕ)) hOne
  have hMacroOrig : (Moriginal : ℕ) ≤ macroBound := by
    have h : 1 ≤ 2 * (M : ℕ) := by have hp := M.pos; omega
    simpa only [one_mul] using Nat.mul_le_mul_right (Moriginal : ℕ) h
  obtain ⟨K, gap, width, heightMin, hFill⟩ :=
    hRoute a hA haM macroBound N maxArrays (a * (Moriginal : ℕ)) C hMacroPos hMacroDiv hMacroBig
  let reach := a * (M : ℕ) + gap
  let span := 2 * gap + K * (a * (M : ℕ) + M + gap)
  let G := 2 * reach + span + width + heightMin + 1
  refine ⟨G, reach, by dsimp [G]; omega, ?_⟩
  intro V E I _ _ _ g L branch X chart hN hG root cap hConn P i front clearance hOrig hClear A hZero
  have hg : 0 < g := by dsimp [G] at hG; omega
  let Slots := X.UpperSlot chart
  letI : LinearOrder Slots := LinearOrder.lift' (Fintype.equivFin Slots) (Fintype.equivFin Slots).injective
  let B := X.upperBox chart
  let old := X.capArrayIndices chart cap A
  let H (_ : Slots) (q : Fin A.count) := arrayFootprint i (A.array q) a
  let R := X.capSlot chart cap
  have hCells : Pairwise (fun t s : Slots => Disjoint (B t).cells (B s).cells) := by
    intro t s hne
    apply Set.disjoint_left.mpr
    intro u ht hs
    exact Finset.disjoint_left.mp (X.upperBox_pairwiseDisjoint chart hg hne)
      (((B t).mem_finsetCells_iff u).mpr ht) (((B s).mem_finsetCells_iff u).mpr hs)
  have hMin (t : Slots) (j : Fin 3) : g ≤ (B t).upper j - (B t).lower j := X.upperBox_width chart t j
  have hDepth (t : Slots) : heightMin ≤ depth (B t) := by
    change heightMin ≤ ((B t).upper 0 - (B t).lower 0).toNat
    have hl := hMin t 0
    dsimp [G] at hG
    omega
  have hFrame : ((2 * reach + span : ℕ) : ℤ) ≤ g := by dsimp [G] at hG; omega
  obtain ⟨frame, frameWide⟩ := exists_cohortRoutingFrames B g hMin reach span hFrame
  have hOld (t : Slots) (q : Fin A.count) (hq : q ∈ old t) := X.capArray_geometry chart cap A hq
  have hThickness (_t : Slots) (q : Fin A.count) (j : Fin 3) :
      (a : ℤ) ≤ (H _t q).upper j - (H _t q).lower j ∧
        (H _t q).upper j - (H _t q).lower j ≤ ((a * (Moriginal : ℕ) : ℕ) : ℤ) := by
    obtain ⟨n, hn, he⟩ := X.capArray_macroWidths cap A hOrig q j
    change (a : ℤ) ≤ (arrayFootprint i (A.array q) a).upper j -
      (arrayFootprint i (A.array q) a).lower j ∧ _ at ⊢
    rw [he]
    have hOne : 1 ≤ (n : ℕ) := n.pos
    have hSize : a ≤ a * (n : ℕ) := by
      simpa only [mul_one] using Nat.mul_le_mul_left a hOne
    exact ⟨by exact_mod_cast hSize, by exact_mod_cast Nat.mul_le_mul_left a hn⟩
  have hSep (t : Slots) : (old t : Set (Fin A.count)).Pairwise
      (fun p q => (H t p).SeparatedBy (H t q) (gap : ℤ)) := by
    intro p _ q _ hpq
    have hc : (gap : ℤ) ≤ clearance := by
      dsimp [reach] at hClear
      exact_mod_cast (show gap ≤ clearance by omega)
    change (arrayFootprint i (A.array p) a).SeparatedBy (arrayFootprint i (A.array q) a) (gap : ℤ)
    obtain ⟨j, h | h⟩ := A.separated p q hpq
    · exact ⟨j, Or.inl (by omega)⟩
    · exact ⟨j, Or.inr (by omega)⟩
  have hAlphabet (t : Slots) : finiteRegionCharge Q
      ((B t).finsetCells \ (old t).biUnion (fun q => (H t q).finsetCells)) ∈ C := by
    classical
    by_cases ht : t = R
    · change t = X.capSlot chart cap at ht
      have he : old t = Finset.univ := by simp [old, ProtectedCohortExterior.capArrayIndices, ht]
      rw [he]
      apply hQ.puncturedBox_charge_mem_catalogue_three M M.pos hM A.count_le (B t) (H t)
      · intro p _ q _ hpq
        have hs := hSep t (show p ∈ old t by rw [he]; exact Finset.mem_univ _)
          (show q ∈ old t by rw [he]; exact Finset.mem_univ _) hpq
        exact hs.disjoint_finsetCells (Int.natCast_nonneg _)
      · intro q
        exact (hOld t q (by rw [he]; exact Finset.mem_univ _)).1.finsetCells_subset
    · change t ≠ X.capSlot chart cap at ht
      have he : old t = ∅ := by simp [old, ProtectedCohortExterior.capArrayIndices, ht]
      have h := hQ.puncturedBox_charge_mem_catalogue_three M M.pos hM
        (Nat.zero_le maxArrays) (B t) (fun _ : Fin 0 => B t) (fun j => j.elim0) (fun j => j.elim0)
      simpa [C, he] using h
  have hJoin := X.upper_punctured_cover_eq chart cap A hg
  have hq : finiteRegionCharge Q (Finset.univ.biUnion fun t => (B t).finsetCells \
      (old t).biUnion (fun q => (H t q).finsetCells)) = 0 := by
    change finiteRegionCharge Q _ = 0
    rw [show ((Finset.univ : Finset Slots).biUnion fun t => (B t).finsetCells \
      (old t).biUnion (fun q => (H t q).finsetCells)) = X.inner \ A.region from hJoin]
    exact hZero
  have hTile := hFill B old H hN hCells
    (fun t j => by have h := hMin t j; dsimp [G] at hG; omega)
    (fun t j => by have h := hMin t j.succ; dsimp [G] at hG; omega) hDepth
    (X.capArrayIndices_count chart cap A) (fun t q hq => (hOld t q hq).1)
    (fun t q _ => hThickness t q) ?_ hSep ?_
    (X.upperAdjacent chart) ⟨none, L.roomCoreSlot root⟩ (X.upperAdjacent_symm chart)
    (X.upperConnected chart root hConn) hAlphabet hq frame (by simpa [span] using frameWide)
    (fun t s ht hadj => X.capArrayHoles_avoid_faceFrame chart cap A hClear (frame t s ht hadj))
  · exact hJoin ▸ hTile
  · intro t q hq j
    have h : (B t).lower j + (clearance : ℤ) ≤ (H t q).lower j ∧
        (H t q).upper j + (clearance : ℤ) ≤ (B t).upper j := (hOld t q hq).2 j
    have hc : (gap : ℤ) ≤ clearance := by
      dsimp [reach] at hClear
      exact_mod_cast (show gap ≤ clearance by omega)
    exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  · intro t q _ j
    obtain ⟨n, hn, he⟩ := X.capArray_macroWidths cap A hOrig q j.succ
    exact ⟨n, hn.trans hMacroOrig, he⟩

theorem ProtectedCohortExterior.upper_auxiliaryCharge_zero
    {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    {g : ℤ} {L : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch L}
    (X : ProtectedCohortExterior L branch) (hg : 0 < g)
    {P : Finset (Box 4)} {M : ℕ+} {i : Fin 4} {a clearance front bound width : ℕ}
    (cap : V) (A : PhysicalCohortArrayPattern P M i X.physicalInput (L.roomCore cap) a clearance front bound)
    (core : CohortCoreCover M width X.lowerCore) (c d : ℕ+) (hcd : Nat.Coprime c d) :
    finiteRegionCharge (auxiliaryBarPalette M c d) (X.inner \ A.region) = 0 := by
  rw [X.inner_eq_physicalInput_union_lowerCore]
  exact A.complement_auxiliaryCharge_zero core c d hcd
    ((L.roomCore_subset_innerNetwork cap).trans Finset.subset_union_left)
    (X.physicalInput_disjoint_lowerCore hg)

end ContinuousRectangleTilings

