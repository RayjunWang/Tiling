import Theorems.RectangleTilingsPositiveCentralForeignExterior

/-! Exact positive closure around literal target bottom and top ports. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes ProjectedRodExterior

theorem HasRegularEndpoints.finsetCells_subset {d C : ℕ} {B R : HalfOpenLatticeBox d}
    (hEndpoints : HasRegularEndpoints B C R) (hC : 0 < C)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j) : R.finsetCells ⊆ B.finsetCells := by
  intro u hu
  rw [HalfOpenLatticeBox.mem_finsetCells_iff] at hu ⊢
  intro j
  obtain ⟨lo, hlo, hi, hhi, hlEq, hhEq⟩ := hEndpoints j
  have hm := (regularIntervalCut_strictMonoOn (B.lower j) (regularBoxWidth B j) C hC).monotoneOn
  have hl := hm (Nat.zero_le _) hlo (Nat.zero_le lo)
  have hh := hm hhi (le_refl (regularBoxWidth B j / C)) hhi
  rw [regularIntervalCut_start _ _ _ hC (regularBoxWidth_ge B C hB j)] at hl
  rw [regularIntervalCut_end, regularBoxWidth_cast B C hB j] at hh
  have hz := hu j
  rw [hlEq, hhEq] at hz
  exact ⟨hl.trans hz.1, by omega⟩

theorem physical_ports_exterior_charge_zero {d : ℕ} {P : Finset (Box d)}
    (B W ports foreign : Finset (Site d)) (hW : W ⊆ B) (hPorts : ports ⊆ W)
    (hClear : Disjoint W foreign) (hInside : FiniteRegionTiling P (W \ ports))
    (hWhole : finiteRegionCharge P (B \ (ports ∪ foreign)) = 0) :
    finiteRegionCharge P (B \ (W ∪ foreign)) = 0 := by
  classical
  have hDisj : Disjoint (W \ ports) (B \ (W ∪ foreign)) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hu).1)
  have hBalance := finiteRegionCharge_union P (W \ ports) (B \ (W ∪ foreign)) hDisj
  rw [physical_ports_partition B W ports foreign hW hPorts hClear, hWhole,
    hInside.charge_eq_zero, zero_add] at hBalance
  exact hBalance.symm

/-- Combine the actual central foreign-carrier chart and the filled
literal target-port wrapper. Only the full physical residual charge is
assumed; the exterior charge and exact set-theoretic joins are derived.
`ports` can be the literal union of raw bottom and top windows. -/
theorem TwoAxisCondition.exists_positiveRawCentralPorts_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (NW NR : ℕ) :
    ∃ fat : ℕ, 0 < fat ∧ ∀ C : ℕ, 0 < C → 27 * fat < C →
      ∀ {V ι : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3)
        (I : Finset ι) (R : ι → HalfOpenLatticeBox 3) (ports : Finset (Site 3)),
      Fintype.card V ≤ NW → I.card ≤ NR →
      (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∀ v, HasRegularEndpoints B C (W v)) →
      RegionPathConnected LatticeUnitAdjacent
        (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))) →
      (B.finsetCells \ Finset.univ.biUnion (fun v => (W v).finsetCells)).Nonempty →
      (∀ r ∈ I, (R r).IsNestedIn B) →
      (∀ r ∈ I, ∀ j, (C : ℤ) ≤ (R r).upper j - (R r).lower j) →
      (∀ r ∈ I, NonspanningTwo B (R r)) →
      (∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (R r).lower j - B.lower j) →
      (∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (R r).upper j) →
      ((I : Set ι).Pairwise fun r t => (R r).SeparatedBy (R t) (6 * (C : ℤ) + 1)) →
      (∀ r ∈ I, ∀ v, (R r).SeparatedBy (W v) (3 * (C : ℤ) + 1)) →
      ports ⊆ Finset.univ.biUnion (fun v => (W v).finsetCells) →
      FiniteRegionTiling P ((Finset.univ.biUnion fun v => (W v).finsetCells) \ ports) →
      finiteRegionCharge P (B.finsetCells \ (ports ∪ I.biUnion fun r => (R r).finsetCells)) = 0 →
      FiniteRegionTiling P (B.finsetCells \ (ports ∪ I.biUnion fun r => (R r).finsetCells)) := by
  classical
  obtain ⟨fat, hFat, hFill⟩ := hP.exists_positiveCentralForeignExterior_three NW NR
  refine ⟨fat, hFat, ?_⟩
  intro C hC hWide V ι inst B W I R ports hNW hNR hB hEndpoints hConnected hNonempty
    hNest hInner hNonspan hLower hUpper hPair hClear hPorts hInside hWhole
  let wholeW := Finset.univ.biUnion fun v => (W v).finsetCells
  let foreign := I.biUnion fun r => (R r).finsetCells
  have hW : wholeW ⊆ B.finsetCells := by
    intro u hu
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
    exact (hEndpoints v).finsetCells_subset hC hB hv
  have hWClear : Disjoint wholeW foreign := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨v, _, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨r, hr, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp ((hClear r hr v).disjoint_finsetCells (by positivity)) hv hu
  have hZero := physical_ports_exterior_charge_zero B.finsetCells wholeW ports foreign hW hPorts hWClear hInside hWhole
  have hOutside := hFill C hC hWide B W I R hNW hNR hB hEndpoints hConnected hNonempty
    hNest hInner hNonspan hLower hUpper hPair hClear hZero
  exact FiniteRegionTiling.attach_physical_ports hW hPorts hWClear hInside hOutside

end ContinuousRectangleTilings
