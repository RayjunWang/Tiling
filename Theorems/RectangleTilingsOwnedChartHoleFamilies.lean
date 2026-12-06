import Theorems.RectangleTilingsMarkedChartHoleFamilies

/-! Group actual bounded stationary obstacles by their real chart owners. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

/-- Several original physical or array boxes may have the same owner.
Enumerating each actual owner fibre gives a checked per-cell inventory
with precisely the original union; no injective individual-owner map
or preassembled cell catalogue is assumed. -/
theorem ExteriorFatChart.install_ownedHoleFamilies {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) {ι : Type} (I : Finset ι) (box : ι → HalfOpenLatticeBox 3)
    (owner : ι → Fin A.count) (oldCount minimum oldBound clearance : ℕ)
    (hCount : I.card ≤ oldCount)
    (hNest : ∀ p ∈ I, (box p).IsNestedIn (A.cell (owner p)))
    (hWidth : ∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      (box p).upper j - (box p).lower j ≤ (oldBound : ℤ))
    (hClear : ∀ p ∈ I, A.HoleClear clearance (owner p) (box p))
    (hSep : (I : Set ι).Pairwise fun p q => (box p).SeparatedBy (box q) (clearance : ℤ)) :
    ∃ (n : Fin A.count → ℕ) (H : ∀ v, Fin (n v) → HalfOpenLatticeBox 3),
      (∀ v, n v ≤ oldCount) ∧
      (∀ v p, (H v p).IsNestedIn (A.cell v)) ∧
      (∀ v p j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
        (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) ∧
      (∀ v p, A.HoleClear clearance v (H v p)) ∧
      (∀ v, Pairwise fun p q => (H v p).SeparatedBy (H v q) (clearance : ℤ)) ∧
      (Finset.univ.biUnion fun v => Finset.univ.biUnion fun p => (H v p).finsetCells) =
        I.biUnion (fun p => (box p).finsetCells) := by
  let fibre (v : Fin A.count) := I.filter fun p => owner p = v
  let n (v : Fin A.count) := (fibre v).card
  let e (v : Fin A.count) : Fin (n v) ≃ ↥(fibre v) := (fibre v).equivFin.symm
  let H (v : Fin A.count) (j : Fin (n v)) := box (e v j).val
  have hMem (v : Fin A.count) (j : Fin (n v)) :
      (e v j).val ∈ I ∧ owner (e v j).val = v := Finset.mem_filter.mp (e v j).property
  refine ⟨n, H, fun v => (Finset.card_filter_le _ _).trans hCount, ?_, ?_, ?_, ?_, ?_⟩
  · intro v p
    simpa only [(hMem v p).2] using hNest _ (hMem v p).1
  · intro v p
    exact hWidth _ (hMem v p).1
  · intro v p
    simpa only [(hMem v p).2] using hClear _ (hMem v p).1
  · intro v p q hn
    exact hSep (hMem v p).1 (hMem v q).1
      (fun he => hn ((e v).injective (Subtype.ext he)))
  · ext u
    constructor
    · intro hu
      obtain ⟨v, _, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨(e v p).val, (hMem v p).1, hu⟩
    · intro hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      have hm : p ∈ fibre (owner p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨owner p, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨(e (owner p)).symm ⟨p, hm⟩, Finset.mem_univ _, ?_⟩⟩
      simpa only [H, Equiv.apply_symm_apply] using hu

theorem TwoAxisCondition.exists_positiveOwnedChartHoleFamilies_three_periodBound
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧ ∀ N oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region) {ι : Type}
      (I : Finset ι) (box : ι → HalfOpenLatticeBox 3) (owner : ι → Fin A.count),
      A.count ≤ N → I.card ≤ oldCount →
      (∀ p ∈ I, (box p).IsNestedIn (A.cell (owner p))) →
      (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
        (box p).upper j - (box p).lower j ≤ (oldBound : ℤ)) →
      (∀ p ∈ I, A.HoleClear clearance (owner p) (box p)) →
      ((I : Set ι).Pairwise fun p q => (box p).SeparatedBy (box q) (clearance : ℤ)) →
      finiteRegionCharge P (region \ I.biUnion (fun p => (box p).finsetCells)) = 0 →
      FiniteRegionTiling P (region \ I.biUnion (fun p => (box p).finsetCells)) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_positiveMarkedFaceHoleFamilies_three_periodBound
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, hMinimumPeriod, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMinimum, hMinimumPeriod, fun N oldCount oldBound => ?_⟩
  obtain ⟨fat, clearance, hFat, hClearance, fill⟩ := fill N oldCount oldBound
  refine ⟨fat, clearance, hFat, hClearance, ?_⟩
  intro region A ι I box owner hN hCount hNest hWidth hClear hSep hZero
  obtain ⟨n, H, hCount', hNest', hWidth', hClear', hSep', hLiteral⟩ :=
    A.install_ownedHoleFamilies I box owner oldCount minimum oldBound clearance hCount hNest hWidth hClear hSep
  have hResult := fill A id n H Function.injective_id hN hCount' hNest' hWidth' hClear' hSep'
  rw [hLiteral] at hResult
  exact hResult hZero

theorem TwoAxisCondition.exists_positiveOwnedChartHoleFamilies_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ N oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region) {ι : Type}
      (I : Finset ι) (box : ι → HalfOpenLatticeBox 3) (owner : ι → Fin A.count),
      A.count ≤ N → I.card ≤ oldCount →
      (∀ p ∈ I, (box p).IsNestedIn (A.cell (owner p))) →
      (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
        (box p).upper j - (box p).lower j ≤ (oldBound : ℤ)) →
      (∀ p ∈ I, A.HoleClear clearance (owner p) (box p)) →
      ((I : Set ι).Pairwise fun p q => (box p).SeparatedBy (box q) (clearance : ℤ)) →
      finiteRegionCharge P (region \ I.biUnion (fun p => (box p).finsetCells)) = 0 →
      FiniteRegionTiling P (region \ I.biUnion (fun p => (box p).finsetCells)) :=
  (hP.exists_positiveOwnedChartHoleFamilies_three_periodBound).imp fun _ h =>
    And.intro h.1 (fun M hM hDM =>
      (h.2 M hM hDM).imp fun _ hm => And.intro hm.1 hm.2.2)

end ContinuousRectangleTilings
