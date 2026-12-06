import Theorems.RectangleTilingsAppendCapLookahead
import Theorems.RectangleTilingsPreselectedTransverseLanes

/-! Every dormant parking address is filled positively in the cap.
Such envelopes emit no sources, leaving the exact original omission. -/

set_option autoImplicit false
set_option maxHeartbeats 5900000
noncomputable section

namespace ContinuousRectangleTilings.PreselectedTransverseLanes

open scoped Classical

theorem exists_capWithFixedParkingBank_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ,
    ∀ {ι τ κ : Type} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
      {I : Finset ι} {F : ι → HalfOpenLatticeBox 3} {start : ℤ} {height pad coarse : ℕ}
      {radius space : ℤ} (X : MixedCapCollars P M movie A I F start height pad coarse radius space)
      {mesh : ℕ+} {phase : Site 3} {keys : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
      {side gap margin : ℕ} (L : PreselectedTransverseLanes mesh phase A keys J O side gap margin),
    let bank := keys.product (Finset.univ : Finset (Fin 3))
    let large := max cutoff (max pad coarse)
    cutoff ≤ height → 0 ≤ space →
    large ≤ side → 2 * space ≤ (side : ℤ) →
    (∀ j, (large : ℤ) ≤ A.upper j - A.lower j ∧ 2 * space ≤ A.upper j - A.lower j) →
    (M : ℕ) ∣ side → 0 < margin → 4 * coarse ≤ margin → 6 * coarse + 1 ≤ gap →
    (∀ p ∈ I, ∀ q ∈ bank, (X.outer p).SeparatedBy (L.box q) (6 * (coarse : ℤ) + 1)) →
    ∃ emptyHole : τ × Fin 3 → HalfOpenLatticeBox 3,
    ∃ Y : MixedCapCollars P M movie A (I.disjSum bank) (Sum.elim F emptyHole) start height pad coarse radius space,
      (I.disjSum bank).biUnion (fun p => ((Sum.elim F emptyHole) p).finsetCells) =
        I.biUnion (fun p => (F p).finsetCells) ∧
      (∀ p, Y.outer (.inl p) = X.outer p) ∧
      (∀ q, Y.outer (.inr q) = L.box q) ∧
      (∀ q (hq : q ∈ bank), (Y.collars ⟨.inr q, Finset.inr_mem_disjSum.mpr hq⟩).count = 0) ∧
      (∀ q : ↥I, (Y.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = (X.collars q).count) ∧
      (∀ q ∈ bank, (emptyHole q).finsetCells = ∅) := by
  obtain ⟨cutoff, attach⟩ := hP.exists_appendCapLookahead_four M hM
  refine ⟨cutoff, ?_⟩
  intro ι τ κ movie A I F start height pad coarse radius space X mesh phase keys J O side gap margin L
    bank large hHeight hSpace hSide hSideSpace hBase hPeriod hMargin hWall hGap hApart
  have hKey (p : τ × Fin 3) (hp : p ∈ bank) : p.1 ∈ keys := (Finset.mem_product.mp hp).1
  have hWidth (p : τ × Fin 3) (hp : p ∈ bank) (j : Fin 3) :
      (large : ℤ) ≤ (L.box p).upper j - (L.box p).lower j ∧
        2 * space ≤ (L.box p).upper j - (L.box p).lower j := by
    by_cases hj : j = p.2
    · subst j
      rw [L.normal_lower _ (hKey p hp), L.normal_upper _ (hKey p hp)]
      exact hBase p.2
    · rw [L.transverse_width _ (hKey p hp) _ hj]
      exact ⟨Int.ofNat_le.mpr hSide, hSideSpace⟩
  have hSpan (p : τ × Fin 3) (hp : p ∈ bank) :
      ProjectedRodExterior.NonspanningTwo A (L.box p) := by
    let i := p.2.succAbove (0 : Fin 2)
    let j := p.2.succAbove (1 : Fin 2)
    have hPositive (k : Fin 3) (hk : k ≠ p.2) : A.lower k < (L.box p).lower k := by
      have hh := (L.transverse_margin p (hKey p hp) k hk).1
      have hm := Int.natCast_pos.mpr hMargin
      omega
    exact ⟨i, j, fun he => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective he),
      Or.inl (hPositive i (Fin.succAbove_ne _ _)), Or.inl (hPositive j (Fin.succAbove_ne _ _))⟩
  apply attach X bank L.box hHeight hSpace (fun p hp => L.nested p (hKey p hp)) _ _ hSpan _ _ _ hApart
  · intro p hp j
    exact ⟨(Int.ofNat_le.mpr (le_max_left cutoff (max pad coarse))).trans (hWidth p hp j).1,
      (hWidth p hp j).2,
      (Int.ofNat_le.mpr (le_max_right cutoff (max pad coarse))).trans (hWidth p hp j).1⟩
  · intro p hp
    let i := p.2.succAbove (0 : Fin 2)
    let j := p.2.succAbove (1 : Fin 2)
    refine ⟨i, j, fun he => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective he), ?_, ?_⟩
    · rw [L.transverse_width p (hKey p hp) i (Fin.succAbove_ne _ _)]
      exact Int.natCast_dvd_natCast.mpr hPeriod
    · rw [L.transverse_width p (hKey p hp) j (Fin.succAbove_ne _ _)]
      exact Int.natCast_dvd_natCast.mpr hPeriod
  · intro p hp j
    by_cases hj : j = p.2
    · subst j
      exact Or.inl (L.normal_lower p (hKey p hp))
    · have hh := (L.transverse_margin p (hKey p hp) j hj).1
      have hm : 4 * (coarse : ℤ) ≤ margin := by exact_mod_cast hWall
      exact Or.inr (by omega)
  · intro p hp j
    by_cases hj : j = p.2
    · subst j
      exact Or.inl (L.normal_upper p (hKey p hp))
    · have hh := (L.transverse_margin p (hKey p hp) j hj).2
      have hm : 4 * (coarse : ℤ) ≤ margin := by exact_mod_cast hWall
      exact Or.inr (by omega)
  · intro p hp q hq hne
    exact (L.separated hp hq hne).lower_gap (by exact_mod_cast hGap)

end ContinuousRectangleTilings.PreselectedTransverseLanes
