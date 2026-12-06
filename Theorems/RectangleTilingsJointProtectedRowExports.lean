import Theorems.RectangleTilingsGroupedArrayConverters
import Theorems.RectangleTilingsSeparatedPrimitiveExports

/-! Select protected ports jointly across actual rows with different cut times. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators Classical

/-- The joint primitive interface retains its actual output lower width.
A floor-capable primitive compiler can supply the same interface. -/
def ProtectedPrimitiveExportCompiler (P : Finset (Box 4)) (M : ℕ+) (G : ℤ) (C : ℕ) (L : ℤ) : Prop :=
  ∀ {ι : Type} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (normal : ι → Fin 3) (movie : Fin 4) (start : ι → ℤ) (height : ι → ℕ),
  ((I : Set ι).PairwiseDisjoint fun p => (B p).cells) →
  (∀ p ∈ I, ∀ j ≠ normal p, L ≤ (B p).upper j - (B p).lower j) →
  (∀ p ∈ I, (B p).lower (normal p) < (B p).upper (normal p)) →
  (∀ p ∈ I, (M : ℤ) ∣ (B p).upper (normal p) - (B p).lower (normal p)) →
  (∀ p ∈ I, 2 * C + (M : ℕ) ≤ height p) →
  ∃ Q : ι → HalfOpenLatticeBox 4,
    (∀ p ∈ I,
      let axis := movie.succAbove (normal p)
      let full := extrudedRegion movie (start p) (height p) (B p).finsetCells
      (Q p).lower axis = (B p).lower (normal p) ∧
      (Q p).upper axis = (B p).upper (normal p) ∧
      (Q p).upper movie = start p + (height p : ℤ) ∧
      (∀ j ≠ axis, (C : ℤ) ≤ (Q p).upper j - (Q p).lower j ∧
        (Q p).upper j - (Q p).lower j < (C : ℤ) + (M : ℤ)) ∧
      (Q p).finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ (Q p).finsetCells) ∧
      finiteRegionCharge P (Q p).finsetCells = finiteRegionCharge P full) ∧
    ((I : Set ι).Pairwise fun p q => (projectedLatticeBox (Q p) movie).SeparatedBy
      (projectedLatticeBox (Q q) movie) G)

def JointProtectedRowExportCompiler (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (G : ℤ) (C minimum : ℕ) : Prop :=
    ∀ {κ : Type} [Fintype κ] (bound : ℕ) (U : κ → Finset (Site 3))
      (cover : ∀ q, AuxiliaryBasePrimitiveCover (M : ℕ) minimum bound (U q))
      (cut : κ → ℤ) (height : κ → ℕ),
    (Pairwise fun q r => Disjoint (U q) (U r)) → (∀ q, minimum ≤ height q) →
    ∃ R : ∀ q, GroupedArrayTopExports P M movie minimum bound (cut q) (cut q + (height q : ℤ)) (U q),
      (∀ q t j, j ≠ movie.succAbove ((R q).cover.normal t) →
        (C : ℤ) ≤ ((R q).box t).upper j - ((R q).box t).lower j ∧
          ((R q).box t).upper j - ((R q).box t).lower j < (C : ℤ) + (M : ℤ)) ∧
      (Pairwise fun p q : Σ r : κ, Fin (R r).cover.count =>
        (projectedLatticeBox ((R p.1).box p.2) movie).SeparatedBy
          (projectedLatticeBox ((R q.1).box q.2) movie) G) ∧
      (∀ q, FiniteRegionTiling P (literalTailRegion movie (cut q) (cut q + (height q : ℤ)) (U q) \ (R q).region)) ∧
      Fintype.card (Σ q : κ, Fin (R q).cover.count) ≤ Fintype.card κ * bound

/-- A single protected selection sees every actual primitive in all
disjoint row bases, with possibly different literal times. It retains
the compiler's chosen minimum `C` without weakening it to positivity. -/
theorem exists_jointProtectedRowExports_of_exporter {P : Finset (Box 4)}
    (M : ℕ+) (movie : Fin 4) (G : ℤ) (C : ℕ) (L : ℤ) (hC : 0 < C) (hL : 0 < L)
    (build : ProtectedPrimitiveExportCompiler P M G C L) :
    ∃ minimum : ℕ, 0 < minimum ∧ JointProtectedRowExportCompiler P M movie G C minimum := by
  let minimum := max L.toNat (2 * C + (M : ℕ))
  have hTime : 2 * C + (M : ℕ) ≤ minimum := le_max_right _ _
  have hTrans : L ≤ (minimum : ℤ) := by
    have h : (L.toNat : ℤ) ≤ (minimum : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
    rwa [Int.toNat_of_nonneg hL.le] at h
  have hMin : 0 < minimum := M.pos.trans_le ((Nat.le_add_left _ _).trans hTime)
  have hPortUpper : (C : ℤ) + (M : ℤ) ≤ (minimum : ℤ) := by
    have ht := Int.ofNat_le.mpr hTime
    push_cast at ht
    have hc := Int.natCast_nonneg C
    omega
  refine ⟨minimum, hMin, ?_⟩
  intro κ _ bound U cover cut height hBases hHeight
  let Index := Σ q : κ, Fin (cover q).count
  let B (p : Index) := (cover p.1).box p.2
  let normal (p : Index) := (cover p.1).normal p.2
  have hIn (q : κ) (t : Fin (cover q).count) : ((cover q).box t).finsetCells ⊆ U q := by
    intro u hu
    have hh : u ∈ (Finset.univ : Finset (Fin (cover q).count)).biUnion (fun t => ((cover q).box t).finsetCells) :=
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hu⟩
    exact (cover q).cover ▸ hh
  have hBaseDisj : Pairwise fun p q : Index => Disjoint (B p).finsetCells (B q).finsetCells := by
    rintro ⟨p, a⟩ ⟨q, b⟩ hn
    by_cases he : p = q
    · subst q
      exact (cover p).disjoint (fun hab => hn (congrArg (Sigma.mk p) hab))
    · exact (hBases he).mono (hIn p a) (hIn q b)
  have hSetDisj : ((Finset.univ : Finset Index) : Set Index).PairwiseDisjoint fun p => (B p).cells := by
    intro p _ q _ hn
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hBaseDisj hn)
      (((B p).mem_finsetCells_iff u).mpr hu) (((B q).mem_finsetCells_iff u).mpr hv)
  obtain ⟨Q, hAt, hApart⟩ := build (Finset.univ : Finset Index) B normal movie
    (fun p => cut p.1) (fun p => height p.1) hSetDisj
    (fun p _ j hj => hTrans.trans (((cover p.1).geometry p.2).transverseFat j hj))
    (fun p _ => ((cover p.1).geometry p.2).supportPositive)
    (fun p _ => ((cover p.1).geometry p.2).supportPeriod)
    (fun p _ => hTime.trans (hHeight p.1))
  have hQ (p : Index) := hAt p (Finset.mem_univ _)
  let full (q : κ) (t : Fin (cover q).count) := extrudedRegion movie (cut q) (height q) ((cover q).box t).finsetCells
  let ports (q : κ) := (Finset.univ : Finset (Fin (cover q).count)).biUnion fun t => (Q ⟨q, t⟩).finsetCells
  have hCover (q : κ) : (Finset.univ : Finset (Fin (cover q).count)).biUnion (full q) =
      extrudedRegion movie (cut q) (height q) (U q) := by
    change (Finset.univ.biUnion fun t => extrudedRegion movie (cut q) (height q) ((cover q).box t).finsetCells) = _
    rw [← extrudedRegion_biUnion, (cover q).cover]
  have hDis (q : κ) : Pairwise fun p r => Disjoint (full q p) (full q r) :=
    fun _ _ hn => extrudedRegion_disjoint movie (cut q) (height q) ((cover q).disjoint hn)
  have hSub (q : κ) (t : Fin (cover q).count) : (Q ⟨q, t⟩).finsetCells ⊆ full q t := (hQ ⟨q, t⟩).2.2.2.2.1
  have hPortDis (q : κ) : Pairwise fun p r => Disjoint (Q ⟨q, p⟩).finsetCells (Q ⟨q, r⟩).finsetCells :=
    fun p r hn => (hDis q hn).mono (hSub q p) (hSub q r)
  have hContains (q : κ) : ports q ⊆ extrudedRegion movie (cut q) (height q) (U q) := by
    rw [← hCover q]
    intro u hu
    obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨t, ht, hSub q t hu⟩
  have hSplit (q : κ) : (Finset.univ : Finset (Fin (cover q).count)).biUnion
      (fun t => full q t \ (Q ⟨q, t⟩).finsetCells) = extrudedRegion movie (cut q) (height q) (U q) \ ports q := by
    rw [← hCover q]
    ext u
    simp only [ports, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨t, ht, hu, hn⟩
      refine ⟨⟨t, ht, hu⟩, ?_⟩
      rintro ⟨s, hs, hv⟩
      by_cases he : t = s
      · subst s
        exact hn hv
      · exact Finset.disjoint_left.mp (hDis q he) hu (hSub q s hv)
    · rintro ⟨⟨t, ht, hu⟩, hn⟩
      exact ⟨t, ht, hu, fun hv => hn ⟨t, ht, hv⟩⟩
  have hTile (q : κ) : FiniteRegionTiling P (extrudedRegion movie (cut q) (height q) (U q) \ ports q) := by
    rw [← hSplit q]
    apply FiniteRegionTiling.biUnion
    · intro p _ r _ hn
      exact (hDis q hn).mono Finset.sdiff_subset Finset.sdiff_subset
    · exact fun t _ => (hQ ⟨q, t⟩).2.2.2.2.2.1
  have hCharge (q : κ) : finiteRegionCharge P (ports q) =
      finiteRegionCharge P (extrudedRegion movie (cut q) (height q) (U q)) := by
    have hh := finiteRegionCharge_sdiff_of_subset P _ _ (hContains q)
    rw [(hTile q).charge_eq_zero] at hh
    exact (sub_eq_zero.mp hh.symm).symm
  let R (q : κ) : GroupedArrayTopExports P M movie minimum bound (cut q) (cut q + (height q : ℤ)) (U q) := {
    cover := cover q
    box t := Q ⟨q, t⟩
    support := by
      intro t
      refine ⟨(hQ ⟨q, t⟩).1, (hQ ⟨q, t⟩).2.1, (hQ ⟨q, t⟩).2.2.1, ?_⟩
      intro j hj
      have hh := (hQ ⟨q, t⟩).2.2.2.1 j hj
      exact ⟨lt_of_lt_of_le (by exact_mod_cast hC) hh.1, hh.2.le.trans hPortUpper⟩
    disjoint := hPortDis q
    contained := by simpa only [literalTailRegion, add_sub_cancel_left, Int.toNat_natCast] using hContains q
    charge := by simpa only [literalTailRegion, add_sub_cancel_left, Int.toNat_natCast] using hCharge q }
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro q t j hj
    exact (hQ ⟨q, t⟩).2.2.2.1 j hj
  · intro p q hn
    exact hApart (Finset.mem_univ _) (Finset.mem_univ _) hn
  · intro q
    simpa only [literalTailRegion, add_sub_cancel_left, Int.toNat_natCast] using hTile q
  · change Fintype.card (Σ q : κ, Fin (cover q).count) ≤ Fintype.card κ * bound
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∑ _q : κ, bound := Finset.sum_le_sum fun q _ => (cover q).count_le
      _ = _ := by simp

theorem exists_jointProtectedRowExports_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (G : ℤ) (hG : 0 ≤ G) :
    ∃ C minimum : ℕ, 0 < C ∧ 0 < minimum ∧ JointProtectedRowExportCompiler P M movie G C minimum := by
  obtain ⟨C, L, hC, hL, build⟩ := hP.exists_separatedPrimitiveExports_four M hM G hG
  obtain ⟨minimum, hMin, compile⟩ := exists_jointProtectedRowExports_of_exporter M movie G C L hC hL build
  exact ⟨C, minimum, hC, hMin, compile⟩

end ContinuousRectangleTilings.ProjectedArray
