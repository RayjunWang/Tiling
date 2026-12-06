import Theorems.RectangleTilingsSeparatedPrimitiveExports
import Theorems.RectangleTilingsAuxiliaryBaseCompiler

/-! Retile the actual auxiliary upper cover with separated final-face ports. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_separatedAuxiliaryBaseBandRetiling_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (G : ℤ) (hG : 0 ≤ G) :
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ (bound : ℕ) (V : Finset (Site 3))
      (cover : AuxiliaryBasePrimitiveCover M minimum bound V)
      (movie : Fin 4) (start : ℤ) (height : ℕ), minimum ≤ height →
      ∃ Q : Fin cover.count → HalfOpenLatticeBox 4,
        let full := extrudedRegion movie start height V
        let ports := (Finset.univ : Finset (Fin cover.count)).biUnion (fun k => (Q k).finsetCells)
        (∀ k, let support := movie.succAbove (cover.normal k)
          (Q k).lower support = (cover.box k).lower (cover.normal k) ∧
          (Q k).upper support = (cover.box k).upper (cover.normal k) ∧
          (Q k).upper movie = start + (height : ℤ) ∧
          ∀ j ≠ support, 0 < (Q k).upper j - (Q k).lower j ∧
            (Q k).upper j - (Q k).lower j ≤ (minimum : ℤ)) ∧
        Pairwise (fun k l => Disjoint (Q k).finsetCells (Q l).finsetCells) ∧
        Pairwise (fun k l => (projectedLatticeBox (Q k) movie).SeparatedBy
          (projectedLatticeBox (Q l) movie) G) ∧
        ports ⊆ full ∧ FiniteRegionTiling P (full \ ports) ∧
        finiteRegionCharge P ports = finiteRegionCharge P full := by
  obtain ⟨C, L, hC, hL, build⟩ := hP.exists_separatedPrimitiveExports_four M hM G hG
  let minimum := max L.toNat (2 * C + (M : ℕ))
  have hTime : 2 * C + (M : ℕ) ≤ minimum := le_max_right _ _
  have hTrans : L ≤ (minimum : ℤ) := by
    have h : (L.toNat : ℤ) ≤ (minimum : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
    rwa [Int.toNat_of_nonneg hL.le] at h
  have hMin : 0 < minimum := M.pos.trans_le ((Nat.le_add_left _ _).trans hTime)
  refine ⟨minimum, hMin, ?_⟩
  intro bound V cover movie start height hHeight
  let I : Finset (Fin cover.count) := Finset.univ
  have hBaseDisj : (I : Set (Fin cover.count)).PairwiseDisjoint fun k => (cover.box k).cells := by
    intro p _ q _ hn
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (cover.disjoint hn)
      (((cover.box p).mem_finsetCells_iff u).mpr hu) (((cover.box q).mem_finsetCells_iff u).mpr hv)
  obtain ⟨Q, hAt, hApart⟩ := build I cover.box cover.normal movie (fun _ => start) (fun _ => height)
    hBaseDisj (fun j _ k hk => hTrans.trans ((cover.geometry j).transverseFat k hk))
    (fun j _ => (cover.geometry j).supportPositive) (fun j _ => (cover.geometry j).supportPeriod)
    (fun _ _ => hTime.trans hHeight)
  have hQ (j : Fin cover.count) := hAt j (Finset.mem_univ j)
  have separated : Pairwise (fun p q => (projectedLatticeBox (Q p) movie).SeparatedBy
      (projectedLatticeBox (Q q) movie) G) :=
    fun {_ _} hn => hApart (Finset.mem_univ _) (Finset.mem_univ _) hn
  let full (k : Fin cover.count) := extrudedRegion movie start height (cover.box k).finsetCells
  let reserve (k : Fin cover.count) := (Q k).finsetCells
  let box := extrudedRegion movie start height V
  let ports := I.biUnion reserve
  have hCover : I.biUnion full = box := by
    change I.biUnion (fun k => extrudedRegion movie start height (cover.box k).finsetCells) =
      extrudedRegion movie start height V
    rw [← extrudedRegion_biUnion, cover.cover]
  have hDisj : Pairwise (fun k l => Disjoint (full k) (full l)) :=
    fun _ _ he => extrudedRegion_disjoint movie start height (cover.disjoint he)
  have hSub (k : Fin cover.count) : reserve k ⊆ full k := (hQ k).2.2.2.2.1
  have hPorts : Pairwise (fun k l => Disjoint (reserve k) (reserve l)) :=
    fun k l hne => (hDisj hne).mono (hSub k) (hSub l)
  have hIn : ports ⊆ box := by
    rw [← hCover]
    intro u hu
    obtain ⟨k, hk, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨k, hk, hSub k hu⟩
  have hSplit : I.biUnion (fun k => full k \ reserve k) = box \ ports := by
    rw [← hCover]
    ext u
    simp only [ports, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨k, hk, hu, hNot⟩
      refine ⟨⟨k, hk, hu⟩, ?_⟩
      rintro ⟨j, hj, hr⟩
      by_cases he : k = j
      · subst j
        exact hNot hr
      · exact Finset.disjoint_left.mp (hDisj he) hu (hSub j hr)
    · rintro ⟨⟨k, hk, hu⟩, hn⟩
      exact ⟨k, hk, hu, fun h => hn ⟨k, hk, h⟩⟩
  have hTile : FiniteRegionTiling P (box \ ports) := by
    rw [← hSplit]
    apply FiniteRegionTiling.biUnion
    · intro k _ l _ he
      exact (hDisj he).mono Finset.sdiff_subset Finset.sdiff_subset
    · exact fun k _ => (hQ k).2.2.2.2.2.1
  have hCharge := finiteRegionCharge_sdiff_of_subset P box ports hIn
  rw [hTile.charge_eq_zero] at hCharge
  refine ⟨Q, ?_, hPorts, separated, hIn, hTile, (sub_eq_zero.mp hCharge.symm).symm⟩
  intro k
  refine ⟨(hQ k).1, (hQ k).2.1, (hQ k).2.2.1, ?_⟩
  intro j hj
  have h := (hQ k).2.2.2.1 j hj
  have hWidth : (C : ℤ) + (M : ℤ) ≤ minimum := by
    have ht : ((2 * C + (M : ℕ) : ℕ) : ℤ) ≤ (minimum : ℤ) := Int.ofNat_le.mpr hTime
    push_cast at ht
    have hn := Int.natCast_nonneg C
    omega
  refine ⟨lt_of_lt_of_le (by exact_mod_cast hC) h.1, h.2.le.trans hWidth⟩

end ContinuousRectangleTilings



