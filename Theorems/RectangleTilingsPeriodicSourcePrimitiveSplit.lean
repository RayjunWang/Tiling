import Theorems.RectangleTilingsFullSpanBaseRunSplit

/-! Split any nearly spanning periodic source primitive before it emits
ports. Its actual cells and its normal residue are preserved. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

structure PeriodicSourceSplit {d : ℕ} (A B : HalfOpenLatticeBox d)
    (normal : Fin d) (M minimum buffer : ℕ) where
  sides : Finset Bool
  part : Bool → HalfOpenLatticeBox d
  nested : ∀ side ∈ sides, (part side).IsNestedIn B
  transverse : ∀ side ∈ sides, ∀ j ≠ normal,
    (part side).lower j = B.lower j ∧ (part side).upper j = B.upper j
  normal_width : ∀ side ∈ sides, (minimum : ℤ) ≤ (part side).upper normal - (part side).lower normal
  periodic : ∀ side ∈ sides, (M : ℤ) ∣ (part side).upper normal - (part side).lower normal
  phase : ∀ side ∈ sides, (part side).lower normal ≡ B.lower normal [ZMOD (M : ℤ)]
  far : ∀ side ∈ sides, (buffer : ℤ) ≤ (part side).lower normal - A.lower normal ∨
    (buffer : ℤ) ≤ A.upper normal - (part side).upper normal
  union_exact : (sides.biUnion fun side => (part side).finsetCells) = B.finsetCells
  disjoint : (sides : Set Bool).PairwiseDisjoint fun side => (part side).finsetCells

theorem HalfOpenLatticeBox.exists_periodicSourceSplit {d : ℕ} (A B : HalfOpenLatticeBox d)
    (normal : Fin d) (M minimum buffer : ℕ) (hM : 0 < M) (hb : 0 < buffer)
    (hNested : B.IsNestedIn A)
    (hMin : (minimum : ℤ) ≤ B.upper normal - B.lower normal)
    (hPeriod : (M : ℤ) ∣ B.upper normal - B.lower normal)
    (hSpace : 2 * (buffer : ℤ) + 2 * (max minimum buffer : ℤ) + (M : ℤ) ≤ A.upper normal - A.lower normal) :
    Nonempty (PeriodicSourceSplit A B normal M minimum buffer) := by
  by_cases hFar : (buffer : ℤ) ≤ B.lower normal - A.lower normal ∨
      (buffer : ℤ) ≤ A.upper normal - B.upper normal
  · refine ⟨{ sides := {false}, part := fun _ => B
              nested := fun _ _ j => ⟨le_rfl, (hNested j).2.1, le_rfl⟩
              transverse := fun _ _ _ _ => ⟨rfl, rfl⟩
              normal_width := fun _ _ => hMin
              periodic := fun _ _ => hPeriod
              phase := fun _ _ => Int.ModEq.refl _
              far := fun _ _ => hFar
              union_exact := by simp
              disjoint := ?_ }⟩
    intro s hs t ht hne
    exact (hne ((Finset.mem_singleton.mp hs).trans (Finset.mem_singleton.mp ht).symm)).elim
  let need := max minimum buffer
  let lo := B.lower normal
  let hi := B.upper normal
  have hRoom : 2 * (need : ℤ) + (M : ℤ) ≤ hi - lo := by
    push_neg at hFar
    dsimp only [hi, lo, need] at *
    omega
  obtain ⟨cut, hl, hu, hCut, _⟩ :=
    exists_residueCorrect_avoiding_endpoints ∅ 0 M 0 (lo + (need : ℤ)) lo (by simp) hM
  simp only [endpointAvoidanceWidth, Nat.zero_mul, add_zero] at hu
  let L := B.axisSlab normal lo cut
  let R := B.axisSlab normal cut hi
  have hNeed : (0 : ℤ) < need :=
    (Int.natCast_pos.mpr hb).trans_le (Int.ofNat_le.mpr (le_max_right _ _))
  have hL : (need : ℤ) ≤ cut - lo := by omega
  have hR : (need : ℤ) ≤ hi - cut := by omega
  have hLO : lo ≤ cut := by omega
  have hRO : cut ≤ hi := by omega
  have hPart (R : HalfOpenLatticeBox d) (s t : ℤ)
      (h : R = B.axisSlab normal s t) (hlo : lo ≤ s) (hmid : s ≤ t) (hhi : t ≤ hi) :
      R.IsNestedIn B := by
    intro j
    by_cases hj : j = normal
    · subst j
      rw [h]
      exact by simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using And.intro hlo (And.intro hmid hhi)
    · have hh := (hNested j).2.1
      rw [h]
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using And.intro le_rfl (And.intro hh le_rfl)
  have hLD : (M : ℤ) ∣ cut - lo := Int.modEq_iff_dvd.mp hCut.symm
  have hRD : (M : ℤ) ∣ hi - cut := by
    convert dvd_sub hPeriod hLD using 1
    dsimp only [lo, hi]
    ring
  have hLeast : (minimum : ℤ) ≤ need := Int.ofNat_le.mpr (le_max_left _ _)
  have hBuffer : (buffer : ℤ) ≤ need := Int.ofNat_le.mpr (le_max_right _ _)
  let part (side : Bool) := if side then R else L
  refine ⟨{ sides := Finset.univ, part := part
            nested := ?_, transverse := ?_, normal_width := ?_, periodic := ?_, phase := ?_,
            far := ?_, union_exact := ?_, disjoint := ?_ }⟩
  · intro s _
    cases s
    · exact hPart L lo cut rfl le_rfl hLO hRO
    · exact hPart R cut hi rfl hLO hRO le_rfl
  · intro s _ j hj
    cases s <;> simp [part, L, R, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  · intro s _
    cases s
    · simpa [part, L, HalfOpenLatticeBox.axisSlab] using hLeast.trans hL
    · simpa [part, R, HalfOpenLatticeBox.axisSlab] using hLeast.trans hR
  · intro s _
    cases s
    · simpa [part, L, HalfOpenLatticeBox.axisSlab] using hLD
    · simpa [part, R, HalfOpenLatticeBox.axisSlab] using hRD
  · intro s _
    cases s
    · simpa [part, L, HalfOpenLatticeBox.axisSlab, lo] using
        (show B.lower normal ≡ B.lower normal [ZMOD (M : ℤ)] from Int.ModEq.refl _)
    · simpa [part, R, HalfOpenLatticeBox.axisSlab, lo] using hCut
  · intro s _
    cases s
    · right
      simp only [part, Bool.false_eq_true, if_false, L, HalfOpenLatticeBox.axisSlab, Function.update_self]
      have hIn := (hNested normal).2.2
      dsimp only [hi] at hR
      omega
    · left
      simp only [part, if_true, R, HalfOpenLatticeBox.axisSlab, Function.update_self]
      have hIn := (hNested normal).1
      dsimp only [lo] at hL
      omega
  · have hCover : (Finset.univ : Finset Bool).biUnion (fun s => (part s).finsetCells) = L.finsetCells ∪ R.finsetCells := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨s, hu⟩
        cases s
        · exact Or.inl hu
        · exact Or.inr hu
      · rintro (h | h)
        · exact ⟨false, h⟩
        · exact ⟨true, h⟩
    rw [hCover]
    change (B.axisSlab normal lo cut).finsetCells ∪ (B.axisSlab normal cut hi).finsetCells = _
    rw [B.axisSlab_finsetCells_split normal lo cut hi hLO hRO]
    exact congrArg HalfOpenLatticeBox.finsetCells (B.axisSlab_eq_self normal)
  · intro s _ t _ hst
    have hd := B.axisSlab_finsetCells_disjoint normal lo cut hi
    cases s <;> cases t
    · exact (hst rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hst rfl).elim

theorem PeriodicSourceSplit.card_le_two {d : ℕ} {A B : HalfOpenLatticeBox d}
    {normal : Fin d} {M minimum buffer : ℕ} (Q : PeriodicSourceSplit A B normal M minimum buffer) :
    Q.sides.card ≤ 2 := by
  simpa only [Fintype.card_bool] using Q.sides.card_le_univ

end ContinuousRectangleTilings

