import Theorems.RectangleTilingsRawWholeFingerRooms
import Theorems.RectangleTilingsSelectedWrapperGeometry

/-! Nonempty local escape pieces stay fat at an unaligned outer boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

theorem HasRegularEndpoints.endpoint_phases {d C : ℕ} {B R : HalfOpenLatticeBox d}
    (h : HasRegularEndpoints B C R) (hC : 0 < C)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hR : ∀ j, R.lower j < R.upper j) :
    ∀ j, R.lower j ≡ B.lower j [ZMOD (C : ℤ)] ∧
      (R.upper j = B.upper j ∨ R.upper j ≡ B.lower j [ZMOD (C : ℤ)]) := by
  intro j
  obtain ⟨l, hl, r, hr, hL, hU⟩ := h j
  have hlt : l < r := by
    by_contra! hle
    have hh := (regularIntervalCut_strictMonoOn (B.lower j) (regularBoxWidth B j) C hC).monotoneOn hr hl hle
    rw [← hL, ← hU] at hh
    have hp := hR j
    omega
  have hPhase (k : ℕ) (hk : k < regularBoxWidth B j / C) :
      regularIntervalCut (B.lower j) (regularBoxWidth B j) C k ≡ B.lower j [ZMOD (C : ℤ)] := by
    rw [regularIntervalCut, if_pos hk]
    apply Int.modEq_iff_dvd.mpr
    have hd : (C : ℤ) ∣ ((k * C : ℕ) : ℤ) := by exact_mod_cast Nat.dvd_mul_left C k
    simpa only [sub_add_cancel_left, neg_add_cancel_left] using hd.neg_right
  refine ⟨hL ▸ hPhase l (hlt.trans_le hr), ?_⟩
  by_cases he : r = regularBoxWidth B j / C
  · left
    rw [hU, he, regularIntervalCut_end, regularBoxWidth_cast B C hB j]
    omega
  · exact Or.inr (hU ▸ hPhase r (lt_of_le_of_ne hr he))

namespace TerminalEscapePartition

open TerminalEscapes SparseDetours

theorem live_fat_of_clipped_upper (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y top : ℤ)
    (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hUpper : T.upper 1 = top ∨ T.upper 1 ≡ T.lower 1 [ZMOD (a : ℤ)])
    (hYInside : y + (a : ℤ) ≤ top)
    (hQ : ∀ j, q j ≡ T.lower j [ZMOD (a : ℤ)])
    (hy : y ≡ T.lower 1 [ZMOD (a : ℤ)])
    (hX : T.upper 0 + (a : ℤ) ≤ q 0 ∨ q 0 + (a : ℤ) + a ≤ T.lower 0) :
    ∀ i ∈ live a T q y, ∀ j, (a : ℤ) ≤ (primitive a T q y i).upper j -
      (primitive a T q y i).lower j := by
  intro i hi j
  have hPos := (mem_live _ _ _ _ _).mp hi j
  have hFat0 := hFat 0
  have hTargetPhase : q 1 ≡ y [ZMOD (a : ℤ)] := (hQ 1).trans hy.symm
  cases i with
  | inl k =>
    fin_cases k
    · fin_cases j
      · exact hFat 0
      · exact hFat 1
    · fin_cases j
      · exact hFat 0
      · change (a : ℤ) ≤ T.lower 1 - min (T.lower 1) y
        change min (T.lower 1) y < T.lower 1 at hPos
        have hyl : y < T.lower 1 := by omega
        rw [min_eq_right hyl.le]
        exact Int.le_of_dvd (by omega) (Int.modEq_iff_dvd.mp hy)
    · fin_cases j
      · exact hFat 0
      · change (a : ℤ) ≤ max (T.upper 1) (y + (a : ℤ)) - T.upper 1
        change T.upper 1 < max (T.upper 1) (y + (a : ℤ)) at hPos
        have hly : T.upper 1 < y + (a : ℤ) := by omega
        rw [max_eq_right hly.le]
        rcases hUpper with he | hp
        · omega
        · have hyA : y + (a : ℤ) ≡ T.lower 1 [ZMOD (a : ℤ)] := by
            simpa only [add_zero] using hy.add (Int.modEq_zero_iff_dvd.mpr (dvd_refl (a : ℤ)))
          exact Int.le_of_dvd (by omega) (Int.modEq_iff_dvd.mp (hp.trans hyA.symm))
  | inr i =>
    cases i with
    | inl k =>
      fin_cases k <;> fin_cases j
      · change (a : ℤ) ≤ q 0 + a - q 0
        omega
      · change (a : ℤ) ≤ q 1 + a - q 1
        omega
      · change (a : ℤ) ≤ q 0 + a - q 0
        omega
      · change (a : ℤ) ≤ q 1 - min (q 1) y
        change min (q 1) y < q 1 at hPos
        have hh : y < q 1 := by omega
        rw [min_eq_right hh.le]
        exact Int.le_of_dvd (by omega) (Int.modEq_iff_dvd.mp hTargetPhase.symm)
      · change (a : ℤ) ≤ q 0 + a - q 0
        omega
      · change (a : ℤ) ≤ max (q 1 + (a : ℤ)) (y + a) - (q 1 + a)
        change q 1 + (a : ℤ) < max (q 1 + a) (y + a) at hPos
        have hh : q 1 < y := by omega
        rw [max_eq_right (by omega)]
        have hd := Int.modEq_iff_dvd.mp hTargetPhase
        exact Int.le_of_dvd (by omega) (by simpa only [add_sub_add_right_eq_sub] using hd)
    | inr i =>
      cases i
      fin_cases j
      · by_cases hx : T.upper 0 ≤ q 0
        · change (a : ℤ) ≤ (corridor a T q y).upper 0 - (corridor a T q y).lower 0
          simp only [corridor, if_pos hx, rectangle, Matrix.cons_val_zero]
          rcases hX with hX | hX <;> omega
        · change (a : ℤ) ≤ (corridor a T q y).upper 0 - (corridor a T q y).lower 0
          simp only [corridor, if_neg hx, rectangle, Matrix.cons_val_zero]
          rcases hX with hX | hX <;> omega
      · change (a : ℤ) ≤ (corridor a T q y).upper 1 - (corridor a T q y).lower 1
        by_cases hx : T.upper 0 ≤ q 0 <;>
          simp only [corridor, hx, if_true, if_false, rectangle, Matrix.cons_val_one, Matrix.cons_val_zero] <;> omega

end TerminalEscapePartition

theorem RawWholeFingerGeometry.selected_native_live_fat {κ ι : Type} [Fintype κ]
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
    {N K gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
      (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
      N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)
    (hGap : (mesh : ℕ) ≤ gap) (i : κ) :
    ∀ v ∈ TerminalEscapePartition.live mesh (nativeRoomBase room i) (q i) (y i), ∀ j,
      (mesh : ℤ) ≤ (TerminalEscapePartition.primitive mesh (nativeRoomBase room i) (q i) (y i) v).upper j -
        (TerminalEscapePartition.primitive mesh (nativeRoomBase room i) (q i) (y i) v).lower j := by
  have hB (j : Fin 2) : (mesh : ℤ) ≤ (RodPrivateColumns.transverse ambient).upper j -
      (RodPrivateColumns.transverse ambient).lower j := by
    have hi := G.inside i j.succ
    have hf := G.fat i j.succ
    change (mesh : ℤ) ≤ ambient.upper j.succ - ambient.lower j.succ
    omega
  have hEndpoint := (G.lateralEndpoints i).endpoint_phases mesh.pos hB (fun j => by
    have hh := G.fat i j.succ
    have hp : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
    change (room i).lower j.succ < (room i).upper j.succ
    omega)
  apply TerminalEscapePartition.live_fat_of_clipped_upper mesh (nativeRoomBase room i) (q i) (y i)
    (ambient.upper 2) (fun j => G.fat i j.succ)
  · rcases (hEndpoint 1).2 with he | hp
    · exact Or.inl he
    · exact Or.inr (hp.trans (hEndpoint 1).1.symm)
  · have hh := S.native.escape.inside i (Finset.mem_univ _) 1 1
    change _ ∧ y i + (mesh : ℤ) ≤ ambient.upper 2 at hh
    exact hh.2
  · intro j
    exact (S.native.columns i (Finset.mem_univ _) j).2.2.2
  · exact S.native.escape.phase i (Finset.mem_univ _)
  · have hh := S.native.terminalClear i (Finset.mem_univ _) i (Finset.mem_univ _) 0
    change q i 0 + (mesh : ℤ) + gap ≤ (nativeRoomBase room i).lower 0 ∨
      (nativeRoomBase room i).upper 0 + (gap : ℤ) ≤ q i 0 at hh
    have hg := Int.ofNat_le.mpr hGap
    rcases hh with hh | hh
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

end ContinuousRectangleTilings
