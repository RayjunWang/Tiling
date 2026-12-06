import Theorems.RectangleTilingsClippedTerminalChart
import Theorems.RectangleTilingsWholeFingerHoleClearance

/-! Actual bounded native charts with whole physical old holes retained. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

theorem RawWholeFingerGeometry.exists_nativeChart {κ ι : Type} [Fintype κ]
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
    {N K gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
      (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
      N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)
    (hGap : (mesh : ℕ) ≤ gap) (i : κ) :
    ∃ A : ExteriorFatChart mesh (PrivateWrapper.localArena mesh (nativeRoomBase room) q y
        (nativeRoomStart room) (nativeRoomHeight room) i),
      ∃ source target : Fin A.count,
        A.count ≤ 7 ∧ A.cell source = room i ∧
        A.cell target = tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (square mesh (q i)) ∧
        source ≠ target := by
  have hHeight : (mesh : ℕ) ≤ nativeRoomHeight room i := by
    apply Int.ofNat_le.mp
    rw [G.source_height_cast]
    exact G.fat i 0
  have hX : (nativeRoomBase room i).upper 0 + (mesh : ℤ) ≤ q i 0 ∨
      q i 0 + (mesh : ℤ) + mesh ≤ (nativeRoomBase room i).lower 0 := by
    have hh := S.native.terminalClear i (Finset.mem_univ _) i (Finset.mem_univ _) 0
    change q i 0 + (mesh : ℤ) + gap ≤ (nativeRoomBase room i).lower 0 ∨
      (nativeRoomBase room i).upper 0 + (gap : ℤ) ≤ q i 0 at hh
    have hg := Int.ofNat_le.mpr hGap
    rcases hh with hh | hh
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  obtain ⟨n, cell, adj, src, dst, hn, hs, ht, hc, hd, hw, _, hp, hf, _⟩ :=
    TerminalEscapePartition.exists_local_prism_chart_of_live_fat mesh mesh.pos (nativeRoomBase room i)
      (q i) (y i) (nativeRoomStart room i) (nativeRoomHeight room i) hHeight
      (fun j => G.fat i j.succ) hX (G.selected_native_live_fat S hGap i)
  let A : ExteriorFatChart mesh (PrivateWrapper.localArena mesh (nativeRoomBase room) q y
      (nativeRoomStart room) (nativeRoomHeight room) i) :=
    ⟨n, cell, src, hc, hd, hw, fun v => (hp v).mono (fun u v h => hf u v h)⟩
  refine ⟨A, src, dst, hn, ?_, ht, ?_⟩
  · exact hs.trans (nativeRoom_prism_eq room (fun k => (G.inside k 0).2.1) i)
  · intro he
    have hEq := hs.symm.trans ((congrArg cell he).trans ht)
    have hl := congrArg (fun B : HalfOpenLatticeBox 3 => B.lower 1) hEq
    have hu := congrArg (fun B : HalfOpenLatticeBox 3 => B.upper 1) hEq
    change (nativeRoomBase room i).lower 0 = q i 0 at hl
    change (nativeRoomBase room i).upper 0 = q i 0 + (mesh : ℤ) at hu
    have hm : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
    rcases hX with hX | hX <;> omega

end ContinuousRectangleTilings
