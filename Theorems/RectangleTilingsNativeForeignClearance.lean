import Theorems.RectangleTilingsNativeReceivingCubes

/-! The actual native primitive catalogue and receiver cubes avoid every nonowner stream. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.SeparatedBy.symm {d : ℕ}
    {A B : HalfOpenLatticeBox d} {gap : ℤ} (h : A.SeparatedBy B gap) : B.SeparatedBy A gap := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, hj.symm⟩

theorem HalfOpenLatticeBox.SeparatedBy.mono_endpoints {d : ℕ}
    {A B R : HalfOpenLatticeBox d} {gap : ℤ} (h : B.SeparatedBy R gap)
    (hAB : ∀ j, B.lower j ≤ A.lower j ∧ A.upper j ≤ B.upper j) : A.SeparatedBy R gap := by
  obtain ⟨j, hj | hj⟩ := h
  · exact ⟨j, Or.inl (by have hh := hAB j; omega)⟩
  · exact ⟨j, Or.inr (by have hh := hAB j; omega)⟩

theorem TerminalEscapePartition.primitive_coarse_bounds
    (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, T.lower j ≤ T.upper j)
    (index : TerminalEscapePartition.Index) :
    ∃ k : Fin 3, ∀ j, (TerminalEscapes.piece a T q y k).lower j ≤
      (TerminalEscapePartition.primitive a T q y index).lower j ∧
      (TerminalEscapePartition.primitive a T q y index).upper j ≤ (TerminalEscapes.piece a T q y k).upper j := by
  have hMinT := min_le_left (T.lower 1) y
  have hMaxT := le_max_left (T.upper 1) (y + (a : ℤ))
  have hMinQ := min_le_left (q 1) y
  have hMaxQ := le_max_left (q 1) y
  have hMinX := min_le_left (T.lower 0) (q 0)
  have hMinX' := min_le_right (T.lower 0) (q 0)
  have hMaxX := le_max_left (T.upper 0) (q 0 + (a : ℤ))
  have hMaxX' := le_max_right (T.upper 0) (q 0 + (a : ℤ))
  have hT0 := hT 0
  have hT1 := hT 1
  cases index with
  | inl k =>
    refine ⟨0, ?_⟩
    intro j
    fin_cases k <;> fin_cases j <;>
      dsimp [primitive, sourcePart, verticalPart, rectangle, TerminalEscapes.piece, TerminalEscapes.sourceLeg] <;>
      omega
  | inr index =>
    cases index with
    | inl k =>
      refine ⟨2, ?_⟩
      intro j
      fin_cases k <;> fin_cases j <;>
        dsimp [primitive, targetPart, verticalPart, rectangle, TerminalEscapes.piece, CombPlacement.branch] <;>
        (try simp only [← max_add_add_right]) <;> omega
    | inr z =>
      refine ⟨1, ?_⟩
      intro j
      fin_cases j <;>
        dsimp [primitive, corridor, rectangle, TerminalEscapes.piece, TerminalEscapes.bridge] <;>
        split_ifs <;> dsimp only [rectangle, Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega

theorem PrivateWrapper.SelectedPlacement.clipped_native_primitive_protected {κ ι : Type} [Fintype κ]
    {mesh : ℕ+} {ambient : HalfOpenLatticeBox 3} {room : κ → HalfOpenLatticeBox 3}
    {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
    {lo hi phase : ℤ} {N K width gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
      (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
      N K mesh width mesh gap margin length q y level spineY)
    (v : κ × TerminalEscapePartition.Index) (r : ι) (hr : r ∈ J) (hOther : r ≠ own v.1) :
    (phaseNormalClip (nativePrimitiveBox mesh room q y v) 0 lo hi).SeparatedBy (R r) gap := by
  obtain ⟨k, hBounds⟩ := TerminalEscapePartition.primitive_coarse_bounds mesh (nativeRoomBase room v.1) (q v.1) (y v.1)
    (fun j => (S.sourceInside v.1 j).2.1) v.2
  apply (S.native.localProtected v.1 (Finset.mem_univ _) r hr hOther k).mono_endpoints
  intro j
  refine Fin.cases ?_ (fun t => ?_) j
  · simp only [phaseNormalClip, nativePrimitiveBox, HalfOpenLatticeBox.axisSlab, Function.update_self,
      tailPrismBox, Fin.cons_zero]
    exact ⟨le_max_right _ _, min_le_right _ _⟩
  · simpa [phaseNormalClip, nativePrimitiveBox, HalfOpenLatticeBox.axisSlab, tailPrismBox] using hBounds t

theorem PrivateWrapper.SelectedPlacement.nativeReceiving_foreign_protected {κ ι : Type} [Fintype κ]
    {mesh : ℕ+} {ambient : HalfOpenLatticeBox 3} {room : κ → HalfOpenLatticeBox 3}
    {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
    {lo hi phase : ℤ} {N K width gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
      (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
      N K mesh width mesh gap margin length q y level spineY)
    (i : κ) (r : ι) (hr : r ∈ J) :
    (nativeReceivingCube mesh room q level length i).SeparatedBy (R r) gap :=
  S.native.columnRod i (Finset.mem_univ _) r hr (nativeReceivingStart mesh room level length i) mesh

end ContinuousRectangleTilings
