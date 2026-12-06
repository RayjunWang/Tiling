import Theorems.RectangleTilingsMachineRecodingTiming

/-! Restore both actual machine source seams after composing their
positive recoding windows and the central exterior. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace ContinuousRectangleTilings.ProjectedArray.FixedOutsideSplitArrayMachine

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
  {room A : HalfOpenLatticeBox 3} {input output : ArrayBoundary P movie scale}
  {start : ℤ} {H mid collar center : ℕ}

theorem restore_machine_recoding_sources
    (X : FixedOutsideSplitArrayMachine P M movie scale room input output start H mid)
    (D : MachineRecodingTiming M start H mid collar center)
    (physical : Finset (Site 3)) (left middle right : Finset (Site 4))
    {LW LN RW RN : ℕ}
    (S : LiteralMoviePorts M movie (start + (H : ℤ)) LW LN true X.forward)
    (T : LiteralMoviePorts M movie (start + ((H + mid : ℕ) : ℤ)) RW RN false X.backward)
    {ι κ : Type} {J : Finset ι} {K : Finset κ}
    {obsL : ι → HalfOpenLatticeBox 3} {obsR : κ → HalfOpenLatticeBox 3}
    {minimum central gap margin : ℕ}
    (L : S.RecodingLayout D.left A J obsL minimum central gap margin)
    (R : T.RecodingLayout D.right A K obsR minimum central gap margin)
    (hLeft : left ⊆ extrudedRegion movie start H (A.finsetCells \ room.finsetCells))
    (hRight : right ⊆ extrudedRegion movie (start + ((H + mid : ℕ) : ℤ)) H (A.finsetCells \ room.finsetCells))
    (hMiddle : middle ⊆ extrudedRegion movie D.left.upper center A.finsetCells)
    (hPhysL : Disjoint L.inputRegion
      (extrudedRegion movie D.left.lower D.left.width physical))
    (hPhysR : Disjoint R.inputRegion
      (extrudedRegion movie D.right.lower D.right.width physical))
    (hInOutL : Disjoint L.inputRegion L.outputRegion)
    (hInOutR : Disjoint R.inputRegion R.outputRegion)
    (hPosL : FiniteRegionTiling P (X.forward ∪ L.inputRegion))
    (hPosR : FiniteRegionTiling P (X.backward ∪ R.inputRegion)) :
    let raw := extrudedRegion movie (start + (H : ℤ)) mid physical
    let reserve := raw ∪ (((L.inputRegion ∪ L.outputRegion) ∪ middle) ∪ (R.inputRegion ∪ R.outputRegion))
    let keep := ((left ∪ raw) ∪ ((L.outputRegion ∪ middle) ∪ R.outputRegion)) ∪ right
    PositiveArrayStage A.finsetCells X.input X.output (((X.forward ∪ left) ∪ reserve) ∪ (X.backward ∪ right))
      start (H + mid + H) →
    PositiveArrayStage A.finsetCells X.input X.output keep start (H + mid + H) := by
  intro raw reserve keep stage
  let x₀ := D.left.lower
  let x₁ := D.left.upper
  let y₀ := D.right.lower
  let y₁ := D.right.upper
  have hxx : x₀ ≤ x₁ := D.left.ordered
  have hyy : y₀ ≤ y₁ := D.right.ordered
  have hxy : x₁ ≤ y₀ := by
    change D.left.upper ≤ D.right.lower
    rw [D.right_lower]
    exact le_add_of_nonneg_right (Int.natCast_nonneg center)
  have hx₀ : x₀ = start + (H : ℤ) := D.left_lower
  have hy₁ : y₁ = start + (H : ℤ) + (mid : ℤ) := by
    rw [show y₁ = D.right.upper from rfl, D.right_upper, Nat.cast_add, add_assoc]
  have hMidEnd : D.left.upper + (center : ℤ) = y₀ := D.right_lower.symm
  have memRange {d e : ℤ} {n : ℕ} {F : Finset (Site 3)} {Z : Finset (Site 4)}
      (hZ : Z ⊆ extrudedRegion movie d n F) (he : d + (n : ℤ) = e) :
      ∀ x ∈ Z, d ≤ x movie ∧ x movie < e := by
    intro x hx
    have h := (mem_extrudedRegion _ _ _ _ _).mp (hZ hx)
    exact ⟨h.1, he ▸ h.2.1⟩
  have hAleft (x : Site 4) (hx : x ∈ left) : x movie < x₀ :=
    (memRange hLeft hx₀.symm x hx).2
  have hAright (x : Site 4) (hx : x ∈ right) : y₁ ≤ x movie := by
    change D.right.upper ≤ x movie
    rw [D.right_upper]
    exact ((mem_extrudedRegion _ _ _ _ _).mp (hRight hx)).1
  have hAraw (x : Site 4) (hx : x ∈ raw) : x₀ ≤ x movie ∧ x movie < y₁ :=
    hx₀.symm ▸ memRange (Finset.Subset.refl raw) hy₁.symm x hx
  have hACenter (x : Site 4) (hx : x ∈ middle) : x₁ ≤ x movie ∧ x movie < y₀ :=
    memRange hMiddle hMidEnd x hx
  have hInL (x : Site 4) (hx : x ∈ L.inputRegion ∪ L.outputRegion) : x₀ ≤ x movie ∧ x movie < x₁ :=
    memRange L.regions_subset_slab (by rw [D.left.width_cast]; ring) x hx
  have hInR (x : Site 4) (hx : x ∈ R.inputRegion ∪ R.outputRegion) : y₀ ≤ x movie ∧ x movie < y₁ :=
    memRange R.regions_subset_slab (by rw [D.right.width_cast]; ring) x hx
  have hPortL (x : Site 4) (hx : x ∈ X.forward) : x movie < x₀ :=
    (memRange X.parts.birthStage.reserveSubset hx₀.symm x hx).2
  have hPortR (x : Site 4) (hx : x ∈ X.backward) : y₁ ≤ x movie := by
    change D.right.upper ≤ x movie
    rw [D.right_upper]
    exact ((mem_extrudedRegion _ _ _ _ _).mp (X.parts.deathStage.reserveSubset hx)).1
  let seamL := X.forward ∪ L.inputRegion
  let seamR := X.backward ∪ R.inputRegion
  have hSeams : Disjoint seamL seamR := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hx with h | h
    · have hl := hPortL x h
      rcases Finset.mem_union.mp hy with h | h
      · have hr := hPortR x h; omega
      · have hr := (hInR x (Finset.mem_union_left _ h)).1; omega
    · have hl := (hInL x (Finset.mem_union_left _ h)).2
      rcases Finset.mem_union.mp hy with h | h
      · have hr := hPortR x h; omega
      · have hr := (hInR x (Finset.mem_union_left _ h)).1; omega
  have hSameL : Disjoint left X.forward := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp ((mem_extrudedRegion _ _ _ _ _).mp (hLeft hx)).2.2).2
      (((mem_extrudedRegion _ _ _ _ _).mp (X.parts.birthStage.reserveSubset hy)).2.2)
  have hSameR : Disjoint right X.backward := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp ((mem_extrudedRegion _ _ _ _ _).mp (hRight hx)).2.2).2
      (((mem_extrudedRegion _ _ _ _ _).mp (X.parts.deathStage.reserveSubset hy)).2.2)
  have hKeep : Disjoint keep (seamL ∪ seamR) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    change x ∈ ((left ∪ raw) ∪ ((L.outputRegion ∪ middle) ∪ R.outputRegion)) ∪ right at hx
    change x ∈ (X.forward ∪ L.inputRegion) ∪ (X.backward ∪ R.inputRegion) at hy
    simp only [Finset.mem_union] at hx hy
    rcases hx with (((hx | hx) | ((hx | hx) | hx)) | hx)
    · have h := hAleft x hx
      rcases hy with ((hy | hy) | (hy | hy))
      · exact Finset.disjoint_left.mp hSameL hx hy
      · have h' := (hInL x (Finset.mem_union_left _ hy)).1; omega
      · have h' := hPortR x hy; omega
      · have h' := (hInR x (Finset.mem_union_left _ hy)).1; omega
    · have h := hAraw x hx
      have hRaw := ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2
      rcases hy with ((hy | hy) | (hy | hy))
      · have h' := hPortL x hy; omega
      · have h' := hInL x (Finset.mem_union_left _ hy)
        exact Finset.disjoint_left.mp hPhysL hy ((mem_extrudedRegion _ _ _ _ _).mpr
          ⟨h'.1, by rw [D.left.width_cast]; omega, hRaw⟩)
      · have h' := hPortR x hy; omega
      · have h' := hInR x (Finset.mem_union_left _ hy)
        exact Finset.disjoint_left.mp hPhysR hy ((mem_extrudedRegion _ _ _ _ _).mpr
          ⟨h'.1, by rw [D.right.width_cast]; omega, hRaw⟩)
    · have h := hInL x (Finset.mem_union_right _ hx)
      rcases hy with ((hy | hy) | (hy | hy))
      · have h' := hPortL x hy; omega
      · exact Finset.disjoint_left.mp hInOutL hy hx
      · have h' := hPortR x hy; omega
      · have h' := hInR x (Finset.mem_union_left _ hy); omega
    · have h := hACenter x hx
      rcases hy with ((hy | hy) | (hy | hy))
      · have h' := hPortL x hy; omega
      · have h' := hInL x (Finset.mem_union_left _ hy); omega
      · have h' := hPortR x hy; omega
      · have h' := hInR x (Finset.mem_union_left _ hy); omega
    · have h := hInR x (Finset.mem_union_right _ hx)
      rcases hy with ((hy | hy) | (hy | hy))
      · have h' := hPortL x hy; omega
      · have h' := hInL x (Finset.mem_union_left _ hy); omega
      · have h' := hPortR x hy; omega
      · exact Finset.disjoint_left.mp hInOutR hy hx
    · have h := hAright x hx
      rcases hy with ((hy | hy) | (hy | hy))
      · have h' := hPortL x hy; omega
      · have h' := hInL x (Finset.mem_union_left _ hy); omega
      · exact Finset.disjoint_left.mp hSameR hx hy
      · have h' := hInR x (Finset.mem_union_left _ hy); omega
  have hRead : (((X.forward ∪ left) ∪ reserve) ∪ (X.backward ∪ right)) = keep ∪ (seamL ∪ seamR) := by
    dsimp only [reserve, keep, seamL, seamR]
    ac_rfl
  rw [hRead] at stage
  exact stage.restoreReserve hKeep (hPosL.union hPosR hSeams)

end ContinuousRectangleTilings.ProjectedArray.FixedOutsideSplitArrayMachine

