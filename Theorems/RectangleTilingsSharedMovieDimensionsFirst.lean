import Theorems.RectangleTilingsSharedMovieEndpointGrid

/-! Select the physical dimensions of a common endpoint grid before its
late exterior and parking guards. -/
set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

/-- The chosen widths are independent of the eventual clearances from
ambient walls and obstacles. These clearances may use the exact width of
the machine when the exterior's enclosure budget is selected. -/
theorem exists_uniform_sharedMovieEndpointGrid_dimensionsFirst (M : ℕ+) (events count bound sideFloor widthFloor margin : ℕ) :
    ∃ side width depth : ℕ,
      0 < side ∧ 0 < width ∧ 0 < depth ∧ (M : ℕ) ∣ side ∧ (M : ℕ) ∣ width ∧ (M : ℕ) ∣ depth ∧
      sideFloor ≤ side ∧ widthFloor ≤ width ∧ widthFloor ≤ depth ∧
    ∀ outerMargin guard : ℕ, ∃ required : ℕ,
    ∀ {ι : Type} (A : HalfOpenLatticeBox 3) (I : Finset ι) (O : ι → HalfOpenLatticeBox 3),
    I.card ≤ count → (∀ j, (required : ℤ) ≤ A.upper j - A.lower j) →
    (∀ r ∈ I, ∀ j, (O r).lower j ≤ (O r).upper j) →
    (∀ r ∈ I, ∃ j, (O r).upper j - (O r).lower j ≤ (bound : ℤ)) →
    Nonempty (SharedMovieEndpointGrid M events A I O side width depth margin outerMargin guard) := by
  let n := Fintype.card (MovieEndpointTag M events)
  let e := Fintype.equivFin (MovieEndpointTag M events)
  let row : Fin n → Fin ((M : ℕ) + 1) := movieEndpointRow ∘ e.symm
  let col : Fin n → Fin ((M : ℕ) + 1) := movieEndpointColumn ∘ e.symm
  obtain ⟨side, width, depth, hs, hw, hd, hsM, hwM, hdM, hsf, hwf, hdf, hSize, hDepth⟩ :=
    exists_arrayMachine_periodicDimensions M n sideFloor widthFloor margin
  refine ⟨side, width, depth, hs, hw, hd, hsM, hwM, hdM, hsf, hwf, hdf, ?_⟩
  intro outerMargin guard
  let length : Fin 3 → ℕ := ![((M : ℕ) + 1) * width, ((M : ℕ) + 1) * width, depth]
  let need := fun j => (count + 1) * ((length j + bound + 2 * guard + 1) * (M : ℕ)) + 2 * outerMargin
  let required := (Finset.univ : Finset (Fin 3)).sup need
  refine ⟨required, ?_⟩
  intro ι A I O hCount hAvailable hOrder hShort
  have hFits (j : Fin 3) :
      ((((I.card + 1) * ((length j + bound + 2 * guard + 1) * (M : ℕ)) : ℕ)) : ℤ)
        + 2 * (outerMargin : ℤ) ≤ A.upper j - A.lower j := by
    have hSm : (I.card + 1) * ((length j + bound + 2 * guard + 1) * (M : ℕ)) + 2 * outerMargin ≤ need j :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ hCount)) _
    have hReq := hSm.trans (Finset.le_sup (f := need) (Finset.mem_univ j))
    exact (by exact_mod_cast hReq : _ ≤ (required : ℤ)).trans (hAvailable j)
  obtain ⟨B, rooms, hB, hDims, hWall, hAvoid, hSizes, hNested, hStrips, hApart⟩ :=
    exists_clearArrayMachineEndpointGrid A I O M (M + 1) (M + 1) width depth side margin outerMargin guard bound n
      row col (Nat.succ_pos _) (Nat.succ_pos _) hw hd hwM hdM hs hsM hSize hDepth hOrder hShort hFits
  refine ⟨⟨B, rooms ∘ e, hB, ?_, hDims 2, ?_, hWall, hAvoid,
    fun p j => hSizes (e p) j, fun p => hNested (e p), ?_, fun i j hne => hApart (e.injective.ne hne)⟩⟩
  · intro j hj
    fin_cases j
    · change B.upper (0 : Fin 3) = B.lower 0 + (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ)
      have hb : B.upper 0 - B.lower 0 = (((((M : ℕ) + 1) * width : ℕ)) : ℤ) := hDims 0
      rw [Nat.cast_mul] at hb
      exact (sub_eq_iff_eq_add.mp hb).trans (add_comm _ _)
    · change B.upper (1 : Fin 3) = B.lower 1 + (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ)
      have hb : B.upper 1 - B.lower 1 = (((((M : ℕ) + 1) * width : ℕ)) : ℤ) := hDims 1
      rw [Nat.cast_mul] at hb
      exact (sub_eq_iff_eq_add.mp hb).trans (add_comm _ _)
    · exact (hj rfl).elim
  · intro j
    rw [hDims]
    apply Int.natCast_dvd_natCast.mpr
    fin_cases j
    · exact hwM.trans (dvd_mul_left _ _)
    · exact hwM.trans (dvd_mul_left _ _)
    · exact hdM
  · intro t j S hS
    apply hStrips (e t) j S
    simpa only [row, col, Function.comp_apply, Equiv.symm_apply_apply] using hS

end ContinuousRectangleTilings.ProjectedArray
