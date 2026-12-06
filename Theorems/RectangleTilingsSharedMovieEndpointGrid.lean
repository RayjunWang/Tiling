import Theorems.RectangleTilingsArrayMachineResidueSlots

/-! Reserve both boundary-cap rooms and every event room in a common
literal grid before the outside carrier inventories are emitted. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

abbrev MovieEndpointTag (M : ℕ+) (events : ℕ) :=
  Option (Fin events) × Bool × Fin (M : ℕ)

def movieEndpointRow {M : ℕ+} {events : ℕ} (t : MovieEndpointTag M events) : Fin ((M : ℕ) + 1) :=
  if t.2.1 then t.2.2.succ else 0

def movieEndpointColumn {M : ℕ+} {events : ℕ} (t : MovieEndpointTag M events) : Fin ((M : ℕ) + 1) :=
  if t.2.1 then 0 else t.2.2.succ

structure SharedMovieEndpointGrid {ι : Type} (M : ℕ+) (events : ℕ)
    (A : HalfOpenLatticeBox 3) (I : Finset ι) (O : ι → HalfOpenLatticeBox 3)
    (side width depth margin outerMargin guard : ℕ) where
  machine : HalfOpenLatticeBox 3
  room : MovieEndpointTag M events → HalfOpenLatticeBox 3
  nested : machine.IsNestedIn A
  lateralSize : ∀ j ≠ (2 : Fin 3), machine.upper j = machine.lower j + (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ)
  depthSize : machine.upper 2 - machine.lower 2 = (depth : ℤ)
  machinePeriodic : ∀ j, (M : ℤ) ∣ machine.upper j - machine.lower j
  wall : ∀ j, A.lower j + (outerMargin : ℤ) ≤ machine.lower j ∧ machine.upper j + (outerMargin : ℤ) ≤ A.upper j
  originalAvoid : ∀ r ∈ I, machine.SeparatedBy (O r) (guard : ℤ)
  roomWidth : ∀ i j, (room i).upper j - (room i).lower j = (side : ℤ)
  roomNested : ∀ i, (room i).IsNestedIn machine
  strips : ∀ t j (S : HalfOpenLatticeBox 3),
    (S = arrayGridStrip machine 0 width (movieEndpointRow t).val ∨
      S = arrayGridStrip machine 1 width (movieEndpointColumn t).val) →
    S.lower j + (margin : ℤ) ≤ (room t).lower j ∧ (room t).upper j + (margin : ℤ) ≤ S.upper j
  roomPair : Pairwise fun i j => (room i).SeparatedBy (room j) (margin : ℤ)

theorem exists_uniform_sharedMovieEndpointGrid (M : ℕ+) (events count bound sideFloor widthFloor margin outerMargin guard : ℕ) :
    ∃ side width depth required : ℕ,
      0 < side ∧ 0 < width ∧ 0 < depth ∧ (M : ℕ) ∣ side ∧ (M : ℕ) ∣ width ∧ (M : ℕ) ∣ depth ∧
      sideFloor ≤ side ∧ widthFloor ≤ width ∧ widthFloor ≤ depth ∧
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
  let length : Fin 3 → ℕ := ![((M : ℕ) + 1) * width, ((M : ℕ) + 1) * width, depth]
  let need := fun j => (count + 1) * ((length j + bound + 2 * guard + 1) * (M : ℕ)) + 2 * outerMargin
  let required := (Finset.univ : Finset (Fin 3)).sup need
  refine ⟨side, width, depth, required, hs, hw, hd, hsM, hwM, hdM, hsf, hwf, hdf, ?_⟩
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

namespace SharedMovieEndpointGrid

variable {ι : Type} {M : ℕ+} {events : ℕ}
  {A : HalfOpenLatticeBox 3} {I : Finset ι} {O : ι → HalfOpenLatticeBox 3}
  {side width depth margin outerMargin guard : ℕ}
  (X : SharedMovieEndpointGrid M events A I O side width depth margin outerMargin guard)
  {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem inputRoomSlots (B : ArrayBoundary P movie scale)
    (assign : ArrayCarrier P → MovieEndpointTag M events) (gap : ℕ) (hGap : gap ≤ margin)
    (hAssigned : ∀ p ∈ B.carriers,
      (assign p).2.1 = false ∧ (assign p).2.2.val = B.height p % (M : ℕ) ∧
      (arrayFootprint movie (B.atom p) scale).IsNestedIn (X.room (assign p))) :
    B.InputRoomSlots M X.machine width gap := by
  intro p hp j S hS
  obtain ⟨he, hr, hn⟩ := hAssigned p hp
  have hR := X.strips (assign p) j S (by
    simpa only [movieEndpointRow, movieEndpointColumn, he, Bool.false_eq_true, if_false,
      Fin.val_zero, Fin.val_succ, hr] using hS)
  have hN := hn j
  have hG : (gap : ℤ) ≤ margin := Int.ofNat_le.mpr hGap
  exact ⟨by omega, by omega⟩

theorem outputRoomSlots (B : ArrayBoundary P movie scale)
    (assign : ArrayCarrier P → MovieEndpointTag M events) (gap : ℕ) (hGap : gap ≤ margin)
    (hAssigned : ∀ p ∈ B.carriers,
      (assign p).2.1 = true ∧ (assign p).2.2.val = B.height p % (M : ℕ) ∧
      (arrayFootprint movie (B.atom p) scale).IsNestedIn (X.room (assign p))) :
    B.OutputRoomSlots M X.machine width gap := by
  intro p hp j S hS
  obtain ⟨he, hr, hn⟩ := hAssigned p hp
  have hR := X.strips (assign p) j S (by
    simpa only [movieEndpointRow, movieEndpointColumn, he, if_true, Fin.val_zero, Fin.val_succ, hr] using hS)
  have hN := hn j
  have hG : (gap : ℤ) ≤ margin := Int.ofNat_le.mpr hGap
  exact ⟨by omega, by omega⟩

end SharedMovieEndpointGrid

end ContinuousRectangleTilings.ProjectedArray

