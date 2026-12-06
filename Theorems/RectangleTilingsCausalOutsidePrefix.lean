import Theorems.RectangleTilingsCausalOutsideConstruction
import Theorems.RectangleTilingsCapInventoryPhases

/-! Attach the actual outer cap to the later causal stages. A cap with its
own parks has those bridges in the fixed world of the ordinary chronology. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)

theorem fullWorld_before (physical : Finset (Site 4)) (lo : ℤ) (height : ℕ)
    (hEnd : lo + (height : ℤ) ≤ start) :
    fullWorld D physical ∩ extrudedRegion movie lo height base =
      physical ∩ extrudedRegion movie lo height base := by
  ext u
  simp only [fullWorld, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hu | ⟨p, hX | hY⟩, hSlab⟩
    · exact ⟨hu, hSlab⟩
    · have ht := ((originalAt D p).movieCells_mem u).mp hX
      have hlo := ((C.cell_bounds p.1.isLt).1.trans ((D p.1).original_start p.2)).trans ht.1
      have hhi := ((mem_extrudedRegion movie lo height base u).mp hSlab).2.1
      omega
    · have ht := ((parkedAt D p).movieCells_mem u).mp hY
      have hlo := ((C.cell_bounds p.1.isLt).1.trans ((D p.1).parked_start p.2)).trans ht.1
      have hhi := ((mem_extrudedRegion movie lo height base u).mp hSlab).2.1
      omega
  · rintro ⟨hu, hSlab⟩
    exact ⟨Or.inl hu, hSlab⟩

theorem fullWorld_of_emptyChronology (physical : Finset (Site 4)) (hEmpty : C.count = 0) :
    fullWorld D physical = physical := by
  have hKeys : (Finset.univ : Finset (Key D)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p _
    have h := p.1.isLt
    omega
  simp only [fullWorld, hKeys, Finset.biUnion_empty, Finset.union_empty]

theorem append_outerPrefix {P : Finset (Box 4)} {scale : ℕ}
    (physical : Finset (Site 4)) (state : ℕ → ArrayBoundary P movie scale)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hCells : ∀ k : Fin C.count,
      CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)))
    (lo : ℤ) (height : ℕ) (entry held : ArrayBoundary P movie scale)
    (hEnd : lo + (height : ℤ) = start) (hPeriod : (M : ℕ) ∣ height)
    (hHeld : held.PhaseMatched M (state 0))
    (hPrefix : PositiveArrayStage base entry held (physical ∩ extrudedRegion movie lo height base) lo height) :
    ∃ output : ArrayBoundary P movie scale, output.PhaseMatched M (state C.count) ∧
      PositiveArrayStage base entry output
        (fullWorld D physical ∩ extrudedRegion movie lo (height + C.height) base) lo (height + C.height) := by
  by_cases hEmpty : C.count = 0
  · have hHeight : C.height = 0 := by simp [LiteralMovieChronology.height, hEmpty]
    rw [hEmpty, hHeight, Nat.add_zero, fullWorld_of_emptyChronology D physical hEmpty]
    exact ⟨held, hHeld, hPrefix⟩
  obtain ⟨L, R, hIn, hOut, hSuffix⟩ :=
    positiveStage_of_cellCertificates D physical state hM (Nat.pos_of_ne_zero hEmpty) hCells
  rw [← fullWorld_before D physical lo height hEnd.le] at hPrefix
  have hSuffix' : PositiveArrayStage base L R
      (fullWorld D physical ∩ extrudedRegion movie (lo + (height : ℤ)) C.height base)
      (lo + (height : ℤ)) C.height :=
    Eq.mp (congrArg (fun z => PositiveArrayStage base L R
      (fullWorld D physical ∩ extrudedRegion movie z C.height base) z C.height) hEnd.symm) hSuffix
  have hJoin := hPrefix.append hSuffix' hM hPeriod (ArrayBoundary.phaseMatched_trans hHeld
    (ArrayBoundary.phaseMatched_symm hIn))
  rw [← Finset.inter_union_distrib_left, (extrudedRegion_append movie base lo height C.height).2] at hJoin
  exact ⟨R.shiftHeight height, hOut.shiftHeight_left hPeriod, hJoin⟩

/-- The inward right-side chronology is periodic. The final upper cap
can have arbitrary height because it is attached in the actual clock. -/
theorem append_reflected_outerCap {P : Finset (Box 4)} {scale : ℕ}
    (physical : Finset (Site 4)) (state : ℕ → ArrayBoundary P movie scale)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hCells : ∀ k : Fin C.count,
      CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)))
    (height : ℕ) (capInput : ArrayBoundary P movie scale)
    (hCapInput : capInput.PhaseMatched M ((state 0).waitingDual M))
    (hCap : PositiveArrayStage base capInput (ArrayBoundary.empty P movie scale)
      (reflectRegion movie 0 physical ∩ extrudedRegion movie (-start) height base) (-start) height) :
    ∃ input : ArrayBoundary P movie scale, input.PhaseMatched M ((state C.count).waitingDual M) ∧
      PositiveArrayStage base input (ArrayBoundary.empty P movie scale)
        (reflectRegion movie 0 (fullWorld D physical) ∩
          extrudedRegion movie (-finish) (C.height + height) base)
        (-finish) (C.height + height) := by
  by_cases hEmpty : C.count = 0
  · have hHeight : C.height = 0 := by simp [LiteralMovieChronology.height, hEmpty]
    have hTime : -finish = -start := by have hh := C.height_cast; omega
    rw [hEmpty, hHeight, Nat.zero_add, fullWorld_of_emptyChronology D physical hEmpty, hTime]
    exact ⟨capInput, hCapInput, hCap⟩
  obtain ⟨L, R, hIn, hOut, hStage⟩ :=
    positiveStage_of_cellCertificates D physical state hM (Nat.pos_of_ne_zero hEmpty) hCells
  have hClock : 0 - (start + (C.height : ℤ)) = -finish := by
    have h := C.height_cast
    omega
  have hEnd : -finish + (C.height : ℤ) = -start := by
    have h := C.height_cast
    omega
  have hPeriod : (M : ℕ) ∣ C.height :=
    Finset.dvd_sum (fun k hk => C.cell_width_dvd (Finset.mem_range.mp hk))
  have hInter (U V : Finset (Site 4)) : reflectRegion movie 0 (U ∩ V) =
      reflectRegion movie 0 U ∩ reflectRegion movie 0 V := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_inter]
  have hCapWorld : reflectRegion movie 0 (fullWorld D physical) ∩ extrudedRegion movie (-start) height base =
      reflectRegion movie 0 physical ∩ extrudedRegion movie (-start) height base := by
    have h := congrArg (reflectRegion movie 0)
      (fullWorld_before D physical (start - (height : ℤ)) height (by omega))
    have hh : 0 - (start - (height : ℤ) + (height : ℤ)) = -start := by ring
    simpa only [hInter, reflectRegion_movie_extruded, hh] using h
  have hReflected := hStage.reflect 0
  rw [hInter, reflectRegion_movie_extruded, hClock] at hReflected
  have hInput := hOut.reflect_periodic_to_waitingDual M hStage.outputFits hPeriod
  have hOutput := hIn.reflect_periodic_to_waitingDual M hStage.inputFits hPeriod
  rw [← hCapWorld, ← hEnd] at hCap
  have hJoin := hReflected.appendFinal hCap hM hPeriod
    (ArrayBoundary.phaseMatched_trans hOutput (ArrayBoundary.phaseMatched_symm hCapInput))
  rw [← Finset.inter_union_distrib_left, (extrudedRegion_append movie base (-finish) C.height height).2] at hJoin
  exact ⟨R.reflectHeight C.height, hInput, hJoin⟩

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch
