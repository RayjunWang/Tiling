import Theorems.RectangleTilingsCausalOutsideBirthParking
import Theorems.RectangleTilingsEventRecodingProjectedCharge

/-! The final physical slice of the ordinary birth certifies neutrality
after removing the temporary native lanes. The resulting parking runs
with the stored and newborn columns held at their actual phases. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  {P : Finset (Box 4)} {scale : ℕ}

theorem of_birth_and_neutral_recoding (physical : Finset (Site 4)) (prior : Finset (Site 3))
    {k : Fin C.count} (B : OutsideCellBatch C movie base k) (stored born : ArrayBoundary P movie scale)
    (birth park : EventInterval) (hStart : birth.lower = (C.cell k.val).lower)
    (hBetween : birth.upper = park.lower) (hFinish : park.upper = (C.cell k.val).upper)
    (hScale : 0 < scale) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hPeriod : (M : ℕ) ∣ birth.width) (hBirthHeight : (M : ℕ) ≤ birth.width) (hParkHeight : 0 < park.width)
    (hStored : stored.footprintSupport ⊆ base) (hBorn : born.Fits (base \ stored.footprintSupport) birth.width)
    (hStrict : ∀ p ∈ born.carriers, born.height p < birth.width)
    (remaining temporary : Finset (Site 3))
    (hTemporary : temporary ⊆ base \ remaining)
    (hTemporaryZero : finiteRegionCharge (deleteAxisPalette P movie) temporary = 0) :
    let world := cellWorld physical prior B
    let birthMask := world ∩ extrudedRegion movie birth.lower birth.width base
    let parkMask := world ∩ extrudedRegion movie park.lower park.width base
    let old := extrudedRegion movie birth.lower birth.width stored.footprintSupport
    Disjoint birthMask old →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born (birthMask ∪ old)
      birth.lower birth.width →
    maskedMovieSlice movie (park.lower - 1) world base = remaining ∪ temporary →
    (∀ held : ArrayBoundary P movie scale,
      held.carriers = stored.carriers ∪ born.carriers →
      held.footprintSupport = stored.footprintSupport ∪ born.footprintSupport →
      (∀ p ∈ held.carriers, held.height p ≤ (M : ℕ)) →
      finiteRegionCharge (deleteAxisPalette P movie) (base \ (remaining ∪ held.footprintSupport)) = 0 →
      PositiveArrayStage base held held parkMask park.lower park.width) →
    ∃ next : ArrayBoundary P movie scale, next.carriers = stored.carriers ∪ born.carriers ∧
      (∀ p ∈ stored.carriers, Nat.ModEq M (next.height p) (stored.height p)) ∧
      (∀ p ∈ born.carriers, next.height p = born.height p) ∧ CellPositive physical prior B stored next := by
  intro world birthMask parkMask old hClear hBirth hLast hBuild
  apply of_birth_and_parking physical prior B stored born birth park hStart hBetween hFinish hScale hM
    hPeriod hBirthHeight hParkHeight hStored hBorn hClear hBirth
  intro next hKeys _ _
  have hSupport : next.footprintSupport = stored.footprintSupport ∪ born.footprintSupport := by
    unfold ArrayBoundary.footprintSupport
    rw [hKeys, Finset.union_biUnion]
    rfl
  have hEndpoint : birth.lower + (birth.width : ℤ) = park.lower := by
    have h := birth.width_cast
    omega
  have hSource : RightEdgeStageSource M base world next park.lower :=
    .streamless_birth stored born birth.lower birth.width (M.pos.trans_le hBirthHeight)
      hEndpoint hBirth hStrict hStored hClear hSupport
  obtain ⟨_, hFit, _⟩ := hSource.projected_seed
  rw [hLast] at hFit
  have hTmp : temporary ⊆ base \ (remaining ∪ next.footprintSupport) := by
    intro u hu
    obtain ⟨hb, hr⟩ := Finset.mem_sdiff.mp (hTemporary hu)
    apply Finset.mem_sdiff.mpr
    refine ⟨hb, ?_⟩
    rintro h
    rcases Finset.mem_union.mp h with h | h
    · exact hr h
    · exact (Finset.mem_sdiff.mp (hFit h)).2 (Finset.mem_union_right _ hu)
  have hCharge := hSource.restore_projected_charge remaining temporary hLast hTmp hTemporaryZero
  let held := next.periodicRepresentative M
  have hPhase : held.PhaseMatched M next := ArrayBoundary.phaseMatched_symm (next.periodicRepresentative_phase M)
  refine ⟨held, hPhase, hBuild held (hPhase.1.trans hKeys) (hPhase.footprintSupport_eq.trans hSupport) ?_ ?_⟩
  · intro p _
    exact (Nat.mod_lt (next.height p) M.pos).le
  · rw [hPhase.footprintSupport_eq]
    exact hCharge

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive
