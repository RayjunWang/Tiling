import Theorems.RectangleTilingsFarPortParking
import Theorems.RectangleTilingsProtectedPortMovie

/-! The positive join between local dispersal and far parking. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open TypedParticle ParticleRestGaps

/-- Append actual stages at their shared cut through a positive
periodic join. The original holes and literal upper boundary are retained. -/
theorem exists_append_positiveBoundaryStage_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ M : ℕ, (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) →
      ∀ {a H K : ℕ} {base : Finset (Site 2)} {S U V T : Boundary a}
        {X Y : Finset (Site 3)} {start : ℤ},
      C ≤ a → M ∣ H → PhaseMatched M U V →
      PositiveBoundaryStage P base S U X start H →
      PositiveBoundaryStage P base V T Y (start + (H : ℤ)) K →
      PositiveBoundaryStage P base S (T.shiftHeight H) (X ∪ Y) start (H + K) := by
  obtain ⟨C, hJoin⟩ := exists_positive_spanning_join_uniform_threshold hP
  refine ⟨C, ?_⟩
  intro M hM a H K base S U V T X Y start ha hH hPhase hLeft hRight
  have hFits (x : Site 2) (hx : x ∈ U.anchors) : U.height x ≤ H := (hLeft.outputFits x hx).1
  have h := hJoin M hM a U V start H 0 ha hFits hH (dvd_zero M) hPhase
  rw [spanningJoin_eq_joinRegion _ _ _ _ _ hFits, Nat.add_zero] at h
  exact hLeft.append hRight h

/-- A far-transport stage after the local dispersals can be kept in
one protected block. Its hole-free join preserves the absorption sites. -/
theorem exists_protectedPortBlock_appendParking_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {a : ℕ} {base : HalfOpenLatticeBox 2} (b : ProtectedPortBlock P M base a)
        (source out target : Boundary a) (H : ℕ), C ≤ a → (M : ℕ) ∣ H →
      PhaseMatched (M : ℕ) b.parked source →
      PositiveBoundaryStage P base.finsetCells source out ∅ b.finish H →
      PhaseMatched (M : ℕ) out target →
      ∃ extended : ProtectedPortBlock P M base a,
        extended.start = b.start ∧ extended.absorptionHeight = b.absorptionHeight ∧
        extended.dispersalHeight = b.dispersalHeight + H ∧
        extended.input = b.input ∧ extended.holes = b.holes ∧
        extended.parked = out.shiftHeight b.dispersalHeight ∧
        PhaseMatched (M : ℕ) extended.parked target := by
  obtain ⟨C, hJoin⟩ := exists_append_positiveBoundaryStage_uniform_threshold hP
  refine ⟨C, ?_⟩
  intro M hM a base b source out target H ha hH hPhase hFar hOut
  have hFar' : PositiveBoundaryStage P base.finsetCells source out ∅
      (b.start + (b.absorptionHeight : ℤ) + (b.dispersalHeight : ℤ)) H := by
    simpa only [ProtectedPortBlock.finish, ProtectedPortBlock.height, Nat.cast_add, add_assoc] using hFar
  have hDispersed : PositiveBoundaryStage P base.finsetCells b.dispersalInput
      (out.shiftHeight b.dispersalHeight) ∅ (b.start + (b.absorptionHeight : ℤ))
      (b.dispersalHeight + H) := by
    simpa only [Finset.empty_union] using hJoin M hM ha b.dispersalPeriod hPhase b.dispersal hFar'
  let extended : ProtectedPortBlock P M base a :=
    { b with
      dispersalHeight := b.dispersalHeight + H
      parked := out.shiftHeight b.dispersalHeight
      dispersalPeriod := dvd_add b.dispersalPeriod hH
      dispersal := hDispersed }
  exact ⟨extended, rfl, rfl, rfl, rfl, rfl, rfl, hOut.shiftHeight_left b.dispersalPeriod⟩

end ContinuousRectangleTilings.ParticleBoundaryStages
