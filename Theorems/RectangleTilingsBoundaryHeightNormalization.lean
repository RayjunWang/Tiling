import Theorems.RectangleTilingsMultiDenseTransferChain

/-! Use positive bounded height representatives without moving anchors. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open TypedParticle SparseDetours

/-- The normalized representative is positive even in residue zero. -/
def phaseHeight (M : ℕ+) (height : ℕ) : ℕ := (M : ℕ) + height % (M : ℕ)

theorem phaseHeight_bounds (M : ℕ+) (height : ℕ) :
    (M : ℕ) ≤ phaseHeight M height ∧ phaseHeight M height < 2 * (M : ℕ) := by
  have h := Nat.mod_lt height M.pos
  unfold phaseHeight
  omega

theorem phaseHeight_modEq (M : ℕ+) (height : ℕ) :
    height ≡ phaseHeight M height [MOD (M : ℕ)] := by
  show height % (M : ℕ) = ((M : ℕ) + height % (M : ℕ)) % (M : ℕ)
  simp

/-- Replace the height at every real anchor by its positive phase
representative. The same macro footprints remain in the same places. -/
def Boundary.normalizeHeights {a : ℕ} (S : Boundary a) (M : ℕ+) : Boundary a where
  anchors := S.anchors
  height p := phaseHeight M (S.height p)
  disjoint := S.disjoint

theorem Boundary.phaseMatched_normalizeHeights {a : ℕ} (S : Boundary a) (M : ℕ+) :
    PhaseMatched (M : ℕ) S (S.normalizeHeights M) :=
  ⟨rfl, fun p _ => phaseHeight_modEq M (S.height p)⟩

theorem Boundary.normalizeHeights_fits {a H : ℕ} (S : Boundary a) (M : ℕ+)
    (B : Finset (Site 2)) (hFit : S.Fits B H) :
    (S.normalizeHeights M).Fits B (2 * (M : ℕ)) :=
  fun p hp => ⟨(phaseHeight_bounds M (S.height p)).2.le, (hFit p hp).2⟩

theorem Boundary.normalizeHeights_agrees {a : ℕ} {S T : Boundary a}
    (h : S.Agrees T) (M : ℕ+) :
    (S.normalizeHeights M).Agrees (T.normalizeHeights M) :=
  ⟨h.1, fun p hp => congrArg (phaseHeight M) (h.2 p hp)⟩

theorem Boundary.family_normalizeHeights {ι : Type*} {a : ℕ}
    (I : Finset ι) (packet : ι → Boundary a) {S : Boundary a} (M : ℕ+)
    (h : MultiDenseTransferChain.IsFamilyBoundary I packet S) :
    MultiDenseTransferChain.IsFamilyBoundary I (fun p => (packet p).normalizeHeights M) (S.normalizeHeights M) :=
  ⟨h.anchors, fun p hp x hx => congrArg (phaseHeight M) (h.height p hp x hx)⟩

/-- Combining the same local carrier layouts preserves all phase
matches. Each anchor is read back in its actual local packet. -/
theorem familyBoundary_phaseMatched {ι : Type*} {a M : ℕ} (I : Finset ι)
    {packet next : ι → Boundary a} {S T : Boundary a}
    (hS : MultiDenseTransferChain.IsFamilyBoundary I packet S)
    (hT : MultiDenseTransferChain.IsFamilyBoundary I next T)
    (hPhase : ∀ p ∈ I, PhaseMatched M (packet p) (next p)) :
    PhaseMatched M S T := by
  classical
  have hAnchor : S.anchors = T.anchors := by
    rw [hS.anchors, hT.anchors]
    exact Finset.biUnion_congr rfl (fun p hp => (hPhase p hp).1)
  refine ⟨hAnchor, ?_⟩
  intro x hx
  obtain ⟨p, hp, hx'⟩ := Finset.mem_biUnion.mp (hS.anchors ▸ hx)
  have hx'' : x ∈ (next p).anchors := (hPhase p hp).1 ▸ hx'
  rw [hS.height p hp x hx', hT.height p hp x hx'']
  exact (hPhase p hp).2 x hx'

end ContinuousRectangleTilings.ParticleBoundaryStages
