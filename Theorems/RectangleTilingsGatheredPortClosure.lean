import Theorems.RectangleTilingsGatheredTerminalStage
import Theorems.RectangleTilingsTerminalCapThree

/-! Complete the bridge, terminal gather, and literal cap in one region. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings.SparseRelationRealization

open TypedParticle ParticleBoundaryStages ParticleRestGaps SparseContextTransport

/-- The literal cap may start from dense packets. A gather whose output
matches those packets makes the sparse demand for the complete lower
movie. The bridge occupies its prescribed interval below that gather. -/
theorem exists_fill_of_phaseMatched_lower_and_gathered_cap {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∃ C : ℕ, 0 < C ∧ D ≤ C ∧ ∀ N : ℕ, ∃ L Q : ℕ, ∀ (a g : ℕ) (_ha : 0 < a)
        (base : HalfOpenLatticeBox 2) (physical parked target gatherIn mid capIn : Boundary a)
        (start : ℤ) (H offset before G t : ℕ) (lowerHoles topHoles : Finset (Site 3)),
      D ≤ (M : ℕ) → C ≤ a → Nat.ModEq (M : ℕ) a 1 → 6 * C ≤ g →
      parked.anchors.card ≤ N → target.anchors.card ≤ N →
      IsSparse M base (relationGap Q a (M : ℕ) g) g parked →
      IsSparse M base (relationGap Q a (M : ℕ) g) g target →
      (∀ j, (chargeBridgeWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) →
      start ≡ 0 [ZMOD ((M : ℕ) : ℤ)] →
      (M : ℕ) ∣ H → (M : ℕ) ∣ offset → (M : ℕ) ∣ before → (M : ℕ) ∣ G →
      H + (4 * (M : ℕ) + L * (88 * (M : ℕ) ^ 3 + 4 * (M : ℕ)) + 40 * Q * (M : ℕ)) ≤ before →
      PhaseMatched (M : ℕ) physical parked →
      PositiveBoundaryStage P base.finsetCells (Boundary.empty a) (physical.shiftHeight offset) lowerHoles start H →
      PhaseMatched (M : ℕ) target gatherIn →
      PositiveBoundaryStage P base.finsetCells gatherIn mid ∅ (start + (before : ℤ)) G →
      PhaseMatched (M : ℕ) mid capIn →
      PositiveBoundaryStage P base.finsetCells capIn (Boundary.empty a) topHoles
        (start + ((before + G : ℕ) : ℤ)) t →
      finiteRegionCharge P (tailPrismCells start (before + G + t) base.finsetCells \
        (lowerHoles ∪ topHoles)) = 0 →
      FiniteRegionTiling P (tailPrismCells start (before + G + t) base.finsetCells \
        (lowerHoles ∪ topHoles)) := by
  obtain ⟨D, hD, hClosure⟩ := exists_fill_of_phaseMatched_sparse_port_endpoints hP
  obtain ⟨Cj, hJoin⟩ := exists_gatheredTerminalStage_uniform_threshold hP
  refine ⟨D, hD, fun M hM => ?_⟩
  obtain ⟨Cb, hCb, hDB, hFill⟩ := hClosure M hM
  let C := max Cb Cj
  have hb : Cb ≤ C := le_max_left _ _
  have hj : Cj ≤ C := le_max_right _ _
  refine ⟨C, hCb.trans_le hb, hDB.trans hb, fun N => ?_⟩
  obtain ⟨L, Q, hFill⟩ := hFill N
  refine ⟨L, Q, ?_⟩
  intro a g ha base physical parked target gatherIn mid capIn start H offset before G t lowerHoles topHoles
    hDM hCa hPhase hg hCount hTarget hSparse hDest hWide hStart hH ho hBefore hG hTime
    hPhysical hLower hTargetIn hGather hm hTop hZero
  have hTop' : PositiveBoundaryStage P base.finsetCells capIn (Boundary.empty a) topHoles
      (start + (before : ℤ) + (G : ℤ)) t := by simpa only [Nat.cast_add, add_assoc] using hTop
  have hCombined := hJoin M hM (hj.trans hCa) hG hm hGather hTop'
  have hStartCap : start + (before : ℤ) ≡ 0 [ZMOD ((M : ℕ) : ℤ)] := by
    have hdiv : ((M : ℕ) : ℤ) ∣ (before : ℤ) := by exact_mod_cast hBefore
    simpa only [add_zero] using hStart.add (Int.modEq_zero_iff_dvd.mpr hdiv)
  have hOrder (j : Fin 2) : base.lower j ≤ base.upper j :=
    sub_nonneg.mp ((Int.natCast_nonneg _).trans (hWide j))
  have hCharge := positiveTerminalStage_inventory_charge hP M hM _ gatherIn topHoles _
    hPhase hStartCap hCombined
  rw [hP.terminalCap_charge_eq_whole_three M hM base hOrder start before (G + t) hBefore] at hCharge
  have hTiling := hFill a g ha base physical parked target gatherIn start H offset before (G + t) lowerHoles topHoles
    hDM (hb.trans hCa) hPhase ((Nat.mul_le_mul_left 6 hb).trans hg) hCount hTarget hSparse hDest
    hWide hStart hH ho hBefore hTime hPhysical hTargetIn hLower hCombined hCharge
    (by simpa only [← Nat.add_assoc] using hZero)
  simpa only [← Nat.add_assoc] using hTiling

/-- The literal cap may start from dense packets. A gather whose output
matches those packets makes the sparse demand for the complete lower
movie. The bridge occupies its prescribed interval below that gather. -/
theorem exists_fill_of_sparse_lower_and_gathered_cap {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (N : ℕ),
      ∃ C L Q : ℕ, 0 < C ∧ D ≤ C ∧ ∀ (a g : ℕ) (_ha : 0 < a)
        (base : HalfOpenLatticeBox 2) (parked target mid capIn : Boundary a)
        (start : ℤ) (H offset before G t : ℕ) (lowerHoles topHoles : Finset (Site 3)),
      D ≤ (M : ℕ) → C ≤ a → Nat.ModEq (M : ℕ) a 1 → 6 * C ≤ g →
      parked.anchors.card ≤ N → target.anchors.card ≤ N →
      IsSparse M base (relationGap Q a (M : ℕ) g) g parked →
      IsSparse M base (relationGap Q a (M : ℕ) g) g target →
      (∀ j, (chargeBridgeWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) →
      start ≡ 0 [ZMOD ((M : ℕ) : ℤ)] →
      (M : ℕ) ∣ H → (M : ℕ) ∣ offset → (M : ℕ) ∣ before → (M : ℕ) ∣ G →
      H + (4 * (M : ℕ) + L * (88 * (M : ℕ) ^ 3 + 4 * (M : ℕ)) + 40 * Q * (M : ℕ)) ≤ before →
      PositiveBoundaryStage P base.finsetCells (Boundary.empty a) (parked.shiftHeight offset) lowerHoles start H →
      PositiveBoundaryStage P base.finsetCells target mid ∅ (start + (before : ℤ)) G →
      PhaseMatched (M : ℕ) mid capIn →
      PositiveBoundaryStage P base.finsetCells capIn (Boundary.empty a) topHoles
        (start + ((before + G : ℕ) : ℤ)) t →
      finiteRegionCharge P (tailPrismCells start (before + G + t) base.finsetCells \
        (lowerHoles ∪ topHoles)) = 0 →
      FiniteRegionTiling P (tailPrismCells start (before + G + t) base.finsetCells \
        (lowerHoles ∪ topHoles)) := by
  obtain ⟨D, hD, all⟩ := exists_fill_of_phaseMatched_lower_and_gathered_cap hP
  refine ⟨D, hD, fun M hM N => ?_⟩
  obtain ⟨C, hC, hDC, fill⟩ := all M hM
  obtain ⟨L, Q, fill⟩ := fill N
  refine ⟨C, L, Q, hC, hDC, ?_⟩
  intro a g ha base parked target mid capIn start H offset before G t lowerHoles topHoles
    hDM hCa hPhase hg hs ht hSparse hTarget hWide hStart hH ho hBefore hG hTime hLower hGather hm hTop hZero
  exact fill a g ha base parked parked target target mid capIn start H offset before G t lowerHoles topHoles
    hDM hCa hPhase hg hs ht hSparse hTarget hWide hStart hH ho hBefore hG hTime
    ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩ hLower ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩ hGather hm hTop hZero

end ContinuousRectangleTilings.SparseRelationRealization
