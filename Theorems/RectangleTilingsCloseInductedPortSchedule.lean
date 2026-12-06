import Theorems.RectangleTilingsScheduledPortInduction
import Theorems.RectangleTilingsGatheredPortClosure
import Theorems.RectangleTilingsSparseParkedBoundaries

/-! Close the chronological physical schedule through its terminal gather. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings.SparseRelationRealization

open TypedParticle ParticleBoundaryStages ParticleRestGaps SparseContextTransport

def bridgeHeightBudget (M L Q : ℕ) : ℕ :=
  4 * M + L * (88 * M ^ 3 + 4 * M) + 40 * Q * M

/-- Close a schedule specified by its actual one-cluster transition.
The recorded work envelopes leave room for the literal final bridge. -/
theorem exists_fill_of_inductedPortSchedule_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∃ C : ℕ, 0 < C ∧ D ≤ C ∧ ∀ N : ℕ, ∃ L Q : ℕ,
        ∀ {ι : Type} [DecidableEq ι] (a g S : ℕ) (_ha : 0 < a) (base : HalfOpenLatticeBox 2)
        (bottom : ProtectedPortBlock P M base a) (events : Finset ι) (clusters : Finset (Finset ι))
        (ordered : List (Finset ι)) (F : ι → HalfOpenLatticeBox 2) (level : ι → ℤ)
        (depth : ι → ℕ) (padding : ℕ) (work : ℕ → ℕ) (ready : ℕ → Boundary a → Prop)
        (before gatherHeight capHeight : ℕ) (target gatherIn mid capIn : Boundary a) (topHoles : Finset (Site 3)),
      let bh := bridgeHeightBudget M L Q
      let hull := fun T => eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) T
      let band := fun T => sidePortWorkInterval M padding work (hull T)
      let absorption := fun T => sidePortAbsorptionInterval M padding (hull T)
      let atStep := fun j => ordered.getD j ∅
      let lowerHoles := bottom.holes ∪ absoluteSidePortHoles events F level depth
      let start := bottom.start
      D ≤ (M : ℕ) → C ≤ a → Nat.ModEq (M : ℕ) a 1 → 6 * C ≤ g → relationGap Q a (M : ℕ) g ≤ S →
      (∀ j, (chargeBridgeWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) →
      bottom.input = Boundary.empty a →
      IsEventPartition events clusters → ordered.toFinset = clusters →
      ordered.Pairwise (fun A B => (band A).upper < (band B).lower) →
      (∀ T ∈ clusters, bottom.finish ≤ (band T).lower) →
      bottom.finish + (bh : ℤ) ≤ start + (before : ℤ) →
      (∀ T ∈ clusters, (band T).upper + (bh : ℤ) ≤ start + (before : ℤ)) →
      ready 0 bottom.parked →
      (∀ j B, ready j B → IsSparse M base S g (B.normalizeHeights M) ∧ B.anchors.card ≤ N) →
      (∀ j < ordered.length, ∀ old : Boundary a, ready j old →
        ∃ block : ProtectedPortBlock P M base a,
          block.start = (absorption (atStep j)).lower ∧
          block.absorptionHeight = (absorption (atStep j)).width ∧
          block.dispersalHeight ≤ work (hull (atStep j)).width ∧
          block.holes = absoluteSidePortHoles (atStep j) F level depth ∧
          PhaseMatched (M : ℕ) old block.input ∧ ready (j + 1) block.parked) →
      (M : ℕ) ∣ before → (M : ℕ) ∣ gatherHeight →
      target.anchors.card ≤ N → IsSparse M base S g target →
      PhaseMatched (M : ℕ) target gatherIn →
      PositiveBoundaryStage P base.finsetCells gatherIn mid ∅ (start + (before : ℤ)) gatherHeight →
      PhaseMatched (M : ℕ) mid capIn →
      PositiveBoundaryStage P base.finsetCells capIn (Boundary.empty a) topHoles
        (start + ((before + gatherHeight : ℕ) : ℤ)) capHeight →
      finiteRegionCharge P (tailPrismCells start (before + gatherHeight + capHeight) base.finsetCells \
        (lowerHoles ∪ topHoles)) = 0 →
      FiniteRegionTiling P (tailPrismCells start (before + gatherHeight + capHeight) base.finsetCells \
        (lowerHoles ∪ topHoles)) := by
  obtain ⟨D, hD, hClosure⟩ := exists_fill_of_phaseMatched_lower_and_gathered_cap hP
  obtain ⟨Ci, _, hInduct⟩ := exists_inductedProtectedPortMovie_uniform_threshold hP
  refine ⟨D, hD, fun M hM => ?_⟩
  obtain ⟨Cb, hCb, hDB, hFill⟩ := hClosure M hM
  let C := max Ci Cb
  have hi : Ci ≤ C := le_max_left _ _
  have hb : Cb ≤ C := le_max_right _ _
  refine ⟨C, hCb.trans_le hb, hDB.trans hb, fun N => ?_⟩
  obtain ⟨L, Q, hFill⟩ := hFill N
  refine ⟨L, Q, ?_⟩
  intro ι inst a g S ha base bottom events clusters ordered F level depth padding work ready before
    gatherHeight capHeight target gatherIn mid capIn topHoles
  dsimp only
  intro hDM hCa hPhase hg hSG hWide hInput hPart hOrder hDis hEarliest hAfterBottom hAfter
    hReady hState hAdvance hBefore hG hTarget hSparseTarget hGatherIn hGather hm hTop hZero
  let G := relationGap Q a (M : ℕ) g
  let bh := bridgeHeightBudget M L Q
  have hGg : g ≤ G := (relationGap_spec Q a (M : ℕ) g).1
  have hWide' (j : Fin 2) : (relationWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hWide j)
  have hBase := relationWidth_baseThick M Q a g Ci (hi.trans hCa) base hWide'
  have hRest (j : ℕ) (B : Boundary a) (hB : ready j B) : RestLayout Ci base B := by
    have hp := (hState j B hB).1.bottomPortClearance (hi.trans hCa)
      ((Nat.mul_le_mul_left _ hi).trans hg) (hGg.trans hSG) hBase
    exact ⟨hp.baseThick, hp.nested, hp.lowerGap, hp.upperGap, hp.separated⟩
  obtain ⟨physical, H, offset, hValid, hH, hOffset, hLast, hNone, hLower, _⟩ :=
    hInduct M hM base a bottom events clusters ordered F level depth padding work ready
      (hi.trans hCa) hPhase hInput hPart hOrder hDis hEarliest hReady hRest hAdvance
  have hTime : H + bh ≤ before := by
    have ht : bottom.start + (H : ℤ) + (bh : ℤ) ≤ bottom.start + (before : ℤ) := by
      by_cases he : ordered = []
      · rwa [hNone he]
      · have hp : 0 < ordered.length := List.length_pos_iff.mpr he
        let j := ordered.length - 1
        have hj : j + 1 = ordered.length := by dsimp [j]; omega
        have hj' : j < ordered.length := by omega
        have hc : ordered.getD j ∅ ∈ clusters := by
          rw [← hOrder, List.getD_eq_getElem _ _ hj']
          exact List.mem_toFinset.mpr (List.getElem_mem hj')
        have hZ := hAfter (ordered.getD j ∅) hc
        have hL := hLast j hj
        change _ ≤ (sidePortWorkInterval M padding work
          (eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) (ordered.getD j ∅))).upper at hL
        exact (add_le_add_left hL (bh : ℤ)).trans hZ
    omega
  let parked := physical.normalizeHeights M
  have hSource : IsSparse M base G g parked := by
    have h := (hState ordered.length physical hValid).1
    exact ⟨h.height, h.margin, fun u hu v hv hne => (h.separated u hu v hv hne).lower_gap
      (Int.ofNat_le.mpr hSG)⟩
  have hDest : IsSparse M base G g target :=
    ⟨hSparseTarget.height, hSparseTarget.margin, fun u hu v hv hne =>
      (hSparseTarget.separated u hu v hv hne).lower_gap (Int.ofNat_le.mpr hSG)⟩
  exact hFill a g ha base physical parked target gatherIn mid capIn bottom.start H offset before gatherHeight capHeight
    (bottom.holes ∪ absoluteSidePortHoles events F level depth) topHoles hDM (hb.trans hCa) hPhase
    ((Nat.mul_le_mul_left _ hb).trans hg) (hState ordered.length physical hValid).2 hTarget hSource hDest hWide
    bottom.startPhase hH hOffset hBefore hG hTime (physical.phaseMatched_normalizeHeights M)
    hLower hGatherIn hGather hm hTop hZero

end ContinuousRectangleTilings.SparseRelationRealization
