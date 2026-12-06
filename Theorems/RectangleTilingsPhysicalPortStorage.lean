import Theorems.RectangleTilingsStoredPortBlocks
import Theorems.RectangleTilingsPhysicalPortPackets

/-! Allocate all post-absorption work from actual physical carrier boxes. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours SparseContextTransport ParticleParking
open OrientedCarrierTransfer ConstructedContactFamily MultiDenseTransferChain SparseRelationRealization

/-- From the literal emitted macro packets and their clearance, build
all local work, disperse the packets, and store them out of the way of
the complete future schedule. -/
theorem exists_storeConstructedPhysicalPortBlock_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∀ {ι κ : Type} [Fintype ι] [Nonempty ι]
        (a C S B B₀ g Q N F W farGap : ℕ) (ha : 0 < a)
        (base : HalfOpenLatticeBox 2) (sizes : ι → Box 2) (packet : ∀ j, Packet (sizes j))
        (old active : Boundary a) (hCross : Disjoint old.footprints active.footprints)
        (forbidden : Finset κ) (O : κ → HalfOpenLatticeBox 2)
        (start : ℤ) (H : ℕ) (holes : Finset (Site 3)),
      let extent := workBudget B a (M : ℕ) g S B₀
      C₀ ≤ C → C ≤ (M : ℕ) → C ≤ a → 6 * C ≤ g → g ≤ S → S ≤ farGap → a ≤ W → a ≤ B₀ →
      isolation (Q + N) (M : ℕ) a a g ≤ (S : ℤ) → isolation (B + 1) (M : ℕ) B₀ a g ≤ (S : ℤ) →
      Fintype.card ι * B ≤ N → old.anchors.card ≤ Q →
      (∀ j, ((2 * extent : ℕ) : ℤ) ≤ base.upper j - base.lower j) →
      (∀ j, (C : ℤ) ≤ base.upper j - base.lower j) →
      (∀ j, 0 < (packet j).occupied.card ∧ (packet j).occupied.card ≤ B) →
      (∀ j k, a * (sizes j k : ℕ) ≤ B₀) →
      (∀ j, AmbientContact C base ((packet j).carrier a)) →
      (∀ i j, i ≠ j → ((packet i).carrier a).SeparatedBy ((packet j).carrier a)
        (((S + 2 * (extent + C) : ℕ) : ℤ))) →
      (∀ j u, u ∈ old.anchors → ((packet j).carrier a).SeparatedBy (square a u)
        (((S + extent + C : ℕ) : ℤ))) →
      IsSparse M base S g old →
      forbidden.card ≤ F → (∀ t ∈ forbidden, ∀ j, (O t).upper j - (O t).lower j ≤ (W : ℤ)) →
      (∀ u ∈ old.anchors, ∀ t ∈ forbidden, (square a u).SeparatedBy (O t) (farGap : ℤ)) →
      (∀ j, (ParticleParking.threshold (F + Q) N W (M : ℕ) farGap : ℤ) ≤ base.upper j - base.lower j) →
      (∀ j, (transportWidth Q N a (M : ℕ) S g : ℤ) ≤ base.upper j - base.lower j) →
      IsFamilyBoundary Finset.univ (fun j => (packet j).boundary a ha) active →
      start ≡ 0 [ZMOD ((M : ℕ) : ℤ)] → (M : ℕ) ∣ H →
      PositiveBoundaryStage P base.finsetCells old (old.append active hCross) holes start H →
      ∃ (block : ProtectedPortBlock P M base a) (parked : Boundary a),
        block.input = old ∧ block.start = start ∧ block.absorptionHeight = H ∧ block.holes = holes ∧
        block.dispersalHeight ≤ (Fintype.card ι + Q) * (B * (28 * (M : ℕ))) + 40 * N * (M : ℕ) ∧
        PhaseMatched (M : ℕ) block.parked parked ∧ IsSparse M base S g parked ∧
        parked.anchors.card ≤ old.anchors.card + N ∧
        (∀ x ∈ parked.anchors, ∀ t ∈ forbidden, (square a x).SeparatedBy (O t) (farGap : ℤ)) := by
  obtain ⟨Cl, hCl, hLayout⟩ := exists_contactFamilyLayout_uniform_threshold hP
  obtain ⟨Cb, _, hBlock⟩ := exists_storePhysicalPortBlock_uniform_threshold hP
  let C₀ := max Cl Cb
  have hLC : Cl ≤ C₀ := le_max_left _ _
  have hBC : Cb ≤ C₀ := le_max_right _ _
  refine ⟨C₀, hCl.trans_le hLC, ?_⟩
  intro M hM ι κ inst inst₀ a C S B B₀ g Q N F W farGap ha base sizes packet old active hCross forbidden O start H holes
  dsimp only
  intro hC hCM hCa hg hgS hSfar hAW hAB hIso hIsoLocal hN hQ hRoomLocal hBase hCount hWidth hContact hSep
    hOldClear hOld hF hO hOldAway hRoom hWide hActive hStart hH hAbs
  let extent := workBudget B a (M : ℕ) g S B₀
  obtain ⟨L, hPhase, hWork, _, hPark, hNest⟩ :=
    hLayout M hM sizes packet base a C g S B B₀ ha (hLC.trans hC) hCM hCa hg hgS
      hIsoLocal hAB hCount hWidth hContact hSep hRoomLocal
  have hClear (j : ι) (u : Site 2) (hu : u ∈ old.anchors) : (L.work j).SeparatedBy (square a u) (S : ℤ) := by
    obtain ⟨k, hs | hs⟩ := hOldClear j u hu
    all_goals
      have hWidth := (hWork j k).2
      have hCut := hNest j k
      push_cast at hs hWidth
    · exact ⟨k, Or.inl (by omega)⟩
    · exact ⟨k, Or.inr (by omega)⟩
  have hB : 1 ≤ B := by
    obtain ⟨j⟩ := (inferInstance : Nonempty ι)
    exact ((hCount j).1).trans_le (hCount j).2
  have hD : 2 * (M : ℕ) ≤ B * (28 * (M : ℕ)) := by
    calc
      2 * (M : ℕ) ≤ 28 * (M : ℕ) := Nat.mul_le_mul_right _ (by decide)
      _ ≤ B * (28 * (M : ℕ)) := by simpa using Nat.mul_le_mul_right (28 * (M : ℕ)) hB
  have hActiveCount (j : ι) : 0 < ((packet j).boundary a ha).anchors.card := by
    change 0 < ((packet j).occupied.map (macroAnchorEmbedding (packet j).origin a ha (sizes j))).card
    rw [Finset.card_map]
    exact (hCount j).1
  exact hBlock M hM a C S B (B * (28 * (M : ℕ))) g Q N F W farGap ha base L
    (fun j => (packet j).boundary a ha) old active hCross forbidden O start H holes
    (hBC.trans hC) hCM hCa hg hgS hSfar hAW hIso hB hD hN hQ hBase hPark hClear hOld
    hF hO hOldAway hRoom hWide hActive (fun j => ⟨hPhase j, hActiveCount j⟩) hStart hH hAbs

end ContinuousRectangleTilings
