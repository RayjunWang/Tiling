import Theorems.RectangleTilingsPrescribedSparseChargeBridge
import Theorems.RectangleTilingsVerticalStageTranslation
import Theorems.RectangleTilingsProtectedPortMovie

/-! Close a protected three-dimensional schedule at its prescribed cap. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.SparseRelationRealization

open TypedParticle ParticleBoundaryStages ParticleRestGaps SparseDetours SparseContextTransport

theorem IsSparse.restLayout {M : ℕ+} {C a g Q : ℕ} {base : HalfOpenLatticeBox 2}
    {S : Boundary a} (h : IsSparse M base (relationGap Q a (M : ℕ) g) g S)
    (hSide : C ≤ a) (hGap : 6 * C ≤ g)
    (hWide : ∀ j, (chargeBridgeWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) :
    RestLayout C base S := by
  have hw (j : Fin 2) : (relationWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hWide j)
  have hBase := relationWidth_baseThick M Q a g C hSide base hw
  have hg₁ := (relationGap_spec Q a (M : ℕ) g).1
  have hs := DenseContextMovies.stationary_of_margins S base hSide (by omega) (by omega)
    hBase h.margin h.separated
  exact ⟨hs.baseThick, hs.nested, hs.lowerGap, hs.upperGap, hs.separated⟩

/-- Once the physical lower schedule and top cap expose sparse
endpoints, exact zero residual charge supplies their complete positive
bridge. The fixed cap level stays unchanged. -/
theorem exists_fill_of_phaseMatched_sparse_port_endpoints {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∃ C : ℕ, 0 < C ∧ D ≤ C ∧ ∀ N : ℕ, ∃ L Q : ℕ, ∀ (a g : ℕ) (_ha : 0 < a)
        (base : HalfOpenLatticeBox 2) (physical parked target capIn : Boundary a)
        (start : ℤ) (H offset before capHeight : ℕ) (lowerHoles topHoles : Finset (Site 3)),
      D ≤ (M : ℕ) → C ≤ a → Nat.ModEq (M : ℕ) a 1 → 6 * C ≤ g →
      parked.anchors.card ≤ N → target.anchors.card ≤ N →
      IsSparse M base (relationGap Q a (M : ℕ) g) g parked →
      IsSparse M base (relationGap Q a (M : ℕ) g) g target →
      (∀ j, (chargeBridgeWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) →
      start ≡ 0 [ZMOD ((M : ℕ) : ℤ)] →
      (M : ℕ) ∣ H → (M : ℕ) ∣ offset → (M : ℕ) ∣ before →
      H + (4 * (M : ℕ) + L * (88 * (M : ℕ) ^ 3 + 4 * (M : ℕ)) + 40 * Q * (M : ℕ)) ≤ before →
      PhaseMatched (M : ℕ) physical parked → PhaseMatched (M : ℕ) target capIn →
      PositiveBoundaryStage P base.finsetCells (Boundary.empty a) (physical.shiftHeight offset)
        lowerHoles start H →
      PositiveBoundaryStage P base.finsetCells capIn (Boundary.empty a) topHoles
        (start + (before : ℤ)) capHeight →
      Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (capIn.inventory M)) =
        finiteRegionCharge P (tailPrismCells start (before + capHeight) base.finsetCells) -
          finiteRegionCharge P topHoles →
      finiteRegionCharge P (tailPrismCells start (before + capHeight) base.finsetCells \
        (lowerHoles ∪ topHoles)) = 0 →
      FiniteRegionTiling P (tailPrismCells start (before + capHeight) base.finsetCells \
        (lowerHoles ∪ topHoles)) := by
  obtain ⟨D, hD, hBridge⟩ := exists_prescribed_sparseChargeBridge_uniform_motion_threshold hP
  obtain ⟨Cf, _, hFinish⟩ := exists_finish_protectedPortMovie_uniform_threshold hP
  refine ⟨D, hD, fun M hM => ?_⟩
  obtain ⟨Cb, hCb, hdC, hBridge⟩ := hBridge M hM
  let C := max Cb Cf
  have hbc : Cb ≤ C := le_max_left _ _
  have hfc : Cf ≤ C := le_max_right _ _
  refine ⟨C, hCb.trans_le hbc, hdC.trans hbc, fun N => ?_⟩
  obtain ⟨L, Q, hBridge⟩ := hBridge N
  refine ⟨L, Q, ?_⟩
  intro a g ha base physical parked target capIn start H offset before capHeight lowerHoles topHoles
    hDM hCa hSize hg hCount₁ hCount₂ hSparse₁ hSparse₂ hWide hStart hH hOffset hBefore
    hRoom hPhysical hPhase hLower hCap hCapCharge hZero
  have hRest := hSparse₁.restLayout (hfc.trans hCa) ((Nat.mul_le_mul_left _ hfc).trans hg) hWide
  have hRestPhysical : RestLayout Cf base physical := by
    refine ⟨hRest.baseThick, ?_, ?_, ?_, ?_⟩
    · rw [hPhysical.1]; exact hRest.nested
    · rw [hPhysical.1]; exact hRest.lowerGap
    · rw [hPhysical.1]; exact hRest.upperGap
    · rw [hPhysical.1]; exact hRest.separated
  have hBase (j : Fin 2) : base.lower j ≤ base.upper j :=
    sub_nonneg.mp ((Int.natCast_nonneg _).trans (hRest.baseThick j))
  have hLowerCharge := protectedOpenStage_inventory_charge hP M hM base hBase hSize
    (physical.shiftHeight offset) lowerHoles start hStart hH hLower
  have hHH : H ≤ before := by omega
  have he := protectedPortMovie_charge_demand hLower hCap hHH hLowerCharge hCapCharge hZero
  rw [physical.inventory_shiftHeight_periodic M hOffset, hPhysical.inventory_eq M] at he
  have hEq : Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (parked.inventory M)) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (target.inventory M)) := by
    rw [hPhase.inventory_eq M]
    exact he
  obtain ⟨K, U, hU, hUT, _, hK, _, hKb⟩ := hBridge a g ha base parked target hDM
    (hbc.trans hCa) hSize ((Nat.mul_le_mul_left _ hbc).trans hg) hCount₁ hCount₂ hSparse₁ hSparse₂
    hEq hWide (start + (H : ℤ))
  let G := before - (H + K)
  have hG : (M : ℕ) ∣ G := Nat.dvd_sub hBefore (dvd_add hH hK)
  have hTotal : H + G + K = before := by dsimp [G]; omega
  have hStartG : start + (H : ℤ) + (G : ℤ) = start + ((H + G : ℕ) : ℤ) := by push_cast; ring
  have hU' : PositiveBoundaryStage P base.finsetCells parked U ∅
      (start + ((H + G : ℕ) : ℤ)) K := by
    simpa only [Finset.image_empty, hStartG] using hU.rebase (G : ℤ)
  have hCap' : PositiveBoundaryStage P base.finsetCells capIn (Boundary.empty a) topHoles
      (start + ((H + G + K : ℕ) : ℤ)) capHeight := by simpa only [hTotal] using hCap
  have hf := hFinish M hM base a start H offset G K capHeight physical parked U capIn lowerHoles topHoles
    (hfc.trans hCa) hRestPhysical hH hOffset hG hK hPhysical
    (hUT.trans hPhase) hLower hU' hCap'
  simpa only [hTotal] using hf

/-- Once the physical lower schedule and top cap expose sparse
endpoints, exact zero residual charge supplies their complete positive
bridge. The fixed cap level stays unchanged. -/
theorem exists_fill_of_prepared_sparse_port_endpoints {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (N : ℕ),
      ∃ C L Q : ℕ, 0 < C ∧ D ≤ C ∧ ∀ (a g : ℕ) (_ha : 0 < a)
        (base : HalfOpenLatticeBox 2) (parked target capIn : Boundary a)
        (start : ℤ) (H offset before capHeight : ℕ) (lowerHoles topHoles : Finset (Site 3)),
      D ≤ (M : ℕ) → C ≤ a → Nat.ModEq (M : ℕ) a 1 → 6 * C ≤ g →
      parked.anchors.card ≤ N → target.anchors.card ≤ N →
      IsSparse M base (relationGap Q a (M : ℕ) g) g parked →
      IsSparse M base (relationGap Q a (M : ℕ) g) g target →
      (∀ j, (chargeBridgeWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) →
      start ≡ 0 [ZMOD ((M : ℕ) : ℤ)] →
      (M : ℕ) ∣ H → (M : ℕ) ∣ offset → (M : ℕ) ∣ before →
      H + (4 * (M : ℕ) + L * (88 * (M : ℕ) ^ 3 + 4 * (M : ℕ)) + 40 * Q * (M : ℕ)) ≤ before →
      PhaseMatched (M : ℕ) target capIn →
      PositiveBoundaryStage P base.finsetCells (Boundary.empty a) (parked.shiftHeight offset)
        lowerHoles start H →
      PositiveBoundaryStage P base.finsetCells capIn (Boundary.empty a) topHoles
        (start + (before : ℤ)) capHeight →
      Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (capIn.inventory M)) =
        finiteRegionCharge P (tailPrismCells start (before + capHeight) base.finsetCells) -
          finiteRegionCharge P topHoles →
      finiteRegionCharge P (tailPrismCells start (before + capHeight) base.finsetCells \
        (lowerHoles ∪ topHoles)) = 0 →
      FiniteRegionTiling P (tailPrismCells start (before + capHeight) base.finsetCells \
        (lowerHoles ∪ topHoles)) := by
  obtain ⟨D, hD, all⟩ := exists_fill_of_phaseMatched_sparse_port_endpoints hP
  refine ⟨D, hD, fun M hM N => ?_⟩
  obtain ⟨C, hC, hDC, fill⟩ := all M hM
  obtain ⟨L, Q, fill⟩ := fill N
  refine ⟨C, L, Q, hC, hDC, ?_⟩
  intro a g ha base parked target capIn start H offset before capHeight lowerHoles topHoles
    hDM hCa hSize hg hs ht hSparse hTarget hWide hStart hH ho hBefore hTime hPhase hLower hCap hCharge hZero
  exact fill a g ha base parked parked target capIn start H offset before capHeight lowerHoles topHoles
    hDM hCa hSize hg hs ht hSparse hTarget hWide hStart hH ho hBefore hTime
    ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩ hPhase hLower hCap hCharge hZero

end ContinuousRectangleTilings.SparseRelationRealization
