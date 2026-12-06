import Theorems.RectangleTilingsCausalOutsideCollectorCatalogue
import Theorems.RectangleTilingsBackwardUnaryParkingCollectorSlots
import Theorems.RectangleTilingsBoundaryReflection

/-! Retime completed outside and cap channels directly to their selected
collector cells while preserving their original emitted clips. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical

theorem outsideFamilyCollectorSlots_of_positive
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {transverse : ℕ}
    (tile : ∀ X : StraightMovieBridge M movie,
      (∀ j ≠ X.outgoing.normal, (transverse : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) →
        FiniteRegionTiling P X.cells) :
    ∀ {α : Type} (old : α → StraightMovieBridge M movie) (edge : ℤ)
      (hEdge : ∀ p, (old p).arrival = edge)
      {left right : ℤ} (C : LiteralMovieChronology left right M) (forward : Bool),
    C.count = 3 * (M : ℕ) →
    edge ≤ (if forward then left else -right) →
    edge ≡ (if forward then left else -right) [ZMOD (M : ℤ)] →
    (∀ p j, j ≠ (old p).outgoing.normal →
      (transverse : ℤ) ≤ (old p).outgoing.footprint.upper j - (old p).outgoing.footprint.lower j) →
    (∀ p k, k < C.count → (old p).arrivalWidth ≤ (C.cell k).width) →
    ∃ Y : α → StraightMovieBridge M movie,
      (∀ p, (Y p).outgoing = (old p).outgoing ∧ (Y p).arrivalWidth = (old p).arrivalWidth ∧
        edge ≤ (Y p).arrival ∧ FiniteRegionTiling P (Y p).cells ∧
        ((Y p).cells.filter fun u => u movie < edge) = ((old p).cells.filter fun u => u movie < edge)) ∧
      (if forward then
        ∀ p, (Y p).arrival = (C.cell (actualCollectorReceive Y p)).lower ∧
          (Y p).arrivalWidth ≤ (C.cell (actualCollectorReceive Y p)).width
      else
        let R (p : α) := (Y p).reflect 0
        ∀ p, (R p).cut = (C.cell (actualCollectorEmit R p)).upper ∧
          (R p).outgoing.width ≤ (C.cell (actualCollectorEmit R p)).width) := by
  intro α old edge hEdge left right C forward hCount hBefore hPhase hWide hWidth
  let index (p : α) := (collectorPhaseIndex M (old p).outgoing.phaseGroup).val
  let slot (p : α) := if forward then (C.cell (index p)).lower else -(C.cell (index p)).upper
  have hIndex (p : α) : index p < C.count := hCount.symm ▸ (collectorPhaseIndex M _).isLt
  have hTime (p : α) : edge ≤ slot p := by
    have h := C.cell_bounds (hIndex p)
    cases forward
    · simp only [Bool.false_eq_true, if_false, slot] at hBefore ⊢
      omega
    · exact hBefore.trans h.1
  have hSlot (p : α) : edge ≡ slot p [ZMOD (M : ℤ)] := by
    have hUpper := C.phase (index p + 1) (Nat.succ_le_of_lt (hIndex p))
    have hEnd := C.phase C.count le_rfl
    rw [← C.cell_upper (hIndex p)] at hUpper
    rw [C.final] at hEnd
    have hLower := C.phase (index p) (hIndex p).le
    rw [← C.cell_lower (hIndex p)] at hLower
    cases forward
    · exact hPhase.trans (hEnd.trans hUpper.symm).neg
    · exact hPhase.trans hLower.symm
  let Y (p : α) := (old p).withLaterArrival (slot p) ((hEdge p).symm ▸ hTime p) ((hEdge p).symm ▸ hSlot p)
  refine ⟨Y, fun p => ⟨rfl, rfl, hTime p, tile _ (hWide p), ?_⟩, ?_⟩
  · exact (old p).withLaterArrival_before _ _ _ _ (hEdge p).symm.le
  · cases forward
    · intro p
      change 0 - ((Y p).arrival + ((Y p).arrivalWidth : ℤ)) + ((Y p).arrivalWidth : ℤ) =
        (C.cell (index p)).upper ∧ (old p).arrivalWidth ≤ (C.cell (index p)).width
      refine ⟨?_, hWidth p _ (hIndex p)⟩
      change 0 - (-(C.cell (index p)).upper + ((Y p).arrivalWidth : ℤ)) + ((Y p).arrivalWidth : ℤ) = _
      omega
    · exact fun p => ⟨rfl, hWidth p _ (hIndex p)⟩

theorem exists_uniform_outsideFamilyCollectorSlots_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧
    ∀ {α : Type} (old : α → StraightMovieBridge M movie) (edge : ℤ)
      (hEdge : ∀ p, (old p).arrival = edge)
      {left right : ℤ} (C : LiteralMovieChronology left right M) (forward : Bool),
    C.count = 3 * (M : ℕ) →
    edge ≤ (if forward then left else -right) →
    edge ≡ (if forward then left else -right) [ZMOD (M : ℤ)] →
    (∀ p j, j ≠ (old p).outgoing.normal →
      (transverse : ℤ) ≤ (old p).outgoing.footprint.upper j - (old p).outgoing.footprint.lower j) →
    (∀ p k, k < C.count → (old p).arrivalWidth ≤ (C.cell k).width) →
    ∃ Y : α → StraightMovieBridge M movie,
      (∀ p, (Y p).outgoing = (old p).outgoing ∧ (Y p).arrivalWidth = (old p).arrivalWidth ∧
        edge ≤ (Y p).arrival ∧ FiniteRegionTiling P (Y p).cells ∧
        ((Y p).cells.filter fun u => u movie < edge) = ((old p).cells.filter fun u => u movie < edge)) ∧
      (if forward then
        ∀ p, (Y p).arrival = (C.cell (actualCollectorReceive Y p)).lower ∧
          (Y p).arrivalWidth ≤ (C.cell (actualCollectorReceive Y p)).width
      else
        let R (p : α) := (Y p).reflect 0
        ∀ p, (R p).cut = (C.cell (actualCollectorEmit R p)).upper ∧
          (R p).outgoing.width ≤ (C.cell (actualCollectorEmit R p)).width) := by
  obtain ⟨minimum, hMin, tile⟩ := exists_uniform_positive hP movie
  exact ⟨minimum, hMin, outsideFamilyCollectorSlots_of_positive (tile M hM)⟩

end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
  {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
  {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
  {side gap margin ports : ℕ} {P : Finset (Box 4)}
  {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
  {address : Fin C.count × Fin ports ↪ τ}
  {D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k}
  (F : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))

include F in
theorem FixedBankCertificate.collector_channels
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (hPositive : ∀ p, FiniteRegionTiling P (Y p).cells) :
    (∀ p : Key D, FiniteRegionTiling P ((originalAt D p).cells ∪ (Y p).cells)) ∧
    Pairwise fun p q : Key D =>
      Disjoint ((originalAt D p).cells ∪ (Y p).cells) ((originalAt D q).cells ∪ (Y q).cells) := by
  let key := FixedBankCertificate.familyKey F
  have hBetween (p q : Key D) : Disjoint (originalAt D p).cells (Y q).cells := by
    apply StraightMovieBridge.disjoint_of_lane_disjoint
    rw [hOut q]
    exact ((F p.1).original_avoids_bank p.2 (key q) ((F q.1).key_mem q.2)
      (parkedAt D q).outgoing.normal).symm.mono_right
      ((F q.1).parked_in_bank q.2).finsetCells_subset
  constructor
  · intro p
    exact ((F p.1).original_positive p.2).union (hPositive p) (hBetween p p)
  · intro p q hne
    obtain ⟨_, hOriginal⟩ := FixedBankCertificate.full_channel_geometry F
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨(hOriginal hne).mono Finset.subset_union_left Finset.subset_union_left, hBetween p q⟩,
      (hBetween q p).symm, ?_⟩
    apply StraightMovieBridge.disjoint_of_lane_disjoint
    rw [hOut p, hOut q]
    exact (L.source_boxes_separated ((F p.1).key_mem p.2) ((F q.1).key_mem q.2)
      (fun he => hne (key.injective (congrArg Prod.fst he)))
      ((F p.1).parked_in_bank p.2) ((F q.1).parked_in_bank q.2)).disjoint_finsetCells (Int.natCast_nonneg _)

include F in
theorem FixedBankCertificate.collector_channel_charge
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (p : Key D) :
    finiteRegionCharge P (originalAt D p).outgoing.movieCells + finiteRegionCharge P (Y p).incoming.movieCells = 0 := by
  have h := (Y p).endpoint_charges_zero hP hM
  rw [hOut p] at h
  exact ((F p.1).true_charge p.2) ▸ h

include F in
theorem FixedBankCertificate.collector_outside_clip_charge
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (hPositive : ∀ p, FiniteRegionTiling P (Y p).cells) (hArrival : ∀ p, finish ≤ (Y p).arrival)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (lo : ℤ) (height : ℕ) (hLo : lo ≤ start) (hClock : lo + (height : ℤ) = finish) :
    finiteRegionCharge P ((Finset.univ.biUnion fun p : Key D => (originalAt D p).cells ∪ (Y p).cells) ∩
      extrudedRegion movie lo height A.finsetCells) =
      ∑ p : Key D, finiteRegionCharge P (originalAt D p).outgoing.movieCells := by
  obtain ⟨_, hPair⟩ := FixedBankCertificate.collector_channels F Y hOut hPositive
  apply StraightMovieBridge.family_outside_clip_charge hP hM Finset.univ (originalAt D) Y
    (fun p => (originalAt D p).outgoing.movieCells) A.finsetCells lo height finish hClock
  · intro p _
    obtain ⟨hLeft, hRight⟩ := C.cell_bounds p.1.isLt
    exact ⟨(hLo.trans hLeft).trans ((D p.1).original_start p.2), ((D p.1).original_end p.2).trans hRight⟩
  · intro p _
    obtain ⟨hLeft, hRight⟩ := C.cell_bounds p.1.isLt
    have hCut : (Y p).cut = (parkedAt D p).cut := by simp only [StraightMovieBridge.cut, hOut p]
    refine ⟨?_, hCut.symm ▸ ((D p.1).parked_cut p.2).trans hRight, hArrival p, hCut.symm ▸ (F p.1).parked_phase p.2⟩
    rw [hOut p]
    exact (hLo.trans hLeft).trans ((D p.1).parked_start p.2)
  · intro p _
    rw [hOut p]
    exact ⟨(F p.1).original_inside p.2, (D p.1).parked_inside p.2⟩
  · exact fun _ _ _ _ hn => hPair hn
  · intro p _
    apply StraightMovieBridge.disjoint_of_lane_disjoint
    rw [hOut p]
    exact ((F p.1).original_avoids_bank p.2 (FixedBankCertificate.familyKey F p) ((F p.1).key_mem p.2)
      (parkedAt D p).outgoing.normal).symm.mono_right ((F p.1).parked_in_bank p.2).finsetCells_subset
  · exact fun p _ => (F p.1).original_positive p.2
  · intro p _
    rw [hOut p]
    exact (F p.1).true_charge p.2

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch
