import Theorems.RectangleTilingsCapWithFixedParkingBank
import Theorems.RectangleTilingsGuardedSharedBankCap
import Theorems.RectangleTilingsActualMovieBank
import Theorems.RectangleTilingsForeignPaddingSeparation
import Theorems.RectangleTilingsNativeForeignClearance

/-! The counted upper cap and the fixed bank use the same three actual compartments. -/

set_option autoImplicit false
set_option maxHeartbeats 15400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem PreselectedTransverseLanes.clearFine_of_clearCompartments
    {τ κ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3} {J : Finset κ}
    {O : κ → HalfOpenLatticeBox 3} {I : Finset τ} {wide side gap margin : ℕ}
    (outerBank : PreselectedTransverseLanes mesh phase A (Finset.univ : Finset Unit) J O wide gap margin)
    (fineBank : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    (hNested : ∀ p : τ × Fin 3, (fineBank.box p).IsNestedIn (outerBank.box ((), p.2)))
    {Q : HalfOpenLatticeBox 3} {space : ℤ}
    (hClear : ∀ j, Q.SeparatedBy (outerBank.box ((), j)) space) (p : τ × Fin 3) :
    Q.SeparatedBy (fineBank.box p) space :=
  ((hClear p.2).symm.mono_endpoints (fun j => ⟨(hNested p j).1, (hNested p j).2.2⟩)).symm

namespace ScheduledMovieRealization.UpperCapLookahead

theorem actualMacroBank_guards
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
    {X : UpperCapCollars W pad coarse capWidth radius space} {T : UpperCapRecodingWindow S}
    {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
    (Y : UpperCapLookahead X T regularGuard lookWidth lookReach)
    (machine : HalfOpenLatticeBox 3) {mesh : ℕ+} {phase : Site 3} {bankSide bankGap bankMargin : ℕ}
    (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) (Finset.univ : Finset Unit)
      (bankObstacleKeys I) (W.bankObstacle machine) bankSide bankGap bankMargin)
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hBudget : 6 * coarse + 1 + max (capWidth + 4 * coarse + W.expansion) lookReach ≤ bankGap) :
    (∀ j, machine.SeparatedBy (L.box ((), j)) (6 * (coarse : ℤ) + 1)) ∧
    (∀ p ∈ Y.owners, ∀ j, (Y.chart.outer p).SeparatedBy (L.box ((), j)) (6 * (coarse : ℤ) + 1)) := by
  let grow := max (capWidth + 4 * coarse + W.expansion) lookReach
  have hG : 6 * (coarse : ℤ) + 1 + (grow : ℤ) ≤ bankGap := by exact_mod_cast hBudget
  have hBasic : 6 * (coarse : ℤ) + 1 ≤ bankGap := (le_add_of_nonneg_right (Int.natCast_nonneg grow)).trans hG
  have hUnit : (Sum.inr () : ι ⊕ Unit) ∈ bankObstacleKeys I :=
    Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self ())
  refine ⟨fun j => (L.clears_obstacles ((), j) (Finset.mem_univ ()) (Sum.inr ()) hUnit).symm.lower_gap hBasic, ?_⟩
  intro p hp j
  have hOld (q : ι) (hq : q ∈ I) : (projectedLatticeBox (B q) movie).SeparatedBy (L.box ((), j)) (bankGap : ℤ) := by
    have hc := (L.clears_obstacles ((), j) (Finset.mem_univ ()) (Sum.inl q) (Finset.inl_mem_disjSum.mpr hq)).symm
    have hq' := W.original_nested_physicalBox q (fun i => (hNest q hq i).2.1)
    exact hc.mono_endpoints (fun i => ⟨(hq' (movie.succAbove i)).1, (hq' (movie.succAbove i)).2.2⟩)
  have inherit (q : ι) (hq : q ∈ I) (hGrow : ∀ i,
      (projectedLatticeBox (B q) movie).lower i - (Y.chart.outer p).lower i ≤ (grow : ℤ) ∧
      (Y.chart.outer p).upper i - (projectedLatticeBox (B q) movie).upper i ≤ (grow : ℤ)) :
      (Y.chart.outer p).SeparatedBy (L.box ((), j)) (6 * (coarse : ℤ) + 1) :=
    HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (F := L.box ((), j)) (budgetC := 0)
      (by simpa only [add_zero] using (hOld q hq).lower_gap hG) hGrow (fun i => by simp)
  cases p with
  | inl p =>
    have hp' : p ∈ W.upperCapOwners := Finset.inl_mem_disjSum.mp hp
    have hq := ((mem_physicalCapInventory I A B movie true _).mp (W.upperCapOwners_mem p hp')).1
    apply inherit (Sum.elim id id p) hq
    intro i
    rw [Y.active_outer p]
    have h := X.growth p hp' i
    exact ⟨h.1.trans (Int.ofNat_le.mpr (le_max_left _ _)), h.2.trans (Int.ofNat_le.mpr (le_max_left _ _))⟩
  | inr p =>
    have hp' : p ∈ capLookaheadInventory I A B movie T.crossing true := Finset.inr_mem_disjSum.mp hp
    have hMem : p ∈ physicalMovieBandInventory I B movie T.crossing := by
      unfold capLookaheadInventory at hp'
      exact ((@Finset.mem_sdiff ι (Classical.decEq ι) _ _ _).mp hp').1
    have hq := ((mem_physicalMovieBandInventory I B movie T.crossing p).mp hMem).1
    apply inherit p hq
    intro i
    rw [Y.lookahead_outer p]
    have h := (Y.extent p hp').growth i
    exact ⟨h.1.trans (Int.ofNat_le.mpr (le_max_right _ _)), h.2.trans (Int.ofNat_le.mpr (le_max_right _ _))⟩

end ScheduledMovieRealization.UpperCapLookahead

/-- Three protected macro compartments suffice regardless of how many fine
addresses are later assigned inside them. -/
theorem TwoAxisCondition.exists_guarded_actualUpperCap_withMacroBank_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor : ℕ) :
    ∃ aperture : ℕ, 0 < aperture ∧ floor ≤ aperture ∧
    ∀ pad : ℕ, 0 < pad → ∀ guard : ℤ, 0 ≤ guard →
    ∃ minScale capHeight bankCutoff : ℕ, ∃ radius : ℤ, 0 < minScale ∧ 0 < radius ∧
    ∀ scale ≥ minScale, Nat.ModEq (M : ℕ) scale 1 →
    ∀ capCount : ℕ, ∃ coarse arrayBound portBound : ℕ, 0 < coarse ∧
    ∀ arrayGap : ℕ, ∀ space : ℤ, 0 ≤ space → ∃ roomFloor : ℕ,
    ∀ {ι κ ζ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (T : UpperCapRecodingWindow S)
      {capWidth : ℕ} (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
      (Y : ScheduledMovieRealization.UpperCapLookahead X T regularGuard lookWidth lookReach)
      {mesh : ℕ+} {phase : Site 3} {O₀ : ζ → HalfOpenLatticeBox 3} {J₀ : Finset ζ}
      {bankSide bankGap bankMargin : ℕ}
      (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) (Finset.univ : Finset Unit)
        J₀ O₀ bankSide bankGap bankMargin)
      (events side width depth margin outerMargin reserveGap : ℕ)
      (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obstacle side width depth margin outerMargin reserveGap),
    let base := projectedLatticeBox A movie
    let tag := upperCapEndpointTag M events top
    let n := Fintype.card (MovieEndpointTag M events)
    let e := (Fintype.equivFin (MovieEndpointTag M events)).symm
    let row := movieEndpointRow ∘ e
    let col := movieEndpointColumn ∘ e
    2 * I.card + 3 ≤ capCount → 0 < side → roomFloor ≤ side → capHeight ≤ top →
    max bankCutoff (max pad coarse) ≤ bankSide → 2 * space ≤ (bankSide : ℤ) →
    (∀ j, (max bankCutoff (max pad coarse) : ℕ) ≤ base.upper j - base.lower j ∧
      2 * space ≤ base.upper j - base.lower j) →
    (M : ℕ) ∣ bankSide → 0 < bankMargin → 4 * coarse ≤ bankMargin → 6 * coarse + 1 ≤ bankGap →
    4 * coarse ≤ outerMargin →
    (∀ j, 4 * (pad : ℤ) + (M : ℤ) ≤ base.upper j - base.lower j) →
    (∀ p ∈ Y.owners, G.machine.SeparatedBy (Y.chart.outer p) (6 * (coarse : ℤ) + 1)) →
    (∀ j : Fin 3, G.machine.SeparatedBy (L.box ((), j)) (6 * (coarse : ℤ) + 1)) →
    (∀ p ∈ Y.owners, ∀ j : Fin 3, (Y.chart.outer p).SeparatedBy (L.box ((), j)) (6 * (coarse : ℤ) + 1)) →
    ∃ Z : ScheduledMovieRealization.UpperCapMachineOutput Y scale aperture arrayBound portBound guard obstacle J
      ((M : ℕ) + 1) ((M : ℕ) + 1) width depth side margin arrayGap reserveGap n row col,
      Z.machine = G.machine ∧ 0 < Z.ports.count ∧
      (∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn (G.room tag)) ∧
      ((Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
        (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (arrayGap : ℤ)) ∧
      (∀ p q, q ∈ Z.array.carriers →
        (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) space) ∧
      (∀ p j, (Z.ports.footprint p).SeparatedBy (L.box ((), j)) 0) := by
  obtain ⟨bankCutoff, extend⟩ := PreselectedTransverseLanes.exists_capWithFixedParkingBank_four hP M hM
  obtain ⟨aperture, hAp, hFloor, build⟩ := hP.exists_guarded_realizedUpperCap_withProtectedBank_four M hM movie floor
  refine ⟨aperture, hAp, hFloor, ?_⟩
  intro pad hPad guard hGuard
  obtain ⟨minScale, capHeight, radius, hMin, hRadius, build⟩ := build pad hPad guard hGuard
  refine ⟨minScale, max capHeight bankCutoff, bankCutoff, radius, hMin, hRadius, ?_⟩
  intro scale hSc hPh capCount
  obtain ⟨coarse, arrayBound, portBound, hCoarse, build⟩ := build scale hSc hPh capCount
  refine ⟨coarse, arrayBound, portBound, hCoarse, ?_⟩
  intro arrayGap space hSpace
  obtain ⟨roomFloor, build⟩ := build arrayGap space hSpace
  refine ⟨roomFloor, ?_⟩
  intro ι κ ζ _ A I B kind bottom top length gap countBound maxWidth expansion a K S W T capWidth X regularGuard lookWidth
    lookReach Y mesh phase O₀ J₀ bankSide bankGap bankMargin L events side width depth margin outerMargin reserveGap J obstacle G
    base tag n e row col hCount hSide hRoom hTop hBankSide hBanksSpace hWidth hPer hMargin hBankWall hBankGap hOuter hSpan
    hMachineOld hMachineBank hBankOld
  let bank := (Finset.univ : Finset Unit).product (Finset.univ : Finset (Fin 3))
  obtain ⟨blank, C, hRead, hOld, hNew, hNewCount, hOldCount, _⟩ := extend Y.chart L
    ((le_max_right _ _).trans hTop) hSpace hBankSide hBanksSpace hWidth hPer hMargin hBankWall hBankGap
    (fun p hp q _ => by obtain ⟨⟨⟩, j⟩ := q; exact hBankOld p hp j)
  have hCount' : 2 * I.card + bank.card ≤ capCount := by
    simpa only [bank, Finset.card_product, Finset.card_univ, Fintype.card_unit, Fintype.card_fin, one_mul] using hCount
  have hBase (j : Fin 3) : (coarse : ℤ) ≤ base.upper j - base.lower j :=
    (Int.ofNat_le.mpr ((le_max_right pad coarse).trans (le_max_right _ _))).trans (hWidth j).1
  have hMachine (p : ((ι ⊕ ι) ⊕ ι) ⊕ (Unit × Fin 3)) (hp : p ∈ Y.owners.disjSum bank) :
      G.machine.SeparatedBy (C.outer p) (6 * (coarse : ℤ) + 1) := by
    rcases p with p | ⟨⟨⟩, j⟩
    · rw [hOld]
      exact hMachineOld p (Finset.inl_mem_disjSum.mp hp)
    · rw [hNew]
      exact hMachineBank j
  obtain ⟨Z, hSame, hPorts, hNest, hPair, hHeld, hBank⟩ := build W T X Y bank blank C
    events side width depth margin outerMargin reserveGap J obstacle G hCount' hSide hRoom ((le_max_left _ _).trans hTop)
    hRead hOld (fun p hp => (hOldCount p).trans hp) (fun q => hNewCount q.val q.property) hOuter hBase hSpan hMachine
  refine ⟨Z, hSame, hPorts, hNest, hPair, hHeld, ?_⟩
  intro p j
  rw [← hNew ((), j)]
  exact hBank p ((), j) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)

end ContinuousRectangleTilings
