import Theorems.RectangleTilingsActualCapProtectedEmitter
import Theorems.RectangleTilingsActualCapStartupScalars
import Theorems.RectangleTilingsActualGuardedCapBank
import Theorems.RectangleTilingsSharedUpperCapObstacleBudget

/-! Compile the actual cap in the common endpoint grid. Both cap branches
protect the fixed bank, and the attached branch protects the actual event's
inward compartments. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S}

theorem emitWithActualEndpointGrid (E : ActualCapStartupScalars M) (U : ActualCapLateScalars M)
    {coarse capWidth : ℕ}
    {X : UpperCapCollars W E.capPad coarse capWidth E.radius (U.space : ℤ)} {T : UpperCapRecodingWindow S}
    {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
    (Y : UpperCapLookahead X T regularGuard lookWidth lookReach)
    {events side width depth margin outerMargin reserveGap : ℕ}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obstacle side width depth margin outerMargin reserveGap)
    (attached : Option (Fin events))
    {mesh : ℕ+} {phase : Site 3} {bankSide bankGap bankMargin : ℕ}
    (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) (Finset.univ : Finset Unit)
      (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
    {scale capCount arrayBound portBound far roomFloor : ℕ}
    (emit : ActualCapEmitterFarCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
      scale capCount coarse arrayBound portBound U.arrayGap (U.space : ℤ) far roomFloor)
    (standalone : ActualCapStandaloneChartCompiler P M E.standaloneTop)
    (attach : ActualCapAttachedChartCompiler P M E.attachedTop)
    {minimum bound clearance : ℕ}
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hOriginal : ∀ p ∈ I, ∃ q ∈ J, obstacle q = projectedLatticeBox (B p) movie) :
    let base := projectedLatticeBox A movie
    let tag := upperCapEndpointTag M events top
    let n := Fintype.card (MovieEndpointTag M events)
    let e := (Fintype.equivFin (MovieEndpointTag M events)).symm
    let row := movieEndpointRow ∘ e
    let col := movieEndpointColumn ∘ e
    let cutoff := max (max E.standaloneTop E.attachedTop) (max E.capPad coarse)
    let grow := max (capWidth + 4 * coarse + W.expansion) lookReach
    2 * I.card + (3 + (M : ℕ)) ≤ capCount → E.topFloor ≤ top → 0 < coarse →
    0 < side → roomFloor ≤ side → cutoff ≤ side → (M : ℕ) ∣ side →
    U.eventMargin coarse ≤ margin → U.space ≤ U.eventPadding → (M : ℕ) ∣ U.eventPadding →
    4 * coarse ≤ outerMargin → far ≤ outerMargin →
    cutoff ≤ bankSide → 2 * U.space ≤ bankSide → (M : ℕ) ∣ bankSide →
    0 < bankMargin → 4 * coarse ≤ bankMargin →
    6 * coarse + 1 + grow ≤ bankGap → 6 * coarse + 1 + grow ≤ reserveGap →
    (∀ j, (cutoff : ℤ) ≤ base.upper j - base.lower j ∧ 2 * (U.space : ℤ) ≤ base.upper j - base.lower j) →
    (∀ j, 2 * (far : ℤ) + 2 * ((max E.capPad far : ℕ) : ℤ) + (M : ℤ) ≤ base.upper j - base.lower j) →
    (∀ j, 2 * (far : ℤ) + (bound : ℤ) + 2 * ((capWidth + 4 * coarse + W.expansion : ℕ) : ℤ) ≤
      base.upper j - base.lower j) →
    ∃ Z : UpperCapMachineOutput Y scale E.aperture arrayBound portBound (E.capGuard : ℤ) obstacle J
      ((M : ℕ) + 1) ((M : ℕ) + 1) width depth side margin U.arrayGap reserveGap n row col,
      Z.machine = G.machine ∧ 0 < Z.ports.count ∧
      (∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn (G.room tag)) ∧
      ((Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
        (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale)
          (U.arrayGap : ℤ)) ∧
      (∀ p q, q ∈ Z.array.carriers → (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale)
        (U.space : ℤ)) ∧
      (∀ p j, (Z.ports.footprint p).SeparatedBy (L.box ((), j)) 0) ∧
      (∀ p event, attached = some event → ∀ residue,
        (Z.ports.footprint p).SeparatedBy (G.eventRoomEnvelope event true U.eventPadding residue) 0) ∧
      (∀ p, let c := Z.ports.orientedParkingClip p
        (far : ℤ) ≤ c.footprint.lower c.normal - base.lower c.normal ∨
        (far : ℤ) ≤ base.upper c.normal - c.footprint.upper c.normal) := by
  intro base tag n e row col cutoff grow hCount hTop hCoarse hSide hRoom hCutSide hSideM hEventMargin hPadding hPaddingM
    hOuter hFar hCutBank hBankSpace hBankM hBankMargin hBankWall hBankGap hReserveGap hBase hSpan hNative
  obtain ⟨hEmitterTop, _, _, hAttachedTop, hStandaloneTop⟩ := E.topFloor_bounds
  obtain ⟨hMachineBank, hNativeBank⟩ := Y.actualMacroBank_guards G.machine L hNest hBankGap
  have hMachineNative := Y.sharedMachine_avoids_actual_outer G hOriginal hReserveGap
  have hBankGap' : 6 * coarse + 1 ≤ bankGap := by omega
  have hCoarseBase (j : Fin 3) : (coarse : ℤ) ≤ base.upper j - base.lower j :=
    (Int.ofNat_le.mpr ((le_max_right E.capPad coarse).trans (le_max_right _ _))).trans (hBase j).1
  have hZero : (0 : ℤ) ≤ U.space := Int.natCast_nonneg _
  have hNativeBank' (p : (ι ⊕ ι) ⊕ ι) (hp : p ∈ Y.owners) (j : Unit × Fin 3) :
      (Y.chart.outer p).SeparatedBy (L.box j) (6 * (coarse : ℤ) + 1) := by
    obtain ⟨⟨⟩, j⟩ := j
    exact hNativeBank p hp j
  have hMachineBank' (j : Unit × Fin 3) : G.machine.SeparatedBy (L.box j) (6 * (coarse : ℤ) + 1) := by
    obtain ⟨⟨⟩, j⟩ := j
    exact hMachineBank j
  cases attached with
  | none =>
    let bank := (Finset.univ : Finset Unit).product (Finset.univ : Finset (Fin 3))
    have hCut : max E.standaloneTop (max E.capPad coarse) ≤ cutoff :=
      max_le_max (le_max_left _ _) le_rfl
    obtain ⟨blank, C, hRead, hOld, hNew, hBlank, hOldCount, _⟩ := standalone Y.chart L
      (hStandaloneTop.trans hTop) hZero (hCut.trans hCutBank) (by exact_mod_cast hBankSpace)
      (fun j => ⟨(Int.ofNat_le.mpr hCut).trans (hBase j).1, (hBase j).2⟩) hBankM hBankMargin hBankWall hBankGap'
      (fun p hp j _ => hNativeBank' p hp j)
    have hCount' : 2 * I.card + bank.card ≤ capCount := by
      have hc : bank = Finset.univ := by
        ext p
        exact ⟨fun _ => Finset.mem_univ p, fun _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      rw [hc, Finset.card_univ]
      have hCard : Fintype.card (Unit × Fin 3) = 3 := by simp
      rw [hCard]
      omega
    have hRoomClear (q : ((ι ⊕ ι) ⊕ ι) ⊕ (Unit × Fin 3)) (hq : q ∈ Y.owners.disjSum bank) :
        (G.room tag).SeparatedBy (C.outer q) (6 * (coarse : ℤ) + 1) := by
      apply HalfOpenLatticeBox.SeparatedBy.subbox_left _ (G.roomNested tag)
      rcases q with q | q
      · rw [hOld]
        exact hMachineNative q (Finset.inl_mem_disjSum.mp hq)
      · rw [hNew]
        exact hMachineBank' q
    obtain ⟨Z, hSame, hPorts, hHeldNest, hHeldPair, hSrcHeld, hSrcBank, hSrcFar⟩ :=
      emit.emitActualProtected W T X Y bank blank C G hGeom hCount' hSide hRoom (hEmitterTop.trans hTop)
        hRead hOld hOldCount (fun q => hBlank q.val q.property) hOuter hFar hCoarseBase hSpan hNative hRoomClear
    refine ⟨Z, hSame, hPorts, hHeldNest, hHeldPair, hSrcHeld, ?_, ?_, hSrcFar⟩
    · intro p j
      rw [← hNew ((), j)]
      exact hSrcBank p ((), j) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    · intro _ _ h
      cases h
  | some event =>
    let added := (Finset.univ : Finset (Unit × Fin 3)).disjSum (Finset.univ : Finset (Fin (M : ℕ)))
    have hCut : max E.attachedTop (max E.capPad coarse) ≤ cutoff :=
      max_le_max (le_max_right _ _) le_rfl
    have hEventSpace : 2 * (U.space : ℤ) ≤ ((side + 2 * U.eventPadding : ℕ) : ℤ) := by
      exact_mod_cast (show 2 * U.space ≤ side + 2 * U.eventPadding by omega)
    obtain ⟨blank, C, hAdd, hRead, hOld, hNew, hBlank, hOldCount, hRoomClear⟩ :=
      attach Y.chart L G event true U.eventPadding tag (hAttachedTop.trans hTop) hZero hCoarse hEventMargin hOuter
        (by have h := hCut.trans hCutSide; omega) hEventSpace hSideM hPaddingM (hCut.trans hCutBank)
        (by exact_mod_cast hBankSpace) hBankM (fun j => ⟨(Int.ofNat_le.mpr hCut).trans (hBase j).1, (hBase j).2⟩)
        hBankMargin hBankWall hBankGap' hMachineNative hMachineBank' hNativeBank' (by simp [tag, upperCapEndpointTag])
    have hCount' : 2 * I.card + added.card ≤ capCount := hAdd.symm ▸ hCount
    obtain ⟨Z, hSame, hPorts, hHeldNest, hHeldPair, hSrcHeld, hSrcBank, hSrcFar⟩ :=
      emit.emitActualProtected W T X Y added blank C G hGeom hCount' hSide hRoom (hEmitterTop.trans hTop)
        hRead hOld hOldCount hBlank hOuter hFar hCoarseBase hSpan hNative hRoomClear
    refine ⟨Z, hSame, hPorts, hHeldNest, hHeldPair, hSrcHeld, ?_, ?_, hSrcFar⟩
    · intro p j
      have h := hSrcBank p (.inl ((), j)) (Finset.inl_mem_disjSum.mpr (Finset.mem_univ _))
      rw [hNew] at h
      exact h
    · intro p event' heq residue
      have h := hSrcBank p (.inr residue) (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))
      cases heq
      rw [hNew] at h
      exact h

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead
