import Theorems.RectangleTilingsActualAttachedStableParking
import Theorems.RectangleTilingsActualPreparedStandaloneCap
import Theorems.RectangleTilingsActualAttachedCapClearance
import Theorems.RectangleTilingsUpperCapRecodingInventory
import Theorems.RectangleTilingsPreparedRightChronologyAddress

/-! The first right event and the cap use the same actual recoding bay but
distinct literal source faces and distinct stable bank addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 22500
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests}
  {K B0 : ℕ} {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

abbrev AttachedNative {T : UpperCapRecodingWindow S} (_ : L.Prepared W phase clearance size) :=
  ScheduledWaitingInventory P A I B movie U.early.minimum B0 clearance kind T.window.lower S.recodingHeight

include V in
private theorem recoding_eq :
    S.recodingHeight = max 1 ((L.D.sizing R K).portsPerCell U.early K) * U.early.slot := by
  rw [V.recoding, RealizedMovieSizing.collar, ← L.machine.scheduleSources]

include V in
theorem recoding_pos : 0 < S.recodingHeight := by
  rw [recoding_eq V]
  exact Nat.mul_pos (Nat.zero_lt_one.trans_le (le_max_left _ _)) U.early.slot_pos

theorem exists_attachedNative (T : UpperCapRecodingWindow S) : Nonempty (V.AttachedNative (T := T)) :=
  T.exists_stationaryInventory (V.recoding_pos) U.early.minimum B0 clearance V.geom V.separated V.charge

variable {T : UpperCapRecodingWindow S} {event : Fin (ActualOutsideMovieScalars.eventSlots K)}
  (E : V.CapEmission T (some event))
  {eventWidth eventBound : ℕ} {eventCells : Finset (Site 4)}
  (ordinary : LiteralMoviePorts M movie T.window.upper eventWidth eventBound false eventCells)

abbrev AttachedKey := E.Key ⊕ Fin ordinary.count
abbrev AttachedKeys := backwardCapEventKeys E.output.ports ordinary
abbrev attachedSource := backwardCapEventSource E.output.ports ordinary

def attachedKey (hBound : eventBound ≤ backwardPorts (L := L)) :
    AttachedKey V E ordinary ↪ L.BankKey where
  toFun := Sum.elim E.bankKey (fun p => .inr (.inl (event, p.castLE (ordinary.count_le.trans hBound))))
  inj' := by
    intro p q h
    rcases p with p | p <;> rcases q with q | q
    · exact congrArg Sum.inl (E.bankKey.injective h)
    · simp only [Sum.elim_inl, Sum.elim_inr, CapEmission.bankKey, Function.Embedding.coeFn_mk,
        Sum.inr.injEq, reduceCtorEq] at h
    · simp only [Sum.elim_inl, Sum.elim_inr, CapEmission.bankKey, Function.Embedding.coeFn_mk,
        Sum.inr.injEq, reduceCtorEq] at h
    · have hc := congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj h))
      exact congrArg Sum.inr (Fin.ext (congrArg (fun x : Fin (backwardPorts (L := L)) => x.val) hc))

private theorem castParking_shift {J J' : Finset (AttachedKey V E ordinary)} (h : J = J')
    (F : FixedRunParking M movie (projectedLatticeBox A movie) J (attachedSource V E ordinary)
      (bankObstacleKeys I) (W.bankObstacle V.grid.machine) L.rooms.laneGap L.machine.spatial.bankMargin)
    (p : AttachedKey V E ordinary) :
    ((h ▸ F : FixedRunParking M movie (projectedLatticeBox A movie) J' (attachedSource V E ordinary)
      (bankObstacleKeys I) (W.bankObstacle V.grid.machine) L.rooms.laneGap L.machine.spatial.bankMargin)).shift p =
      F.shift p := by
  subst J'
  rfl

structure AttachedCapParking (hBound : eventBound ≤ backwardPorts (L := L))
    (I₀ : V.AttachedNative (T := T)) (held : ArrayBoundary P movie U.scale) where
  parking : FixedRunParking M movie (projectedLatticeBox A movie) (AttachedKeys V E ordinary)
    (attachedSource V E ordinary) (bankObstacleKeys I) (W.bankObstacle V.grid.machine)
    L.rooms.laneGap L.machine.spatial.bankMargin
  clock : LiteralMovieChronology (-T.window.upper) (-T.window.lower) M
  count : clock.count = (AttachedKeys V E ordinary).card
  bridges : parking.UnaryParkingConnectors (P := P) clock count (-T.window.lower) U.cap.minWidth
  height_pos : 0 < clock.height
  nested : ∀ p, (parking.parked p).footprint.IsNestedIn
    (V.bank.box (attachedKey V E ordinary hBound p, (parking.parked p).normal))
  inset : ∀ p, (parking.parked p).BankInset
    (V.bank.box (attachedKey V E ordinary hBound p, (parking.parked p).normal)) L.machine.spatial.slack
  native : extrudedRegion movie T.window.lower clock.height
      (I₀.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells) =
    W.wrappedPhysical ∩ extrudedRegion movie T.window.lower clock.height (projectedLatticeBox A movie).finsetCells
  stage : PositiveArrayStage (projectedLatticeBox A movie).finsetCells held held
    (extrudedRegion movie (-T.window.upper) clock.height
        (I₀.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells) ∪
      bridges.literalBridgeCells.filter (fun u => -T.window.upper ≤ u movie ∧ u movie < -T.window.lower))
    (-T.window.upper) clock.height

theorem exists_attachedCapParking
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (hBound : L.D.capPorts + eventBound ≤ backwardPorts (L := L))
    (I₀ : V.AttachedNative (T := T)) (held : ArrayBoundary P movie U.scale)
    (hStock : ∀ p, L.sourceStock U.bankMinimum (projectedLatticeBox A movie) (ordinary.orientedParkingClip p))
    (hEventPair : Pairwise fun p q => (ordinary.footprint p).SeparatedBy (ordinary.footprint q) (U.cap.separation : ℤ))
    (hCross : ∀ p q, (E.source p).footprint.SeparatedBy (ordinary.footprint q) (U.cap.separation : ℤ))
    (hEventBank : ∀ p (q : L.BankKey) j,
      Disjoint (V.bank.box (q, j)).finsetCells (ordinary.footprint p).finsetCells)
    (hHeldHeight : ∀ p ∈ held.carriers, held.height p ≤ (M : ℕ))
    (hHeldCount : held.carriers.card ≤ (L.D.sizing R K).arrayCount K)
    (hHeldNest : ∀ p ∈ held.carriers, (arrayFootprint movie (held.atom p) U.scale).IsNestedIn V.grid.machine)
    (hHeldPair : (held.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (held.atom p) U.scale).SeparatedBy
        (arrayFootprint movie (held.atom q) U.scale) (L.cap.nativeGuard : ℤ))
    (hCapHeld : ∀ p q, q ∈ held.carriers →
      (E.source p).footprint.SeparatedBy (arrayFootprint movie (held.atom q) U.scale) (L.cap.sourceGap : ℤ))
    (hEventHeld : ∀ p q, q ∈ held.carriers →
      (ordinary.footprint p).SeparatedBy (arrayFootprint movie (held.atom q) U.scale) (L.cap.sourceGap : ℤ))
    (hNative : ∀ p q, q ∈ I₀.active →
      (ordinary.footprint p).SeparatedBy (projectedLatticeBox (B q) movie) (L.cap.sourceGap : ℤ)) :
    Nonempty (V.AttachedCapParking E ordinary ((Nat.le_add_left _ _).trans hBound) I₀ held) := by
  let key := attachedKey V E ordinary ((Nat.le_add_left _ _).trans hBound)
  have hTop : top + 1 < U.early.minimum := by
    have h := V.top_lt
    have h' := U.top_successor_le
    omega
  have hKey (p) : key p ∈ (Finset.univ : Finset L.BankKey) := Finset.mem_univ _
  have hOrd : ActualStartupPortGeometry U.cap (projectedLatticeBox A movie) ordinary.orientedParkingClip := by
    refine ⟨fun p => L.sourceStock_for_collar U.raw_agree.le (hStock p), ?_, fun p => L.sourceStock_for_collar_contact (hStock p)⟩
    intro p j hj
    exact (Int.ofNat_le.mpr ((max_le U.cap_transverse U.cap_terminal_port).trans (le_max_right _ _))).trans
      ((hStock p).collector.short_widths j hj).1
  have hCap := E.output.actualCapStartupPortGeometry U.cap U.cap_aperture_pos U.cap_rod_aperture
    (by simpa only [max_comm U.cap.transverse U.cap.minimumPort] using U.cap_short) U.cap_recoding_pad
    ((le_max_left _ _).trans U.cap_guard) U.cap_raw_aperture
  have hAvoid (p : AttachedKey V E ordinary) (q : L.BankKey) (_ : q ∈ Finset.univ) (j : Fin 3) :
      Disjoint (V.localBank.box (q, j)).finsetCells ((attachedSource V E ordinary) p).footprint.finsetCells := by
    rcases p with p | p
    · have h := V.macroBank.clearFine_of_clearCompartments V.bank V.bank_nested (E.sourceBank p) (q, j)
      exact (h.disjoint_finsetCells le_rfl).symm
    · exact hEventBank p q j
  have hSpace : (L.cap.sourceGap : ℤ) ≤ min (L.cap.space : ℤ) (L.lookWidth : ℤ) := by
    have hs := Int.ofNat_le.mpr L.capGapSpace
    have hw := L.lookWidth_space
    have h0 := Int.natCast_nonneg L.cap.space
    exact le_min hs (by omega)
  have hTime : (E.output.ports.count + ordinary.count) * U.cap.slot ≤ T.window.width := by
    rw [T.width, recoding_eq V]
    exact Nat.mul_le_mul ((Nat.add_le_add E.output.ports.count_le ordinary.count_le).trans
      (hBound.trans (le_max_right _ _))) U.cap_slot
  have hPeriod : (M : ℕ) ∣ T.window.width := by
    rw [T.width, recoding_eq V]
    exact U.early.slot_period.trans (dvd_mul_left _ _)
  have hCount : L.D.capPorts + eventBound ≤ (L.D.sizing R K).bankCount U.early K := by
    apply hBound.trans
    let F := L.D.sizing R K
    change F.portsPerCell U.early K ≤ F.bankCount U.early K
    have hSlot : 0 < ActualOutsideMovieScalars.eventSlots K := by
      unfold ActualOutsideMovieScalars.eventSlots
      omega
    have hMul := Nat.le_mul_of_pos_left (F.portsPerCell U.early K) hSlot
    unfold ActualOutsideMovieScalars.bankCount
    omega
  have hRoom (j : Fin 3) : (L.cap.positiveRoom : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j :=
    (Int.ofNat_le.mpr ((L.cap.ambientFloor_bounds U.cap L.D.capCoarse).1.trans
      ((L.cap.ambientFloorWithFar_bounds U.cap L.D.capCoarse L.far B0 L.capWidth L.runExpansion).1.trans
        (L.cap_ambient.trans (L.machine.scheduleAmbient.trans V.size_le))))).trans (V.ambient (movie.succAbove j))
  have hSide : U.cap.rawBound + (M : ℕ) + 2 * L.machine.spatial.slack ≤ L.machine.spatial.bankSide :=
    (Nat.add_le_add_right (Nat.add_le_add_right U.cap_raw_machine _) _).trans L.park_width
  have hWall (j : Fin 3) :
      (projectedLatticeBox A movie).lower j + (L.cap.nativeGuard : ℤ) ≤ E.output.machine.lower j ∧
      E.output.machine.upper j + (L.cap.nativeGuard : ℤ) ≤ (projectedLatticeBox A movie).upper j := by
    rw [E.machine]
    have h := V.grid.wall j
    have hm := Int.ofNat_le.mpr L.cap_native_wall
    exact ⟨by omega, by omega⟩
  obtain ⟨F, C, hC, D, hPos, hNest, hShift, _, hRead, hStage⟩ :=
    E.output.actualAttachedStableParking U.cap L.cap U.cap_timed L.capPark U.early.minimum B0 clearance hM
      V.recoding_pos hTop V.geom I₀ ordinary hCap hOrd ((le_max_right _ _).trans U.cap_guard) hEventPair hCross
      V.localBank key hKey L.machine.spatial.slack hAvoid E.positive hCount U.cap_rod_pos U.cap_needs
      U.cap_slot_period_floor hTime hPeriod hSide L.park_slack L.cap_clear_bank L.cap_local_gap held hHeldHeight
      (le_min U.min_cap U.scale_cap) (max_le_max L.physicalB0 le_rfl)
      (by have hi := V.card_le; omega) (L.cap_native_clear.trans V.clear) hSpace (E.machine.symm ▸ V.grid.nested)
      hWall (fun p hp => E.machine.symm ▸ ((V.grid.originalAvoid p (I₀.subset hp)).lower_gap (Int.ofNat_le.mpr L.cap_native_reserve)))
      (fun p hp => E.machine.symm ▸ hHeldNest p hp) hHeldPair hCapHeld hEventHeld hNative hRoom E.machine
  have hAll := backwardCapEventKeys_eq_univ E.output.ports ordinary
  let Fu : FixedRunParking M movie (projectedLatticeBox A movie) (Finset.univ : Finset (AttachedKey V E ordinary))
      (attachedSource V E ordinary) (bankObstacleKeys I) (W.bankObstacle V.grid.machine)
      L.rooms.laneGap L.machine.spatial.bankMargin := hAll ▸ F
  have hFu : ∀ p, Fu.parked p = F.parked p := by
    intro p
    exact congrArg (((attachedSource V E ordinary) p).translateFootprint)
      (castParking_shift V E ordinary hAll F p)
  have hIn (p : AttachedKey V E ordinary) :
      ((attachedSource V E ordinary) p).footprint.IsNestedIn (projectedLatticeBox A movie) := by
    rcases p with p | p
    · exact E.sourceNested p
    · exact (hStock p).rod.nested
  have hWide (p : AttachedKey V E ordinary) (j : Fin 3) (hj : j ≠ ((attachedSource V E ordinary) p).normal) :
      ((attachedSource V E ordinary) p).footprint.upper j - ((attachedSource V E ordinary) p).footprint.lower j ≤
        (U.cap.rawBound : ℤ) := by
    rcases p with p | p
    · exact (E.output.ports.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr U.cap_raw_aperture)
    · exact ((hStock p).rod.maxWidth j hj).trans (Int.ofNat_le.mpr U.raw_agree.le)
  have hFuShift : ∀ p, Fu.shift p = (V.localBank.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift
      L.machine.spatial.slack (attachedSource V E ordinary) p := by
    intro p
    exact (castParking_shift V E ordinary hAll F p).trans (hShift p)
  refine ⟨⟨F, C, hC, D, hPos, hNest, ?_, hRead, hStage⟩⟩
  intro p
  rw [← hFu p]
  exact V.localBank.parked_transverseInset_of_selected_shift key (attachedSource V E ordinary) hKey Fu
    L.machine.spatial.slack U.cap.rawBound hSide hIn hWide hFuShift p

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
