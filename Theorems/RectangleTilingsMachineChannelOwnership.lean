import Theorems.RectangleTilingsPositiveMachineChannels

/-! The literal bilateral machine channels stay inside the ambient box
and use no cell owned by an original physical hole. -/

set_option autoImplicit false
set_option maxHeartbeats 9400000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray StraightMovieBridge
open scoped Classical

theorem machine_channels_inside_disjoint_physical
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    (hLen : 0 < H + middle + H) (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    {lw rw lb rb minimum : ℕ}
    (Sₗ : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (Sᵣ : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    {parkedL : Fin Sₗ.count → PeriodicMovieClip M movie} {parkedR : Fin Sᵣ.count → PeriodicMovieClip M movie}
    (F : MachineCollectorFace (P := P) (minWidth := minimum) Sₗ C parkedL)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) Sᵣ C parkedR)
    (hRoom : room.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hRoomPhysical : ∀ p ∈ S.time.active, Disjoint room.finsetCells (projectedLatticeBox (B p) movie).finsetCells)
    (hCount : C.count = 3 * (M : ℕ))
    (hNewLeft : ∀ p u, u ∈ (F.bridge p).cells → T.left.lower ≤ u movie)
    (hNewRight : ∀ p u, u ∈ (D.bridge p).cells → u movie < T.right.upper)
    (hParkL : ∀ p, (parkedL p).footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hParkR : ∀ p, (parkedR p).footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hClearL : ∀ p q, q ∈ S.time.active →
      Disjoint (parkedL p).footprint.finsetCells (projectedLatticeBox (B q) movie).finsetCells)
    (hClearR : ∀ p q, q ∈ S.time.active →
      Disjoint (parkedR p).footprint.finsetCells (projectedLatticeBox (B q) movie).finsetCells) :
    let channel := Sum.elim (fun p => (F.original p).cells ∪ (F.bridge p).cells)
      (fun p => (D.original p).cells ∪ (D.bridge p).cells)
    ∀ p, channel p ⊆ A.finsetCells ∧ Disjoint (channel p) W.wrappedPhysical ∧
      channel p ⊆ extrudedRegion movie S.time.lo (H + middle + H) (projectedLatticeBox A movie).finsetCells := by
  intro channel
  let base := (projectedLatticeBox A movie).finsetCells
  let finish := S.time.lo + ((H + middle + H : ℕ) : ℤ)
  have hWithin := S.time.within
  have hBefore : S.time.lo ≤ T.left.lower := by rw [T.left_lower]; exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hAfter : T.right.upper + (H : ℤ) = finish := by
    rw [T.right_upper]
    simp only [finish, Nat.cast_add, add_assoc]
  have hOrder : T.left.upper ≤ T.right.lower := by
    rw [T.right_lower]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hPhysical := (W.stationary_machine_columns hLen hRaw hZero).2 S.time.lo (H + middle + H) le_rfl le_rfl
  have hSlab (u : Site 4) (hl : S.time.lo ≤ u movie) (hu : u movie < finish)
      (hb : movie.removeNth u ∈ base)
      (hClear : ∀ q ∈ S.time.active, movie.removeNth u ∉ (projectedLatticeBox (B q) movie).finsetCells) :
      u ∈ A.finsetCells ∧ u ∉ W.wrappedPhysical ∧ u ∈ extrudedRegion movie S.time.lo (H + middle + H) base := by
    have hSlab : u ∈ extrudedRegion movie S.time.lo (H + middle + H) base :=
      (mem_extrudedRegion _ _ _ _ u).mpr ⟨hl, hu, hb⟩
    refine ⟨?_, ?_, hSlab⟩
    · apply (A.mem_finsetCells_iff u).mpr
      intro j
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · exact ⟨(le_add_of_nonneg_right (Int.natCast_nonneg bottom)).trans (hWithin.1.trans hl),
          hu.trans_le (hWithin.2.trans (sub_le_self _ (Int.natCast_nonneg top)))⟩
      · exact ((projectedLatticeBox A movie).mem_finsetCells_iff _).mp hb j
    · intro hWrap
      have h := hPhysical ▸ Finset.mem_inter.mpr ⟨hWrap, hSlab⟩
      obtain ⟨q, hq, hc⟩ := Finset.mem_biUnion.mp ((mem_extrudedRegion _ _ _ _ u).mp h).2.2
      exact hClear q hq hc
  have hOldL (p : Fin Sₗ.count) (u : Site 4) (hu : u ∈ (F.original p).cells) :
      u ∈ A.finsetCells ∧ u ∉ W.wrappedPhysical ∧ u ∈ extrudedRegion movie S.time.lo (H + middle + H) base := by
    have hBounds := ((F.original p).mem_cells_iff_interval u).mp hu
    have hRoomFoot := F.original_footprint_subset room.finsetCells (fun v hv =>
      ((mem_extrudedRegion _ _ _ _ v).mp (X.parts.birthStage.reserveSubset hv)).2.2) p hBounds.2.2
    have hFit := Sₗ.box_time_in_slab p room.finsetCells S.time.lo H X.parts.birthStage.reserveSubset
    have hLow : S.time.lo ≤ (F.original p).outgoing.start := hFit.1.trans (F.original_time p).1.symm.le
    have hHigh := (F.originalAway p u hu).trans_le
      (hOrder.trans (T.right.ordered.trans (hAfter ▸ le_add_of_nonneg_right (Int.natCast_nonneg H))))
    exact hSlab u (hLow.trans hBounds.1) hHigh (hRoom hRoomFoot)
      (fun q hq => Finset.disjoint_left.mp (hRoomPhysical q hq) hRoomFoot)
  have hOldR (p : Fin Sᵣ.count) (u : Site 4) (hu : u ∈ (D.original p).cells) :
      u ∈ A.finsetCells ∧ u ∉ W.wrappedPhysical ∧ u ∈ extrudedRegion movie S.time.lo (H + middle + H) base := by
    have hBounds := ((D.original p).mem_cells_iff_interval u).mp hu
    have hRoomFoot := D.original_footprint_subset room.finsetCells (fun v hv =>
      ((mem_extrudedRegion _ _ _ _ v).mp (X.parts.deathStage.reserveSubset hv)).2.2) p hBounds.2.2
    have hFit := Sᵣ.box_time_in_slab p room.finsetCells _ H X.parts.deathStage.reserveSubset
    have hTop : (D.original p).arrival + ((D.original p).arrivalWidth : ℤ) ≤ finish :=
      (D.original_time p).2.le.trans (hAfter ▸ (T.right_upper.symm ▸ hFit.2))
    exact hSlab u (hBefore.trans (T.left.ordered.trans (hOrder.trans (D.originalAway p u hu))))
      (hBounds.2.1.trans_le hTop) (hRoom hRoomFoot) (fun q hq => Finset.disjoint_left.mp (hRoomPhysical q hq) hRoomFoot)
  have hNewL (p : Fin Sₗ.count) (u : Site 4) (hu : u ∈ (F.bridge p).cells) :
      u ∈ A.finsetCells ∧ u ∉ W.wrappedPhysical ∧ u ∈ extrudedRegion movie S.time.lo (H + middle + H) base := by
    have hBounds := ((F.bridge p).mem_cells_iff_interval u).mp hu
    have hEnd := (forward_bridge_bounds C hCount F.bridge p (F.terminalTime p).2.1 (F.terminalTime p).2.2).2
    have hFoot := F.bridge_footprint_cells p ▸ hBounds.2.2
    exact hSlab u (hBefore.trans (hNewLeft p u hu))
      (hBounds.2.1.trans_le (hEnd.trans (T.right.ordered.trans (hAfter ▸ le_add_of_nonneg_right (Int.natCast_nonneg H)))))
      (hParkL p hFoot) (fun q hq => Finset.disjoint_left.mp (hClearL p q hq) hFoot)
  have hNewR (p : Fin Sᵣ.count) (u : Site 4) (hu : u ∈ (D.bridge p).cells) :
      u ∈ A.finsetCells ∧ u ∉ W.wrappedPhysical ∧ u ∈ extrudedRegion movie S.time.lo (H + middle + H) base := by
    have hBounds := ((D.bridge p).mem_cells_iff_interval u).mp hu
    have hLow := (backward_bridge_bounds C hCount D.bridge p (D.terminalTime p).2.1 (D.terminalTime p).2.2).1
    have hFoot := D.bridge_footprint_cells p ▸ hBounds.2.2
    exact hSlab u (hBefore.trans (T.left.ordered.trans (hLow.trans hBounds.1)))
      ((hNewRight p u hu).trans_le (hAfter ▸ le_add_of_nonneg_right (Int.natCast_nonneg H)))
      (hParkR p hFoot) (fun q hq => Finset.disjoint_left.mp (hClearR p q hq) hFoot)
  have hBoth : ∀ p u, u ∈ channel p →
      u ∈ A.finsetCells ∧ u ∉ W.wrappedPhysical ∧ u ∈ extrudedRegion movie S.time.lo (H + middle + H) base := by
    rintro (p | p) u hu
    · rcases Finset.mem_union.mp hu with hu | hu
      · exact hOldL p u hu
      · exact hNewL p u hu
    · rcases Finset.mem_union.mp hu with hu | hu
      · exact hOldR p u hu
      · exact hNewR p u hu
  exact fun p => ⟨fun u hu => (hBoth p u hu).1, Finset.disjoint_left.mpr (fun u hu => (hBoth p u hu).2.1),
    fun u hu => (hBoth p u hu).2.2⟩

end ContinuousRectangleTilings.ScheduledMovieRealization
