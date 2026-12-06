import Theorems.RectangleTilingsBilateralMachineCollectorBridges
import Theorems.RectangleTilingsMachineOuterSlabStreamReadback
import Theorems.RectangleTilingsRegisteredLiteralMachineCollars

/-! Recover the exact early and late machine endpoints from the original
clips and the real collector-length unary bridge readbacks. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray StraightMovieBridge
open scoped Classical

private theorem PeriodicMovieClip.time_of_cells_eq {M : ℕ+} {movie : Fin 4}
    (X Y : PeriodicMovieClip M movie) (he : X.movieCells = Y.movieCells) (u : Site 4)
    (hu : u ∈ Y.movieCells) : X.start = Y.start ∧ X.start + (X.width : ℤ) = Y.start + (Y.width : ℤ) := by
  have hy := (mem_extrudedRegion _ _ _ _ u).mp hu
  have hx := (mem_extrudedRegion _ _ _ _ u).mp (he.symm ▸ hu)
  have hTime (t : ℤ) : (X.start ≤ t ∧ t < X.start + (X.width : ℤ)) ↔
      (Y.start ≤ t ∧ t < Y.start + (Y.width : ℤ)) := by
    let v := movie.insertNth t (movie.removeNth u)
    have hv := Finset.ext_iff.mp he v
    simpa only [PeriodicMovieClip.movieCells, mem_extrudedRegion, v, Fin.insertNth_apply_same,
      Fin.removeNth_insertNth, hx.2.2, hy.2.2, and_true] using hv
  have hx0 := (hTime X.start).mp ⟨le_rfl, by omega⟩
  have hy0 := (hTime Y.start).mpr ⟨le_rfl, by omega⟩
  have hx1 := (hTime (X.start + (X.width : ℤ) - 1)).mp ⟨by omega, by omega⟩
  have hy1 := (hTime (Y.start + (Y.width : ℤ) - 1)).mpr ⟨by omega, by omega⟩
  exact ⟨by omega, by omega⟩

theorem ProjectedArray.LiteralMoviePorts.box_time_in_slab {M : ℕ+} {movie : Fin 4}
    {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count)
    (base : Finset (Site 3)) (start : ℤ) (height : ℕ)
    (hSub : U ⊆ extrudedRegion movie start height base) :
    start ≤ (S.box p).lower movie ∧ (S.box p).upper movie ≤ start + (height : ℤ) := by
  let box := S.box p
  have hPositive (j : Fin 4) : box.lower j < box.upper j := by
    by_cases h : j = S.normal p
    · subst j; exact S.normal_pos p
    · exact sub_pos.mp (S.transverse p j h).1
  have hSlice (t : ℤ) (hl : box.lower movie ≤ t) (hu : t < box.upper movie) :
      start ≤ t ∧ t < start + (height : ℤ) := by
    let u : Site 4 := movie.insertNth t (movie.removeNth box.lower)
    have hc : u ∈ box.finsetCells := by
      apply (box.mem_finsetCells_iff u).mpr
      intro j
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · simpa only [u, Fin.insertNth_apply_same] using And.intro hl hu
      · simpa only [u, Fin.insertNth_apply_succAbove, Fin.removeNth] using
          And.intro (le_refl (box.lower (movie.succAbove j))) (hPositive (movie.succAbove j))
    have hU : u ∈ U := S.cover ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hc⟩
    have hs := (mem_extrudedRegion _ _ _ _ u).mp (hSub hU)
    simpa only [u, Fin.insertNth_apply_same] using And.intro hs.1 hs.2.1
  have hLow := hSlice (box.lower movie) le_rfl (hPositive movie)
  have hHigh := hSlice (box.upper movie - 1) (by have h := hPositive movie; omega) (by omega)
  exact ⟨hLow.1, by change box.upper movie ≤ _; omega⟩

namespace ProjectedArray.MachineCollectorFace

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {face left right : ℤ}
  {upper bound minWidth : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {S : LiteralMoviePorts M movie face upper bound forward U} {C : LiteralMovieChronology left right M}
  {parked : Fin S.count → PeriodicMovieClip M movie}

theorem original_time (F : MachineCollectorFace (P := P) (minWidth := minWidth) S C parked) (p : Fin S.count) :
    let X := orientedSource forward (F.original p)
    X.start = (S.box p).lower movie ∧ X.start + (X.width : ℤ) = (S.box p).upper movie := by
  intro X
  let Y := S.asPeriodicMovieClip p
  have he : X.movieCells = Y.movieCells := (F.sourceCells p).trans (S.asPeriodicMovieClip_cells p).symm
  have hu : (S.box p).lower ∈ Y.movieCells := by
    rw [S.asPeriodicMovieClip_cells p]
    apply ((S.box p).mem_finsetCells_iff _).mpr
    intro j
    refine ⟨le_rfl, ?_⟩
    by_cases hj : j = S.normal p
    · subst j
      exact S.normal_pos p
    · exact sub_pos.mp (S.transverse p j hj).1
  obtain ⟨hs, ht⟩ := X.time_of_cells_eq Y he _ hu
  exact ⟨hs, ht.trans (by change (S.box p).lower movie + (S.movieWidth p : ℤ) = _; rw [S.movieWidth_cast]; ring)⟩

theorem original_footprint_subset
    (F : MachineCollectorFace (P := P) (minWidth := minWidth) S C parked) (base : Finset (Site 3))
    (hSubset : ∀ u ∈ U, movie.removeNth u ∈ base) (p : Fin S.count) :
    (F.original p).outgoing.footprint.finsetCells ⊆ base := by
  let X := orientedSource forward (F.original p)
  intro v hv
  have hv' : v ∈ X.footprint.finsetCells := by cases forward <;> exact hv
  have hTime := F.original_time p
  change X.start = _ ∧ X.start + (X.width : ℤ) = _ at hTime
  have hPos := sub_pos.mp (S.transverse p movie (S.normal_ne p).symm).1
  let u : Site 4 := movie.insertNth X.start v
  have hCell : u ∈ X.movieCells := (mem_extrudedRegion _ _ _ _ u).mpr (by
    simp only [u, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    exact ⟨le_rfl, by omega, hv'⟩)
  have hU : u ∈ U := S.cover ▸ (show u ∈ Finset.univ.biUnion (fun q => (S.box q).finsetCells) from
    Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, F.sourceCells p ▸ hCell⟩)
  simpa only [u, Fin.removeNth_insertNth] using hSubset u hU

theorem original_footprint_cells
    (F : MachineCollectorFace (P := P) (minWidth := minWidth) S C parked) (p : Fin S.count) :
    (F.original p).outgoing.footprint.finsetCells = (S.footprint p).finsetCells := by
  let X := orientedSource forward (F.original p)
  let Y := S.asPeriodicMovieClip p
  have hFootX : (F.original p).outgoing.footprint = X.footprint := by cases forward <;> rfl
  change _ = Y.footprint.finsetCells
  rw [hFootX]
  have hTime := F.original_time p
  change X.start = Y.start ∧ X.start + (X.width : ℤ) = (S.box p).upper movie at hTime
  have hy : (Y.width : ℤ) = (S.box p).upper movie - Y.start := S.movieWidth_cast p
  have hPos := sub_pos.mp (S.transverse p movie (S.normal_ne p).symm).1
  have hEnd : X.start + (X.width : ℤ) = Y.start + (Y.width : ℤ) :=
    hTime.2.trans (by rw [hy, add_sub_cancel])
  have hEnd' : Y.start + (X.width : ℤ) = Y.start + (Y.width : ℤ) :=
    (congrArg (fun t : ℤ => t + (X.width : ℤ)) hTime.1.symm).trans hEnd
  have hYPos : Y.start < Y.start + (Y.width : ℤ) := by
    rw [hy, add_sub_cancel]
    exact hPos
  have hCells : X.movieCells = Y.movieCells := (F.sourceCells p).trans (S.asPeriodicMovieClip_cells p).symm
  ext v
  let u : Site 4 := movie.insertNth X.start v
  have hu := Finset.ext_iff.mp hCells u
  simpa only [PeriodicMovieClip.movieCells, mem_extrudedRegion, u, Fin.insertNth_apply_same, Fin.removeNth_insertNth,
    hTime.1, hEnd', hYPos, true_and, le_refl, and_true] using hu

theorem forward_bridges_after_face
    {S : LiteralMoviePorts M movie face upper bound true U} {C : LiteralMovieChronology left right M}
    {parked : Fin S.count → PeriodicMovieClip M movie}
    (F : MachineCollectorFace (P := P) (minWidth := minWidth) S C parked)
    {κ : Type} {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    (Q : EventInterval) {gap margin slotNeed : ℕ}
    (plan : S.OrientedUnaryParkingPlan (P := P) A J obstacle Q Q.upper gap margin minWidth slotNeed)
    (hFace : Q.lower = face)
    (hRead : ((Finset.univ.biUnion fun p => (F.bridge p).cells).filter fun u => u movie < Q.upper) =
      ((Finset.univ.biUnion fun p => (plan.steps.Y p).cells).filter fun u => u movie < Q.upper)) :
    ∀ u ∈ Finset.univ.biUnion (fun p => (F.bridge p).cells), face ≤ u movie := by
  intro u hu
  by_contra h
  have ht : u movie < Q.upper := (lt_of_not_ge h).trans_le (hFace.symm ▸ Q.ordered)
  have hOld := Finset.mem_filter.mp (hRead ▸ Finset.mem_filter.mpr ⟨hu, ht⟩)
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hOld.1
  exact h (hFace ▸ ((plan.steps.temporal_bounds p).2.2.trans
    (((plan.steps.Y p).mem_cells_iff_interval u).mp hp).1))

theorem backward_bridges_before_face
    {S : LiteralMoviePorts M movie face upper bound false U} {C : LiteralMovieChronology left right M}
    {parked : Fin S.count → PeriodicMovieClip M movie}
    (F : MachineCollectorFace (P := P) (minWidth := minWidth) S C parked)
    {κ : Type} {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    (Q : EventInterval) {gap margin slotNeed : ℕ}
    (plan : S.OrientedUnaryParkingPlan (P := P) A J obstacle (Q.movieOriented false)
      (Q.movieOriented false).upper gap margin minWidth slotNeed)
    (hFace : Q.upper = face)
    (hRead : ((Finset.univ.biUnion fun p => (F.bridge p).cells).filter fun u => Q.lower ≤ u movie) =
      ((reflectRegion movie 0 (Finset.univ.biUnion fun p => (plan.steps.Y p).cells)).filter
        fun u => Q.lower ≤ u movie)) :
    ∀ u ∈ Finset.univ.biUnion (fun p => (F.bridge p).cells), u movie < face := by
  intro u hu
  by_contra h
  have ht : Q.lower ≤ u movie := Q.ordered.trans (hFace.symm ▸ le_of_not_gt h)
  have hOld := Finset.mem_filter.mp (hRead ▸ Finset.mem_filter.mpr ⟨hu, ht⟩)
  have hv := (mem_reflectRegion movie 0 _ u).mp hOld.1
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hv
  have ha := (((plan.steps.Y p).mem_cells_iff_interval (reflectSite movie 0 u)).mp hp).1
  have hLower := (plan.steps.temporal_bounds p).2.2.trans ha
  change -Q.upper ≤ reflectSite movie 0 u movie at hLower
  have hReflect : reflectSite movie 0 u movie = 0 - 1 - u movie := Function.update_self _ _ _
  omega

end ProjectedArray.MachineCollectorFace

namespace ScheduledMovieRealization

theorem literal_machine_outer_streams
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {α β : Type}
    (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    {lw rw lb rb minimum : ℕ}
    (Sₗ : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (Sᵣ : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    {parkedL : Fin Sₗ.count → PeriodicMovieClip M movie} {parkedR : Fin Sᵣ.count → PeriodicMovieClip M movie}
    (F : MachineCollectorFace (P := P) (minWidth := minimum) Sₗ C parkedL)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) Sᵣ C parkedR)
    (hRoom : room.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo ∧
      (YL p).cut ≤ S.time.lo ∧ (YL p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hLate : ∀ p ∈ E, S.time.lo + ((H + middle + H : ℕ) : ℤ) ≤ (XR p).outgoing.start ∧
      S.time.lo + ((H + middle + H : ℕ) : ℤ) ≤ (YR p).arrival ∧
      (YR p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hNewLeft : ∀ p u, u ∈ (F.bridge p).cells → T.left.lower ≤ u movie)
    (hNewRight : ∀ p u, u ∈ (D.bridge p).cells → u movie < T.right.upper) :
    let base := (projectedLatticeBox A movie).finsetCells
    let channelL := Sum.elim (fun p => (XL p).cells ∪ (YL p).cells) (fun p => (F.original p).cells ∪ (F.bridge p).cells)
    let channelR := Sum.elim (fun p => (XR p).cells ∪ (YR p).cells) (fun p => (D.original p).cells ∪ (D.bridge p).cells)
    let streams := ((J.disjSum Finset.univ).biUnion channelL) ∪ ((E.disjSum Finset.univ).biUnion channelR)
    let padL := J.biUnion fun p => (YL p).outgoing.footprint.finsetCells
    let padR := E.biUnion fun p => (YR p).outgoing.footprint.finsetCells
    let closeTime := S.time.lo + ((H + middle : ℕ) : ℤ)
    (streams ∩ extrudedRegion movie S.time.lo H base = X.forward ∪ extrudedRegion movie S.time.lo H padL) ∧
    (streams ∩ extrudedRegion movie closeTime H base = X.backward ∪ extrudedRegion movie closeTime H padR) := by
  intro base channelL channelR streams padL padR closeTime
  let beginTime := S.time.lo
  let finishTime := S.time.lo + ((H + middle + H : ℕ) : ℤ)
  let eL := J.biUnion fun p => (XL p).cells
  let eR := E.biUnion fun p => (XR p).cells
  let yL := J.biUnion fun p => (YL p).cells
  let yR := E.biUnion fun p => (YR p).cells
  let fL := Finset.univ.biUnion fun p => (F.original p).cells
  let fR := Finset.univ.biUnion fun p => (D.original p).cells
  let bL := Finset.univ.biUnion fun p => (F.bridge p).cells
  let bR := Finset.univ.biUnion fun p => (D.bridge p).cells
  have hUnions : streams = ((eL ∪ yL) ∪ (fL ∪ bL)) ∪ ((eR ∪ yR) ∪ (fR ∪ bR)) :=
    congrArg₂ (· ∪ ·) (machine_channel_union J XL YL F.original F.bridge) (machine_channel_union E XR YR D.original D.bridge)
  have hBegin : beginTime + (H : ℤ) = T.left.lower := T.left_lower.symm
  have hClose : T.right.upper = closeTime := T.right_upper
  have hFinish : closeTime + (H : ℤ) = finishTime := by simp only [closeTime, finishTime, Nat.cast_add, add_assoc]
  have hOrder : T.left.upper ≤ T.right.lower := by
    rw [T.right_lower]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hLeftClose : T.left.lower ≤ closeTime := T.left.ordered.trans (hOrder.trans (hClose ▸ T.right.ordered))
  have hFirst : ∀ u ∈ eL, u movie < beginTime := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (((XL p).mem_cells_iff_interval u).mp hu).2.1.trans_le (hEarly p hp).1
  have hLast : ∀ u ∈ eR, finishTime ≤ u movie := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (hLate p hp).1.trans (((XR p).mem_cells_iff_interval u).mp hu).1
  have hBeforeRight : ∀ u ∈ yL, u movie < closeTime := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (((YL p).mem_cells_iff_interval u).mp hu).2.1.trans_le
      ((forward_bridge_bounds C hCount YL p (hLeft p hp).1 (hLeft p hp).2).2.trans (hClose ▸ T.right.ordered))
  have hAfterLeft : ∀ u ∈ yR, T.left.lower ≤ u movie := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact T.left.ordered.trans ((backward_bridge_bounds C hCount YR p (hRight p hp).1 (hRight p hp).2).1.trans
      (((YR p).mem_cells_iff_interval u).mp hu).1)
  have hSourceL (p : Fin Sₗ.count) : ((F.original p).cut = beginTime + (H : ℤ) ∧ beginTime ≤ (F.original p).outgoing.start) ∧
      (F.original p).outgoing.footprint.finsetCells ⊆ base := by
    have hTime := F.original_time p
    have hEnd : (Sₗ.box p).upper movie = beginTime + (H : ℤ) := Sₗ.on_face p
    have hFit := Sₗ.box_time_in_slab p room.finsetCells beginTime H X.parts.birthStage.reserveSubset
    exact ⟨⟨hTime.2.trans hEnd, hFit.1.trans hTime.1.symm.le⟩,
      F.original_footprint_subset base (fun u hu => hRoom (((mem_extrudedRegion _ _ _ _ u).mp
        (X.parts.birthStage.reserveSubset hu)).2.2)) p⟩
  have hSourceR (p : Fin Sᵣ.count) : ((D.original p).arrival = closeTime ∧ (D.original p).incoming.width ≤ H) ∧
      (D.original p).outgoing.footprint.finsetCells ⊆ base := by
    have hTime := D.original_time p
    have hStart : (Sᵣ.box p).lower movie = closeTime := Sᵣ.on_face p
    have hFit := Sᵣ.box_time_in_slab p room.finsetCells closeTime H X.parts.deathStage.reserveSubset
    have hArrival : (D.original p).arrival = closeTime := hTime.1.trans hStart
    have hEnd : (D.original p).arrival + ((D.original p).incoming.width : ℤ) = (Sᵣ.box p).upper movie := hTime.2
    exact ⟨⟨hArrival, Int.ofNat_le.mp (by omega)⟩,
      D.original_footprint_subset base (fun u hu => hRoom (((mem_extrudedRegion _ _ _ _ u).mp
        (X.parts.deathStage.reserveSubset hu)).2.2)) p⟩
  have hThroughL (p : α) (hp : p ∈ J) : (YL p).outgoing.start ≤ beginTime ∧
      beginTime + (H : ℤ) ≤ (YL p).arrival + ((YL p).arrivalWidth : ℤ) ∧ (YL p).outgoing.footprint.finsetCells ⊆ base :=
    ⟨(show (YL p).outgoing.start ≤ (YL p).cut from le_add_of_nonneg_right (Int.natCast_nonneg _)).trans (hEarly p hp).2.1,
      (hBegin.le.trans T.left.ordered).trans ((forward_bridge_bounds C hCount YL p (hLeft p hp).1 (hLeft p hp).2).1.trans
        (le_add_of_nonneg_right (Int.natCast_nonneg _))), (hEarly p hp).2.2⟩
  have hThroughR (p : β) (hp : p ∈ E) : (YR p).outgoing.start ≤ closeTime ∧
      closeTime + (H : ℤ) ≤ (YR p).arrival + ((YR p).arrivalWidth : ℤ) ∧ (YR p).outgoing.footprint.finsetCells ⊆ base :=
    ⟨(show (YR p).outgoing.start ≤ (YR p).cut from le_add_of_nonneg_right (Int.natCast_nonneg _)).trans
        ((backward_bridge_bounds C hCount YR p (hRight p hp).1 (hRight p hp).2).2.trans (hClose ▸ T.right.ordered)),
      hFinish.le.trans ((hLate p hp).2.1.trans (le_add_of_nonneg_right (Int.natCast_nonneg _))), (hLate p hp).2.2⟩
  have hForward : (Finset.univ.biUnion fun p => (F.original p).outgoing.movieCells) = X.forward := by
    exact (Finset.biUnion_congr rfl (fun p _ => F.sourceCells p)).trans Sₗ.cover
  have hBackward : (Finset.univ.biUnion fun p => (D.original p).incoming.movieCells) = X.backward := by
    exact (Finset.biUnion_congr rfl (fun p _ => D.sourceCells p)).trans Sᵣ.cover
  constructor
  · let away := ((eL ∪ eR) ∪ yR) ∪ ((bL ∪ fR) ∪ bR)
    have hAway (_ : Unit) (_ : () ∈ ({()} : Finset Unit)) (u : Site 4) (hu : u ∈ away) :
        u movie < beginTime ∨ beginTime + (H : ℤ) ≤ u movie := by
      simp only [away, Finset.mem_union] at hu
      rcases hu with ((hu | hu) | hu) | ((hu | hu) | hu)
      · exact Or.inl (hFirst u hu)
      · exact Or.inr ((hBegin.le.trans hLeftClose).trans
          ((le_add_of_nonneg_right (Int.natCast_nonneg H)).trans (hFinish.symm ▸ hLast u hu)))
      · exact Or.inr (hBegin.le.trans (hAfterLeft u hu))
      · obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
        exact Or.inr (hBegin.le.trans (hNewLeft p u hu))
      · obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
        exact Or.inr ((hBegin.le.trans T.left.ordered).trans (hOrder.trans (D.originalAway p u hu)))
      · obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
        exact Or.inr ((hBegin.le.trans T.left.ordered).trans
          ((backward_bridge_bounds C hCount D.bridge p (D.terminalTime p).2.1 (D.terminalTime p).2.2).1.trans
            (((D.bridge p).mem_cells_iff_interval u).mp hu).1))
    have hRead := machine_outerSlab_stream_readback base beginTime H true J YL Finset.univ F.original
      ({()} : Finset Unit) (fun _ => away) hThroughL (fun p _ => hSourceL p) (by intro p; cases p; exact hAway ())
    simp only [Finset.singleton_biUnion, if_true, hForward] at hRead
    have hStream : streams = (yL ∪ fL) ∪ away := by rw [hUnions]; dsimp [away]; ac_rfl
    exact hStream.symm ▸ hRead
  · let away := ((eL ∪ eR) ∪ yL) ∪ ((bR ∪ fL) ∪ bL)
    have hAway (_ : Unit) (_ : () ∈ ({()} : Finset Unit)) (u : Site 4) (hu : u ∈ away) :
        u movie < closeTime ∨ closeTime + (H : ℤ) ≤ u movie := by
      simp only [away, Finset.mem_union] at hu
      rcases hu with ((hu | hu) | hu) | ((hu | hu) | hu)
      · exact Or.inl ((hFirst u hu).trans_le ((le_add_of_nonneg_right (Int.natCast_nonneg H)).trans (hBegin.le.trans hLeftClose)))
      · exact Or.inr (hFinish.le.trans (hLast u hu))
      · exact Or.inl (hBeforeRight u hu)
      · obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
        exact Or.inl ((hNewRight p u hu).trans_le hClose.le)
      · obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
        exact Or.inl ((F.originalAway p u hu).trans_le (hOrder.trans (hClose ▸ T.right.ordered)))
      · obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
        exact Or.inl ((((F.bridge p).mem_cells_iff_interval u).mp hu).2.1.trans_le
          ((forward_bridge_bounds C hCount F.bridge p (F.terminalTime p).2.1 (F.terminalTime p).2.2).2.trans
            (hClose ▸ T.right.ordered)))
    have hRead := machine_outerSlab_stream_readback base closeTime H false E YR Finset.univ D.original
      ({()} : Finset Unit) (fun _ => away) hThroughR (fun p _ => hSourceR p) (by intro p; cases p; exact hAway ())
    simp only [Finset.singleton_biUnion, Bool.false_eq_true, if_false, hBackward] at hRead
    have hStream : streams = (yR ∪ fR) ∪ away := by rw [hUnions]; dsimp [away]; ac_rfl
    exact hStream.symm ▸ hRead

end ScheduledMovieRealization
end ContinuousRectangleTilings
