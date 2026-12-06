import Theorems.RectangleTilingsPreparedWideCapArrays
import Theorems.RectangleTilingsWideNativeCapStock
import Theorems.RectangleTilingsPreparedNeutralCapPlan
import Theorems.RectangleTilingsPreparedCapCatalogue
import Theorems.RectangleTilingsActualPreparedCapRooms
import Theorems.RectangleTilingsPositiveSpacedCapStock
import Theorems.RectangleTilingsPreparedSpacedCapReadback

/-! The attached roof's roster is built from the actual cap inventory,
the three stationary bank compartments, the given neighboring event
rooms, and the literally placed cap arrays. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000

noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ScheduledMovieRealization StationaryColumnCollar
open ProjectedRodExterior
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

abbrev AttachedCapLook (T : UpperCapRecodingWindow S) :=
  UpperCapLookahead V.nativeCap T (fun p => projectedLatticeBox (B p) movie) L.lookWidth
    (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse))

abbrev AttachedWideOwner (D : V.WideCapArrays) := (ι ⊕ Fin 3) ⊕ (Fin (M : ℕ) ⊕ Fin D.count)

def attachedWideKeys {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays) :
    Finset (V.AttachedWideOwner D) := (Y.wideNativeKeys.disjSum Finset.univ).disjSum (Finset.univ.disjSum Finset.univ)

def attachedWideBounds {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays)
    (event : Fin (ActualOutsideMovieScalars.eventSlots K)) (clamp : Bool) :
    V.AttachedWideOwner D → HalfOpenLatticeBox 3
  | .inl (.inl p) => if clamp then Y.wideNativeInner L.wideCap.reach p else Y.wideNativeBase p
  | .inl (.inr n) => V.wideMacro n
  | .inr (.inl r) => V.wideEventEnvelope event r
  | .inr (.inr q) => arrayFootprint movie (D.atom q) U.scale

def attachedWideEmit {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays) :
    V.AttachedWideOwner D → Bool
  | .inl (.inl p) => Y.wideNativeEmits p
  | .inl (.inr _) | .inr (.inl _) => false
  | .inr (.inr _) => true

def attachedWideRemoved {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays) :
    V.AttachedWideOwner D → Finset (Site 3)
  | .inl (.inl p) => Y.wideNativeRemoved p
  | .inl (.inr _) | .inr (.inl _) => ∅
  | .inr (.inr q) => (arrayFootprint movie (D.atom q) U.scale).finsetCells

theorem attachedWideKeys_card {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays) :
    (V.attachedWideKeys Y D).card ≤ capRosterCount (K := K) (M := M) + L.D.capArrays := by
  have hNative := Y.wideNativeKeys_card.trans V.card_le
  have hArray := D.count_le.trans L.cap_array_budget
  simp only [attachedWideKeys, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
  dsimp [capRosterCount]
  omega

theorem attachedWideRemoved_union {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T)
    (D : V.WideCapArrays) : (V.attachedWideKeys Y D).biUnion (V.attachedWideRemoved Y D) =
      (Y.owners.biUnion (fun p => (Y.footprint p).finsetCells)) ∪ D.boundary.footprintSupport := by
  rw [← Y.wideNativeRemoved_union, ← D.support]
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨p | p⟩ | ⟨q | q⟩, hp, hu⟩
    · exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp), hu⟩
    · exact False.elim (Finset.notMem_empty _ hu)
    · exact False.elim (Finset.notMem_empty _ hu)
    · exact Or.inr ⟨q, hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨q, hu⟩)
    · exact ⟨.inl (.inl p), Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hp), hu⟩
    · exact ⟨.inr (.inr q), Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)), hu⟩

abbrev AttachedWideRoster {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays)
    (event : Fin (ActualOutsideMovieScalars.eventSlots K)) :=
  SpacedPeriodicEnclosureRoster (V.attachedWideKeys Y D) (projectedLatticeBox A movie) (V.attachedWideBounds Y D event true)
    (capFixedEnds (projectedLatticeBox A movie)) M L.wideCap.collarMargin L.wideCap.spacing
    (capWideLevelBound (capRosterCount (K := K) (M := M)) L.D.capArrays)

theorem attachedWideRosters_nativeGrowth {T : UpperCapRecodingWindow S} {Y : V.AttachedCapLook T} {D : V.WideCapArrays}
    {event : Fin (ActualOutsideMovieScalars.eventSlots K)} (C : V.AttachedWideRoster Y D event)
    (p : ι) (hp : p ∈ Y.wideNativeKeys) (j : Fin 3) :
    let q : V.AttachedWideOwner D := .inl (.inl p)
    (Y.wideNativeBase p).lower j - (C.outer q).lower j ≤ (L.wideCap.reach : ℤ) ∧
      (C.outer q).upper j - (Y.wideNativeBase p).upper j ≤ (L.wideCap.reach : ℤ) := by
  intro q
  have hq : q ∈ V.attachedWideKeys Y D := Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hp)
  have he : L.wideCap.reach = L.wideCap.collarMargin + endpointAvoidanceWidth
      (capWideLevelBound (capRosterCount (K := K) (M := M)) L.D.capArrays) M L.wideCap.spacing := by
    rw [L.wideCap_eq]
    rfl
  have hGrowth (i : Fin 3) := C.growth q hq i
  have hRec : ∀ i, (Y.wideNativeInner L.wideCap.reach p).lower i - (C.outer q).lower i ≤ (L.wideCap.reach : ℤ) ∧
      (C.outer q).upper i - (Y.wideNativeInner L.wideCap.reach p).upper i ≤ (L.wideCap.reach : ℤ) := by
    intro i
    rw [congrArg (fun n : ℕ => (n : ℤ)) he]
    simpa only [q, attachedWideBounds, if_true] using hGrowth i
  exact Y.wideNativeOuter_growth p (C.enclosed q hq).2 (C.enclosed q hq).1 hRec j

theorem wideCapArray_nested (D : V.WideCapArrays) (p : Fin D.count) :
    (arrayFootprint movie (D.atom p) U.scale).IsNestedIn V.wideCapRoom := by
  intro j
  have hi := D.inset p j
  change (V.wideCapRoom).lower j + (L.wideCap.arrayGap : ℤ) ≤ (arrayFootprint movie (D.atom p) U.scale).lower j ∧
    (arrayFootprint movie (D.atom p) U.scale).upper j + (L.wideCap.arrayGap : ℤ) ≤ (V.wideCapRoom).upper j at hi
  exact ⟨by omega, arrayFootprint_ordered _ _ _ _, by omega⟩

theorem wideCapArray_fat (D : V.WideCapArrays) (p : Fin D.count) (j : Fin 3) :
    (U.scale : ℤ) ≤ (arrayFootprint movie (D.atom p) U.scale).upper j - (arrayFootprint movie (D.atom p) U.scale).lower j := by
  rw [arrayFootprint_width]
  exact Int.ofNat_le.mpr (Nat.le_mul_of_pos_right _ (deleteAxisBox movie (D.atom p).tile.val j).pos)

theorem attachedWide_inner_geometry {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays)
    (event : Fin (ActualOutsideMovieScalars.eventSlots K)) :
    let F := projectedLatticeBox A movie
    let reach := L.wideCap.reach
    let stock := V.attachedWideBounds Y D event true
    let J := V.attachedWideKeys Y D
    (∀ p ∈ J, (stock p).IsNestedIn F) ∧
    (∀ p ∈ J, ∀ j, ((stock p).lower j = F.lower j ∨ (reach : ℤ) ≤ (stock p).lower j - F.lower j) ∧
      ((stock p).upper j = F.upper j ∨ (reach : ℤ) ≤ F.upper j - (stock p).upper j)) ∧
    (∀ p ∈ J, ∀ j, (max 1 (wideNeutralCutoff (U := U)) : ℕ) ≤ (stock p).upper j - (stock p).lower j) ∧
    (∀ p ∈ J, V.attachedWideEmit Y D p = false → ∃ i j : Fin 3, i ≠ j ∧
      (M : ℤ) ∣ (stock p).upper i - (stock p).lower i ∧ (M : ℤ) ∣ (stock p).upper j - (stock p).lower j) := by
  intro F reach stock J
  let N := V.neutralWideCapGeometry_from_plan event
  have hExp := V.expansion.trans L.expansion_eq
  have hLook : max W.expansion (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse)) ≤ L.lookReach := by
    rw [hExp, L.lookReach_eq]
    exact max_le ((by omega : L.runExpansion ≤ L.capWidth + 4 * L.D.capCoarse + L.runExpansion).trans (le_max_left _ _))
      (le_max_right _ _)
  have hClear : reach + max W.expansion (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse)) ≤ clearance := by
    have h := L.wide_cap_clearance_full.trans V.clear
    dsimp only [reach]
    omega
  have hArrayNest (p : Fin D.count) : (arrayFootprint movie (D.atom p) U.scale).IsNestedIn V.grid.machine := by
    intro j
    have ha := V.wideCapArray_nested D p j
    have hg := V.grid.roomNested (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top) j
    exact ⟨hg.1.trans ha.1, ha.2.1, ha.2.2.trans hg.2.2⟩
  have hArrayWall (p : Fin D.count) (j : Fin 3) :
      (reach : ℤ) + 1 ≤ (arrayFootprint movie (D.atom p) U.scale).lower j - F.lower j ∧
        (reach : ℤ) + 1 ≤ F.upper j - (arrayFootprint movie (D.atom p) U.scale).upper j := by
    have hn := hArrayNest p j
    have hw := V.grid.wall j
    have hg : (reach : ℤ) + 1 ≤ L.machine.spatial.outerMargin := by
      have h := L.wide_cap_wall_full
      dsimp only [reach]
      exact_mod_cast (show L.wideCap.reach + 1 ≤ L.machine.spatial.outerMargin by omega)
    change F.lower j + (L.machine.spatial.outerMargin : ℤ) ≤ V.grid.machine.lower j ∧
      V.grid.machine.upper j + (L.machine.spatial.outerMargin : ℤ) ≤ F.upper j at hw
    omega
  have hMacroWidth : 0 < wideMacroSide (L := L) := by
    have h := L.cap_macro_width.2.2
    exact U.cap_aperture_pos.trans_le (((le_max_left _ _).trans U.cap_recoding_pad).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans h)))
  have hMacroShort (n j : Fin 3) (hn : j ≠ n) : (V.wideMacro n).lower j < (V.wideMacro n).upper j := by
    have h := V.macroBank.transverse_width ((), n) (Finset.mem_univ ()) j hn
    apply sub_pos.mp
    rw [h]
    exact Int.ofNat_lt.mpr hMacroWidth
  have hAmbientPos (j : Fin 3) : F.lower j < F.upper j := by
    have hj := hMacroShort (nextAxis j) j (nextAxis_ne j).symm
    have hn := (N.macro_box (nextAxis j)).nested j
    exact hn.1.trans_lt (hj.trans_le hn.2.2)
  have hF : ∀ p ∈ J, ∀ j, ((stock p).lower j < (stock p).upper j) ∧
      ((wideNeutralCutoff (U := U) : ℕ) : ℤ) ≤ (stock p).upper j - (stock p).lower j := by
    intro p hp j
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · have hP := Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp)
      have h := Y.wideNativeInner_fat V.geom reach p hP j
      exact ⟨sub_pos.mp ((Int.ofNat_lt.mpr U.early.minimum_pos).trans_le h),
        (Int.ofNat_le.mpr U.wide_cap_cutoff_physical).trans h⟩
    · refine ⟨?_, (N.macro_box n).minimum j⟩
      rcases eq_or_ne j n with rfl | he
      · change (V.wideMacro j).lower j < (V.wideMacro j).upper j
        rw [(N.macro_normal j).1, (N.macro_normal j).2]
        exact hAmbientPos j
      · exact hMacroShort n j he
    · have hRoom := V.grid.roomWidth (some event, true, r) j
      have hSide : (0 : ℤ) < L.machine.side := Int.ofNat_lt.mpr L.machine.sidePos
      refine ⟨?_, (N.event_box r).minimum j⟩
      change (V.grid.room (some event, true, r)).lower j - (L.cap.eventPadding : ℤ) <
        (V.grid.room (some event, true, r)).upper j + (L.cap.eventPadding : ℤ)
      omega
    · have h := V.wideCapArray_fat D p j
      exact ⟨sub_pos.mp ((Int.ofNat_lt.mpr U.scale_pos).trans_le h),
        (Int.ofNat_le.mpr U.wide_cap_cutoff_scale).trans h⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · exact (Y.wideNativeInner_nested V.geom reach p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp))).2
    · exact (N.macro_box n).nested
    · exact (N.event_box r).nested
    · intro j
      have r := hArrayNest p j
      have h := V.grid.nested j
      exact ⟨h.1.trans r.1, r.2.1, r.2.2.trans h.2.2⟩
  · intro p hp j
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · exact Y.wideNativeInner_walls V.geom reach hClear p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp)) j
    · exact (N.macro_box n).wall j
    · exact (N.event_box r).wall j
    · exact ⟨Or.inr (le_trans (by omega) (hArrayWall p j).1), Or.inr (le_trans (by omega) (hArrayWall p j).2)⟩
  · intro p hp j
    have h := hF p hp j
    rw [Nat.cast_max]
    exact max_le (show (1 : ℤ) ≤ (stock p).upper j - (stock p).lower j by have hp := h.1; omega) h.2
  · intro p hp he
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · exact Y.wideNativeInner_neutral (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp)) reach he
    · obtain ⟨i, j, hij, hi, hj, _, _⟩ := (N.macro_box n).periodic_short
      exact ⟨i, j, hij, hi, hj⟩
    · obtain ⟨i, j, hij, hi, hj, _, _⟩ := (N.event_box r).periodic_short
      exact ⟨i, j, hij, hi, hj⟩
    · cases he

theorem attachedWide_raw_pair {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays)
    (event : Fin (ActualOutsideMovieScalars.eventSlots K)) :
    (V.attachedWideKeys Y D : Set (V.AttachedWideOwner D)).Pairwise fun p q =>
      (V.attachedWideBounds Y D event false p).SeparatedBy (V.attachedWideBounds Y D event false q)
      (wideNeutralGap (L := L) : ℤ) := by
  let need := wideNeutralGap (L := L)
  let N := V.neutralWideCapGeometry_from_plan event
  let raw := V.attachedWideBounds Y D event false
  let J := V.attachedWideKeys Y D
  let old := max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse)
  have hExp := V.expansion.trans L.expansion_eq
  have hReach : max W.expansion old ≤ L.lookReach := by
    dsimp only [old]
    rw [hExp, L.lookReach_eq]
    exact max_le ((by omega : L.runExpansion ≤ L.capWidth + 4 * L.D.capCoarse + L.runExpansion).trans (le_max_left _ _))
      (le_max_right _ _)
  have hNat : (Y.wideNativeKeys : Set ι).Pairwise fun p q => (Y.wideNativeBase p).SeparatedBy (Y.wideNativeBase q) (need : ℤ) := by
    have hTime := T.crossing_width_le
    rw [V.recoding] at hTime
    have hTop := V.top_lt.le
    have hBig := L.wide_cap_crossing_clearance.trans V.clear
    have hGap := L.wide_cap_clearance_full.trans V.clear
    apply Y.wideNativeBase_pair V.geom U.early.minimum_pos U.bottom_pos (U.cap_top_pos.trans_le (U.cap_top.trans V.top_le)) _ _ V.separated
    · exact Int.ofNat_le.mpr (by omega)
    · change need + 2 * max W.expansion old ≤ clearance
      dsimp only [need, wideNeutralGap]
      omega
  have hEnlarge {F : HalfOpenLatticeBox 3} (p : ι)
      (h : F.SeparatedBy (projectedLatticeBox (W.physicalBox p) movie) ((need + old : ℕ) : ℤ)) :
      F.SeparatedBy (Y.wideNativeBase p) (need : ℤ) := by
    apply HalfOpenLatticeBox.SeparatedBy.expanded_both
      (show F.SeparatedBy (projectedLatticeBox (W.physicalBox p) movie) ((need : ℤ) + 0 + (old : ℤ)) by push_cast at h; simpa only [add_zero] using h)
      (fun j => by simp) (Y.wideNativeBase_growth_physical p)
  have hBank (p : ι) (hp : p ∈ Y.wideNativeKeys) (n : Fin 3) :
      (Y.wideNativeBase p).SeparatedBy (V.wideMacro n) (need : ℤ) := by
    have hSep := V.macroBank.clears_obstacles ((), n) (Finset.mem_univ _) (.inl p)
      (Finset.inl_mem_disjSum.mpr (Y.wideNativeKeys_subset hp))
    change (V.wideMacro n).SeparatedBy (projectedLatticeBox (W.physicalBox p) movie) _ at hSep
    have hL := L.wide_cap_bank_gap
    exact (hEnlarge p (hSep.lower_gap (Int.ofNat_le.mpr (by dsimp only [need, wideNeutralGap]; omega)))).symm
  have hMachine (p : ι) (hp : p ∈ Y.wideNativeKeys) : (Y.wideNativeBase p).SeparatedBy V.grid.machine (need : ℤ) := by
    have hSep := V.grid.originalAvoid p (Y.wideNativeKeys_subset hp)
    have hL := L.wide_cap_reserve_full
    exact (hEnlarge p (hSep.lower_gap (Int.ofNat_le.mpr (by dsimp only [need, wideNeutralGap]; omega)))).symm
  have hArray (p : Fin D.count) : (arrayFootprint movie (D.atom p) U.scale).IsNestedIn V.grid.machine := by
    intro j
    have ha := V.wideCapArray_nested D p j
    have hg := V.grid.roomNested (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top) j
    exact ⟨hg.1.trans ha.1, ha.2.1, ha.2.2.trans hg.2.2⟩
  have hSub {F E E' : HalfOpenLatticeBox 3} (h : F.SeparatedBy E (need : ℤ)) (hn : E'.IsNestedIn E) :
      F.SeparatedBy E' (need : ℤ) := (h.symm.subbox_left hn).symm
  have hArrayPair : Pairwise fun p q : Fin D.count => (arrayFootprint movie (D.atom p) U.scale).SeparatedBy
        (arrayFootprint movie (D.atom q) U.scale) (need : ℤ) := by
    intro p q hne
    have hg : (need : ℤ) ≤ L.wideCap.arrayGap := Int.ofNat_le.mpr L.wide_cap_array_pair
    rcases lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hl | hr
    · exact ⟨0, Or.inl (by have h := D.ordered p q hl 0; omega)⟩
    · exact ⟨0, Or.inr (by have h := D.ordered q p hr 0; omega)⟩
  have hCross (p : ι) (hp : p ∈ Y.wideNativeKeys) (q : V.AttachedWideOwner D) :
      q ∈ J → q ≠ .inl (.inl p) → (Y.wideNativeBase p).SeparatedBy (raw q) (need : ℤ) := by
    intro h hneq
    rcases q with ⟨q | n⟩ | ⟨r | q⟩
    · exact hNat hp (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp h)) (fun e => hneq (e ▸ rfl))
    · exact hBank p hp n
    · exact hSub (hMachine p hp) (N.event_nested r)
    · exact hSub (hMachine p hp) (hArray q)
  intro p hp q hq hn
  rcases p with ⟨p | n⟩ | ⟨r | p⟩
  · exact hCross p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp)) q hq hn.symm
  · rcases q with ⟨q | m⟩ | ⟨s | q⟩
    · exact HalfOpenLatticeBox.SeparatedBy.symm (hCross q (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hq)) _ hp (by intro e; cases e))
    · exact N.macro_pair (fun he => hn (he ▸ rfl))
    · exact N.macro_event n s
    · exact hSub (N.macro_cap n) (V.wideCapArray_nested D q)
  · rcases q with ⟨q | n⟩ | ⟨s | q⟩
    · exact HalfOpenLatticeBox.SeparatedBy.symm (hCross q (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hq)) _ hp (by intro e; cases e))
    · exact (N.macro_event n r).symm
    · exact N.event_pair (fun he => hn (he ▸ rfl))
    · exact hSub (N.cap_event r).symm (V.wideCapArray_nested D q)
  · rcases q with ⟨q | n⟩ | ⟨r | q⟩
    · exact HalfOpenLatticeBox.SeparatedBy.symm (hCross q (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hq)) _ hp (by intro e; cases e))
    · exact (hSub (N.macro_cap n) (V.wideCapArray_nested D p)).symm
    · exact (hSub (N.cap_event r).symm (V.wideCapArray_nested D p)).symm
    · exact hArrayPair (fun he => hn (he ▸ rfl))

theorem attachedWide_exists_roster {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays)
    (event : Fin (ActualOutsideMovieScalars.eventSlots K)) :
    ∃ C : V.AttachedWideRoster Y D event,
      ((V.attachedWideKeys Y D : Set (V.AttachedWideOwner D)).Pairwise fun p q =>
        (C.outer p).SeparatedBy (C.outer q) ((max L.wideCap.pairGap L.cap.space : ℕ) : ℤ)) ∧
      (∀ p ∈ V.attachedWideKeys Y D, NonspanningTwo (projectedLatticeBox A movie) (C.outer p)) := by
  let J := V.attachedWideKeys Y D
  let F := projectedLatticeBox A movie
  let X := V.attachedWideBounds Y D event true
  let raw := V.attachedWideBounds Y D event false
  let N := V.neutralWideCapGeometry_from_plan event
  let reach := L.wideCap.reach
  let budget := capWideLevelBound (capRosterCount (K := K) (M := M)) L.D.capArrays
  have hCount := V.attachedWideKeys_card Y D
  have hNum (j : Fin 3) : (capFixedEnds F j).card + 2 * J.card ≤ budget := by
    dsimp only [capFixedEnds]
    have h := Finset.card_insert_le (F.lower j) ({F.upper j} : Finset ℤ)
    simp only [Finset.card_singleton] at h
    dsimp only [budget, capWideLevelBound, J]
    omega
  have hAmbient (j : Fin 3) : (2 * (reach + L.lookReach) + B0 + L.runExpansion + L.wideCap.spacing + 2 * L.cap.space : ℕ) ≤
      F.upper j - F.lower j := by
    exact (Int.ofNat_le.mpr (L.wide_cap_ambient_full.trans (L.machine.scheduleAmbient.trans V.size_le))).trans (V.ambient (movie.succAbove j))
  have hFixed (j : Fin 3) : F.lower j ∈ capFixedEnds F j ∧ F.upper j ∈ capFixedEnds F j := by simp [capFixedEnds]
  have hFixedGap (j : Fin 3) : ∀ x ∈ capFixedEnds F j, ∀ y ∈ capFixedEnds F j, x < y →
      (L.wideCap.spacing : ℤ) ≤ y - x := by
    intro x hx y hy hxy
    simp only [capFixedEnds, Finset.mem_insert, Finset.mem_singleton] at hx hy
    have h := hAmbient j
    push_cast at h
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  have hReach : reach = L.wideCap.collarMargin + endpointAvoidanceWidth budget M L.wideCap.spacing := by
    dsimp only [reach, budget]
    rw [L.wideCap_eq]
    rfl
  obtain ⟨hNest, hWalls, _, _⟩ := V.attachedWide_inner_geometry Y D event
  obtain ⟨C⟩ := exists_spacedPeriodicEnclosureRoster J F X (capFixedEnds F) M L.wideCap.collarMargin
    L.wideCap.spacing budget M.pos hNum hFixedGap hFixed hNest (by rw [← hReach]; exact hWalls)
  have hGrow (p : V.AttachedWideOwner D) (hp : p ∈ J) (j : Fin 3) :
      (raw p).lower j - (C.outer p).lower j ≤ (reach : ℤ) ∧
        (C.outer p).upper j - (raw p).upper j ≤ (reach : ℤ) := by
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · exact V.attachedWideRosters_nativeGrowth C p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp)) j
    · rw [hReach]
      exact C.growth _ hp j
    · rw [hReach]
      exact C.growth _ hp j
    · rw [hReach]
      exact C.growth _ hp j
  have hPair : (J : Set (V.AttachedWideOwner D)).Pairwise fun p q => (C.outer p).SeparatedBy (C.outer q)
      ((max L.wideCap.pairGap L.cap.space : ℕ) : ℤ) := by
    intro p hp q hq hne
    have h := V.attachedWide_raw_pair Y D event hp hq hne
    have hh : ((max L.wideCap.pairGap L.cap.space : ℕ) : ℤ) + (reach : ℤ) + (reach : ℤ) = (wideNeutralGap (L := L) : ℤ) := by
      dsimp only [reach, wideNeutralGap]
      push_cast
      omega
    exact HalfOpenLatticeBox.SeparatedBy.expanded_both (hh.symm ▸ h) (hGrow p hp) (hGrow q hq)
  have hShort (p : V.AttachedWideOwner D) (hp : p ∈ J) (i j : Fin 3) (hij : i ≠ j)
      (hi : (raw p).upper i - (raw p).lower i + 2 * (reach : ℤ) < F.upper i - F.lower i)
      (hj : (raw p).upper j - (raw p).lower j + 2 * (reach : ℤ) < F.upper j - F.lower j) :
      NonspanningTwo F (C.outer p) := by
    have ho (k : Fin 3) (hk : (raw p).upper k - (raw p).lower k + 2 * (reach : ℤ) < F.upper k - F.lower k) :
        F.lower k < (C.outer p).lower k ∨ (C.outer p).upper k < F.upper k := by
      have hG := hGrow p hp k
      have hn := (C.enclosed p hp).2 k
      omega
    exact ⟨i, j, hij, ho i hi, ho j hj⟩
  have hAway {p : V.AttachedWideOwner D} (hp : p ∈ J) (hn : (raw p).IsNestedIn V.grid.machine) :
      NonspanningTwo F (C.outer p) := by
    have hw (j : Fin 3) : F.lower j < (C.outer p).lower j := by
      have hW := V.grid.wall j
      have h := hGrow p hp j
      have hN := hn j
      have hm : (reach : ℤ) + 1 ≤ L.machine.spatial.outerMargin := by
        have hh := L.wide_cap_wall_full
        dsimp only [reach]
        exact_mod_cast (show L.wideCap.reach + 1 ≤ L.machine.spatial.outerMargin by omega)
      change F.lower j + (L.machine.spatial.outerMargin : ℤ) ≤ V.grid.machine.lower j ∧ _ at hW
      omega
    exact ⟨0, 1, by decide, Or.inl (hw 0), Or.inl (hw 1)⟩
  refine ⟨C, hPair, ?_⟩
  intro p hp
  rcases p with ⟨p | n⟩ | ⟨r | p⟩
  · have hKey := Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp)
    have hEx := V.expansion.trans L.expansion_eq
    have hL := L.lookReach_eq
    have hReachL : max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse) ≤ L.lookReach := by
      rw [hEx, hL]
      exact le_max_right _ _
    have hSpacing : 0 < L.wideCap.spacing := by
      rw [L.wideCap_eq]
      exact Nat.mul_pos (by omega) (Nat.zero_lt_of_lt (Nat.lt_add_of_pos_right M.pos))
    apply Y.wideNativeOuter_nonspanning V.geom reach p hKey _ (C.enclosed _ hp).2 (hGrow _ hp)
    intro j
    have hA := hAmbient j
    have hExp : (W.expansion : ℤ) = (L.runExpansion : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) hEx
    have hLook : (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse) : ℕ) ≤ (L.lookReach : ℤ) :=
      Int.ofNat_le.mpr hReachL
    have hStrict : (0 : ℤ) < L.wideCap.spacing := Int.natCast_pos.mpr hSpacing
    change _ < F.upper j - F.lower j
    push_cast at hA
    omega
  · obtain ⟨i, j, hij, _, _, hi, hj⟩ := (N.macro_box n).periodic_short
    exact hShort _ hp i j hij hi hj
  · exact hAway hp (N.event_nested r)
  · apply hAway hp
    intro j
    have ha := V.wideCapArray_nested D p j
    have hg := V.grid.roomNested (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top) j
    exact ⟨hg.1.trans ha.1, ha.2.1, ha.2.2.trans hg.2.2⟩

theorem attachedWide_stock_restoration {T : UpperCapRecodingWindow S} (Y : V.AttachedCapLook T) (D : V.WideCapArrays)
    (event : Fin (ActualOutsideMovieScalars.eventSlots K)) (C : V.AttachedWideRoster Y D event)
    (hPair : (V.attachedWideKeys Y D : Set (V.AttachedWideOwner D)).Pairwise fun p q =>
      (C.outer p).SeparatedBy (C.outer q) ((max L.wideCap.pairGap L.cap.space : ℕ) : ℤ)) :
    let J := V.attachedWideKeys Y D
    let F := projectedLatticeBox A movie
    let stock := V.attachedWideBounds Y D event true
    let reserved := (Y.owners.biUnion (fun p => (Y.footprint p).finsetCells)) ∪ D.boundary.footprintSupport
    reserved ⊆ J.biUnion (fun p => (stock p).finsetCells) ∧
    finiteRegionCharge (periodPalette M) (F.finsetCells \ J.biUnion (fun p => (stock p).finsetCells)) = 0 ∧
    FiniteRegionTiling P (extrudedRegion movie (A.upper movie - (top : ℤ)) top
      ((J.biUnion (fun p => (stock p).finsetCells)) \ reserved)) := by
  intro J F stock reserved
  let start := A.upper movie - (top : ℤ)
  let body := V.attachedWideRemoved Y D
  let N := V.neutralWideCapGeometry_from_plan event
  let cutoff := (U.palette_twoAxis.exists_positive_twoPeriodicCapAnnulus_four M U.palette_period).choose
  have hTime : cutoff ≤ top := (le_max_right _ _).trans (U.wide_cap_cutoff_top.trans V.top_le)
  have hMin : cutoff ≤ U.early.minimum := (le_max_right _ _).trans U.wide_cap_cutoff_physical
  have hPosNeutral {Q : HalfOpenLatticeBox 3} (box : NeutralCapBoxGeometry M F Q L.wideCap.reach (wideNeutralCutoff (U := U))) :
      FiniteRegionTiling P (extrudedRegion movie start top Q.finsetCells) := by
    obtain ⟨i, j, hij, hi, hj, _, _⟩ := box.periodic_short
    exact U.palette_twoAxis.positive_twoPeriodicCapBox_at_annulusCutoff_four M U.palette_period movie start top Q i j hij
      hTime (fun k => (Int.ofNat_le.mpr (le_max_right _ _)).trans (box.minimum k)) hi hj
  have hSub (p : V.AttachedWideOwner D) (hp : p ∈ J) : body p ⊆ (stock p).finsetCells := by
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · exact Y.wideNativeRemoved_subset V.geom L.wideCap.reach p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp))
    · exact Finset.empty_subset _
    · exact Finset.empty_subset _
    · exact Finset.Subset.rfl
  have hPart (p : V.AttachedWideOwner D) (hp : p ∈ J) :
      FiniteRegionTiling P (extrudedRegion movie start top ((stock p).finsetCells \ body p)) ∧
      finiteRegionCharge (periodPalette M) ((stock p).finsetCells \ body p) = 0 := by
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · exact Y.wideNativeRest_positive_charge V.geom U.palette_twoAxis U.palette_period L.wideCap.reach start top
        hTime hMin p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp))
    · simpa only [stock, body, attachedWideBounds, attachedWideRemoved, Finset.sdiff_empty] using
        And.intro (hPosNeutral (N.macro_box n)) (N.macro_box n).period_charge
    · simpa only [stock, body, attachedWideBounds, attachedWideRemoved, Finset.sdiff_empty] using
        And.intro (hPosNeutral (N.event_box r)) (N.event_box r).period_charge
    · change FiniteRegionTiling P (extrudedRegion movie start top ((arrayFootprint movie (D.atom p) U.scale).finsetCells \
        (arrayFootprint movie (D.atom p) U.scale).finsetCells)) ∧ _
      have hEmpty : extrudedRegion movie start top ∅ = ∅ := by
        ext u
        simp [mem_extrudedRegion]
      simp only [stock, body, attachedWideBounds, attachedWideRemoved, Finset.sdiff_self, hEmpty]
      exact ⟨FiniteRegionTiling.empty P, by simp [finiteRegionCharge]⟩
  have hUnion : J.biUnion body = reserved := V.attachedWideRemoved_union Y D
  have hInitial : finiteRegionCharge (periodPalette M) (F.finsetCells \ J.biUnion body) = 0 := by
    rw [hUnion]
    change finiteRegionCharge (periodPalette M) (F.finsetCells \ ((Y.owners.biUnion fun p => (Y.footprint p).finsetCells) ∪ _)) = 0
    rw [show (Y.owners.biUnion fun p => (Y.footprint p).finsetCells) = _ from Y.physical_exact]
    have hSet : F.finsetCells \ ((W.upperCapOwners.biUnion fun p => (V.nativeCap.footprint p).finsetCells) ∪ D.boundary.footprintSupport) =
        (F.finsetCells \ W.upperCapOwners.biUnion (fun p => (V.nativeCap.footprint p).finsetCells)) \ D.boundary.footprintSupport := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    exact hSet.symm ▸ D.neutral_complement
  have hApart : (J : Set (V.AttachedWideOwner D)).PairwiseDisjoint fun p => (stock p).finsetCells := by
    intro p hp q hq hne
    have h : (C.outer p).SeparatedBy (C.outer q) ((max L.wideCap.pairGap L.cap.space : ℕ) : ℤ) := hPair hp hq hne
    exact (h.disjoint_finsetCells (Int.natCast_nonneg _)).mono (C.enclosed p hp).1.finsetCells_subset
      (C.enclosed q hq).1.finsetCells_subset
  obtain ⟨hCharge, hPositive⟩ := capStock_corePeriod_and_restoration M J F.finsetCells (fun p => (stock p).finsetCells) body hApart hSub
    (fun p hp => ((C.enclosed p hp).1.finsetCells_subset.trans (C.enclosed p hp).2.finsetCells_subset)) movie start top
    hInitial (fun p hp => (hPart p hp).2) (fun p hp => (hPart p hp).1)
  rw [hUnion] at hPositive
  refine ⟨?_, hCharge, hPositive⟩
  rw [← hUnion]
  exact Finset.biUnion_subset.mpr (fun p hp =>
    (hSub p hp).trans (Finset.subset_biUnion_of_mem (fun q => (stock q).finsetCells) hp))

theorem exists_positiveAttachedOutwardCap (T : UpperCapRecodingWindow S)
    (event : Fin (ActualOutsideMovieScalars.eventSlots K)) : Nonempty (V.PositiveOutwardCap T (some event)) := by
  obtain ⟨Y⟩ := V.lookahead T
  obtain ⟨D⟩ := V.exists_wideCapArrays
  let F := projectedLatticeBox A movie
  let J := V.attachedWideKeys Y D
  let stock := V.attachedWideBounds Y D event true
  let emit := V.attachedWideEmit Y D
  let reserved := (Y.owners.biUnion (fun p => (Y.footprint p).finsetCells)) ∪ D.boundary.footprintSupport
  obtain ⟨C, hPair, hSpan⟩ := V.attachedWide_exists_roster Y D event
  obtain ⟨hNest, hWall, hStock, hNeutral⟩ := V.attachedWide_inner_geometry Y D event
  obtain ⟨hReserved, hCharge, hPositive⟩ := V.attachedWide_stock_restoration Y D event C hPair
  have hEmitRegular {p : ι} (he : emit (.inl (.inl p)) = true) : (kind p).isBaseRun = false := by
    have h : p ∈ Y.wideActive ∧ (kind p).isBaseRun = false := of_decide_eq_true he
    exact h.2
  have hWidth (p : V.AttachedWideOwner D) (hp : p ∈ J) (he : emit p = true) (j : Fin 3) :
      (min U.early.minimum U.scale : ℕ) ≤ (stock p).upper j - (stock p).lower j := by
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · exact (Int.ofNat_le.mpr (min_le_left _ _)).trans (Y.wideNativeInner_fat V.geom L.wideCap.reach p
        (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp)) j)
    · cases he
    · cases he
    · exact (Int.ofNat_le.mpr (min_le_right _ _)).trans (V.wideCapArray_fat D p j)
  have hEmittingWall (p : V.AttachedWideOwner D) (hp : p ∈ J) (he : emit p = true) (j : Fin 3) :
      (U.cap.capPad : ℤ) ≤ (stock p).upper j - (stock p).lower j :=
    (Int.ofNat_le.mpr (le_min U.wide_cap_pad_physical U.wide_cap_pad_scale)).trans (hWidth p hp he j)
  have hThin (p : V.AttachedWideOwner D) (hp : p ∈ J) (he : emit p = true) (j : Fin 3) :
      (2 * max U.cap.capGuard U.cap.aperture : ℕ) + 2 * (U.cap.aperture : ℤ) + 2 * (M : ℤ) ≤
        (stock p).upper j - (stock p).lower j := by
    have h := (Int.ofNat_le.mpr (le_min U.wide_cap_physical U.wide_cap_scale)).trans (hWidth p hp he j)
    exact_mod_cast h
  have hUnpin (p : V.AttachedWideOwner D) (hp : p ∈ J) (he : emit p = true) (j : Fin 3) :
      (stock p).lower j ≠ F.lower j ∨ (stock p).upper j ≠ F.upper j := by
    rcases p with ⟨p | n⟩ | ⟨r | p⟩
    · have hr := hEmitRegular he
      have hInner : Y.wideNativeInner L.wideCap.reach p = Y.wideNativeBase p := by
        cases h : kind p with
        | bounded | movieLong => simp [UpperCapLookahead.wideNativeInner, h]
        | baseRun a ha => simp [h, DirectionalHoleKind.isBaseRun] at hr
      have hs := Y.wideNativeBase_regular_short V.geom p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp)) hr j
      have hExp := V.expansion.trans L.expansion_eq
      have hReach := L.lookReach_eq
      have hBound : (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse) : ℕ) ≤ (L.lookReach : ℤ) := by
        exact Int.ofNat_le.mpr (by rw [hExp, hReach]; exact le_max_right _ _)
      have hA := L.wide_cap_ambient_full.trans (L.machine.scheduleAmbient.trans V.size_le)
      have hWide := (Int.ofNat_le.mpr hA).trans (V.ambient (movie.succAbove j))
      have hStrict : 0 < L.wideCap.spacing := by
        rw [L.wideCap_eq]
        exact Nat.mul_pos (by omega) (Nat.zero_lt_of_lt (Nat.lt_add_of_pos_right M.pos))
      have hStrictZ : (0 : ℤ) < L.wideCap.spacing := Int.natCast_pos.mpr hStrict
      change (Y.wideNativeInner L.wideCap.reach p).lower j ≠ F.lower j ∨
        (Y.wideNativeInner L.wideCap.reach p).upper j ≠ F.upper j
      rw [hInner]
      push_cast at hWide
      change _ ≤ F.upper j - F.lower j at hWide
      by_contra! hn
      omega
    · cases he
    · cases he
    · have ha := V.wideCapArray_nested D p j
      have hg := V.grid.roomNested (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top) j
      have hLower : V.grid.machine.lower j ≤ (arrayFootprint movie (D.atom p) U.scale).lower j := hg.1.trans ha.1
      have hw := V.grid.wall j
      have hMargin : (0 : ℤ) < L.machine.spatial.outerMargin :=
        Int.ofNat_lt.mpr ((Nat.succ_pos _).trans_le L.wide_cap_wall_full)
      change F.lower j + (L.machine.spatial.outerMargin : ℤ) ≤ V.grid.machine.lower j ∧ _ at hw
      exact Or.inl (by change (arrayFootprint movie (D.atom p) U.scale).lower j ≠ F.lower j; omega)
  have hFace (p : V.AttachedWideOwner D) (hp : p ∈ J) (he : emit p = true) (j : Fin 3) :
      ∃ b : Bool, (j, b) ∈ availableFaces (C.outer p) (stock p) := by
    have hShoulder : (0 : ℤ) < L.wideCap.collarMargin := by
      exact Int.natCast_pos.mpr ((Nat.mul_pos (by decide : 0 < 4) M.pos).trans_le
        ((Nat.le_add_left _ _).trans L.wide_cap_collar_stock))
    rcases hUnpin p hp he j with hl | hu
    · refine ⟨false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      change (C.outer p).lower j < (stock p).lower j
      have h := (C.lower_pad p hp j).resolve_left (fun hs => hl hs.2)
      change (L.wideCap.collarMargin : ℤ) ≤ (stock p).lower j - (C.outer p).lower j ∧ _ at h
      omega
    · refine ⟨true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      change (stock p).upper j < (C.outer p).upper j
      have h := (C.upper_pad p hp j).resolve_left (fun hs => hu hs.2)
      change (L.wideCap.collarMargin : ℤ) ≤ (C.outer p).upper j - (stock p).upper j ∧ _ at h
      omega
  obtain ⟨Q, _⟩ := V.exists_positiveCapCatalogue_of_roster J stock C emit (V.attachedWideKeys_card Y D)
    hStock hEmittingWall hThin hFace hNeutral hSpan hPair hCharge reserved hReserved hPositive
  have hArrayPhysical : Disjoint D.boundary.footprintSupport (Y.owners.biUnion fun p => (Y.footprint p).finsetCells) := by
    rw [show (Y.owners.biUnion fun p => (Y.footprint p).finsetCells) = _ from Y.physical_exact]
    exact Finset.disjoint_left.mpr (fun _ hu hv => (Finset.mem_sdiff.mp (D.subset_core hu)).2 hv)
  refine V.exists_positiveOutward_from_spacedCatalogue T (some event) Y D J stock Q L.cap_array_budget hArrayPhysical ?_ ?_ ?_ ?_ ?_
  · intro p hp
    let q : ι := Sum.elim id id p
    have hAct := W.upperCapOwners_mem p hp
    have hKey : q ∈ Y.wideNativeKeys := Finset.mem_union_left _ hAct
    refine ⟨.inl (.inl q), Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hKey), ?_⟩
    have hn := (Y.wideNativeInner_nested V.geom L.wideCap.reach q hKey).1
    rw [Y.wideNativeActive_exact q hAct] at hn
    exact hn
  · intro p _
    let q := Y.wideOwnerMap p.val
    have hKey := Y.wideOwnerMap_mem p.val p.property
    refine ⟨.inl (.inl q), Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hKey), ?_⟩
    intro j
    have hExp := V.expansion.trans L.expansion_eq
    have ha : L.capWidth + 4 * L.D.capCoarse + W.expansion ≤ L.lookReach := by
      rw [hExp, L.lookReach_eq]
      exact le_max_left _ _
    have hc : max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse) ≤ L.lookReach := by
      rw [hExp, L.lookReach_eq]
      exact le_max_right _ _
    have h := Y.wideOwnerMap_growth ha hc p.val p.property j
    have hs := (Y.wideNativeOriginal_nested V.geom q hKey).1 j
    have hi := (Y.wideNativeInner_nested V.geom L.wideCap.reach q hKey).1 j
    change (Y.wideNativeInner L.wideCap.reach q).lower j - (Y.chart.outer p.val).lower j ≤ (L.lookReach : ℤ) ∧
      (Y.chart.outer p.val).upper j - (Y.wideNativeInner L.wideCap.reach q).upper j ≤ (L.lookReach : ℤ)
    change (projectedLatticeBox (B q) movie).lower j - (Y.chart.outer p.val).lower j ≤ _ ∧
      (Y.chart.outer p.val).upper j - (projectedLatticeBox (B q) movie).upper j ≤ _ at h
    omega
  · intro p hp
    obtain ⟨q, he⟩ := D.exhaust p hp
    refine ⟨.inr (.inr q), Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)), ?_⟩
    rw [he]
    exact fun j => ⟨le_rfl, arrayFootprint_ordered _ _ _ _, le_rfl⟩
  · intro j
    refine ⟨.inl (.inr j), Finset.inl_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)), ?_⟩
    exact fun k => ⟨le_rfl, ((C.enclosed _ (Finset.inl_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)))).1 k).2.1, le_rfl⟩
  · intro event' he r
    cases he
    refine ⟨.inr (.inl r), Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)), ?_⟩
    exact fun k => ⟨le_rfl, ((C.enclosed _ (Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)))).1 k).2.1, le_rfl⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
