import Theorems.RectangleTilingsRealizedUpperCapLookahead
import Theorems.RectangleTilingsCapNeutralNormalClamp
import Theorems.RectangleTilingsRealizedPhysicalGeometry
import Theorems.RectangleTilingsCommonTransportBlocks

/-! The wide roof reserves the original active columns and the complete
lookahead of absent owners. Regular lookahead prisms are neutral, and an
absent run can use its actual periodic wrapper before late expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {T : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  (Y : UpperCapLookahead X T regularGuard lookWidth lookReach)

abbrev wideActive (_Y : UpperCapLookahead X T regularGuard lookWidth lookReach) := physicalCapInventory I A B movie true

abbrev wideCross (_Y : UpperCapLookahead X T regularGuard lookWidth lookReach) :=
  capLookaheadInventory I A B movie T.crossing true

def wideNativeKeys := Y.wideActive ∪ Y.wideCross

def wideNativeEmits (p : ι) : Bool := decide (p ∈ Y.wideActive ∧ (kind p).isBaseRun = false)

def wideNativeBase (p : ι) : HalfOpenLatticeBox 3 :=
  if p ∈ Y.wideCross ∧ (kind p).isBaseRun = false then Y.outer p else projectedLatticeBox (W.physicalBox p) movie

def wideNativeInner (reach : ℕ) (p : ι) : HalfOpenLatticeBox 3 :=
  match kind p with
  | .baseRun _ hj => (projectedLatticeBox A movie).capNeutralNormalClamp (Y.wideNativeBase p)
      (Classical.choose (Fin.exists_succAbove_eq hj)) reach
  | _ => Y.wideNativeBase p

theorem wideNativeKeys_subset : Y.wideNativeKeys ⊆ I := by
  intro p hp
  rcases Finset.mem_union.mp hp with ha | hc
  · exact ((mem_physicalCapInventory I A B movie true p).mp ha).1
  · exact ((mem_physicalMovieBandInventory I B movie T.crossing p).mp
      ((@Finset.mem_sdiff ι (Classical.decEq ι) _ _ _).mp hc).1).1

theorem wideNativeKeys_card : Y.wideNativeKeys.card ≤ I.card := Finset.card_le_card Y.wideNativeKeys_subset

theorem wideNativeOriginal_nested {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (p : ι) (hp : p ∈ Y.wideNativeKeys) :
    (projectedLatticeBox (B p) movie).IsNestedIn (Y.wideNativeBase p) ∧
      (Y.wideNativeBase p).IsNestedIn (projectedLatticeBox A movie) := by
  let hI := Y.wideNativeKeys_subset hp
  have hPhysical : (B p).IsNestedIn (W.physicalBox p) :=
    W.original_nested_physicalBox p (fun j => ((geom p hI).nested j).2.1)
  unfold wideNativeBase
  split_ifs with hc
  · refine ⟨?_, (Y.extent p hc.1).nested⟩
    intro j
    have hp := hPhysical (movie.succAbove j)
    have he := Y.contains_physical p hc.1 j
    have hu := (Y.extent p hc.1).contains j
    exact ⟨hu.1.trans (he.1.trans hp.1), hp.2.1, hp.2.2.trans (he.2.2.trans hu.2.2)⟩
  · exact ⟨fun j => hPhysical (movie.succAbove j),
      fun j => W.physicalBox_nested (fun q hq => (geom q hq).nested) p hI (movie.succAbove j)⟩

theorem wideNativeBase_growth {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (p : ι) (hp : p ∈ Y.wideNativeKeys) (j : Fin 3) :
    let F := projectedLatticeBox (B p) movie
    let Z := Y.wideNativeBase p
    F.lower j - Z.lower j ≤ (max W.expansion lookReach : ℕ) ∧
      Z.upper j - F.upper j ≤ (max W.expansion lookReach : ℕ) := by
  dsimp only [wideNativeBase]
  split_ifs with hc
  · exact ⟨(Y.extent p hc.1).growth j |>.1.trans (Int.ofNat_le.mpr (le_max_right _ _)),
      (Y.extent p hc.1).growth j |>.2.trans (Int.ofNat_le.mpr (le_max_right _ _))⟩
  · cases h : (kind p).isBaseRun
    · rw [W.physicalBox_eq_native p h]
      constructor <;> omega
    · let r : PhysicalRunIndex I kind := ⟨p, Y.wideNativeKeys_subset hp, h⟩
      rw [W.physicalBox_eq_run r]
      have he := (W.runFootprint r).geometry.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)
      exact ⟨he.1.trans (Int.ofNat_le.mpr (le_max_left _ _)), he.2.trans (Int.ofNat_le.mpr (le_max_left _ _))⟩

theorem wideNativeActive_exact (p : ι) (hp : p ∈ Y.wideActive) :
    Y.wideNativeBase p = projectedLatticeBox (W.physicalBox p) movie := by
  have hn : p ∉ Y.wideCross := fun he => ((@Finset.mem_sdiff ι (Classical.decEq ι) _ _ _).mp he).2 hp
  simp [wideNativeBase, hn]

theorem wideNativeBase_pair {minimum bound clearance reserve : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hMinimum : 0 < minimum) (hBottom : 0 < bottom) (hTop : 0 < top)
    (hBand : ((T.crossing.width + bottom + top : ℕ) : ℤ) ≤ (clearance : ℤ))
    (hGap : reserve + 2 * max W.expansion lookReach ≤ clearance)
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) :
    (Y.wideNativeKeys : Set ι).Pairwise fun p q => (Y.wideNativeBase p).SeparatedBy (Y.wideNativeBase q) (reserve : ℤ) := by
  let V := attachedMovieBand A movie bottom top T.crossing
  have hpick (p : ι) (hp : p ∈ Y.wideNativeKeys) : p ∈ physicalMovieBandInventory I B movie V := by
    rcases Finset.mem_union.mp hp with ha | hl
    · exact mem_attachedMovieBand_of_cap I A B movie bottom top T.crossing true hBottom hTop rfl ha
        (sub_pos.mp ((Int.ofNat_lt.mpr hMinimum).trans_le ((geom p (Y.wideNativeKeys_subset hp)).minimum_width movie)))
    · exact mem_attachedMovieBand_of_band I A B movie bottom top T.crossing
        ((@Finset.mem_sdiff ι (Classical.decEq ι) _ _ _).mp hl).1
  have hWidth : V.upper - V.lower ≤ (clearance : ℤ) :=
    (runBand_width A movie bottom top T.crossing).trans hBand
  intro p hp q hq hne
  have h := physicalMovieBandInventory_projected_separation I B movie V clearance hWidth hSep
    (hpick p hp) (hpick q hq) hne
  have hGap' : (reserve : ℤ) + (max W.expansion lookReach : ℕ) + (max W.expansion lookReach : ℕ) ≤ clearance := by
    exact_mod_cast (show reserve + max W.expansion lookReach + max W.expansion lookReach ≤ clearance by omega)
  exact (h.lower_gap hGap').expanded_both (Y.wideNativeBase_growth geom p hp) (Y.wideNativeBase_growth geom q hq)

theorem wideNativeBase_run {p : ι} (hp : p ∈ Y.wideNativeKeys) (h : (kind p).isBaseRun = true) :
    Y.wideNativeBase p = projectedLatticeBox (W.runFootprint ⟨p, Y.wideNativeKeys_subset hp, h⟩).reserve movie := by
  have hne : (kind p).isBaseRun ≠ false := by rw [h]; decide
  rw [wideNativeBase, if_neg (fun hs => hne hs.2), W.physicalBox_eq_run ⟨p, Y.wideNativeKeys_subset hp, h⟩]
  rfl

theorem wideNativeBase_growth_physical (p : ι) (j : Fin 3) :
    let F := projectedLatticeBox (W.physicalBox p) movie
    let Z := Y.wideNativeBase p
    F.lower j - Z.lower j ≤ (lookReach : ℤ) ∧ Z.upper j - F.upper j ≤ (lookReach : ℤ) := by
  dsimp only [wideNativeBase]
  split_ifs with he
  · rw [W.physicalBox_eq_native p he.2]
    exact (Y.extent p he.1).growth j
  · constructor <;> omega

theorem wideNativeBase_regular_short {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (p : ι) (hp : p ∈ Y.wideNativeKeys) (h : (kind p).isBaseRun = false) (j : Fin 3) :
    (Y.wideNativeBase p).upper j - (Y.wideNativeBase p).lower j ≤ (bound : ℤ) + 2 * (lookReach : ℤ) := by
  have hSide := (geom p (Y.wideNativeKeys_subset hp)).side_condition
  have hShort : (B p).upper (movie.succAbove j) - (B p).lower (movie.succAbove j) ≤ (bound : ℤ) := by
    cases h' : kind p with
    | bounded => rw [h'] at hSide; exact hSide _
    | movieLong => rw [h'] at hSide; exact hSide _ (Fin.succAbove_ne _ _)
    | baseRun axis hAxis => simp [h', DirectionalHoleKind.isBaseRun] at h
  have hg := Y.wideNativeBase_growth_physical p j
  dsimp only at hg
  rw [W.physicalBox_eq_native p h] at hg
  change (B p).lower (movie.succAbove j) - (Y.wideNativeBase p).lower j ≤ _ ∧
    (Y.wideNativeBase p).upper j - (B p).upper (movie.succAbove j) ≤ _ at hg
  omega

theorem wideNativeOuter_nonspanning {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (reach : ℕ) (p : ι) (hp : p ∈ Y.wideNativeKeys) (E : HalfOpenLatticeBox 3)
    (hNest : E.IsNestedIn (projectedLatticeBox A movie))
    (hGrow : ∀ j, (Y.wideNativeBase p).lower j - E.lower j ≤ (reach : ℤ) ∧
      E.upper j - (Y.wideNativeBase p).upper j ≤ (reach : ℤ))
    (hAmbient : ∀ j, (bound : ℤ) + (W.expansion : ℤ) + 2 * (lookReach : ℤ) + 2 * (reach : ℤ) <
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) :
    ProjectedRodExterior.NonspanningTwo (projectedLatticeBox A movie) E := by
  have hShort : ∃ normal : Fin 3, ∀ j ≠ normal,
      (Y.wideNativeBase p).upper j - (Y.wideNativeBase p).lower j ≤ (bound : ℤ) + (W.expansion : ℤ) + 2 * (lookReach : ℤ) := by
    cases h : (kind p).isBaseRun
    · refine ⟨0, fun j _ => ?_⟩
      have hh := Y.wideNativeBase_regular_short geom p hp h j
      omega
    · let r : PhysicalRunIndex I kind := ⟨p, Y.wideNativeKeys_subset hp, h⟩
      obtain ⟨n, hn⟩ := Fin.exists_succAbove_eq (physicalRunAxis r).property
      refine ⟨n, fun j hj => ?_⟩
      have hh := (W.runFootprint r).geometry.transverse_width (movie.succAbove j) (Fin.succAbove_ne _ _)
        (fun he => hj (Fin.succAbove_right_injective (he.trans hn.symm)))
      rw [Y.wideNativeBase_run hp h]
      change (W.runFootprint r).reserve.upper (movie.succAbove j) - (W.runFootprint r).reserve.lower (movie.succAbove j) ≤ _
      omega
  obtain ⟨normal, hNormal⟩ := hShort
  apply ProjectedRodExterior.nonspanning_two_of_short_sides _ E normal
    ((bound : ℤ) + (W.expansion : ℤ) + 2 * (lookReach : ℤ) + 2 * (reach : ℤ)) hNest _ hAmbient
  intro j hj
  have hh := hNormal j hj
  have hg := hGrow j
  omega

theorem wideNativeInner_nested {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (reach : ℕ) (p : ι) (hp : p ∈ Y.wideNativeKeys) :
    (Y.wideNativeBase p).IsNestedIn (Y.wideNativeInner reach p) ∧
      (Y.wideNativeInner reach p).IsNestedIn (projectedLatticeBox A movie) := by
  have hn := (Y.wideNativeOriginal_nested geom p hp).2
  cases h : kind p with
  | baseRun ax hax =>
    simpa only [wideNativeInner, h] using HalfOpenLatticeBox.capNeutralNormalClamp_nested hn
      (Classical.choose (Fin.exists_succAbove_eq hax)) reach
  | bounded | movieLong =>
    simpa only [wideNativeInner, h] using And.intro
      (show (Y.wideNativeBase p).IsNestedIn (Y.wideNativeBase p) from fun j => ⟨le_rfl, (hn j).2.1, le_rfl⟩) hn

theorem wideNativeInner_fat {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (reach : ℕ) (p : ι) (hp : p ∈ Y.wideNativeKeys) (j : Fin 3) :
    (minimum : ℤ) ≤ (Y.wideNativeInner reach p).upper j - (Y.wideNativeInner reach p).lower j := by
  have hraw := (geom p (Y.wideNativeKeys_subset hp)).minimum_width (movie.succAbove j)
  change (minimum : ℤ) ≤ (projectedLatticeBox (B p) movie).upper j - (projectedLatticeBox (B p) movie).lower j at hraw
  have ha := (Y.wideNativeOriginal_nested geom p hp).1 j
  have hb := (Y.wideNativeInner_nested geom reach p hp).1 j
  omega

theorem wideNativeInner_walls {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (reach : ℕ) (hClear : reach + max W.expansion lookReach ≤ clearance)
    (p : ι) (hp : p ∈ Y.wideNativeKeys) (j : Fin 3) :
    let Z := Y.wideNativeInner reach p
    let F := projectedLatticeBox A movie
    (Z.lower j = F.lower j ∨ (reach : ℤ) ≤ Z.lower j - F.lower j) ∧
      (Z.upper j = F.upper j ∨ (reach : ℤ) ≤ F.upper j - Z.upper j) := by
  let F := projectedLatticeBox A movie
  let R := projectedLatticeBox (B p) movie
  let Z := Y.wideNativeBase p
  have hRegular (h : (kind p).requiredGap minimum clearance (movie.succAbove j) = clearance) :
      (Z.lower j = F.lower j ∨ (reach : ℤ) ≤ Z.lower j - F.lower j) ∧
        (Z.upper j = F.upper j ∨ (reach : ℤ) ≤ F.upper j - Z.upper j) := by
    have hg := (geom p (Y.wideNativeKeys_subset hp)).boundary_gaps (movie.succAbove j)
    rw [h] at hg
    change (R.lower j = F.lower j ∨ (clearance : ℤ) ≤ R.lower j - F.lower j) ∧
      (R.upper j = F.upper j ∨ (clearance : ℤ) ≤ F.upper j - R.upper j) at hg
    have hn := Y.wideNativeOriginal_nested geom p hp
    have hR := hn.1 j
    have hF := hn.2 j
    have hv := Y.wideNativeBase_growth geom p hp j
    have hc : (reach : ℤ) + (max W.expansion lookReach : ℕ) ≤ clearance := by exact_mod_cast hClear
    dsimp only [F, R, Z] at hg hR hF hv ⊢
    exact ⟨hg.1.imp (by omega) (by omega), hg.2.imp (by omega) (by omega)⟩
  cases h : kind p with
  | bounded | movieLong =>
    rw [wideNativeInner, h]
    exact hRegular (by simp [DirectionalHoleKind.requiredGap, h, Fin.succAbove_ne])
  | baseRun ax hax =>
    let normal := Classical.choose (Fin.exists_succAbove_eq hax)
    have hNormal : movie.succAbove normal = ax := Classical.choose_spec (Fin.exists_succAbove_eq hax)
    rw [wideNativeInner, h]
    change ((F.capNeutralNormalClamp Z normal reach).lower j = F.lower j ∨ _) ∧
      ((F.capNeutralNormalClamp Z normal reach).upper j = F.upper j ∨ _)
    rcases eq_or_ne j normal with rfl | hne
    · exact F.capNeutralNormalClamp_normal Z normal reach
    · obtain ⟨hl, hu⟩ := F.capNeutralNormalClamp_transverse Z normal j reach hne
      rw [hl, hu]
      exact hRegular (by simp [DirectionalHoleKind.requiredGap, h, Fin.succAbove_ne,
        show movie.succAbove j ≠ ax from fun he => hne (Fin.succAbove_right_injective (he.trans hNormal.symm))])

theorem wideNativeInner_neutral {p : ι} (hp : p ∈ Y.wideNativeKeys) (reach : ℕ)
    (hEmit : Y.wideNativeEmits p = false) :
    ∃ i j : Fin 3, i ≠ j ∧ (M : ℤ) ∣ (Y.wideNativeInner reach p).upper i - (Y.wideNativeInner reach p).lower i ∧
      (M : ℤ) ∣ (Y.wideNativeInner reach p).upper j - (Y.wideNativeInner reach p).lower j := by
  cases h : kind p with
  | bounded | movieLong =>
    have hr : (kind p).isBaseRun = false := by simp [h, DirectionalHoleKind.isBaseRun]
    have hc : p ∈ Y.wideCross := by
      rcases Finset.mem_union.mp hp with ha | hc
      · simp [wideNativeEmits, ha, hr] at hEmit
      · exact hc
    rw [wideNativeInner, h, wideNativeBase, if_pos ⟨hc, hr⟩]
    exact (Y.extent p hc).period
  | baseRun ax hax =>
    have hr : (kind p).isBaseRun = true := by simp [h, DirectionalHoleKind.isBaseRun]
    let normal := Classical.choose (Fin.exists_succAbove_eq hax)
    let run : PhysicalRunIndex I kind := ⟨p, Y.wideNativeKeys_subset hp, hr⟩
    rw [wideNativeInner, h]
    let Z := Y.wideNativeBase p
    let F := projectedLatticeBox A movie
    have hPer (j : Fin 3) (hj : j ≠ normal) : (M : ℤ) ∣ (F.capNeutralNormalClamp Z normal reach).upper j -
        (F.capNeutralNormalClamp Z normal reach).lower j := by
      obtain ⟨hl, hu⟩ := F.capNeutralNormalClamp_transverse Z normal j reach hj
      rw [hl, hu]
      change (M : ℤ) ∣ (Y.wideNativeBase p).upper j - (Y.wideNativeBase p).lower j
      rw [Y.wideNativeBase_run hp hr]
      exact (W.runFootprint run).periodic_base (movie.succAbove j) (Fin.succAbove_ne _ _)
    refine ⟨normal.succAbove (0 : Fin 2), normal.succAbove (1 : Fin 2), ?_,
      hPer _ (Fin.succAbove_ne _ _), hPer _ (Fin.succAbove_ne _ _)⟩
    exact fun he => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective he)

theorem wideNativeOuter_growth {reach : ℕ} {E : HalfOpenLatticeBox 3} (p : ι)
    (hNested : E.IsNestedIn (projectedLatticeBox A movie))
    (hKeep : (Y.wideNativeInner reach p).IsNestedIn E)
    (hGrow : ∀ j, (Y.wideNativeInner reach p).lower j - E.lower j ≤ (reach : ℤ) ∧
      E.upper j - (Y.wideNativeInner reach p).upper j ≤ (reach : ℤ)) :
    ∀ j, (Y.wideNativeBase p).lower j - E.lower j ≤ (reach : ℤ) ∧
      E.upper j - (Y.wideNativeBase p).upper j ≤ (reach : ℤ) := by
  cases h : kind p with
  | bounded | movieLong => simpa only [wideNativeInner, h] using hGrow
  | baseRun ax hax =>
    rw [show Y.wideNativeInner reach p = (projectedLatticeBox A movie).capNeutralNormalClamp
      (Y.wideNativeBase p) (Classical.choose (Fin.exists_succAbove_eq hax)) reach by rw [wideNativeInner, h]] at hKeep hGrow
    apply HalfOpenLatticeBox.capNeutralNormalClamp_separation_growth _ _ _ _ reach _ _ hGrow
    · intro j he
      exact le_antisymm ((hKeep j).1.trans_eq he) (hNested j).1
    · intro j he
      exact le_antisymm (hNested j).2.2 (he.symm.trans_le (hKeep j).2.2)

theorem wideNativeInner_clampRest {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (reach cutoff : ℕ) (hCut : cutoff ≤ minimum)
    (p : ι) (hp : p ∈ Y.wideNativeKeys) :
    (∀ j f, let z := annularGridInterval (Y.wideNativeInner reach p) (Y.wideNativeBase p) j (some f)
      z.2 - z.1 = 0 ∨ (cutoff : ℤ) ≤ z.2 - z.1) ∧
    (∀ j, (cutoff : ℤ) ≤ (Y.wideNativeBase p).upper j - (Y.wideNativeBase p).lower j) := by
  refine ⟨?_, fun j => ?_⟩
  · cases h : kind p with
    | bounded | movieLong =>
      intro j f
      rw [wideNativeInner, h]
      cases f <;> simp [annularGridInterval]
    | baseRun ax hax =>
      let normal := Classical.choose (Fin.exists_succAbove_eq hax)
      have hNormal : movie.succAbove normal = ax := Classical.choose_spec (Fin.exists_succAbove_eq hax)
      have hRun : (kind p).isBaseRun = true := by simp [h, DirectionalHoleKind.isBaseRun]
      let r : PhysicalRunIndex I kind := ⟨p, Y.wideNativeKeys_subset hp, hRun⟩
      have hAx : (physicalRunAxis r).val = ax := by
        have he := physicalRunAxis_kind r
        change kind p = .baseRun (physicalRunAxis r).val (physicalRunAxis r).property at he
        rw [h] at he
        exact (DirectionalHoleKind.baseRun.inj he).symm
      let D := (W.runFootprint r).reserve
      have hNative := (W.runFootprint r).geometry.normal_exact
      change D.lower (physicalRunAxis r).val = (B p).lower (physicalRunAxis r).val ∧
        D.upper (physicalRunAxis r).val = (B p).upper (physicalRunAxis r).val at hNative
      have hEnd : D.lower ax = (B p).lower ax ∧ D.upper ax = (B p).upper ax := by
        simpa only [hAx] using hNative
      have hb := (geom p (Y.wideNativeKeys_subset hp)).boundary_gaps ax
      have hg : (kind p).requiredGap minimum clearance ax = minimum := by
        simp [DirectionalHoleKind.requiredGap, h, hax]
      rw [hg] at hb
      rw [wideNativeInner, h]
      apply HalfOpenLatticeBox.capNeutralNormalClamp_pad _ _ normal reach cutoff
      rw [Y.wideNativeBase_run hp hRun]
      change ((D.lower (movie.succAbove normal) = A.lower (movie.succAbove normal) ∨
          (cutoff : ℤ) ≤ D.lower (movie.succAbove normal) - A.lower (movie.succAbove normal)) ∧
        (D.upper (movie.succAbove normal) = A.upper (movie.succAbove normal) ∨
          (cutoff : ℤ) ≤ A.upper (movie.succAbove normal) - D.upper (movie.succAbove normal)))
      rw [hNormal, hEnd.1, hEnd.2]
      exact ⟨hb.1.imp_right ((Int.ofNat_le.mpr hCut).trans ·), hb.2.imp_right ((Int.ofNat_le.mpr hCut).trans ·)⟩
  · have hn := (Y.wideNativeOriginal_nested geom p hp).1 j
    have hMin := (geom p (Y.wideNativeKeys_subset hp)).minimum_width (movie.succAbove j)
    change (minimum : ℤ) ≤ (projectedLatticeBox (B p) movie).upper j -
      (projectedLatticeBox (B p) movie).lower j at hMin
    have hh : (cutoff : ℤ) ≤ minimum := Int.ofNat_le.mpr hCut
    omega

def wideOwnerMap (_Y : UpperCapLookahead X T regularGuard lookWidth lookReach) : (ι ⊕ ι) ⊕ ι → ι :=
  Sum.elim (Sum.elim id id) id

theorem wideOwnerMap_mem (p : (ι ⊕ ι) ⊕ ι) (hp : p ∈ Y.owners) : Y.wideOwnerMap p ∈ Y.wideNativeKeys := by
  rcases p with p | p
  · exact Finset.mem_union_left _ (W.upperCapOwners_mem p (Finset.inl_mem_disjSum.mp hp))
  · exact Finset.mem_union_right _ (Finset.inr_mem_disjSum.mp hp)

theorem wideOwnerMap_growth {legacy : ℕ} (hActive : capWidth + 4 * coarse + W.expansion ≤ legacy)
    (hCross : lookReach ≤ legacy) (p : (ι ⊕ ι) ⊕ ι) (hp : p ∈ Y.owners) (j : Fin 3) :
    let original := projectedLatticeBox (B (Y.wideOwnerMap p)) movie
    original.lower j - (Y.chart.outer p).lower j ≤ (legacy : ℤ) ∧
      (Y.chart.outer p).upper j - original.upper j ≤ (legacy : ℤ) := by
  rcases p with p | p
  · rw [Y.active_outer]
    exact ⟨(X.growth p (Finset.inl_mem_disjSum.mp hp) j).1.trans (Int.ofNat_le.mpr hActive),
      (X.growth p (Finset.inl_mem_disjSum.mp hp) j).2.trans (Int.ofNat_le.mpr hActive)⟩
  · rw [Y.lookahead_outer]
    exact ⟨((Y.extent p (Finset.inr_mem_disjSum.mp hp)).growth j).1.trans (Int.ofNat_le.mpr hCross),
      ((Y.extent p (Finset.inr_mem_disjSum.mp hp)).growth j).2.trans (Int.ofNat_le.mpr hCross)⟩

theorem wideNativeOuter_contains_legacy {minimum bound clearance legacy reach : ℕ} {margin : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hActive : capWidth + 4 * coarse + W.expansion ≤ legacy) (hCross : lookReach ≤ legacy)
    (hMargin : legacy ≤ margin) (E : ι → HalfOpenLatticeBox 3)
    (hLow : ∀ p ∈ Y.wideNativeKeys, ∀ j, (E p).lower j = (projectedLatticeBox A movie).lower j ∨
      (margin : ℤ) ≤ (Y.wideNativeInner reach p).lower j - (E p).lower j)
    (hHigh : ∀ p ∈ Y.wideNativeKeys, ∀ j, (E p).upper j = (projectedLatticeBox A movie).upper j ∨
      (margin : ℤ) ≤ (E p).upper j - (Y.wideNativeInner reach p).upper j)
    (p : (ι ⊕ ι) ⊕ ι) (hp : p ∈ Y.owners) : (Y.chart.outer p).IsNestedIn (E (Y.wideOwnerMap p)) := by
  let k := Y.wideOwnerMap p
  have hk := Y.wideOwnerMap_mem p hp
  intro j
  have hOrig := (Y.wideNativeOriginal_nested geom k hk).1 j
  have hIn := (Y.wideNativeInner_nested geom reach k hk).1 j
  have hOld := Y.chart.nested p hp j
  have hGrow := Y.wideOwnerMap_growth hActive hCross p hp j
  have hM : (legacy : ℤ) ≤ margin := Int.ofNat_le.mpr hMargin
  change (E k).lower j ≤ (Y.chart.outer p).lower j ∧ _ ∧ (Y.chart.outer p).upper j ≤ (E k).upper j
  refine ⟨?_, hOld.2.1, ?_⟩
  · rcases hLow k hk j with he | hL
    · rw [he]
      exact hOld.1
    · change (margin : ℤ) ≤ (Y.wideNativeInner reach k).lower j - (E k).lower j at hL
      change (projectedLatticeBox (B k) movie).lower j - (Y.chart.outer p).lower j ≤ _ ∧ _ at hGrow
      omega
  · rcases hHigh k hk j with he | hH
    · rw [he]
      exact hOld.2.2
    · change (margin : ℤ) ≤ (E k).upper j - (Y.wideNativeInner reach k).upper j at hH
      change _ ∧ (Y.chart.outer p).upper j - (projectedLatticeBox (B k) movie).upper j ≤ _ at hGrow
      omega

def wideNativeRemoved (p : ι) : Finset (Site 3) :=
  if p ∈ Y.wideActive then (projectedLatticeBox (W.physicalBox p) movie).finsetCells else ∅

theorem wideNativeRemoved_subset {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (reach : ℕ) (p : ι) (hp : p ∈ Y.wideNativeKeys) :
    Y.wideNativeRemoved p ⊆ (Y.wideNativeInner reach p).finsetCells := by
  by_cases ha : p ∈ Y.wideActive
  · rw [wideNativeRemoved, if_pos ha, ← Y.wideNativeActive_exact p ha]
    exact (Y.wideNativeInner_nested geom reach p hp).1.finsetCells_subset
  · simp [wideNativeRemoved, ha]

theorem wideNativeRemoved_union :
    Y.wideNativeKeys.biUnion Y.wideNativeRemoved = Y.owners.biUnion (fun p => (Y.footprint p).finsetCells) := by
  rw [show (Y.owners.biUnion fun p => (Y.footprint p).finsetCells) =
    W.upperCapOwners.biUnion (fun p => (X.footprint p).finsetCells) from Y.physical_exact]
  ext u
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, _, hu⟩
    by_cases ha : p ∈ Y.wideActive
    · rw [wideNativeRemoved, if_pos ha] at hu
      cases hr : (kind p).isBaseRun
      · have hOwn : Sum.inl p ∈ W.upperCapOwners := Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨ha, hr⟩)
        exact ⟨.inl p, hOwn, (X.owner_exact _ hOwn).symm ▸ hu⟩
      · have hOwn : Sum.inr p ∈ W.upperCapOwners := Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨ha, hr⟩)
        exact ⟨.inr p, hOwn, (X.owner_exact _ hOwn).symm ▸ hu⟩
    · simp [wideNativeRemoved, ha] at hu
  · rintro ⟨q, hq, hu⟩
    let p := Sum.elim id id q
    have hp := W.upperCapOwners_mem q hq
    rw [X.owner_exact q hq] at hu
    exact ⟨p, Finset.mem_union_left _ hp, by rwa [wideNativeRemoved, if_pos hp]⟩

theorem wideNativeRest_positive_charge {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (reach : ℕ) (start : ℤ) (height : ℕ)
    (hTime : (hP.exists_positive_twoPeriodicCapAnnulus_four M hM).choose ≤ height)
    (hMin : (hP.exists_positive_twoPeriodicCapAnnulus_four M hM).choose ≤ minimum)
    (p : ι) (hp : p ∈ Y.wideNativeKeys) :
    let rest := (Y.wideNativeInner reach p).finsetCells \ Y.wideNativeRemoved p
    FiniteRegionTiling P (extrudedRegion movie start height rest) ∧
      finiteRegionCharge (periodPalette M) rest = 0 := by
  let cutoff := (hP.exists_positive_twoPeriodicCapAnnulus_four M hM).choose
  let F := Y.wideNativeInner reach p
  let D := Y.wideNativeBase p
  let hNest := Y.wideNativeInner_nested geom reach p hp
  have hOrder : ∀ j, F.lower j ≤ F.upper j := fun j => (hNest.2 j).2.1
  have hBase : ∀ j, D.lower j ≤ D.upper j := fun j => (hNest.1 j).2.1
  have hwidth (j : Fin 3) : (cutoff : ℤ) ≤ F.upper j - F.lower j :=
    (Int.ofNat_le.mpr hMin).trans (Y.wideNativeInner_fat geom reach p hp j)
  dsimp only
  by_cases ha : p ∈ Y.wideActive
  · rw [wideNativeRemoved, if_pos ha, ← Y.wideNativeActive_exact p ha]
    cases h : kind p with
    | bounded | movieLong =>
      rw [wideNativeInner, h, Finset.sdiff_self]
      have hEmpty : extrudedRegion movie start height ∅ = ∅ := by
        ext u
        simp [mem_extrudedRegion]
      exact ⟨hEmpty.symm ▸ FiniteRegionTiling.empty P, by simp [finiteRegionCharge]⟩
    | baseRun ax hax =>
      have hr : (kind p).isBaseRun = true := by simp [h, DirectionalHoleKind.isBaseRun]
      let normal := Classical.choose (Fin.exists_succAbove_eq hax)
      let i := normal.succAbove (0 : Fin 2)
      let j := normal.succAbove (1 : Fin 2)
      have hij : i ≠ j := fun he => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective he)
      have hShort (k : Fin 3) (hk : k ≠ normal) : F.lower k = D.lower k ∧ F.upper k = D.upper k := by
        simp only [F, D, wideNativeInner, h]
        exact HalfOpenLatticeBox.capNeutralNormalClamp_transverse _ _ _ _ reach hk
      have hPer (k : Fin 3) : (M : ℤ) ∣ D.upper k - D.lower k := by
        dsimp only [D]
        rw [Y.wideNativeBase_run hp hr]
        exact (W.runFootprint ⟨p, Y.wideNativeKeys_subset hp, hr⟩).periodic_base (movie.succAbove k) (Fin.succAbove_ne _ _)
      have hAxis (k : Fin 3) (hk : k = i ∨ k = j) : k ≠ normal := by
        rcases hk with rfl | rfl <;> exact Fin.succAbove_ne _ _
      obtain ⟨hPad, hFat⟩ := Y.wideNativeInner_clampRest geom reach cutoff hMin p hp
      refine ⟨(hP.exists_positive_twoPeriodicCapAnnulus_four M hM).choose_spec movie start height F D i j
        hTime hij hNest.1 hFat hPad ?_, ?_⟩
      · intro k hk c
        obtain ⟨hl, hu⟩ := hShort k (hAxis k hk)
        cases c with
        | none => exact hPer k
        | some b => cases b <;> simp [annularGridInterval, hl, hu]
      · rw [finiteRegionCharge_sdiff_of_subset _ _ _ hNest.1.finsetCells_subset]
        have hDp := (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three M
          (periodPalette_side_dvd M) D hBase i (hPer i)
        have hFp := (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three M
          (periodPalette_side_dvd M) F hOrder i (by rw [(hShort i (Fin.succAbove_ne _ _)).1, (hShort i (Fin.succAbove_ne _ _)).2]; exact hPer i)
        rw [hDp, hFp, sub_self]
  · rw [wideNativeRemoved, if_neg ha, Finset.sdiff_empty]
    have he : Y.wideNativeEmits p = false := by simp [wideNativeEmits, ha]
    obtain ⟨i, j, hij, hi, hj⟩ := Y.wideNativeInner_neutral hp reach he
    exact ⟨hP.positive_twoPeriodicCapBox_at_annulusCutoff_four M hM movie start height F i j hij hTime hwidth hi hj,
      (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three M (periodPalette_side_dvd M) F hOrder i hi⟩

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead
