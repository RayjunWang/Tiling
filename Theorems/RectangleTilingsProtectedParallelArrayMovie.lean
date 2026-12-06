import Theorems.RectangleTilingsProtectedArrayGridCompiler
import Theorems.RectangleTilingsParallelArrayMovieParts
import Theorems.RectangleTilingsLiteralGroupedMoviePorts

/-! Realize the actual parallel array movie with jointly protected row ports. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

/-- Keep both literal emitting ends and their array keys while choosing the
periodic processing interval between them. -/
theorem exists_positive_protected_parallelArrayMoviePartsOnGrid_four (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ (floor : ℕ) (guard : ℤ), 0 ≤ guard →
    ∃ minimum H C : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧ 0 < C ∧ floor ≤ C ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ gap room exportBound : ℕ,
    ∀ {ι : Type} (I : Finset ι) (t : ι → ArrayTrack P) (a : ι → Atom P)
      (B : HalfOpenLatticeBox 3) (width : ℕ) (start : ℤ) (mid : ℕ),
    let key := fun p => ((a p).tile, (a p).anchor)
    let T := I.val.map t
    let row := fun p => arrayGridStrip B 0 width ((t p).birthRow M).val
    let col := fun p => arrayGridStrip B 1 width ((t p).deathColumn M movie).val
    (M : ℕ) ∣ mid → H ≤ mid → I.card ≤ maxCount → 0 < width → (M : ℤ) ∣ (width : ℤ) →
    (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) → room ≤ width →
    (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
    (∀ j : Fin 3, j ≠ 2 → B.upper j = B.lower j + (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ)) →
    (∀ p ∈ I, (a p).tile = (t p).source.tile ∧ (a p).height = (t p).source.height ∧
      (t p).source.height < (M : ℕ) ∧ footprintCharge M movie (a p) = footprintCharge M movie (t p).source) →
    (∀ p ∈ I, ∀ j C, (C = row p ∨ C = col p) →
      (C : HalfOpenLatticeBox 3).lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ C.upper j) →
    ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
      (arrayFootprint movie (a q) scale) (gap : ℤ)) →
    (∀ r : Fin (M : ℕ),
      inventoryCharge M movie (phaseHeightRow M (ArrayTrack.birthInventory T) r) = 0 ∧
      inventoryCharge M movie (phaseHeightRow M (ArrayTrack.deathInventory T M movie) r) = 0) →
    ∃ L R : ArrayBoundary P movie scale, ∃ F G : Finset (Site 4),
      L.carriers = (I.filter fun p => (t p).kind = .input).image key ∧
      R.carriers = (I.filter fun p => (t p).kind = .output).image key ∧
      (∀ p ∈ I, (t p).kind = .input → L.height (key p) = (t p).source.height) ∧
      (∀ p ∈ I, (t p).kind = .output →
        R.height (key p) = (H + mid) + (((t p).after movie).height % (M : ℕ))) ∧
      PositiveArrayStage B.finsetCells L R (F ∪ G) start (H + mid + H) ∧
      Nonempty (ParallelArrayMovieParts M B.finsetCells L R F G start H mid) ∧
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P F) = 0 ∧
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P G) = 0 ∧
      (∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) (C + (M : ℕ)) (((M : ℕ) + 1) * exportBound) true F,
        (∀ j k, k ≠ S.normal j → (C : ℤ) ≤ (S.box j).upper k - (S.box j).lower k ∧
          (S.box j).upper k - (S.box j).lower k < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun j k => (projectedLatticeBox (S.box j) movie).SeparatedBy
          (projectedLatticeBox (S.box k) movie) guard)) ∧
      (∃ S : LiteralMoviePorts M movie (start + ((H + mid : ℕ) : ℤ)) (C + (M : ℕ))
        (((M : ℕ) + 1) * exportBound) false G,
        (∀ j k, k ≠ S.normal j → (C : ℤ) ≤ (S.box j).upper k - (S.box j).lower k ∧
          (S.box j).upper k - (S.box j).lower k < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun j k => (projectedLatticeBox (S.box j) movie).SeparatedBy
          (projectedLatticeBox (S.box k) movie) guard)) := by
  classical
  obtain ⟨D₁, hD₁, compile⟩ := exists_positiveProtectedArrayGridStrips_four hP movie
  obtain ⟨D₂, _, update⟩ := TwoAxisCondition.exists_periodicRoom_selectedArrayUpdates_four hP movie
  refine ⟨max D₁ D₂, hD₁.trans_le (le_max_left _ _), fun M hM hD floor guard hGuard => ?_⟩
  obtain ⟨pad, C, upper, min₁, hPad, hC, hFloor, hUpper, hMin₁, compile⟩ :=
    compile M hM ((le_max_left _ _).trans hD) floor guard hGuard
  obtain ⟨min₂, _, update⟩ := update M hM ((le_max_right _ _).trans hD)
  obtain ⟨offset, H, hOffset, hH, hHlarge, hTiming⟩ := exists_parallelArrayMovie_height M pad
  have hRange : offset + (M : ℕ) ≤ H := by
    have h := (hTiming ((M : ℕ) - 1) (by have := M.pos; omega)).2.1
    have := M.pos
    omega
  let minimum := max min₁ min₂
  refine ⟨minimum, H, C, hMin₁.trans_le (le_max_left _ _), by have := M.pos; omega, hH, hC, hFloor, ?_⟩
  intro scale hs hScale count
  obtain ⟨gap₁, room₁, exportBound, compile⟩ := compile scale ((le_max_left _ _).trans hs) hScale count
  obtain ⟨gap₂, room₂, update⟩ := update scale ((le_max_right _ _).trans hs) count
  let gap := max gap₁ gap₂
  let room := max room₁ room₂
  refine ⟨gap, room, exportBound, ?_⟩
  intro ι I t a B width start mid key T row col hMid hMidLarge hCount hWidth hWP hRoom hWide hPeriod hDimensions hAtoms
    hMargin hSep hBalance
  let startLate := start + ((H + mid : ℕ) : ℤ)
  let residue (p : ι) := ((t p).after movie).height % (M : ℕ)
  let mirror (p : ι) := { a p with height := H - residue p }
  let earlyMode := parallelArrayStripMode M (offset + ·)
  let lateMode := parallelArrayStripMode M (fun r => H - (offset + r))
  let earlyLabel (p : ι) := (t p).birthRow M
  let lateLabel (p : ι) := (t p).deathColumn M movie
  have hGap₁ : (gap₁ : ℤ) ≤ gap := Int.ofNat_le.mpr (le_max_left _ _)
  have hGap₂ : (gap₂ : ℤ) ≤ gap := Int.ofNat_le.mpr (le_max_right _ _)
  have hRoom₁ : (room₁ : ℤ) ≤ room := Int.ofNat_le.mpr (le_max_left _ _)
  have hRoom₂ : (room₂ : ℤ) ≤ room := Int.ofNat_le.mpr (le_max_right _ _)
  have hScalePos : 0 < scale := (hMin₁.trans_le (le_max_left _ _)).trans_le hs
  have hDis : (I : Set ι).PairwiseDisjoint (fun p => (arrayFootprint movie (a p) scale).finsetCells) :=
    fun {_} hp {_} hq h => (hSep hp hq h).disjoint_finsetCells (Int.natCast_nonneg _)
  have hInj : Set.InjOn key (I : Set ι) := ArrayBoundary.arrayCarrier_injOn I a hScalePos hDis
  have hStrip (axis : Fin 3) (q : Fin ((M : ℕ) + 1)) (j : Fin 3) :
      (room₁ : ℤ) ≤ (arrayGridStrip B axis width q.val).upper j - (arrayGridStrip B axis width q.val).lower j := by
    rw [arrayGridStrip_width]
    split
    · exact hRoom₁.trans (Int.ofNat_le.mpr hWide)
    · exact hRoom₁.trans (hRoom j)
  have hSepFloor (g : ℕ) (hg : (g : ℤ) ≤ gap) :
      ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
        (arrayFootprint movie (a q) scale) (g : ℤ)) := by
    intro p hp q hq h
    obtain ⟨j, hj⟩ := hSep hp hq h
    exact ⟨j, hj.imp (fun h => by omega) (fun h => by omega)⟩
  have hLocalMargin (p : ι) (hp : p ∈ I) (j : Fin 3) (C : HalfOpenLatticeBox 3)
      (hC : C = row p ∨ C = col p) :
      C.lower j + (gap₁ : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (gap₁ : ℤ) ≤ C.upper j := by
    have h := hMargin p hp j C hC
    omega
  have hRows (r : Fin (M : ℕ)) (hr : 0 < r.val) :=
    ArrayTrack.gridStrips_neutral M movie I t a T rfl (fun p hp => (hAtoms p hp).2.2.1)
      (fun p hp => (hAtoms p hp).2.2.2) hBalance r hr
  have fitMode (literal : ℕ → ℕ) (q : Fin ((M : ℕ) + 1)) (height : ℕ)
      (hh : height ≤ H) (hLiteral : ∀ r < (M : ℕ), literal r ≤ H) :
      (parallelArrayStripMode M literal q).getD height ≤ H := by
    cases q using Fin.cases with
    | zero => simpa only [parallelArrayStripMode_zero, Option.getD_none] using hh
    | succ r =>
      rw [parallelArrayStripMode_succ]
      change (if r.val = 0 then 0 else literal r.val) ≤ H
      split
      · exact Nat.zero_le _
      · exact hLiteral _ r.isLt
  have earlyFit (p : ι) (hp : p ∈ I) : (earlyMode (earlyLabel p)).getD (a p).height ≤ H := by
    have ht := (hAtoms p hp).2.2.1
    have he := (hAtoms p hp).2.1
    apply fitMode (offset + ·) _ _ (by have := M.pos; omega)
    intro r hr
    have h := (hTiming r hr).2.1
    omega
  have lateFit (p : ι) (_ : p ∈ I) : (lateMode (lateLabel p)).getD (mirror p).height ≤ H :=
    fitMode (fun r => H - (offset + r)) _ _ (Nat.sub_le _ _) (fun _ _ => Nat.sub_le _ _)
  have earlyNeutral (q : Fin ((M : ℕ) + 1)) (k : ℕ)
      (hm : earlyMode q = some k) (hk : 0 < k) : pad ≤ k ∧ k + pad ≤ H ∧
      (∑ p ∈ I with earlyLabel p = q, footprintCharge M movie (a p)) = 0 := by
    cases q using Fin.cases with
    | zero => simp [earlyMode, parallelArrayStripMode_zero] at hm
    | succ r =>
      change parallelArrayStripMode M (offset + ·) r.succ = some k at hm
      rw [parallelArrayStripMode_succ] at hm
      by_cases hr : r.val = 0
      · rw [if_pos hr] at hm
        have := Option.some.inj hm
        omega
      · rw [if_neg hr] at hm
        have hEq := Option.some.inj hm
        rw [← hEq]
        exact ⟨(hTiming _ r.isLt).1, (hTiming _ r.isLt).2.1, (hRows r (Nat.pos_of_ne_zero hr)).1⟩
  have lateNeutral (q : Fin ((M : ℕ) + 1)) (k : ℕ)
      (hm : lateMode q = some k) (hk : 0 < k) : pad ≤ k ∧ k + pad ≤ H ∧
      (∑ p ∈ I with lateLabel p = q, footprintCharge M movie (mirror p)) = 0 := by
    cases q using Fin.cases with
    | zero => simp [lateMode, parallelArrayStripMode_zero] at hm
    | succ r =>
      change parallelArrayStripMode M (fun j => H - (offset + j)) r.succ = some k at hm
      rw [parallelArrayStripMode_succ] at hm
      by_cases hr : r.val = 0
      · rw [if_pos hr] at hm
        have := Option.some.inj hm
        omega
      · rw [if_neg hr] at hm
        have hEq := Option.some.inj hm
        have hL := (hTiming _ r.isLt).1
        have hU := (hTiming _ r.isLt).2.1
        exact ⟨by omega, by omega, (hRows r (Nat.pos_of_ne_zero hr)).2⟩
  obtain ⟨L, A, forward, hL, hA, hLRead, hARead, hEarly, hForward, hFProtected⟩ :=
    compile I a B 0 width _ earlyLabel earlyMode start H hCount hWidth hWP (hDimensions 0 (by decide))
      hPeriod (hStrip 0) hH earlyFit (fun p hp j => hLocalMargin p hp j _ (Or.inl rfl))
      (hSepFloor gap₁ hGap₁) earlyNeutral hInj
  obtain ⟨R, B', backward, hR, hB', hRRead, hBRead, hLate, hBackward, hGProtected⟩ :=
    compile I mirror B 1 width _ lateLabel lateMode startLate H hCount hWidth hWP (hDimensions 1 (by decide))
      hPeriod (hStrip 1) hH lateFit (fun p hp j => hLocalMargin p hp j _ (Or.inr rfl))
      (hSepFloor gap₁ hGap₁) lateNeutral hInj
  dsimp only [Atom.carrier] at hL hA hLRead hARead hR hB' hRRead hBRead
  let selected := (I.filter fun p => (t p).kind = .update).image key
  obtain ⟨U, hU, hV, hUpdateRead, hTracks⟩ := exists_literalArrayTrackUpdateBoundary I t a hScalePos hDis
    (fun p hp => ⟨(hAtoms p hp).1, (hAtoms p hp).2.1⟩)
  let V := U.upwardBy (ArrayBoundary.incrementSelected (movie := movie) selected)
  have hMarginB (p : ι) (hp : p ∈ I) (j : Fin 3) :
      B.lower j + (gap₂ : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (gap₂ : ℤ) ≤ B.upper j := by
    have h := hMargin p hp j (row p) (Or.inl rfl)
    by_cases hj : j = 0
    · subst j
      have hLow := mul_nonneg (Int.natCast_nonneg ((earlyLabel p).val)) (Int.natCast_nonneg width)
      have hIndex : (((earlyLabel p).val : ℕ) : ℤ) + 1 ≤ (((M : ℕ) + 1 : ℕ) : ℤ) := by
        have := (earlyLabel p).isLt
        omega
      have hUp := mul_le_mul_of_nonneg_right hIndex (Int.natCast_nonneg width)
      change (arrayGridStrip B 0 width (earlyLabel p).val).lower 0 + (gap : ℤ) ≤
        (arrayFootprint movie (a p) scale).lower 0 ∧
        (arrayFootprint movie (a p) scale).upper 0 + (gap : ℤ) ≤
        (arrayGridStrip B 0 width (earlyLabel p).val).upper 0 at h
      rw [arrayGridStrip_lower, arrayGridStrip_upper] at h
      have hB := hDimensions 0 (by decide)
      omega
    · simp only [row, arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] at h
      omega
  have hMiddleMargin (p : ArrayCarrier P) (hp : p ∈ U.carriers) (j : Fin 3) :
      B.lower j + (gap₂ : ℤ) ≤ (arrayFootprint movie (U.atom p) scale).lower j ∧
      (arrayFootprint movie (U.atom p) scale).upper j + (gap₂ : ℤ) ≤ B.upper j := by
    obtain ⟨q, hq, he⟩ := hTracks p hp
    rw [he]
    exact hMarginB q hq j
  have hMiddleSep : (U.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (U.atom p) scale).SeparatedBy
        (arrayFootprint movie (U.atom q) scale) (gap₂ : ℤ) := by
    intro p hp q hq hne
    obtain ⟨s, hs, hS⟩ := hTracks p hp
    obtain ⟨t, ht, hT⟩ := hTracks q hq
    have hst : s ≠ t := by
      intro h
      subst t
      have he := hS.trans hT.symm
      exact hne (Prod.ext (congrArg Atom.tile he) (congrArg Atom.anchor he))
    change (arrayFootprint movie (U.atom p) scale).SeparatedBy (arrayFootprint movie (U.atom q) scale) _ 
    rw [hS, hT]
    exact hSepFloor gap₂ hGap₂ hs ht hst
  have hMiddleHeight (p : ArrayCarrier P) (hp : p ∈ U.carriers) : U.height p < (M : ℕ) := by
    obtain ⟨q, hq, he⟩ := hTracks p hp
    exact ((congrArg Atom.height he).trans (hAtoms q hq).2.1).trans_lt (hAtoms q hq).2.2.1
  have hMiddle : PositiveArrayStage B.finsetCells U V ∅ (start + (H : ℤ)) mid :=
    update B U selected _ mid (fun j => hRoom₂.trans (hRoom j)) hPeriod
      (hU.symm ▸ (Finset.card_image_le.trans hCount)) hMiddleMargin hMiddleSep hMid (hHlarge.trans hMidLarge) hMiddleHeight
  let F := (Finset.univ : Finset (Fin ((M : ℕ) + 1))).biUnion forward
  let G₀ := (Finset.univ : Finset (Fin ((M : ℕ) + 1))).biUnion backward
  let c := startLate + startLate + (H : ℤ)
  let G := reflectRegion movie c G₀
  obtain ⟨leftJoin, rightJoin⟩ := literalTrackMovie_phaseJoins I t key M offset H
    hOffset hH hRange hA hU hV hB'
    (fun p hp => (hAtoms p hp).2.2.1)
    (fun p hp => (congrArg Atom.height (hUpdateRead p hp).1).trans (hAtoms p hp).2.1)
    (fun p hp => (hUpdateRead p hp).2)
    (fun p hp => by rw [hARead p hp, (hAtoms p hp).2.1])
    (fun p hp => hBRead p hp)
  let parts : ParallelArrayMovieParts M B.finsetCells L
      ((R.timeReverse H).shiftHeight (H + mid)) F G start H mid := {
    afterBirth := A
    middleInput := U
    updated := selected
    beforeDeath := B'.timeReverse H
    afterDeath := R.timeReverse H
    birthStage := hEarly
    deathStage := hLate.timeReverse
    birthJoin := leftJoin
    deathJoin := rightJoin
    ordinaryMiddle := hMiddle
    output_eq := rfl }
  have hJoined := parts.positive (fun W hW => hM W hW movie) hH hMid
  have onlyZero (literal : ℕ → ℕ) (q : Fin ((M : ℕ) + 1)) :
      parallelArrayStripMode M literal q = none ↔ q = 0 := by
    cases q using Fin.cases with
    | zero => simp [parallelArrayStripMode_zero]
    | succ r => simp [parallelArrayStripMode_succ, Fin.succ_ne_zero]
  have hi (p : ι) : earlyMode (earlyLabel p) = none ↔ (t p).kind = .input :=
    (onlyZero _ _).trans ((t p).birthRow_eq_zero_iff M)
  have ho (p : ι) : lateMode (lateLabel p) = none ↔ (t p).kind = .output :=
    (onlyZero _ _).trans ((t p).deathColumn_eq_zero_iff M movie)
  have hKeyL : L.carriers = (I.filter fun p => (t p).kind = .input).image key := by
    rw [hL]
    congr 1
    ext p
    simp [hi]
  have hKeyR : R.carriers = (I.filter fun p => (t p).kind = .output).image key := by
    rw [hR]
    congr 1
    ext p
    simp [ho]
  refine ⟨L, (R.timeReverse H).shiftHeight (H + mid), F, G, hKeyL, hKeyR, ?_, ?_, hJoined, ⟨parts⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp hin
    exact (hLRead p hp ((hi p).mpr hin)).trans (hAtoms p hp).2.1
  · intro p hp hout
    have hKey : key p ∈ R.carriers := by
      rw [hKeyR]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hout⟩)
    change (H + mid) + (R.timeReverse H).height (key p) = (H + mid) + residue p
    rw [R.timeReverse_height_of_mem H hKey, hRRead p hp ((ho p).mpr hout)]
    change (H + mid) + (H - (H - residue p)) = _
    have hr : residue p < (M : ℕ) := Nat.mod_lt _ M.pos
    rw [Nat.sub_sub_self (by omega)]

  · apply (mappedCharge_groupedArrayStripPorts_eq_zero
        (Finset.univ : Finset (Fin ((M : ℕ) + 1)))
        (fun q => (arrayGridStrip B 0 width q.val).finsetCells) forward
        M movie upper exportBound (start + (H : ℤ))
        (fun {_} _ {_} _ hn => arrayGridStrips_pairwiseDisjoint B 0 width _ hn) ?_).1
    intro q _
    rcases hForward q with hEmpty | ⟨k, _, _, exports, hExp⟩
    · exact Or.inl hEmpty
    · exact Or.inr ⟨start + (k : ℤ), _, Finset.sdiff_subset, exports, hExp⟩
  · apply (mappedCharge_groupedArrayStripPorts_eq_zero
        (Finset.univ : Finset (Fin ((M : ℕ) + 1)))
        (fun q => (arrayGridStrip B 1 width q.val).finsetCells) backward
        M movie upper exportBound (startLate + (H : ℤ))
        (fun {_} _ {_} _ hn => arrayGridStrips_pairwiseDisjoint B 1 width _ hn) ?_).2 c
    intro q _
    rcases hBackward q with hEmpty | ⟨k, _, _, exports, hExp⟩
    · exact Or.inl hEmpty
    · exact Or.inr ⟨startLate + (k : ℤ), _, Finset.sdiff_subset, exports, hExp⟩

  · simpa only [F, Fintype.card_fin] using hFProtected
  · obtain ⟨S, hWidths, hSepPorts⟩ := hGProtected
    have hFace : c - (startLate + (H : ℤ)) = startLate := by dsimp only [c]; ring
    have hp := S.reflect_protected_widths c guard hWidths hSepPorts
    have hResult : ∃ R : LiteralMoviePorts M movie (c - (startLate + (H : ℤ))) (C + (M : ℕ))
        (((M : ℕ) + 1) * exportBound) false (reflectRegion movie c G₀),
        (∀ j k, k ≠ R.normal j → (C : ℤ) ≤ (R.box j).upper k - (R.box j).lower k ∧
          (R.box j).upper k - (R.box j).lower k < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun j k => (projectedLatticeBox (R.box j) movie).SeparatedBy
          (projectedLatticeBox (R.box k) movie) guard) := ⟨S.reflect c, hp⟩
    rw [hFace] at hResult
    simpa only [Fintype.card_fin, G, G₀, startLate] using hResult

/-- Positive realization in three equal stages whose height is chosen
before the number of physical tracks. -/
theorem exists_positive_protected_parallelArrayMovieOnGrid_four (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ (floor : ℕ) (guard : ℤ), 0 ≤ guard →
    ∃ minimum H C : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧ 0 < C ∧ floor ≤ C ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ gap room exportBound : ℕ,
    ∀ {ι : Type} (I : Finset ι) (t : ι → ArrayTrack P) (a : ι → Atom P)
      (B : HalfOpenLatticeBox 3) (width : ℕ) (start : ℤ),
    let key := fun p => ((a p).tile, (a p).anchor)
    let T := I.val.map t
    let row := fun p => arrayGridStrip B 0 width ((t p).birthRow M).val
    let col := fun p => arrayGridStrip B 1 width ((t p).deathColumn M movie).val
    I.card ≤ maxCount → 0 < width → (M : ℤ) ∣ (width : ℤ) →
    (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) → room ≤ width →
    (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
    (∀ j : Fin 3, j ≠ 2 → B.upper j = B.lower j + (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ)) →
    (∀ p ∈ I, (a p).tile = (t p).source.tile ∧ (a p).height = (t p).source.height ∧
      (t p).source.height < (M : ℕ) ∧ footprintCharge M movie (a p) = footprintCharge M movie (t p).source) →
    (∀ p ∈ I, ∀ j C, (C = row p ∨ C = col p) →
      (C : HalfOpenLatticeBox 3).lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ C.upper j) →
    ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
      (arrayFootprint movie (a q) scale) (gap : ℤ)) →
    (∀ r : Fin (M : ℕ),
      inventoryCharge M movie (phaseHeightRow M (ArrayTrack.birthInventory T) r) = 0 ∧
      inventoryCharge M movie (phaseHeightRow M (ArrayTrack.deathInventory T M movie) r) = 0) →
    ∃ L R : ArrayBoundary P movie scale, ∃ F G : Finset (Site 4),
      L.carriers = (I.filter fun p => (t p).kind = .input).image key ∧
      R.carriers = (I.filter fun p => (t p).kind = .output).image key ∧
      (∀ p ∈ I, (t p).kind = .input → L.height (key p) = (t p).source.height) ∧
      (∀ p ∈ I, (t p).kind = .output →
        R.height (key p) = (H + H) + (((t p).after movie).height % (M : ℕ))) ∧
      PositiveArrayStage B.finsetCells L R (F ∪ G) start (H + H + H) ∧
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P F) = 0 ∧
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P G) = 0 ∧
      (∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) (C + (M : ℕ)) (((M : ℕ) + 1) * exportBound) true F,
        (∀ j k, k ≠ S.normal j → (C : ℤ) ≤ (S.box j).upper k - (S.box j).lower k ∧
          (S.box j).upper k - (S.box j).lower k < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun j k => (projectedLatticeBox (S.box j) movie).SeparatedBy
          (projectedLatticeBox (S.box k) movie) guard)) ∧
      (∃ S : LiteralMoviePorts M movie (start + ((H + H : ℕ) : ℤ)) (C + (M : ℕ))
        (((M : ℕ) + 1) * exportBound) false G,
        (∀ j k, k ≠ S.normal j → (C : ℤ) ≤ (S.box j).upper k - (S.box j).lower k ∧
          (S.box j).upper k - (S.box j).lower k < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun j k => (projectedLatticeBox (S.box j) movie).SeparatedBy
          (projectedLatticeBox (S.box k) movie) guard)) := by
  obtain ⟨D, hD, build⟩ := exists_positive_protected_parallelArrayMoviePartsOnGrid_four hP movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM floor guard hGuard
  obtain ⟨minimum, H, C, hMin, hHP, hH, hC, hFloor, build⟩ := build M hM hDM floor guard hGuard
  refine ⟨minimum, H, C, hMin, hHP, hH, hC, hFloor, ?_⟩
  intro scale hs hPhase count
  obtain ⟨gap, room, bounds, build⟩ := build scale hs hPhase count
  refine ⟨gap, room, bounds, ?_⟩
  intro ι I t a B width start key T row col hCount hWidth hWP hRoom hWide hPeriod hDimensions
    hAtoms hMargin hSep hBalance
  obtain ⟨L, R, F, G, hL, hR, hLH, hRH, hPos, _, hF, hG, hFP, hGP⟩ :=
    build I t a B width start H hH le_rfl hCount hWidth hWP hRoom hWide hPeriod hDimensions
      hAtoms hMargin hSep hBalance
  exact ⟨L, R, F, G, hL, hR, hLH, hRH, hPos, hF, hG, hFP, hGP⟩

end ContinuousRectangleTilings.ProjectedArray
