import Theorems.RectangleTilingsScheduledUpperRunFootprint
import Theorems.RectangleTilingsSplitScheduledRunPacket
import Theorems.RectangleTilingsNearFullBaseRunSplit
import Theorems.RectangleTilingsRunPortSupportGroups

/-! Construct the split packet at the actual upper end of an event
band, with an early movie pad and independently late lateral clearance. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_uniform_scheduled_splitUpperRunPacket_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie normal : Fin 4) (hn : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      threshold ≤ (M : ℕ) → ∀ floor : ℕ,
      ∃ minimum a K : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ minimum ≤ a ∧
      ∀ gapFloor : ℕ, ∃ moviePadding : ℕ,
      ∀ guard : ℕ, ∃ baseMinimum : ℕ,
      ∀ (A B : HalfOpenLatticeBox 4) (bottom top basePadding margin bound clearance buffer : ℕ)
        (band : EventInterval),
        0 < buffer → baseMinimum ≤ basePadding → basePadding + (M : ℕ) + margin ≤ clearance →
        DirectionalHoleAdmissible A B movie (M : ℕ) minimum bound clearance (.baseRun normal hn) →
        (∀ j ≠ normal, j ≠ movie → (bound : ℤ) < A.upper j - A.lower j) →
        2 * (max minimum buffer : ℤ) + (M : ℤ) ≤ B.upper normal - B.lower normal →
        let start := directionalRunWindowLower A B movie band
        let finish := directionalRunWindowUpper A B movie band
        A.lower movie ≤ start → finish ≤ A.upper movie →
        runBandLower A movie bottom band ≤ start → finish ≤ runBandUpper A movie top band →
        (start = B.lower movie ∨ start + (moviePadding : ℤ) ≤ B.lower movie) →
        B.upper movie + (moviePadding : ℤ) ≤ finish →
        ∃ Q : ScheduledRunPortPacket P A B movie normal M bottom top
            (bound + 2 * basePadding + (M : ℕ)) a (2 * K) band,
          (∀ p, (Q.port p).lower normal < (Q.port p).upper normal ∧
            (M : ℤ) ∣ (Q.port p).upper normal - (Q.port p).lower normal) ∧
          (∀ p, (Q.port p).upper movie = finish) ∧
          (∀ p, (buffer : ℤ) ≤ (Q.port p).lower normal - A.lower normal ∨
            (buffer : ℤ) ≤ A.upper normal - (Q.port p).upper normal) ∧
          (∀ p,
            ((Q.port p).lower normal = B.lower normal ∨ (buffer : ℤ) ≤ (Q.port p).lower normal - B.lower normal) ∧
            ((Q.port p).upper normal = B.upper normal ∨ (buffer : ℤ) ≤ B.upper normal - (Q.port p).upper normal)) ∧
          (∀ p j, j ≠ normal → (Q.port p).upper j - (Q.port p).lower j ≤
            2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
          (∀ p, (minimum : ℤ) ≤ (Q.port p).upper normal - (Q.port p).lower normal) ∧
          (∀ p j, j ≠ normal → j ≠ movie →
            (gapFloor : ℤ) ≤ (Q.port p).lower j - A.lower j ∧
            (gapFloor : ℤ) ≤ A.upper j - (Q.port p).upper j) ∧
          (Pairwise fun p q => (Q.port p).SeparatedBy (Q.port q) (gapFloor : ℤ)) ∧
          (∃ G : RunPortSupportGroups Q.port movie normal guard, G.HasBoundedFootprints moviePadding) ∧
          ∃ (tangent : Fin 4), tangent ≠ normal ∧ tangent ≠ movie ∧
          ∃ (left right : ℕ) (e : Fin Q.count ≃ Fin left ⊕ Fin right),
            ∀ j k, (Q.port (e.symm (Sum.inl j))).upper tangent + (guard : ℤ) ≤
              (Q.port (e.symm (Sum.inr k))).lower tangent := by
  obtain ⟨threshold, hThreshold, make⟩ := hP.exists_uniform_splitLongRunExport_four normal
  refine ⟨threshold, hThreshold, fun M hM hBig floor => ?_⟩
  obtain ⟨minimum, a, K, hMin, hMinFloor, hMinA, make⟩ := make M hM hBig floor
  refine ⟨minimum, a, K, hMin, hMinFloor, hMinA, fun gapFloor => ?_⟩
  obtain ⟨room, depth, laneWidth, gap, make⟩ := make gapFloor
  let moviePadding := max room (max depth gap)
  have hMovieRoom : room ≤ moviePadding := le_max_left _ _
  have hMovieDepth : depth ≤ moviePadding := (le_max_left _ _).trans (le_max_right _ _)
  have hMovieGap : gap ≤ moviePadding := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨moviePadding, fun guard => ?_⟩
  let sideClearance := max guard gapFloor
  let baseMinimum := max moviePadding (2 * (2 * laneWidth + sideClearance + 2 * depth))
  refine ⟨baseMinimum, ?_⟩
  intro A B bottom top basePadding margin bound clearance buffer band hb hBase hClear hGeom hWide hNormal
    start finish hStart hFinish hBandL hBandU hLo hHi
  obtain ⟨F, exit, hExit, hNest, hMargins, hRoom, hDepth⟩ :=
    exists_scheduledUpperRunFootprint hn M hGeom hWide bottom top basePadding moviePadding margin band
      hClear hStart hFinish hBandL hBandU hLo hHi
  let H := projectedLatticeBox B normal
  let E := projectedLatticeBox F.reserve normal
  let tangent : Fin 3 := if exit = 0 then 1 else 0
  have hT : tangent ≠ exit := by
    unfold tangent
    split <;> grind
  have hBaseMovie : moviePadding ≤ basePadding := (le_max_left _ _).trans hBase
  have hPad (j : Fin 3) : moviePadding ≤ if j = exit then moviePadding else basePadding := by
    split <;> first | exact le_rfl | exact hBaseMovie
  have hSpacing (j : Fin 3) : (room : ℤ) ≤ (H.lower j - E.lower j) + (E.upper j - H.upper j) :=
    (Int.ofNat_le.mpr (hMovieRoom.trans (hPad j))).trans (hRoom j)
  have hClears (j : Fin 3) :
      (H.lower j = E.lower j ∨ (gap : ℤ) ≤ H.lower j - E.lower j) ∧
      (H.upper j = E.upper j ∨ (gap : ℤ) ≤ E.upper j - H.upper j) := by
    obtain ⟨hl, hu⟩ := hMargins j
    have hm : (gap : ℤ) ≤ ((if j = exit then moviePadding else basePadding : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (hMovieGap.trans (hPad j))
    exact ⟨hl.imp id (hm.trans), hu.imp id (hm.trans)⟩
  have hTE : normal.succAbove tangent ≠ movie :=
    fun h => hT (Fin.succAbove_right_injective (h.trans hExit.symm))
  have hEPeriod : (M : ℤ) ∣ E.upper tangent - E.lower tangent := F.periodic_base _ hTE
  have hTWidth : ((2 * (2 * laneWidth + sideClearance + 2 * depth) : ℕ) : ℤ) ≤
      (H.lower tangent - E.lower tangent) + (E.upper tangent - H.upper tangent) := by
    have h := hRoom tangent
    simp only [if_neg hT] at h
    exact (Int.ofNat_le.mpr ((le_max_right _ _).trans hBase)).trans h
  obtain ⟨cut, _, hBufR, hBufL, hLeft, hRight, _, _⟩ :=
    hGeom.exists_baseRun_split_with_normal_buffer hn M.pos hb hNormal
  let left := (cut - B.lower normal).toNat
  let right := (B.upper normal - cut).toNat
  have hBuf : (0 : ℤ) < buffer := Int.natCast_pos.mpr hb
  have hLC : (left : ℤ) = cut - B.lower normal :=
    Int.toNat_of_nonneg (le_of_lt (hBuf.trans_le hBufL))
  have hRC : (right : ℤ) = B.upper normal - cut :=
    Int.toNat_of_nonneg (le_of_lt (hBuf.trans_le hBufR))
  have hLPos : 0 < left := Int.natCast_pos.mp (by rw [hLC]; omega)
  have hRPos : 0 < right := Int.natCast_pos.mp (by rw [hRC]; omega)
  have hLPeriod : (M : ℕ) ∣ left := Int.natCast_dvd_natCast.mp (by
    rw [hLC]
    simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using hLeft.side_condition.1)
  have hRPeriod : (M : ℕ) ∣ right := Int.natCast_dvd_natCast.mp (by
    rw [hRC]
    simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using hRight.side_condition.1)
  have hStop : B.upper normal = B.lower normal + ((left + right : ℕ) : ℤ) := by
    rw [Nat.cast_add, hLC, hRC]
    ring
  have hPadding : H.upper exit + (depth : ℤ) ≤ E.upper exit := by
    have h := (Int.ofNat_le.mpr hMovieDepth : (depth : ℤ) ≤ (moviePadding : ℤ))
    have hx : H.upper exit + (moviePadding : ℤ) ≤ E.upper exit := hDepth
    omega
  obtain ⟨L, R, hLW, hRW, hLMargin, hRMargin, hLGuard, hRGuard, hLSpread, hRSpread, hWindows⟩ :=
    make E H tangent exit tangent hT hNest (fun j => hGeom.minimum_width (normal.succAbove j))
      hSpacing hEPeriod hClears hPadding
      sideClearance hTWidth (B.lower normal) left right hLPeriod hRPeriod
  have hLate (l : Fin L.count) (r : Fin R.count) :
      (L.port l).upper (normal.succAbove tangent) + (guard : ℤ) ≤
        (R.port r).lower (normal.succAbove tangent) := by
    have h := hWindows l r
    have hG : (guard : ℤ) ≤ (sideClearance : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
    omega
  have hEarly (l : Fin L.count) (r : Fin R.count) :
      (L.port l).upper (normal.succAbove tangent) + (gapFloor : ℤ) ≤
        (R.port r).lower (normal.succAbove tangent) := by
    have h := hWindows l r
    have hG : (gapFloor : ℤ) ≤ (sideClearance : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
    omega
  obtain ⟨Q, hFoot, e, hPort, hPN, hFace, hSupport, hEnds, hSep⟩ :=
    F.exists_portPacket_of_split_upperExports exit hExit left right buffer hLPos hRPos hLPeriod hRPeriod
      hStop (by rwa [hLC]) (by rwa [hRC]) L R tangent guard hLate
  refine ⟨Q, hPN, ?_, hSupport, hEnds, ?_, ?_, ?_, ?_, ?_,
    normal.succAbove tangent, Fin.succAbove_ne _ _, hTE, L.count, R.count, e, hSep⟩
  · intro p
    refine (hFace p).trans ?_
    change Q.toScheduledRunFootprint.reserve.upper movie = finish
    rw [hFoot]
    exact F.geometry.movie_window.2
  · intro p j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [hPort p]
    rcases e p with l | r
    · exact hLW l k
    · exact hRW r k
  · intro p
    have hMinLeft := hLeft.minimum_width normal
    have hMinRight := hRight.minimum_width normal
    simp only [HalfOpenLatticeBox.axisSlab, Function.update_self] at hMinLeft hMinRight
    rw [hPort p]
    rcases e p with l | r
    · change (minimum : ℤ) ≤ (L.port l).upper normal - (L.port l).lower normal
      rw [(L.geometry l).1, (L.geometry l).2.1]
      omega
    · change (minimum : ℤ) ≤ (R.port r).upper normal - (R.port r).lower normal
      rw [(R.geometry r).1, (R.geometry r).2.1]
      omega
  · intro p j hj hm
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    have hNe : k ≠ exit := fun he => hm ((congrArg normal.succAbove he).trans hExit)
    have hn := F.geometry.in_ambient (normal.succAbove k)
    have hOne (port : HalfOpenLatticeBox 4)
        (hp : (gapFloor : ℤ) ≤ port.lower (normal.succAbove k) - E.lower k ∧
          (gapFloor : ℤ) ≤ E.upper k - port.upper (normal.succAbove k)) :
        (gapFloor : ℤ) ≤ port.lower (normal.succAbove k) - A.lower (normal.succAbove k) ∧
          (gapFloor : ℤ) ≤ A.upper (normal.succAbove k) - port.upper (normal.succAbove k) := by
      change (gapFloor : ℤ) ≤ port.lower (normal.succAbove k) - F.reserve.lower (normal.succAbove k) ∧
        (gapFloor : ℤ) ≤ F.reserve.upper (normal.succAbove k) - port.upper (normal.succAbove k) at hp
      exact ⟨by have hl := hp.1; have hf := hn.1; omega,
        by have hu := hp.2; have hf := hn.2.2; omega⟩
    rw [hPort p]
    rcases e p with l | r
    · exact hOne (L.port l) (hLMargin l k hNe)
    · exact hOne (R.port r) (hRMargin r k hNe)
  · intro p q hpq
    rw [hPort p, hPort q]
    have paired : Pairwise fun l r : Fin L.count ⊕ Fin R.count =>
        (Sum.elim L.port R.port l).SeparatedBy (Sum.elim L.port R.port r) (gapFloor : ℤ) := by
      rintro (l | l) (r | r) h
      · exact hLGuard (fun he => h (congrArg Sum.inl he))
      · exact ⟨normal.succAbove tangent, Or.inl (hEarly l r)⟩
      · exact ⟨normal.succAbove tangent, Or.inr (hEarly r l)⟩
      · exact hRGuard (fun he => h (congrArg Sum.inr he))
    exact paired (e.injective.ne hpq)
  · let G := RunPortSupportGroups.of_split Q.port movie normal (normal.succAbove tangent) guard
      (Fin.succAbove_ne _ _) hTE L.port R.port e hPort (B.lower normal)
      (B.lower normal + (left : ℤ)) (B.lower normal + (left : ℤ) + (right : ℤ))
      (fun p => ⟨(L.geometry p).1, (L.geometry p).2.1⟩)
      (fun p => ⟨(R.geometry p).1, (R.geometry p).2.1⟩) hLate
    refine ⟨G, ?_⟩
    intro p q hc j hn hm
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hn
    have hNe : k ≠ exit := fun he => hm ((congrArg normal.succAbove he).trans hExit)
    have hPad : (room : ℤ) ≤ (moviePadding : ℤ) := Int.ofNat_le.mpr hMovieRoom
    rw [hPort p, hPort q]
    change Sum.elim (fun _ => false) (fun _ => true) (e p) =
      Sum.elim (fun _ => false) (fun _ => true) (e q) at hc
    rcases hp : e p with l | r <;> rcases hq : e q with j | j
    · exact (hLSpread l j k hNe).trans hPad
    · rw [hp, hq] at hc
      cases hc
    · rw [hp, hq] at hc
      cases hc
    · exact (hRSpread r j k hNe).trans hPad

end ContinuousRectangleTilings
