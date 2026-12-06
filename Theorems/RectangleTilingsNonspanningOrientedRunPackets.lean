import Theorems.RectangleTilingsActualSplitLowerRun
import Theorems.RectangleTilingsOrientedScheduledRunsFloor

/-! Full-span runs are split before source export.  The physical hole and
its scheduled reserve stay whole; only the actual exported ports change. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
namespace ContinuousRectangleTilings

def ScheduledRunPortPacket.weaken {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K a' K' : ℕ} {band : EventInterval}
    (R : ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band)
    (ha : a' ≤ a) (hK : K ≤ K') :
    ScheduledRunPortPacket P A B movie normal M bottom top expansion a' K' band where
  toScheduledRunFootprint := R.toScheduledRunFootprint
  count := R.count
  port := R.port
  count_le := R.count_le.trans hK
  port_normal := R.port_normal
  port_minimum := fun p j hj => (Int.ofNat_le.mpr ha).trans (R.port_minimum p j hj)
  port_disjoint := R.port_disjoint
  avoids_hole := R.avoids_hole
  footprint := R.footprint
  positive := R.positive

/-- The split-aware packet interface does not force a source to keep both
normal endpoints of the original physical run. -/
structure NonspanningOrientedRunPacket (P : Finset (Box 4)) (A B : HalfOpenLatticeBox 4)
    (movie normal : Fin 4) (M bottom top expansion a K : ℕ) (band : EventInterval)
    (forward : Bool) (buffer gap guard sideBound groupBound : ℕ)
    extends ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band where
  facing : ∀ p, if forward then (port p).upper movie = reserve.upper movie
    else (port p).lower movie = reserve.lower movie
  normal_positive_periodic : ∀ p, (port p).lower normal < (port p).upper normal ∧
    (M : ℤ) ∣ (port p).upper normal - (port p).lower normal
  normal_width : ∀ p, (a : ℤ) ≤ (port p).upper normal - (port p).lower normal
  transverse_clearance : ∀ p j, j ≠ normal → j ≠ movie →
    (gap : ℤ) ≤ (port p).lower j - A.lower j ∧ (gap : ℤ) ≤ A.upper j - (port p).upper j
  normal_buffer : ∀ p, (buffer : ℤ) ≤ (port p).lower normal - A.lower normal ∨
    (buffer : ℤ) ≤ A.upper normal - (port p).upper normal
  normal_ends : ∀ p,
    ((port p).lower normal = B.lower normal ∨ (buffer : ℤ) ≤ (port p).lower normal - B.lower normal) ∧
    ((port p).upper normal = B.upper normal ∨ (buffer : ℤ) ≤ B.upper normal - (port p).upper normal)
  side_bound : ∀ p j, j ≠ normal → (port p).upper j - (port p).lower j ≤ (sideBound : ℤ)
  separated : Pairwise fun p q => (port p).SeparatedBy (port q) (gap : ℤ)
  support : RunPortSupportGroups port movie normal guard
  support_bound : support.HasBoundedFootprints groupBound

theorem NonspanningOrientedRunPacket.nonspanning {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K : ℕ} {band : EventInterval}
    {forward : Bool} {buffer gap guard sideBound groupBound : ℕ}
    (R : NonspanningOrientedRunPacket P A B movie normal M bottom top expansion a K band
      forward buffer gap guard sideBound groupBound) (hb : 0 < buffer) (p : Fin R.count) :
    (R.port p).lower normal ≠ A.lower normal ∨ (R.port p).upper normal ≠ A.upper normal := by
  have hp : (0 : ℤ) < buffer := Int.natCast_pos.mpr hb
  rcases R.normal_buffer p with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

def NonspanningOrientedRunPacket.weaken {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K a' K' : ℕ} {band : EventInterval}
    {forward : Bool} {buffer gap guard sideBound groupBound buffer' sideBound' groupBound' : ℕ}
    (R : NonspanningOrientedRunPacket P A B movie normal M bottom top expansion a K band
      forward buffer gap guard sideBound groupBound)
    (ha : a' ≤ a) (hK : K ≤ K') (hb : buffer' ≤ buffer)
    (hs : sideBound ≤ sideBound') (hg : groupBound ≤ groupBound') :
    NonspanningOrientedRunPacket P A B movie normal M bottom top expansion a' K' band
      forward buffer' gap guard sideBound' groupBound' where
  toScheduledRunPortPacket := R.toScheduledRunPortPacket.weaken ha hK
  facing := R.facing
  normal_positive_periodic := R.normal_positive_periodic
  normal_width p := (Int.ofNat_le.mpr ha).trans (R.normal_width p)
  transverse_clearance := R.transverse_clearance
  normal_buffer p := (R.normal_buffer p).imp ((Int.ofNat_le.mpr hb).trans) ((Int.ofNat_le.mpr hb).trans)
  normal_ends p := ⟨(R.normal_ends p).1.imp id ((Int.ofNat_le.mpr hb).trans),
    (R.normal_ends p).2.imp id ((Int.ofNat_le.mpr hb).trans)⟩
  side_bound p j hj := (R.side_bound p j hj).trans (Int.ofNat_le.mpr hs)
  separated := R.separated
  support := R.support
  support_bound := R.support_bound.weaken hg

theorem TwoAxisCondition.exists_nonspanning_orientedRunPacket_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie normal : Fin 4) (hn : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) → ∀ floor : ℕ,
    ∃ minimum a K sideBound : ℕ,
      0 < minimum ∧ floor ≤ minimum ∧ floor ≤ a ∧ 0 < a ∧
    ∀ gapFloor : ℕ, ∃ padding : ℕ,
    ∀ guard : ℕ, ∃ baseMinimum : ℕ,
    ∀ basePadding margin bound clearance : ℕ,
      baseMinimum ≤ basePadding → basePadding + (M : ℕ) + margin ≤ clearance →
    ∀ (A B : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible A B movie M minimum bound clearance (.baseRun normal hn) →
      (∀ j, (bound : ℤ) < A.upper j - A.lower j) →
      2 * (minimum : ℤ) + (M : ℤ) ≤ A.upper normal - A.lower normal →
    ∀ (bottom top : ℕ) (band : EventInterval),
      A.lower movie + (bottom : ℤ) ≤ band.lower → band.upper ≤ A.upper movie - (top : ℤ) →
      (if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
        else band.lower + (padding : ℤ) ≤ B.lower movie) →
      (if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
        else B.upper movie + (padding : ℤ) ≤ band.upper) →
    ∀ forward : Bool, (if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) →
      Nonempty (NonspanningOrientedRunPacket P A B movie normal M bottom top
        (bound + 2 * basePadding + (M : ℕ)) a (2 * K) band forward
        minimum gapFloor guard sideBound padding) := by
  obtain ⟨Dr, hDr, regular⟩ := hP.exists_oriented_scheduledRunPacket_four_withFloor_and_bound_and_transverseClearance movie normal hn
  obtain ⟨Du, _, upper⟩ := hP.exists_uniform_scheduled_splitUpperRunPacket_four movie normal hn
  obtain ⟨Dl, _, lower⟩ := hP.exists_uniform_scheduled_splitLowerRunPacket_four movie normal hn
  refine ⟨max Dr (max Du Dl), hDr.trans_le (le_max_left _ _), fun M hM hD floor => ?_⟩
  obtain ⟨mr, ar, Kr, er, hmr, hfr, hfar, har, regular⟩ := regular M hM ((le_max_left _ _).trans hD) floor
  obtain ⟨mu, au, Ku, hmu, hfu, hmau, upper⟩ := upper M hM ((le_max_left _ _).trans ((le_max_right _ _).trans hD)) floor
  obtain ⟨ml, al, Kl, hml, hfl, hmal, lower⟩ := lower M hM ((le_max_right _ _).trans ((le_max_right _ _).trans hD)) floor
  let minimum := max mr (max mu ml)
  let a := min (max 1 floor) (min ar (min au al))
  let K := max Kr (max Ku Kl)
  let sideBound := max er (2 * (max au al * (M : ℕ)))
  have hmr' : mr ≤ minimum := le_max_left _ _
  have hmu' : mu ≤ minimum := (le_max_left _ _).trans (le_max_right _ _)
  have hml' : ml ≤ minimum := (le_max_right _ _).trans (le_max_right _ _)
  have har' : a ≤ ar := (min_le_right _ _).trans (min_le_left _ _)
  have hau' : a ≤ au := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hal' : a ≤ al := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have haMr : a ≤ mr := (min_le_left _ _).trans (max_le (Nat.succ_le_of_lt hmr) hfr)
  have haMu : a ≤ mu := (min_le_left _ _).trans (max_le (Nat.succ_le_of_lt hmu) hfu)
  have haMl : a ≤ ml := (min_le_left _ _).trans (max_le (Nat.succ_le_of_lt hml) hfl)
  have hKr : Kr ≤ 2 * K := by have h : Kr ≤ K := le_max_left _ _; omega
  have hKu : 2 * Ku ≤ 2 * K := Nat.mul_le_mul_left 2 ((le_max_left _ _).trans (le_max_right _ _))
  have hKl : 2 * Kl ≤ 2 * K := Nat.mul_le_mul_left 2 ((le_max_right _ _).trans (le_max_right _ _))
  have sideUpper (b : ℕ) (hb : b ≤ max au al) :
      2 * ((b * (M : ℕ) : ℕ) : ℤ) ≤ (sideBound : ℤ) := by
    exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (M : ℕ) hb)).trans (le_max_right er _)
  refine ⟨minimum, a, K, sideBound, hmr.trans_le hmr', hfr.trans hmr',
    le_min (le_max_right _ _) (le_min hfar (le_min (hfu.trans hmau) (hfl.trans hmal))),
    lt_min (Nat.zero_lt_one.trans_le (le_max_left _ _))
      (lt_min har (lt_min (hmu.trans_le hmau) (hml.trans_le hmal))), fun gapFloor => ?_⟩
  obtain ⟨pr, regular⟩ := regular gapFloor
  obtain ⟨pu, upper⟩ := upper gapFloor
  obtain ⟨pl, lower⟩ := lower gapFloor
  let padding := max pr (max pu pl)
  have hpr : pr ≤ padding := le_max_left _ _
  have hpu : pu ≤ padding := (le_max_left _ _).trans (le_max_right _ _)
  have hpl : pl ≤ padding := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨padding, fun guard => ?_⟩
  obtain ⟨bu, upper⟩ := upper guard
  obtain ⟨bl, lower⟩ := lower guard
  let baseMinimum := max padding (max bu bl)
  refine ⟨baseMinimum, ?_⟩
  intro basePadding margin bound clearance hBase hClear A B hGeom hWide hLong bottom top band hStart hEnd hLo hHi forward hAllowed
  have hPad : padding ≤ basePadding := (le_max_left _ _).trans hBase
  have hLoR : if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
      else band.lower + (pr : ℤ) ≤ B.lower movie := by
    split_ifs at hLo ⊢ with h
    · exact hLo
    · have hp := Int.ofNat_le.mpr hpr; omega
  have hHiR : if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
      else B.upper movie + (pr : ℤ) ≤ band.upper := by
    split_ifs at hHi ⊢ with h
    · exact hHi
    · have hp := Int.ofNat_le.mpr hpr; omega
  by_cases hFull : B.lower normal = A.lower normal ∧ B.upper normal = A.upper normal
  · let start := directionalRunWindowLower A B movie band
    let finish := directionalRunWindowUpper A B movie band
    obtain ⟨hL, _, _, hU, _, _, _, hWindow⟩ := directionalRunWindow_geometry A B movie normal hn M minimum
      bound clearance bottom top padding band hGeom (hWide movie) ⟨hStart, hEnd⟩ hLo hHi
    have hBand := directionalRunWindow_in_runBand A B movie bottom top padding band hStart hEnd hLo hHi
    change runBandLower A movie bottom band ≤ start ∧ finish ≤ runBandUpper A movie top band at hBand
    have longUpper : 2 * (max mu minimum : ℤ) + (M : ℤ) ≤ B.upper normal - B.lower normal := by
      rw [max_eq_right (Int.ofNat_le.mpr hmu'), hFull.1, hFull.2]; exact hLong
    have longLower : 2 * (max ml minimum : ℤ) + (M : ℤ) ≤ B.upper normal - B.lower normal := by
      rw [max_eq_right (Int.ofNat_le.mpr hml'), hFull.1, hFull.2]; exact hLong
    cases forward
    · change B.lower movie ≠ A.lower movie at hAllowed
      have hFront : start + (pl : ℤ) ≤ B.lower movie := by
        have hs : start = band.lower := if_neg hAllowed
        rw [hs]
        rw [if_neg hAllowed] at hLo
        have hp := Int.ofNat_le.mpr hpl; omega
      have hBack : finish = B.upper movie ∨ B.upper movie + (pl : ℤ) ≤ finish := by
        by_cases ht : B.upper movie = A.upper movie
        · exact Or.inl ((show finish = A.upper movie from if_pos ht).trans ht.symm)
        · rw [if_neg ht] at hWindow
          exact Or.inr (by have hp := Int.ofNat_le.mpr hpl; have hh := hWindow.2; omega)
      obtain ⟨Q, hPN, hFace, hBuffer, hEnds, hBound, hMinWidth, hMargin, hSep, ⟨G, hG⟩, _⟩ :=
        lower A B bottom top basePadding margin bound clearance minimum band (hmr.trans_le hmr')
          ((le_max_right _ _).trans ((le_max_right _ _).trans hBase)) hClear
          (hGeom.weaken hml' le_rfl le_rfl) (fun j _ _ => hWide j) longLower
          hL hU hBand.1 hBand.2 hFront hBack
      refine ⟨{ toScheduledRunPortPacket := Q.weaken hal' hKl
                facing := ?_
                normal_positive_periodic := hPN
                normal_width := fun p => (Int.ofNat_le.mpr haMl).trans (hMinWidth p)
                transverse_clearance := hMargin
                normal_buffer := hBuffer
                normal_ends := hEnds
                side_bound := fun p j hj => (hBound p j hj).trans (sideUpper al (le_max_right _ _))
                separated := hSep
                support := G
                support_bound := hG.weaken hpl }⟩
      intro p
      exact (hFace p).trans Q.geometry.movie_window.1.symm
    · change B.upper movie ≠ A.upper movie at hAllowed
      rw [if_neg hAllowed] at hWindow
      have hFront : start = B.lower movie ∨ start + (pu : ℤ) ≤ B.lower movie :=
        hWindow.1.imp id (fun h => by have hp := Int.ofNat_le.mpr hpu; omega)
      have hBack : B.upper movie + (pu : ℤ) ≤ finish := by
        have hf : finish = band.upper := if_neg hAllowed
        rw [hf]
        rw [if_neg hAllowed] at hHi
        have hp := Int.ofNat_le.mpr hpu; omega
      obtain ⟨Q, hPN, hFace, hBuffer, hEnds, hBound, hMinWidth, hMargin, hSep, ⟨G, hG⟩, _⟩ :=
        upper A B bottom top basePadding margin bound clearance minimum band (hmr.trans_le hmr')
          ((le_max_left _ _).trans ((le_max_right _ _).trans hBase)) hClear
          (hGeom.weaken hmu' le_rfl le_rfl) (fun j _ _ => hWide j) longUpper
          hL hU hBand.1 hBand.2 hFront hBack
      refine ⟨{ toScheduledRunPortPacket := Q.weaken hau' hKu
                facing := ?_
                normal_positive_periodic := hPN
                normal_width := fun p => (Int.ofNat_le.mpr haMu).trans (hMinWidth p)
                transverse_clearance := hMargin
                normal_buffer := hBuffer
                normal_ends := hEnds
                side_bound := fun p j hj => (hBound p j hj).trans (sideUpper au (le_max_left _ _))
                separated := hSep
                support := G
                support_bound := hG.weaken hpu }⟩
      intro p
      exact (hFace p).trans Q.geometry.movie_window.2.symm
  · obtain ⟨R, hBound, hSep, hMargin, hSpread⟩ := regular basePadding margin bound clearance
      (hpr.trans hPad) hClear A B (hGeom.weaken hmr' le_rfl le_rfl)
      (fun j _ => hWide j) bottom top band hStart hEnd hLoR hHiR forward hAllowed
    let G := RunPortSupportGroups.of_common R.port movie normal guard (B.lower normal) (B.upper normal)
      (fun p => ⟨(R.port_geometry p).1, (R.port_geometry p).2.1⟩)
    have hBuffer : (minimum : ℤ) ≤ B.lower normal - A.lower normal ∨
        (minimum : ℤ) ≤ A.upper normal - B.upper normal := by
      have h := hGeom.boundary_gaps normal
      have hGap : (DirectionalHoleKind.baseRun normal hn).requiredGap minimum clearance normal = minimum := by
        simp [DirectionalHoleKind.requiredGap, hn]
      rw [hGap] at h
      rcases h.1 with hL | hL
      · rcases h.2 with hU | hU
        · exact (hFull ⟨hL, hU⟩).elim
        · exact Or.inr hU
      · exact Or.inl hL
    refine ⟨{ toScheduledRunPortPacket := R.toRunPortPacket.weaken har' hKr
              facing := fun p => (R.port_geometry p).2.2.1
              normal_positive_periodic := ?_
              normal_width := fun p => by
                change (a : ℤ) ≤ (R.port p).upper normal - (R.port p).lower normal
                rw [(R.port_geometry p).1, (R.port_geometry p).2.1]
                exact (Int.ofNat_le.mpr (haMr.trans hmr')).trans (hGeom.minimum_width normal)
              transverse_clearance := hMargin
              normal_buffer := ?_
              normal_ends := fun p => ⟨Or.inl (R.port_geometry p).1, Or.inl (R.port_geometry p).2.1⟩
              side_bound := fun p j hj => (hBound p j hj).trans (Int.ofNat_le.mpr (le_max_left _ _))
              separated := hSep
              support := G
              support_bound := fun p q _ j hj hm => (hSpread p q j hj hm).trans (Int.ofNat_le.mpr hpr) }⟩
    · intro p
      change (R.port p).lower normal < (R.port p).upper normal ∧
        (M : ℤ) ∣ (R.port p).upper normal - (R.port p).lower normal
      rw [(R.port_geometry p).1, (R.port_geometry p).2.1]
      exact ⟨by have hw := hGeom.minimum_width normal; have hp := Int.natCast_pos.mpr (hmr.trans_le hmr'); omega,
        hGeom.side_condition.1⟩
    · intro p
      change (minimum : ℤ) ≤ (R.port p).lower normal - A.lower normal ∨
        (minimum : ℤ) ≤ A.upper normal - (R.port p).upper normal
      rw [(R.port_geometry p).1, (R.port_geometry p).2.1]
      exact hBuffer

end ContinuousRectangleTilings
