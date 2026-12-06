import Theorems.RectangleTilingsActualSplitUpperRun
import Theorems.RectangleTilingsScheduledRunPacketReflection
import Theorems.RectangleTilingsDirectionalAdmissibility
import Theorems.RectangleTilingsReflectedStationaryCollars

/-! Construct the reflected split packet at the actual inward face. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_uniform_scheduled_splitLowerRunPacket_four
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
        start + (moviePadding : ℤ) ≤ B.lower movie →
        (finish = B.upper movie ∨ B.upper movie + (moviePadding : ℤ) ≤ finish) →
        ∃ Q : ScheduledRunPortPacket P A B movie normal M bottom top
            (bound + 2 * basePadding + (M : ℕ)) a (2 * K) band,
          (∀ p, (Q.port p).lower normal < (Q.port p).upper normal ∧
            (M : ℤ) ∣ (Q.port p).upper normal - (Q.port p).lower normal) ∧
          (∀ p, (Q.port p).lower movie = start) ∧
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
  obtain ⟨threshold, hThreshold, make⟩ := hP.exists_uniform_scheduled_splitUpperRunPacket_four movie normal hn
  refine ⟨threshold, hThreshold, fun M hM hBig floor => ?_⟩
  obtain ⟨minimum, a, K, hMin, hFloor, hA, make⟩ := make M hM hBig floor
  refine ⟨minimum, a, K, hMin, hFloor, hA, fun gapFloor => ?_⟩
  obtain ⟨moviePadding, make⟩ := make gapFloor
  refine ⟨moviePadding, fun guard => ?_⟩
  obtain ⟨baseMinimum, make⟩ := make guard
  refine ⟨baseMinimum, ?_⟩
  intro A B bottom top basePadding margin bound clearance buffer band hb hBase hClear hGeom hWide hLong
    start finish hStart hFinish hBandLo hBandHi hLow hHigh
  let c : ℤ := 0
  let A' := A.reflect movie c
  let B' := B.reflect movie c
  let W' := band.reflectTime c
  let start' := directionalRunWindowLower A' B' movie W'
  let finish' := directionalRunWindowUpper A' B' movie W'
  have hStart' : start' = c - finish := directionalRunWindowLower_reflect A B movie band c
  have hFinish' : finish' = c - start := directionalRunWindowUpper_reflect A B movie band c
  have hAL' : A'.lower movie = c - A.upper movie := Function.update_self _ _ _
  have hAU' : A'.upper movie = c - A.lower movie := Function.update_self _ _ _
  have hBL' : B'.lower movie = c - B.upper movie := Function.update_self _ _ _
  have hBU' : B'.upper movie = c - B.lower movie := Function.update_self _ _ _
  have hSettle : A'.lower movie ≤ start' := by rw [hAL', hStart']; omega
  have hLeave : finish' ≤ A'.upper movie := by rw [hAU', hFinish']; omega
  have hBandL' : runBandLower A' movie top W' ≤ start' := by
    rw [show runBandLower A' movie top W' = _ from runBandLower_reflect A movie band top c, hStart']
    omega
  have hBandU' : finish' ≤ runBandUpper A' movie bottom W' := by
    rw [show runBandUpper A' movie bottom W' = _ from runBandUpper_reflect A movie band bottom c, hFinish']
    omega
  have hMotionLo : start' = B'.lower movie ∨ start' + (moviePadding : ℤ) ≤ B'.lower movie := by
    rw [hStart', hBL']
    exact hHigh.imp (fun h => by omega) (fun h => by omega)
  have hMotionHi : B'.upper movie + (moviePadding : ℤ) ≤ finish' := by
    rw [hBU', hFinish']
    omega
  have hWide' (j : Fin 4) (hj : j ≠ normal) (hm : j ≠ movie) :
      (bound : ℤ) < A'.upper j - A'.lower j := by
    change _ < (A.reflect movie c).upper j - (A.reflect movie c).lower j
    rw [A.reflect_width_eq]
    exact hWide j hj hm
  have hNorm' : 2 * (max minimum buffer : ℤ) + (M : ℤ) ≤ B'.upper normal - B'.lower normal := by
    change _ ≤ (B.reflect movie c).upper normal - (B.reflect movie c).lower normal
    rwa [B.reflect_width_eq]
  obtain ⟨Q, hPeriod, hFace, hSupport, hEnds, hPortBound, hMinWidth, hMargin, hProtected, ⟨groups, hFrame⟩,
      tangent, hTNormal, hTMovie, left, right, e, hWindows⟩ :=
    make A' B' top bottom basePadding margin bound clearance buffer W' hb hBase hClear
      (hGeom.reflect movie c) hWide' hNorm' hSettle hLeave hBandL' hBandU' hMotionLo hMotionHi
  let R := Q.fromReflect c hn
  have hStay (G : HalfOpenLatticeBox 4) (j : Fin 4) (hj : j ≠ movie) :
      (G.reflect movie c).lower j = G.lower j ∧ (G.reflect movie c).upper j = G.upper j := by
    simp only [HalfOpenLatticeBox.reflect, Function.update_of_ne hj, and_self]
  refine ⟨R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨groups.reflectMovie hn c, hFrame.reflectMovie hn c⟩,
    tangent, hTNormal, hTMovie, left, right, e, ?_⟩
  · intro p
    change ((Q.port p).reflect movie c).lower normal < ((Q.port p).reflect movie c).upper normal ∧
      (M : ℤ) ∣ ((Q.port p).reflect movie c).upper normal - ((Q.port p).reflect movie c).lower normal
    rw [(hStay (Q.port p) normal hn).1, (hStay (Q.port p) normal hn).2]
    exact hPeriod p
  · intro p
    change ((Q.port p).reflect movie c).lower movie = start
    rw [show ((Q.port p).reflect movie c).lower movie = c - (Q.port p).upper movie from Function.update_self _ _ _]
    have he : (Q.port p).upper movie = c - start := (hFace p).trans hFinish'
    rw [he]
    omega
  · intro p
    change (buffer : ℤ) ≤ ((Q.port p).reflect movie c).lower normal - A.lower normal ∨
      (buffer : ℤ) ≤ A.upper normal - ((Q.port p).reflect movie c).upper normal
    rw [(hStay (Q.port p) normal hn).1, (hStay (Q.port p) normal hn).2]
    have ha : A'.lower normal = A.lower normal := (hStay A normal hn).1
    have hb : A'.upper normal = A.upper normal := (hStay A normal hn).2
    have h := hSupport p
    change (buffer : ℤ) ≤ (Q.port p).lower normal - A'.lower normal ∨
      (buffer : ℤ) ≤ A'.upper normal - (Q.port p).upper normal at h
    rwa [ha, hb] at h
  · intro p
    have h := hEnds p
    simp only [B', HalfOpenLatticeBox.reflect, Function.update_of_ne hn] at h
    change (((Q.port p).reflect movie c).lower normal = B.lower normal ∨
      (buffer : ℤ) ≤ ((Q.port p).reflect movie c).lower normal - B.lower normal) ∧
      (((Q.port p).reflect movie c).upper normal = B.upper normal ∨
        (buffer : ℤ) ≤ B.upper normal - ((Q.port p).reflect movie c).upper normal)
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne hn] using h
  · intro p j hj
    change ((Q.port p).reflect movie c).upper j - ((Q.port p).reflect movie c).lower j ≤
      2 * ((a * (M : ℕ) : ℕ) : ℤ)
    rw [(Q.port p).reflect_width_eq]
    exact hPortBound p j hj
  · intro p
    change (minimum : ℤ) ≤ ((Q.port p).reflect movie c).upper normal - ((Q.port p).reflect movie c).lower normal
    rw [(Q.port p).reflect_width_eq]
    exact hMinWidth p
  · intro p j hj hm
    change (gapFloor : ℤ) ≤ ((Q.port p).reflect movie c).lower j - A.lower j ∧
      (gapFloor : ℤ) ≤ A.upper j - ((Q.port p).reflect movie c).upper j
    rw [(hStay (Q.port p) j hm).1, (hStay (Q.port p) j hm).2]
    simpa only [A', HalfOpenLatticeBox.reflect, Function.update_of_ne hm] using hMargin p j hj hm
  · intro p q hpq
    exact (hProtected hpq).reflect_same movie c
  · intro j k
    change ((Q.port (e.symm (Sum.inl j))).reflect movie c).upper tangent + (guard : ℤ) ≤
      ((Q.port (e.symm (Sum.inr k))).reflect movie c).lower tangent
    rw [(hStay _ tangent hTMovie).2, (hStay _ tangent hTMovie).1]
    exact hWindows j k

end ContinuousRectangleTilings
