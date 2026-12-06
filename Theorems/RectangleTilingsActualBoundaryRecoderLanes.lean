import Theorems.RectangleTilingsRecodingBoundaryFamily
import Theorems.RectangleTilingsBoundaryRetainingFamilies

/-! Every exact recoder boundary clip reaches its original normal/residue
slot across a literal positive interior strip. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.RecodingLayout

open scoped Classical

theorem exists_uniform_actualBoundaryRecoderLanes {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ laneMinimum : ℕ, 0 < laneMinimum ∧
      ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∀ {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
        {S : LiteralMoviePorts M movie face upper bound forward U}
        {W : EventInterval} {B : HalfOpenLatticeBox 3} {κ : Type}
        {I : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {minimum central gap margin : ℕ}
        (L : RecodingLayout S W B I obstacle minimum central gap margin)
        {pad slotWidth : ℕ} (terminalMin : ℕ)
        (D : BoundaryRecoderChronology M W pad (terminalMin + (M : ℕ)) slotWidth),
      minimum + (M : ℕ) ≤ pad →
      (∀ p j, j ≠ S.normal p → (laneMinimum : ℤ) ≤ (S.box p).upper j - (S.box p).lower j) →
      Nonempty (∀ p : Fin S.count ⊕ Fin S.count,
        BoundaryRetainingLane P (L.boundaryClip p) W (boundaryInward forward p)
          (D.targetOffset (boundaryInward forward p) (L.boundaryClip p).phaseGroup) terminalMin) := by
  obtain ⟨laneMinimum, hMin, build⟩ := hP.exists_uniform_boundaryRetainingBridge movie
  refine ⟨laneMinimum, hMin, ?_⟩
  intro M hM face upper bound forward U S W B κ I obstacle minimum central gap margin L pad slotWidth terminalMin D hPad hWidth
  have lane (p : Fin S.count ⊕ Fin S.count) :
      Nonempty (BoundaryRetainingLane P (L.boundaryClip p) W (boundaryInward forward p)
        (D.targetOffset (boundaryInward forward p) (L.boundaryClip p).phaseGroup) terminalMin) := by
    let C := L.boundaryClip p
    let side := boundaryInward forward p
    let height := D.targetOffset side C.phaseGroup
    have hs := D.targetOffset_spec side C.phaseGroup
    have hp : C.width ≤ height := (L.boundaryClip_width p).2.le.trans (hPad.trans hs.1)
    have wide (j : Fin 3) (hj : j ≠ C.normal) :
        (laneMinimum : ℤ) ≤ C.footprint.upper j - C.footprint.lower j := by
      obtain ⟨q, hNormal, hDim⟩ := L.boundaryClip_transverse p j hj
      have he : movie.succAbove j ≠ S.normal q := fun he =>
        hj ((Fin.succAbove_right_injective (he.trans (S.clipNormal_eq q).symm)).trans hNormal.symm)
      change (laneMinimum : ℤ) ≤ (L.boundaryClip p).footprint.upper j - (L.boundaryClip p).footprint.lower j
      rw [hDim]
      exact hWidth q (movie.succAbove j) he
    obtain ⟨a, t, X, hal, hau, htl, htu, ha, ht, hphase, hc, hw, he, hr, hd, hf, hq⟩ :=
      build M hM C W side height terminalMin (L.boundaryClip_face p) hp hs.2.1 hs.2.2.1 wide
    exact ⟨⟨a, t, X, ⟨hal, hau⟩, ⟨htl, htu⟩, ha, ht, hphase, hc, hw, he, hr, hd, hf, hq⟩⟩
  exact ⟨fun p => Classical.choice (lane p)⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.RecodingLayout

