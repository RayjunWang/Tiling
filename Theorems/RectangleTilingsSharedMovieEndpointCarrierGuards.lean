import Theorems.RectangleTilingsSharedMovieEndpointGrid
import Theorems.RectangleTilingsNativeForeignClearance

/-! Distinct actual endpoint rooms give separation between cohorts.
The existing within-room carrier guards remain literal. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

theorem carrierPairwise_of_rooms {ι : Type} {M : ℕ+} {events : ℕ}
    {A : HalfOpenLatticeBox 3} {I : Finset ι} {O : ι → HalfOpenLatticeBox 3}
    {side width depth margin outerMargin guard : ℕ}
    (X : SharedMovieEndpointGrid M events A I O side width depth margin outerMargin guard)
    {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} (B : ArrayBoundary P movie scale)
    (assign : ArrayCarrier P → MovieEndpointTag M events) (gap : ℕ) (hGap : gap ≤ margin)
    (hFits : ∀ p ∈ B.carriers, (arrayFootprint movie (B.atom p) scale).IsNestedIn (X.room (assign p)))
    (hWithin : (B.carriers : Set (ArrayCarrier P)).Pairwise fun p q => assign p = assign q →
      (arrayFootprint movie (B.atom p) scale).SeparatedBy (arrayFootprint movie (B.atom q) scale) (gap : ℤ)) :
    (B.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (B.atom p) scale).SeparatedBy (arrayFootprint movie (B.atom q) scale) (gap : ℤ) := by
  intro p hp q hq hn
  by_cases he : assign p = assign q
  · exact hWithin hp hq hn he
  · obtain ⟨j, hj⟩ := X.roomPair he
    have hG : (gap : ℤ) ≤ margin := Int.ofNat_le.mpr hGap
    have h : (X.room (assign p)).SeparatedBy (X.room (assign q)) (gap : ℤ) :=
      ⟨j, hj.imp (fun hh => by omega) (fun hh => by omega)⟩
    have h₂ := h.mono_endpoints (fun j => ⟨(hFits p hp j).1, (hFits p hp j).2.2⟩)
    exact (h₂.symm.mono_endpoints (fun j => ⟨(hFits q hq j).1, (hFits q hq j).2.2⟩)).symm

end ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

