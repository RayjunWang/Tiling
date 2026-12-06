import Theorems.RectangleTilingsScheduledDirectionalMovie

/-! The same global set of source keys bounds held lanes in every event. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open scoped BigOperators

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

/-- Each original cohort, run and cap is counted once in the complete movie.
Every prefix or single parking request selects a subset of these keys. -/
theorem card_bridge_keys_le
    (ordinaryCount : ↥S.clusters → ℕ) (ordinaryBound runCount lowerCount upperCount : ℕ)
    (hOrdinary : ∀ c, ordinaryCount c ≤ ordinaryBound) :
    Fintype.card ((Σ c : ↥S.clusters, Fin (ordinaryCount c)) ⊕
      (Fin runCount ⊕ (Fin lowerCount ⊕ Fin upperCount))) ≤
      3 * countBound * ordinaryBound + runCount + lowerCount + upperCount := by
  have hSum : (∑ c : ↥S.clusters, ordinaryCount c) ≤ 3 * countBound * ordinaryBound := by
    calc
      _ ≤ ∑ _c : ↥S.clusters, ordinaryBound := Finset.sum_le_sum (fun c _ => hOrdinary c)
      _ = S.clusters.card * ordinaryBound := by simp
      _ ≤ _ := Nat.mul_le_mul_right ordinaryBound S.count
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  omega

theorem card_grouped_rooms_le
    (roomCount : ↥S.clusters → ℕ) (roomBound lowerRooms upperRooms : ℕ)
    (hRoom : ∀ c, roomCount c ≤ roomBound) :
    Fintype.card ((Σ c : ↥S.clusters, Fin (roomCount c)) ⊕ (Fin lowerRooms ⊕ Fin upperRooms)) ≤
      3 * countBound * roomBound + lowerRooms + upperRooms := by
  have h := S.card_bridge_keys_le roomCount roomBound 0 lowerRooms upperRooms hRoom
  simpa only [Fintype.card_sum, Fintype.card_fin, Nat.zero_add, Nat.add_zero, Nat.add_assoc] using h

omit [DecidableEq ι] in
/-- The ordinary chart sees only the current run reservations, previously
parked lanes, and complete held array rooms. Its count has a bound as soon
as the original source and room counts have been selected. -/
theorem card_stationary_prefix_le
    {κ η : Type} (runs : Finset ι) (lanes : Finset κ) (rooms : Finset η)
    (hRun : runs.card ≤ countBound) (sourceBound roomBound : ℕ)
    (hSource : lanes.card ≤ sourceBound) (hRoom : rooms.card ≤ roomBound) :
    Fintype.card (↥runs ⊕ (↥rooms ⊕ ↥lanes)) ≤ countBound + roomBound + sourceBound := by
  simpa only [Fintype.card_sum, Fintype.card_coe, Nat.add_assoc] using
    Nat.add_le_add hRun (Nat.add_le_add hRoom hSource)

end ContinuousRectangleTilings.ScheduledDirectionalMovie
