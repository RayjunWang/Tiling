import Theorems.RectangleTilingsScheduledMovieRestore

/-! Recover the original padded run-event witness at the actual packet
assignment, independently of the allocator's choice proof. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

theorem runBand_contains_original_of_contacts
    (A B : HalfOpenLatticeBox 4) (movie : Fin 4) (bottom top padding : ℕ) (band : EventInterval)
    (hLow : if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
      else band.lower + (padding : ℤ) ≤ B.lower movie)
    (hHigh : if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
      else B.upper movie + (padding : ℤ) ≤ band.upper) :
    runBandLower A movie bottom band ≤ B.lower movie ∧
      B.upper movie ≤ runBandUpper A movie top band := by
  constructor
  · by_cases he : B.lower movie = A.lower movie
    · rw [if_pos he] at hLow
      rw [runBandLower, if_pos hLow, he]
    · rw [if_neg he] at hLow
      have hh : runBandLower A movie bottom band ≤ band.lower := by unfold runBandLower; split <;> omega
      omega
  · by_cases he : B.upper movie = A.upper movie
    · rw [if_pos he] at hHigh
      rw [runBandUpper, if_pos hHigh, he]
    · rw [if_neg he] at hHigh
      have hh : band.upper ≤ runBandUpper A movie top band := by unfold runBandUpper; split <;> omega
      omega

/-- Distinct cap-extended event windows cannot both contain the same
positive literal physical movie interval. -/
theorem ScheduledRunReserve.owner_unique {β : Type}
    {A B W : HalfOpenLatticeBox 4} {movie normal : Fin 4} {bottom top expansion : ℕ}
    (ordered : List β) (band : β → EventInterval) (owner candidate : β)
    (R : ScheduledRunReserve A B W movie normal bottom top expansion (band owner))
    (hOwner : owner ∈ ordered) (hCandidate : candidate ∈ ordered)
    (hOrder : ordered.Pairwise fun c d => (band c).upper < (band d).lower)
    (hBands : ∀ c ∈ ordered, A.lower movie + (bottom : ℤ) ≤ (band c).lower ∧
      (band c).upper ≤ A.upper movie - (top : ℤ))
    (hPositive : B.lower movie < B.upper movie)
    (hContains : runBandLower A movie bottom (band candidate) ≤ B.lower movie ∧
      B.upper movie ≤ runBandUpper A movie top (band candidate)) : owner = candidate := by
  by_contra hne
  have hO := hBands owner hOwner
  have hC := hBands candidate hCandidate
  have hRaw := R.contains_hole movie
  have hIn := R.in_band
  rcases distinct_movieBand_order ordered band hOrder hOwner hCandidate hne with h | h
  · have hs := runBands_ordered A movie bottom top (band owner) (band candidate) hO.2 hC.1 h hO.1 hC.2
    omega
  · have hs := runBands_ordered A movie bottom top (band candidate) (band owner) hC.2 hO.1 h hC.1 hO.2
    omega

namespace ScheduledDirectionalMovie

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

/-- The allocator's actual owner has exactly the original source tag
and the original early-padding inequalities. -/
theorem run_events_at_assignment
    (hPositive : ∀ r : PhysicalRunIndex I kind, (B r.val).lower movie < (B r.val).upper movie)
    (r : PhysicalRunIndex I kind) :
    Sum.inr r.val ∈ S.assign r ∧
      (if (B r.val).lower movie = A.lower movie then
        (S.band (S.assign r)).lower = A.lower movie + (bottom : ℤ)
        else (S.band (S.assign r)).lower + (S.padding : ℤ) ≤ (B r.val).lower movie) ∧
      (if (B r.val).upper movie = A.upper movie then
        (S.band (S.assign r)).upper = A.upper movie - (top : ℤ)
        else (B r.val).upper movie + (S.padding : ℤ) ≤ (S.band (S.assign r)).upper) := by
  obtain ⟨b, hb, hTag, hLow, hHigh⟩ := S.run_events r.val r.property.1 r.property.2
  have hb' : b ∈ S.ordered := by
    apply List.mem_toFinset.mp
    rw [S.order_cover]
    exact hb
  have hBounds (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.ordered) :
      A.lower movie + (bottom : ℤ) ≤ (S.band c).lower ∧
        (S.band c).upper ≤ A.upper movie - (top : ℤ) := by
    have hc' : c ∈ S.clusters := by rw [← S.order_cover]; exact List.mem_toFinset.mpr hc
    exact ⟨(S.band_bounds c hc').1, (S.band_bounds c hc').2.2.1⟩
  have hSame := (S.packet r).geometry.owner_unique S.ordered S.band (S.assign r) b
    (S.assigned r) hb' S.order_separated hBounds (hPositive r)
    (runBand_contains_original_of_contacts A (B r.val) movie bottom top S.padding (S.band b) hLow hHigh)
  rw [hSame]
  exact ⟨hTag, hLow, hHigh⟩

end ScheduledDirectionalMovie
end ContinuousRectangleTilings
