import Theorems.RectangleTilingsAttachedCapFirstTiming
import Theorems.RectangleTilingsStandaloneCapParkedPrefix

/-! Determine the exact first inward clock and its reserved endpoint tag
from the actual schedule. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

inductive UpperCapInwardClock (F : S.BackwardEventChronology) (T : UpperCapRecodingWindow S) (events : ℕ) : Type
  | standalone (face : T.window.upper = A.upper movie - (top : ℤ))
      (initial : S.finalOutsideCut ≤ T.window.lower) : UpperCapInwardClock F T events
  | attached (c : Finset (PhysicalMovieEvent ι)) (mem : c ∈ S.clusters) (direction : S.towardCollector c = false)
      (window : T.window = S.recodingInterval c)
      (last : ∀ d ∈ S.clusters, d ≠ c → (S.band d).upper < (S.band c).lower)
      (first : 0 < F.timeline.count)
      (cell : F.tag 0 = some ⟨c, Finset.mem_filter.mpr ⟨mem, direction⟩⟩)
      (start : S.finalOutsideCut = (S.band c).upper)
      (cut : F.timeline.cut 1 = -T.window.lower)
      (emission : T.window.upper = (S.band c).lower)
      (endpoint : Fin events) (endpoint_zero : endpoint.val = 0) : UpperCapInwardClock F T events

namespace UpperCapInwardClock

def event {F : S.BackwardEventChronology} {T : UpperCapRecodingWindow S} {events : ℕ} :
    UpperCapInwardClock F T events → Option (Fin events)
  | .standalone _ _ => none
  | .attached _ _ _ _ _ _ _ _ _ _ e _ => some e

theorem exists_for_actualSchedule (F : S.BackwardEventChronology) (T : UpperCapRecodingWindow S)
    (hLength : 0 < length) (events : ℕ) (hEvents : F.timeline.count ≤ events) :
    Nonempty (UpperCapInwardClock F T events) := by
  rcases T.location with ⟨hFace, hLoc⟩ | ⟨c, hc, _, hDir, hWindow, hEarlier⟩
  · exact ⟨.standalone hFace (T.finalOutsideCut_le_standalone_start hLength hLoc)⟩
  · have hLast (d : Finset (PhysicalMovieEvent ι)) (hd : d ∈ S.clusters) (hne : d ≠ c) :
        (S.band d).upper < (S.band c).lower := by
      have h := hEarlier d hd hne
      have hN := Int.natCast_nonneg S.recodingHeight
      omega
    obtain ⟨hFirst, hCell, hStart, hCut, hEmit⟩ := T.attached_first_backward_timing F hLength c hc hDir hWindow hLast
    exact ⟨.attached c hc hDir hWindow hLast hFirst hCell hStart hCut hEmit ⟨0, hFirst.trans_le hEvents⟩ rfl⟩

end UpperCapInwardClock
end ContinuousRectangleTilings.ScheduledDirectionalMovie
