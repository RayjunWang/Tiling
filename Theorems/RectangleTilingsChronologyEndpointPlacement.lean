import Theorems.RectangleTilingsEndpointArrayPlacement
import Theorems.RectangleTilingsActualForwardEventChronology
import Theorems.RectangleTilingsActualBackwardEventChronology

/-! Exact chronology slots use a room budget determined before the movie is realized. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

theorem ForwardEventChronology.endpoint_count_le (F : S.ForwardEventChronology) :
    F.timeline.count ≤ 6 * countBound + 1 := by
  have hc : S.forwardEvents.card ≤ 3 * countBound :=
    (show S.forwardEvents.card ≤ S.clusters.card from Finset.card_filter_le _ _).trans S.count
  have hn := F.count_le
  omega

theorem BackwardEventChronology.endpoint_count_le (F : S.BackwardEventChronology) :
    F.timeline.count ≤ 6 * countBound + 1 := by
  have hc : S.backwardEvents.card ≤ 3 * countBound :=
    (show S.backwardEvents.card ≤ S.clusters.card from Finset.card_filter_le _ _).trans S.count
  have hn := F.count_le
  omega

end ScheduledDirectionalMovie

namespace ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale n : ℕ} {M : ℕ+} {events : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {reverse : Bool} {gap : ℕ}

def EndpointArrayPlacement.empty (room : MovieEndpointTag M events → HalfOpenLatticeBox 3)
    (reverse : Bool) (gap : ℕ) : EndpointArrayPlacement room reverse gap (ArrayBoundary.empty P movie scale) where
  tag := fun _ => (none, reverse, ⟨0, M.pos⟩)
  side := fun _ hp => (Finset.notMem_empty _ hp).elim
  residue := fun _ hp => (Finset.notMem_empty _ hp).elim
  nested := fun _ hp => (Finset.notMem_empty _ hp).elim
  sameRoomSeparated := fun _ hp => (Finset.notMem_empty _ hp).elim

theorem PrefixArrayHistory.exists_chronologyEndpointPlacement {ι : Type}
    {initial : ArrayBoundary P movie scale} (kind : Fin n → Option ι)
    (emitted : ι → ArrayBoundary P movie scale)
    (H : PrefixArrayHistory initial (fun e => (kind e).elim (ArrayBoundary.empty P movie scale) emitted))
    (count_le : n ≤ events) (k : ℕ) (L : EndpointArrayPlacement room reverse gap initial)
    (hL : ∀ p ∈ initial.carriers, (L.tag p).1 = none)
    (eventRooms : ∀ e c, kind e = some c → ∃ E : EndpointArrayPlacement room reverse gap (emitted c),
      ∀ p ∈ (emitted c).carriers, (E.tag p).1 = some (Fin.castLE count_le e)) :
    Nonempty (EndpointArrayPlacement room reverse gap (H.state k)) := by
  let origin (e : Option (Fin n)) := e.map (Fin.castLE count_le)
  have hInject : Function.Injective origin := by
    intro a b h
    cases a <;> cases b
    · rfl
    · simp [origin] at h
    · simp [origin] at h
    · have he := Option.some.inj h
      exact congrArg some (Fin.ext (congrArg (fun p : Fin events => p.val) he))
  have hAll (e : Fin n) :
      ∃ E : EndpointArrayPlacement room reverse gap ((kind e).elim (ArrayBoundary.empty P movie scale) emitted),
      ∀ p ∈ ((kind e).elim (ArrayBoundary.empty P movie scale) emitted).carriers,
        (E.tag p).1 = origin (some e) := by
    cases h : kind e with
    | none =>
      simp only [Option.elim_none]
      exact ⟨EndpointArrayPlacement.empty room reverse gap, fun _ hp => (Finset.notMem_empty _ hp).elim⟩
    | some c => exact eventRooms e c h
  choose E hE using hAll
  exact H.exists_endpointArrayPlacement k L E origin hInject hL hE

end ProjectedArray
end ContinuousRectangleTilings
