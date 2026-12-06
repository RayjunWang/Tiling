import Theorems.RectangleTilingsPreparedInwardRunPackets
import Theorems.RectangleTilingsChronologyEndpointPlacement
import Theorems.RectangleTilingsMovieSubchronology
import Theorems.RectangleTilingsCausalSideRunCoverage

/-! A right suffix retains the literal slot indices of the original
schedule. The cap's own ports use the dedicated last summand. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

namespace ScheduledDirectionalMovie.BackwardEventChronology

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap K maxWidth expansion a count : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap K maxWidth expansion a count}
  (F : S.BackwardEventChronology)

def originalIndex (n : ℕ) (hn : n ≤ F.timeline.count) :
    Fin (F.timeline.drop n hn).count ↪ Fin F.timeline.count where
  toFun k := ⟨n + k.val, by
    have h := k.isLt
    change k.val < F.timeline.count - n at h
    omega⟩
  inj' := by
    intro p q h
    have he := congrArg Fin.val h
    change n + p.val = n + q.val at he
    exact Fin.ext (Nat.add_left_cancel he)

theorem channelOwner_prefix_tail {β : Type} (n : ℕ) (hn : n ≤ F.timeline.count)
    (owner : ↥S.backwardEvents → Finset β) :
    ((Finset.univ : Finset (Fin n)).biUnion fun k => (F.tag k.val).elim ∅ owner) ∪
      ((Finset.univ : Finset (Fin (F.timeline.drop n hn).count)).biUnion
        fun k => (F.tag (n + k.val)).elim ∅ owner) = Finset.univ.biUnion owner := by
  rw [← F.channelOwner_union owner]
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨k.castLE hn, hk⟩
    · exact ⟨F.originalIndex n hn k, hk⟩
  · rintro ⟨k, hk⟩
    by_cases h : k.val < n
    · exact Or.inl ⟨⟨k.val, h⟩, hk⟩
    · have hRest : k.val - n < (F.timeline.drop n hn).count := by
        change k.val - n < F.timeline.count - n
        have := k.isLt
        omega
      refine Or.inr ⟨⟨k.val - n, hRest⟩, ?_⟩
      simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt h)] using hk

end ScheduledDirectionalMovie.BackwardEventChronology

namespace ActualDirectionalMoviePlan.Prepared

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}

abbrev backwardPorts := (L.D.sizing R K).portsPerCell U.early K

def backwardTailAddress (F : S.BackwardEventChronology) (n : ℕ) (hn : n ≤ F.timeline.count) :
    Fin (F.timeline.drop n hn).count × Fin (backwardPorts (L := L)) ↪ L.BankKey where
  toFun p := .inr (.inl ((F.originalIndex n hn p.1).castLE F.endpoint_count_le, p.2))
  inj' := by
    intro p q h
    have he := Sum.inl.inj (Sum.inr.inj h)
    refine Prod.ext ((F.originalIndex n hn).injective (Fin.ext ?_)) ?_
    · exact congrArg (fun x => x.1.val) he
    · exact congrArg (fun x : Fin (ActualOutsideMovieScalars.eventSlots K) × Fin (backwardPorts (L := L)) => x.2) he

def upperCapAddress {ports : ℕ} (hPorts : ports ≤ (L.D.sizing R K).capPorts) :
    Fin ports ↪ L.BankKey where
  toFun p := .inr (.inr (p.castLE hPorts))
  inj' := by
    intro p q h
    have he := Sum.inr.inj (Sum.inr.inj h)
    exact Fin.ext (congrArg (fun x : Fin ((L.D.sizing R K).capPorts) => x.val) he)

theorem upperCapAddress_ne_tailAddress {ports : ℕ} (hPorts : ports ≤ (L.D.sizing R K).capPorts)
    (F : S.BackwardEventChronology) (n : ℕ) (hn : n ≤ F.timeline.count)
    (p : Fin ports) (q : Fin (F.timeline.drop n hn).count × Fin (backwardPorts (L := L))) :
    upperCapAddress hPorts p ≠ backwardTailAddress F n hn q := by
  intro he
  change Sum.inr (Sum.inr (p.castLE hPorts)) =
    (Sum.inr (Sum.inl ((F.originalIndex n hn q.1).castLE F.endpoint_count_le, q.2)) : L.BankKey) at he
  exact Sum.inr_ne_inl (Sum.inr.inj he)

end ActualDirectionalMoviePlan.Prepared
end ContinuousRectangleTilings
