import Theorems.RectangleTilingsTaggedEventChronology
import Theorems.RectangleTilingsInitialOutsideEventReadback

/-! The actual forward suffix starts after the proved lower bootstrap
and ends at the literal collector.  Every event cell carries its
original cluster tag, and every gap has an immediately preceding event.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

def forwardEvents : Finset (Finset (PhysicalMovieEvent ι)) := S.clusters.filter fun c => S.towardCollector c = true

structure ForwardEventChronology where
  timeline : LiteralMovieChronology S.initialOutsideCut S.time.lo M
  tag : ℕ → Option ↥S.forwardEvents
  count_le : timeline.count ≤ 2 * S.forwardEvents.card + 1
  tag_read : ∀ k < timeline.count, ∀ c : ↥S.forwardEvents,
    tag k = some c ↔ timeline.cell k = S.eventParkingSpan c.val
  gap_read : ∀ k < timeline.count,
    tag k = none ↔ ∀ c ∈ S.forwardEvents, timeline.cell k ≠ S.eventParkingSpan c
  original_cells : ∀ c : ↥S.forwardEvents, ∃ k < timeline.count, tag k = some c
  gap_previous : ∀ k < timeline.count, tag k = none →
    0 < k ∧ ∃ c : ↥S.forwardEvents, tag (k - 1) = some c
  empty_iff : timeline.count = 0 ↔ S.forwardEvents = ∅

theorem exists_forwardEventChronology (hLength : 0 < length) : Nonempty (ForwardEventChronology S) := by
  let F := S.forwardEvents
  have hMem (c : Finset (PhysicalMovieEvent ι)) : c ∈ F ↔ c ∈ S.clusters ∧ S.towardCollector c = true := Finset.mem_filter
  have hBand (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ F) :
      S.initialOutsideCut ≤ (S.eventParkingSpan c).lower ∧
      (S.eventParkingSpan c).lower < (S.eventParkingSpan c).upper ∧ (S.eventParkingSpan c).upper ≤ S.time.lo := by
    obtain ⟨hc, hd⟩ := (hMem c).mp hc
    have hRead := S.eventParkingSpan_readback c
    simp only [if_pos hd] at hRead
    have hPosition := S.eventParkingSpan_collectorPosition c hc
    simp only [if_pos hd] at hPosition
    exact ⟨hRead.1.symm ▸ S.initialOutsideCut_le_band c hc, (S.eventParkingSpan_bounds c hc).2.1, hPosition⟩
  have hPhase (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ F) :
      (S.eventParkingSpan c).lower ≡ S.initialOutsideCut [ZMOD (M : ℤ)] ∧
        (S.eventParkingSpan c).upper ≡ S.initialOutsideCut [ZMOD (M : ℤ)] := by
    have h := S.eventParkingSpan_phases c ((hMem c).mp hc).1
    exact ⟨h.1.trans S.initialOutsideCut_phase.symm, h.2.trans S.initialOutsideCut_phase.symm⟩
  have hApart : (F : Set _).Pairwise fun c d => (S.eventParkingSpan c).Separated (S.eventParkingSpan d) :=
    fun _ hc _ hd hne => S.eventParkingSpan_order _ _ ((hMem _).mp hc).1 ((hMem _).mp hd).1 hne
  obtain ⟨C, hCount, hCells, hPrevious⟩ := exists_taggedEventChronology F S.eventParkingSpan S.initialOutsideCut S.time.lo M
    S.initialOutsideCut_le_collector (S.time.lower_phase.trans S.initialOutsideCut_phase.symm) hBand hPhase hApart
  have hUnique {c d : ↥F} (he : S.eventParkingSpan c.val = S.eventParkingSpan d.val) : c = d := by
    apply Subtype.ext
    by_contra hn
    have hp := hApart c.property d.property hn
    have hPos := (hBand c.val c.property).2.1
    rw [he] at hPos
    rcases hp with hp | hp <;> rw [he] at hp <;> omega
  let tag (k : ℕ) : Option ↥F := if h : ∃ c : ↥F, C.cell k = S.eventParkingSpan c.val then some h.choose else none
  have hTag (k : ℕ) (c : ↥F) : tag k = some c ↔ C.cell k = S.eventParkingSpan c.val := by
    constructor
    · intro he
      unfold tag at he
      split at he
      · rename_i h
        have hc : h.choose = c := Option.some.inj he
        exact hc ▸ h.choose_spec
      · contradiction
    · intro he
      have h : ∃ c : ↥F, C.cell k = S.eventParkingSpan c.val := ⟨c, he⟩
      have hc : h.choose = c := hUnique (h.choose_spec.symm.trans he)
      simp only [tag, dif_pos h, hc]
  have hGap (k : ℕ) : tag k = none ↔ ∀ c ∈ F, C.cell k ≠ S.eventParkingSpan c := by
    constructor
    · intro he c hc hCell
      have hs := (hTag k ⟨c, hc⟩).mpr hCell
      rw [he] at hs
      contradiction
    · intro hn
      unfold tag
      split
      · rename_i h
        exact (hn h.choose.val h.choose.property h.choose_spec).elim
      · rfl
  have hFirst (hPos : 0 < C.count) : ∃ c : ↥F, C.cell 0 = S.eventParkingSpan c.val := by
    have hStrict : S.initialOutsideCut < S.time.lo := by
      have h0 := C.increasing 0 hPos
      have hm := C.cut_mono hPos le_rfl
      change C.cut (0 + 1) ≤ C.cut C.count at hm
      rw [C.origin] at h0
      rw [C.final] at hm
      exact h0.trans_le hm
    rcases S.initialOutsideCut_collector_or_first_forward hLength with he | ⟨c, hc, hd, _, hLower, _⟩
    · omega
    · have hcF : c ∈ F := (hMem c).mpr ⟨hc, hd⟩
      obtain ⟨j, hj, hRead⟩ := hCells c hcF
      have hLo : (C.cell 0).lower = (C.cell j).lower := by
        rw [C.cell_lower hPos, C.origin, hRead]
        exact hLower
      have hj0 : 0 = j := C.cell_index_of_lower_eq hPos hj hLo
      exact ⟨⟨c, hcF⟩, hj0.symm ▸ hRead⟩
  refine ⟨{
    timeline := C
    tag := tag
    count_le := hCount
    tag_read := fun k _ c => hTag k c
    gap_read := fun k _ => hGap k
    original_cells := ?_
    gap_previous := ?_
    empty_iff := ?_ }⟩
  · intro c
    obtain ⟨k, hk, hRead⟩ := hCells c.val c.property
    exact ⟨k, hk, (hTag k c).mpr hRead⟩
  · intro k hk hNone
    have hkPos : 0 < k := by
      by_contra! hz
      have he : k = 0 := by omega
      obtain ⟨c, hc⟩ := hFirst (by omega)
      subst k
      exact (hGap 0).mp hNone c.val c.property hc
    obtain ⟨c, hc, hCell⟩ := hPrevious k hk hkPos ((hGap k).mp hNone)
    exact ⟨hkPos, ⟨⟨c, hc⟩, (hTag (k - 1) ⟨c, hc⟩).mpr hCell⟩⟩
  · constructor
    · intro hz
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨k, hk, _⟩ := hCells c hc
      omega
    · intro hz
      by_contra! hn
      obtain ⟨c, _⟩ := hFirst (Nat.pos_of_ne_zero hn)
      exact Finset.notMem_empty c.val (hz ▸ c.property)

end ContinuousRectangleTilings.ScheduledDirectionalMovie
