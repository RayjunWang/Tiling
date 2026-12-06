import Theorems.RectangleTilingsActualForwardEventChronology
import Theorems.RectangleTilingsScheduledRunPacketReflection

/-! The right-hand chronology is enumerated in the direction toward
the collector, retaining original cluster tags.  Its clock is a literal
reflection of time, not an assumed reflected scheduler.  The terminal
cut is the last original event or the actual collector upper face.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

def finalOutsideCut : ℤ :=
  (insert (S.time.lo + (length : ℤ)) (S.clusters.image fun c => (S.eventParkingSpan c).upper)).max' (by simp)

theorem collector_le_finalOutsideCut : S.time.lo + (length : ℤ) ≤ S.finalOutsideCut :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem eventParkingSpan_le_finalOutsideCut (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) :
    (S.eventParkingSpan c).upper ≤ S.finalOutsideCut := by
  unfold finalOutsideCut
  exact Finset.le_max'
    (insert (S.time.lo + (length : ℤ)) (S.clusters.image fun d => (S.eventParkingSpan d).upper))
    (S.eventParkingSpan c).upper (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, hc, rfl⟩))

theorem finalOutsideCut_bounds :
    A.lower movie + (bottom : ℤ) ≤ S.finalOutsideCut ∧ S.finalOutsideCut ≤ A.upper movie - (top : ℤ) := by
  constructor
  · have h := S.time.within.1
    have hf := S.collector_le_finalOutsideCut
    omega
  · apply Finset.max'_le
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact S.time.within.2
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
      exact (S.eventParkingSpan_bounds c hc).2.2.1

theorem finalOutsideCut_phase : S.finalOutsideCut ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] := by
  have hm := Finset.max'_mem
    (insert (S.time.lo + (length : ℤ)) (S.clusters.image fun c => (S.eventParkingSpan c).upper)) (by simp)
  change S.finalOutsideCut ∈ insert (S.time.lo + (length : ℤ))
    (S.clusters.image fun c => (S.eventParkingSpan c).upper) at hm
  rcases Finset.mem_insert.mp hm with h | hm
  · rw [h]
    exact S.time.upper_phase
  · obtain ⟨c, hc, h⟩ := Finset.mem_image.mp hm
    rw [← h]
    exact (S.eventParkingSpan_phases c hc).2

def finalOutsideWidth : ℕ := (A.upper movie - (top : ℤ) - S.finalOutsideCut).toNat

theorem finalOutsideWidth_cast : (S.finalOutsideWidth : ℤ) = A.upper movie - (top : ℤ) - S.finalOutsideCut :=
  Int.toNat_of_nonneg (sub_nonneg.mpr S.finalOutsideCut_bounds.2)

def backwardEvents : Finset (Finset (PhysicalMovieEvent ι)) := S.clusters.filter fun c => S.towardCollector c = false

theorem finalOutsideCut_collector_or_last_backward (hLength : 0 < length) :
    S.finalOutsideCut = S.time.lo + (length : ℤ) ∨
      ∃ c ∈ S.backwardEvents, S.finalOutsideCut = (S.eventParkingSpan c).upper := by
  by_cases h : S.finalOutsideCut = S.time.lo + (length : ℤ)
  · exact Or.inl h
  have hm := Finset.max'_mem
    (insert (S.time.lo + (length : ℤ)) (S.clusters.image fun c => (S.eventParkingSpan c).upper)) (by simp)
  change S.finalOutsideCut ∈ insert (S.time.lo + (length : ℤ))
    (S.clusters.image fun c => (S.eventParkingSpan c).upper) at hm
  rcases Finset.mem_insert.mp hm with he | hm
  · exact (h he).elim
  obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hm
  have hd : S.towardCollector c = false := by
    cases hs : S.towardCollector c
    · rfl
    · have hp := S.eventParkingSpan_collectorPosition c hc
      simp only [if_pos hs] at hp
      have hf := S.collector_le_finalOutsideCut
      have hpos := Int.natCast_pos.mpr hLength
      omega
  exact Or.inr ⟨c, Finset.mem_filter.mpr ⟨hc, hd⟩, he.symm⟩

structure BackwardEventChronology where
  timeline : LiteralMovieChronology (-S.finalOutsideCut) (-(S.time.lo + (length : ℤ))) M
  tag : ℕ → Option ↥S.backwardEvents
  count_le : timeline.count ≤ 2 * S.backwardEvents.card + 1
  tag_read : ∀ k < timeline.count, ∀ c : ↥S.backwardEvents,
    tag k = some c ↔ timeline.cell k = (S.eventParkingSpan c.val).reflectTime 0
  gap_read : ∀ k < timeline.count,
    tag k = none ↔ ∀ c ∈ S.backwardEvents, timeline.cell k ≠ (S.eventParkingSpan c).reflectTime 0
  original_cells : ∀ c : ↥S.backwardEvents, ∃ k < timeline.count, tag k = some c
  gap_previous : ∀ k < timeline.count, tag k = none →
    0 < k ∧ ∃ c : ↥S.backwardEvents, tag (k - 1) = some c
  empty_iff : timeline.count = 0 ↔ S.backwardEvents = ∅

theorem exists_backwardEventChronology (hLength : 0 < length) : Nonempty (BackwardEventChronology S) := by
  let F := S.backwardEvents
  let span := fun c => (S.eventParkingSpan c).reflectTime 0
  have hMem (c : Finset (PhysicalMovieEvent ι)) : c ∈ F ↔ c ∈ S.clusters ∧ S.towardCollector c = false := Finset.mem_filter
  have hBand (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ F) :
      -S.finalOutsideCut ≤ (span c).lower ∧ (span c).lower < (span c).upper ∧
        (span c).upper ≤ -(S.time.lo + (length : ℤ)) := by
    obtain ⟨hc, hd⟩ := (hMem c).mp hc
    have hFinal := S.eventParkingSpan_le_finalOutsideCut c hc
    have hp := (S.eventParkingSpan_bounds c hc).2.1
    have hPosition := S.eventParkingSpan_collectorPosition c hc
    simp only [hd, Bool.false_eq_true, if_false] at hPosition
    dsimp only [span, EventInterval.reflectTime]
    omega
  have hPhase (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ F) :
      (span c).lower ≡ -S.finalOutsideCut [ZMOD (M : ℤ)] ∧
        (span c).upper ≡ -S.finalOutsideCut [ZMOD (M : ℤ)] := by
    have h := S.eventParkingSpan_phases c ((hMem c).mp hc).1
    change 0 - _ ≡ -S.finalOutsideCut [ZMOD (M : ℤ)] ∧ 0 - _ ≡ -S.finalOutsideCut [ZMOD (M : ℤ)]
    simpa only [zero_sub] using
      And.intro (h.2.trans S.finalOutsideCut_phase.symm).neg (h.1.trans S.finalOutsideCut_phase.symm).neg
  have hApart : (F : Set _).Pairwise fun c d => (span c).Separated (span d) := by
    intro c hc d hd hne
    have h := S.eventParkingSpan_order c d ((hMem c).mp hc).1 ((hMem d).mp hd).1 hne
    dsimp only [EventInterval.Separated, span, EventInterval.reflectTime] at *
    omega
  obtain ⟨C, hCount, hCells, hPrevious⟩ := exists_taggedEventChronology F span
    (-S.finalOutsideCut) (-(S.time.lo + (length : ℤ))) M (neg_le_neg S.collector_le_finalOutsideCut)
    (S.time.upper_phase.trans S.finalOutsideCut_phase.symm).neg hBand hPhase hApart
  have hUnique {c d : ↥F} (he : span c.val = span d.val) : c = d := by
    apply Subtype.ext
    by_contra hn
    have hp := hApart c.property d.property hn
    have hPos := (hBand c.val c.property).2.1
    rw [he] at hPos
    rcases hp with hp | hp <;> rw [he] at hp <;> omega
  let tag (k : ℕ) : Option ↥F := if h : ∃ c : ↥F, C.cell k = span c.val then some h.choose else none
  have hTag (k : ℕ) (c : ↥F) : tag k = some c ↔ C.cell k = span c.val := by
    constructor
    · intro he
      unfold tag at he
      split at he
      · rename_i h
        have hc : h.choose = c := Option.some.inj he
        exact hc ▸ h.choose_spec
      · contradiction
    · intro he
      have h : ∃ c : ↥F, C.cell k = span c.val := ⟨c, he⟩
      have hc : h.choose = c := hUnique (h.choose_spec.symm.trans he)
      simp only [tag, dif_pos h, hc]
  have hGap (k : ℕ) : tag k = none ↔ ∀ c ∈ F, C.cell k ≠ span c := by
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
  have hFirst (hPos : 0 < C.count) : ∃ c : ↥F, C.cell 0 = span c.val := by
    have hStrict : -S.finalOutsideCut < -(S.time.lo + (length : ℤ)) := by
      have h0 := C.increasing 0 hPos
      have hm := C.cut_mono hPos le_rfl
      change C.cut (0 + 1) ≤ C.cut C.count at hm
      rw [C.origin] at h0
      rw [C.final] at hm
      exact h0.trans_le hm
    rcases S.finalOutsideCut_collector_or_last_backward hLength with he | ⟨c, hc, hUpper⟩
    · omega
    · obtain ⟨j, hj, hRead⟩ := hCells c hc
      have hLo : (C.cell 0).lower = (C.cell j).lower := by
        rw [C.cell_lower hPos, C.origin, hRead]
        dsimp only [span, EventInterval.reflectTime]
        omega
      have hj0 : 0 = j := C.cell_index_of_lower_eq hPos hj hLo
      exact ⟨⟨c, hc⟩, hj0.symm ▸ hRead⟩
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
