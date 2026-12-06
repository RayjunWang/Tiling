import Theorems.RectangleTilingsCollectorPhaseChronology
import Theorems.RectangleTilingsRecodedStreamBridges

/-! Exact active and waiting stream regions on every literal collector slab. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}

/-- A stream passes through every earlier collector slab and has only
its incoming port in the assigned slab. Later slabs contain no part
of that stream. -/
theorem collectorCell_readback (X : StraightMovieBridge M movie)
    (C : LiteralMovieChronology start finish M) (q : Fin C.count)
    (hCut : X.cut ≤ start) (hArrival : X.arrival = (C.cell q.val).lower)
    (hFit : X.arrivalWidth ≤ (C.cell q.val).width) (k : ℕ) (hk : k < C.count) :
    let I := C.cell k
    X.cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) =
      if k < q.val then extrudedRegion movie I.lower I.width X.outgoing.footprint.finsetCells
      else if k = q.val then X.incoming.movieCells else ∅ := by
  intro I
  have hW : I.lower + (I.width : ℤ) = I.upper := by
    have h := I.width_cast
    omega
  rcases lt_trichotomy k q.val with hb | he | ha
  · rw [if_pos hb, ← hW]
    have hLo : X.cut ≤ I.lower := hCut.trans (C.cell_bounds hk).1
    have hHi : I.upper ≤ X.arrival := by
      rw [hArrival, show I.upper = C.cut (k + 1) from C.cell_upper hk, C.cell_lower q.isLt]
      exact C.cut_mono (by omega) q.isLt.le
    exact X.through_readback I.lower I.width hLo (hW.symm ▸ hHi)
  · subst k
    rw [if_neg (lt_irrefl _), if_pos rfl, ← hW]
    change X.cells.filter (fun u => (C.cell q.val).lower ≤ u movie ∧
      u movie < (C.cell q.val).lower + ((C.cell q.val).width : ℤ)) = X.incoming.movieCells
    rw [← hArrival]
    exact X.arrival_readback _ hFit
  · rw [if_neg (not_lt_of_ge ha.le), if_neg ha.ne.symm]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hU, hLo, _⟩ := Finset.mem_filter.mp hu
    have hEarlier : (C.cell q.val).upper ≤ I.lower := by
      change (C.cell q.val).upper ≤ (C.cell k).lower
      rw [C.cell_upper q.isLt, C.cell_lower hk]
      exact C.cut_mono (by omega) hk.le
    have hEnd : X.arrival + (X.arrivalWidth : ℤ) ≤ (C.cell q.val).upper := by
      rw [hArrival]
      have hw : (X.arrivalWidth : ℤ) ≤ ((C.cell q.val).width : ℤ) := Int.ofNat_le.mpr hFit
      rw [(C.cell q.val).width_cast] at hw
      omega
    exact (not_le_of_gt ((X.movieCells_mem u).mp hU).2.1) (hEnd.trans (hEarlier.trans hLo))

/-- The actual collector reserves on a slab are precisely the incoming
ports assigned there and the wholly continuing parked footprints. -/
theorem collectorBridgeFamily_readback {ι : Type*} (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (C : LiteralMovieChronology start finish M) (receive : ι → Fin C.count)
    (hCut : ∀ p ∈ J, (X p).cut ≤ start)
    (hArrival : ∀ p ∈ J, (X p).arrival = (C.cell (receive p).val).lower)
    (hFit : ∀ p ∈ J, (X p).arrivalWidth ≤ (C.cell (receive p).val).width)
    (k : ℕ) (hk : k < C.count) :
    let I := C.cell k
    let live := J.filter (fun p => k < (receive p).val)
    let here := J.filter (fun p => k = (receive p).val)
    (J.biUnion fun p => (X p).cells).filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) =
      extrudedRegion movie I.lower I.width (live.biUnion fun p => (X p).outgoing.footprint.finsetCells) ∪
        here.biUnion (fun p => (X p).incoming.movieCells) := by
  classical
  intro I live here
  have hEach (p : ι) (hp : p ∈ J) := (X p).collectorCell_readback C (receive p)
    (hCut p hp) (hArrival p hp) (hFit p hp) k hk
  rw [extrudedRegion_biUnion]
  ext u
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_union, live, here]
  constructor
  · rintro ⟨⟨p, hp, hu⟩, htime⟩
    have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) :=
      Finset.mem_filter.mpr ⟨hu, htime⟩
    rw [hEach p hp] at hClip
    rcases lt_trichotomy k (receive p).val with hb | he | ha
    · simp only [if_pos hb] at hClip
      exact Or.inl ⟨p, ⟨hp, hb⟩, hClip⟩
    · simp only [if_neg (not_lt_of_ge he.ge), if_pos he] at hClip
      exact Or.inr ⟨p, ⟨hp, he⟩, hClip⟩
    · simpa only [if_neg (not_lt_of_ge ha.le), if_neg ha.ne.symm, Finset.notMem_empty] using hClip
  · rintro (⟨p, ⟨hp, hb⟩, hu⟩ | ⟨p, ⟨hp, he⟩, hu⟩)
    · have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) := by
        rw [hEach p hp, if_pos hb]
        exact hu
      obtain ⟨hs, ht⟩ := Finset.mem_filter.mp hClip
      exact ⟨⟨p, hp, hs⟩, ht⟩
    · have hClip : u ∈ (X p).cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) := by
        rw [hEach p hp, if_neg (not_lt_of_ge he.ge), if_pos he]
        exact hu
      obtain ⟨hs, ht⟩ := Finset.mem_filter.mp hClip
      exact ⟨⟨p, hp, hs⟩, ht⟩

end ContinuousRectangleTilings.StraightMovieBridge
