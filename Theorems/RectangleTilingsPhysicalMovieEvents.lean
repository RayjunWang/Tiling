import Theorems.RectangleTilingsMovieEventRecodingSchedule

/-! Allocate literal physical endpoints and whole base runs to periodic bands. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

abbrev PhysicalMovieEvent (ι : Type*) := (ι × Bool) ⊕ ι

private def EventInterval.endpoint (A : EventInterval) (upper : Bool) : ℤ :=
  if upper then A.upper else A.lower

private def eventRow (start finish : ℤ) (padding : ℕ) (A : EventInterval) : EventInterval :=
  if h : max (start + (padding : ℤ)) A.lower ≤ min (finish - (padding : ℤ)) A.upper then
    ⟨max (start + (padding : ℤ)) A.lower, min (finish - (padding : ℤ)) A.upper, h⟩
  else EventInterval.point start

/-- A base run receives one band for its entire movie support. When it
touches an outer face, that band runs up to the fixed cap cut. Other
holes contribute their interior endpoints individually. -/
theorem exists_physicalMovieEventSchedule_with_clearance {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (isRun : ι → Bool) (A : ι → EventInterval)
    (outerStart outerFinish start finish : ℤ) (M bound padding collar : ℕ) (hM : 0 < M) (hCollar : M ∣ collar)
    (work : ℕ → ℕ) (hWork : Monotone work)
    (hPhase : finish ≡ start [ZMOD (M : ℤ)])
    (hCuts : outerStart ≤ start ∧ start + 2 * (padding : ℤ) ≤ finish ∧ finish ≤ outerFinish)
    (hPhysical : ∀ p ∈ I, outerStart ≤ (A p).lower ∧ (A p).upper ≤ outerFinish)
    (hGap : ∀ p ∈ I,
      ((A p).lower = outerStart ∨ start + (padding : ℤ) ≤ (A p).lower) ∧
      ((A p).upper = outerFinish ∨ (A p).upper + (padding : ℤ) ≤ finish))
    (hReach : ∀ p ∈ I, start + (padding : ℤ) ≤ (A p).upper ∧
      (A p).lower + (padding : ℤ) ≤ finish)
    (hRod : ∀ p ∈ I, isRun p = true → (A p).width ≤ bound) :
    ∃ (events : Finset (PhysicalMovieEvent ι)) (clusters : Finset (Finset (PhysicalMovieEvent ι)))
      (ordered : List (Finset (PhysicalMovieEvent ι))) (band : Finset (PhysicalMovieEvent ι) → EventInterval),
      IsEventPartition events clusters ∧ events.card ≤ 3 * I.card ∧ clusters.card ≤ events.card ∧
      ordered.Nodup ∧ ordered.toFinset = clusters ∧
      ordered.Pairwise (fun C D => (band C).upper + 2 * (collar : ℤ) < (band D).lower) ∧
      (∀ C ∈ clusters, start ≤ (band C).lower ∧ (band C).upper ≤ finish ∧
        (band C).lower ≡ start [ZMOD (M : ℤ)] ∧ (band C).upper ≡ start [ZMOD (M : ℤ)] ∧
        (band C).width ≤ eventClusterWorkBound bound (padding + collar) M work events.card ∧
        2 * padding ≤ (band C).width) ∧
      (∀ p ∈ I, isRun p = true → ∃ C ∈ clusters, Sum.inr p ∈ C ∧
        (if (A p).lower = outerStart then (band C).lower = start
          else (band C).lower + (padding : ℤ) ≤ (A p).lower) ∧
        (if (A p).upper = outerFinish then (band C).upper = finish
          else (A p).upper + (padding : ℤ) ≤ (band C).upper)) ∧
      (∀ p ∈ I, isRun p = false →
        ((A p).lower ≠ outerStart → ∃ C ∈ clusters, Sum.inl (p, false) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (A p).lower ∧ (A p).lower + (padding : ℤ) ≤ (band C).upper) ∧
        ((A p).upper ≠ outerFinish → ∃ C ∈ clusters, Sum.inl (p, true) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (A p).upper ∧ (A p).upper + (padding : ℤ) ≤ (band C).upper)) := by
  let ends := (I.product (Finset.univ : Finset Bool)).filter (fun p => isRun p.1 = false ∧
    (A p.1).endpoint p.2 ≠ if p.2 then outerFinish else outerStart)
  let rods := I.filter (fun p => isRun p = true)
  let events := ends.disjSum rods
  let source : PhysicalMovieEvent ι → EventInterval := Sum.elim
    (fun p => EventInterval.point ((A p.1).endpoint p.2)) (fun p => eventRow start finish padding (A p))
  have hEnds : ends.card ≤ 2 * I.card := by
    have h := Finset.card_le_card (Finset.filter_subset (fun p => isRun p.1 = false ∧
      (A p.1).endpoint p.2 ≠ if p.2 then outerFinish else outerStart) (I.product (Finset.univ : Finset Bool)))
    simpa [ends, Finset.card_product, Nat.mul_comm] using h
  have hCount : events.card ≤ 3 * I.card := by
    have hR := Finset.card_le_card (Finset.filter_subset (fun p => isRun p = true) I)
    simp only [events, Finset.card_disjSum]
    change rods.card ≤ I.card at hR
    omega
  have hRow (p : ι) (hp : p ∈ I) :
      (eventRow start finish padding (A p)).lower = max (start + (padding : ℤ)) (A p).lower ∧
      (eventRow start finish padding (A p)).upper = min (finish - (padding : ℤ)) (A p).upper := by
    have hBounds := hReach p hp
    have hOrder := (A p).ordered
    have h : max (start + (padding : ℤ)) (A p).lower ≤ min (finish - (padding : ℤ)) (A p).upper := by omega
    simp [eventRow, h]
  have hEnd (p : ι × Bool) (hp : p ∈ ends) :
      start + (padding : ℤ) ≤ (A p.1).endpoint p.2 ∧ (A p.1).endpoint p.2 + (padding : ℤ) ≤ finish := by
    obtain ⟨p, b⟩ := p
    obtain ⟨hp, _, he⟩ := Finset.mem_filter.mp hp
    have hi := (Finset.mem_product.mp hp).1
    have hP := hReach p hi
    have hG := hGap p hi
    cases b
    · change (A p).lower ≠ outerStart at he
      exact ⟨hG.1.resolve_left he, hP.2⟩
    · change (A p).upper ≠ outerFinish at he
      exact ⟨hP.1, hG.2.resolve_left he⟩
  have hWidth (e : PhysicalMovieEvent ι) (he : e ∈ events) : (source e).width ≤ bound := by
    cases e with
    | inl p => simpa only [source, Sum.elim_inl, EventInterval.width_point] using Nat.zero_le bound
    | inr p =>
      obtain ⟨hp, hr⟩ := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp he)
      obtain ⟨hl, hu⟩ := hRow p hp
      exact (EventInterval.IsInside.width_le ⟨hl.symm ▸ le_max_right _ _, hu.symm ▸ min_le_right _ _⟩).trans
        (hRod p hp hr)
  have hInterior (e : PhysicalMovieEvent ι) (he : e ∈ events) :
      start + (padding : ℤ) ≤ (source e).lower ∧ (source e).upper + (padding : ℤ) ≤ finish := by
    cases e with
    | inl p => exact hEnd p (Finset.inl_mem_disjSum.mp he)
    | inr p =>
      obtain ⟨hp, _⟩ := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp he)
      obtain ⟨hl, hu⟩ := hRow p hp
      change start + (padding : ℤ) ≤ (eventRow start finish padding (A p)).lower ∧
        (eventRow start finish padding (A p)).upper + (padding : ℤ) ≤ finish
      rw [hl, hu]
      omega
  obtain ⟨clusters, ordered, band, hPart, hCard, hNodup, hOrd, hSep, hBand⟩ :=
    exists_clipped_movieEventSchedule_with_clearance events source M bound padding collar hM hCollar work hWork
      start finish hPhase hWidth hInterior
  have hCluster (e : PhysicalMovieEvent ι) (he : e ∈ events) : ∃ C ∈ clusters, e ∈ C := by
    rw [← hPart.cover] at he
    exact Finset.mem_biUnion.mp he
  refine ⟨events, clusters, ordered, band, hPart, hCount, hCard, hNodup, hOrd, hSep,
    ?_, ?_, ?_⟩
  · intro C hc
    have h := hBand C hc
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
    obtain ⟨p, hp⟩ := hPart.nonempty C hc
    have ⟨hl, hu⟩ := h.2.2.2.2.2 p hp
    have ho := (source p).ordered
    have hw := (band C).width_cast
    omega
  · intro p hp hr
    obtain ⟨C, hc, hMem⟩ := hCluster (Sum.inr p) (Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hp, hr⟩))
    obtain ⟨hl, hu⟩ := hRow p hp
    obtain ⟨hLeft, hRight⟩ := (hBand C hc).2.2.2.2.2 (Sum.inr p) hMem
    change (band C).lower + (padding : ℤ) ≤ (eventRow start finish padding (A p)).lower at hLeft
    change (eventRow start finish padding (A p)).upper + (padding : ℤ) ≤ (band C).upper at hRight
    rw [hl] at hLeft
    rw [hu] at hRight
    refine ⟨C, hc, hMem, ?_, ?_⟩
    · split_ifs with he
      · rw [he, max_eq_left (by have h := hCuts.1; omega)] at hLeft
        have h := (hBand C hc).1
        omega
      · rw [max_eq_right ((hGap p hp).1.resolve_left he)] at hLeft
        exact hLeft
    · split_ifs with he
      · rw [he, min_eq_left (by have h := hCuts.2.2; omega)] at hRight
        have h := (hBand C hc).2.1
        omega
      · rw [min_eq_right (by have h := (hGap p hp).2.resolve_left he; omega)] at hRight
        exact hRight
  · intro p hp hr
    have hEndpoint (b : Bool) (he : (A p).endpoint b ≠ if b then outerFinish else outerStart) :
        ∃ C ∈ clusters, Sum.inl (p, b) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (A p).endpoint b ∧
          (A p).endpoint b + (padding : ℤ) ≤ (band C).upper := by
      have hm : (p, b) ∈ ends := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩, hr, he⟩
      obtain ⟨C, hc, hMem⟩ := hCluster (Sum.inl (p, b)) (Finset.inl_mem_disjSum.mpr hm)
      exact ⟨C, hc, hMem, (hBand C hc).2.2.2.2.2 (Sum.inl (p, b)) hMem⟩
    exact ⟨hEndpoint false, hEndpoint true⟩

theorem exists_physicalMovieEventSchedule {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (isRun : ι → Bool) (A : ι → EventInterval)
    (outerStart outerFinish start finish : ℤ) (M bound padding : ℕ) (hM : 0 < M)
    (work : ℕ → ℕ) (hWork : Monotone work)
    (hPhase : finish ≡ start [ZMOD (M : ℤ)])
    (hCuts : outerStart ≤ start ∧ start + 2 * (padding : ℤ) ≤ finish ∧ finish ≤ outerFinish)
    (hPhysical : ∀ p ∈ I, outerStart ≤ (A p).lower ∧ (A p).upper ≤ outerFinish)
    (hGap : ∀ p ∈ I,
      ((A p).lower = outerStart ∨ start + (padding : ℤ) ≤ (A p).lower) ∧
      ((A p).upper = outerFinish ∨ (A p).upper + (padding : ℤ) ≤ finish))
    (hReach : ∀ p ∈ I, start + (padding : ℤ) ≤ (A p).upper ∧
      (A p).lower + (padding : ℤ) ≤ finish)
    (hRod : ∀ p ∈ I, isRun p = true → (A p).width ≤ bound) :
    ∃ (events : Finset (PhysicalMovieEvent ι)) (clusters : Finset (Finset (PhysicalMovieEvent ι)))
      (ordered : List (Finset (PhysicalMovieEvent ι))) (band : Finset (PhysicalMovieEvent ι) → EventInterval),
      IsEventPartition events clusters ∧ events.card ≤ 3 * I.card ∧ clusters.card ≤ events.card ∧
      ordered.Nodup ∧ ordered.toFinset = clusters ∧
      ordered.Pairwise (fun C D => (band C).upper < (band D).lower) ∧
      (∀ C ∈ clusters, start ≤ (band C).lower ∧ (band C).upper ≤ finish ∧
        (band C).lower ≡ start [ZMOD (M : ℤ)] ∧ (band C).upper ≡ start [ZMOD (M : ℤ)] ∧
        (band C).width ≤ eventClusterWorkBound bound padding M work events.card ∧
        2 * padding ≤ (band C).width) ∧
      (∀ p ∈ I, isRun p = true → ∃ C ∈ clusters, Sum.inr p ∈ C ∧
        (if (A p).lower = outerStart then (band C).lower = start
          else (band C).lower + (padding : ℤ) ≤ (A p).lower) ∧
        (if (A p).upper = outerFinish then (band C).upper = finish
          else (A p).upper + (padding : ℤ) ≤ (band C).upper)) ∧
      (∀ p ∈ I, isRun p = false →
        ((A p).lower ≠ outerStart → ∃ C ∈ clusters, Sum.inl (p, false) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (A p).lower ∧ (A p).lower + (padding : ℤ) ≤ (band C).upper) ∧
        ((A p).upper ≠ outerFinish → ∃ C ∈ clusters, Sum.inl (p, true) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (A p).upper ∧ (A p).upper + (padding : ℤ) ≤ (band C).upper)) := by
  obtain ⟨events, clusters, ordered, band, hPart, hEvents, hCount, hNodup, hList, hOrder, hBand,
    hRuns, hEnds⟩ := exists_physicalMovieEventSchedule_with_clearance I isRun A outerStart outerFinish
      start finish M bound padding 0 hM (dvd_zero _) work hWork hPhase hCuts hPhysical hGap hReach hRod
  refine ⟨events, clusters, ordered, band, hPart, hEvents, hCount, hNodup, hList, ?_, ?_, hRuns, hEnds⟩
  · apply hOrder.imp
    intro C D h
    simpa using h
  · simpa only [Nat.add_zero] using hBand

end ContinuousRectangleTilings
