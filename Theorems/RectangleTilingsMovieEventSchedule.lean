import Theorems.RectangleTilingsSidePortSchedule

/-! Phase-aligned interior event bands between two already fixed cap cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

private def EventInterval.shift (A : EventInterval) (s : ℤ) : EventInterval :=
  ⟨A.lower + s, A.upper + s, by have h := A.ordered; omega⟩

private def EventInterval.clip (A : EventInterval) (lower upper : ℤ) : EventInterval :=
  if h : max lower A.lower ≤ min upper A.upper then
    ⟨max lower A.lower, min upper A.upper, h⟩ else EventInterval.point lower

/-- Exact cap cuts remain fixed. Every literal interior event receives its
original fixed buffers, even if an outward-rounded band hits a cap cut.
Additional work may be scheduled in the unused periodic intervals. -/
theorem exists_clipped_movieEventSchedule {ι : Type*} [DecidableEq ι]
    (events : Finset ι) (source : ι → EventInterval) (M initial padding : ℕ)
    (hM : 0 < M) (work : ℕ → ℕ) (hWork : Monotone work) (start finish : ℤ)
    (hFinish : finish ≡ start [ZMOD (M : ℤ)])
    (hWidth : ∀ p ∈ events, (source p).width ≤ initial)
    (hInterior : ∀ p ∈ events, start + (padding : ℤ) ≤ (source p).lower ∧
      (source p).upper + (padding : ℤ) ≤ finish) :
    ∃ (clusters : Finset (Finset ι)) (ordered : List (Finset ι)) (band : Finset ι → EventInterval),
      IsEventPartition events clusters ∧ clusters.card ≤ events.card ∧
      ordered.Nodup ∧ ordered.toFinset = clusters ∧
      ordered.Pairwise (fun A B => (band A).upper < (band B).lower) ∧
      ∀ C ∈ clusters,
        start ≤ (band C).lower ∧ (band C).upper ≤ finish ∧
        (band C).lower ≡ start [ZMOD (M : ℤ)] ∧ (band C).upper ≡ start [ZMOD (M : ℤ)] ∧
        (band C).width ≤ eventClusterWorkBound initial padding M work events.card ∧
        (∀ p ∈ C, (band C).lower + (padding : ℤ) ≤ (source p).lower ∧
          (source p).upper + (padding : ℤ) ≤ (band C).upper) := by
  let src (p : ι) := (source p).shift (-start)
  have hSrcWidth (p : ι) : (src p).width = (source p).width := by
    unfold EventInterval.width
    congr 1
    change (source p).upper + -start - ((source p).lower + -start) = _
    omega
  obtain ⟨clusters, hPart, hCount, _, hEnvWidth, hSep⟩ :=
    exists_separated_eventWorkEnvelopes events src initial padding M work hWork hM
      (fun p hp => (hSrcWidth p).symm ▸ hWidth p hp)
  let env (C : Finset ι) := (eventWorkEnvelope M padding work hM (eventPhysicalHull src C)).shift start
  let band (C : Finset ι) := (env C).clip start finish
  have hEnvBuf (C : Finset ι) (p : ι) (hp : p ∈ C) :
      (env C).lower + (padding : ℤ) ≤ (source p).lower ∧
      (source p).upper + (padding : ℤ) ≤ (env C).upper := by
    have hh := eventWorkEnvelope_member_padding src hp M padding work hM
    change (eventWorkEnvelope M padding work hM (eventPhysicalHull src C)).lower + (padding : ℤ) ≤
        (source p).lower + -start ∧ (source p).upper + -start + (padding : ℤ) ≤
        (eventWorkEnvelope M padding work hM (eventPhysicalHull src C)).upper at hh
    change (eventWorkEnvelope M padding work hM (eventPhysicalHull src C)).lower + start + (padding : ℤ) ≤ _ ∧
      _ ≤ (eventWorkEnvelope M padding work hM (eventPhysicalHull src C)).upper + start
    omega
  have hBand (C : Finset ι) (hc : C ∈ clusters) :
      (band C).lower = max start (env C).lower ∧ (band C).upper = min finish (env C).upper := by
    obtain ⟨p, hp⟩ := hPart.nonempty C hc
    have hOld := (source p).ordered
    have hb := hEnvBuf C p hp
    have hi := hInterior p (hPart.members_subset hc hp)
    have hFit : max start (env C).lower ≤ min finish (env C).upper := by omega
    simp only [band, EventInterval.clip, dif_pos hFit, and_self]
  have hBandSep (C : Finset ι) (hc : C ∈ clusters) (D : Finset ι) (hd : D ∈ clusters) (hne : C ≠ D) :
      (band C).Separated (band D) := by
    obtain ⟨hCl, hCu⟩ := hBand C hc
    obtain ⟨hDl, hDu⟩ := hBand D hd
    have hh := hSep C hc D hd hne
    change _ < _ ∨ _ < _ at hh
    change _ < _ ∨ _ < _
    rw [hCl, hCu, hDl, hDu]
    rcases hh with hh | hh
    · left
      change (eventWorkEnvelope M padding work hM (eventPhysicalHull src C)).upper <
        (eventWorkEnvelope M padding work hM (eventPhysicalHull src D)).lower at hh
      dsimp only [env, EventInterval.shift]
      omega
    · right
      change (eventWorkEnvelope M padding work hM (eventPhysicalHull src D)).upper <
        (eventWorkEnvelope M padding work hM (eventPhysicalHull src C)).lower at hh
      dsimp only [env, EventInterval.shift]
      omega
  obtain ⟨ordered, hDistinct, hOrdered, hChron⟩ :=
    EventInterval.exists_chronological_list clusters band hBandSep
  refine ⟨clusters, ordered, band, hPart, hCount, hDistinct, hOrdered, hChron, ?_⟩
  intro C hc
  obtain ⟨hLo, hUp⟩ := hBand C hc
  let E := eventWorkEnvelope M padding work hM (eventPhysicalHull src C)
  obtain ⟨hLowerPeriod, hUpperPeriod⟩ := eventWorkEnvelope_dvd M padding work hM (eventPhysicalHull src C)
  have hEnvLow : (env C).lower ≡ start [ZMOD (M : ℤ)] := by
    change E.lower + start ≡ start [ZMOD (M : ℤ)]
    simpa only [zero_add] using (Int.modEq_zero_iff_dvd.mpr hLowerPeriod).add (Int.ModEq.refl start)
  have hEnvHigh : (env C).upper ≡ start [ZMOD (M : ℤ)] := by
    change E.upper + start ≡ start [ZMOD (M : ℤ)]
    simpa only [zero_add] using (Int.modEq_zero_iff_dvd.mpr hUpperPeriod).add (Int.ModEq.refl start)
  have hShiftWidth : (env C).width = E.width := by
    unfold EventInterval.width
    congr 1
    change E.upper + start - (E.lower + start) = E.upper - E.lower
    omega
  have hClipWidth : (band C).width ≤ (env C).width := by
    unfold EventInterval.width
    apply Int.toNat_le_toNat
    rw [hLo, hUp]
    omega
  refine ⟨hLo.symm ▸ le_max_left _ _, hUp.symm ▸ min_le_left _ _, ?_, ?_, ?_, ?_⟩
  · rw [hLo]
    rcases le_total start (env C).lower with h | h
    · simpa only [max_eq_right h] using hEnvLow
    · rw [max_eq_left h]
  · rw [hUp]
    rcases le_total finish (env C).upper with h | h
    · simpa only [min_eq_left h] using hFinish
    · simpa only [min_eq_right h] using hEnvHigh
  · exact hClipWidth.trans (hShiftWidth.symm ▸ hEnvWidth C hc)
  · intro p hp
    have hb := hEnvBuf C p hp
    have hi := hInterior p (hPart.members_subset hc hp)
    rw [hLo, hUp]
    omega

end ContinuousRectangleTilings
