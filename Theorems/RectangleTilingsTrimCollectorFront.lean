import Theorems.RectangleTilingsScheduledOutsideArrayBalance

/-! Preserve an initial periodic collar of the free interval for the lower
cap, while keeping its physical inventory and right face unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

theorem exists_trimCollectorFront {ι : Type} [DecidableEq ι]
    {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4} {I : Finset ι}
    {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top lead length gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top (lead + length)
      gap countBound maxWidth expansion a K)
    (hLead : (M : ℕ) ∣ lead) (hLength : 0 < length) (hGap : 0 < gap) :
    ∃ T : ScheduledDirectionalMovie P A I B movie M kind bottom top length
        gap countBound maxWidth expansion a K,
      T.time.lo = S.time.lo + (lead : ℤ) ∧
      T.outsideStart = S.outsideStart ∧
      A.lower movie + ((bottom + lead : ℕ) : ℤ) ≤ T.time.lo ∧
      T.time.active = S.time.active ∧ T.clusters = S.clusters ∧ T.ordered = S.ordered ∧
      T.band = S.band ∧ T.recodingHeight = S.recodingHeight ∧ T.assign = S.assign := by
  let start := A.lower movie + (bottom : ℤ)
  let finish := A.upper movie - (top : ℤ)
  let lo := S.time.lo + (lead : ℤ)
  let hi := lo + (length : ℤ)
  have hEnd : hi = S.time.lo + ((lead + length : ℕ) : ℤ) := by simp only [hi, lo, Nat.cast_add, add_assoc]
  have hLo0 : S.time.lo ≤ lo := le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hLo : start ≤ lo := S.time.within.1.trans hLo0
  have hHi : lo < hi := lt_add_of_pos_right _ (Int.ofNat_lt.mpr hLength)
  have hEndFit : hi ≤ finish := hEnd.symm ▸ S.time.within.2
  have hShift : (lead : ℤ) ≡ 0 [ZMOD (M : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    simpa only [zero_sub] using dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hLead)
  have hLoPhase : lo ≡ start [ZMOD (M : ℤ)] := by
    simpa only [add_zero] using S.time.lower_phase.add hShift
  have hHiPhase : hi ≡ start [ZMOD (M : ℤ)] := hEnd.symm ▸ S.time.upper_phase
  have hRight : hi + (gap : ℤ) ≤ finish := hEnd.symm ▸ S.time.collector_right_margin
  have hNewClear (p : Finset (PhysicalMovieEvent ι)) (hp : p ∈ S.clusters) :
      hi + (gap : ℤ) ≤ runBandLower A movie bottom (S.band p) ∨
        runBandUpper A movie top (S.band p) + (gap : ℤ) ≤ lo := by
    rcases S.time.run_clear p hp with h | h
    · exact Or.inl (hEnd.symm ▸ h)
    · exact Or.inr (h.trans hLo0)
  have hChFinish : finish ≡ start [ZMOD (M : ℤ)] := by
    change A.upper movie - (top : ℤ) ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)]
    rw [← S.time.chronology.final]
    exact S.time.chronology.phase _ le_rfl
  have hBandsPhase (p : Finset (PhysicalMovieEvent ι)) (hp : p ∈ S.clusters) :
      (S.band p).lower ≡ start [ZMOD (M : ℤ)] ∧ (S.band p).upper ≡ start [ZMOD (M : ℤ)] := by
    obtain ⟨j, hj, he⟩ := S.time.event_cells p hp
    rw [← he, S.time.chronology.cell_lower hj, S.time.chronology.cell_upper hj]
    exact ⟨S.time.chronology.phase _ (Nat.le_of_lt hj), S.time.chronology.phase _ hj⟩
  have hApart (p : Finset (PhysicalMovieEvent ι)) (hp : p ∈ S.clusters)
      (q : Finset (PhysicalMovieEvent ι)) (hq : q ∈ S.clusters) (hne : p ≠ q) :
      (S.band p).Separated (S.band q) := by
    apply distinct_movieBand_order S.ordered S.band S.order_separated
    · rw [← S.order_cover, List.mem_toFinset] at hp
      exact hp
    · rw [← S.order_cover, List.mem_toFinset] at hq
      exact hq
    · exact hne
  let cell : EventInterval := ⟨lo, hi, hHi.le⟩
  have hClear (p : Finset (PhysicalMovieEvent ι)) (hp : p ∈ S.clusters) :
      cell.Separated (S.band p) := by
    have hl : runBandLower A movie bottom (S.band p) ≤ (S.band p).lower := by
      unfold runBandLower
      split_ifs <;> have h := (S.band_bounds p hp).1 <;> omega
    have hu : (S.band p).upper ≤ runBandUpper A movie top (S.band p) := by
      unfold runBandUpper
      split_ifs <;> have h := (S.band_bounds p hp).2.2.1 <;> omega
    change hi < (S.band p).lower ∨ (S.band p).upper < lo
    have hg : (0 : ℤ) < gap := Int.ofNat_lt.mpr hGap
    rcases hNewClear p hp with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  obtain ⟨C, hCount, hEvents, p, hp, hCollector⟩ :=
    exists_literalMovieChronology_with_collector S.clusters S.band cell start finish M
      (hLo.trans (hHi.le.trans hEndFit)) hChFinish
      (fun p hp => ⟨(S.band_bounds p hp).1, (S.band_bounds p hp).2.1, (S.band_bounds p hp).2.2.1⟩)
      hBandsPhase hApart ⟨hLo, hHi, hEndFit⟩ ⟨hLoPhase, hHiPhase⟩ hClear
  let base := (projectedLatticeBox A movie).finsetCells
  let free := base \ S.time.active.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)
  let raw := A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)
  have hShort (D : Finset (Site 3)) : extrudedRegion movie lo length D ⊆
      extrudedRegion movie S.time.lo (lead + length) D := by
    intro z hz
    obtain ⟨hl, hu, hx⟩ := (mem_extrudedRegion _ _ _ _ _).mp hz
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hLo0.trans hl, hEnd ▸ hu, hx⟩
  have hNarrow :
      extrudedRegion movie lo length free = raw ∩ extrudedRegion movie lo length base := by
    have hR : extrudedRegion movie lo length free =
        extrudedRegion movie S.time.lo (lead + length) free ∩ extrudedRegion movie lo length base := by
      ext z
      constructor
      · intro hz
        have hh := (mem_extrudedRegion _ _ _ _ _).mp hz
        exact Finset.mem_inter.mpr ⟨hShort free hz, (mem_extrudedRegion _ _ _ _ _).mpr
          ⟨hh.1, hh.2.1, (Finset.mem_sdiff.mp hh.2.2).1⟩⟩
      · intro hz
        obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hz
        have hm := (mem_extrudedRegion _ _ _ _ _).mp h₂
        exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hm.1, hm.2.1, (mem_extrudedRegion _ _ _ _ _).mp h₁ |>.2.2⟩
    rw [hR, show extrudedRegion movie S.time.lo (lead + length) free =
      raw ∩ extrudedRegion movie S.time.lo (lead + length) base from S.time.physical_readback]
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (hShort base)]
  let D : ActualDirectionalMovieChronology P A I B movie M kind S.clusters S.band bottom top
      length gap countBound := {
    lo := lo
    active := S.time.active
    chronology := C
    count_le := literalMovie_count_of_physical_schedule C _ _ S.count hCount
    collector := ⟨p, hp⟩
    collector_lower := congrArg EventInterval.lower hCollector
    collector_upper := congrArg EventInterval.upper hCollector
    event_cells := hEvents
    within := ⟨hLo, hEndFit⟩
    collector_right_margin := hRight
    lower_phase := hLoPhase
    upper_phase := hHiPhase
    run_clear := hNewClear
    active_subset := S.time.active_subset
    active_nonrun := S.time.active_nonrun
    active_exact := fun q hq z hzl hzu => S.time.active_exact q hq z (hLo0.trans hzl) (hEnd ▸ hzu)
    physical_readback := hNarrow
    projected_neutral := S.time.projected_neutral }
  let T : ScheduledDirectionalMovie P A I B movie M kind bottom top length
      gap countBound maxWidth expansion a K := { S with time := D }
  refine ⟨T, rfl, hEnd, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change A.lower movie + ((bottom + lead : ℕ) : ℤ) ≤ lo
  rw [Nat.cast_add, ← add_assoc]
  exact add_le_add S.time.within.1 le_rfl

end ContinuousRectangleTilings.ScheduledDirectionalMovie

