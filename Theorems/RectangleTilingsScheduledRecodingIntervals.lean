import Theorems.RectangleTilingsScheduledDirectionalMovie
import Theorems.RectangleTilingsEventRecodingWindows

/-! Select each real recoding collar on the collector-facing side of its
original physical band. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

def towardCollector (C : Finset (PhysicalMovieEvent ι)) : Bool :=
  decide ((S.band C).upper ≤ S.time.lo)

def recodingInterval (C : Finset (PhysicalMovieEvent ι)) : EventInterval :=
  (S.band C).recodingWindow (S.towardCollector C) S.recodingHeight

theorem recodingInterval_width (C : Finset (PhysicalMovieEvent ι)) :
    (S.recodingInterval C).width = S.recodingHeight :=
  EventInterval.recodingWindow_width _ _ _

theorem towardCollector_readback (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters) :
    if S.towardCollector C then
      runBandUpper A movie top (S.band C) + (gap : ℤ) ≤ S.time.lo
    else S.time.lo + (length : ℤ) + (gap : ℤ) ≤ runBandLower A movie bottom (S.band C) := by
  have hc := (S.band C).ordered
  have hl : runBandLower A movie bottom (S.band C) ≤ (S.band C).lower := by
    unfold runBandLower
    split <;> omega
  have hu : (S.band C).upper ≤ runBandUpper A movie top (S.band C) := by
    unfold runBandUpper
    split <;> omega
  have hp := S.band_bounds C hC |>.2.1
  rcases S.time.run_clear C hC with h | h
  · have hN : ¬(S.band C).upper ≤ S.time.lo := by omega
    simpa only [towardCollector, decide_eq_false hN, Bool.false_eq_true, if_false] using h
  · have hY : (S.band C).upper ≤ S.time.lo := by omega
    simpa only [towardCollector, decide_eq_true hY, if_true] using h

theorem recodingInterval_inside (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters) :
    A.lower movie + (bottom : ℤ) ≤ (S.recodingInterval C).lower ∧
      (S.recodingInterval C).upper ≤ A.upper movie - (top : ℤ) := by
  have hB := S.band_bounds C hC
  have hRec := S.towardCollector_readback C hC
  have hGap : (S.recodingHeight : ℤ) ≤ gap := Int.ofNat_le.mpr S.recoding_fits_collector_gap
  have hTime := S.time.within
  have hl : runBandLower A movie bottom (S.band C) ≤ (S.band C).lower := by
    unfold runBandLower
    split <;> omega
  have hu : (S.band C).upper ≤ runBandUpper A movie top (S.band C) := by
    unfold runBandUpper
    split <;> omega
  apply EventInterval.recodingWindow_inside (S.towardCollector C) S.recodingHeight _ _ ⟨hB.1, hB.2.2.1⟩
  cases hd : S.towardCollector C <;> simp only [hd, Bool.false_eq_true, if_false, if_true] at hRec ⊢ <;> omega

theorem recodingInterval_clear (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters) :
    ∀ D ∈ S.clusters, (S.band D).upper ≤ (S.recodingInterval C).lower ∨
      (S.recodingInterval C).upper ≤ (S.band D).lower := by
  intro D hD
  by_cases he : C = D
  · subst D
    cases hd : S.towardCollector C
    · exact Or.inr (by simp only [recodingInterval, hd, EventInterval.recodingWindow, Bool.false_eq_true, if_false, le_refl])
    · exact Or.inl (by simp only [recodingInterval, hd, EventInterval.recodingWindow, if_true, le_refl])
  · have hMem (p : Finset (PhysicalMovieEvent ι)) (hp : p ∈ S.clusters) : p ∈ S.ordered := by
      rw [← S.order_cover, List.mem_toFinset] at hp
      exact hp
    obtain ⟨j, hj, hLeft⟩ := List.getElem_of_mem (hMem C hC)
    obtain ⟨k, hk, hRight⟩ := List.getElem_of_mem (hMem D hD)
    have ne : j ≠ k := by
      intro h
      subst k
      exact he (hLeft.symm.trans hRight)
    rcases lt_or_gt_of_ne ne with h | h
    · have ho := List.pairwise_iff_getElem.mp S.order_recoding_separated j k hj hk h
      rw [hLeft, hRight] at ho
      exact Or.inr (EventInterval.recodingWindow_avoids_laterBand (S.towardCollector C) S.recodingHeight ho).le
    · have ho := List.pairwise_iff_getElem.mp S.order_recoding_separated k j hk hj h
      rw [hLeft, hRight] at ho
      exact Or.inl (EventInterval.laterRecodingWindow_avoids_band (S.towardCollector C) S.recodingHeight ho).le

theorem towardCollector_no_contact_on_emit_face (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters)
    (W reserve : HalfOpenLatticeBox 4) (normal : Fin 4)
    (run : ScheduledRunReserve A W reserve movie normal bottom top expansion (S.band C))
    (hCollector : 0 < length) :
    if S.towardCollector C then W.upper movie ≠ A.upper movie else W.lower movie ≠ A.lower movie := by
  have hRec := S.towardCollector_readback C hC
  have hTime := S.time.within
  cases hd : S.towardCollector C
  · intro he
    have hx := run.movie_window.1
    rw [directionalRunWindowLower, if_pos he] at hx
    have hh := run.in_band.1
    rw [hx] at hh
    simp only [hd, Bool.false_eq_true, if_false] at hRec
    have hB := S.band_bounds C hC
    omega
  · intro he
    have hx := run.movie_window.2
    rw [directionalRunWindowUpper, if_pos he] at hx
    have hh := run.in_band.2
    rw [hx] at hh
    simp only [hd, if_true] at hRec
    have hB := S.band_bounds C hC
    omega

theorem event_phases (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters) :
    (S.band C).lower ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] ∧
      (S.band C).upper ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] := by
  obtain ⟨k, hk, he⟩ := S.time.event_cells C hC
  let T := S.time.chronology
  change T.cell k = S.band C at he
  rw [← he, T.cell_lower hk, T.cell_upper hk]
  exact ⟨T.phase k hk.le, T.phase (k + 1) (Nat.succ_le_of_lt hk)⟩

theorem recodingInterval_phases (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters) :
    (S.recodingInterval C).lower ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] ∧
      (S.recodingInterval C).upper ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] :=
  EventInterval.recodingWindow_phase (S.band C) (S.towardCollector C)
    S.recodingHeight M (A.lower movie + (bottom : ℤ)) S.recoding_periodic
    (S.event_phases C hC).1 (S.event_phases C hC).2

theorem recodingInterval_avoids_collector (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters) :
    (S.recodingInterval C).upper ≤ S.time.lo ∨
      S.time.lo + (length : ℤ) ≤ (S.recodingInterval C).lower := by
  have hRec := S.towardCollector_readback C hC
  have hGap : (S.recodingHeight : ℤ) ≤ gap := Int.ofNat_le.mpr S.recoding_fits_collector_gap
  have hl : runBandLower A movie bottom (S.band C) ≤ (S.band C).lower := by
    unfold runBandLower
    split <;> omega
  have hu : (S.band C).upper ≤ runBandUpper A movie top (S.band C) := by
    unfold runBandUpper
    split <;> omega
  cases he : S.towardCollector C
  · right
    simp only [he, Bool.false_eq_true, if_false] at hRec
    simp only [recodingInterval, he, EventInterval.recodingWindow, Bool.false_eq_true, if_false]
    omega
  · left
    simp only [he, if_true] at hRec
    simp only [recodingInterval, he, EventInterval.recodingWindow, if_true]
    omega

theorem distinct_event_order_with_recoding (C D : Finset (PhysicalMovieEvent ι))
    (hC : C ∈ S.clusters) (hD : D ∈ S.clusters) (hne : C ≠ D) :
    (S.band C).upper + 2 * (S.recodingHeight : ℤ) < (S.band D).lower ∨
      (S.band D).upper + 2 * (S.recodingHeight : ℤ) < (S.band C).lower := by
  have hMem (p : Finset (PhysicalMovieEvent ι)) (hp : p ∈ S.clusters) : p ∈ S.ordered := by
    rw [← S.order_cover, List.mem_toFinset] at hp
    exact hp
  obtain ⟨j, hj, hLeft⟩ := List.getElem_of_mem (hMem C hC)
  obtain ⟨k, hk, hRight⟩ := List.getElem_of_mem (hMem D hD)
  have ne : j ≠ k := by
    intro h
    subst k
    exact hne (hLeft.symm.trans hRight)
  rcases lt_or_gt_of_ne ne with h | h
  · have ho := List.pairwise_iff_getElem.mp S.order_recoding_separated j k hj hk h
    rw [hLeft, hRight] at ho
    exact Or.inl ho
  · have ho := List.pairwise_iff_getElem.mp S.order_recoding_separated k j hk hj h
    rw [hLeft, hRight] at ho
    exact Or.inr ho

theorem recodingIntervals_separated (C D : Finset (PhysicalMovieEvent ι))
    (hC : C ∈ S.clusters) (hD : D ∈ S.clusters) (hne : C ≠ D) :
    (S.recodingInterval C).Separated (S.recodingInterval D) := by
  change (S.recodingInterval C).upper < (S.recodingInterval D).lower ∨
    (S.recodingInterval D).upper < (S.recodingInterval C).lower
  rcases S.distinct_event_order_with_recoding C D hC hD hne with h | h
  · exact Or.inl (EventInterval.recodingWindows_ordered (S.towardCollector C)
      (S.towardCollector D) S.recodingHeight h)
  · exact Or.inr (EventInterval.recodingWindows_ordered (S.towardCollector D)
      (S.towardCollector C) S.recodingHeight h)

end ContinuousRectangleTilings.ScheduledDirectionalMovie
