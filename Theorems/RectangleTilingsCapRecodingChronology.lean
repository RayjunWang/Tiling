import Theorems.RectangleTilingsRecodingChronology
import Theorems.RectangleTilingsBottomCapRecodingWindow

/-! Include the actual cap recoding windows in the ambient chronology.
A shared first or last recoder is the same interval, so it is counted once. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem exists_chronology_with_cap_recoding (hLen : 0 < length) (hRec : 0 < S.recodingHeight)
    (hLeft : A.lower movie + (bottom : ℤ) + (S.recodingHeight : ℤ) ≤ S.time.lo)
    (L : BottomCapRecodingWindow S) (R : UpperCapRecodingWindow S) :
    let start := A.lower movie + (bottom : ℤ)
    let finish := A.upper movie - (top : ℤ)
    ∃ T : LiteralMovieChronology start finish M,
      T.count ≤ 12 * countBound + 7 ∧
      (∀ c ∈ S.clusters, ∃ k < T.count, T.cell k = S.band c) ∧
      (∀ c ∈ S.clusters, ∃ k < T.count, T.cell k = S.recodingInterval c) ∧
      (∃ k < T.count, T.cell k = L.window) ∧
      (∃ k < T.count, T.cell k = R.window) ∧
      ∃ k < T.count, (T.cell k).lower = S.time.lo ∧ (T.cell k).upper = S.time.lo + (length : ℤ) := by
  intro start finish
  obtain ⟨C, _, hBands, hRecodes, k, hk, hCollectorLo, hCollectorHi⟩ := S.exists_chronology_with_recoding hLen hRec
  let collector := C.cell k
  let old := insert collector (S.clusters.image S.band ∪ S.clusters.image S.recodingInterval)
  let bands := insert L.window (insert R.window old)
  have hMidLo : collector.lower = S.time.lo := hCollectorLo
  have hMidHi : collector.upper = S.time.lo + (length : ℤ) := hCollectorHi
  have hOrder : start ≤ finish := by
    have h := S.time.within
    change A.lower movie + (bottom : ℤ) ≤ A.upper movie - (top : ℤ)
    omega
  have hFinish : finish ≡ start [ZMOD (M : ℤ)] := by
    have h := C.phase C.count le_rfl
    rw [C.final] at h
    exact h
  have hOld (W : EventInterval) (hW : W ∈ old) : ∃ j < C.count, C.cell j = W := by
    rcases Finset.mem_insert.mp hW with h | h
    · exact ⟨k, hk, h.symm⟩
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
        exact hBands c hc
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
        exact hRecodes c hc
  have hOldPair (V W : EventInterval) (hV : V ∈ old) (hW : W ∈ old) (hne : V ≠ W) :
      V.upper ≤ W.lower ∨ W.upper ≤ V.lower := by
    obtain ⟨i, hi, hVI⟩ := hOld V hV
    obtain ⟨j, hj, hWJ⟩ := hOld W hW
    have hn : i ≠ j := fun he => hne (hVI.symm.trans ((congrArg C.cell he).trans hWJ))
    rw [← hVI, ← hWJ, C.cell_lower hi, C.cell_lower hj, C.cell_upper hi, C.cell_upper hj]
    rcases lt_or_gt_of_ne hn with h | h
    · exact Or.inl (C.cut_mono (by omega) hj.le)
    · exact Or.inr (C.cut_mono (by omega) hi.le)
  have hLeftCollector := L.before_collector_of_left_margin hLeft
  have hRightCollector := R.after_collector
  have hSeparateCaps : L.window.upper ≤ R.window.lower := by omega
  have hLowerApart (W : EventInterval) (hW : W ∈ old) (hne : L.window ≠ W) :
      L.window.upper ≤ W.lower ∨ W.upper ≤ L.window.lower := by
    rcases L.location with ⟨_, _, hAfter⟩ | ⟨c, hc, _, _, hEq, _⟩
    · left
      rcases Finset.mem_insert.mp hW with rfl | h
      · exact hMidLo.symm ▸ hLeftCollector
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
        exact hAfter c hc
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
        have hBase := hAfter c hc
        have hBa := (S.band c).ordered
        have hNo := S.recodingInterval_avoids_collector c hc
        have hRd := S.towardCollector_readback c hc
        have hGap : (S.recodingHeight : ℤ) ≤ gap := Int.ofNat_le.mpr S.recoding_fits_collector_gap
        have hLower : runBandLower A movie bottom (S.band c) ≤ (S.band c).lower := by
          unfold runBandLower
          split <;> omega
        cases hd : S.towardCollector c <;>
          simp only [recodingInterval, hd, EventInterval.recodingWindow, Bool.false_eq_true, if_true, if_false] at hRd ⊢ <;> omega
    · have hL : L.window ∈ old := Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, hEq.symm⟩))
      exact hOldPair _ _ hL hW hne
  have hUpperApart (W : EventInterval) (hW : W ∈ old) (hne : R.window ≠ W) :
      R.window.upper ≤ W.lower ∨ W.upper ≤ R.window.lower := by
    rcases R.location with ⟨_, hBefore⟩ | ⟨c, hc, _, _, hEq, _⟩
    · right
      rcases Finset.mem_insert.mp hW with rfl | h
      · exact hMidHi.symm ▸ hRightCollector
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
        exact hBefore c hc
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
        have hBa := (S.band c).ordered
        have hBase := hBefore c hc
        have hRd := S.towardCollector_readback c hc
        have hGap : (S.recodingHeight : ℤ) ≤ gap := Int.ofNat_le.mpr S.recoding_fits_collector_gap
        have hUpper : (S.band c).upper ≤ runBandUpper A movie top (S.band c) := by
          unfold runBandUpper
          split <;> omega
        cases hd : S.towardCollector c <;>
          simp only [recodingInterval, hd, EventInterval.recodingWindow, Bool.false_eq_true, if_true, if_false] at hRd ⊢ <;> omega
    · have hR : R.window ∈ old := Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, hEq.symm⟩))
      exact hOldPair _ _ hR hW hne
  have hPair : (bands : Set EventInterval).Pairwise fun V W =>
      V.upper ≤ W.lower ∨ W.upper ≤ V.lower := by
    intro V hV W hW hne
    rcases Finset.mem_insert.mp hV with rfl | hV
    · rcases Finset.mem_insert.mp hW with rfl | hW
      · exact (hne rfl).elim
      rcases Finset.mem_insert.mp hW with rfl | hW
      · exact Or.inl hSeparateCaps
      · exact hLowerApart W hW hne
    rcases Finset.mem_insert.mp hV with rfl | hV
    · rcases Finset.mem_insert.mp hW with rfl | hW
      · exact Or.inr hSeparateCaps
      rcases Finset.mem_insert.mp hW with rfl | hW
      · exact (hne rfl).elim
      · exact hUpperApart W hW hne
    rcases Finset.mem_insert.mp hW with rfl | hW
    · exact (hLowerApart V hV hne.symm).symm
    rcases Finset.mem_insert.mp hW with rfl | hW
    · exact (hUpperApart V hV hne.symm).symm
    · exact hOldPair V W hV hW hne
  have hPeriod : (M : ℤ) ∣ (S.recodingHeight : ℤ) := Int.natCast_dvd_natCast.mpr S.recoding_periodic
  have hLP := congrArg (fun n : ℕ => (n : ℤ)) L.width
  have hRP := congrArg (fun n : ℕ => (n : ℤ)) R.width
  change (L.window.width : ℤ) = (S.recodingHeight : ℤ) at hLP
  rw [L.window.width_cast] at hLP
  change (R.window.width : ℤ) = (S.recodingHeight : ℤ) at hRP
  rw [R.window.width_cast] at hRP
  have hLPhase : L.window.upper ≡ start [ZMOD (M : ℤ)] :=
    (Int.modEq_iff_dvd.mpr (hLP.symm ▸ hPeriod)).symm.trans L.phase.symm
  have hRPhase : R.window.lower ≡ start [ZMOD (M : ℤ)] :=
    (Int.modEq_iff_dvd.mpr (hRP.symm ▸ hPeriod)).trans (R.phase.trans hFinish)
  have hBounds (W : EventInterval) (hW : W ∈ bands) :
      start ≤ W.lower ∧ W.lower < W.upper ∧ W.upper ≤ finish ∧
        W.lower ≡ start [ZMOD (M : ℤ)] ∧ W.upper ≡ start [ZMOD (M : ℤ)] := by
    rcases Finset.mem_insert.mp hW with rfl | hW
    · exact ⟨L.inside.1, by omega, L.inside.2, L.phase.symm, hLPhase⟩
    rcases Finset.mem_insert.mp hW with rfl | hW
    · exact ⟨R.inside.1, by omega, R.inside.2, hRPhase, R.phase.trans hFinish⟩
    · obtain ⟨j, hj, hEq⟩ := hOld W hW
      rw [← hEq]
      exact ⟨(C.cell_bounds hj).1, C.cell_positive hj, (C.cell_bounds hj).2,
        C.cell_lower hj ▸ C.phase j hj.le, C.cell_upper hj ▸ C.phase (j + 1) hj⟩
  obtain ⟨T, hCount, read⟩ := exists_literalMovieChronology_of_nonoverlapping_bands bands id start finish M
    hOrder hFinish (fun p hp => ⟨(hBounds p hp).1, (hBounds p hp).2.1, (hBounds p hp).2.2.1⟩)
    (fun p hp => (hBounds p hp).2.2.2) hPair
  have hNewCount : bands.card ≤ 2 * S.clusters.card + 3 := by
    have ha := Finset.card_insert_le L.window (insert R.window old)
    have hb := Finset.card_insert_le R.window old
    have hc := Finset.card_insert_le collector (S.clusters.image S.band ∪ S.clusters.image S.recodingInterval)
    have hd := Finset.card_union_le (S.clusters.image S.band) (S.clusters.image S.recodingInterval)
    have he : (S.clusters.image S.band).card ≤ S.clusters.card := Finset.card_image_le
    have hf : (S.clusters.image S.recodingInterval).card ≤ S.clusters.card := Finset.card_image_le
    change bands.card ≤ (insert R.window old).card + 1 at ha
    change old.card ≤ _ at hc
    omega
  have older (W : EventInterval) (h : W ∈ old) : W ∈ bands :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  refine ⟨T, by have h := S.count; omega, ?_, ?_,
    read _ (Finset.mem_insert_self _ _), read _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), ?_⟩
  · intro c hc
    exact read _ (older _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))))
  · intro c hc
    exact read _ (older _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))))
  · obtain ⟨j, hj, h⟩ := read collector (older _ (Finset.mem_insert_self _ _))
    exact ⟨j, hj, (congrArg EventInterval.lower h).trans hMidLo, (congrArg EventInterval.upper h).trans hMidHi⟩

end ContinuousRectangleTilings.ScheduledDirectionalMovie

