import Theorems.RectangleTilingsLiteralMovieChronology

/-! Reserve the actual free collector as one cell of the physical movie. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

/-- Adding the actual free collector costs at most two further cuts.
Both the collector and every event band are retained as whole cells. -/
theorem exists_literalMovieChronology_with_collector {ι : Type*} (I : Finset ι)
    (band : ι → EventInterval) (collector : EventInterval) (start finish : ℤ) (M : ℕ+)
    (hOrder : start ≤ finish) (hFinish : finish ≡ start [ZMOD (M : ℤ)])
    (hBand : ∀ p ∈ I, start ≤ (band p).lower ∧ (band p).lower < (band p).upper ∧ (band p).upper ≤ finish)
    (hPhase : ∀ p ∈ I, (band p).lower ≡ start [ZMOD (M : ℤ)] ∧ (band p).upper ≡ start [ZMOD (M : ℤ)])
    (hApart : (I : Set ι).Pairwise fun p q => (band p).Separated (band q))
    (hCollector : start ≤ collector.lower ∧ collector.lower < collector.upper ∧ collector.upper ≤ finish)
    (hCollectorPhase : collector.lower ≡ start [ZMOD (M : ℤ)] ∧ collector.upper ≡ start [ZMOD (M : ℤ)])
    (hClear : ∀ p ∈ I, collector.Separated (band p)) :
    ∃ C : LiteralMovieChronology start finish M,
      C.count ≤ 2 * I.card + 3 ∧
      (∀ p ∈ I, ∃ k < C.count, C.cell k = band p) ∧
      ∃ k < C.count, C.cell k = collector := by
  let J : Finset (Option ι) := insert none (I.image some)
  let extended : Option ι → EventInterval := fun p => p.elim collector band
  have hSome (p : ι) : some p ∈ J ↔ p ∈ I := by simp [J]
  have hNone : (none : Option ι) ∈ J := Finset.mem_insert_self _ _
  have hB (p : Option ι) (hp : p ∈ J) : start ≤ (extended p).lower ∧
      (extended p).lower < (extended p).upper ∧ (extended p).upper ≤ finish := by
    cases p with
    | none => exact hCollector
    | some p => exact hBand p ((hSome p).mp hp)
  have hP (p : Option ι) (hp : p ∈ J) : (extended p).lower ≡ start [ZMOD (M : ℤ)] ∧
      (extended p).upper ≡ start [ZMOD (M : ℤ)] := by
    cases p with
    | none => exact hCollectorPhase
    | some p => exact hPhase p ((hSome p).mp hp)
  have hA : (J : Set (Option ι)).Pairwise fun p q => (extended p).Separated (extended q) := by
    intro p hp q hq hn
    cases p with
    | none =>
      cases q with
      | none => exact False.elim (hn rfl)
      | some q => exact hClear q ((hSome q).mp hq)
    | some p =>
      cases q with
      | none => exact (hClear p ((hSome p).mp hp)).symm
      | some q => exact hApart ((hSome p).mp hp) ((hSome q).mp hq) (fun he => hn (congrArg some he))
  obtain ⟨C, hN, hRead⟩ := exists_literalMovieChronology_of_bands J extended start finish M
    hOrder hFinish hB hP hA
  have hCard : J.card ≤ I.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  exact ⟨C, by omega, fun p hp => hRead (some p) ((hSome p).mpr hp), hRead none hNone⟩

/-- The run-window clearance delivered by the actual collector theorem
implies clearance from every ordinary event band as well. -/
theorem collector_separated_of_runBandClear {ι : Type*} (A : HalfOpenLatticeBox 4)
    (movie : Fin 4) (I : Finset ι) (band : ι → EventInterval)
    (bottom top gap : ℕ) (lo : ℤ) (length : ℕ)
    (hBand : ∀ p ∈ I, A.lower movie + (bottom : ℤ) ≤ (band p).lower ∧
      (band p).upper ≤ A.upper movie - (top : ℤ))
    (hClear : ∀ p ∈ I,
      lo + (length : ℤ) + (gap : ℤ) ≤ runBandLower A movie bottom (band p) ∨
        runBandUpper A movie top (band p) + (gap : ℤ) ≤ lo) :
    ∀ p ∈ I, lo + (length : ℤ) ≤ (band p).lower ∨ (band p).upper ≤ lo := by
  intro p hp
  have hL : runBandLower A movie bottom (band p) ≤ (band p).lower := by
    unfold runBandLower
    split_ifs <;> have h := (hBand p hp).1 <;> omega
  have hU : (band p).upper ≤ runBandUpper A movie top (band p) := by
    unfold runBandUpper
    split_ifs <;> have h := (hBand p hp).2 <;> omega
  rcases hClear p hp with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

end ContinuousRectangleTilings
