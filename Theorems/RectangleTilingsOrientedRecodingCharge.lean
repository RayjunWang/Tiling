import Theorems.RectangleTilingsLiteralRunRecodingLayout

/-! True charge of the literal two-ended recoding clips. Backward
recoding is the forward algebra with the two ends interchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.orientedRecodingPairFamily_four {P : Finset (Box 4)} {ι : Type}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (I : Finset ι) (X : ι → PeriodicMovieClip M movie)
    (δ : ι → Site 3) (W : EventInterval) (forward : Bool) (before after : ι → ℕ)
    (hPeriod : (M : ℕ) ∣ W.width)
    (hShift : ∀ p ∈ I, ∀ j, (M : ℤ) ∣ δ p j)
    (hKeep : ∀ p ∈ I, δ p (X p).normal = 0)
    (hSum : ∀ p ∈ I, (M : ℕ) ∣ before p + after p)
    (hEnds : ∀ p ∈ I, ∀ q ∈ I, before p + after q ≤ W.width)
    (hInput : (I : Set ι).PairwiseDisjoint fun p => (X p).footprint.finsetCells)
    (hOutput : (I : Set ι).PairwiseDisjoint fun p => ((X p).footprint.translate (δ p)).finsetCells) :
    let input (p : ι) := ((X p).recodingInput W forward (before p)).movieCells
    let output (p : ι) := ((X p).recodingOutput (δ p) W forward (after p)).movieCells
    ((I : Set ι).PairwiseDisjoint input) ∧ ((I : Set ι).PairwiseDisjoint output) ∧
      Disjoint (I.biUnion input) (I.biUnion output) ∧
      finiteRegionCharge P (I.biUnion input ∪ I.biUnion output) = 0 := by
  have hEnd : W.lower + (W.width : ℤ) = W.upper := by have h := W.width_cast; omega
  have normalData (Y : ι → PeriodicMovieClip M movie) (p : ι) (j : Fin 3)
      (hj : movie.succAbove j = (Y p).axis) :
      (M : ℤ) ∣ (Y p).footprint.upper j - (Y p).footprint.lower j := by
    have he : j = (Y p).normal := Fin.succAbove_right_injective hj
    simpa only [he] using (Y p).periodic
  have hCancel (p : ι) : ((X p).footprint.translate (δ p)).translate (-δ p) = (X p).footprint := by
    apply HalfOpenLatticeBox.ext <;> funext j
    · change -δ p j + (δ p j + (X p).footprint.lower j) = _
      ring
    · change -δ p j + (δ p j + (X p).footprint.upper j) = _
      ring
  cases forward
  · let Y (p : ι) := (X p).translateFootprint (δ p)
    let ε (p : ι) := -δ p
    have hKeep' (p : ι) (hp : p ∈ I) (j : Fin 3) (hj : movie.succAbove j = (Y p).axis) : ε p j = 0 := by
      have he : j = (X p).normal := Fin.succAbove_right_injective hj
      subst j
      change -δ p (X p).normal = 0
      rw [hKeep p hp, neg_zero]
    have hTarget : (I : Set ι).PairwiseDisjoint fun p => ((Y p).footprint.translate (ε p)).finsetCells := by
      simpa only [Y, ε, PeriodicMovieClip.translateFootprint, hCancel] using hInput
    have h := hP.recodingFacePairFamily_four M hM movie I (fun p => (Y p).axis)
      (fun p => (Y p).footprint) ε W.lower W.width after before hPeriod
      (fun p _ => Fin.succAbove_ne movie (Y p).normal) (fun p _ => (Y p).ordered)
      (fun p _ => normalData Y p) (fun p hp j => dvd_neg.mpr (hShift p hp j)) hKeep'
      (fun p hp => by simpa only [Nat.add_comm] using hSum p hp)
      (fun p hp q hq => by have hh := hEnds q hq p hp; omega) hOutput hTarget
    have hSwap :
        ((I : Set ι).PairwiseDisjoint fun p => ((X p).recodingOutput (δ p) W false (after p)).movieCells) ∧
        ((I : Set ι).PairwiseDisjoint fun p => ((X p).recodingInput W false (before p)).movieCells) ∧
        Disjoint (I.biUnion fun p => ((X p).recodingOutput (δ p) W false (after p)).movieCells)
          (I.biUnion fun p => ((X p).recodingInput W false (before p)).movieCells) ∧
        finiteRegionCharge P ((I.biUnion fun p => ((X p).recodingOutput (δ p) W false (after p)).movieCells) ∪
          (I.biUnion fun p => ((X p).recodingInput W false (before p)).movieCells)) = 0 := by
      simpa only [Y, ε, PeriodicMovieClip.recodingInput, PeriodicMovieClip.recodingOutput,
        PeriodicMovieClip.atFace, PeriodicMovieClip.movieCells, PeriodicMovieClip.translateFootprint,
        Bool.false_eq_true, if_false, hCancel, hEnd] using h
    exact ⟨hSwap.2.1, hSwap.1, hSwap.2.2.1.symm, by
      simpa only [Finset.union_comm] using hSwap.2.2.2⟩
  · have h := hP.recodingFacePairFamily_four M hM movie I (fun p => (X p).axis)
      (fun p => (X p).footprint) δ W.lower W.width before after hPeriod
      (fun p _ => Fin.succAbove_ne movie (X p).normal) (fun p _ => (X p).ordered)
      (fun p _ => normalData X p) hShift
      (fun p hp j hj => by
        have he : j = (X p).normal := Fin.succAbove_right_injective hj
        simpa only [he] using hKeep p hp)
      hSum hEnds hInput hOutput
    simpa only [PeriodicMovieClip.recodingInput, PeriodicMovieClip.recodingOutput,
      PeriodicMovieClip.atFace, PeriodicMovieClip.movieCells, PeriodicMovieClip.translateFootprint,
      if_true, hEnd] using h

namespace ProjectedArray.LiteralMoviePorts.RecodingLayout

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper countBound : ℕ} {forward : Bool}
    {U : Finset (Site 4)} {T : LiteralMoviePorts M movie face upper countBound forward U}
    {W : EventInterval} {base : HalfOpenLatticeBox 3} {κ : Type}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {minimum central gap margin : ℕ}

theorem clips_disjoint_and_charge_zero {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (L : RecodingLayout T W base J obstacle minimum central gap margin) (hPeriod : (M : ℕ) ∣ W.width) :
    Disjoint L.inputRegion L.outputRegion ∧ finiteRegionCharge P (L.inputRegion ∪ L.outputRegion) = 0 := by
  have h := hP.orientedRecodingPairFamily_four M hM movie Finset.univ T.asPeriodicMovieClip L.shift W forward
    L.before L.after hPeriod (fun p _ => L.shift_periodic p) (fun p _ => L.normal_fixed p)
    (fun p _ => L.pair_complement p)
    (fun p _ q _ => by have hh := L.central_space p q; omega)
    (fun p _ q _ hpq => T.footprints_pairwiseDisjoint hpq)
    (fun p _ q _ hpq => (L.output_separated hpq).disjoint_finsetCells (Int.natCast_nonneg gap))
  exact h.2.2

end ProjectedArray.LiteralMoviePorts.RecodingLayout
end ContinuousRectangleTilings
