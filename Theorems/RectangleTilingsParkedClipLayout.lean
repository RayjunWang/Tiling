import Theorems.RectangleTilingsRecodedStreamBridges

/-! Choose fresh parked lanes while retaining all original streams temporarily. -/

set_option autoImplicit false
set_option maxHeartbeats 2350000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

theorem exists_parkedClips_away_from_all_source_lanes {ι κ : Type*}
    (B : HalfOpenLatticeBox 3) (I : Finset ι) (X : ι → PeriodicMovieClip M movie)
    (J : Finset κ) (H : κ → HalfOpenLatticeBox 3) (bound width gap margin : ℕ)
    (hInside : ∀ p ∈ I, (X p).footprint.IsNestedIn B)
    (hWide : ∀ p ∈ I, ∀ j ≠ (X p).normal,
      (X p).footprint.upper j - (X p).footprint.lower j ≤ (width : ℤ))
    (hSmall : ∀ q ∈ J, ∃ n : Fin 3, ∀ j ≠ n, (H q).upper j - (H q).lower j ≤ (bound : ℤ))
    (hRoom : ∀ j, ((((J.card + I.card + I.card + 1) * (width + (M : ℕ) + max bound width + 2 * gap) +
      2 * margin : ℕ)) : ℤ) ≤ B.upper j - B.lower j) :
    ∃ δ : ι → Site 3,
      let parked (p : ι) := (X p).translateFootprint (δ p)
      (∀ p ∈ I, (∀ j, (M : ℤ) ∣ δ p j) ∧ δ p (X p).normal = 0 ∧
        (parked p).footprint.IsNestedIn B ∧
        (parked p).normalStart = (X p).normalStart ∧ (parked p).normalLength = (X p).normalLength ∧
        (∀ j ≠ (X p).normal, B.lower j + (margin : ℤ) ≤ (parked p).footprint.lower j ∧
          (parked p).footprint.upper j + (margin : ℤ) ≤ B.upper j) ∧
        (∀ q ∈ J, (parked p).footprint.SeparatedBy (H q) (gap : ℤ)) ∧
        ∀ q ∈ I, (parked p).footprint.SeparatedBy (X q).footprint (gap : ℤ)) ∧
      (I : Set ι).Pairwise (fun p q => (parked p).footprint.SeparatedBy (parked q).footprint (gap : ℤ)) := by
  let O := J.disjSum I
  let obs : κ ⊕ ι → HalfOpenLatticeBox 3 := Sum.elim H (fun p => (X p).footprint)
  have hObs (p : κ ⊕ ι) (hp : p ∈ O) : ∃ n : Fin 3, ∀ j ≠ n,
      (obs p).upper j - (obs p).lower j ≤ ((max bound width : ℕ) : ℤ) := by
    cases p with
    | inl p =>
      obtain ⟨n, hs⟩ := hSmall p (Finset.inl_mem_disjSum.mp hp)
      exact ⟨n, fun j hj => (hs j hj).trans (Int.ofNat_le.mpr (le_max_left _ _))⟩
    | inr p =>
      exact ⟨(X p).normal, fun j hj => (hWide p (Finset.inr_mem_disjSum.mp hp) j hj).trans
        (Int.ofNat_le.mpr (le_max_right _ _))⟩
  obtain ⟨δ, hPos, hPair⟩ := exists_transverse_periodicStreamParking_family B M I
    (fun p => (X p).footprint) (fun p => (X p).normal) O obs (max bound width) width gap margin
    hInside hWide hObs (fun j => by simpa only [O, Finset.card_disjSum, max_assoc, max_self] using hRoom j)
  refine ⟨δ, ?_, hPair⟩
  intro p hp
  obtain ⟨hKeep, hShift, hNested, hBound, hClear⟩ := hPos p hp
  exact ⟨hShift, hKeep, hNested, (X p).translateFootprint_normalStart (δ p) hKeep,
    (X p).translateFootprint_normalLength (δ p), hBound,
    (fun q hq => hClear (.inl q) (Finset.inl_mem_disjSum.mpr hq)),
    (fun q hq => hClear (.inr q) (Finset.inr_mem_disjSum.mpr hq))⟩

end ContinuousRectangleTilings.PeriodicMovieClip
