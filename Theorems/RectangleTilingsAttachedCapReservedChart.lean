import Theorems.RectangleTilingsAttachedCapRoomReservations
import Theorems.RectangleTilingsCapWithFixedParkingBank

/-! Protect the actual macro parking compartments and every possible
residue room of the attached event with the same positive zero-outlet
cap chart. All original physical cells are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 8500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem TwoAxisCondition.exists_capReservations_forAttachedEvent_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ,
    ∀ {ι κ θ : Type} {movie : Fin 4} {base : HalfOpenLatticeBox 3}
      {I : Finset ι} {F : ι → HalfOpenLatticeBox 3} {start : ℤ} {height pad coarse : ℕ}
      {radius space : ℤ} (X : MixedCapCollars P M movie base I F start height pad coarse radius space)
      {mesh : ℕ+} {phase : Site 3} {bankOwners : Finset κ} {bankObstacle : κ → HalfOpenLatticeBox 3}
      {bankSide bankGap bankMargin : ℕ}
      (L : PreselectedTransverseLanes mesh phase base (Finset.univ : Finset Unit)
        bankOwners bankObstacle bankSide bankGap bankMargin)
      {events side width depth margin outerMargin guard : ℕ} {J : Finset θ} {O : θ → HalfOpenLatticeBox 3}
      (G : SharedMovieEndpointGrid M events base J O side width depth margin outerMargin guard)
      (event : Fin events) (reverse : Bool) (padding : ℕ) (tag : MovieEndpointTag M events),
    let bank := (Finset.univ : Finset (Unit × Fin 3))
    let added := bank.disjSum (Finset.univ : Finset (Fin (M : ℕ)))
    let E := Sum.elim L.box (G.eventRoomEnvelope event reverse padding)
    let large := max cutoff (max pad coarse)
    cutoff ≤ height → 0 ≤ space → 0 < coarse →
    6 * coarse + 1 + 2 * padding ≤ margin → 4 * coarse ≤ outerMargin →
    large ≤ side + 2 * padding → 2 * space ≤ ((side + 2 * padding : ℕ) : ℤ) →
    (M : ℕ) ∣ side → (M : ℕ) ∣ padding →
    large ≤ bankSide → 2 * space ≤ (bankSide : ℤ) → (M : ℕ) ∣ bankSide →
    (∀ j, (large : ℤ) ≤ base.upper j - base.lower j ∧ 2 * space ≤ base.upper j - base.lower j) →
    0 < bankMargin → 4 * coarse ≤ bankMargin → 6 * coarse + 1 ≤ bankGap →
    (∀ p ∈ I, G.machine.SeparatedBy (X.outer p) (6 * (coarse : ℤ) + 1)) →
    (∀ q : Unit × Fin 3, G.machine.SeparatedBy (L.box q) (6 * (coarse : ℤ) + 1)) →
    (∀ p ∈ I, ∀ q : Unit × Fin 3, (X.outer p).SeparatedBy (L.box q) (6 * (coarse : ℤ) + 1)) →
    tag.1 ≠ some event →
    ∃ blank : (Unit × Fin 3) ⊕ Fin (M : ℕ) → HalfOpenLatticeBox 3,
    ∃ C : MixedCapCollars P M movie base (I.disjSum added) (Sum.elim F blank) start height pad coarse radius space,
      added.card = 3 + (M : ℕ) ∧
      (I.disjSum added).biUnion (fun p => ((Sum.elim F blank) p).finsetCells) = I.biUnion (fun p => (F p).finsetCells) ∧
      (∀ p, C.outer (.inl p) = X.outer p) ∧
      (∀ q, C.outer (.inr q) = E q) ∧
      (∀ (q : ↥added), (C.collars ⟨.inr q.val, Finset.inr_mem_disjSum.mpr q.property⟩).count = 0) ∧
      (∀ p : ↥I, (C.collars ⟨.inl p.val, Finset.inl_mem_disjSum.mpr p.property⟩).count = (X.collars p).count) ∧
      (∀ p ∈ I.disjSum added, (G.room tag).SeparatedBy (C.outer p) (6 * (coarse : ℤ) + 1)) := by
  obtain ⟨cutoff, attach⟩ := hP.exists_appendCapLookahead_four M hM
  refine ⟨cutoff, ?_⟩
  intro ι κ θ movie base I F start height pad coarse radius space X mesh phase bankOwners bankObstacle
    bankSide bankGap bankMargin L events side width depth margin outerMargin guard J O G
    event reverse padding tag bank added E large hTop hSpace hCoarse hMargin hOuter hEventSide hEventSpace hSideM hPadM
    hBankSide hBankSpace hBankSideM hBase hBankMargin hBankWall hBankGap hNative hMachineBank hBankNative hTag
  let gap := 6 * coarse + 1
  have hGap : (gap : ℤ) = 6 * (coarse : ℤ) + 1 := by simp [gap]
  obtain ⟨hMachine, hWidths, hEventPair, hRoomApart⟩ :=
    G.eventRoomEnvelope_geometry event reverse padding gap hMargin
  obtain ⟨hEventNest, hEventNonspan, hEventWalls⟩ := G.eventRoomEnvelope_outerFacts event reverse padding coarse
    hCoarse (by omega) hOuter
  have hBankWidth (p : Unit × Fin 3) (j : Fin 3) :
      (large : ℤ) ≤ (L.box p).upper j - (L.box p).lower j ∧
      2 * space ≤ (L.box p).upper j - (L.box p).lower j := by
    by_cases hj : j = p.2
    · subst j
      rw [L.normal_lower _ (Finset.mem_univ _), L.normal_upper _ (Finset.mem_univ _)]
      exact hBase p.2
    · rw [L.transverse_width _ (Finset.mem_univ _) _ hj]
      exact ⟨Int.ofNat_le.mpr hBankSide, hBankSpace⟩
  have hAxes (p : Unit × Fin 3) (k : Fin 3) (hk : k ≠ p.2) :
      base.lower k < (L.box p).lower k := by
    have hh := (L.transverse_margin p (Finset.mem_univ _) k hk).1
    have hm := Int.natCast_pos.mpr hBankMargin
    omega
  have hBankM (p : Unit × Fin 3) (j : Fin 3) (hj : j ≠ p.2) :
      (M : ℤ) ∣ (L.box p).upper j - (L.box p).lower j := by
    rw [L.transverse_width p (Finset.mem_univ _) j hj]
    exact Int.natCast_dvd_natCast.mpr hBankSideM
  have hEventM (r : Fin (M : ℕ)) (j : Fin 3) :
      (M : ℤ) ∣ (G.eventRoomEnvelope event reverse padding r).upper j -
        (G.eventRoomEnvelope event reverse padding r).lower j := by
    rw [hWidths]
    exact Int.natCast_dvd_natCast.mpr (Nat.dvd_add hSideM (hPadM.trans (dvd_mul_left _ _)))
  have hNewWidth (r : Fin (M : ℕ)) (j : Fin 3) :
      (large : ℤ) ≤ (G.eventRoomEnvelope event reverse padding r).upper j -
        (G.eventRoomEnvelope event reverse padding r).lower j ∧
      2 * space ≤ (G.eventRoomEnvelope event reverse padding r).upper j -
        (G.eventRoomEnvelope event reverse padding r).lower j := by
    rw [hWidths]
    exact ⟨Int.ofNat_le.mpr hEventSide, hEventSpace⟩
  have hWidth (p : (Unit × Fin 3) ⊕ Fin (M : ℕ)) (j : Fin 3) :
      (large : ℤ) ≤ (E p).upper j - (E p).lower j ∧ 2 * space ≤ (E p).upper j - (E p).lower j := by
    rcases p with p | r
    · exact hBankWidth p j
    · exact hNewWidth r j
  have hApart (p : ι) (hp : p ∈ I) (q : (Unit × Fin 3) ⊕ Fin (M : ℕ)) :
      (X.outer p).SeparatedBy (E q) (6 * (coarse : ℤ) + 1) := by
    rcases q with q | r
    · exact hBankNative p hp q
    · exact ((hNative p hp).subbox_left (hMachine r)).symm
  have hPair : Pairwise fun p q => (E p).SeparatedBy (E q) (6 * (coarse : ℤ) + 1) := by
    intro p q hpq
    rcases p with p | p <;> rcases q with q | q
    · exact (L.separated (Finset.mem_univ _) (Finset.mem_univ _) (fun h => hpq (congrArg Sum.inl h))).lower_gap
        (by exact_mod_cast hBankGap)
    · exact ((hMachineBank p).subbox_left (hMachine q)).symm
    · exact (hMachineBank q).subbox_left (hMachine p)
    · rw [← hGap]
      exact hEventPair (fun h => hpq (congrArg Sum.inr h))
  have hNest (p : (Unit × Fin 3) ⊕ Fin (M : ℕ)) : (E p).IsNestedIn base := by
    rcases p with p | r
    · exact L.nested p (Finset.mem_univ _)
    · exact hEventNest r
  have hPeriod (p : (Unit × Fin 3) ⊕ Fin (M : ℕ)) :
      ∃ i j, (i : Fin 3) ≠ j ∧ (M : ℤ) ∣ (E p).upper i - (E p).lower i ∧
        (M : ℤ) ∣ (E p).upper j - (E p).lower j := by
    rcases p with p | r
    · refine ⟨p.2.succAbove 0, p.2.succAbove 1, fun he => (by decide : (0 : Fin 2) ≠ 1)
        (Fin.succAbove_right_injective he), hBankM p _ (Fin.succAbove_ne _ _), hBankM p _ (Fin.succAbove_ne _ _)⟩
    · exact ⟨0, 1, by decide, hEventM r 0, hEventM r 1⟩
  have hSpan (p : (Unit × Fin 3) ⊕ Fin (M : ℕ)) : ProjectedRodExterior.NonspanningTwo base (E p) := by
    rcases p with p | r
    · exact ⟨p.2.succAbove 0, p.2.succAbove 1, fun he => (by decide : (0 : Fin 2) ≠ 1)
        (Fin.succAbove_right_injective he), Or.inl (hAxes p _ (Fin.succAbove_ne _ _)),
        Or.inl (hAxes p _ (Fin.succAbove_ne _ _))⟩
    · exact hEventNonspan r
  have hWalls (p : (Unit × Fin 3) ⊕ Fin (M : ℕ)) (j : Fin 3) :
      ((E p).lower j = base.lower j ∨ 4 * (coarse : ℤ) ≤ (E p).lower j - base.lower j) ∧
      ((E p).upper j = base.upper j ∨ 4 * (coarse : ℤ) ≤ base.upper j - (E p).upper j) := by
    rcases p with p | r
    · change ((L.box p).lower j = base.lower j ∨
          4 * (coarse : ℤ) ≤ (L.box p).lower j - base.lower j) ∧
        ((L.box p).upper j = base.upper j ∨
          4 * (coarse : ℤ) ≤ base.upper j - (L.box p).upper j)
      by_cases hj : j = p.2
      · subst j
        exact ⟨Or.inl (L.normal_lower p (Finset.mem_univ _)), Or.inl (L.normal_upper p (Finset.mem_univ _))⟩
      · have h := L.transverse_margin p (Finset.mem_univ _) j hj
        change base.lower j + (bankMargin : ℤ) ≤ (L.box p).lower j ∧
          (L.box p).upper j + (bankMargin : ℤ) ≤ base.upper j at h
        have hw : 4 * (coarse : ℤ) ≤ bankMargin := by exact_mod_cast hBankWall
        exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
    · exact ⟨Or.inr (hEventWalls r j).1, Or.inr (hEventWalls r j).2⟩
  obtain ⟨blank, C, hRead, hOld, hNew, hNewZero, hOldCount, _⟩ := attach X added E hTop hSpace
    (fun p _ => hNest p) (fun p _ j => ⟨
      (Int.ofNat_le.mpr (le_max_left cutoff (max pad coarse))).trans (hWidth p j).1, (hWidth p j).2,
      (Int.ofNat_le.mpr (le_max_right cutoff (max pad coarse))).trans (hWidth p j).1⟩)
    (fun p _ => hPeriod p) (fun p _ => hSpan p) (fun p _ j => (hWalls p j).1)
    (fun p _ j => (hWalls p j).2) (fun _ hp _ hq h => hPair h) (fun p hp q _ => hApart p hp q)
  refine ⟨blank, C, ?_, hRead, hOld, hNew, fun q => hNewZero q.val q.property, hOldCount, ?_⟩
  · simp [added, bank]
  · intro p hp
    rcases p with p | q
    · rw [hOld]
      exact (hNative p (Finset.inl_mem_disjSum.mp hp)).subbox_left (G.roomNested tag)
    · rw [hNew]
      rcases q with q | r
      · exact (hMachineBank q).subbox_left (G.roomNested tag)
      · rw [← hGap]
        exact hRoomApart tag hTag r

end ContinuousRectangleTilings
