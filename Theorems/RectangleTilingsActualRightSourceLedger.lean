import Theorems.RectangleTilingsActualCenterSourceCharge
import Theorems.RectangleTilingsCausalOutsideFamilyCollectorSlots

/-! The real upper prefix and ordinary inward suffix use disjoint
original times and the same injectively addressed parking catalogue.
Reflection carries their exact original charge to the physical right. -/

set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray OutsideCellBatch
open scoped Classical BigOperators

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem actualRightSourceLedger {α τ κ : Type} {mesh : ℕ+} {phase : Site 3}
    {keys : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side bankGap margin ports : ℕ}
    (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys J O side bankGap margin)
    {start : ℤ} (C : LiteralMovieChronology start (-S.outsideStart) M)
    (D : ∀ k : Fin C.count, OutsideCellBatch C movie (projectedLatticeBox A movie).finsetCells k)
    {address : Fin C.count × Fin ports ↪ τ}
    (F : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))
    (E : Finset α) (capKey : α ↪ τ)
    (capX capY : α → StraightMovieBridge M movie) (capSource : α → Finset (Site 4))
    (hCapKey : ∀ p ∈ E, capKey p ∈ keys)
    (hSeparateKey : ∀ p ∈ E, ∀ q : Key D, capKey p ≠ FixedBankCertificate.familyKey F q)
    (hCapNest : ∀ p ∈ E, (capY p).outgoing.footprint.IsNestedIn (L.box (capKey p, (capY p).outgoing.normal)))
    (hCapAway : ∀ p ∈ E, ∀ q ∈ keys, ∀ j,
      Disjoint (L.box (q, j)).finsetCells (capX p).outgoing.footprint.finsetCells)
    (hCapPair : (E : Set α).PairwiseDisjoint fun p => (capX p).cells)
    (hCapOriginal : ∀ p ∈ E, finiteRegionCharge P (capY p).outgoing.movieCells = finiteRegionCharge P (capSource p))
    (hCapX : ∀ p ∈ E, -A.upper movie ≤ (capX p).outgoing.start ∧
      (capX p).arrival + ((capX p).arrivalWidth : ℤ) ≤ start)
    (hCapY : ∀ p ∈ E, -A.upper movie ≤ (capY p).outgoing.start ∧ (capY p).cut ≤ -S.outsideStart ∧
      -S.outsideStart ≤ (capY p).arrival ∧ (capY p).cut ≡ -S.outsideStart [ZMOD (M : ℤ)])
    (hCapInside : ∀ p ∈ E, (capX p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hCapPositive : ∀ p ∈ E, FiniteRegionTiling P (capX p).cells ∧ FiniteRegionTiling P (capY p).cells)
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (hArrive : ∀ p, -S.outsideStart ≤ (Y p).arrival)
    (hTailPositive : ∀ p, FiniteRegionTiling P (Y p).cells)
    (hStart : -A.upper movie ≤ start) (hFinish : start ≤ -S.outsideStart)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let family := E.disjSum (Finset.univ : Finset (Key D))
    let Xr := Sum.elim (fun p => (capX p).reflect 0) (fun p => (originalAt D p).reflect 0)
    let Yr := Sum.elim (fun p => (capY p).reflect 0) (fun p => (Y p).reflect 0)
    let source := Sum.elim (fun p => reflectRegion movie 0 (capSource p))
      (fun p => reflectRegion movie 0 (originalAt D p).outgoing.movieCells)
    let streams := family.biUnion fun p => (Xr p).cells ∪ (Yr p).cells
    (∀ p ∈ family, S.outsideStart ≤ (Xr p).outgoing.start ∧ S.outsideStart ≤ (Yr p).arrival ∧
      FiniteRegionTiling P ((Xr p).cells ∪ (Yr p).cells) ∧
      finiteRegionCharge P (source p) + finiteRegionCharge P (Yr p).outgoing.movieCells = 0) ∧
    (family : Set (α ⊕ Key D)).PairwiseDisjoint (fun p => (Xr p).cells ∪ (Yr p).cells) ∧
    finiteRegionCharge P (streams ∩ extrudedRegion movie S.outsideStart S.rightHeight base) =
      ∑ p ∈ family, finiteRegionCharge P (source p) := by
  intro base family Xr Yr source streams
  let X := Sum.elim capX (originalAt D)
  let Q := Sum.elim capY Y
  let src := Sum.elim capSource (fun p => (originalAt D p).outgoing.movieCells)
  let key := Sum.elim capKey (FixedBankCertificate.familyKey F)
  have hKey (p : α ⊕ Key D) (hp : p ∈ family) : key p ∈ keys := by
    rcases p with p | p
    · exact hCapKey p (Finset.inl_mem_disjSum.mp hp)
    · exact (F p.1).key_mem p.2
  have hInject (p q : α ⊕ Key D) (hp : p ∈ family) (hq : q ∈ family) (h : key p = key q) : p = q := by
    rcases p with p | p <;> rcases q with q | q
    · exact congrArg Sum.inl (capKey.injective h)
    · exact (hSeparateKey p (Finset.inl_mem_disjSum.mp hp) q h).elim
    · exact (hSeparateKey q (Finset.inl_mem_disjSum.mp hq) p h.symm).elim
    · exact congrArg Sum.inr ((FixedBankCertificate.familyKey F).injective h)
  have hBank (p : α ⊕ Key D) (hp : p ∈ family) :
      (Q p).outgoing.footprint.IsNestedIn (L.box (key p, (Q p).outgoing.normal)) := by
    rcases p with p | p
    · exact hCapNest p (Finset.inl_mem_disjSum.mp hp)
    · change (Y p).outgoing.footprint.IsNestedIn
        (L.box (FixedBankCertificate.familyKey F p, (Y p).outgoing.normal))
      rw [hOut p]
      exact (F p.1).parked_in_bank p.2
  have hSep (p : α ⊕ Key D) (hp : p ∈ family) (q : τ) (hq : q ∈ keys) (j : Fin 3) :
      Disjoint (L.box (q, j)).finsetCells (X p).outgoing.footprint.finsetCells := by
    rcases p with p | p
    · exact hCapAway p (Finset.inl_mem_disjSum.mp hp) q hq j
    · exact (F p.1).original_avoids_bank p.2 q hq j
  have hBetween (p q : α ⊕ Key D) (hp : p ∈ family) (hq : q ∈ family) : Disjoint (X p).cells (Q q).cells :=
    (X p).disjoint_of_lane_disjoint (Q q)
      ((hSep p hp (key q) (hKey q hq) (Q q).outgoing.normal).symm.mono_right (hBank q hq).finsetCells_subset)
  have hXPair : (family : Set (α ⊕ Key D)).PairwiseDisjoint fun p => (X p).cells := by
    intro p hp q hq hn
    rcases p with p | p <;> rcases q with q | q
    · exact hCapPair (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq) (fun h => hn (congrArg Sum.inl h))
    · exact (capX p).disjoint_of_ordered_times (originalAt D q)
        ((hCapX p (Finset.inl_mem_disjSum.mp hp)).2.trans
          (((C.cell_bounds q.1.isLt).1).trans ((D q.1).original_start q.2)))
    · exact ((capX q).disjoint_of_ordered_times (originalAt D p)
        ((hCapX q (Finset.inl_mem_disjSum.mp hq)).2.trans
          (((C.cell_bounds p.1.isLt).1).trans ((D p.1).original_start p.2)))).symm
    · apply original_disjoint D _ (fun h => hn (congrArg Sum.inr h))
      intro a b hab he
      rcases a with ⟨i, a⟩
      rcases b with ⟨j, b⟩
      change i = j at he
      subst j
      exact (F i).original_pairwise (fun h => hab (by cases h; rfl))
  have hPair : (family : Set (α ⊕ Key D)).PairwiseDisjoint fun p => (X p).cells ∪ (Q p).cells := by
    intro p hp q hq hn
    change Disjoint ((X p).cells ∪ (Q p).cells) ((X q).cells ∪ (Q q).cells)
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨hXPair hp hq hn, hBetween p q hp hq⟩, (hBetween q p hq hp).symm, ?_⟩
    apply (Q p).disjoint_of_lane_disjoint (Q q)
    exact (L.source_boxes_separated (hKey p hp) (hKey q hq)
      (fun h => hn (hInject p q hp hq (congrArg Prod.fst h))) (hBank p hp) (hBank q hq)).disjoint_finsetCells
      (Int.natCast_nonneg _)
  have hXTime (p : α ⊕ Key D) (hp : p ∈ family) : -A.upper movie ≤ (X p).outgoing.start ∧
      (X p).arrival + ((X p).arrivalWidth : ℤ) ≤ -S.outsideStart := by
    rcases p with p | p
    · obtain ⟨hl, hh⟩ := hCapX p (Finset.inl_mem_disjSum.mp hp)
      exact ⟨hl, hh.trans hFinish⟩
    · exact ⟨(hStart.trans (C.cell_bounds p.1.isLt).1).trans ((D p.1).original_start p.2),
        ((D p.1).original_end p.2).trans (C.cell_bounds p.1.isLt).2⟩
  have hYTime (p : α ⊕ Key D) (hp : p ∈ family) : -A.upper movie ≤ (Q p).outgoing.start ∧
      (Q p).cut ≤ -S.outsideStart ∧ -S.outsideStart ≤ (Q p).arrival ∧ (Q p).cut ≡ -S.outsideStart [ZMOD (M : ℤ)] := by
    rcases p with p | p
    · exact hCapY p (Finset.inl_mem_disjSum.mp hp)
    · change -A.upper movie ≤ (Y p).outgoing.start ∧ (Y p).cut ≤ -S.outsideStart ∧
        -S.outsideStart ≤ (Y p).arrival ∧ (Y p).cut ≡ -S.outsideStart [ZMOD (M : ℤ)]
      have hCut : (Y p).cut = (parkedAt D p).cut := by simp only [StraightMovieBridge.cut, hOut p]
      refine ⟨?_, hCut.trans_le (((D p.1).parked_cut p.2).trans (C.cell_bounds p.1.isLt).2),
        hArrive p, hCut.symm ▸ (F p.1).parked_phase p.2⟩
      rw [hOut p]
      exact (hStart.trans (C.cell_bounds p.1.isLt).1).trans ((D p.1).parked_start p.2)
  have hInside (p : α ⊕ Key D) (hp : p ∈ family) :
      (X p).outgoing.footprint.finsetCells ⊆ base ∧ (Q p).outgoing.footprint.finsetCells ⊆ base := by
    refine ⟨?_, (hBank p hp).finsetCells_subset.trans
      (L.nested (key p, (Q p).outgoing.normal) (hKey p hp)).finsetCells_subset⟩
    rcases p with p | p
    · exact hCapInside p (Finset.inl_mem_disjSum.mp hp)
    · exact (F p.1).original_inside p.2
  have hPositive (p : α ⊕ Key D) (hp : p ∈ family) :
      FiniteRegionTiling P (X p).cells ∧ FiniteRegionTiling P (Q p).cells := by
    rcases p with p | p
    · exact hCapPositive p (Finset.inl_mem_disjSum.mp hp)
    · exact ⟨(F p.1).original_positive p.2, hTailPositive p⟩
  have hOriginal (p : α ⊕ Key D) (hp : p ∈ family) :
      finiteRegionCharge P (Q p).outgoing.movieCells = finiteRegionCharge P (src p) := by
    rcases p with p | p
    · exact hCapOriginal p (Finset.inl_mem_disjSum.mp hp)
    · change finiteRegionCharge P (Y p).outgoing.movieCells = _
      rw [hOut p]
      exact (F p.1).true_charge p.2
  have hXr (p : α ⊕ Key D) : Xr p = (X p).reflect 0 := by cases p <;> rfl
  have hYr (p : α ⊕ Key D) : Yr p = (Q p).reflect 0 := by cases p <;> rfl
  have hSource (p : α ⊕ Key D) : source p = reflectRegion movie 0 (src p) := by cases p <;> rfl
  obtain ⟨hTiles, hRightPair⟩ := OutsideCellBatch.reflect_channels family X Q
    (fun p hp => (hPositive p hp).1.union (hPositive p hp).2 (hBetween p p hp hp)) hPair
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [hXr, hYr, hSource]
    refine ⟨?_, ?_, hTiles p hp, ?_⟩
    · change S.outsideStart ≤ 0 - ((X p).arrival + ((X p).arrivalWidth : ℤ))
      have h := (hXTime p hp).2
      omega
    · change S.outsideStart ≤ 0 - (Q p).cut
      have h := (hYTime p hp).2.1
      omega
    · have h := (Q p).endpoint_charges_zero hP hM
      rw [hOriginal p hp] at h
      rw [(Q p).reflect_outgoing_movieCells 0]
      exact finiteRegionCharge_reflect_sum_zero P movie 0 _ _ h
  · simpa only [hXr, hYr] using hRightPair
  · have hClock : -A.upper movie + (S.rightHeight : ℤ) = -S.outsideStart := by
      have h := S.rightHeight_end
      omega
    have h := StraightMovieBridge.family_outside_clip_charge hP hM family X Q src base (-A.upper movie)
      S.rightHeight (-S.outsideStart) hClock hXTime hYTime hInside hPair (fun p hp => hBetween p p hp hp)
      (fun p hp => (hPositive p hp).1) hOriginal
    have hBounds : -(S.outsideStart + (S.rightHeight : ℤ)) = -A.upper movie := congrArg Neg.neg S.rightHeight_end
    have h' := StraightMovieBridge.reflected_outside_source_charge family X Q src base S.outsideStart S.rightHeight
      (by simpa only [hBounds] using h)
    simpa only [streams, hXr, hYr, hSource] using h'

end ContinuousRectangleTilings.ScheduledDirectionalMovie
