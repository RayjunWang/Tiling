import Theorems.RectangleTilingsActualOrthantAggregation

/-!
# Uniform signed compact reduction for the actual owner vector

The input may meet all four auxiliary cuts or miss a cut. The former
uses full-cut reduction and the latter a guarded fat inverse. Either
sign is represented by a uniformly bounded positive indexed family,
all of whose members miss at least one cut. Multiplicity is retained.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_signedCompactReduction {P : Finset (Box 4)}
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (M : ℕ) (hMpos : 0 < M) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (a : ℤ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) a 1) :
    ∃ (depth : ℤ) (bound : ℕ) (collar : ℤ), a ≤ depth ∧ 0 < collar ∧
      ∀ (C : HalfOpenLatticeBox 4) (R : ↥P) (positive : Bool),
      IsFatCompactGrid depth R C →
      ∃ (I : Type) (S : Finset I) (B : I → HalfOpenLatticeBox 4) (tile : I → ↥P),
        S.card ≤ bound ∧
        (∀ D ∈ S, (B D).IsNestedIn (compactPacketWorkBox C collar) ∧
          IsFatCompactGrid a (tile D) (B D) ∧ (∃ j, ¬ (B D).CrossesZero j)) ∧
        ∀ σ, (∑ D ∈ S, orthantFragmentCharge P (B D).finsetCells σ) =
          if positive then orthantFragmentCharge P C.finsetCells σ
          else -orthantFragmentCharge P C.finsetCells σ := by
  obtain ⟨fd, fb, fc, hfd, hfc, full⟩ :=
    exists_signedFullCutCompactReduction hV hP M hMpos hM a ha haM
  have hg (j : Fin 4) := hP.exists_bounded_guardedCompactInverse M hMpos hM j a ha haM
  choose gd gb gc hgd hgc guarded using hg
  let depth := max a (max fd (∑ j : Fin 4, gd j))
  let bound := 1 + fb + ∑ j : Fin 4, gb j
  let collar := fc + ∑ j : Fin 4, gc j
  have had : a ≤ depth := le_max_left _ _
  have hfd' : fd ≤ depth := (le_max_left _ _).trans (le_max_right _ _)
  have hgd' (j : Fin 4) : gd j ≤ depth :=
    (Finset.single_le_sum (fun k _ => ha.le.trans (hgd k)) (Finset.mem_univ j)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hfc' : fc ≤ collar := by
    have h := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => (hgc j).le)
    dsimp only [collar]
    omega
  have hgc' (j : Fin 4) : gc j ≤ collar := by
    have h := Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) => (hgc k).le)
      (Finset.mem_univ j)
    dsimp only [collar]
    omega
  have hc : 0 < collar := hfc.trans_le hfc'
  refine ⟨depth, bound, collar, had, hc, ?_⟩
  intro C R positive hC
  have hCa : IsFatCompactGrid a R C := hC.mono had
  have hdiv (i : Fin 4) := (hC i).2.1
  by_cases hall : ∀ i, C.CrossesZero i
  · have hdeep (i : Fin 4) : fd ≤ -C.lower i ∧ fd ≤ C.upper i := by
      have hi := hall i
      have hl := (hC i).2.2.1 (ne_of_lt hi.1)
      have hu := (hC i).2.2.2 (ne_of_gt hi.2)
      rw [abs_of_neg hi.1] at hl
      rw [abs_of_pos hi.2] at hu
      constructor <;> omega
    obtain ⟨I, S, B, tile, hcard, hboxes, hcharge⟩ := full C R positive hdeep hdiv
    refine ⟨I, S, B, tile, ?_, ?_, hcharge⟩
    · dsimp only [bound]; omega
    · intro D hD
      obtain ⟨hfat, hmiss, hb⟩ := hboxes D hD
      refine ⟨?_, hfat, hmiss⟩
      intro i
      have he := hb i
      have hw := (hfat i).1
      change C.lower i - collar ≤ (B D).lower i ∧ (B D).lower i ≤ (B D).upper i ∧
        (B D).upper i ≤ C.upper i + collar
      constructor
      · omega
      · constructor <;> omega
  · obtain ⟨j, hj⟩ := not_forall.mp hall
    cases hp : positive
    · have hdeep (i : Fin 4) : gd j ≤ C.upper i - C.lower i ∧
          (C.CrossesZero i → gd j ≤ -C.lower i ∧ gd j ≤ C.upper i) ∧
          (C.lower i ≠ 0 → a ≤ |C.lower i|) ∧ (C.upper i ≠ 0 → a ≤ |C.upper i|) := by
        refine ⟨(hgd' j).trans (hC i).1, ?_, (hCa i).2.2⟩
        intro hi
        have hl := (hC i).2.2.1 (ne_of_lt hi.1)
        have hu := (hC i).2.2.2 (ne_of_gt hi.2)
        rw [abs_of_neg hi.1] at hl
        rw [abs_of_pos hi.2] at hu
        have hdj := hgd' j
        constructor <;> omega
      obtain ⟨W, S, B, hn, _, _, _, hcol, hcard, _, _, hboxes, hcharge⟩ :=
        guarded j C R hj hdeep hdiv
      refine ⟨AnchoredBox P, S, B, AnchoredBox.tile, ?_, ?_, ?_⟩
      · have hh := Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) =>
            Nat.zero_le (gb k)) (Finset.mem_univ j)
        dsimp only [bound]; omega
      · intro D hD
        obtain ⟨hb, hmiss, hfat⟩ := hboxes D hD
        refine ⟨?_, hfat, j, hmiss⟩
        intro i
        have hbi := hb i
        have hci := hcol i
        have hgi := hgc' j
        change C.lower i - collar ≤ (B D).lower i ∧ (B D).lower i ≤ (B D).upper i ∧
          (B D).upper i ≤ C.upper i + collar
        constructor
        · omega
        · exact ⟨hbi.2.1, by omega⟩
      · simpa only [Bool.false_eq_true, if_false] using hcharge
    · refine ⟨Unit, {()}, fun _ => C, fun _ => R, ?_, ?_, ?_⟩
      · simp only [Finset.card_singleton]
        dsimp only [bound]
        omega
      · intro D _
        refine ⟨?_, hCa, j, hj⟩
        intro i
        have hw := (hCa i).1
        change C.lower i - collar ≤ C.lower i ∧ C.lower i ≤ C.upper i ∧ C.upper i ≤ C.upper i + collar
        constructor
        · omega
        · constructor <;> omega
      · intro σ
        simp only [Finset.sum_singleton, if_true]

/-- Physical signed compact reduction with exact equality for every actual
coarse owner, including owners that contain several auxiliary orthants. -/
theorem exists_signedCompactReductionAt_actualOwners {P : Finset (Box 4)}
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (M : ℕ) (hMpos : 0 < M) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (a : ℤ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) a 1) :
    ∃ (depth : ℤ) (bound : ℕ) (collar : ℤ), a ≤ depth ∧ 0 < collar ∧
      ∀ (nearFactor gap : ℕ) (F : RegulatedFaceFamily 4 nearFactor gap)
      (x : FreeBinaryShift 4) (A : ℕ) (anchor g : Site 4)
      (C : HalfOpenLatticeBox 4) (R : ↥P) (positive : Bool),
      IsFatCompactGrid depth R (C.translate (-g)) →
      ActualJunctionWorkBox F x A anchor g (compactPacketWorkBox C collar) →
      ∃ (I : Type) (S : Finset I) (B : I → HalfOpenLatticeBox 4) (tile : I → ↥P),
        S.card ≤ bound ∧
        (∀ D ∈ S, (B D).IsNestedIn (compactPacketWorkBox C collar) ∧
          IsFatCompactGrid a (tile D) ((B D).translate (-g)) ∧
          (∃ j, ¬ ((B D).translate (-g)).CrossesZero j)) ∧
        ∀ H, (∑ D ∈ S, actualCarrierVector F x P (B D).finsetCells H) =
          if positive then actualCarrierVector F x P C.finsetCells H
          else -actualCarrierVector F x P C.finsetCells H := by
  obtain ⟨depth, bound, collar, hdepth, hcollar, reduce⟩ :=
    exists_signedCompactReduction hV hP M hMpos hM a ha haM
  refine ⟨depth, bound, collar, hdepth, hcollar, ?_⟩
  intro nf gap F x A anchor g C R positive hfat hwork
  let C₀ := C.translate (-g)
  obtain ⟨I, S, B, tile, hcard, hboxes, hcharge⟩ := reduce C₀ R positive hfat
  have hcancel (D : HalfOpenLatticeBox 4) : (D.translate g).translate (-g) = D := by
    apply HalfOpenLatticeBox.ext <;> funext i <;> simp [HalfOpenLatticeBox.translate]
  have hCeq : C₀.translate g = C := by
    apply HalfOpenLatticeBox.ext <;> funext i <;> simp [C₀, HalfOpenLatticeBox.translate]
  let B' := fun D => (B D).translate g
  have hnest (D : I) (hD : D ∈ S) : (B' D).IsNestedIn (compactPacketWorkBox C collar) := by
    intro i
    have hb := (hboxes D hD).1 i
    simp only [B', C₀, compactPacketWorkBox, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply] at hb ⊢
    constructor
    · omega
    · constructor <;> omega
  have hCnest : C.IsNestedIn (compactPacketWorkBox C collar) := by
    intro i
    have hw := (hfat i).1
    change depth ≤ (-g i + C.upper i) - (-g i + C.lower i) at hw
    change C.lower i - collar ≤ C.lower i ∧ C.lower i ≤ C.upper i ∧ C.upper i ≤ C.upper i + collar
    constructor
    · omega
    · constructor <;> omega
  have hphysical (σ : Fin 4 → Bool) :
      (∑ D ∈ S, orthantChargeAt P g (B' D).finsetCells σ) =
        if positive then orthantChargeAt P g C.finsetCells σ else -orthantChargeAt P g C.finsetCells σ := by
    change (∑ D ∈ S, orthantChargeAt P g ((B D).translate g).finsetCells σ) = _
    simp_rw [orthantChargeAt_translate_box]
    rw [← hCeq, orthantChargeAt_translate_box, ← Finset.mul_sum, hcharge σ]
    cases positive
    · exact mul_neg _ _
    · rfl
  refine ⟨I, S, B', tile, hcard, ?_, ?_⟩
  · intro D hD
    exact ⟨hnest D hD, by simpa only [B', hcancel] using (hboxes D hD).2⟩
  · intro H
    exact hwork.sum_owner_vector_eq_of_orthants P S (fun D => (B' D).finsetCells)
      C.finsetCells positive
      (fun D hD u hu => ((compactPacketWorkBox C collar).mem_finsetCells_iff u).mp
        ((hnest D hD).finsetCells_subset hu))
      (fun u hu => ((compactPacketWorkBox C collar).mem_finsetCells_iff u).mp
        (hCnest.finsetCells_subset hu)) hphysical H

end ContinuousRectangleTilings
