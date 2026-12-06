import Theorems.RectangleTilingsClearRoom
import Theorems.RectangleTilingsLaneSeparation

/-! Actual residue-correct parking lanes for long streams. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

private def parkingBase (B : HalfOpenLatticeBox 3) (normal : Fin 3) : HalfOpenLatticeBox 2 :=
  ⟨Fin.removeNth normal B.lower, Fin.removeNth normal B.upper⟩

/-- Park a long stream without changing either of its normal endpoints.
Every obstacle needs a bounded side in only one transverse direction.
The room budget is independent of the length of any normal support. -/
theorem exists_transverse_periodicStreamParking {ι : Type*}
    (ambient source : HalfOpenLatticeBox 3) (normal : Fin 3) (M : ℕ+)
    (I : Finset ι) (H : ι → HalfOpenLatticeBox 3) (bound width gap margin : ℕ)
    (hSource : source.IsNestedIn ambient)
    (hWidth : ∀ j ≠ normal, source.upper j - source.lower j ≤ (width : ℤ))
    (hSmall : ∀ p ∈ I, ∃ j ≠ normal, (H p).upper j - (H p).lower j ≤ (bound : ℤ))
    (hClear : ∀ j ≠ normal, ((((I.card + 1) * (width + (M : ℕ) + bound + 2 * gap) + 2 * margin : ℕ)) : ℤ) ≤
      ambient.upper j - ambient.lower j) :
    ∃ shift : Site 3,
      let parked := source.translate shift
      shift normal = 0 ∧ (∀ j, (M : ℤ) ∣ shift j) ∧
      parked.IsNestedIn ambient ∧
      (∀ j ≠ normal, ambient.lower j + (margin : ℤ) ≤ parked.lower j ∧
        parked.upper j + (margin : ℤ) ≤ ambient.upper j) ∧
      (∀ p ∈ I, parked.SeparatedBy (H p) (gap : ℤ)) := by
  let side := width + (M : ℕ)
  let base := parkingBase ambient normal
  let obs := fun p => parkingBase (H p) normal
  have hThin (p : ι) (hp : p ∈ I) : ∃ j, (obs p).upper j - (obs p).lower j ≤ (bound : ℤ) := by
    obtain ⟨j, hj, hh⟩ := hSmall p hp
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact ⟨k, hh⟩
  obtain ⟨R, hSide, hMargin, hAvoid⟩ := exists_clearRoom_of_bounded_side base I obs bound side gap margin hThin
    (fun j => hClear (normal.succAbove j) (Fin.succAbove_ne _ _))
  let anchor (j : Fin 2) := residueLaneStart (M : ℕ) (R.lower j) 0 (source.lower (normal.succAbove j)) 0
  have hAnchor (j : Fin 2) : R.lower j ≤ anchor j ∧ anchor j < R.lower j + (M : ℤ) ∧
      anchor j ≡ source.lower (normal.succAbove j) [ZMOD (M : ℤ)] := by
    simpa only [anchor, Nat.cast_zero, zero_mul, add_zero] using
      residueLaneStart_spec (M : ℕ) M.pos (R.lower j) 0 (source.lower (normal.succAbove j)) 0
  let shift := Fin.insertNth (α := fun _ : Fin 3 => ℤ) normal 0
    (fun j => anchor j - source.lower (normal.succAbove j))
  let parked := source.translate shift
  have hNorm : shift normal = 0 := Fin.insertNth_apply_same (α := fun _ : Fin 3 => ℤ) _ _ _
  have hLo (j : Fin 2) : parked.lower (normal.succAbove j) = anchor j := by
    change shift (normal.succAbove j) + source.lower (normal.succAbove j) = anchor j
    simp only [shift, Fin.insertNth_apply_succAbove, sub_add_cancel]
  have hUp (j : Fin 2) : parked.upper (normal.succAbove j) =
      anchor j + (source.upper (normal.succAbove j) - source.lower (normal.succAbove j)) := by
    change shift (normal.succAbove j) + source.upper (normal.succAbove j) =
      anchor j + (source.upper (normal.succAbove j) - source.lower (normal.succAbove j))
    simp only [shift, Fin.insertNth_apply_succAbove]
    ring
  have hNested : (parkingBase parked normal).IsNestedIn R := by
    intro j
    change R.lower j ≤ parked.lower (normal.succAbove j) ∧
      parked.lower (normal.succAbove j) ≤ parked.upper (normal.succAbove j) ∧
      parked.upper (normal.succAbove j) ≤ R.upper j
    have hSrc := (hSource (normal.succAbove j)).2.1
    have hW := hWidth (normal.succAbove j) (Fin.succAbove_ne _ _)
    have h := hAnchor j
    have hs := hSide j
    change R.upper j - R.lower j = ((width + (M : ℕ) : ℕ) : ℤ) at hs
    push_cast at hs
    rw [hLo j, hUp j]
    omega
  have hMargin' (j : Fin 2) : ambient.lower (normal.succAbove j) + (margin : ℤ) ≤ parked.lower (normal.succAbove j) ∧
      parked.upper (normal.succAbove j) + (margin : ℤ) ≤ ambient.upper (normal.succAbove j) := by
    have hb := hMargin j
    have hn := hNested j
    change ambient.lower (normal.succAbove j) + (margin : ℤ) ≤ R.lower j ∧
      R.upper j + (margin : ℤ) ≤ ambient.upper (normal.succAbove j) at hb
    change R.lower j ≤ parked.lower (normal.succAbove j) ∧
      parked.lower (normal.succAbove j) ≤ parked.upper (normal.succAbove j) ∧
      parked.upper (normal.succAbove j) ≤ R.upper j at hn
    omega
  refine ⟨shift, hNorm, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove normal j
    · subst j
      rw [hNorm]
      exact dvd_zero _
    · change (M : ℤ) ∣ shift (normal.succAbove k)
      rw [show shift (normal.succAbove k) =
        anchor k - source.lower (normal.succAbove k) from Fin.insertNth_apply_succAbove _ _ _ _]
      exact (hAnchor k).2.2.symm.dvd
  · intro j
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove normal j
    · subst j
      change ambient.lower normal ≤ shift normal + source.lower normal ∧
        shift normal + source.lower normal ≤ shift normal + source.upper normal ∧
        shift normal + source.upper normal ≤ ambient.upper normal
      simpa only [hNorm, zero_add] using hSource normal
    · have h := hMargin' k
      have hv : parked.lower (normal.succAbove k) ≤ parked.upper (normal.succAbove k) := (hNested k).2.1
      have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
      exact ⟨(le_add_of_nonneg_right hm).trans h.1, hv, (le_add_of_nonneg_right hm).trans h.2⟩
  · intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact hMargin' k
  · intro p hp
    obtain ⟨j, hj⟩ := hAvoid p hp
    have hn := hNested j
    refine ⟨normal.succAbove j, ?_⟩
    rcases hj with h | h
    · left
      have hUp : parked.upper (normal.succAbove j) ≤ R.upper j := hn.2.2
      change R.upper j + (gap : ℤ) ≤ (H p).lower (normal.succAbove j) at h
      change parked.upper (normal.succAbove j) + (gap : ℤ) ≤ (H p).lower (normal.succAbove j)
      omega
    · right
      have hLo : R.lower j ≤ parked.lower (normal.succAbove j) := hn.1
      exact h.trans hLo

/-- All parked streams have disjoint literal supports. New lanes avoid
the entire future obstacle family and every previously chosen lane. -/
theorem exists_transverse_periodicStreamParking_family {ι κ : Type*}
    (ambient : HalfOpenLatticeBox 3) (M : ℕ+) (I : Finset ι)
    (source : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3)
    (J : Finset κ) (H : κ → HalfOpenLatticeBox 3) (bound width gap margin : ℕ)
    (hSource : ∀ p ∈ I, (source p).IsNestedIn ambient)
    (hWidth : ∀ p ∈ I, ∀ j ≠ normal p, (source p).upper j - (source p).lower j ≤ (width : ℤ))
    (hSmall : ∀ q ∈ J, ∃ n : Fin 3, ∀ j ≠ n, (H q).upper j - (H q).lower j ≤ (bound : ℤ))
    (hClear : ∀ j, ((((J.card + I.card + 1) * (width + (M : ℕ) + max bound width + 2 * gap) +
      2 * margin : ℕ)) : ℤ) ≤ ambient.upper j - ambient.lower j) :
    ∃ shift : ι → Site 3,
      let parked (p : ι) := (source p).translate (shift p)
      (∀ p ∈ I, shift p (normal p) = 0 ∧ (∀ j, (M : ℤ) ∣ shift p j) ∧
        (parked p).IsNestedIn ambient ∧
        (∀ j ≠ normal p, ambient.lower j + (margin : ℤ) ≤ (parked p).lower j ∧
          (parked p).upper j + (margin : ℤ) ≤ ambient.upper j) ∧
        (∀ q ∈ J, (parked p).SeparatedBy (H q) (gap : ℤ))) ∧
      (I : Set ι).Pairwise fun p q => (parked p).SeparatedBy (parked q) (gap : ℤ) := by
  classical
  have other : ∀ a b : Fin 3, ∃ j : Fin 3, j ≠ a ∧ j ≠ b := by decide
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert p I hp ih =>
    let pitch := width + (M : ℕ) + max bound width + 2 * gap
    have hRoom (j : Fin 3) : ((((J.card + I.card + 1) * pitch + 2 * margin : ℕ)) : ℤ) ≤
        ambient.upper j - ambient.lower j := by
      apply le_trans _ (hClear j)
      exact Int.ofNat_le.mpr (Nat.add_le_add_right
        (Nat.mul_le_mul_right pitch (by rw [Finset.card_insert_of_notMem hp]; omega)) _)
    have hS (q : ι) (hq : q ∈ I) := hSource q (Finset.mem_insert_of_mem hq)
    have hW (q : ι) (hq : q ∈ I) := hWidth q (Finset.mem_insert_of_mem hq)
    obtain ⟨oldShift, hOld, hOldPair⟩ := ih hS hW hRoom
    let old (q : ι) := (source q).translate (oldShift q)
    let O := J.disjSum I
    let obs : κ ⊕ ι → HalfOpenLatticeBox 3 := Sum.elim H old
    have hObs (q : κ ⊕ ι) (hq : q ∈ O) : ∃ j ≠ normal p,
        (obs q).upper j - (obs q).lower j ≤ ((max bound width : ℕ) : ℤ) := by
      cases q with
      | inl q =>
        obtain ⟨n, hn⟩ := hSmall q (Finset.inl_mem_disjSum.mp hq)
        obtain ⟨j, hpj, hqj⟩ := other (normal p) n
        exact ⟨j, hpj, (hn j hqj).trans (Int.ofNat_le.mpr (le_max_left _ _))⟩
      | inr q =>
        obtain ⟨j, hpj, hqj⟩ := other (normal p) (normal q)
        refine ⟨j, hpj, ?_⟩
        have hw := hW q (Finset.inr_mem_disjSum.mp hq) j hqj
        have hf : (width : ℤ) ≤ ((max bound width : ℕ) : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
        change oldShift q j + (source q).upper j - (oldShift q j + (source q).lower j) ≤ _
        omega
    obtain ⟨s, hN, hM, hNested, hMargin, hAvoid⟩ :=
      exists_transverse_periodicStreamParking ambient (source p) (normal p) M O obs (max bound width) width gap margin
        (hSource p (Finset.mem_insert_self _ _)) (hWidth p (Finset.mem_insert_self _ _)) hObs
        (fun j _ => by simpa only [O, Finset.card_disjSum, pitch] using hRoom j)
    let shift := Function.update oldShift p s
    have hNew q (he : q = p) : shift q = s := by subst q; exact Function.update_self _ _ _
    have hKeep q (he : q ≠ p) : shift q = oldShift q := Function.update_of_ne he _ _
    refine ⟨shift, ?_, ?_⟩
    · intro q hq
      dsimp only
      rcases eq_or_ne q p with he | he
      · subst q
        rw [hNew p rfl]
        exact ⟨hN, hM, hNested, hMargin, fun r hr => hAvoid (Sum.inl r) (Finset.inl_mem_disjSum.mpr hr)⟩
      · rw [hKeep q he]
        exact hOld q ((Finset.mem_insert.mp hq).resolve_left he)
    · intro q hq r hr hne
      change ((source q).translate (shift q)).SeparatedBy ((source r).translate (shift r)) (gap : ℤ)
      rcases eq_or_ne q p with hq' | hq'
      · subst q
        rw [hNew p rfl, hKeep r (Ne.symm hne)]
        exact hAvoid (Sum.inr r) (Finset.inr_mem_disjSum.mpr ((Finset.mem_insert.mp hr).resolve_left (Ne.symm hne)))
      · rcases eq_or_ne r p with hr' | hr'
        · subst r
          rw [hKeep q hq', hNew p rfl]
          obtain ⟨j, hj⟩ := hAvoid (Sum.inr q) (Finset.inr_mem_disjSum.mpr ((Finset.mem_insert.mp hq).resolve_left hq'))
          exact ⟨j, hj.symm⟩
        · rw [hKeep q hq', hKeep r hr']
          exact hOldPair ((Finset.mem_insert.mp hq).resolve_left hq') ((Finset.mem_insert.mp hr).resolve_left hr') hne

end ContinuousRectangleTilings
