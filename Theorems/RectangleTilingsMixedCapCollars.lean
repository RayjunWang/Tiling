import Theorems.RectangleTilingsBoundedCapCollar
import Theorems.RectangleTilingsRunCapCollarFamily
import Theorems.RectangleTilingsCapDirectShell
import Theorems.RectangleTilingsCapCollarNormalWidth

/-! A simultaneous physical cap inventory with bounded columns and
literal long run wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000

noncomputable section

namespace ContinuousRectangleTilings

open StationaryColumnCollar

structure MixedCapCollars {ι : Type} (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (B : HalfOpenLatticeBox 3) (I : Finset ι) (F : ι → HalfOpenLatticeBox 3)
    (start : ℤ) (height pad coarse : ℕ) (radius space : ℤ) where
  outer : ι → HalfOpenLatticeBox 3
  inner : ∀ p ∈ I, (F p).IsNestedIn (outer p)
  nested : ∀ p ∈ I, (outer p).IsNestedIn B
  fat : ∀ p ∈ I, ∀ j, ((max pad coarse : ℕ) : ℤ) ≤ (outer p).upper j - (outer p).lower j
  nonspanning : ∀ p ∈ I, ProjectedRodExterior.NonspanningTwo B (outer p)
  wall_lower : ∀ p ∈ I, ∀ j, (outer p).lower j = B.lower j ∨ 4 * (coarse : ℤ) ≤ (outer p).lower j - B.lower j
  wall_upper : ∀ p ∈ I, ∀ j, (outer p).upper j = B.upper j ∨ 4 * (coarse : ℤ) ≤ B.upper j - (outer p).upper j
  separated : (I : Set ι).Pairwise fun p q => (outer p).SeparatedBy (outer q) (6 * (coarse : ℤ) + 1)
  collars : ∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (outer p.val) (F p.val)
  port_wall : ∀ (q : ↥I) (p : Fin (collars q).count), let j := (collars q).normal p
    ((collars q).box p).lower j ≥ B.lower j + (pad : ℤ) ∧ ((collars q).box p).upper j + (pad : ℤ) ≤ B.upper j
  port_width : ∀ (q : ↥I) (p : Fin (collars q).count), let j := (collars q).normal p
    (pad : ℤ) ≤ ((collars q).box p).upper j - ((collars q).box p).lower j
  outside : ∀ p ∈ I, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn B → (∀ j, Q.lower j < Q.upper j) →
    Q.SeparatedBy (outer p) 0 → Q.SeparatedBy (F p) space

/-- Each enlarged physical enclosure moves its raw faces by at most the given amount. -/
def MixedCapCollars.GrowsWithin {ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {B : HalfOpenLatticeBox 3} {I : Finset ι} {F : ι → HalfOpenLatticeBox 3}
    {start : ℤ} {height pad coarse : ℕ} {radius space : ℤ}
    (C : MixedCapCollars P M movie B I F start height pad coarse radius space) (reach : ℤ) : Prop :=
  ∀ p ∈ I, ∀ j, (F p).lower j - (C.outer p).lower j ≤ reach ∧
    (C.outer p).upper j - (F p).upper j ≤ reach

theorem TwoAxisCondition.exists_mixedCapCollars_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (radius : ℤ) (hRadius : 0 ≤ radius) (pad : ℕ) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ {ι κ : Type} (I : Finset ι) (J : Finset κ) (B : HalfOpenLatticeBox 3)
        (F : ι → HalfOpenLatticeBox 3) (R : κ → HalfOpenLatticeBox 3) (normal : κ → Fin 3)
        (start : ℤ) (height W coarse bound : ℕ) (space : ℤ),
      minimum ≤ height → max minimum (max pad coarse) ≤ W → (M : ℕ) ∣ W → 0 ≤ space →
      space + 2 * radius + (M : ℤ) < (W : ℤ) →
      (∀ j, ((bound + 2 * (W + 4 * coarse) + 1 : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p ∈ I, (F p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (F p).upper j - (F p).lower j ∧
        (F p).upper j - (F p).lower j ≤ (bound : ℤ)) →
      (∀ p ∈ I, ∀ j,
        ((F p).lower j = B.lower j ∨ ((W + max (4 * coarse) pad : ℕ) : ℤ) ≤ (F p).lower j - B.lower j) ∧
        ((F p).upper j = B.upper j ∨ ((W + max (4 * coarse) pad : ℕ) : ℤ) ≤ B.upper j - (F p).upper j)) →
      (∀ p ∈ J, (R p).IsNestedIn B) →
      (∀ p ∈ J, ∀ j, (minimum : ℤ) ≤ (R p).upper j - (R p).lower j) →
      (∀ p ∈ J, ∀ j ≠ normal p, (R p).upper j - (R p).lower j ≤ (bound : ℤ)) →
      (∀ p ∈ J, ∀ j, (M : ℤ) ∣ (R p).upper j - (R p).lower j) →
      (∀ p ∈ J, ∀ j, let need : ℤ := ((if j = normal p then minimum else W + 4 * coarse : ℕ) : ℤ)
        ((R p).lower j = B.lower j ∨ need ≤ (R p).lower j - B.lower j) ∧
        ((R p).upper j = B.upper j ∨ need ≤ B.upper j - (R p).upper j)) →
      let raw := Sum.elim F R
      ((I.disjSum J : Set (ι ⊕ κ)).Pairwise fun p q => (raw p).SeparatedBy (raw q)
        (((6 * coarse + 1) + 2 * (W + 4 * coarse) : ℕ) : ℤ)) →
      ∃ C : MixedCapCollars P M movie B (I.disjSum J) raw start height pad coarse radius space,
        C.GrowsWithin ((W + 4 * coarse : ℕ) : ℤ) ∧
          ∀ p (hp : p ∈ J), (C.collars ⟨.inr p, Finset.inr_mem_disjSum.mpr hp⟩).count = 0 := by
  classical
  obtain ⟨mF, hMF, bounded⟩ := hP.exists_boundedCapCollar_four M hM radius hRadius pad
  obtain ⟨mR, runs⟩ := hP.exists_separated_runCapCollars_four M hM movie
  let minimum := max mF mR
  have hFMin : mF ≤ minimum := le_max_left _ _
  have hRMin : mR ≤ minimum := le_max_right _ _
  refine ⟨minimum, hMF.trans_le hFMin, ?_⟩
  intro ι κ I J B F R normal start height W coarse bound space hHeight hW hPer hSpace hWide hB
    hF hFW hFFace hR hRW hRShort hRPer hRFace raw hSeparated
  have hminW : minimum ≤ W := (le_max_left _ _).trans hW
  have hPadW : max pad coarse ≤ W := (le_max_right _ _).trans hW
  have hWall (p : κ) (hp : p ∈ J) (j : Fin 3) :
      let need : ℤ := ((if j = normal p then mR else W + 4 * coarse : ℕ) : ℤ)
      ((R p).lower j = B.lower j ∨ need ≤ (R p).lower j - B.lower j) ∧
      ((R p).upper j = B.upper j ∨ need ≤ B.upper j - (R p).upper j) := by
    have h := hRFace p hp j
    by_cases hj : j = normal p
    · simp only [hj, if_true] at h ⊢
      have hh := Int.ofNat_le.mpr hRMin
      exact ⟨h.1.imp_right (hh.trans), h.2.imp_right (hh.trans)⟩
    · simpa only [hj, if_false] using h
  have hRunSep : (J : Set κ).Pairwise fun r q => (R r).SeparatedBy (R q)
      ((1 + 2 * (W + 4 * coarse) : ℕ) : ℤ) := by
    intro r hr q hq hn
    exact (hSeparated (Finset.inr_mem_disjSum.mpr hr) (Finset.inr_mem_disjSum.mpr hq)
      (fun h => hn (Sum.inr_injective h))).lower_gap (by push_cast; omega)
  obtain ⟨S, hSN, hSF, hSP, hSWall, hSGrow, hSNonspan, _, hSProtect, hSFill, _⟩ :=
    runs J B R normal W (4 * coarse) bound (hRMin.trans hminW) hPer hB hR
      (fun p hp j => (Int.ofNat_le.mpr hRMin).trans (hRW p hp j)) hRShort hRPer hWall hRunSep
  let E₀ (p : ι) := ambientColumnCollar B (F p) W
  have boundedData (p : ↥I) := bounded B (F p) movie start height W (4 * coarse) space (hF p p.property)
    (fun j => (Int.ofNat_le.mpr hFMin).trans (hFW p p.property j).1)
    (fun j => by have hi := (hFW p p.property j).2; have hA := hB j; omega)
    (hFFace p p.property) hPer (hFMin.trans hminW) (hFMin.trans hHeight) hSpace hWide
  have localPorts (p : ↥I) := (boundedData p).2.2.2.2.2.2
  choose c hC using localPorts
  let E := Sum.elim E₀ S
  have growth (p : ι ⊕ κ) (hp : p ∈ I.disjSum J) (j : Fin 3) :
      (raw p).lower j - (E p).lower j ≤ ((W + 4 * coarse : ℕ) : ℤ) ∧
      (E p).upper j - (raw p).upper j ≤ ((W + 4 * coarse : ℕ) : ℤ) := by
    cases p with
    | inl p =>
        have h := (boundedData ⟨p, Finset.inl_mem_disjSum.mp hp⟩).2.2.2.1 j
        have hw : (W : ℤ) ≤ ((W + 4 * coarse : ℕ) : ℤ) := by push_cast; omega
        exact ⟨h.1.trans hw, h.2.trans hw⟩
    | inr p => exact hSGrow p (Finset.inr_mem_disjSum.mp hp) j
  have width (p : ι ⊕ κ) (hp : p ∈ I.disjSum J) (j : Fin 3) :
      (W : ℤ) ≤ (E p).upper j - (E p).lower j := by
    cases p with
    | inl p => exact (boundedData ⟨p, Finset.inl_mem_disjSum.mp hp⟩).2.2.1 j
    | inr p => exact hSF p (Finset.inr_mem_disjSum.mp hp) j
  have nest (p : ι ⊕ κ) (hp : p ∈ I.disjSum J) : (E p).IsNestedIn B := by
    cases p with
    | inl p => exact (boundedData ⟨p, Finset.inl_mem_disjSum.mp hp⟩).2.1
    | inr p => exact (hSN p (Finset.inr_mem_disjSum.mp hp)).2
  have wall (p : ι ⊕ κ) (hp : p ∈ I.disjSum J) (j : Fin 3) :
      ((E p).lower j = B.lower j ∨ 4 * (coarse : ℤ) ≤ (E p).lower j - B.lower j) ∧
      ((E p).upper j = B.upper j ∨ 4 * (coarse : ℤ) ≤ B.upper j - (E p).upper j) := by
    have h :
        ((E p).lower j = B.lower j ∨ ((4 * coarse : ℕ) : ℤ) ≤ (E p).lower j - B.lower j) ∧
        ((E p).upper j = B.upper j ∨ ((4 * coarse : ℕ) : ℤ) ≤ B.upper j - (E p).upper j) := by
      cases p with
      | inl p => exact (boundedData ⟨p, Finset.inl_mem_disjSum.mp hp⟩).2.2.2.2.1 j
      | inr p => exact hSWall p (Finset.inr_mem_disjSum.mp hp) j
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  let collars (q : ↥(I.disjSum J)) :
      CapCollarPrimitives P M movie start height radius space (E q.val) (raw q.val) := by
    obtain ⟨p, hp⟩ := q
    cases p with
    | inl p => exact c ⟨p, Finset.inl_mem_disjSum.mp hp⟩
    | inr p =>
        have hmem := Finset.inr_mem_disjSum.mp hp
        let a := (normal p).succAbove (0 : Fin 2)
        exact CapCollarPrimitives.of_periodicShell (S p) (R p) (hSN p hmem).1
          ⟨a, hRPer p hmem a⟩ ⟨a, hSP p hmem a (Fin.succAbove_ne _ _)⟩
          (hSFill p hmem start height (hRMin.trans hHeight))
  refine ⟨{
    outer := E
    inner := ?_
    nested := nest
    fat := fun p hp j => (Int.ofNat_le.mpr hPadW).trans (width p hp j)
    nonspanning := ?_
    wall_lower := fun p hp j => (wall p hp j).1
    wall_upper := fun p hp j => (wall p hp j).2
    separated := ?_
    collars := collars
    port_wall := ?_
    port_width := ?_
    outside := ?_ }, growth, fun _ _ => rfl⟩
  · intro p hp
    cases p with
    | inl p => exact (boundedData ⟨p, Finset.inl_mem_disjSum.mp hp⟩).1
    | inr p => exact (hSN p (Finset.inr_mem_disjSum.mp hp)).1
  · intro p hp
    cases p with
    | inl p =>
        apply runCapEnclosure_nonspanning_two B (F p) (E (.inl p)) 0 bound (W + 4 * coarse)
          (nest _ hp) (fun j _ => (hFW p (Finset.inl_mem_disjSum.mp hp) j).2) (growth _ hp)
        intro j
        have h := hB j
        push_cast at h ⊢
        omega
    | inr p => exact hSNonspan p (Finset.inr_mem_disjSum.mp hp)
  · intro p hp q hq hne
    apply HalfOpenLatticeBox.SeparatedBy.expanded_both (left := ((W + 4 * coarse : ℕ) : ℤ))
      (right := ((W + 4 * coarse : ℕ) : ℤ)) ?_ (growth p hp) (growth q hq)
    have h := hSeparated hp hq hne
    push_cast at h ⊢
    convert h using 1
    ring
  · intro q p
    obtain ⟨r, hr⟩ := q
    cases r with
    | inl r => exact hC ⟨r, Finset.inl_mem_disjSum.mp hr⟩ p
    | inr r =>
        exact Fin.elim0 p
  · intro q p
    obtain ⟨r, hr⟩ := q
    cases r with
    | inl r =>
        let T := c ⟨r, Finset.inl_mem_disjSum.mp hr⟩
        change (pad : ℤ) ≤ (T.box p).upper (T.normal p) - (T.box p).lower (T.normal p)
        rw [T.normal_width_of_ambientColumnCollar p]
        exact Int.ofNat_le.mpr ((le_max_left pad coarse).trans hPadW)
    | inr r => exact Fin.elim0 p
  · intro p hp Q hQ hP hSep
    cases p with
    | inl p => exact (boundedData ⟨p, Finset.inl_mem_disjSum.mp hp⟩).2.2.2.2.2.1 Q hQ hP hSep
    | inr p =>
        have h := hSProtect p (Finset.inr_mem_disjSum.mp hp) Q hQ hP hSep
        have hm : (0 : ℤ) ≤ (M : ℤ) := by positivity
        exact h.lower_gap (by omega)

end ContinuousRectangleTilings

