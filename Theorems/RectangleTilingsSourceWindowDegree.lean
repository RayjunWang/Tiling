import Theorems.RectangleTilingsSourceWindowPalette
import Mathlib.Data.Int.Interval

/-! A uniform source-window palette when a primitive normal side is short. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

/-- Positive integer normal widths suffice for a degree bound depending
only on the requested clearance. The transverse protected baselines
still witness a shared line through each possible conflict. -/
theorem sourceWindowNear_degree_le_clearance {d : ℕ} {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (B : ι → HalfOpenLatticeBox d) (normal : ι → Fin d) (baseline : ι → Site d)
    (G R : ℤ) (hR : 0 ≤ R)
    (hDisjoint : (I : Set ι).PairwiseDisjoint (fun p => (B p).cells))
    (hWidth : ∀ p ∈ I, (B p).lower (normal p) < (B p).upper (normal p))
    (hBaseline : ∀ p ∈ I, ∀ k ≠ normal p,
      (B p).lower k + R ≤ baseline p k ∧ baseline p k + R < (B p).upper k)
    (p : ι) (hp : p ∈ I) :
    (I.filter (fun q => q ≠ p ∧ sourceWindowNear G R B normal baseline p q)).card ≤ 2 * G.toNat := by
  classical
  let i := normal p
  let N := I.filter (fun q => q ≠ p ∧ sourceWindowNear G R B normal baseline p q)
  have hN (q : ι) (hq : q ∈ N) : q ∈ I ∧ q ≠ p ∧ sourceWindowNear G R B normal baseline p q :=
    Finset.mem_filter.mp hq
  have hPos (q : ι) (hq : q ∈ N) : (B q).lower i < (B q).upper i := by
    dsimp only [i]
    rw [(hN q hq).2.2.1]
    exact hWidth q (hN q hq).1
  have hP (k : Fin d) (hk : k ≠ i) : (B p).lower k ≤ baseline p k ∧ baseline p k < (B p).upper k := by
    have h := hBaseline p hp k hk
    omega
  have hTrans (q : ι) (hq : q ∈ N) (k : Fin d) (hk : k ≠ i) :
      (B q).lower k ≤ baseline p k ∧ baseline p k < (B q).upper k := by
    obtain ⟨hqI, _, he, _, hNear⟩ := hN q hq
    have hk' : k ≠ normal q := he ▸ hk
    have hBase := hBaseline q hqI k hk'
    have hClose := abs_le.mp (hNear k hk)
    omega
  have hSide (q : ι) (hq : q ∈ N) : (B q).upper i ≤ (B p).lower i ∨ (B p).upper i ≤ (B q).lower i :=
    disjoint_boxes_interval_clear_of_shared_transverse i (baseline p) (hTrans q hq) hP (hPos q hq)
      (hWidth p hp) (hDisjoint (hN q hq).1 hp (hN q hq).2.1)
  let code (q : ι) : Bool × ℤ :=
    if (B q).upper i ≤ (B p).lower i then (false, (B p).lower i - (B q).upper i)
      else (true, (B q).lower i - (B p).upper i)
  let space := (Finset.univ : Finset Bool).product (Finset.Ico (0 : ℤ) G)
  have hMap : Set.MapsTo code (N : Set ι) (space : Set (Bool × ℤ)) := by
    intro q hq
    have hNear := (hN q hq).2.2.2.1
    change ¬ ((B p).upper i + G ≤ (B q).lower i ∨ (B q).upper i + G ≤ (B p).lower i) at hNear
    change code q ∈ (Finset.univ : Finset Bool).product (Finset.Ico (0 : ℤ) G)
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_Ico]
    by_cases hqL : (B q).upper i ≤ (B p).lower i
    · simp only [code, if_pos hqL]
      omega
    · have hqR := (hSide q hq).resolve_left hqL
      simp only [code, if_neg hqL]
      omega
  have hInj : Set.InjOn code (N : Set ι) := by
    intro q hq t ht he
    by_contra hn
    have hs := disjoint_boxes_interval_clear_of_shared_transverse i (baseline p)
      (hTrans q hq) (hTrans t ht) (hPos q hq) (hPos t ht)
      (hDisjoint (hN q hq).1 (hN t ht).1 hn)
    have hpq := hPos q hq
    have hpt := hPos t ht
    by_cases hqL : (B q).upper i ≤ (B p).lower i <;> by_cases htL : (B t).upper i ≤ (B p).lower i
    · have h := congrArg Prod.snd he
      simp only [code, if_pos hqL, if_pos htL] at h
      rcases hs with hs | hs <;> omega
    · have h := congrArg Prod.fst he
      simp [code, hqL, htL] at h
    · have h := congrArg Prod.fst he
      simp [code, hqL, htL] at h
    · have h := congrArg Prod.snd he
      simp only [code, if_neg hqL, if_neg htL] at h
      rcases hs with hs | hs <;> omega
  have countSpace : space.card = 2 * G.toNat := by
    simp [space, Int.card_Ico]
  exact (Finset.card_le_card_of_injOn code hMap hInj).trans_eq countSpace

end ContinuousRectangleTilings

