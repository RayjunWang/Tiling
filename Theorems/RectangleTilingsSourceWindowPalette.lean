import Theorems.RectangleTilingsLocallyFiniteCover

/-!
# Three protected source windows

Fat disjoint primitives permit at most one close neighbor on either side
of their normal interval once their protected transverse points are close.
A finite greedy choice then needs only three candidate windows.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {d : ℕ} {ι : Type*}

/-- Endpoint clearance of the two half-open intervals on coordinate `i`. -/
def sourceIntervalClear (G : ℤ) (A B : HalfOpenLatticeBox d) (i : Fin d) : Prop :=
  A.upper i + G ≤ B.lower i ∨ B.upper i + G ≤ A.lower i

/-- Separation of the bounding boxes in at least one coordinate. -/
def sourceWindowsClear (G : ℤ) (A B : HalfOpenLatticeBox d) : Prop :=
  ∃ i, sourceIntervalClear G A B i

theorem sourceWindowsClear_comm (G : ℤ) (A B : HalfOpenLatticeBox d) :
    sourceWindowsClear G A B ↔ sourceWindowsClear G B A := by
  simp only [sourceWindowsClear, sourceIntervalClear, or_comm]

/-- The potential conflict relation between same-normal primitives. -/
def sourceWindowNear (G R : ℤ) (B : ι → HalfOpenLatticeBox d) (normal : ι → Fin d)
    (baseline : ι → Site d) (p q : ι) : Prop :=
  normal p = normal q ∧ ¬ sourceIntervalClear G (B p) (B q) (normal p) ∧
    ∀ k ≠ normal p, |baseline p k - baseline q k| ≤ R

instance (G R : ℤ) (B : ι → HalfOpenLatticeBox d) (normal : ι → Fin d)
    (baseline : ι → Site d) : DecidableRel (sourceWindowNear G R B normal baseline) := by
  intro p q
  unfold sourceWindowNear sourceIntervalClear
  infer_instance

theorem disjoint_boxes_interval_clear_of_shared_transverse {A B : HalfOpenLatticeBox d}
    (i : Fin d) (x : Site d)
    (hA : ∀ k ≠ i, A.lower k ≤ x k ∧ x k < A.upper k)
    (hB : ∀ k ≠ i, B.lower k ≤ x k ∧ x k < B.upper k)
    (hpA : A.lower i < A.upper i) (hpB : B.lower i < B.upper i)
    (hdisj : Disjoint A.cells B.cells) :
    A.upper i ≤ B.lower i ∨ B.upper i ≤ A.lower i := by
  classical
  by_contra! h
  let y := Function.update x i (max (A.lower i) (B.lower i))
  have hyA : y ∈ A.cells := by
    intro k
    by_cases hk : k = i
    · subst k
      rw [show y i = _ from Function.update_self i _ x]
      exact ⟨le_max_left _ _, max_lt hpA h.1⟩
    · have he : y k = x k := Function.update_of_ne hk _ _
      exact he ▸ hA k hk
  have hyB : y ∈ B.cells := by
    intro k
    by_cases hk : k = i
    · subst k
      rw [show y i = _ from Function.update_self i _ x]
      exact ⟨le_max_right _ _, max_lt h.2 hpB⟩
    · have he : y k = x k := Function.update_of_ne hk _ _
      exact he ▸ hB k hk
  exact Set.disjoint_left.mp hdisj hyA hyB

/-- A fixed family of disjoint fat primitives has at most two potential
same-normal conflicts per member. The protected baselines may be anywhere
in the primitive, including in a prescribed collar extension. -/
theorem sourceWindowNear_degree_le_two [DecidableEq ι]
    (vertices : Finset ι) (B : ι → HalfOpenLatticeBox d) (normal : ι → Fin d)
    (baseline : ι → Site d) (G R L : ℤ) (hG : 0 ≤ G) (hR : 0 ≤ R) (hL : 2 * G < L)
    (hdisj : (vertices : Set ι).PairwiseDisjoint (fun p => (B p).cells))
    (hfat : ∀ p ∈ vertices, ∀ k, L ≤ (B p).upper k - (B p).lower k)
    (hbaseline : ∀ p ∈ vertices, ∀ k ≠ normal p,
      (B p).lower k + R ≤ baseline p k ∧ baseline p k + R < (B p).upper k)
    (p : ι) (hp : p ∈ vertices) :
    (vertices.filter (fun q => q ≠ p ∧ sourceWindowNear G R B normal baseline p q)).card ≤ 2 := by
  classical
  let i := normal p
  let N := vertices.filter (fun q => q ≠ p ∧ sourceWindowNear G R B normal baseline p q)
  have hN (q : ι) (hq : q ∈ N) : q ∈ vertices ∧ q ≠ p ∧ sourceWindowNear G R B normal baseline p q :=
    Finset.mem_filter.mp hq
  have hwidth (q : ι) (hq : q ∈ vertices) : (B q).lower i < (B q).upper i := by
    have h := hfat q hq i
    omega
  have hP (k : Fin d) (hk : k ≠ i) : (B p).lower k ≤ baseline p k ∧
      baseline p k < (B p).upper k := by
    have h := hbaseline p hp k hk
    constructor <;> omega
  have hTrans (q : ι) (hq : q ∈ N) (k : Fin d) (hk : k ≠ i) :
      (B q).lower k ≤ baseline p k ∧ baseline p k < (B q).upper k := by
    obtain ⟨hqv, _, hnormal, _, hclose⟩ := hN q hq
    have hk' : k ≠ normal q := hnormal ▸ hk
    have hr := hbaseline q hqv k hk'
    have hh := abs_le.mp (hclose k hk)
    constructor <;> omega
  have hside (q : ι) (hq : q ∈ N) :
      (B q).upper i ≤ (B p).lower i ∨ (B p).upper i ≤ (B q).lower i := by
    obtain ⟨hqv, hqp, _⟩ := hN q hq
    exact disjoint_boxes_interval_clear_of_shared_transverse i (baseline p)
      (hTrans q hq) hP (hwidth q hqv) (hwidth p hp) (hdisj hqv hp hqp)
  let below (q : ι) : Bool := decide ((B q).upper i ≤ (B p).lower i)
  have hinj : (N : Set ι).InjOn below := by
    intro q hq t ht he
    by_contra hqt
    have hsep := disjoint_boxes_interval_clear_of_shared_transverse i (baseline p)
      (hTrans q hq) (hTrans t ht) (hwidth q (hN q hq).1) (hwidth t (hN t ht).1)
      (hdisj (hN q hq).1 (hN t ht).1 hqt)
    have hnq := (hN q hq).2.2.2.1
    have hnt := (hN t ht).2.2.2.1
    have hwq := hfat q (hN q hq).1 i
    have hwt := hfat t (hN t ht).1 i
    change ¬ ((B p).upper i + G ≤ (B q).lower i ∨ (B q).upper i + G ≤ (B p).lower i) at hnq
    change ¬ ((B p).upper i + G ≤ (B t).lower i ∨ (B t).upper i + G ≤ (B p).lower i) at hnt
    change decide ((B q).upper i ≤ (B p).lower i) =
      decide ((B t).upper i ≤ (B p).lower i) at he
    by_cases hqBelow : (B q).upper i ≤ (B p).lower i
    · have htBelow : (B t).upper i ≤ (B p).lower i := by simpa [hqBelow] using he
      rcases hsep with hs | hs <;> omega
    · have htBelow : ¬ (B t).upper i ≤ (B p).lower i := by simpa [hqBelow] using he.symm
      have hqAbove := (hside q hq).resolve_left hqBelow
      have htAbove := (hside t ht).resolve_left htBelow
      rcases hsep with hs | hs <;> omega
  have hc := Finset.card_le_card_of_injOn below
    (t := (Finset.univ : Finset Bool)) (fun _ _ => Finset.mem_univ _) hinj
  simpa [N] using hc

/-- If each predecessor can forbid at most one slot and there are at most
two possible predecessors, finite greedy selection avoids all conflicts. -/
theorem exists_sourceWindowChoiceOfDegree [DecidableEq ι] (degree : ℕ) (vertices : Finset ι)
    (near : ι → ι → Prop) [DecidableRel near] (conflict : ι → ι → Fin (degree + 1) → Fin (degree + 1) → Prop)
    (hdegree : ∀ p ∈ vertices, (vertices.filter (fun q => q ≠ p ∧ near p q)).card ≤ degree)
    (hnear : ∀ p ∈ vertices, ∀ q ∈ vertices, p ≠ q → ∀ a b, conflict p q a b → near p q)
    (hsymm : ∀ p q a b, conflict p q a b → conflict q p b a)
    (hone : ∀ p ∈ vertices, ∀ q ∈ vertices, p ≠ q → ∀ a b c,
      conflict p q a c → conflict p q b c → a = b) :
    ∃ choice : ι → Fin (degree + 1), ∀ p ∈ vertices, ∀ q ∈ vertices, p ≠ q →
      ¬ conflict p q (choice p) (choice q) := by
  classical
  have prove (s : Finset ι) (hsub : s ⊆ vertices) :
      ∃ choice : ι → Fin (degree + 1), ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
        ¬ conflict p q (choice p) (choice q) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert p s hp ih =>
      have hp' := hsub (Finset.mem_insert_self p s)
      have hss : s ⊆ vertices := fun _ h => hsub (Finset.mem_insert_of_mem h)
      obtain ⟨old, hold⟩ := ih hss
      have hslot : ∃ k : Fin (degree + 1), ∀ q ∈ s, ¬ conflict p q k (old q) := by
        by_contra! h
        choose q hq hbad using h
        have hmap : Set.MapsTo q (Finset.univ : Finset (Fin (degree + 1))) ↑(vertices.filter (fun t =>
            t ≠ p ∧ near p t)) := by
          intro k _
          have hne : p ≠ q k := fun he => hp (he.symm ▸ hq k)
          exact Finset.mem_filter.mpr ⟨hss (hq k), hne.symm, hnear p hp' (q k) (hss (hq k))
            hne k (old (q k)) (hbad k)⟩
        have hqi : Function.Injective q := by
          intro k l he
          have hne : p ≠ q k := fun h => hp (h.symm ▸ hq k)
          exact hone p hp' (q k) (hss (hq k)) hne k l (old (q k)) (hbad k)
            (by simpa only [he] using hbad l)
        have hc := (Finset.card_le_card_of_injOn q hmap hqi.injOn).trans (hdegree p hp')
        simp at hc
      obtain ⟨k, hk⟩ := hslot
      refine ⟨Function.update old p k, ?_⟩
      intro u hu v hv huv hbad
      rcases Finset.mem_insert.mp hu with hup | huS
      · subst u
        rcases Finset.mem_insert.mp hv with hvp | hvS
        · exact huv hvp.symm
        · apply hk v hvS
          simpa [huv.symm] using hbad
      · rcases Finset.mem_insert.mp hv with hvp | hvS
        · subst v
          apply hk u huS
          exact hsymm _ _ _ _ (by simpa [huv] using hbad)
        · have hup : u ≠ p := fun h => hp (h ▸ huS)
          have hvp : v ≠ p := fun h => hp (h ▸ hvS)
          exact hold u huS v hvS huv (by simpa [hup, hvp] using hbad)
  exact prove vertices (fun _ h => h)

theorem exists_sourceWindowChoice [DecidableEq ι] (vertices : Finset ι)
    (near : ι → ι → Prop) [DecidableRel near] (conflict : ι → ι → Fin 3 → Fin 3 → Prop)
    (hdegree : ∀ p ∈ vertices, (vertices.filter (fun q => q ≠ p ∧ near p q)).card ≤ 2)
    (hnear : ∀ p ∈ vertices, ∀ q ∈ vertices, p ≠ q → ∀ a b, conflict p q a b → near p q)
    (hsymm : ∀ p q a b, conflict p q a b → conflict q p b a)
    (hone : ∀ p ∈ vertices, ∀ q ∈ vertices, p ≠ q → ∀ a b c,
      conflict p q a c → conflict p q b c → a = b) :
    ∃ choice : ι → Fin 3, ∀ p ∈ vertices, ∀ q ∈ vertices, p ≠ q →
      ¬ conflict p q (choice p) (choice q) :=
  exists_sourceWindowChoiceOfDegree 2 vertices near conflict hdegree hnear hsymm hone

/-- Candidate `c` shifts the entire residue-correct bundle by `c * step`
along one transverse coordinate. -/
def sourceWindowCandidate (W : HalfOpenLatticeBox d) (axis : Fin d) (step : ℤ)
    (c : Fin 3) : HalfOpenLatticeBox d :=
  W.translate (Pi.single axis ((c.val : ℤ) * step))

/-- The window stays inside the primitive, with a protected margin along
each transverse coordinate. -/
def sourceWindowProtected (G : ℤ) (i : Fin d) (B W : HalfOpenLatticeBox d) : Prop :=
  ∀ k, B.lower k + (if k = i then 0 else G) ≤ W.lower k ∧
    W.upper k + (if k = i then 0 else G) ≤ B.upper k

private theorem sourceWindow_offset_bounds {step : ℤ} (hstep : 0 ≤ step)
    (axis k : Fin d) (c : Fin 3) :
    let a := (Pi.single axis ((c.val : ℤ) * step) : Site d) k
    0 ≤ a ∧ a ≤ 2 * step := by
  have hc : (c.val : ℤ) ≤ 2 := by have h := c.isLt; omega
  by_cases hk : k = axis
  · subst k
    simpa [Pi.single_apply] using
      ⟨mul_nonneg (Int.natCast_nonneg c.val) hstep, mul_le_mul_of_nonneg_right hc hstep⟩
  · simp [hk, mul_nonneg (by norm_num : (0 : ℤ) ≤ 2) hstep]

theorem sourceWindowCandidate_normal_eq (W : HalfOpenLatticeBox d)
    (axis normal : Fin d) (hne : axis ≠ normal) (step : ℤ) (c : Fin 3) :
    (sourceWindowCandidate W axis step c).lower normal = W.lower normal ∧
    (sourceWindowCandidate W axis step c).upper normal = W.upper normal := by
  simp [sourceWindowCandidate, HalfOpenLatticeBox.translate, hne.symm]

/-- A period-divisible step preserves the residue of both box endpoints
in every coordinate. -/
theorem sourceWindowCandidate_endpoint_modEq (W : HalfOpenLatticeBox d) (axis : Fin d)
    (step M : ℤ) (hstep : M ∣ step) (c : Fin 3) (k : Fin d) :
    Int.ModEq M ((sourceWindowCandidate W axis step c).lower k) (W.lower k) ∧
      Int.ModEq M ((sourceWindowCandidate W axis step c).upper k) (W.upper k) := by
  let v : Site d := Pi.single axis ((c.val : ℤ) * step)
  have hv : M ∣ v k := by
    by_cases hk : k = axis
    · subst k
      simp only [v, Pi.single_eq_same]
      exact dvd_mul_of_dvd_right hstep _
    · simp [v, hk]
  have hm := Int.modEq_zero_iff_dvd.mpr hv
  change Int.ModEq M (v k + W.lower k) (W.lower k) ∧
    Int.ModEq M (v k + W.upper k) (W.upper k)
  exact ⟨by simpa using hm.add (Int.ModEq.refl (W.lower k)),
    by simpa using hm.add (Int.ModEq.refl (W.upper k))⟩

theorem sourceWindowProtected.cells_subset {G : ℤ} {i : Fin d} {B W : HalfOpenLatticeBox d}
    (h : sourceWindowProtected G i B W) (hG : 0 ≤ G) : W.cells ⊆ B.cells := by
  intro x hx k
  have ho : 0 ≤ (if k = i then (0 : ℤ) else G) := by split <;> omega
  obtain ⟨hl, hu⟩ := h k
  obtain ⟨hxl, hxu⟩ := hx k
  exact ⟨by omega, by omega⟩

private theorem disjoint_primitive_boxes_have_separating_axis
    {A B : HalfOpenLatticeBox d} (hA : ∀ i, A.lower i < A.upper i)
    (hB : ∀ i, B.lower i < B.upper i) (hdisj : Disjoint A.cells B.cells) :
    ∃ i, A.upper i ≤ B.lower i ∨ B.upper i ≤ A.lower i := by
  by_contra! h
  let y : Site d := fun i => max (A.lower i) (B.lower i)
  have hyA : y ∈ A.cells := fun i => ⟨le_max_left _ _, max_lt (hA i) (h i).1⟩
  have hyB : y ∈ B.cells := fun i => ⟨le_max_right _ _, max_lt (h i).2 (hB i)⟩
  exact Set.disjoint_left.mp hdisj hyA hyB

theorem sourceWindowProtected_clear_of_distinct_normal
    {A B V W : HalfOpenLatticeBox d} {i j : Fin d} {G : ℤ} (hG : 0 ≤ G) (hij : i ≠ j)
    (hA : ∀ k, A.lower k < A.upper k) (hB : ∀ k, B.lower k < B.upper k)
    (hdisj : Disjoint A.cells B.cells)
    (hV : sourceWindowProtected G i A V) (hW : sourceWindowProtected G j B W) :
    sourceWindowsClear G V W := by
  obtain ⟨k, hk⟩ := disjoint_primitive_boxes_have_separating_axis hA hB hdisj
  have hV' := hV k
  have hW' := hW k
  have hmargin : G ≤ (if k = i then 0 else G) + (if k = j then 0 else G) := by
    by_cases hki : k = i
    · have hkj : k ≠ j := fun he => hij (hki.symm.trans he)
      rw [if_pos hki, if_neg hkj, zero_add]
    · by_cases hkj : k = j
      · rw [if_neg hki, if_pos hkj, add_zero]
      · rw [if_neg hki, if_neg hkj]
        omega
  refine ⟨k, ?_⟩
  rcases hk with hk | hk
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Three translated windows suffice for any finite family of disjoint
fat primitives. Here `size` bounds a bundle's transverse diameter and
`slack` bounds the displacement of its residue-correct lower corner.
The protected baselines are arbitrary within the stated margin. -/
theorem exists_protected_sourceWindowPalette [DecidableEq ι]
    (vertices : Finset ι) (B W : ι → HalfOpenLatticeBox d)
    (normal axis : ι → Fin d) (baseline : ι → Site d)
    (G R L step size slack : ℤ)
    (hG : 0 ≤ G) (hsize : 0 ≤ size) (hslack : 0 ≤ slack)
    (hL : 2 * G < L) (hstep : 2 * (size + G + slack) < step)
    (hR : 2 * step + size + G + 2 * slack ≤ R)
    (hdisj : (vertices : Set ι).PairwiseDisjoint (fun p => (B p).cells))
    (hfat : ∀ p ∈ vertices, ∀ k, L ≤ (B p).upper k - (B p).lower k)
    (hbaseline : ∀ p ∈ vertices, ∀ k ≠ normal p,
      (B p).lower k + R ≤ baseline p k ∧ baseline p k + R < (B p).upper k)
    (haxis : ∀ p ∈ vertices, axis p ≠ normal p)
    (hnormal : ∀ p ∈ vertices,
      (B p).lower (normal p) ≤ (W p).lower (normal p) ∧
      (W p).upper (normal p) ≤ (B p).upper (normal p))
    (henvelope : ∀ p ∈ vertices, ∀ k ≠ normal p,
      baseline p k - slack ≤ (W p).lower k ∧
      (W p).upper k ≤ baseline p k + size + slack ∧
      (W p).upper k - (W p).lower k ≤ size) :
    ∃ choice : ι → Fin 3,
      (∀ p ∈ vertices, sourceWindowProtected G (normal p) (B p)
        (sourceWindowCandidate (W p) (axis p) step (choice p))) ∧
      (∀ p ∈ vertices, ∀ q ∈ vertices, p ≠ q → sourceWindowsClear G
        (sourceWindowCandidate (W p) (axis p) step (choice p))
        (sourceWindowCandidate (W q) (axis q) step (choice q))) := by
  classical
  let cand (p : ι) (c : Fin 3) := sourceWindowCandidate (W p) (axis p) step c
  let near := sourceWindowNear G R B normal baseline
  let conflict (p q : ι) (c e : Fin 3) := ¬ sourceWindowsClear G (cand p c) (cand q e)
  have hstep0 : 0 < step := by omega
  have hR0 : 0 ≤ R := by omega
  have hBpos (p : ι) (hp : p ∈ vertices) (k : Fin d) : (B p).lower k < (B p).upper k := by
    have h := hfat p hp k
    omega
  have henv (p : ι) (hp : p ∈ vertices) (c : Fin 3) (k : Fin d) (hk : k ≠ normal p) :
      baseline p k - slack ≤ (cand p c).lower k ∧
        (cand p c).upper k ≤ baseline p k + size + slack + 2 * step := by
    obtain ⟨hl, hu, _⟩ := henvelope p hp k hk
    obtain ⟨hd0, hd⟩ := sourceWindow_offset_bounds hstep0.le (axis p) k c
    change baseline p k - slack ≤ (Pi.single (axis p) ((c.val : ℤ) * step) : Site d) k + (W p).lower k ∧
      (Pi.single (axis p) ((c.val : ℤ) * step) : Site d) k + (W p).upper k ≤
        baseline p k + size + slack + 2 * step
    constructor <;> omega
  have hprotected (p : ι) (hp : p ∈ vertices) (c : Fin 3) :
      sourceWindowProtected G (normal p) (B p) (cand p c) := by
    intro k
    by_cases hk : k = normal p
    · subst k
      obtain ⟨hlo, hhi⟩ := sourceWindowCandidate_normal_eq (W p) (axis p) (normal p) (haxis p hp) step c
      change (B p).lower (normal p) + (if normal p = normal p then 0 else G) ≤
          (sourceWindowCandidate (W p) (axis p) step c).lower (normal p) ∧
        (sourceWindowCandidate (W p) (axis p) step c).upper (normal p) +
          (if normal p = normal p then 0 else G) ≤ (B p).upper (normal p)
      simpa [hlo, hhi] using hnormal p hp
    · rw [if_neg hk]
      obtain ⟨hl, hu⟩ := hbaseline p hp k hk
      obtain ⟨hl', hu'⟩ := henv p hp c k hk
      constructor <;> omega
  have hnear (p : ι) (hp : p ∈ vertices) (q : ι) (hq : q ∈ vertices) (hpq : p ≠ q)
      (c e : Fin 3) (hc : conflict p q c e) : near p q := by
    have hnorm : normal p = normal q := by
      by_contra hne
      exact hc (sourceWindowProtected_clear_of_distinct_normal hG hne
        (hBpos p hp) (hBpos q hq) (hdisj hp hq hpq) (hprotected p hp c) (hprotected q hq e))
    refine ⟨hnorm, ?_, ?_⟩
    · intro hnormalClear
      apply hc
      refine ⟨normal p, ?_⟩
      have hp' := hprotected p hp c (normal p)
      have hq' := hprotected q hq e (normal p)
      simp only [if_pos hnorm, add_zero] at hq'
      rcases hnormalClear with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · intro k hk
      have hk' : k ≠ normal q := hnorm ▸ hk
      obtain ⟨hlp, hup⟩ := henv p hp c k hk
      obtain ⟨hlq, huq⟩ := henv q hq e k hk'
      have hcl : ¬ sourceIntervalClear G (cand p c) (cand q e) k := fun h => hc ⟨k, h⟩
      unfold sourceIntervalClear at hcl
      rw [abs_le]
      constructor <;> omega
  have hone (p : ι) (hp : p ∈ vertices) (q : ι) (hq : q ∈ vertices) (hpq : p ≠ q)
      (c c' e : Fin 3) (hc : conflict p q c e) (hc' : conflict p q c' e) : c = c' := by
    have hnorm := (hnear p hp q hq hpq c e hc).1
    let k := axis p
    have hk : k ≠ normal p := haxis p hp
    have hk' : k ≠ normal q := hnorm ▸ hk
    have hpwidth := (henvelope p hp k hk).2.2
    have hqwidth : (cand q e).upper k - (cand q e).lower k ≤ size := by
      have h := (henvelope q hq k hk').2.2
      change (Pi.single (axis q) ((e.val : ℤ) * step) : Site d) k + (W q).upper k -
        ((Pi.single (axis q) ((e.val : ℤ) * step) : Site d) k + (W q).lower k) ≤ size
      omega
    have hlo (s : Fin 3) : (cand p s).lower k = (s.val : ℤ) * step + (W p).lower k := by
      simp [cand, sourceWindowCandidate, HalfOpenLatticeBox.translate, k]
    have hhi (s : Fin 3) : (cand p s).upper k = (s.val : ℤ) * step + (W p).upper k := by
      simp [cand, sourceWindowCandidate, HalfOpenLatticeBox.translate, k]
    have hcb : ¬ sourceIntervalClear G (cand p c) (cand q e) k := fun h => hc ⟨k, h⟩
    have hcb' : ¬ sourceIntervalClear G (cand p c') (cand q e) k := fun h => hc' ⟨k, h⟩
    have hlimit (s t : Fin 3) (hst : s.val < t.val)
        (hs : ¬ sourceIntervalClear G (cand p s) (cand q e) k)
        (ht : ¬ sourceIntervalClear G (cand p t) (cand q e) k) : False := by
      have hmul := mul_le_mul_of_nonneg_right (show (s.val : ℤ) + 1 ≤ t.val by omega) hstep0.le
      rw [add_mul, one_mul] at hmul
      unfold sourceIntervalClear at hs ht
      rw [hhi s, hlo s] at hs
      rw [hhi t, hlo t] at ht
      omega
    rcases lt_trichotomy c.val c'.val with hlt | he | hgt
    · exact (hlimit c c' hlt hcb hcb').elim
    · exact Fin.ext he
    · exact (hlimit c' c hgt hcb' hcb).elim
  have hsymmetric (p q : ι) (c e : Fin 3) (h : conflict p q c e) : conflict q p e c :=
    fun h' => h ((sourceWindowsClear_comm G _ _).mp h')
  obtain ⟨choice, hchoice⟩ := exists_sourceWindowChoice vertices near conflict
    (sourceWindowNear_degree_le_two vertices B normal baseline G R L hG hR0 hL hdisj hfat hbaseline)
    hnear hsymmetric hone
  exact ⟨choice, fun p hp => hprotected p hp (choice p),
    fun p hp q hq hpq => not_not.mp (hchoice p hp q hq hpq)⟩

/-- The geometry constants are chosen from the fixed bundle parameters
before the number or the lengths of primitives are known. -/
theorem exists_fixed_sourceWindowPalette_parameters (M G size margin : ℤ)
    (hM : 0 < M) (hG : 0 ≤ G) (hsize : 0 ≤ size) (hmargin : 0 ≤ margin) :
    ∃ step R L : ℤ, M ∣ step ∧ 2 * (size + G + M) < step ∧
      2 * step + size + G + 2 * M < R ∧
      10 * (R + margin + size) < L ∧ 2 * G < L := by
  let t := 2 * (size + G + M) + 1
  have ht : 0 ≤ t := by dsimp [t]; omega
  let step := M * t
  have hle : t ≤ step := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ M by omega) ht
  have hstep : 2 * (size + G + M) < step := by
    dsimp only [t] at hle
    omega
  let R := 2 * step + size + G + 2 * M + 1
  have hR : 0 < R := by dsimp [R]; omega
  let L := 10 * (R + margin + size) + 2 * G + 1
  exact ⟨step, R, L, ⟨t, rfl⟩, hstep, by dsimp [R]; omega,
    by dsimp [L]; omega, by dsimp [L]; omega⟩

end ContinuousRectangleTilings
