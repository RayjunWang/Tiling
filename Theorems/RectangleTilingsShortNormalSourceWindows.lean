import Theorems.RectangleTilingsSourceWindowDegree

/-! A finite protected source palette for short positive normal intervals. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

variable {d : ℕ} {ι : Type*}

def sourceWindowCandidateN (W : HalfOpenLatticeBox d) (axis : Fin d) (step : ℤ)
    {n : ℕ} (c : Fin n) : HalfOpenLatticeBox d :=
  W.translate (Pi.single axis ((c.val : ℤ) * step))

private theorem sourceWindow_offset_boundsN {step : ℤ} (hstep : 0 ≤ step)
    (axis k : Fin d) {n : ℕ} (c : Fin (n + 1)) :
    let a := (Pi.single axis ((c.val : ℤ) * step) : Site d) k
    0 ≤ a ∧ a ≤ (n : ℤ) * step := by
  have hc : (c.val : ℤ) ≤ n := by have h := c.isLt; omega
  by_cases hk : k = axis
  · subst k
    simpa [Pi.single_apply] using
      ⟨mul_nonneg (Int.natCast_nonneg c.val) hstep, mul_le_mul_of_nonneg_right hc hstep⟩
  · simp [hk, mul_nonneg (Int.natCast_nonneg n) hstep]

theorem sourceWindowCandidateN_normal_eq (W : HalfOpenLatticeBox d)
    (axis normal : Fin d) (hne : axis ≠ normal) (step : ℤ) {n : ℕ} (c : Fin n) :
    (sourceWindowCandidateN W axis step c).lower normal = W.lower normal ∧
    (sourceWindowCandidateN W axis step c).upper normal = W.upper normal := by
  simp [sourceWindowCandidateN, HalfOpenLatticeBox.translate, hne.symm]

/-- A period-divisible step preserves the residue of both box endpoints
in every coordinate. -/
theorem sourceWindowCandidateN_endpoint_modEq (W : HalfOpenLatticeBox d) (axis : Fin d)
    (step M : ℤ) (hstep : M ∣ step) {n : ℕ} (c : Fin n) (k : Fin d) :
    Int.ModEq M ((sourceWindowCandidateN W axis step c).lower k) (W.lower k) ∧
      Int.ModEq M ((sourceWindowCandidateN W axis step c).upper k) (W.upper k) := by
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

/-- The number of windows depends on the clearance and never on the number or length of the source primitives. -/
theorem exists_protected_sourceWindowPaletteOfClearance [DecidableEq ι]
    (vertices : Finset ι) (B W : ι → HalfOpenLatticeBox d)
    (normal axis : ι → Fin d) (baseline : ι → Site d)
    (G R step size slack : ℤ)
    (hG : 0 ≤ G) (hsize : 0 ≤ size) (hslack : 0 ≤ slack)
    (hstep : 2 * (size + G + slack) < step)
    (hR : ((2 * G.toNat : ℕ) : ℤ) * step + size + G + 2 * slack ≤ R)
    (hdisj : (vertices : Set ι).PairwiseDisjoint (fun p => (B p).cells))
    (hPos : ∀ p ∈ vertices, (B p).lower (normal p) < (B p).upper (normal p))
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
    ∃ choice : ι → Fin (2 * G.toNat + 1),
      (∀ p ∈ vertices, sourceWindowProtected G (normal p) (B p)
        (sourceWindowCandidateN (W p) (axis p) step (choice p))) ∧
      (∀ p ∈ vertices, ∀ q ∈ vertices, p ≠ q → sourceWindowsClear G
        (sourceWindowCandidateN (W p) (axis p) step (choice p))
        (sourceWindowCandidateN (W q) (axis q) step (choice q))) := by
  classical
  let cand (p : ι) (c : Fin (2 * G.toNat + 1)) := sourceWindowCandidateN (W p) (axis p) step c
  let near := sourceWindowNear G R B normal baseline
  let conflict (p q : ι) (c e : Fin (2 * G.toNat + 1)) := ¬ sourceWindowsClear G (cand p c) (cand q e)
  have hstep0 : 0 < step := by omega
  have hShiftNonneg : (0 : ℤ) ≤ ((2 * G.toNat : ℕ) : ℤ) * step :=
    mul_nonneg (Int.natCast_nonneg _) hstep0.le
  have hR0 : 0 ≤ R := by omega
  have hBpos (p : ι) (hp : p ∈ vertices) (k : Fin d) : (B p).lower k < (B p).upper k := by
    by_cases hk : k = normal p
    · subst k
      exact hPos p hp
    · have h := hbaseline p hp k hk
      omega
  have henv (p : ι) (hp : p ∈ vertices) (c : Fin (2 * G.toNat + 1)) (k : Fin d) (hk : k ≠ normal p) :
      baseline p k - slack ≤ (cand p c).lower k ∧
        (cand p c).upper k ≤ baseline p k + size + slack + ((2 * G.toNat : ℕ) : ℤ) * step := by
    obtain ⟨hl, hu, _⟩ := henvelope p hp k hk
    obtain ⟨hd0, hd⟩ := sourceWindow_offset_boundsN hstep0.le (axis p) k c
    change baseline p k - slack ≤ (Pi.single (axis p) ((c.val : ℤ) * step) : Site d) k + (W p).lower k ∧
      (Pi.single (axis p) ((c.val : ℤ) * step) : Site d) k + (W p).upper k ≤
        baseline p k + size + slack + ((2 * G.toNat : ℕ) : ℤ) * step
    constructor <;> omega
  have hprotected (p : ι) (hp : p ∈ vertices) (c : Fin (2 * G.toNat + 1)) :
      sourceWindowProtected G (normal p) (B p) (cand p c) := by
    intro k
    by_cases hk : k = normal p
    · subst k
      obtain ⟨hlo, hhi⟩ := sourceWindowCandidateN_normal_eq (W p) (axis p) (normal p) (haxis p hp) step c
      change (B p).lower (normal p) + (if normal p = normal p then 0 else G) ≤
          (sourceWindowCandidateN (W p) (axis p) step c).lower (normal p) ∧
        (sourceWindowCandidateN (W p) (axis p) step c).upper (normal p) +
          (if normal p = normal p then 0 else G) ≤ (B p).upper (normal p)
      simpa [hlo, hhi] using hnormal p hp
    · rw [if_neg hk]
      obtain ⟨hl, hu⟩ := hbaseline p hp k hk
      obtain ⟨hl', hu'⟩ := henv p hp c k hk
      constructor <;> omega
  have hnear (p : ι) (hp : p ∈ vertices) (q : ι) (hq : q ∈ vertices) (hpq : p ≠ q)
      (c e : Fin (2 * G.toNat + 1)) (hc : conflict p q c e) : near p q := by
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
      (c c' e : Fin (2 * G.toNat + 1)) (hc : conflict p q c e) (hc' : conflict p q c' e) : c = c' := by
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
    have hlo (s : Fin (2 * G.toNat + 1)) : (cand p s).lower k = (s.val : ℤ) * step + (W p).lower k := by
      simp [cand, sourceWindowCandidateN, HalfOpenLatticeBox.translate, k]
    have hhi (s : Fin (2 * G.toNat + 1)) : (cand p s).upper k = (s.val : ℤ) * step + (W p).upper k := by
      simp [cand, sourceWindowCandidateN, HalfOpenLatticeBox.translate, k]
    have hcb : ¬ sourceIntervalClear G (cand p c) (cand q e) k := fun h => hc ⟨k, h⟩
    have hcb' : ¬ sourceIntervalClear G (cand p c') (cand q e) k := fun h => hc' ⟨k, h⟩
    have hlimit (s t : Fin (2 * G.toNat + 1)) (hst : s.val < t.val)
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
  have hsymmetric (p q : ι) (c e : Fin (2 * G.toNat + 1)) (h : conflict p q c e) : conflict q p e c :=
    fun h' => h ((sourceWindowsClear_comm G _ _).mp h')
  obtain ⟨choice, hchoice⟩ := exists_sourceWindowChoiceOfDegree (2 * G.toNat) vertices near conflict
    (sourceWindowNear_degree_le_clearance vertices B normal baseline G R hR0 hdisj hPos hbaseline)
    hnear hsymmetric hone
  exact ⟨choice, fun p hp => hprotected p hp (choice p),
    fun p hp q hq hpq => not_not.mp (hchoice p hp q hq hpq)⟩


end ContinuousRectangleTilings

