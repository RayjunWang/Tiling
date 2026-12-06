import Theorems.RectangleTilingsPositiveAnnulus

/-!
# Finite residue-correct endpoint avoidance

The first candidate is the least point of the desired residue class in
the search interval. Choose the stride to be a multiple of the period
larger than twice the clearance, so each forbidden level excludes at
most one candidate.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- Search width for at most `K` forbidden levels with closed exclusion
radius `g`, and arbitrary input residue modulo `M`. -/
def endpointAvoidanceWidth (K M g : ℕ) : ℕ := M + K * (2 * g + M)

/-- A residue-correct endpoint outside every closed exclusion
neighborhood occurs in the bounded half-open search interval. -/
theorem exists_residueCorrect_avoiding_endpoints
    (levels : Finset ℤ) (K M g : ℕ) (start residue : ℤ)
    (hcard : levels.card ≤ K) (hM : 0 < M) :
    ∃ z : ℤ, start ≤ z ∧ z < start + (endpointAvoidanceWidth K M g : ℤ) ∧
      Int.ModEq (M : ℤ) z residue ∧ ∀ a ∈ levels, (g : ℤ) < |z - a| := by
  classical
  let first := residue + roundUpMultiple M (start - residue)
  let stride := roundUpMultiple M (2 * (g : ℤ) + 1)
  let candidate (i : Fin (K + 1)) := first + ((i.val : ℤ) * stride)
  obtain ⟨hfirstDvd, hfirstLo, hfirstHi⟩ := roundUpMultiple_spec hM (start - residue)
  obtain ⟨hstrideDvd, hstrideLo, hstrideHi⟩ := roundUpMultiple_spec hM (2 * (g : ℤ) + 1)
  have hstride : 2 * (g : ℤ) < stride ∧ stride ≤ 2 * (g : ℤ) + M := by
    change 2 * (g : ℤ) + 1 ≤ stride at hstrideLo
    change stride < (2 * (g : ℤ) + 1) + M at hstrideHi
    constructor <;> omega
  have hstride0 : 0 ≤ stride := by
    have h := hstride.1
    omega
  have hsep (i j : Fin (K + 1)) (hij : i.val < j.val) :
      candidate i + 2 * (g : ℤ) < candidate j := by
    have h := mul_le_mul_of_nonneg_right
      (show (i.val : ℤ) + 1 ≤ (j.val : ℤ) by omega) hstride0
    rw [add_mul, one_mul] at h
    have hs := hstride.1
    change first + (i.val : ℤ) * stride + 2 * (g : ℤ) < first + (j.val : ℤ) * stride
    omega
  have hvalid : ∃ i : Fin (K + 1), ∀ a ∈ levels, (g : ℤ) < |candidate i - a| := by
    by_contra! h
    choose excluded hmem hgap using h
    have hinj : Function.Injective excluded := by
      intro i j he
      have hi := abs_le.mp (hgap i)
      have hj := abs_le.mp (hgap j)
      rw [← he] at hj
      rcases lt_trichotomy i.val j.val with hij | hij | hji
      · have hd := hsep i j hij
        omega
      · exact Fin.ext hij
      · have hd := hsep j i hji
        omega
    have hc := Finset.card_le_card_of_injOn excluded
      (s := (Finset.univ : Finset (Fin (K + 1)))) (t := levels) (fun i _ => hmem i) hinj.injOn
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨i, hAvoid⟩ := hvalid
  refine ⟨candidate i, ?_, ?_, ?_, hAvoid⟩
  · have hi : 0 ≤ (i.val : ℤ) * stride := mul_nonneg (Int.natCast_nonneg _) hstride0
    change start ≤ first + (i.val : ℤ) * stride
    dsimp only [first]
    omega
  · have hi : i.val ≤ K := Nat.lt_succ_iff.mp i.isLt
    have hmul : (i.val : ℤ) * stride ≤ (K : ℤ) * (2 * (g : ℤ) + M) :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hstride0).trans
        (mul_le_mul_of_nonneg_left hstride.2 (Int.natCast_nonneg _))
    change first + (i.val : ℤ) * stride < start + (endpointAvoidanceWidth K M g : ℤ)
    dsimp only [first, endpointAvoidanceWidth]
    push_cast
    omega
  · have hstep : (M : ℤ) ∣ (i.val : ℤ) * stride := dvd_mul_of_dvd_right hstrideDvd _
    have h := (Int.ModEq.refl residue).add (Int.modEq_zero_iff_dvd.mpr (dvd_add hfirstDvd hstep))
    simpa only [candidate, first, add_assoc, add_zero] using h

/-- Admissible offsets from the given start, giving a canonical choice
without a preferred absolute origin. -/
noncomputable def residueEndpointOffsets (levels : Finset ℤ) (K M g : ℕ)
    (start residue : ℤ) : Finset ℕ := by
  classical
  exact (Finset.range (endpointAvoidanceWidth K M g)).filter (fun n =>
    Int.ModEq (M : ℤ) (start + (n : ℤ)) residue ∧
      ∀ a ∈ levels, (g : ℤ) < |start + (n : ℤ) - a|)

private theorem residueEndpointOffsets_nonempty
    (levels : Finset ℤ) (K M g : ℕ) (start residue : ℤ)
    (hcard : levels.card ≤ K) (hM : 0 < M) :
    (residueEndpointOffsets levels K M g start residue).Nonempty := by
  classical
  obtain ⟨z, hlo, hhi, hmod, hclear⟩ :=
    exists_residueCorrect_avoiding_endpoints levels K M g start residue hcard hM
  let n := (z - start).toNat
  have hn : (n : ℤ) = z - start := Int.toNat_of_nonneg (by omega)
  have he : start + (n : ℤ) = z := by omega
  have hWidth : n < endpointAvoidanceWidth K M g := by omega
  refine ⟨n, ?_⟩
  unfold residueEndpointOffsets
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr hWidth, ?_⟩
  rw [he]
  exact ⟨hmod, hclear⟩

/-- The least residue-correct admissible endpoint in the search interval. -/
noncomputable def chooseResidueEndpoint (levels : Finset ℤ) (K M g : ℕ) (start residue : ℤ)
    (hcard : levels.card ≤ K) (hM : 0 < M) : ℤ :=
  start + ((residueEndpointOffsets levels K M g start residue).min'
    (residueEndpointOffsets_nonempty levels K M g start residue hcard hM) : ℤ)

theorem chooseResidueEndpoint_spec
    (levels : Finset ℤ) (K M g : ℕ) (start residue : ℤ)
    (hcard : levels.card ≤ K) (hM : 0 < M) :
    let z := chooseResidueEndpoint levels K M g start residue hcard hM
    start ≤ z ∧ z < start + (endpointAvoidanceWidth K M g : ℤ) ∧
      Int.ModEq (M : ℤ) z residue ∧ ∀ a ∈ levels, (g : ℤ) < |z - a| := by
  classical
  let n := (residueEndpointOffsets levels K M g start residue).min'
    (residueEndpointOffsets_nonempty levels K M g start residue hcard hM)
  have hn : n ∈ residueEndpointOffsets levels K M g start residue := Finset.min'_mem _ _
  unfold residueEndpointOffsets at hn
  obtain ⟨hwidth, hmod, hclear⟩ := Finset.mem_filter.mp hn
  have hwidth' := Finset.mem_range.mp hwidth
  change start ≤ start + (n : ℤ) ∧ start + (n : ℤ) < start +
      (endpointAvoidanceWidth K M g : ℤ) ∧
    Int.ModEq (M : ℤ) (start + (n : ℤ)) residue ∧
      ∀ a ∈ levels, (g : ℤ) < |start + (n : ℤ) - a|
  exact ⟨by omega, by omega, hmod, hclear⟩

theorem residueEndpointOffsets_translate (levels : Finset ℤ) (K M g : ℕ)
    (start residue shift : ℤ) :
    residueEndpointOffsets (levels.image (fun a => a + shift)) K M g (start + shift) (residue + shift) =
      residueEndpointOffsets levels K M g start residue := by
  classical
  ext n
  have hmod : Int.ModEq (M : ℤ) (start + shift + (n : ℤ)) (residue + shift) ↔
      Int.ModEq (M : ℤ) (start + (n : ℤ)) residue := by
    simp only [Int.modEq_iff_dvd]
    rw [show residue + shift - (start + shift + (n : ℤ)) = residue - (start + (n : ℤ)) by omega]
  have hclear :
      (∀ a ∈ levels.image (fun a => a + shift), (g : ℤ) < |start + shift + (n : ℤ) - a|) ↔
        ∀ a ∈ levels, (g : ℤ) < |start + (n : ℤ) - a| := by
    have he (a : ℤ) : start + shift + (n : ℤ) - (a + shift) = start + (n : ℤ) - a := by omega
    constructor
    · intro h a ha
      simpa only [he] using h (a + shift) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    · intro h a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      simpa only [he] using h b hb
  simp only [residueEndpointOffsets, Finset.mem_filter, hmod, hclear]

/-- When all literal coordinates and the designated residue are translated
together, the selected least endpoint translates by the same amount. -/
theorem chooseResidueEndpoint_translate (levels : Finset ℤ) (K M g : ℕ)
    (start residue shift : ℤ) (hcard : levels.card ≤ K)
    (hcard' : (levels.image (fun a => a + shift)).card ≤ K) (hM : 0 < M) :
    chooseResidueEndpoint (levels.image (fun a => a + shift)) K M g
        (start + shift) (residue + shift) hcard' hM =
      chooseResidueEndpoint levels K M g start residue hcard hM + shift := by
  have hmin (S T : Finset ℕ) (h : S = T) (hS : S.Nonempty) (hT : T.Nonempty) :
      S.min' hS = T.min' hT := by
    subst T
    rfl
  have hn := hmin _ _ (residueEndpointOffsets_translate levels K M g start residue shift)
    (residueEndpointOffsets_nonempty _ K M g _ _ hcard' hM)
    (residueEndpointOffsets_nonempty levels K M g start residue hcard hM)
  unfold chooseResidueEndpoint
  rw [hn]
  omega

/-- Choose all endpoints within their own translated search intervals and
residues. The available width depends on bounds for the two finite lists. -/
theorem exists_residueCorrect_separated_endpoints {ι : Type*} [DecidableEq ι]
    (requests : Finset ι) (levels : Finset ℤ) (N K M g : ℕ)
    (start residue : ι → ℤ) (hcount : requests.card ≤ N)
    (hcard : levels.card ≤ K) (hM : 0 < M) :
    ∃ endpoint : ι → ℤ,
      (∀ i ∈ requests, start i ≤ endpoint i ∧
        endpoint i < start i + (endpointAvoidanceWidth (K + N) M g : ℤ) ∧
        Int.ModEq (M : ℤ) (endpoint i) (residue i) ∧
        ∀ a ∈ levels, (g : ℤ) < |endpoint i - a|) ∧
      ∀ i ∈ requests, ∀ j ∈ requests, i ≠ j → (g : ℤ) < |endpoint i - endpoint j| := by
  classical
  let good (endpoint : ι → ℤ) (i : ι) := start i ≤ endpoint i ∧
    endpoint i < start i + (endpointAvoidanceWidth (K + N) M g : ℤ) ∧
    Int.ModEq (M : ℤ) (endpoint i) (residue i) ∧ ∀ a ∈ levels, (g : ℤ) < |endpoint i - a|
  have chooseOn (s : Finset ι) (hsub : s ⊆ requests) :
      ∃ endpoint : ι → ℤ, (∀ i ∈ s, good endpoint i) ∧
        ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (g : ℤ) < |endpoint i - endpoint j| := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert i s hi ih =>
      have hs : s ⊆ requests := fun _ hp => hsub (Finset.mem_insert_of_mem hp)
      obtain ⟨old, hold, hdisj⟩ := ih hs
      let extra := levels ∪ s.image old
      have hsize : extra.card ≤ K + N :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add hcard
          ((Finset.card_image_le).trans ((Finset.card_le_card hs).trans hcount)))
      obtain ⟨z, hlo, hhi, hmod, hclear⟩ := exists_residueCorrect_avoiding_endpoints
        extra (K + N) M g (start i) (residue i) hsize hM
      let next := Function.update old i z
      have hnext : next i = z := Function.update_self _ _ _
      have hprev (j : ι) (hj : j ∈ s) : next j = old j := by
        have hne : j ≠ i := fun he => hi (he ▸ hj)
        simp [next, hne]
      have hnewPrev (j : ι) (hj : j ∈ s) : (g : ℤ) < |z - old j| :=
        hclear _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
      refine ⟨next, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with he | hjs
        · subst j
          simpa [good, hnext] using
            (show good (fun _ => z) i from ⟨hlo, hhi, hmod,
              fun a ha => hclear a (Finset.mem_union_left _ ha)⟩)
        · simpa only [good, hprev j hjs] using hold j hjs
      · intro j hj k hk hjk
        rcases Finset.mem_insert.mp hj with he | hjs
        · subst j
          have hks : k ∈ s := (Finset.mem_insert.mp hk).resolve_left (Ne.symm hjk)
          simpa only [hnext, hprev k hks] using hnewPrev k hks
        · rcases Finset.mem_insert.mp hk with he | hks
          · subst k
            rw [hprev j hjs, hnext, abs_sub_comm]
            exact hnewPrev j hjs
          · rw [hprev j hjs, hprev k hks]
            exact hdisj j hjs k hks hjk
  exact chooseOn requests (fun _ h => h)

/-- Choosing centres with the padded clearance protects any bounded
windows within the indicated radius, even if their shapes vary. -/
theorem exists_residueCorrect_separated_endpointWindows {ι : Type*} [DecidableEq ι]
    (requests : Finset ι) (levels : Finset ℤ) (N K M g radius : ℕ)
    (start residue : ι → ℤ) (hcount : requests.card ≤ N)
    (hcard : levels.card ≤ K) (hM : 0 < M) :
    ∃ endpoint : ι → ℤ,
      (∀ i ∈ requests, start i ≤ endpoint i ∧
        endpoint i < start i + (endpointAvoidanceWidth (K + N) M (g + 2 * radius) : ℤ) ∧
        Int.ModEq (M : ℤ) (endpoint i) (residue i)) ∧
      (∀ i ∈ requests, ∀ u : ℤ, |u - endpoint i| ≤ (radius : ℤ) →
        ∀ a ∈ levels, (g : ℤ) < |u - a|) ∧
      ∀ i ∈ requests, ∀ j ∈ requests, i ≠ j →
        ∀ u v : ℤ, |u - endpoint i| ≤ (radius : ℤ) → |v - endpoint j| ≤ (radius : ℤ) →
          (g : ℤ) < |u - v| := by
  obtain ⟨endpoint, hendpoint, hsep⟩ := exists_residueCorrect_separated_endpoints
    requests levels N K M (g + 2 * radius) start residue hcount hcard hM
  refine ⟨endpoint, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hl, hu, hm, _⟩ := hendpoint i hi
    exact ⟨hl, hu, hm⟩
  · intro i hi u hu a ha
    have h := (hendpoint i hi).2.2.2 a ha
    have htri := abs_sub_le (endpoint i) u a
    rw [abs_sub_comm (endpoint i) u] at htri
    push_cast at h
    omega
  · intro i hi j hj hij u v hu hv
    have h := hsep i hi j hj hij
    have htri := abs_sub_le (endpoint i) u (endpoint j)
    have htri' := abs_sub_le u v (endpoint j)
    rw [abs_sub_comm (endpoint i) u] at htri
    push_cast at h
    omega

end ContinuousRectangleTilings
