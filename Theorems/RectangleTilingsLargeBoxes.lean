import Theorems.RectangleTilingsBoxRestrictions
import Theorems.RectangleTilingsLengthDivisibility
import Theorems.RectangleTilingsTailStrips

/-!
# Large ordinary boxes from GCD restrictions

Use all subpalettes whose projections admit the transverse dimensions.
Their first-side least common multiples give possible strip widths.
A prime-power obstruction to their gcd would give a failed assignment
of the original palette to axes. Numerical-semigroup filling and
induction complete the positive strip tiling.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

private def stripWidth {n : ℕ} (Q : Finset (Box (n + 1))) : ℕ :=
  Q.lcm (fun R => (R 0 : ℕ))

private noncomputable def admissibleStripPalettes {n : ℕ} (P : Finset (Box (n + 1)))
    (b : Fin n → ℕ) : Finset (Finset (Box (n + 1))) := by
  classical
  exact P.powerset.filter (fun Q => BoxGCDRestrictions (tailPalette Q) b)

private theorem admissibleStripWidths_gcd_dvd {n : ℕ} (P : Finset (Box (n + 1)))
    (b : Fin (n + 1) → ℕ) (hP : BoxGCDRestrictions P b) :
    (admissibleStripPalettes P (fun j => b j.succ)).gcd stripWidth ∣ b 0 := by
  classical
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  by_cases hk : k = 0
  · simp [hk]
  by_contra hob
  let Q := P.filter (fun R => ¬p ^ k ∣ (R 0 : ℕ))
  have hQP : Q ⊆ P := Finset.filter_subset _ _
  have hQ : BoxGCDRestrictions (tailPalette Q) (fun j => b j.succ) := by
    by_contra hno
    unfold BoxGCDRestrictions at hno
    push Not at hno
    obtain ⟨assign, hassign⟩ := hno
    let projected (R : ↥P) (hr : R.val ∈ Q) : ↥(tailPalette Q) :=
      ⟨tailBox R.val, Finset.mem_image.mpr ⟨R.val, hr, rfl⟩⟩
    let whole (R : ↥P) : Fin (n + 1) :=
      if hR : R.val ∈ Q then (assign (projected R hR)).succ else 0
    obtain ⟨i, hi⟩ := hP whole
    refine Fin.cases ?_ (fun j => ?_) i hi
    · intro hbad
      have hdiv : p ^ k ∣ (P.attach.filter (fun R => whole R = 0)).gcd
          (fun R => (R.val 0 : ℕ)) := by
        apply Finset.dvd_gcd
        intro R hR
        have hlabel := (Finset.mem_filter.mp hR).2
        have hN : R.val ∉ Q := by
          intro hQ
          have he : (assign (projected R hQ)).succ = 0 := by
            simpa only [whole, dif_pos hQ] using hlabel
          exact Fin.succ_ne_zero _ he
        by_contra hPdiv
        exact hN (Finset.mem_filter.mpr ⟨R.property, hPdiv⟩)
      exact hob (hdiv.trans hbad)
    · intro hbad
      let g := ((tailPalette Q).attach.filter (fun R => assign R = j)).gcd (fun R => (R.val j : ℕ))
      have hdiv : g ∣ (P.attach.filter (fun R => whole R = j.succ)).gcd
          (fun R => (R.val j.succ : ℕ)) := by
        apply Finset.dvd_gcd
        intro R hR
        have hlabel := (Finset.mem_filter.mp hR).2
        have hRQ : R.val ∈ Q := by
          by_contra hN
          have he : (0 : Fin (n + 1)) = j.succ := by
            simpa only [whole, dif_neg hN] using hlabel
          exact Fin.succ_ne_zero _ he.symm
        have hproj : assign (projected R hRQ) = j := by
          apply Fin.succ_injective _
          simpa only [whole, dif_pos hRQ] using hlabel
        exact Finset.gcd_dvd (Finset.mem_filter.mpr
          ⟨Finset.mem_attach _ (projected R hRQ), hproj⟩)
      exact hassign j (hdiv.trans hbad)
  have hmem : Q ∈ admissibleStripPalettes P (fun j => b j.succ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQP, hQ⟩
  have hd' : p ^ k ∣ Q.lcm (fun R => (R 0 : ℕ)) := hd.trans (Finset.gcd_dvd hmem)
  obtain ⟨R, hR, hdiv⟩ := exists_dvd_of_prime_pow_dvd_finset_lcm Q
    (fun R => (R 0 : ℕ)) (fun R _ => (R 0).property) hp (Nat.pos_of_ne_zero hk) hd'
  exact (Finset.mem_filter.mp hR).2 hdiv

set_option maxHeartbeats 1200000 in
/-- The size restrictions suffice for every sufficiently large ordinary
box. The bound is uniform over all translated boxes of the palette. -/
theorem exists_large_box_tiling_threshold (d : ℕ) (P : Finset (Box d)) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ B : HalfOpenLatticeBox d,
      (∀ i, (cutoff : ℤ) ≤ B.upper i - B.lower i) →
      BoxGCDRestrictions P (latticeBoxSideLengths B) →
      FiniteRegionTiling P B.finsetCells := by
  classical
  induction d with
  | zero =>
    refine ⟨1, by decide, fun B _ hP => ?_⟩
    have hnonempty : P.Nonempty := by
      by_contra he
      have hz : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      subst P
      obtain ⟨i, _⟩ := hP (fun R => False.elim (Finset.notMem_empty R.val R.property))
      exact Fin.elim0 i
    obtain ⟨R, hR⟩ := hnonempty
    obtain ⟨T, _, hd, hc⟩ := exists_multipleGridTiling B ⟨R, hR⟩
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    exact ⟨T, hd, hc⟩
  | succ n ih =>
    let subpalettes := P.powerset
    let combinations := subpalettes.powerset
    have hexProject (Q : ↥subpalettes) := ih (tailPalette Q.val)
    have hexWidths (S : ↥combinations) := eventually_sum_of_lengths_dvd_gcd S.val stripWidth
    let transCut (Q : ↥subpalettes) := (hexProject Q).choose
    let normCut (S : ↥combinations) := (hexWidths S).choose
    let threshold := max 1 (max (subpalettes.attach.sup transCut) (combinations.attach.sup normCut))
    refine ⟨threshold, by dsimp [threshold]; omega, fun B hB hRestr => ?_⟩
    let b := latticeBoxSideLengths B
    let S := admissibleStripPalettes P (fun j => b j.succ)
    have hS : S ∈ combinations := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have hcast (k : Fin (n + 1)) : (b k : ℤ) = B.upper k - B.lower k :=
      Int.toNat_of_nonneg ((Int.natCast_nonneg threshold).trans (hB k))
    have hb (k : Fin (n + 1)) : threshold ≤ b k := by
      apply Int.ofNat_le.mp
      rw [hcast]
      exact hB k
    have hSbound : normCut ⟨S, hS⟩ ≤ b 0 := by
      have h1 := Finset.le_sup (f := normCut) (Finset.mem_attach combinations ⟨S, hS⟩)
      have h2 : combinations.attach.sup normCut ≤ threshold := by dsimp [threshold]; omega
      exact h1.trans (h2.trans (hb 0))
    obtain ⟨coeff, hc⟩ := (hexWidths ⟨S, hS⟩).choose_spec (b 0) hSbound
      (admissibleStripWidths_gcd_dvd P b hRestr)
    have hstrip (Q : Finset (Box (n + 1))) (hQ : Q ∈ S) (a : ℤ) :
        FiniteRegionTiling P (B.axisSlab 0 a (a + ((coeff Q * stripWidth Q : ℕ) : ℤ))).finsetCells := by
      have hmem := Finset.mem_filter.mp hQ
      have hsub : Q ⊆ P := Finset.mem_powerset.mp hmem.1
      let index : ↥subpalettes := ⟨Q, hmem.1⟩
      have hcut : ∀ j, (transCut index : ℤ) ≤
          (tailLatticeBox B).upper j - (tailLatticeBox B).lower j := by
        intro j
        have h1 := Finset.le_sup (f := transCut) (Finset.mem_attach subpalettes index)
        have h2 : subpalettes.attach.sup transCut ≤ threshold := by dsimp [threshold]; omega
        exact (Int.ofNat_le.mpr (h1.trans h2)).trans (hB j.succ)
      have hTrans : FiniteRegionTiling (tailPalette Q) (tailLatticeBox B).finsetCells :=
        (hexProject index).choose_spec.2 (tailLatticeBox B) hcut hmem.2
      have ht := FiniteRegionTiling.tailPrism hsub a (coeff Q * stripWidth Q)
        (fun R hR => dvd_mul_of_dvd_right (Finset.dvd_lcm hR) _) hTrans
      rwa [tailPrismCells_box, tailPrismBox_tailLatticeBox] at ht
    have hT := B.axisSlab_tiling_of_sum 0 (B.lower 0) S (fun Q => coeff Q * stripWidth Q) hstrip
    rwa [hc, hcast, add_sub_cancel, HalfOpenLatticeBox.axisSlab_eq_self] at hT

/-- On sufficiently large ordinary boxes, exact zero charge is equivalent
to positive tileability. -/
theorem exists_large_box_zero_charge_iff_tiling {d : ℕ} (P : Finset (Box d)) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ B : HalfOpenLatticeBox d,
      (∀ i, (cutoff : ℤ) ≤ B.upper i - B.lower i) →
      (finiteRegionCharge P B.finsetCells = 0 ↔ FiniteRegionTiling P B.finsetCells) := by
  obtain ⟨cutoff, hc, hfill⟩ := exists_large_box_tiling_threshold d P
  refine ⟨cutoff, hc, fun B hB => ⟨?_, FiniteRegionTiling.charge_eq_zero⟩⟩
  intro hz
  have hpos (i : Fin d) : B.lower i < B.upper i :=
    sub_pos.mp ((Int.ofNat_lt.mpr hc).trans_le (hB i))
  exact hfill B hB (boxGCDRestrictions_of_finiteRegionCharge_eq_zero P B hpos hz)

end ContinuousRectangleTilings

