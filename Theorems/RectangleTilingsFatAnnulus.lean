import Theorems.RectangleTilingsExactStretching
import Theorems.RectangleTilingsPositiveAnnulus

/-!
# Bounded positive inverse at a full junction

A finite original-tile annulus around the compressed carrier stretches to
a bounded number of fat carriers. Each carrier still tiles by its original
type, and the enlarged outer phase box has zero charge in each orthant.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

private theorem tileCount_le_region {d : ℕ} {P : Finset (Box d)} (T : Finset (AnchoredBox P))
    (U : Finset (Site d)) (hdisj : (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells)
    (hsub : ∀ A ∈ T, A.finsetCells ⊆ U) : T.card ≤ U.card := by
  have hmem (A : AnchoredBox P) : A.anchor ∈ A.finsetCells := by
    apply (A.mem_finsetCells_iff _).mpr
    apply (A.mem_cells_iff_bounds _).mpr
    intro i
    have hp : (0 : ℤ) < (A.tile.val i : ℕ) := by exact_mod_cast (A.tile.val i).property
    exact ⟨le_rfl, lt_add_of_pos_right _ hp⟩
  refine Finset.card_le_card_of_injOn AnchoredBox.anchor (fun A hA => hsub A hA (hmem A)) ?_
  intro A hA B hB hab
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj hA hB hne) (hmem A) (hab.symm ▸ hmem B)

private theorem nonnegative_multiple_as_nat {M : ℕ} (hM : 0 < M) (b : ℤ)
    (hb : 0 ≤ b) (hm : (M : ℤ) ∣ b) : ∃ n : ℕ, b = ((M * n : ℕ) : ℤ) := by
  obtain ⟨k, hk⟩ := hm
  have hMi : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hk0 : 0 ≤ k := by
    apply nonneg_of_mul_nonneg_left _ hMi
    rwa [mul_comm, ← hk]
  exact ⟨k.toNat, by rw [Nat.cast_mul, Int.toNat_of_nonneg hk0, hk]⟩

private theorem stretched_phaseOuterBox {d : ℕ} {M : ℕ}
    (hM : 0 < M) (negative positive : Fin d → ℕ) (φ : Fin d → ℤ → ℤ)
    (hφ : ∀ i, AdmissibleChargeMesh M (φ i)) (hφ0 : ∀ i, φ i 0 = 0)
    (hmono : ∀ i, StrictMono (φ i)) :
    ∃ n p : Fin d → ℕ,
      stretchedLatticeBox φ (phaseOuterBox M negative positive) = phaseOuterBox M n p := by
  classical
  have hm (i : Fin d) (x : ℤ) (hx : (M : ℤ) ∣ x) : (M : ℤ) ∣ φ i x := by
    have h := (hφ i).dvd_interval (M : ℤ) 0 x (dvd_refl _)
    simpa only [hφ0 i, sub_zero] using h (by simpa only [sub_zero] using hx)
  let W := phaseOuterBox M negative positive
  have hlo (i : Fin d) : ∃ n : ℕ, -(φ i (W.lower i)) = ((M * n : ℕ) : ℤ) := by
    apply nonnegative_multiple_as_nat hM
    · have h := (hmono i).monotone (show W.lower i ≤ 0 by
        change -(↑(M * negative i) : ℤ) ≤ 0
        omega)
      rwa [hφ0 i, ← neg_nonneg] at h
    · apply dvd_neg.mpr
      apply hm
      change (M : ℤ) ∣ -(↑(M * negative i) : ℤ)
      simp
  have hhi (i : Fin d) : ∃ n : ℕ, φ i (W.upper i) = ((M * n : ℕ) : ℤ) := by
    apply nonnegative_multiple_as_nat hM
    · have h := (hmono i).monotone (show 0 ≤ W.upper i from Int.natCast_nonneg _)
      rwa [hφ0 i] at h
    · apply hm
      change (M : ℤ) ∣ (↑(M * positive i) : ℤ)
      simp
  choose n hn using hlo
  choose p hp using hhi
  refine ⟨n, p, HalfOpenLatticeBox.ext ?_ ?_⟩
  · funext i
    change φ i (W.lower i) = -(↑(M * n i) : ℤ)
    have h := hn i
    omega
  · exact funext hp

/-- A sufficiently fat carrier crossing all coordinate cuts has a positive
orthant-charge inverse with uniformly bounded carrier count. The carriers
are original-grid rectangles and every one misses at least one cut. -/
theorem VolumeGCDOne.exists_bounded_fat_phaseAnnulus {d : ℕ} {P : Finset (Box d)}
    (hV : VolumeGCDOne P) (M : ℕ) (hM : 0 < M)
    (hMtile : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (a : ℤ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) a 1) :
    ∃ (bound : ℕ) (collar : ℤ), ∀ (C : HalfOpenLatticeBox d) (R : ↥P),
      (∀ i, a * (1 + (M : ℤ)) ≤ -C.lower i ∧ a * (1 + (M : ℤ)) ≤ C.upper i) →
      (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      ∃ (W : HalfOpenLatticeBox d) (T : Finset (AnchoredBox P)) (B : AnchoredBox P → HalfOpenLatticeBox d),
        C.IsNestedIn W ∧ (∀ i, C.lower i - W.lower i < collar ∧ W.upper i - C.upper i < collar) ∧
        T.card ≤ bound ∧
        (T : Set (AnchoredBox P)).PairwiseDisjoint (fun A => (B A).finsetCells) ∧
        T.biUnion (fun A => (B A).finsetCells) = W.finsetCells \ C.finsetCells ∧
        (∀ A ∈ T, (∀ i, a ≤ (B A).upper i - (B A).lower i ∧
          ((A.tile.val i : ℤ) ∣ (B A).upper i - (B A).lower i) ∧
          ((B A).lower i ≠ 0 → a ≤ |(B A).lower i|) ∧
          ((B A).upper i ≠ 0 → a ≤ |(B A).upper i|)) ∧
          ¬ ∀ i, (B A).lower i ≤ 0 ∧ 0 < (B A).upper i) ∧
        (∀ σ, (∑ A ∈ T, orthantFragmentCharge P (B A).finsetCells σ) =
          -orthantFragmentCharge P C.finsetCells σ) := by
  classical
  obtain ⟨cutoff, hannulus⟩ := hV.exists_positive_phaseAnnulus M hM
    (fun R => hMtile R.val R.property)
  let cap := cutoff + 4 * M + 4
  let collar := a * ((cutoff : ℤ) + 2 * (M : ℤ))
  refine ⟨(latticeCube d cap).card, collar, fun C R hfat hdiv => ?_⟩
  have hone : (0 : ℤ) < 1 + (M : ℤ) := by positivity
  have ht : 0 < a * (1 + (M : ℤ)) := mul_pos ha hone
  have hcenter (i : Fin d) : C.lower i < 0 ∧ 0 < C.upper i := by
    obtain ⟨hlo, hhi⟩ := hfat i
    omega
  have hmesh (i : Fin d) := exists_bounded_representative_mesh M hM a 1 (-C.lower i) (C.upper i)
    ha (by norm_num) haM (hfat i).1 (hfat i).2
  choose l r hl hlM hr hrM hlres hrres hφ using hmesh
  choose φ hmod hmono hw hφ0 hφl hφr hφleft hφright using hφ
  let C₀ : HalfOpenLatticeBox d := ⟨fun i => -l i, r⟩
  have hCd (i : Fin d) : (R.val i : ℤ) ∣ C₀.upper i - C₀.lower i := by
    have hc : Int.ModEq (M : ℤ) (r i + l i) (C.upper i + -C.lower i) :=
      (hrres i).add (hlres i)
    have hMi : (R.val i : ℤ) ∣ (M : ℤ) := by exact_mod_cast hMtile _ R.property i
    have hd := hMi.trans hc.dvd
    convert dvd_sub (hdiv i) hd using 1
    change (r i - -l i) = (C.upper i - C.lower i) - (C.upper i + -C.lower i - (r i + l i))
    ring
  have hCC : stretchedLatticeBox φ C₀ = C :=
    HalfOpenLatticeBox.ext (funext fun i => by simpa [stretchedLatticeBox, C₀] using hφl i)
      (funext hφr)
  obtain ⟨A, negative, positive, _, hCA, hAW, _, _, hcollar, htile, _⟩ :=
    hannulus C₀ R (fun i => ⟨by change -l i ≤ 0; have := hl i; omega,
                              by change 0 ≤ r i; have := hr i; omega⟩) hCd
  let W₀ := phaseOuterBox M negative positive
  let W := stretchedLatticeBox φ W₀
  let B (A : AnchoredBox P) := stretchedLatticeBox φ A.latticeBounds
  obtain ⟨T, hdisj, hcover⟩ := htile
  have hnested : C.IsNestedIn W := by
    rw [← hCC]
    intro i
    exact ⟨(hmono i).monotone ((hAW i).1.trans (hCA i).1), (hmono i).monotone (hCA i).2.1,
      (hmono i).monotone ((hCA i).2.2.trans (hAW i).2.2)⟩
  have hcollar' (i : Fin d) : C.lower i - W.lower i < collar ∧ W.upper i - C.upper i < collar := by
    have hlo : W₀.lower i ≤ -l i := (hAW i).1.trans (hCA i).1
    have hhi : r i ≤ W₀.upper i := (hCA i).2.2.trans (hAW i).2.2
    change C.lower i - φ i (W₀.lower i) < collar ∧ φ i (W₀.upper i) - C.upper i < collar
    have he : φ i (-l i) = C.lower i := by simpa using hφl i
    rw [← he, ← hφr i, hφleft i _ hlo, hφright i _ hhi]
    have hle : (cutoff : ℤ) + (M : ℤ) ≤ (cutoff : ℤ) + 2 * (M : ℤ) := by
      have hn := Int.natCast_nonneg M
      omega
    exact ⟨mul_lt_mul_of_pos_left ((hcollar i).1.trans_le hle) ha,
      mul_lt_mul_of_pos_left (hcollar i).2 ha⟩
  have hsub (D : AnchoredBox P) (hD : D ∈ T) : D.finsetCells ⊆ W₀.finsetCells := by
    intro u hu
    have hm := Finset.mem_biUnion.mpr ⟨D, hD, hu⟩
    rw [hcover, Finset.mem_sdiff] at hm
    exact hm.1
  have hcube : W₀.finsetCells ⊆ latticeCube d cap := by
    intro u hu
    apply (mem_latticeCube u).mpr
    intro i
    have hi := (W₀.mem_finsetCells_iff u).mp hu i
    have hbd := hcollar i
    have hlo := hlM i
    have hhi := hrM i
    change -l i - W₀.lower i < (cutoff : ℤ) + (M : ℤ) ∧
      W₀.upper i - r i < (cutoff : ℤ) + 2 * (M : ℤ) at hbd
    change W₀.lower i ≤ u i ∧ u i < W₀.upper i at hi
    rw [abs_le]
    dsimp [cap]
    constructor <;> omega
  obtain ⟨hdisj', hcover'⟩ := stretchedShell_carrier_partition φ hmono W₀ C₀ T hdisj hcover
  rw [hCC] at hcover'
  change T.biUnion (fun D => (B D).finsetCells) = W.finsetCells \ C.finsetCells at hcover'
  refine ⟨W, T, B, hnested, hcollar',
    (tileCount_le_region T _ hdisj hsub).trans (Finset.card_le_card hcube),
    hdisj', hcover', ?_, ?_⟩
  · intro D hD
    constructor
    · intro i
      have hAbs (t : ℤ) (ht : φ i t ≠ 0) : a ≤ |φ i t| := by
        by_cases hn : t < 0
        · have hneg := (hmono i) hn
          rw [hφ0 i] at hneg
          rw [abs_of_neg hneg]
          have hs := hw i (-1)
          rw [show (-1 : ℤ) + 1 = 0 by norm_num, hφ0 i] at hs
          have hle := (hmono i).monotone (show t ≤ -1 by omega)
          omega
        · have hpos : 0 < t := by
            by_contra! h
            have he : t = 0 := by omega
            apply ht
            rw [he, hφ0 i]
          have hpos' := (hmono i) hpos
          rw [hφ0 i] at hpos'
          rw [abs_of_pos hpos']
          have hs := hw i 0
          rw [zero_add, hφ0 i] at hs
          have hle := (hmono i).monotone (show 1 ≤ t by omega)
          omega
      have hstep : D.latticeBounds.lower i + 1 ≤ D.latticeBounds.upper i := by
        change D.anchor i + 1 ≤ D.anchor i + (D.tile.val i : ℤ)
        have hp : (0 : ℤ) < (D.tile.val i : ℤ) := by exact_mod_cast (D.tile.val i).property
        omega
      refine ⟨?_, ?_, hAbs _, hAbs _⟩
      · have he := (hmono i).monotone hstep
        have hu := hw i (D.latticeBounds.lower i)
        change a ≤ φ i (D.latticeBounds.upper i) - φ i (D.latticeBounds.lower i)
        omega
      · apply (hmod i).dvd_interval (D.tile.val i : ℤ) (D.latticeBounds.lower i)
          (D.latticeBounds.upper i)
        · exact_mod_cast hMtile _ D.tile.property i
        · change (D.tile.val i : ℤ) ∣ D.anchor i + (D.tile.val i : ℤ) - D.anchor i
          simp
    · intro hAll
      have hzero : (0 : Site d) ∈ (B D).finsetCells := by
        apply ((B D).mem_finsetCells_iff _).mpr
        exact hAll
      have hu : (0 : Site d) ∈ T.biUnion (fun D => (B D).finsetCells) :=
        Finset.mem_biUnion.mpr ⟨D, hD, hzero⟩
      rw [hcover', Finset.mem_sdiff] at hu
      exact hu.2 ((C.mem_finsetCells_iff _).mpr
        (fun i => ⟨(hcenter i).1.le, (hcenter i).2⟩))
  · intro σ
    rw [← orthantFragmentCharge_biUnion P T (fun D => (B D).finsetCells) hdisj' σ, hcover']
    obtain ⟨n, p, hW⟩ := stretched_phaseOuterBox hM negative positive φ hmod hφ0 hmono
    change W = phaseOuterBox M n p at hW
    rw [hW]
    have hCW := hnested.finsetCells_subset
    rw [hW] at hCW
    exact congrFun (phase_annulus_fragment_inverse R M (hMtile R.val R.property) n p C.finsetCells hCW) σ

end ContinuousRectangleTilings

