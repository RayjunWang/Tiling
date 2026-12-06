import Theorems.RectangleTilingsNetworkPrefixPositivePieces
import Theorems.RectangleTilingsPreparedParticleReplacement
import Theorems.RectangleTilingsParticleStageChain

/-!
# The auxiliary palette for upper base bands

Every auxiliary bar has one original-period side. The other two sides
are picked independently from two coprime lengths. Its charge ideal is
the original-period rod ideal, and every coordinate projection is positive
on sufficiently large rectangles.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def auxiliaryTransverseBox (c d : ℕ+) (choice : Fin 2 → Bool) : Box 2 :=
  fun j => if choice j then d else c

def auxiliaryBarBox (M c d : ℕ+) (normal : Fin 3) (choice : Fin 2 → Bool) : Box 3 :=
  Fin.insertNth (α := fun _ : Fin 3 => ℕ+) normal M (auxiliaryTransverseBox c d choice)

def auxiliaryTransversePalette (c d : ℕ+) : Finset (Box 2) :=
  Finset.univ.image (auxiliaryTransverseBox c d)

def auxiliaryBarPalette (M c d : ℕ+) : Finset (Box 3) :=
  (Finset.univ : Finset (Fin 3 × (Fin 2 → Bool))).image (fun u => auxiliaryBarBox M c d u.1 u.2)

@[simp] theorem auxiliaryBarBox_normal (M c d : ℕ+) (normal : Fin 3) (choice : Fin 2 → Bool) :
    auxiliaryBarBox M c d normal choice normal = M := by simp [auxiliaryBarBox]

@[simp] theorem auxiliaryBarBox_transverse (M c d : ℕ+) (normal : Fin 3) (choice : Fin 2 → Bool)
    (j : Fin 2) :
    auxiliaryBarBox M c d normal choice (normal.succAbove j) = auxiliaryTransverseBox c d choice j := by
  simp [auxiliaryBarBox]

theorem auxiliaryBarBox_mem (M c d : ℕ+) (normal : Fin 3) (choice : Fin 2 → Bool) :
    auxiliaryBarBox M c d normal choice ∈ auxiliaryBarPalette M c d :=
  Finset.mem_image.mpr ⟨(normal, choice), Finset.mem_univ _, rfl⟩

theorem auxiliaryBarPalette_card_le (M c d : ℕ+) : (auxiliaryBarPalette M c d).card ≤ 12 := by
  unfold auxiliaryBarPalette
  refine Finset.card_image_le.trans ?_
  simp

theorem auxiliaryBarPalette_card (M c d : ℕ+) (hMc : M ≠ c) (hMd : M ≠ d) (hcd : c ≠ d) :
    (auxiliaryBarPalette M c d).card = 12 := by
  unfold auxiliaryBarPalette
  have hinj : Function.Injective (fun u : Fin 3 × (Fin 2 → Bool) => auxiliaryBarBox M c d u.1 u.2) := by
    rintro ⟨i, b⟩ ⟨j, e⟩ h
    have hnormal : i = j := by
      by_contra hne
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
      have hu := congrFun h i
      change auxiliaryBarBox M c d i b i = auxiliaryBarBox M c d j e i at hu
      rw [auxiliaryBarBox_normal, ← hk, auxiliaryBarBox_transverse] at hu
      cases hk' : e k
      · exact hMc (by simpa [auxiliaryTransverseBox, hk'] using hu)
      · exact hMd (by simpa [auxiliaryTransverseBox, hk'] using hu)
    subst j
    congr 1
    funext k
    have hu := congrFun h (i.succAbove k)
    change auxiliaryBarBox M c d i b (i.succAbove k) = auxiliaryBarBox M c d i e (i.succAbove k) at hu
    simp only [auxiliaryBarBox_transverse, auxiliaryTransverseBox] at hu
    cases hb : b k <;> cases he : e k <;> simp [hb, he, hcd, Ne.symm hcd] at hu ⊢
  rw [Finset.card_image_of_injective _ hinj]
  simp

private theorem auxiliary_pick_avoids_prime (c d : ℕ+) (hcd : Nat.Coprime c d) (p : ℕ)
    (hp : Nat.Prime p) : ∃ b : Bool, ¬ p ∣ ((if b then d else c : ℕ+) : ℕ) := by
  by_cases hc : p ∣ (c : ℕ)
  · refine ⟨true, ?_⟩
    simp only [if_true]
    intro hd
    have hg := Nat.dvd_gcd hc hd
    rw [hcd.gcd_eq_one] at hg
    exact hp.ne_one (Nat.dvd_one.mp hg)
  · exact ⟨false, by simpa using hc⟩

theorem auxiliaryTransversePalette_twoAxisCondition (c d : ℕ+) (hcd : Nat.Coprime c d) :
    TwoAxisCondition (auxiliaryTransversePalette c d) := by
  intro i j hij p q hp hq
  obtain ⟨b, hb⟩ := auxiliary_pick_avoids_prime c d hcd p hp
  obtain ⟨e, he⟩ := auxiliary_pick_avoids_prime c d hcd q hq
  let choice (k : Fin 2) := if k = i then b else e
  refine ⟨auxiliaryTransverseBox c d choice, Finset.mem_image.mpr ⟨choice, Finset.mem_univ _, rfl⟩, ?_, ?_⟩
  · simpa [auxiliaryTransverseBox, choice] using hb
  · simpa [auxiliaryTransverseBox, choice, hij.symm] using he

theorem auxiliaryBarPalette_twoAxisCondition (M c d : ℕ+) (hcd : Nat.Coprime c d) :
    TwoAxisCondition (auxiliaryBarPalette M c d) := by
  intro i j hij p q hp hq
  have hx : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k, hik, hjk⟩ := hx i j hij
  obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hik
  obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hjk
  have hxy : x ≠ y := fun he => hij (congrArg k.succAbove he)
  obtain ⟨u, hu, hup, huq⟩ := auxiliaryTransversePalette_twoAxisCondition c d hcd x y hxy p q hp hq
  obtain ⟨choice, _, rfl⟩ := Finset.mem_image.mp hu
  exact ⟨auxiliaryBarBox M c d k choice, auxiliaryBarBox_mem M c d k choice,
    by simpa using hup, by simpa using huq⟩

/-- Every bar has a designated original-period side, with either
coprime length on each of its transverse axes. -/
theorem auxiliaryBarPalette_shape {M c d : ℕ+} {R : Box 3} (hR : R ∈ auxiliaryBarPalette M c d) :
    ∃ normal : Fin 3, R normal = M ∧ ∀ j ≠ normal, R j = c ∨ R j = d := by
  obtain ⟨⟨k, choice⟩, _, rfl⟩ := Finset.mem_image.mp hR
  refine ⟨k, auxiliaryBarBox_normal M c d k choice, ?_⟩
  intro j hj
  obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hj
  rw [auxiliaryBarBox_transverse]
  cases he : choice u <;> simp [auxiliaryTransverseBox, he]

def auxiliaryProjectionPalette (M c d : ℕ+) (normal : Fin 3) : Finset (Box 2) :=
  (auxiliaryBarPalette M c d).image (fun R j => R (normal.succAbove j))

theorem auxiliaryTransversePalette_subset_projection (M c d : ℕ+) (normal : Fin 3) :
    auxiliaryTransversePalette c d ⊆ auxiliaryProjectionPalette M c d normal := by
  intro R hR
  obtain ⟨choice, _, rfl⟩ := Finset.mem_image.mp hR
  exact Finset.mem_image.mpr ⟨auxiliaryBarBox M c d normal choice,
    auxiliaryBarBox_mem M c d normal choice, funext (auxiliaryBarBox_transverse M c d normal choice)⟩

private theorem auxiliary_tiling_enlarge {P Q : Finset (Box 2)} {V : Finset (Site 2)}
    (hPQ : P ⊆ Q) (hTile : FiniteRegionTiling P V) : FiniteRegionTiling Q V := by
  classical
  obtain ⟨T, hT, hCover⟩ := hTile
  rw [← hCover]
  apply FiniteRegionTiling.biUnion T _ hT
  intro A _
  let A' : AnchoredBox Q := ⟨⟨A.tile.val, hPQ A.tile.property⟩, A.anchor⟩
  have he : A'.finsetCells = A.finsetCells := rfl
  refine ⟨{A'}, ?_, by rw [Finset.singleton_biUnion, he]⟩
  intro U hU V hV hUV
  have hu : U = A' := Finset.mem_singleton.mp hU
  have hv : V = A' := Finset.mem_singleton.mp hV
  exact (hUV (hu.trans hv.symm)).elim

private theorem auxiliary_exists_largeRectangleTiling_threshold {P : Finset (Box 2)} (hP : TwoAxisCondition P) :
    ∃ cutoff : ℕ, ∀ B : HalfOpenLatticeBox 2, (∀ j, (cutoff : ℤ) ≤ B.upper j - B.lower j) →
      FiniteRegionTiling P B.finsetCells := by
  obtain ⟨C, hFill⟩ := hP.exists_twoAxisBandTiling_threshold (show (0 : Fin 2) ≠ 1 by decide)
  refine ⟨C, fun B hB => hFill B (hB 0) (hB 1)
    (fun j => sub_nonneg.mp ((Int.natCast_nonneg C).trans (hB j))) ?_⟩
  intro R hR j hj hk
  fin_cases j <;> contradiction

/-- All three coordinate-deletion projections positively tile every
sufficiently large ordinary rectangle. -/
theorem exists_auxiliaryProjectionTiling_threshold (M c d : ℕ+) (hcd : Nat.Coprime c d) :
    ∃ cutoff : ℕ, ∀ (normal : Fin 3) (B : HalfOpenLatticeBox 2),
      (∀ j, (cutoff : ℤ) ≤ B.upper j - B.lower j) →
      FiniteRegionTiling (auxiliaryProjectionPalette M c d normal) B.finsetCells := by
  obtain ⟨C, hFill⟩ := auxiliary_exists_largeRectangleTiling_threshold
    (auxiliaryTransversePalette_twoAxisCondition c d hcd)
  exact ⟨C, fun normal B hB => auxiliary_tiling_enlarge
    (auxiliaryTransversePalette_subset_projection M c d normal) (hFill B hB)⟩

theorem auxiliaryBar_commonPeriod (M c d : ℕ+) {R : Box 3} (hR : R ∈ auxiliaryBarPalette M c d)
    (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) * c * d := by
  obtain ⟨normal, hn, hOthers⟩ := auxiliaryBarPalette_shape hR
  by_cases hj : j = normal
  · subst j
    rw [hn]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  · rcases hOthers j hj with h | h
    · rw [h]
      exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · rw [h]
      exact dvd_mul_left _ _

/-- The original period and both coprime side lengths are fixed
before the later geometric scale. An enlarged auxiliary common period
leaves uniformly positive reverse-update lengths. -/
theorem exists_auxiliaryBarScales (M : ℕ+) (minimum : ℕ) :
    ∃ c d period : ℕ+, Nat.Coprime c d ∧ (M : ℕ) < c ∧ (c : ℕ) < d ∧
      minimum ≤ c ∧ minimum ≤ d ∧ (auxiliaryBarPalette M c d).card = 12 ∧
      (M : ℕ) ∣ (period : ℕ) ∧
      ∀ R ∈ auxiliaryBarPalette M c d, ∀ j,
        (R j : ℕ) ∣ (period : ℕ) ∧ (R j : ℕ) + minimum + 1 ≤ (period : ℕ) := by
  let c : ℕ+ := ⟨max minimum ((M : ℕ) + 1), by have := le_max_right minimum ((M : ℕ) + 1); omega⟩
  let d : ℕ+ := ⟨(c : ℕ) + 1, by omega⟩
  let base : ℕ := (M : ℕ) * c * d
  have hBase : 0 < base := Nat.mul_pos (Nat.mul_pos M.pos c.pos) d.pos
  let period : ℕ+ := ⟨base * (minimum + 2), Nat.mul_pos hBase (by omega)⟩
  have hMc : (M : ℕ) < c := by
    change (M : ℕ) < max minimum ((M : ℕ) + 1)
    exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hcd : (c : ℕ) < d := Nat.lt_succ_self _
  have hSmall : minimum ≤ (c : ℕ) := le_max_left _ _
  have hDiv : base ∣ (period : ℕ) := dvd_mul_right _ _
  refine ⟨c, d, period, Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _), hMc, hcd,
    hSmall, hSmall.trans hcd.le, auxiliaryBarPalette_card M c d ?_ ?_ ?_, ?_, ?_⟩
  · exact fun he => hMc.ne (congrArg PNat.val he)
  · exact fun he => (hMc.trans hcd).ne (congrArg PNat.val he)
  · exact fun he => hcd.ne (congrArg PNat.val he)
  · exact ((dvd_mul_right (M : ℕ) (c : ℕ)).trans (dvd_mul_right _ (d : ℕ))).trans hDiv
  · intro R hR j
    have hd := auxiliaryBar_commonPeriod M c d hR j
    have hside := Nat.le_of_dvd hBase hd
    have hInc := Nat.mul_le_mul_right (minimum + 1) (show 1 ≤ base from hBase)
    rw [Nat.one_mul] at hInc
    refine ⟨hd.trans hDiv, ?_⟩
    change (R j : ℕ) + minimum + 1 ≤ base * (minimum + 2)
    rw [show minimum + 2 = (minimum + 1) + 1 by omega, Nat.mul_succ]
    omega

private theorem auxiliaryBar_axisFactor_zero (M c d : ℕ+) (hcd : Nat.Coprime c d) (i : Fin 3) :
    geometricFactor (chargeCoordinate (auxiliaryBarPalette M c d) i :
      RectangleChargeRing (auxiliaryBarPalette M c d)) (M : ℕ) = 0 := by
  let H := auxiliaryBarPalette M c d
  let A := RectangleChargeRing H
  let var (j : Fin 3) : A := chargeCoordinate H j
  let s := geometricFactor (var i) (M : ℕ)
  let g (R : Box 2) : A := geometricFactor (var (i.succAbove 0)) (R 0 : ℕ) *
    geometricFactor (var (i.succAbove 1)) (R 1 : ℕ)
  let generators : Set A := g '' (auxiliaryTransversePalette c d : Set (Box 2))
  have hJ : Ideal.span generators = ⊤ :=
    (auxiliaryTransversePalette_twoAxisCondition c d hcd).geometricFactorSpan_eq_top
      (show (0 : Fin 2) ≠ 1 by decide) (var (i.succAbove 0)) (var (i.succAbove 1))
  have hs : s ∈ (Ideal.span generators).annihilator := by
    apply (Submodule.mem_annihilator_span generators s).2
    rintro ⟨z, hz⟩
    obtain ⟨R, hR, rfl⟩ := hz
    obtain ⟨choice, _, rfl⟩ := Finset.mem_image.mp hR
    have hz := rectangleCharge_eq_zero_of_mem (auxiliaryBarBox_mem M c d i choice)
    rw [rectangleCharge_eq_prod, Fin.prod_univ_succAbove _ i, Fin.prod_univ_two] at hz
    change s * g (auxiliaryTransverseBox c d choice) = 0
    simpa only [s, g, var, H, auxiliaryBarBox_normal, auxiliaryBarBox_transverse] using hz
  rw [hJ] at hs
  have hh := (Submodule.mem_annihilator.mp hs) (1 : A) Submodule.mem_top
  simpa [s, var, H, smul_eq_mul] using hh

/-- The auxiliary palette imposes exactly the three original period
rod relations. This identifies its zero-charge regions with the
period-base zero-charge regions used by the network interface. -/
theorem auxiliaryBarPalette_chargeIdeal (M c d : ℕ+) (hcd : Nat.Coprime c d) :
    rectangleChargeIdeal (auxiliaryBarPalette M c d) = rectangleChargeIdeal (ProjectedArray.periodPalette M) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro f ⟨R, hR, rfl⟩
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change rectangleCharge (ProjectedArray.periodPalette M) (fun j => (R j : ℕ)) = 0
    obtain ⟨normal, hn, _⟩ := auxiliaryBarPalette_shape hR
    rw [rectangleCharge_eq_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ normal)
    rw [hn]
    exact ProjectedArray.geometricFactor_period_eq_zero M normal
  · apply Ideal.span_le.mpr
    rintro f ⟨R, hR, rfl⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hR
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change rectangleCharge (auxiliaryBarPalette M c d) (fun k => (axisBar j M k : ℕ)) = 0
    rw [rectangleCharge_eq_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [axisBar_same]
    exact auxiliaryBar_axisFactor_zero M c d hcd j

theorem auxiliaryBarPalette_zeroCharge_iff (M c d : ℕ+) (hcd : Nat.Coprime c d)
    (U : Finset (Site 3)) :
    finiteRegionCharge (auxiliaryBarPalette M c d) U = 0 ↔
      finiteRegionCharge (ProjectedArray.periodPalette M) U = 0 := by
  simp only [finiteRegionCharge, ← map_sum, Ideal.Quotient.eq_zero_iff_mem,
    auxiliaryBarPalette_chargeIdeal M c d hcd]

/-- The geometric interface required by upper-band compilation. The
periodic support is literal, and every other direction is fat. -/
structure AuxiliaryPeriodicPrimitive (M minimum : ℕ) (B : HalfOpenLatticeBox 3) (normal : Fin 3) : Prop where
  supportPositive : B.lower normal < B.upper normal
  supportPeriod : (M : ℤ) ∣ B.upper normal - B.lower normal
  transverseFat : ∀ j ≠ normal, (minimum : ℤ) ≤ B.upper j - B.lower j

/-- A full enlarged auxiliary carrier is positively tiled by its own
type and qualifies as a single whole primitive. -/
theorem auxiliaryBar_enlarged_primitive (M c d : ℕ+) (minimum : ℕ)
    (hc : minimum ≤ c) (hd : minimum ≤ d) (R : ↥(auxiliaryBarPalette M c d))
    (v : Site 3) (a : ℕ) (ha : 0 < a) :
    let B := runGeometryBox v (fun j => a * (R.val j : ℕ))
    ∃ normal : Fin 3, AuxiliaryPeriodicPrimitive M minimum B normal ∧
      FiniteRegionTiling (auxiliaryBarPalette M c d) B.finsetCells := by
  obtain ⟨normal, hn, hs⟩ := auxiliaryBarPalette_shape R.property
  let B := runGeometryBox v (fun j => a * (R.val j : ℕ))
  have hWidth (j : Fin 3) : B.upper j - B.lower j = ((a * (R.val j : ℕ) : ℕ) : ℤ) := by
    simp [B, runGeometryBox]
  have hOrdered (j : Fin 3) : B.lower j ≤ B.upper j := by
    apply sub_nonneg.mp
    rw [hWidth]
    exact Int.natCast_nonneg _
  have hTile : FiniteRegionTiling (auxiliaryBarPalette M c d) B.finsetCells := by
    obtain ⟨T, _, hDisj, hCover⟩ := exists_multipleGridTiling B R hOrdered (fun j => by
      rw [hWidth]
      exact Int.natCast_dvd_natCast.mpr (dvd_mul_left (R.val j : ℕ) a))
    exact ⟨T, hDisj, hCover⟩
  refine ⟨normal, ⟨?_, ?_, ?_⟩, hTile⟩
  · apply sub_pos.mp
    rw [hWidth]
    exact Int.ofNat_lt.mpr (Nat.mul_pos ha (R.val normal).pos)
  · rw [hWidth, hn]
    exact Int.natCast_dvd_natCast.mpr (dvd_mul_left (M : ℕ) a)
  · intro j hj
    rw [hWidth]
    have hSide : minimum ≤ (R.val j : ℕ) := by
      rcases hs j hj with he | he
      · rwa [he]
      · rwa [he]
    have hScale := Nat.mul_le_mul_right (R.val j : ℕ) (show 1 ≤ a from ha)
    exact Int.ofNat_le.mpr (hSide.trans (by simpa only [one_mul] using hScale))

private theorem auxiliaryBar_prism_geometry (M c d : ℕ+) {R : Box 3} {normal : Fin 3}
    (hNormal : R normal = M) (hSides : ∀ j ≠ normal, R j = c ∨ R j = d)
    (minimum : ℕ) (hc : minimum ≤ c) (hd : minimum ≤ d)
    (movie : Fin 3) (a : ℕ) (ha : 0 < a) (v : Site 3) (L : ℕ) (hL : 0 < L)
    (hDiv : (R movie : ℕ) ∣ L) (hFat : movie ≠ normal → minimum ≤ L) :
    AuxiliaryPeriodicPrimitive M minimum (ParticleUpdates.prism movie R a v L) normal := by
  have hOther (j : Fin 3) (hj : j ≠ normal) : minimum ≤ (R j : ℕ) := by
    rcases hSides j hj with he | he
    · rwa [he]
    · rwa [he]
  refine ⟨?_, ?_, ?_⟩
  · apply sub_pos.mp
    by_cases h : normal = movie
    · subst normal
      rw [ParticleUpdates.prism_normal_width]
      exact Int.ofNat_lt.mpr hL
    · rw [ParticleUpdates.prism_transverse_width _ _ _ _ _ _ h]
      exact Int.ofNat_lt.mpr (Nat.mul_pos ha (R normal).pos)
  · by_cases h : normal = movie
    · subst normal
      rw [ParticleUpdates.prism_normal_width]
      rw [hNormal] at hDiv
      exact Int.natCast_dvd_natCast.mpr hDiv
    · rw [ParticleUpdates.prism_transverse_width _ _ _ _ _ _ h, hNormal]
      exact Int.natCast_dvd_natCast.mpr (dvd_mul_left (M : ℕ) a)
  · intro j hj
    by_cases hk : j = movie
    · subst j
      rw [ParticleUpdates.prism_normal_width]
      exact Int.ofNat_le.mpr (hFat hj)
    · rw [ParticleUpdates.prism_transverse_width _ _ _ _ _ _ hk]
      apply Int.ofNat_le.mpr
      have hle := Nat.mul_le_mul_right (R j : ℕ) (show 1 ≤ a from ha)
      exact (hOther j hj).trans (by simpa only [one_mul] using hle)

/-- The actual forward and reverse update blocks are positive by
copies of the designated auxiliary tile. Both keep its periodic support
and its fat transverse dimensions for the upper-band compiler. -/
theorem auxiliaryBar_forward_reversePrimitives
    (M c d period : ℕ+) (minimum : ℕ) (hc : minimum ≤ c) (hd : minimum ≤ d)
    (R : ↥(auxiliaryBarPalette M c d)) (movie : Fin 3) (a : ℕ) (ha : 0 < a)
    (vForward vReverse : Site 3)
    (hPeriod : (R.val movie : ℕ) ∣ (period : ℕ))
    (hMargin : (R.val movie : ℕ) + minimum + 1 ≤ (period : ℕ)) :
    let forward := ParticleUpdates.prism movie R.val a vForward (R.val movie : ℕ)
    let reverse := ParticleUpdates.prism movie R.val a vReverse ((period : ℕ) - (R.val movie : ℕ))
    ∃ normal : Fin 3, R.val normal = M ∧
      AuxiliaryPeriodicPrimitive M minimum forward normal ∧ AuxiliaryPeriodicPrimitive M minimum reverse normal ∧
      FiniteRegionTiling (auxiliaryBarPalette M c d) forward.finsetCells ∧
      FiniteRegionTiling (auxiliaryBarPalette M c d) reverse.finsetCells := by
  obtain ⟨normal, hn, hSides⟩ := auxiliaryBarPalette_shape R.property
  let L := (period : ℕ) - (R.val movie : ℕ)
  have hL : 0 < L := by dsimp [L]; omega
  have hWidth : minimum ≤ L := by dsimp [L]; omega
  have hRev : (R.val movie : ℕ) ∣ L := ParticleUpdates.reverse_length_dvd _ _ hPeriod
  have hFor (hj : movie ≠ normal) : minimum ≤ (R.val movie : ℕ) := by
    rcases hSides movie hj with he | he
    · rwa [he]
    · rwa [he]
  exact ⟨normal, hn,
    auxiliaryBar_prism_geometry M c d hn hSides minimum hc hd movie a ha vForward _
      (R.val movie).pos (dvd_refl _) hFor,
    auxiliaryBar_prism_geometry M c d hn hSides minimum hc hd movie a ha vReverse L hL hRev
      (fun _ => hWidth),
    ParticleUpdates.prism_positive movie R a vForward _ (dvd_refl _),
    ParticleUpdates.prism_positive movie R a vReverse L hRev⟩

open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages

/-- A prepared room with its actual stationary context realizes both
orientations of a designated H-tile relation as positive stages. -/
theorem exists_auxiliaryBarReplacementStage_threshold (M c d period : ℕ+)
    (hcd : Nat.Coprime c d)
    (hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (base : HalfOpenLatticeBox 2) (a : ℕ) (_ha : 0 < a)
      (stable : Boundary a) (R : ↥(auxiliaryBarPalette M c d)) (p : Site 2) (start z : ℤ),
      let H := 4 * (period : ℕ)
      let n := (R.val 0 : ℕ)
      let certify (x y : Inventory period) :=
        ∃ S T : Boundary a,
          PositiveBoundaryStage (auxiliaryBarPalette M c d) base.finsetCells S T ∅ start H ∧
          S.inventory period = stable.inventory period + x ∧
          T.inventory period = stable.inventory period + y
      StageGeometry C base stable.anchors (square a) (updatePacketFootprint R.val a p) →
      C ≤ a → Nat.ModEq (period : ℕ) a 1 → stable.Fits base.finsetCells H →
      certify (tilePacket period R.val p z) (tilePacket period R.val p (z + (n : ℤ))) ∧
      certify (tilePacket period R.val p (z + (n : ℤ))) (tilePacket period R.val p z) := by
  obtain ⟨C, hC, hFill⟩ :=
    exists_prepared_tileBoundaryStage_threshold (auxiliaryBarPalette_twoAxisCondition M c d hcd) period hPeriod
  refine ⟨C, hC, ?_⟩
  intro base a ha stable R p start z
  dsimp only
  intro hG hWide hMod hStable
  obtain ⟨hF, hR⟩ := hFill base a ha stable R p start z hG hWide hMod hStable
  constructor
  · obtain ⟨b, e, _, _, _, hi, ho, hS, hT, hSep, hTile, hx, hy⟩ := hF
    exact ⟨_, _, ⟨hS, hT, by simp, hSep, by simp, hTile⟩, hx, hy⟩
  · obtain ⟨b, e, _, _, _, hi, ho, hS, hT, hSep, hTile, hx, hy⟩ := hR
    exact ⟨_, _, ⟨hS, hT, by simp, hSep, by simp, hTile⟩, hx, hy⟩

set_option maxHeartbeats 600000 in
/-- Retile the extrusion of an actual positive primitive by originals
up to a bounded rectangular export on the upper movie face. The export
retains the entire literal support along the primitive's periodic axis. -/
theorem TwoAxisCondition.exists_auxiliaryPrimitiveUpperRetiling_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ (B : HalfOpenLatticeBox 3) (normal : Fin 3)
      (movie : Fin 4) (start : ℤ) (height : ℕ),
      AuxiliaryPeriodicPrimitive M minimum B normal → minimum ≤ height →
      ∃ Q : HalfOpenLatticeBox 4,
        let support := movie.succAbove normal
        let full := extrudedRegion movie start height B.finsetCells
        Q.lower support = B.lower normal ∧ Q.upper support = B.upper normal ∧
        Q.upper movie = start + (height : ℤ) ∧
        (∀ j ≠ support, 0 < Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j ≤ (minimum : ℤ)) ∧
        Q.finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ Q.finsetCells) ∧
        finiteRegionCharge P Q.finsetCells = finiteRegionCharge P full := by
  obtain ⟨C, hC, hFill⟩ := hP.exists_networkPrefixUpperPort_threshold_four M hM
  let minimum := 3 * C + 2 * (M : ℕ)
  refine ⟨minimum, by dsimp [minimum]; omega, ?_⟩
  intro B normal movie start height hB hHeight
  let support := movie.succAbove normal
  let D4 := extrudedBox movie start height B
  let D : HalfOpenLatticeBox 3 := ⟨Fin.removeNth support D4.lower, Fin.removeNth support D4.upper⟩
  let L := (B.upper normal - B.lower normal).toNat
  let s := B.lower normal
  have hLen : (L : ℤ) = B.upper normal - B.lower normal :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hB.supportPositive.le)
  have hLength : (M : ℕ) ∣ L := Int.natCast_dvd_natCast.mp (by rw [hLen]; exact hB.supportPeriod)
  obtain ⟨transport, hAxis⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne movie normal).symm
  change support.succAbove transport = movie at hAxis
  have hTop : D.upper transport = start + (height : ℤ) := by
    change D4.upper (support.succAbove transport) = _
    rw [hAxis, extrudedBox_normal_upper]
  have hBot : D.lower transport = start := by
    change D4.lower (support.succAbove transport) = _
    rw [hAxis, extrudedBox_normal_lower]
  have hMin : (minimum : ℤ) = 3 * (C : ℤ) + 2 * ((M : ℕ) : ℤ) := by
    simp [minimum]
  have hFit : 2 * (C : ℤ) + (M : ℤ) ≤ D.upper transport - D.lower transport := by
    rw [hTop, hBot, add_sub_cancel_left]
    have h := Int.ofNat_le.mpr hHeight
    omega
  let gap := roundUpMultiple M (C : ℤ)
  obtain ⟨hGapDiv, hGapLo, hGapHi⟩ := roundUpMultiple_spec M.pos (C : ℤ)
  change (M : ℤ) ∣ gap at hGapDiv
  change (C : ℤ) ≤ gap at hGapLo
  change gap < (C : ℤ) + (M : ℤ) at hGapHi
  have hMargins (j : Fin 3) (hj : j ≠ transport) :
      (C : ℤ) ≤ gap ∧ (M : ℤ) ∣ gap ∧
        gap + 2 * (C : ℤ) + (M : ℤ) ≤ D.upper j - D.lower j := by
    have hne : support.succAbove j ≠ movie := by
      rw [← hAxis]
      exact fun he => hj (Fin.succAbove_right_injective he)
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
    have hkn : k ≠ normal := by
      intro he
      subst k
      exact (Fin.succAbove_ne support j) hk.symm
    have hf := hB.transverseFat k hkn
    refine ⟨hGapLo, hGapDiv, ?_⟩
    change gap + 2 * (C : ℤ) + (M : ℤ) ≤ D4.upper (support.succAbove j) - D4.lower (support.succAbove j)
    rw [← hk, extrudedBox_transverse_upper, extrudedBox_transverse_lower]
    omega
  have hCover : extrudedBox support s L D = D4 := by
    apply HalfOpenLatticeBox.ext <;> funext j
    · by_cases hj : j = support
      · subst j
        rw [extrudedBox_normal_lower]
        exact (extrudedBox_transverse_lower movie start height B normal).symm
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [extrudedBox_transverse_lower]
        rfl
    · by_cases hj : j = support
      · subst j
        rw [extrudedBox_normal_upper]
        rw [show D4.upper support = B.upper normal from extrudedBox_transverse_upper movie start height B normal]
        dsimp only [s]
        omega
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [extrudedBox_transverse_upper]
        rfl
  obtain ⟨Q, _, hEnd, hWidth, _, hSub, hTile, hCharge⟩ :=
    hFill support transport D (fun _ => gap) s L hLength hFit hMargins
  have hFull : extrudedRegion support s L D.finsetCells = extrudedRegion movie start height B.finsetCells := by
    rw [extrudedRegion_box, extrudedRegion_box, hCover]
  rw [hFull, extrudedRegion_box support s L Q] at hSub hTile hCharge
  refine ⟨extrudedBox support s L Q, extrudedBox_normal_lower _ _ _ _, ?_, ?_, ?_, hSub, hTile, hCharge⟩
  · rw [extrudedBox_normal_upper]
    dsimp only [s]
    omega
  · rw [← hAxis, extrudedBox_transverse_upper, hEnd, hTop]
  · intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
    obtain ⟨hlo, hhi⟩ := hWidth k
    have hc := Int.ofNat_lt.mpr hC
    omega

/-- The bounded geometric output needed from an auxiliary positive
movie. It records whole primitives, including crossing carriers. -/
structure AuxiliaryBasePrimitiveCover (M minimum bound : ℕ) (V : Finset (Site 3)) where
  count : ℕ
  count_le : count ≤ bound
  box : Fin count → HalfOpenLatticeBox 3
  normal : Fin count → Fin 3
  geometry : ∀ k, AuxiliaryPeriodicPrimitive M minimum (box k) (normal k)
  disjoint : Pairwise (fun k l => Disjoint (box k).finsetCells (box l).finsetCells)
  cover : (Finset.univ : Finset (Fin count)).biUnion (fun k => (box k).finsetCells) = V

/-- A bounded whole-primitive cover of the actual auxiliary region
compiles to a positive original filling through one literal common band,
leaving one rectangular top export per primitive. -/
theorem TwoAxisCondition.exists_auxiliaryBaseBandRetiling_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ (bound : ℕ) (V : Finset (Site 3))
      (cover : AuxiliaryBasePrimitiveCover M minimum bound V)
      (movie : Fin 4) (start : ℤ) (height : ℕ), minimum ≤ height →
      ∃ Q : Fin cover.count → HalfOpenLatticeBox 4,
        let full := extrudedRegion movie start height V
        let ports := (Finset.univ : Finset (Fin cover.count)).biUnion (fun k => (Q k).finsetCells)
        (∀ k, let support := movie.succAbove (cover.normal k)
          (Q k).lower support = (cover.box k).lower (cover.normal k) ∧
          (Q k).upper support = (cover.box k).upper (cover.normal k) ∧
          (Q k).upper movie = start + (height : ℤ) ∧
          ∀ j ≠ support, 0 < (Q k).upper j - (Q k).lower j ∧
            (Q k).upper j - (Q k).lower j ≤ (minimum : ℤ)) ∧
        Pairwise (fun k l => Disjoint (Q k).finsetCells (Q l).finsetCells) ∧
        ports ⊆ full ∧ FiniteRegionTiling P (full \ ports) ∧
        finiteRegionCharge P ports = finiteRegionCharge P full := by
  obtain ⟨minimum, hMin, hCompile⟩ := hP.exists_auxiliaryPrimitiveUpperRetiling_threshold_four M hM
  refine ⟨minimum, hMin, ?_⟩
  intro bound V cover movie start height hHeight
  have hEach (k : Fin cover.count) :=
    hCompile (cover.box k) (cover.normal k) movie start height (cover.geometry k) hHeight
  choose Q hQ using hEach
  let I : Finset (Fin cover.count) := Finset.univ
  let full (k : Fin cover.count) := extrudedRegion movie start height (cover.box k).finsetCells
  let reserve (k : Fin cover.count) := (Q k).finsetCells
  let box := extrudedRegion movie start height V
  let ports := I.biUnion reserve
  have hCover : I.biUnion full = box := by
    change I.biUnion (fun k => extrudedRegion movie start height (cover.box k).finsetCells) =
      extrudedRegion movie start height V
    rw [← extrudedRegion_biUnion, cover.cover]
  have hDisj : Pairwise (fun k l => Disjoint (full k) (full l)) :=
    fun _ _ he => extrudedRegion_disjoint movie start height (cover.disjoint he)
  have hSub (k : Fin cover.count) : reserve k ⊆ full k := (hQ k).2.2.2.2.1
  have hPorts : Pairwise (fun k l => Disjoint (reserve k) (reserve l)) :=
    fun k l hne => (hDisj hne).mono (hSub k) (hSub l)
  have hIn : ports ⊆ box := by
    rw [← hCover]
    intro u hu
    obtain ⟨k, hk, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨k, hk, hSub k hu⟩
  have hSplit : I.biUnion (fun k => full k \ reserve k) = box \ ports := by
    rw [← hCover]
    ext u
    simp only [ports, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨k, hk, hu, hNot⟩
      refine ⟨⟨k, hk, hu⟩, ?_⟩
      rintro ⟨j, hj, hr⟩
      by_cases he : k = j
      · subst j
        exact hNot hr
      · exact Finset.disjoint_left.mp (hDisj he) hu (hSub j hr)
    · rintro ⟨⟨k, hk, hu⟩, hn⟩
      exact ⟨k, hk, hu, fun h => hn ⟨k, hk, h⟩⟩
  have hTile : FiniteRegionTiling P (box \ ports) := by
    rw [← hSplit]
    apply FiniteRegionTiling.biUnion
    · intro k _ l _ he
      exact (hDisj he).mono Finset.sdiff_subset Finset.sdiff_subset
    · exact fun k _ => (hQ k).2.2.2.2.2.1
  have hCharge := finiteRegionCharge_sdiff_of_subset P box ports hIn
  rw [hTile.charge_eq_zero] at hCharge
  refine ⟨Q, ?_, hPorts, hIn, hTile, (sub_eq_zero.mp hCharge.symm).symm⟩
  intro k
  exact ⟨(hQ k).1, (hQ k).2.1, (hQ k).2.2.1, (hQ k).2.2.2.1⟩

end ContinuousRectangleTilings

