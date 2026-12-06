import Theorems.RectangleTilingsConstructedRegularEventAtlas
import Theorems.RectangleTilingsLiteralLeadAtlas
import Theorems.RectangleTilingsOrientedPaddedWideGuards

/-! Bound the real receiver registry before allocating its final lead rays. -/
set_option autoImplicit false
set_option maxHeartbeats 5300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The halo bound depends on the native transit and landing budgets.
The length of the later outer lead is entirely separate. -/
theorem nativeReceiverHalo_width_bound
    (R : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (rawWidth margin M travel aperture mesh : ℕ)
    (hRaw : ∀ j, f j ≤ rawWidth) (hL : ∀ j, L j ≤ f j + margin + M)
    (hR : ∀ j, R.upper j - R.lower j ≤ (openCornerReach f L j : ℤ) +
      (travel : ℤ) + 2 * (aperture : ℤ) + 2 * (mesh : ℤ)) :
    ∀ j, (paletteHalo R 1).upper j - (paletteHalo R 1).lower j ≤
      ((2 * rawWidth + margin + M + travel + 2 * aperture + 2 * mesh + 2 : ℕ) : ℤ) := by
  intro j
  have hReach : openCornerReach f L j ≤ 2 * rawWidth + margin + M := by
    fin_cases j
    · have hf := hRaw 0
      have hl := hL 0
      change L 0 ≤ _
      omega
    · have hf := hRaw 1
      have hl := hL 1
      change L 1 + f 1 ≤ _
      omega
    · have hf := hRaw 2
      have hl := hL 2
      change L 2 ≤ _
      omega
  have ha := Int.ofNat_le.mpr hReach
  have hr := hR j
  simp only [paletteHalo, Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  omega

/-- A coarse stationary ban is represented by its exact fine label
when choosing the native departure. This does not increase its count. -/
theorem wideNativeStationaryBans_compatible {ρ : Type} (O : Finset ρ)
    (B : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3) (T enlargement bound : ℕ)
    (hShort : ∀ r ∈ O, ∀ j ≠ long r, (B r).upper j - (B r).lower j ≤ (bound : ℤ)) :
    let mesh := wideNativeGridScale T enlargement
    let blocked (j : Fin 3) := (stationaryLeadBans O B long mesh j).image (wideNativeFineLabel enlargement)
    (∀ j, (blocked j).card ≤ O.card * bound) ∧
    ∀ (j : Fin 3) (q p : ℤ), p = wideNativeFineLabel enlargement q → p ∉ blocked j →
      q ∉ stationaryLeadBans O B long mesh j := by
  classical
  intro mesh blocked
  constructor
  · intro j
    refine (Finset.card_image_le (f := wideNativeFineLabel enlargement)).trans ?_
    exact stationaryLeadBans_card O B long mesh bound hShort j
  · intro j q p hp hn hq
    exact hn (Finset.mem_image.mpr ⟨q, hq, hp.symm⟩)

/-- The actual tangential labels already leave ambient space for the
late comb. The original placement can pay that space by lengthening its
native reach, without changing the fine aperture or the output width. -/
theorem FixedApertureBentExit.coarseRoom_tangentInset
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (B R G : HalfOpenLatticeBox 3) (q : Site 3) (enlargement aperture : ℕ) (plane inset : ℤ)
    (hAxis : axis ≠ 2) (hF : F.IsNestedIn B) (hRG : R.IsNestedIn G)
    (hFine : ∀ j ≠ (2 : Fin 3), X.far j = wideNativeFineLabel enlargement (q j)) :
    let mesh := wideNativeGridScale T enlargement
    let wing := wideNativeGridWing T enlargement
    let D := placedGridRoom mesh q
    (∀ j ≠ (2 : Fin 3), R.lower j ≤ D.lower j ∧ D.upper j ≤ R.upper j) →
    (∀ j ≠ (2 : Fin 3), if s j then B.lower j + inset ≤ G.lower j else G.upper j + inset ≤ B.upper j) →
    (∀ j ≠ (2 : Fin 3), let r := (openCornerReach f L j : ℤ)
      let z := if j = axis then r + (X.native.span : ℤ) else cut + X.turn
      r + (aperture : ℤ) + wing ≤ z + T ∧ inset + mesh ≤ r + (aperture : ℤ)) →
    ∀ j ≠ (2 : Fin 3), B.lower j + inset ≤ D.lower j ∧ D.upper j + inset ≤ B.upper j := by
  intro mesh wing D hFit hAway hAmount j hj
  let a := openCornerAnchor F s
  let A := nativeLandingRoom R T wing X.far (s 2) plane
  let z := if j = axis then (openCornerReach f L j : ℤ) + X.native.span else cut + X.turn
  obtain ⟨hlo, hup⟩ := nativeLandingRoom_wideGrid_tangent R T enlargement X.far q (s 2) plane j hj (hFine j hj)
  change A.lower j = (placedGridCore mesh q).lower j at hlo
  change A.upper j = (placedGridCore mesh q).upper j at hup
  have hl : A.lower j = D.lower j + (mesh : ℤ) := by
    rw [hlo]
    rfl
  have hu : A.upper j + (mesh : ℤ) = D.upper j := by
    rw [hup]
    simp [D, placedGridCore, placedGridRoom]
    omega
  have he := X.farRoom_outward_near hAxis j hj
  change (if s j then (placedGridRoom T X.far).upper j = a j - z
    else (placedGridRoom T X.far).lower j = a j + z) at he
  have hi := hAmount j hj
  change (openCornerReach f L j : ℤ) + aperture + wing ≤ z + T ∧
    inset + mesh ≤ (openCornerReach f L j : ℤ) + aperture at hi
  have hD := hFit j hj
  have hG := hRG j
  have hFb := hF j
  have hFa := hAway j hj
  cases hs : s j
  · simp only [hs, Bool.false_eq_true, if_false] at he hFa
    have hA : A.lower j = a j + z + (T : ℤ) - (wing : ℤ) := by
      simp only [A, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore]
      change X.far j * gridPitch T = a j + z at he
      omega
    have ha : a j = F.lower j := by simp [a, openCornerAnchor, hs]
    exact ⟨by omega, by omega⟩
  · simp only [hs, if_true] at he hFa
    have hA : A.upper j = a j - z - (T : ℤ) + (wing : ℤ) := by
      simp only [A, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore]
      change X.far j * gridPitch T + 3 * (T : ℤ) = a j - z at he
      omega
    have ha : a j = F.upper j := by simp [a, openCornerAnchor, hs]
    exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings

