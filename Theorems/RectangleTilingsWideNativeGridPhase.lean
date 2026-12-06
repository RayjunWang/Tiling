import Theorems.RectangleTilingsNativeLandingRooms
import Theorems.RectangleTilingsPositiveAnnulus

/-! Widen a fixed-aperture native exit onto an exact late regular mesh. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

def wideNativeGridScale (T enlargement : ℕ) : ℕ := (8 * enlargement + 1) * T

def wideNativeGridWing (T enlargement : ℕ) : ℕ := (4 * enlargement) * T

def wideNativeFineLabel (enlargement : ℕ) (coarse : ℤ) : ℤ :=
  (8 * (enlargement : ℤ) + 1) * coarse + 3 * (enlargement : ℤ)

theorem wideNativeGridScale_ge (T enlargement : ℕ) : T ≤ wideNativeGridScale T enlargement := by
  simpa [wideNativeGridScale] using Nat.mul_le_mul_right T (Nat.le_add_left 1 (8 * enlargement))

theorem wideNativeGridScale_period {M T : ℕ} (enlargement : ℕ) (hM : M ∣ T) :
    M ∣ wideNativeGridScale T enlargement :=
  hM.trans (dvd_mul_left T _)

theorem wideNativeGridWing_period {M T : ℕ} (enlargement : ℕ) (hM : M ∣ T) :
    M ∣ wideNativeGridWing T enlargement :=
  hM.trans (dvd_mul_left T _)

/-- Each widened native cross section is exactly one coarse core
cross section, including the endpoint phases on both tangent axes. -/
theorem nativeLandingRoom_wideGrid_tangent (R : HalfOpenLatticeBox 3)
    (T enlargement : ℕ) (fine coarse : Site 3) (reflected : Bool) (cut : ℤ)
    (j : Fin 3) (hj : j ≠ 2) (hLabel : fine j = wideNativeFineLabel enlargement (coarse j)) :
    let B := nativeLandingRoom R T (wideNativeGridWing T enlargement) fine reflected cut
    let C := placedGridCore (wideNativeGridScale T enlargement) coarse
    B.lower j = C.lower j ∧ B.upper j = C.upper j := by
  intro B C
  constructor <;>
    simp only [B, C, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
      placedGridCore, hLabel, wideNativeFineLabel, wideNativeGridWing, wideNativeGridScale, gridPitch,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] <;> ring

private theorem wideNativeFineRoom_endpoints (T enlargement : ℕ) (fine : Site 3) (coarse : ℤ)
    (j : Fin 3) (h : fine j = wideNativeFineLabel enlargement coarse) :
    (placedGridRoom T fine).lower j =
        (gridPitch (wideNativeGridScale T enlargement)) * coarse + (12 * (enlargement : ℤ)) * T ∧
      (placedGridRoom T fine).upper j =
        (gridPitch (wideNativeGridScale T enlargement)) * coarse + (12 * (enlargement : ℤ)) * T + 3 * (T : ℤ) := by
  constructor <;>
    simp only [placedGridRoom, gridPitch, h, wideNativeFineLabel, wideNativeGridScale,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] <;> ring

/-- One period of outward room suffices to hit the exact late mesh.
The returned integer is the actual coordinate of an outward fine
room side, measured in the original native orientation. -/
theorem exists_wideNativeFineRoom_outward (T enlargement : ℕ) (hT : 0 < T)
    (anchor minimum : ℤ) (reflected : Bool) :
    ∃ (coarse coordinate : ℤ), minimum ≤ coordinate ∧
      coordinate < minimum + gridPitch (wideNativeGridScale T enlargement) ∧
      ∀ (fine : Site 3) (j : Fin 3), fine j = wideNativeFineLabel enlargement coarse →
        (if reflected then (placedGridRoom T fine).upper j = anchor - coordinate
          else (placedGridRoom T fine).lower j = anchor + coordinate) := by
  let M := 4 * wideNativeGridScale T enlargement
  have hM : 0 < M := Nat.mul_pos (by decide) (hT.trans_le (wideNativeGridScale_ge T enlargement))
  have hPitch : (M : ℤ) = gridPitch (wideNativeGridScale T enlargement) := by simp [M, gridPitch]
  let shift : ℤ := (12 * (enlargement : ℤ)) * T + if reflected then 3 * (T : ℤ) else 0
  let phase : ℤ := if reflected then anchor - shift else shift - anchor
  obtain ⟨⟨q, hq⟩, hlo, hhi⟩ := roundUpMultiple_spec hM (minimum - phase)
  let coord := roundUpMultiple M (minimum - phase) + phase
  refine ⟨if reflected then -q else q, coord, ?_, ?_, ?_⟩
  · dsimp only [coord]
    omega
  · dsimp only [coord]
    omega
  · intro fine j hj
    obtain ⟨hLow, hUp⟩ := wideNativeFineRoom_endpoints T enlargement fine _ j hj
    have hCoord : coord = (M : ℤ) * q + phase := congrArg (· + phase) hq
    cases reflected with
    | false =>
      change (placedGridRoom T fine).lower j = anchor + coord
      change (placedGridRoom T fine).lower j =
        gridPitch (wideNativeGridScale T enlargement) * q + 12 * (enlargement : ℤ) * T at hLow
      rw [← hPitch] at hLow
      simp only [phase, shift, Bool.false_eq_true, if_false, add_zero] at hCoord
      omega
    | true =>
      change (placedGridRoom T fine).upper j = anchor - coord
      change (placedGridRoom T fine).upper j =
        gridPitch (wideNativeGridScale T enlargement) * (-q) + 12 * (enlargement : ℤ) * T + 3 * (T : ℤ) at hUp
      rw [← hPitch, mul_neg] at hUp
      simp only [phase, shift, if_true] at hCoord
      omega

/-- The outward fine room can also avoid a finite list of actual fine
labels. The cost is one late pitch for each candidate, independent of
the original native aperture. -/
theorem exists_wideNativeFineRoom_outward_avoiding (T enlargement : ℕ) (hT : 0 < T)
    (anchor minimum : ℤ) (reflected : Bool) (banned : Finset ℤ) :
    ∃ (coarse coordinate : ℤ), wideNativeFineLabel enlargement coarse ∉ banned ∧ minimum ≤ coordinate ∧
      coordinate < minimum + ((banned.card : ℤ) + 1) * gridPitch (wideNativeGridScale T enlargement) ∧
      ∀ (fine : Site 3) (j : Fin 3), fine j = wideNativeFineLabel enlargement coarse →
        (if reflected then (placedGridRoom T fine).upper j = anchor - coordinate
          else (placedGridRoom T fine).lower j = anchor + coordinate) := by
  obtain ⟨q, z, hMin, hHigh, hRoom⟩ := exists_wideNativeFineRoom_outward T enlargement hT anchor minimum reflected
  let pitch := gridPitch (wideNativeGridScale T enlargement)
  let trial (k : ℕ) : ℤ := if reflected then q - (k : ℤ) else q + (k : ℤ)
  let fine (k : ℕ) := wideNativeFineLabel enlargement (trial k)
  have hTrial : Function.Injective trial := by
    intro k l h
    cases reflected <;> simp [trial] at h <;> exact h
  have hFine : Function.Injective fine := by
    intro k l h
    apply hTrial
    have he : (8 * (enlargement : ℤ) + 1) * trial k =
        (8 * (enlargement : ℤ) + 1) * trial l := by
      exact add_right_cancel h
    exact mul_left_cancel₀ (by positivity) he
  let candidate := (Finset.range (banned.card + 1)).image fine
  have hCard : candidate.card = banned.card + 1 := by
    rw [show candidate = _ from rfl, Finset.card_image_of_injective _ hFine, Finset.card_range]
  have hPick : ∃ r ∈ candidate, r ∉ banned := by
    by_contra! h
    have he := Finset.card_le_card (show candidate ⊆ banned from fun r hr => h r hr)
    omega
  obtain ⟨r, hr, hn⟩ := hPick
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
  have hk' : k ≤ banned.card := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hPitch : 0 < pitch := by
    have h := Int.natCast_pos.mpr (hT.trans_le (wideNativeGridScale_ge T enlargement))
    simp [pitch, gridPitch]
    omega
  let coord := z + (k : ℤ) * pitch
  refine ⟨trial k, coord, hn, ?_, ?_, ?_⟩
  · exact hMin.trans (le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) hPitch.le))
  · have hm := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hk') hPitch.le
    change z < minimum + pitch at hHigh
    change z + (k : ℤ) * pitch < minimum + ((banned.card : ℤ) + 1) * pitch
    rw [add_mul, one_mul]
    omega
  · intro far j hf
    let first : Site 3 := fun _ => wideNativeFineLabel enlargement q
    have hBase := hRoom first j rfl
    obtain ⟨hL₁, hU₁⟩ := wideNativeFineRoom_endpoints T enlargement far (trial k) j hf
    obtain ⟨hL₀, hU₀⟩ := wideNativeFineRoom_endpoints T enlargement first q j rfl
    change (placedGridRoom T far).lower j = pitch * trial k + _ at hL₁
    change (placedGridRoom T far).upper j = pitch * trial k + _ + _ at hU₁
    change (placedGridRoom T first).lower j = pitch * q + _ at hL₀
    change (placedGridRoom T first).upper j = pitch * q + _ + _ at hU₀
    cases reflected with
    | false =>
      change (placedGridRoom T first).lower j = anchor + z at hBase
      change (placedGridRoom T far).lower j = anchor + coord
      simp only [trial, Bool.false_eq_true, if_false, mul_add, coord] at hL₁ ⊢
      rw [mul_comm (k : ℤ) pitch]
      omega
    | true =>
      change (placedGridRoom T first).upper j = anchor - z at hBase
      change (placedGridRoom T far).upper j = anchor - coord
      simp only [trial, if_true, mul_sub, coord] at hU₁ ⊢
      rw [mul_comm (k : ℤ) pitch]
      omega

/-- A literal late corridor with the coarse-core tangent rectangle
can join the widened native core along its actual far plane. -/
theorem nativeLandingRoom_joins_wideGrid {R B : HalfOpenLatticeBox 3}
    (T enlargement : ℕ) (fine coarse : Site 3) (reflected : Bool) (cut : ℤ)
    (hLabel : ∀ j ≠ (2 : Fin 3), fine j = wideNativeFineLabel enlargement (coarse j))
    (hTangent : ∀ j ≠ (2 : Fin 3),
      B.lower j = (placedGridCore (wideNativeGridScale T enlargement) coarse).lower j ∧
      B.upper j = (placedGridCore (wideNativeGridScale T enlargement) coarse).upper j)
    (hPlane : if reflected then B.upper 2 = R.lower 2 else R.upper 2 = B.lower 2) :
    FatRectangularFaceAdjacent (wideNativeGridScale T enlargement : ℤ)
      (nativeLandingRoom R T (wideNativeGridWing T enlargement) fine reflected cut) B := by
  let A := nativeLandingRoom R T (wideNativeGridWing T enlargement) fine reflected cut
  refine ⟨2, ?_, ?_⟩
  · cases reflected
    · exact Or.inl (by simpa [A, nativeLandingRoom, HalfOpenLatticeBox.axisSlab] using hPlane)
    · exact Or.inr (by simpa [A, nativeLandingRoom, HalfOpenLatticeBox.axisSlab] using hPlane)
  · intro j hj
    obtain ⟨hl, hu⟩ := nativeLandingRoom_wideGrid_tangent R T enlargement fine coarse reflected cut j hj (hLabel j hj)
    have heL : A.lower j = B.lower j := hl.trans (hTangent j hj).1.symm
    have heU : A.upper j = B.upper j := hu.trans (hTangent j hj).2.symm
    rw [← heL, ← heU, min_self, max_self]
    change (wideNativeGridScale T enlargement : ℤ) ≤ A.upper j - A.lower j
    rw [hu, hl]
    simp [placedGridCore]
    omega

end ContinuousRectangleTilings
