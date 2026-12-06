import Theorems.RectangleTilingsSpacedEnclosureCapCore

/-! Capacities precede the ordinary mesh. The late spatial budget uses
only fixed counts and widths from the common outside plan. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

def capWideLevelBound (capCount arrayCount : ℕ) : ℕ :=
  2 * (capCount + arrayCount) + 2

def capWideChartFat (M : ℕ+) (capCount arrayCount : ℕ) : ℕ :=
  (exists_uniform_wideCapCoreFromEnclosureRoster_with_cut_gaps M (capWideLevelBound capCount arrayCount)).choose

def capWideCoreCount (M : ℕ+) (capCount arrayCount : ℕ) : ℕ :=
  (exists_uniform_wideCapCoreFromEnclosureRoster_with_cut_gaps M (capWideLevelBound capCount arrayCount)).choose_spec.choose

def capWidePortCount (M : ℕ+) (capCount arrayCount : ℕ) : ℕ :=
  2 * capWideCoreCount M capCount arrayCount + 6 * (capCount + arrayCount)

structure CapWideLayout where
  pairGap : ℕ
  coreWidth : ℕ
  stride : ℕ
  spacing : ℕ
  collarMargin : ℕ
  reach : ℕ
  arrayGap : ℕ

def CapWideLayout.choose (M : ℕ+)
    (cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor : ℕ) :
    CapWideLayout :=
  let pairGap := max (max guard (1 + 8 * mesh)) shoulderFloor
  let coreWidth := max far (2 * max cutoff pairGap + 2 * cutoff + (M : ℕ) +
    endpointAvoidanceWidth portCount M (pairGap + cutoff + (M : ℕ)))
  let stride := 1 + (M : ℕ) * coreWidth
  let spacing := stride * (capWideChartFat M capCount arrayCount + (M : ℕ))
  let collarMargin := max shoulderFloor
    (3 * max (max (max pairGap space) cutoff) far + 4 * cutoff + 4 * (M : ℕ))
  let reach := collarMargin + endpointAvoidanceWidth (capWideLevelBound capCount arrayCount) M spacing
  let arrayGap := 2 * reach + max baseArrayGap (pairGap + 1)
  ⟨pairGap, coreWidth, stride, spacing, collarMargin, reach, arrayGap⟩


theorem CapWideLayout.choose_core_bounds (M : ℕ+)
    (cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor : ℕ) :
    let L := CapWideLayout.choose M cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor
    guard ≤ L.pairGap ∧ 1 + 8 * mesh ≤ L.pairGap ∧
      0 < L.coreWidth ∧ 1 ≤ L.stride ∧ L.coreWidth ≤ L.stride ∧
      (M : ℤ) ∣ (L.stride : ℤ) - 1 ∧
      L.stride * (capWideChartFat M capCount arrayCount + (M : ℕ)) = L.spacing ∧
      2 * L.reach + baseArrayGap ≤ L.arrayGap := by
  intro L
  let g := max (max guard (1 + 8 * mesh)) shoulderFloor
  let window := 2 * max cutoff g + 2 * cutoff + (M : ℕ) +
    endpointAvoidanceWidth portCount M (g + cutoff + (M : ℕ))
  let w := max far window
  have hw : w ≤ (M : ℕ) * w := Nat.le_mul_of_pos_left _ M.pos
  refine ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    ?_, ?_, ?_, ?_, rfl, ?_⟩
  · change 0 < w
    have hm := M.pos
    apply lt_of_lt_of_le _ (le_max_right far window)
    dsimp only [window]
    omega
  · exact Nat.le_add_right _ _
  · exact hw.trans (Nat.le_add_left _ _)
  · change (M : ℤ) ∣ ((1 + (M : ℕ) * w : ℕ) : ℤ) - 1
    push_cast
    rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  · exact Nat.add_le_add_left (le_max_left _ _) _

theorem CapWideLayout.choose_collar_bounds (M : ℕ+)
    (cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor : ℕ) :
    let L := CapWideLayout.choose M cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor
    space ≤ L.collarMargin ∧ far ≤ L.collarMargin ∧
      3 * max L.pairGap cutoff + 4 * cutoff + 4 * (M : ℕ) ≤ L.collarMargin := by
  intro L
  let g := max (max guard (1 + 8 * mesh)) shoulderFloor
  let k := max (max (max g space) cutoff) far
  have hSpace : space ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hFar : far ≤ k := le_max_right _ _
  have hCutoff : cutoff ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hGap : g ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hBound : 3 * k + 4 * cutoff + 4 * (M : ℕ) ≤ L.collarMargin := le_max_right _ _
  refine ⟨?_, ?_, ?_⟩
  · exact (show space ≤ 3 * k + 4 * cutoff + 4 * (M : ℕ) by omega).trans hBound
  · exact (show far ≤ 3 * k + 4 * cutoff + 4 * (M : ℕ) by omega).trans hBound
  · exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (max_le hGap hCutoff)) _) _).trans hBound

theorem CapWideLayout.choose_interface_bounds (M : ℕ+)
    (cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor : ℕ) :
    let L := CapWideLayout.choose M cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor
    far ≤ L.coreWidth ∧
      2 * max cutoff L.pairGap + 2 * cutoff + (M : ℕ) +
        endpointAvoidanceWidth portCount M (L.pairGap + cutoff + (M : ℕ)) ≤ L.coreWidth ∧
      shoulderFloor ≤ L.collarMargin ∧
      3 * max (max L.pairGap space) cutoff + 4 * cutoff + 4 * (M : ℕ) ≤ L.collarMargin := by
  intro L
  exact ⟨le_max_left _ _, le_max_right _ _, le_max_left _ _,
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (le_max_left _ _)) _) _).trans
      (le_max_right _ _)⟩

theorem CapWideLayout.choose_array_pair (M : ℕ+)
    (cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor : ℕ) :
    let L := CapWideLayout.choose M cutoff guard mesh space far capCount arrayCount portCount
      (max baseArrayGap space) shoulderFloor
    2 * L.reach + max space L.pairGap ≤ L.arrayGap := by
  intro L
  apply Nat.add_le_add_left
  exact max_le ((le_max_right _ _).trans (le_max_left _ _))
    ((Nat.le_succ _).trans (le_max_right _ _))

theorem CapWideLayout.choose_reach_bounds (M : ℕ+)
    (cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor : ℕ) :
    let L := CapWideLayout.choose M cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor
    shoulderFloor ≤ L.pairGap ∧ 3 * far + 4 * (M : ℕ) ≤ L.reach := by
  intro L
  refine ⟨le_max_right _ _, ?_⟩
  let k := max (max (max L.pairGap space) cutoff) far
  have hk : far ≤ k := le_max_right _ _
  have hMargin : 3 * k + 4 * cutoff + 4 * (M : ℕ) ≤ L.collarMargin := le_max_right _ _
  exact (show 3 * far + 4 * (M : ℕ) ≤ 3 * k + 4 * cutoff + 4 * (M : ℕ) by omega).trans
    (hMargin.trans (Nat.le_add_right _ _))

end ContinuousRectangleTilings
