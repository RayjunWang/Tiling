import Theorems.RectangleTilingsMarkedCutClusters
import Theorems.RectangleTilingsCustomProtectedWindows

/-! The compact shoulders have uniformly bounded widths. Their actual
images grow on both sides without moving a raw track cut. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoScaleCutCompression.le_compressed {S : Finset ℤ} {M : ℕ+} {small large threshold shoulder : ℕ}
    (C : TwoScaleCutCompression S M small large threshold shoulder) {u v : ℤ}
    (hu : u ∈ S) (hv : v ∈ S) (h : u ≤ v) : C.compressed u ≤ C.compressed v := by
  have h' := (C.distances u hu v hv h).1
  have hSmall : (0 : ℤ) ≤ small := Int.natCast_nonneg _
  omega

structure CountedTrackShoulder {S : Finset ℤ} {M : ℕ+} {small large threshold shoulder : ℕ}
    (C : TwoScaleCutCompression S M small large threshold shoulder) (padding : ℕ) (u v : ℤ) where
  cluster : MarkedCutCluster S threshold u v
  lower : ℤ
  upper : ℤ
  lowerOffset : (padding : ℤ) ≤ C.compressed cluster.lower - lower ∧
    C.compressed cluster.lower - lower < (padding : ℤ) + M
  upperOffset : (padding : ℤ) ≤ upper - C.compressed cluster.upper ∧
    upper - C.compressed cluster.upper < (padding : ℤ) + M
  lower_near : C.compressed cluster.leftBefore < lower
  upper_near : upper < C.compressed cluster.rightAfter
  lowerActual : (shoulder : ℤ) ≤ u - C.stretch lower
  upperActual : (shoulder : ℤ) ≤ C.stretch upper - v
  lowerPeriod : (M : ℤ) ∣ u - C.stretch lower
  upperPeriod : (M : ℤ) ∣ C.stretch upper - v
  width : 2 * (padding : ℤ) ≤ upper - lower ∧
    upper - lower ≤ S.card * ((small : ℤ) + M) + 2 * ((padding : ℤ) + M)

theorem MarkedCutCluster.exists_countedTrackShoulder
    {S : Finset ℤ} {M : ℕ+} {small large threshold shoulder : ℕ} {u v : ℤ}
    (E : MarkedCutCluster S threshold u v) (C : TwoScaleCutCompression S M small large threshold shoulder)
    (padding : ℕ) (hPadding : 0 < padding) (hBig : padding + (M : ℕ) ≤ large)
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v) (hSize : v - u ≤ threshold) :
    Nonempty (CountedTrackShoulder C padding u v) := by
  let leftExtra := C.compressed u - C.compressed E.lower
  let rightExtra := C.compressed E.upper - C.compressed v
  let leftWidth := roundUpMultiple (M : ℕ) (leftExtra + (padding : ℤ))
  let rightWidth := roundUpMultiple (M : ℕ) (rightExtra + (padding : ℤ))
  let lower := C.compressed u - leftWidth
  let upper := C.compressed v + rightWidth
  obtain ⟨hLeft, hLeftMin, hLeftMax⟩ := roundUpMultiple_spec M.pos (leftExtra + (padding : ℤ))
  obtain ⟨hRight, hRightMin, hRightMax⟩ := roundUpMultiple_spec M.pos (rightExtra + (padding : ℤ))
  have hLow : (padding : ℤ) ≤ C.compressed E.lower - lower ∧ C.compressed E.lower - lower < (padding : ℤ) + M := by
    dsimp [lower, leftExtra, leftWidth] at hLeftMin hLeftMax ⊢
    omega
  have hHigh : (padding : ℤ) ≤ upper - C.compressed E.upper ∧ upper - C.compressed E.upper < (padding : ℤ) + M := by
    dsimp [upper, rightExtra, rightWidth] at hRightMin hRightMax ⊢
    omega
  obtain ⟨hGapL, _, hStretchL⟩ := C.large_gap _ _ E.leftAdjacent E.leftLarge
  obtain ⟨hGapR, hStretchR, _⟩ := C.large_gap _ _ E.rightAdjacent E.rightLarge
  have hPad : (0 : ℤ) < padding := Int.natCast_pos.mpr hPadding
  have hBig' : (padding : ℤ) + (M : ℤ) ≤ large := by exact_mod_cast hBig
  have hL₀ : C.compressed E.leftBefore < lower := by omega
  have hL₁ : lower < C.compressed E.lower := by omega
  have hR₀ : C.compressed E.upper < upper := by omega
  have hR₁ : upper < C.compressed E.rightAfter := by omega
  have hXL := hStretchL lower hL₀.le hL₁
  have hXR := hStretchR upper hR₀ hR₁.le
  have hInside := C.le_compressed E.leftAdjacent.2.1 E.rightAdjacent.1 (E.lower_le.trans (huv.trans E.upper_le))
  have hWidth := E.compressed_width C hu hv huv hSize
  have hLeftPhase : (M : ℤ) ∣ u - C.stretch lower := by
    have he := (C.phase (C.compressed u)).sub (C.phase lower)
    rw [C.recovers u hu] at he
    have hEq : C.compressed u - lower = leftWidth := by dsimp only [lower]; ring
    rw [hEq] at he
    exact Int.modEq_zero_iff_dvd.mp (he.trans (Int.modEq_zero_iff_dvd.mpr hLeft))
  have hRightPhase : (M : ℤ) ∣ C.stretch upper - v := by
    have he := (C.phase upper).sub (C.phase (C.compressed v))
    rw [C.recovers v hv] at he
    have hEq : upper - C.compressed v = rightWidth := by dsimp only [upper]; ring
    rw [hEq] at he
    exact Int.modEq_zero_iff_dvd.mp (he.trans (Int.modEq_zero_iff_dvd.mpr hRight))
  have hE₁ := E.lower_le
  have hE₂ := E.upper_le
  exact ⟨⟨E, lower, upper, hLow, hHigh, hL₀, hR₁, by omega, by omega, hLeftPhase, hRightPhase, by omega, by omega⟩⟩

theorem CountedTrackShoulder.separated
    {S : Finset ℤ} {M : ℕ+} {small large threshold shoulder padding : ℕ}
    {u v u' v' : ℤ} {C : TwoScaleCutCompression S M small large threshold shoulder}
    (E : CountedTrackShoulder C padding u v) (F : CountedTrackShoulder C padding u' v')
    (hv : v ∈ S) (hu' : u' ∈ S) (hDistance : ((S.card * threshold : ℕ) : ℤ) < u' - v) :
    (large : ℤ) - 2 * ((padding : ℤ) + M) ≤ F.lower - E.upper := by
  obtain ⟨a, b, hAdj, hva, hbu, hLarge⟩ := exists_marked_latticeCut_gap S threshold v u' hv hu' hDistance
  have ha := E.cluster.upper_nearest a b hAdj hLarge hva
  have hb := F.cluster.lower_nearest a b hAdj hLarge hbu
  have ha' := C.le_compressed E.cluster.rightAdjacent.1 hAdj.1 ha
  have hb' := C.le_compressed hAdj.2.1 F.cluster.leftAdjacent.2.1 hb
  have hGap := (C.large_gap a b hAdj hLarge).1
  have hE := E.upperOffset.2
  have hF := F.lowerOffset.2
  omega

end ContinuousRectangleTilings
