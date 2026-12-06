import Theorems.RectangleTilingsSpanningDirectionalFiller
import Theorems.RectangleTilingsNetworkPrefixPositivePieces

/-! Put a primitive export at specified period-offset transverse windows. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

/-- A primitive's export can be moved inside its upper face by independently
specified period-divisible lateral offsets. The normal interval is literal. -/
theorem TwoAxisCondition.exists_primitiveExportAtWindow_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (B : HalfOpenLatticeBox 3) (normal : Fin 3) (movie : Fin 4)
      (start : ℤ) (height : ℕ) (gap : Fin 3 → ℤ),
      B.lower normal ≤ B.upper normal → ((M : ℕ) : ℤ) ∣ B.upper normal - B.lower normal →
      2 * C + (M : ℕ) ≤ height →
      (∀ j ≠ normal, (C : ℤ) ≤ gap j ∧ ((M : ℕ) : ℤ) ∣ gap j ∧
        gap j + 2 * (C : ℤ) + ((M : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
      ∃ Q : HalfOpenLatticeBox 4,
        let support := movie.succAbove normal
        let full := extrudedRegion movie start height B.finsetCells
        Q.lower support = B.lower normal ∧ Q.upper support = B.upper normal ∧
        Q.upper movie = start + (height : ℤ) ∧
        (∀ j ≠ normal, Q.lower (movie.succAbove j) - B.lower j = gap j) ∧
        (∀ j ≠ support, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
        Q.finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ Q.finsetCells) ∧
        finiteRegionCharge P Q.finsetCells = finiteRegionCharge P full := by
  obtain ⟨C, hC, fill⟩ := hP.exists_networkPrefixUpperPort_threshold_four M hM
  refine ⟨C, hC, ?_⟩
  intro B normal movie start height gap hOrdered hPeriod hTime hGap
  let support := movie.succAbove normal
  let W := extrudedBox movie start height B
  let D := projectedLatticeBox W support
  let len := (B.upper normal - B.lower normal).toNat
  have hLen : (len : ℤ) = B.upper normal - B.lower normal := Int.toNat_of_nonneg (sub_nonneg.mpr hOrdered)
  have hLDiv : (M : ℕ) ∣ len := Int.natCast_dvd_natCast.mp (by rw [hLen]; exact hPeriod)
  have hSupport : support ≠ movie := Fin.succAbove_ne movie normal
  obtain ⟨transport, hTransport⟩ := Fin.exists_succAbove_eq hSupport.symm
  have hLoT : D.lower transport = start := by
    change W.lower (support.succAbove transport) = _
    rw [hTransport, extrudedBox_normal_lower]
  have hHiT : D.upper transport = start + (height : ℤ) := by
    change W.upper (support.succAbove transport) = _
    rw [hTransport, extrudedBox_normal_upper]
  have hRead (j : Fin 3) (hj : support.succAbove j ≠ movie) :
      ∃ k : Fin 3, movie.succAbove k = support.succAbove j := Fin.exists_succAbove_eq hj
  let gap' (j : Fin 3) := if hj : support.succAbove j ≠ movie then gap ((hRead j hj).choose) else 0
  have hGap' (j : Fin 3) (hj : j ≠ transport) :
      (C : ℤ) ≤ gap' j ∧ (M : ℤ) ∣ gap' j ∧ gap' j + 2 * (C : ℤ) + (M : ℤ) ≤ D.upper j - D.lower j := by
    have he : support.succAbove j ≠ movie := fun h => hj (Fin.succAbove_right_injective (h.trans hTransport.symm))
    let k := (hRead j he).choose
    have hk : movie.succAbove k = support.succAbove j := (hRead j he).choose_spec
    have hkn : k ≠ normal := fun h => Fin.succAbove_ne support j (hk.symm.trans (congrArg movie.succAbove h))
    unfold gap'
    rw [dif_pos he]
    have hUpper : D.upper j = B.upper k := by
      change W.upper (support.succAbove j) = _
      rw [← hk, extrudedBox_transverse_upper]
    have hLower : D.lower j = B.lower k := by
      change W.lower (support.succAbove j) = _
      rw [← hk, extrudedBox_transverse_lower]
    change (C : ℤ) ≤ gap k ∧ (M : ℤ) ∣ gap k ∧
      gap k + 2 * (C : ℤ) + (M : ℤ) ≤ D.upper j - D.lower j
    rw [hUpper, hLower]
    exact hGap k hkn
  have hRoom : 2 * (C : ℤ) + (M : ℤ) ≤ D.upper transport - D.lower transport := by
    rw [hHiT, hLoT, add_sub_cancel_left]
    exact_mod_cast hTime
  obtain ⟨U, _, hEnd, hSize, hGapOut, hInside, hTile, hCharge⟩ :=
    fill support transport D gap' (B.lower normal) len hLDiv hRoom hGap'
  let Q := extrudedBox support (B.lower normal) len U
  have hCover : extrudedBox support (B.lower normal) len D = W := by
    apply extrudedBox_projected_eq_of_normal_endpoints
    · exact extrudedBox_transverse_lower movie start height B normal
    · rw [show W.upper support = B.upper normal from extrudedBox_transverse_upper movie start height B normal, hLen]
      omega
  have hFull : extrudedRegion support (B.lower normal) len D.finsetCells = extrudedRegion movie start height B.finsetCells := by
    rw [extrudedRegion_box, extrudedRegion_box, hCover]
  rw [hFull, extrudedRegion_box support (B.lower normal) len U] at hInside hTile hCharge
  refine ⟨Q, extrudedBox_normal_lower _ _ _ _, ?_, ?_, ?_, ?_, hInside, hTile, hCharge⟩
  · rw [extrudedBox_normal_upper, hLen]
    omega
  · rw [← hTransport, extrudedBox_transverse_upper, hEnd, hHiT]
  · intro k hk
    have hNot : movie.succAbove k ≠ support := fun h => hk (Fin.succAbove_right_injective h)
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hNot
    have ht : j ≠ transport := by
      intro h
      subst j
      exact Fin.succAbove_ne movie k (hj.symm.trans hTransport)
    have he : support.succAbove j ≠ movie := hj ▸ Fin.succAbove_ne movie k
    have hChoice : (hRead j he).choose = k :=
      Fin.succAbove_right_injective ((hRead j he).choose_spec.trans hj)
    have hOut := hGapOut j ht
    dsimp only [gap'] at hOut
    rw [dif_pos he, hChoice] at hOut
    change U.lower j - W.lower (support.succAbove j) = gap k at hOut
    rw [hj, extrudedBox_transverse_lower] at hOut
    rw [← hj, extrudedBox_transverse_lower]
    exact hOut
  · intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
    exact hSize k

end ContinuousRectangleTilings
