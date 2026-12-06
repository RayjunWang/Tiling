import Theorems.RectangleTilingsActualGroupedBlockData
import Theorems.RectangleTilingsPhaseMovieFirstProjection
import Theorems.RectangleTilingsProjectedGroupedSourceGuards

/-! Exact late frame guards on a common actual normal slice. Projection
and coordinate ordering preserve the supplied physical guard; they do
not enlarge an early source separation. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.SeparatedBy.phaseLateral_of_common_axis
    {A B : HalfOpenLatticeBox 3} {axis : Fin 3} {gap : ℤ}
    (h : A.SeparatedBy B gap) (hGap : 0 ≤ gap) (z : ℤ)
    (hA : A.lower axis ≤ z ∧ z < A.upper axis)
    (hB : B.lower axis ≤ z ∧ z < B.upper axis) (f : Fin 2 ≃ Fin 2) :
    (phaseLateralBox A axis f).SeparatedBy (phaseLateralBox B axis f) gap := by
  exact (h.projected_of_common_coordinate hGap z hA hB).reindex f

theorem phaseLateralBox_eq_stationary_tail (movie : Fin 4) (axis : Fin 3)
    (e : Fin 3 ≃ Fin 3) (hMovie : (movie.succAbove axis).succAbove (e 0) = movie)
    (time : ℤ) (height : ℕ) (B : HalfOpenLatticeBox 3) :
    tailLatticeBox ((projectedLatticeBox (extrudedBox movie time height B) (movie.succAbove axis)).reindex e) =
      phaseLateralBox B axis (phaseLateralEquiv movie axis e hMovie) := by
  rw [projected_stationary_phase_movieFirst movie axis e hMovie time height B]
  rfl

theorem actual_activePhaseFrameGuards {ν ε σ : Type}
    (N : Finset ν) (E : Finset ε) (G : Finset σ)
    (W : ν → HalfOpenLatticeBox 3) (foreign : ε → HalfOpenLatticeBox 3)
    (frame : σ → HalfOpenLatticeBox 3) (upper : σ → Bool)
    (axis : Fin 3) (z : ℤ) (C mesh : ℕ) (f : Fin 2 ≃ Fin 2)
    (hW : ∀ p ∈ N, (W p).lower axis ≤ z ∧ z < (W p).upper axis)
    (hE : ∀ p ∈ E, (foreign p).lower axis ≤ z ∧ z < (foreign p).upper axis)
    (hG : ∀ p ∈ G, (frame p).lower axis ≤ z ∧ z < (frame p).upper axis)
    (hPair : (G : Set σ).Pairwise fun p q => upper p = upper q →
      (frame p).SeparatedBy (frame q) (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1))
    (hForeign : ∀ p ∈ G, ∀ q ∈ E,
      (frame p).SeparatedBy (foreign q) (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1))
    (hNative : ∀ p ∈ G, ∀ q ∈ N,
      (frame p).SeparatedBy (W q) (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1)) :
    ((G : Set σ).Pairwise fun p q => upper p = upper q →
      (phaseLateralBox (frame p) axis f).SeparatedBy (phaseLateralBox (frame q) axis f)
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1)) ∧
    (∀ p ∈ G, ∀ q ∈ E,
      (phaseLateralBox (frame p) axis f).SeparatedBy (phaseLateralBox (foreign q) axis f)
        (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1)) ∧
    (∀ p ∈ G, ∀ q ∈ N,
      (phaseLateralBox (frame p) axis f).SeparatedBy (phaseLateralBox (W q) axis f)
        (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq hne hSide
    exact (hPair hp hq hne hSide).phaseLateral_of_common_axis (by positivity) z (hG p hp) (hG q hq) f
  · intro p hp q hq
    exact (hForeign p hp q hq).phaseLateral_of_common_axis (by positivity) z (hG p hp) (hE q hq) f
  · intro p hp q hq
    exact (hNative p hp q hq).phaseLateral_of_common_axis (by positivity) z (hG p hp) (hW q hq) f

end ContinuousRectangleTilings
