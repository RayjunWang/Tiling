import Theorems.RectangleTilingsProjectedPhaseInputs

/-! Uniform finite-family thresholds can be increased before choosing
geometry. Actual inputs with larger bounds imply each axis's inputs. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedPhaseInputs

variable {κ ι : Type} {A : HalfOpenLatticeBox 3} {raw : κ → HalfOpenLatticeBox 3}
  {J I : Finset ι} {foreign : ι → HalfOpenLatticeBox 3} {normal helper : ι → Fin 3}
  {lo hi : ℤ} {grid : Site 3} {M fine physicalBound rodBound earlyGap : ℕ}
  {minimum minimum' : ℕ} {guard guard' width width' height height' : ℤ}

theorem mono_thresholds
    (X : ProjectedPhaseInputs A raw J I foreign normal helper lo hi grid M fine minimum' physicalBound rodBound earlyGap
      guard' width' height')
    (hMinimum : minimum ≤ minimum') (hGuard : guard ≤ guard') (hWidth : width ≤ width') (hHeight : height ≤ height') :
    ProjectedPhaseInputs A raw J I foreign normal helper lo hi grid M fine minimum physicalBound rodBound earlyGap
      guard width height := by
  refine ⟨X.ambientOrder, X.lower, X.upper, X.phase, hHeight.trans X.normalRoom,
    fun j => hWidth.trans (X.transverseRoom j), X.rawNest, ?_, ?_, ?_, ?_,
    X.foreignNest, X.foreignWidth, X.foreignWalls, X.continuingSub, X.continuingPeriod,
    X.continuingPair, X.continuingCuts, X.continuingCap⟩
  · intro i j
    exact ⟨(Int.ofNat_le.mpr hMinimum).trans (X.rawSize i j).1, (X.rawSize i j).2⟩
  · intro i j
    exact ⟨(X.rawWalls i j).1.imp_right (hGuard.trans ·), (X.rawWalls i j).2.imp_right (hGuard.trans ·)⟩
  · intro i j hij
    exact (X.rawPair hij).weaken_gap hGuard
  · intro i r hr
    exact (X.rawForeign i r hr).weaken_gap hGuard

end ContinuousRectangleTilings.ProjectedPhaseInputs
