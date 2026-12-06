import Theorems.RectangleTilingsSharedWindowPlaneGrid
import Theorems.RectangleTilingsPhaseMovieFirstProjection
import Theorems.RectangleTilingsLiteralGroupedPhaseSolver

/-! Choose the same literal grid in the original base coordinates and
the projected movie-first chart. Its phase is fixed by the two original
terminal windows before any stationary catalogue is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem exists_singleMove_originalBaseGrid
    (period gridMesh bound depth : ℕ) (hPeriod : 0 < period)
    (hGrid : twoWindowGridPhaseWidth period bound depth ≤ gridMesh)
    (movie : Fin 4) (axis : Fin 3) (A source destination : HalfOpenLatticeBox 3)
    (residue : Site 3)
    (hSpan : ∀ j ≠ axis, (gridMesh : ℤ) ≤ A.upper j - A.lower j)
    (hWidth : ∀ b : Bool, let R := if b then destination else source
      ∀ j ≠ axis, R.upper j - R.lower j ≤ (bound : ℤ))
    (hWalls : ∀ b : Bool, let R := if b then destination else source
      ∀ j ≠ axis, A.lower j + (depth : ℤ) ≤ R.lower j ∧ R.upper j + (depth : ℤ) ≤ A.upper j) :
    let e := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis e (phaseMovieFirstEquiv_spec movie axis)
    let B := phaseLateralBox A axis f
    ∃ planePhase : Site 2, ∃ basePhase : Site 3,
      (∀ j : Fin 2, basePhase (axis.succAbove (f j)) = planePhase j) ∧
      (∀ j ≠ axis, 0 ≤ basePhase j ∧ basePhase j < (gridMesh : ℤ) ∧
        basePhase j ≡ residue j [ZMOD (period : ℤ)]) ∧
      (∀ b : Bool, let R := if b then destination else source
        ∀ j ≠ axis, ∀ cut, cut ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) gridMesh →
          cut ≤ R.lower j - (depth : ℤ) ∨ R.upper j + (depth : ℤ) ≤ cut) ∧
      (∀ X : HalfOpenLatticeBox 3, ∀ j : Fin 2,
        let k := axis.succAbove (f j)
        let cuts := wallTrimmedGridCuts (B.lower j) (B.upper j) (planePhase j) gridMesh
        ((phaseLateralBox X axis f).lower j ∈ cuts ↔
          X.lower k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (basePhase k) gridMesh) ∧
        ((phaseLateralBox X axis f).upper j ∈ cuts ↔
          X.upper k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (basePhase k) gridMesh)) := by
  intro e f B
  let R (b : Bool) := if b then destination else source
  let windows (b : Bool) := phaseLateralBox (R b) axis f
  let τ (j : Fin 2) := residue (axis.succAbove (f j))
  obtain ⟨phase, hPhase, _, _, hAvoid⟩ := exists_sharedWindowPlaneGrid period gridMesh bound depth hPeriod hGrid
    B windows τ (fun j => hSpan _ (Fin.succAbove_ne _ _))
    (fun b j => hWidth b _ (Fin.succAbove_ne _ _))
    (fun b j => hWalls b _ (Fin.succAbove_ne _ _))
  let base := Fin.insertNth (α := fun _ : Fin 3 => ℤ) axis 0 (fun j => phase (f.symm j))
  have hBase (j : Fin 2) : base (axis.succAbove (f j)) = phase j := by
    simp only [base, Fin.insertNth_apply_succAbove, Equiv.symm_apply_apply]
  refine ⟨phase, base, hBase, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    let l := f.symm k
    have h := hPhase l
    have he : f l = k := f.apply_symm_apply k
    change 0 ≤ phase l ∧ phase l < (gridMesh : ℤ) ∧ phase l ≡ residue (axis.succAbove (f l)) [ZMOD (period : ℤ)] at h
    have eq := hBase l
    rw [he] at h eq
    rw [eq]
    exact h
  · intro b U j hj cut h
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    let l := f.symm k
    have he : f l = k := f.apply_symm_apply k
    have hg := hBase l
    rw [he] at hg
    rw [hg] at h
    have h' : cut ∈ wallTrimmedGridCuts (B.lower l) (B.upper l) (phase l) gridMesh := by
      change cut ∈ wallTrimmedGridCuts (A.lower (axis.succAbove (f l))) (A.upper (axis.succAbove (f l)))
        (phase l) gridMesh
      rw [he]
      exact h
    have read := hAvoid b l cut h'
    change cut ≤ (R b).lower (axis.succAbove (f l)) - (depth : ℤ) ∨
      (R b).upper (axis.succAbove (f l)) + (depth : ℤ) ≤ cut at read
    rw [he] at read
    exact read
  · intro X j k cuts
    have hg : base k = phase j := hBase j
    rw [hg]
    exact ⟨Iff.rfl, Iff.rfl⟩

end ContinuousRectangleTilings
