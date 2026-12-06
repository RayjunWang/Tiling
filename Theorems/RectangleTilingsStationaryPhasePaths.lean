import Theorems.RectangleTilingsPhaseProjectedBoxGeometry
import Theorems.RectangleTilingsPrivateWrapperGlobalExterior

/-! Lift the actual planar exterior through the full movie interval. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem LatticeUnitAdjacent.insertNth_same {d : ℕ} {u v : Site d}
    (h : LatticeUnitAdjacent u v) (i : Fin (d + 1)) (z : ℤ) :
    LatticeUnitAdjacent (Fin.insertNth (α := fun _ => ℤ) i z u) (Fin.insertNth (α := fun _ => ℤ) i z v) := by
  obtain ⟨j, hStep, hSame⟩ := h
  refine ⟨i.succAbove j, ?_, ?_⟩
  · simpa only [Fin.insertNth_apply_succAbove] using hStep
  · intro k hk
    obtain he | ⟨t, rfl⟩ := Fin.eq_self_or_eq_succAbove i k
    · subst k
      simp only [Fin.insertNth_apply_same]
    · simpa only [Fin.insertNth_apply_succAbove] using (hSame t (fun he => hk (congrArg i.succAbove he)))

theorem regionPath_insertNth_line {d : ℕ} {U : Set (Site (d + 1))}
    (i : Fin (d + 1)) (p : Site d) (s t : ℤ) :
    let x (z : ℤ) := Fin.insertNth (α := fun _ => ℤ) i z p
    (∀ z, min s t ≤ z → z ≤ max s t → x z ∈ U) →
      RegionPath LatticeUnitAdjacent U (x s) (x t) := by
  intro x hSafe
  let C := TerminalEscapes.lineBox (x s) (x t)
  have hSub : C.cells ⊆ U := by
    intro u hu
    have hN := hu i
    change min (x s i) (x t i) ≤ u i ∧ u i < max (x s i) (x t i) + 1 at hN
    simp only [x, Fin.insertNth_apply_same] at hN
    have hU : u = x (u i) := by
      funext j
      obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
      · subst j
        simp only [x, Fin.insertNth_apply_same]
      · have hk := hu (i.succAbove k)
        change min (x s (i.succAbove k)) (x t (i.succAbove k)) ≤ u (i.succAbove k) ∧
          u (i.succAbove k) < max (x s (i.succAbove k)) (x t (i.succAbove k)) + 1 at hk
        simp only [x, Fin.insertNth_apply_succAbove, min_self, max_self] at hk ⊢
        omega
    rw [hU]
    exact hSafe _ hN.1 (by omega)
  have hP := C.unit_connected
    ((C.mem_finsetCells_iff _).mp (TerminalEscapes.line_source_mem (x s) (x t)))
    ((C.mem_finsetCells_iff _).mp (TerminalEscapes.line_target_mem (x s) (x t)))
  exact Relation.ReflTransGen.mono (fun _ _ h => ⟨hSub h.1, hSub h.2.1, h.2.2⟩) hP

theorem RegionPathConnected.insertNth_prism {d : ℕ} {V : Set (Site d)}
    (hV : RegionPathConnected LatticeUnitAdjacent V) (i : Fin (d + 1)) (lo hi : ℤ) :
    RegionPathConnected LatticeUnitAdjacent {u : Site (d + 1) | lo ≤ u i ∧ u i < hi ∧ i.removeNth u ∈ V} := by
  let U : Set (Site (d + 1)) := {u | lo ≤ u i ∧ u i < hi ∧ i.removeNth u ∈ V}
  intro u v hu hv
  let x (z : ℤ) (p : Site d) := Fin.insertNth (α := fun _ => ℤ) i z p
  have hIns (z : ℤ) (hz : lo ≤ z ∧ z < hi) (p : Site d) (hp : p ∈ V) : x z p ∈ U := by
    change lo ≤ x z p i ∧ x z p i < hi ∧ i.removeNth (x z p) ∈ V
    simpa only [x, Fin.insertNth_apply_same, Fin.removeNth_insertNth] using And.intro hz.1 (And.intro hz.2 hp)
  have hPath := hV hu.2.2 hv.2.2
  have hCross : RegionPath LatticeUnitAdjacent U (x (u i) (i.removeNth u)) (x (u i) (i.removeNth v)) := by
    apply Relation.ReflTransGen.lift (x (u i)) ?_ hPath
    intro p q hpq
    exact ⟨hIns (u i) ⟨hu.1, hu.2.1⟩ p hpq.1, hIns (u i) ⟨hu.1, hu.2.1⟩ q hpq.2.1,
      hpq.2.2.insertNth_same i (u i)⟩
  have hLine : RegionPath LatticeUnitAdjacent U (x (u i) (i.removeNth v)) (x (v i) (i.removeNth v)) := by
    apply regionPath_insertNth_line i (i.removeNth v) (u i) (v i)
    intro z hz hz'
    exact hIns z ⟨by have hl := hu.1; have hr := hv.1; omega,
      by have hl := hu.2.1; have hr := hv.2.1; omega⟩ _ hv.2.2
  have hU : x (u i) (i.removeNth u) = u := Fin.insertNth_self_removeNth _ _
  have hV' : x (v i) (i.removeNth v) = v := Fin.insertNth_self_removeNth _ _
  simpa only [hU, hV'] using hCross.trans hLine

end ContinuousRectangleTilings