import Theorems.RectangleTilingsCapLeadTopologyRegistry

/-! Registering the whole cap stem preserves the late normal lead guard.
The extra topology entry has the same normal endpoints as the old turn. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem capEscapeTopologyCell_earlier_normal_endpoints
    (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ) (height wide lead : ℕ)
    (upper lowerWall : Bool) (v : Fin 4) (hv : v ≠ 3) :
    (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).lower 0 =
      (capEscapeChainCell C q cut z height wide upper lowerWall v).lower 0 ∧
    (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).upper 0 =
      (capEscapeChainCell C q cut z height wide upper lowerWall v).upper 0 := by
  fin_cases v
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact (hv rfl).elim

theorem capEscapeLeadTail_seed_separated_from_topology_earlier
    {P : Finset (Box 3)} {M a K gap : ℕ}
    (C W : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ) (height wide lead guard : ℕ)
    (upper lowerWall : Bool)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z)
    (hLead : guard + (a * M + gap) ≤ lead)
    (X : ExteriorReceiver P M a K gap (capEscapeLeadTail q z height wide lead upper))
    (hRef : X.reflected = upper) (v : Fin 4) (hv : v ≠ 3) :
    (producerWindowSeed X W).SeparatedBy
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v) (guard : ℤ) := by
  have hb := capEscapeChainCell_normal_bounds C q cut z height wide upper lowerWall hDirection v
  rcases capEscapeTopologyCell_earlier_normal_endpoints C q cut z height wide lead upper lowerWall v hv with ⟨hl, hu⟩
  rw [← hl, ← hu] at hb
  have hg : (guard : ℤ) + ((a * M + gap : ℕ) : ℤ) ≤ lead := by exact_mod_cast hLead
  refine ⟨0, ?_⟩
  cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] at hb
  all_goals simp [producerWindowSeed, hRef, capEscapeLeadTail, tailPrismBox, Nat.cast_add, Nat.cast_mul]
  all_goals push_cast at hg
  all_goals omega

end ContinuousRectangleTilings
