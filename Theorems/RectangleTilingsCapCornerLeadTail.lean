import Theorems.RectangleTilingsCapCornerEscapeChainSeparation
import Theorems.RectangleTilingsProducerWindowGeometry

/-! Extend only the final receiver in the outgoing normal direction.
Its short sides and the other three cells are unchanged. The resulting
producer seed clears every earlier piece of its own relay by a late gap. -/

set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

def capEscapeLeadTail (q : Site 2) (z : ℤ) (height wide lead : ℕ) (upper : Bool) : HalfOpenLatticeBox 3 :=
  tailPrismBox (if upper then z - lead else z) (height + lead) (square wide q)

def capEscapeLeadCell (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool) (v : Fin 4) : HalfOpenLatticeBox 3 :=
  if v = 3 then capEscapeLeadTail q z height wide lead upper
    else capEscapeChainCell C q cut z height wide upper lowerWall v

theorem capEscapeLeadTail_endpoints (q : Site 2) (z : ℤ) (height wide lead : ℕ) (upper : Bool) :
    (capEscapeLeadTail q z height wide lead upper).lower 0 = (if upper then z - lead else z) ∧
      (capEscapeLeadTail q z height wide lead upper).upper 0 = (if upper then z + height else z + height + lead) ∧
      (∀ j : Fin 2, (capEscapeLeadTail q z height wide lead upper).lower j.succ = q j ∧
        (capEscapeLeadTail q z height wide lead upper).upper j.succ = q j + wide) := by
  refine ⟨rfl, ?_, fun _ => ⟨rfl, rfl⟩⟩
  cases upper <;> simp [capEscapeLeadTail, tailPrismBox, Nat.cast_add] <;> omega

theorem capEscapeLeadTail_seed_separated_from_earlier
    {P : Finset (Box 3)} {M a K gap : ℕ}
    (C W : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ) (height wide lead guard : ℕ)
    (upper lowerWall : Bool)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z)
    (hLead : guard + (a * M + gap) ≤ lead)
    (X : ExteriorReceiver P M a K gap (capEscapeLeadTail q z height wide lead upper))
    (hRef : X.reflected = upper) (v : Fin 4) (hv : v ≠ 3) :
    (producerWindowSeed X W).SeparatedBy
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v) (guard : ℤ) := by
  have hb := capEscapeChainCell_normal_bounds C q cut z height wide upper lowerWall hDirection v
  have hg : (guard : ℤ) + ((a * M + gap : ℕ) : ℤ) ≤ lead := by exact_mod_cast hLead
  refine ⟨0, ?_⟩
  simp only [capEscapeLeadCell, if_neg hv]
  cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] at hb
  all_goals simp [producerWindowSeed, hRef, capEscapeLeadTail, tailPrismBox, Nat.cast_add, Nat.cast_mul]
  all_goals push_cast at hg
  all_goals omega

end ContinuousRectangleTilings
