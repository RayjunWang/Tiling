import Theorems.RectangleTilingsCapLeadTopologyRegistry
import Theorems.RectangleTilingsProducerWindowGeometry

/-! The complete cap producer, its normal lead, and its actual source
seed fit the reserved band. Opposite cap families can consequently be
separated by literal ordered bands, even at the same lateral corner. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

def capReservedLower (cut band : ℤ) (upper : Bool) : ℤ := if upper then band else cut

def capReservedUpper (cut band : ℤ) (height lead outputHeight : ℕ) (upper : Bool) : ℤ :=
  if upper then cut else band + (height : ℤ) + lead + outputHeight

theorem capEscapeTopologyCell_reserved_normal (C : HalfOpenLatticeBox 2) (q : Site 2)
    (cut z band : ℤ) (height wide lead outputHeight : ℕ) (upper lowerWall : Bool)
    (hStart : z = if upper then band + (lead : ℤ) + outputHeight else band)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z) :
    ∀ v, capReservedLower cut band upper ≤
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).lower 0 ∧
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).upper 0 ≤
        capReservedUpper cut band height lead outputHeight upper := by
  have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
  have ho : (0 : ℤ) ≤ outputHeight := Int.natCast_nonneg _
  intro v
  fin_cases v <;> cases upper <;>
    simp [capReservedLower, capReservedUpper, capEscapeTopologyCell, capEscapeInitialColumn,
      capEscapeLeadTail, tailPrismBox, Nat.cast_add] at hStart hDirection ⊢ <;> omega

theorem capEscapeLeadTail_seed_reserved_normal
    {P : Finset (Box 3)} {M a K gap : ℕ}
    (q : Site 2) (W : HalfOpenLatticeBox 2) (cut z band : ℤ)
    (height wide lead outputHeight : ℕ) (upper : Bool)
    (hStart : z = if upper then band + (lead : ℤ) + outputHeight else band)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z)
    (hLead : a * M + gap ≤ lead) (hOutput : a * M + gap ≤ outputHeight)
    (X : ExteriorReceiver P M a K gap (capEscapeLeadTail q z height wide lead upper))
    (hRef : X.reflected = upper) :
    capReservedLower cut band upper ≤ (producerWindowSeed X W).lower 0 ∧
      (producerWindowSeed X W).upper 0 ≤ capReservedUpper cut band height lead outputHeight upper := by
  have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  have hd : (0 : ℤ) ≤ ((a * M + gap : ℕ) : ℤ) := Int.natCast_nonneg _
  have hl : ((a * M + gap : ℕ) : ℤ) ≤ lead := Int.ofNat_le.mpr hLead
  have ho : ((a * M + gap : ℕ) : ℤ) ≤ outputHeight := Int.ofNat_le.mpr hOutput
  cases upper <;>
    simp [capReservedLower, capReservedUpper, producerWindowSeed, hRef, capEscapeLeadTail,
      tailPrismBox, Nat.cast_add, Nat.cast_mul] at hStart hDirection ⊢ <;>
    push_cast at hd hl ho <;> omega

theorem separatedBy_of_ordered_normal_bounds (R S : HalfOpenLatticeBox 3)
    (lower₁ upper₁ lower₂ upper₂ gap : ℤ)
    (hR : lower₁ ≤ R.lower 0 ∧ R.upper 0 ≤ upper₁)
    (hS : lower₂ ≤ S.lower 0 ∧ S.upper 0 ≤ upper₂)
    (hGap : upper₁ + gap ≤ lower₂) : R.SeparatedBy S gap :=
  ⟨0, Or.inl (by omega)⟩

end ContinuousRectangleTilings
