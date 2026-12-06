import Theorems.RectangleTilingsInsetCapProducerGuardReadback
import Theorems.RectangleTilingsCapProducerCornerGuards
import Theorems.RectangleTilingsBilateralInsetCapPartition

/-! The two actual cap partitions supply a finite source registry with
at most eight entries. Their own pairwise corner facts and literal end
band bounds yield all cap-family second-collector guards. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes
open scoped Classical

variable {ι : Type} {P : Finset (Box 3)} {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2}
  {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {phase : Site 2} {mesh : ℕ} {lo hi : ℤ}
  (L : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh lo (phaseCapSideDepth A lo hi false) false)
  (U : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh hi (phaseCapSideDepth A lo hi true) true)

abbrev InsetCapProducerIndex := ↥L.corners ⊕ ↥U.corners

def insetCapProducerCorner : InsetCapProducerIndex L U → HalfOpenLatticeBox 2 := Sum.elim Subtype.val Subtype.val

def insetCapProducerUpper : InsetCapProducerIndex L U → Bool := Sum.elim (fun _ => false) (fun _ => true)

def insetCapProducerCut : InsetCapProducerIndex L U → ℤ := Sum.elim (fun _ => lo) (fun _ => hi)

theorem InsetCapProducerIndex.card_le : Fintype.card (InsetCapProducerIndex L U) ≤ 8 := by
  have hl := L.count_le
  have hu := U.count_le
  simp only [InsetCapProducerIndex, Fintype.card_sum, Fintype.card_coe]
  omega

theorem insetCapProducer_same_cap_clear (i j : InsetCapProducerIndex L U) (hij : i ≠ j)
    (hSide : insetCapProducerUpper L U i = insetCapProducerUpper L U j) :
    Disjoint (insetCapProducerCorner L U i).finsetCells (insetCapProducerCorner L U j).finsetCells := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact L.corner_pair i.property j.property (fun h => hij (congrArg Sum.inl (Subtype.ext h)))
    | inr j => exact (Bool.false_ne_true hSide).elim
  | inr i =>
    cases j with
    | inl j => exact (Bool.false_ne_true hSide.symm).elim
    | inr j => exact U.corner_pair i.property j.property (fun h => hij (congrArg Sum.inr (Subtype.ext h)))

theorem insetCapProducer_corner_data (hMesh : 0 < mesh) (i : InsetCapProducerIndex L U) :
    (∀ j, (insetCapProducerCorner L U i).lower j = A.lower j.succ ∨
      (insetCapProducerCorner L U i).upper j = A.upper j.succ) ∧
    (∀ j, (insetCapProducerCorner L U i).lower j < (insetCapProducerCorner L U i).upper j) := by
  cases i with
  | inl i =>
    have h := L.corner_data i.val i.property
    exact ⟨fun j => (h.2.1 j).1, fun j => sub_pos.mp ((Int.natCast_pos.mpr hMesh).trans_le (h.2.1 j).2.1)⟩
  | inr i =>
    have h := U.corner_data i.val i.property
    exact ⟨fun j => (h.2.1 j).1, fun j => sub_pos.mp ((Int.natCast_pos.mpr hMesh).trans_le (h.2.1 j).2.1)⟩

theorem insetCapProducer_guard_alternative
    (hMesh : 0 < mesh) (band : InsetCapProducerIndex L U → ℤ)
    (envelope : InsetCapProducerIndex L U → HalfOpenLatticeBox 2)
    (height lead outputHeight : ℕ) (lowerBand upperBand : EventInterval) (reach guard : ℤ)
    (hBand : ∀ i, if insetCapProducerUpper L U i then
      upperBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ upperBand.upper
      else lowerBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ lowerBand.upper)
    (hGap : lowerBand.upper + guard ≤ upperBand.lower)
    (hNear : ∀ i, NearSameCapCorner (tailLatticeBox A) (insetCapProducerCorner L U i) (envelope i) reach)
    (hWide : ∀ j : Fin 2, 2 * reach + guard ≤ A.upper j.succ - A.lower j.succ) :
    ∀ i j, i ≠ j → (envelope i).SeparatedBy (envelope j) guard ∨
      capReservedUpper (insetCapProducerCut L U i) (band i) height lead outputHeight (insetCapProducerUpper L U i) + guard ≤
        capReservedLower (insetCapProducerCut L U j) (band j) (insetCapProducerUpper L U j) ∨
      capReservedUpper (insetCapProducerCut L U j) (band j) height lead outputHeight (insetCapProducerUpper L U j) + guard ≤
        capReservedLower (insetCapProducerCut L U i) (band i) (insetCapProducerUpper L U i) := by
  apply capProducer_corner_guard_alternative (tailLatticeBox A) (insetCapProducerCorner L U) envelope
    (fun i => capReservedLower (insetCapProducerCut L U i) (band i) (insetCapProducerUpper L U i))
    (fun i => capReservedUpper (insetCapProducerCut L U i) (band i) height lead outputHeight (insetCapProducerUpper L U i))
    (insetCapProducerUpper L U) reach guard
    (fun i => (insetCapProducer_corner_data L U hMesh i).1)
    (fun i => (insetCapProducer_corner_data L U hMesh i).2) hNear hWide
    (fun i j hij he => insetCapProducer_same_cap_clear L U i j hij he)
  intro i j hi hj
  have hbI := hBand i
  have hbJ := hBand j
  rw [hi] at hbI
  rw [hj] at hbJ
  simp only [Bool.false_eq_true, if_false, if_true] at hbI hbJ
  simp only [capReservedUpper, capReservedLower, hi, hj, Bool.false_eq_true, if_false, if_true]
  push_cast at hbI
  omega

end ContinuousRectangleTilings
