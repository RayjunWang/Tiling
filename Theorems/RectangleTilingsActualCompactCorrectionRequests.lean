import Theorems.RectangleTilingsActualCompactPositiveCorrections

/-!
# Bounded literal compact correction request labels

Every label retains the actual component, move axis, endpoint and both
common routing slots. Actual geometry bounds the alphabet before the
scale and positions are selected. The resulting decoration is the one
already admitted by the joint compact/original-run/correction coloring.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def boundedFintypeIndex (α : Type*) [Fintype α] (bound : ℕ) (h : Fintype.card α ≤ bound) :
    α → Fin bound := fun x => ⟨(Fintype.equivFin α x).val,
      lt_of_lt_of_le (Fintype.equivFin α x).isLt h⟩

theorem boundedFintypeIndex_injective (α : Type*) [Fintype α] (bound : ℕ) (h : Fintype.card α ≤ bound) :
    Function.Injective (boundedFintypeIndex α bound h) := by
  intro x y he
  apply (Fintype.equivFin α).injective
  apply Fin.ext
  exact congrArg (fun k : Fin bound => k.val) he

theorem card_le_four_bool_square {α : Type*} [Fintype α] (N : ℕ)
    (f : α → Fin 4 × Bool × Fin N × Fin N) (hf : Function.Injective f) :
    Fintype.card α ≤ 8 * N ^ 2 := by
  calc
    _ ≤ Fintype.card (Fin 4 × Bool × Fin N × Fin N) := Fintype.card_le_of_injective f hf
    _ = _ := by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

theorem card_le_component_four_bool_square {α : Type*} [Fintype α] (C N : ℕ)
    (f : α → Fin C × Fin 4 × Bool × Fin N × Fin N) (hf : Function.Injective f) :
    Fintype.card α ≤ 8 * C * N ^ 2 := by
  calc
    _ ≤ Fintype.card (Fin C × Fin 4 × Bool × Fin N × Fin N) := Fintype.card_le_of_injective f hf
    _ = _ := by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

def ActualCompactCorrectionRequest {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot) : Type :=
  Σ i : Fin 4, Bool ×
    (CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis ×
      CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis)

instance {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot) :
    Fintype (ActualCompactCorrectionRequest C) := by
  unfold ActualCompactCorrectionRequest
  infer_instance

namespace ActualPrivateCompactComponent

variable {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}

def correctionRequestCode (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (hpos : ∀ j, B.lower j < B.upper j) : ActualCompactCorrectionRequest C →
      Fin 4 × Bool × Fin (actualCoarseChartBound 4 3) × Fin (actualCoarseChartBound 4 3) :=
  fun r => (r.1, r.2.1,
    boundedFintypeIndex _ _ (C.move_commonSlots_card_le r.1 hpos) r.2.2.1,
    boundedFintypeIndex _ _ (C.move_commonSlots_card_le r.1 hpos) r.2.2.2)

theorem correctionRequestCode_injective
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (hpos : ∀ j, B.lower j < B.upper j) : Function.Injective (C.correctionRequestCode hpos) := by
  rintro ⟨i, e, u, v⟩ ⟨j, f, w, z⟩ he
  have hi : i = j := congrArg (fun r => r.1) he
  subst j
  have he' : e = f := congrArg (fun r => r.2.1) he
  have hu := boundedFintypeIndex_injective _ _ (C.move_commonSlots_card_le i hpos)
    (congrArg (fun r => r.2.2.1) he)
  have hv := boundedFintypeIndex_injective _ _ (C.move_commonSlots_card_le i hpos)
    (congrArg (fun r => r.2.2.2) he)
  change u = w at hu
  change v = z at hv
  subst f
  subst w
  subst z
  rfl

theorem correctionRequest_card_le
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (hpos : ∀ j, B.lower j < B.upper j) :
    Fintype.card (ActualCompactCorrectionRequest C) ≤ 8 * (actualCoarseChartBound 4 3) ^ 2 := by
  exact card_le_four_bool_square _ (C.correctionRequestCode hpos) (C.correctionRequestCode_injective hpos)

end ActualPrivateCompactComponent

def actualCompactFamilyCorrectionCode
    {nearFactor gap M padding extent pitch clearance : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → ℕ)
    (T : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance (B j.val) (slot j))
    (bound : ℕ) (hcard : S.card ≤ bound)
    (hpos : ∀ j ∈ S, ∀ i, (B j).lower i < (B j).upper i) :
    (Σ j : ↥S, ActualCompactCorrectionRequest (T j)) →
      Fin bound × Fin 4 × Bool × Fin (actualCoarseChartBound 4 3) × Fin (actualCoarseChartBound 4 3) :=
  fun r => (finiteSupportIndex S bound hcard r.1, (T r.1).correctionRequestCode (hpos r.1.val r.1.property) r.2)

theorem actualCompactFamilyCorrectionCode_injective
    {nearFactor gap M padding extent pitch clearance : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → ℕ)
    (T : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance (B j.val) (slot j))
    (bound : ℕ) (hcard : S.card ≤ bound)
    (hpos : ∀ j ∈ S, ∀ i, (B j).lower i < (B j).upper i) :
    Function.Injective (actualCompactFamilyCorrectionCode S B slot T bound hcard hpos) := by
  rintro ⟨j, r⟩ ⟨k, s⟩ he
  have hj : j = k := finiteSupportIndex_injective S bound hcard (congrArg (fun r => r.1) he)
  subst k
  have hr : r = s := (T j).correctionRequestCode_injective (hpos j.val j.property)
    (congrArg (fun r => r.2) he)
  subst s
  rfl

theorem actualCompactFamilyCorrectionRequest_card_le
    {nearFactor gap M padding extent pitch clearance : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → ℕ)
    (T : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance (B j.val) (slot j))
    (bound : ℕ) (hcard : S.card ≤ bound)
    (hpos : ∀ j ∈ S, ∀ i, (B j).lower i < (B j).upper i) :
    Fintype.card (Σ j : ↥S, ActualCompactCorrectionRequest (T j)) ≤
      8 * bound * (actualCoarseChartBound 4 3) ^ 2 :=
  card_le_component_four_bool_square _ _ (actualCompactFamilyCorrectionCode S B slot T bound hcard hpos)
    (actualCompactFamilyCorrectionCode_injective S B slot T bound hcard hpos)

def actualCompactFamilyCorrectionDecoration
    {nearFactor gap M padding extent pitch clearance : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → ℕ)
    (T : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance (B j.val) (slot j))
    (bound : ℕ) (hcard : S.card ≤ bound)
    (hpos : ∀ j ∈ S, ∀ i, (B j).lower i < (B j).upper i) :
    (Σ j : ↥S, ActualCompactCorrectionRequest (T j)) → JointPaletteDecoration bound (actualCoarseChartBound 4 3) :=
  fun r => Sum.inr (Sum.inr (actualCompactFamilyCorrectionCode S B slot T bound hcard hpos r))

theorem actualCompactFamilyCorrectionDecoration_injective
    {nearFactor gap M padding extent pitch clearance : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → ℕ)
    (T : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance (B j.val) (slot j))
    (bound : ℕ) (hcard : S.card ≤ bound)
    (hpos : ∀ j ∈ S, ∀ i, (B j).lower i < (B j).upper i) :
    Function.Injective (actualCompactFamilyCorrectionDecoration S B slot T bound hcard hpos) := by
  intro r s he
  exact actualCompactFamilyCorrectionCode_injective S B slot T bound hcard hpos
    (Sum.inr.inj (Sum.inr.inj he))

end ContinuousRectangleTilings
