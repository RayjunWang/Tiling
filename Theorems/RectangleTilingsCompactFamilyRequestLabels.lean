import Theorems.RectangleTilingsProtectedFamilyMerging

/-!
# Actual combined compact-component and correction request labels

One genuine compact class code and bounded component indices label every
relocated core and every literal directed correction. The injection is
proved from actual common-owner indices, and is disjoint from the original
run decoration. These are the labels used by the existing joint coloring.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

section

variable {nearFactor gap M padding extent pitch clearance : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → ℕ)
    (C : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance (B j.val) (slot j))
    (bound : ℕ) (hcard : S.card ≤ bound)
    (hpos : ∀ j ∈ S, ∀ i, (B j).lower i < (B j).upper i)

abbrev ActualCompactFamilyPacketIndex := ↥S ⊕ (Σ j : ↥S, ActualCompactCorrectionRequest (C j))

def actualCompactFamilyPacketDecoration :
    ActualCompactFamilyPacketIndex S B slot C → JointPaletteDecoration bound (actualCoarseChartBound 4 3) :=
  Sum.elim (fun j => Sum.inl (finiteSupportIndex S bound hcard j))
    (actualCompactFamilyCorrectionDecoration S B slot C bound hcard hpos)

theorem actualCompactFamilyPacketDecoration_injective :
    Function.Injective (actualCompactFamilyPacketDecoration S B slot C bound hcard hpos) := by
  intro r s he
  cases r with
  | inl j =>
    cases s with
    | inl k => exact congrArg Sum.inl (finiteSupportIndex_injective S bound hcard (Sum.inl.inj he))
    | inr s => cases he
  | inr r =>
    cases s with
    | inl k => cases he
    | inr s =>
      exact congrArg Sum.inr
        (actualCompactFamilyCorrectionDecoration_injective S B slot C bound hcard hpos he)

def actualCompactFamilyPacketRequestCode (code : ℕ) : ActualCompactFamilyPacketIndex S B slot C → ℕ :=
  fun r => decoratedPaletteCode code (actualCompactFamilyPacketDecoration S B slot C bound hcard hpos r)

theorem actualCompactFamilyPacketRequestCode_injective (code : ℕ) :
    Function.Injective (actualCompactFamilyPacketRequestCode S B slot C bound hcard hpos code) := by
  intro r s he
  apply actualCompactFamilyPacketDecoration_injective S B slot C bound hcard hpos
  have hd : (code, actualCompactFamilyPacketDecoration S B slot C bound hcard hpos r) =
      (code, actualCompactFamilyPacketDecoration S B slot C bound hcard hpos s) :=
    decoratedPaletteCode_injective he
  exact congrArg Prod.snd hd

theorem actualCompactFamilyPacketRequestCode_mem {R : Box 4} {reach margin : ℕ}
    (anchor : Site 4) {code : ℕ} (hc : code ∈ actualRunCandidateCodes F R reach margin x anchor)
    (r : ActualCompactFamilyPacketIndex S B slot C) :
    actualCompactFamilyPacketRequestCode S B slot C bound hcard hpos code r ∈
      jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x anchor :=
  mem_jointPalettePotentialRequests F R reach margin x anchor hc
    (actualCompactFamilyPacketDecoration S B slot C bound hcard hpos r)

theorem actualCompactFamilyPacketRequestCode_ne_original_run (code : ℕ)
    (r : ActualCompactFamilyPacketIndex S B slot C) :
    actualCompactFamilyPacketRequestCode S B slot C bound hcard hpos code r ≠
      decoratedPaletteCode code (Sum.inr (Sum.inl ()) : JointPaletteDecoration bound (actualCoarseChartBound 4 3)) := by
  intro he
  have hp : (code, actualCompactFamilyPacketDecoration S B slot C bound hcard hpos r) =
      (code, (Sum.inr (Sum.inl ()) : JointPaletteDecoration bound (actualCoarseChartBound 4 3))) :=
    decoratedPaletteCode_injective he
  have hd := congrArg Prod.snd hp
  cases r <;> cases hd

include hcard hpos in
theorem actualCompactFamilyPacketIndex_card_le :
    Fintype.card (ActualCompactFamilyPacketIndex S B slot C) ≤
      bound + 8 * bound * (actualCoarseChartBound 4 3)^2 := by
  rw [Fintype.card_sum]
  exact Nat.add_le_add (by simpa only [Fintype.card_coe] using hcard)
    (actualCompactFamilyCorrectionRequest_card_le S B slot C bound hcard hpos)

end

end ContinuousRectangleTilings
