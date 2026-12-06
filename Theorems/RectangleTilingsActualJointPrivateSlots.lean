import Theorems.RectangleTilingsCompactFamilyRequestLabels

/-!
# Construct private slots from the actual joint request colors

The middle third-slot convention leaves the required guards. Actual core
and correction labels have proved membership and injectivity, so their
private slots are constructed in `Fin (3*colors)` without an independent
index-injection premise. Slot provenance recovers packet request labels.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def privateSlotForRequest (requests : Finset ℕ) (color : ℕ → ℕ) (colors : ℕ)
    (hbound : ∀ k ∈ requests, color k < colors) (k : ↥requests) : Fin (3 * colors) :=
  ⟨3 * color k.val + 1, by have h := hbound k.val k.property; omega⟩

theorem privateSlotForRequest_injective (requests : Finset ℕ) (color : ℕ → ℕ) (colors : ℕ)
    (hbound : ∀ k ∈ requests, color k < colors)
    (hcolor : Set.InjOn color (requests : Set ℕ)) :
    Function.Injective (privateSlotForRequest requests color colors hbound) := by
  intro k l he
  apply Subtype.ext
  apply hcolor k.property l.property
  have hv := congrArg Fin.val he
  change 3 * color k.val + 1 = 3 * color l.val + 1 at hv
  omega

section

variable {nearFactor gap M padding extent pitch clearance : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → ℕ)
    (C : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance (B j.val) (slot j))
    (bound : ℕ) (hcard : S.card ≤ bound)
    (hpos : ∀ j ∈ S, ∀ i, (B j).lower i < (B j).upper i)
    {R : Box 4} {reach margin : ℕ} (p : Site 4) {code : ℕ}
    (hcode : code ∈ actualRunCandidateCodes F R reach margin x p)
    (color : ℕ → ℕ) (colors : ℕ)
    (hbound : ∀ k ∈ jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x p,
      color k < colors)

def actualCompactFamilyPacketPrivateSlot : ActualCompactFamilyPacketIndex S B slot C → Fin (3 * colors) :=
  fun r => privateSlotForRequest _ color colors hbound
    ⟨actualCompactFamilyPacketRequestCode S B slot C bound hcard hpos code r,
      actualCompactFamilyPacketRequestCode_mem S B slot C bound hcard hpos p hcode r⟩

theorem actualCompactFamilyPacketPrivateSlot_injective
    (hcolor : Set.InjOn color
      (jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x p : Set ℕ)) :
    Function.Injective (actualCompactFamilyPacketPrivateSlot S B slot C bound hcard hpos p hcode color colors hbound) := by
  intro r s he
  apply actualCompactFamilyPacketRequestCode_injective S B slot C bound hcard hpos code
  have hr := privateSlotForRequest_injective _ color colors hbound hcolor he
  exact congrArg Subtype.val hr

end

theorem exists_packet_request_labeling_of_slot_provenance
    {P : Finset (Box 4)} {movie : Fin 4} {window extent pitch clearance : ℕ}
    (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (requests : Finset ℕ) (color : ℕ → ℕ)
    (hprovenance : ∀ U ∈ T.packets, ∃ code ∈ requests, U.slot = 3 * color code + 1)
    (hslot : ∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) :
    ∃ label : RelativeProtectedPacket P movie window extent pitch clearance → ℕ,
      (∀ U ∈ T.packets, label U ∈ requests ∧ U.slot = 3 * color (label U) + 1) ∧
      Set.InjOn label (T.packets : Set (RelativeProtectedPacket P movie window extent pitch clearance)) := by
  let label := fun U => if h : U ∈ T.packets then (hprovenance U h).choose else 0
  have hspec (U) (hU : U ∈ T.packets) : label U ∈ requests ∧ U.slot = 3 * color (label U) + 1 := by
    dsimp only [label]
    rw [dif_pos hU]
    exact (hprovenance U hU).choose_spec
  refine ⟨label, hspec, ?_⟩
  intro U hU V hV he
  apply hslot U hU V hV
  rw [(hspec U hU).2, (hspec V hV).2, he]

end ContinuousRectangleTilings
