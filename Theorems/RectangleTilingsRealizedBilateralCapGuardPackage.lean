import Theorems.RectangleTilingsBilateralInsetCapProducerGuards
import Theorems.RectangleTilingsCapCornerReservedBand
import Theorems.RectangleTilingsProducerSeedForeignGuard

/-! The real bilateral cap witnesses give all five cap guard fields
of the selected mixed collector. Corner indexing and normal direction
are derived from the original partitions and their actual band bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes
open scoped Classical

variable {ι : Type} {P : Finset (Box 3)} {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2}
  {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {phase : Site 2} {mesh : ℕ} {lo hi : ℤ}
  (L : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh lo (phaseCapSideDepth A lo hi false) false)
  (U : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh hi (phaseCapSideDepth A lo hi true) true)

local notation "CapIndex" => InsetCapProducerIndex L U
local notation "corner" => insetCapProducerCorner L U
local notation "upperAt" => insetCapProducerUpper L U
local notation "cutAt" => insetCapProducerCut L U

theorem realizedBilateralCap_guard_package {ν : Type} {M a K packetGap : ℕ}
    (q : CapIndex → Site 2) (band : CapIndex → ℤ) (envelope : CapIndex → HalfOpenLatticeBox 2)
    (height wide lead outputHeight guard : ℕ) (lowerBand upperBand : EventInterval) (reach : ℤ)
    (X : ∀ i, ExteriorReceiver P M a K packetGap
      (capEscapeLeadTail (q i) (capEscapeTurnStart (band i) lead outputHeight (upperAt i)) height wide lead (upperAt i)))
    (hMesh : 0 < mesh) (hGuard : 0 < guard) (hLower : lo ≤ lowerBand.lower) (hUpper : upperBand.upper ≤ hi)
    (hBand : ∀ i, if upperAt i then
      upperBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ upperBand.upper
      else lowerBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ lowerBand.upper)
    (hGap : lowerBand.upper + (guard : ℤ) ≤ upperBand.lower)
    (hNear : ∀ i, NearSameCapCorner (tailLatticeBox A) (corner i) (envelope i) reach)
    (hWide : ∀ j : Fin 2, 2 * reach + (guard : ℤ) ≤ A.upper j.succ - A.lower j.succ)
    (hRef : ∀ i, (X i).reflected = upperAt i)
    (hEnvelope : ∀ i v, (tailLatticeBox (capEscapeLeadCell (corner i) (q i) (cutAt i)
      (capEscapeTurnStart (band i) lead outputHeight (upperAt i)) height wide lead (upperAt i)
      (decide ((corner i).lower 1 = A.lower 2)) v)).IsNestedIn (envelope i))
    (hLead : guard + (a * M + packetGap) ≤ lead) (hOutput : a * M + packetGap ≤ outputHeight)
    (J : Finset ν) (foreign : ν → HalfOpenLatticeBox 3)
    (hForeignOrder : ∀ r ∈ J, (foreign r).lower 0 ≤ (foreign r).upper 0)
    (hForeign : ∀ i r, r ∈ J →
      (capEscapeLeadTail (q i) (capEscapeTurnStart (band i) lead outputHeight (upperAt i)) height wide lead (upperAt i)).SeparatedBy
        (foreign r) (guard : ℤ) ∧
      ((capEscapeLeadTail (q i) (capEscapeTurnStart (band i) lead outputHeight (upperAt i)) height wide lead (upperAt i)).farLayerBox
        0 (upperAt i) outputHeight).SeparatedBy (foreign r) (guard : ℤ)) :
    let z := fun i => capEscapeTurnStart (band i) lead outputHeight (upperAt i)
    let cell := fun i => capEscapeTopologyCell (corner i) (q i) (cutAt i) (z i) height wide lead (upperAt i)
      (decide ((corner i).lower 1 = A.lower 2))
    let seed := fun i => producerWindowSeed (X i) (square wide (q i))
    (Pairwise fun i j => (seed i).SeparatedBy (seed j) (guard : ℤ)) ∧
    (∀ i j, i ≠ j → ∀ v w, (cell i v).SeparatedBy (cell j w) (guard : ℤ)) ∧
    (∀ i j, i ≠ j → ∀ v, (seed i).SeparatedBy (cell j v) (guard : ℤ)) ∧
    (∀ i v, v ≠ 3 → (seed i).SeparatedBy (cell i v) (guard : ℤ)) ∧
    (∀ i r, r ∈ J → (seed i).SeparatedBy (foreign r) (guard : ℤ)) := by
  intro z cell seed
  have hDirection (i : CapIndex) : if upperAt i then z i + (height : ℤ) ≤ cutAt i else cutAt i ≤ z i := by
    cases i with
    | inl i =>
      have hb := hBand (.inl i)
      change lowerBand.lower ≤ band (.inl i) ∧ _ at hb
      change lo ≤ band (.inl i)
      omega
    | inr i =>
      have hb := hBand (.inr i)
      change upperBand.lower ≤ band (.inr i) ∧ _ at hb
      change band (.inr i) + (lead : ℤ) + outputHeight + height ≤ hi
      push_cast at hb
      omega
  have hWindow (i : CapIndex) : (square wide (q i)).IsNestedIn (envelope i) := hEnvelope i 3
  obtain ⟨hPair, hCells, hOther, hOwn⟩ := capProducer_family_guards corner (fun i => square wide (q i)) envelope q cutAt z band
    (fun _ => height) (fun _ => wide) (fun _ => lead) (fun _ => outputHeight) (fun _ => K) (fun _ => packetGap)
    upperAt (fun i => decide ((corner i).lower 1 = A.lower 2)) guard X hRef hWindow hEnvelope
    (fun _ => rfl) hDirection (fun _ => hLead) (fun _ => hOutput)
    (insetCapProducer_guard_alternative L U hMesh band envelope height lead outputHeight lowerBand upperBand reach (guard : ℤ)
      hBand hGap hNear hWide)
  refine ⟨hPair, hCells, hOther, hOwn, ?_⟩
  intro i r hr
  have hW : (square wide (q i)).IsNestedIn (RodPrivateColumns.transverse
      (capEscapeLeadTail (q i) (z i) height wide lead (upperAt i))) := by
    have hw : (0 : ℤ) ≤ wide := Int.natCast_nonneg _
    intro j
    exact ⟨le_rfl, by change q i j ≤ q i j + (wide : ℤ); omega, le_rfl⟩
  have hDepth : ((a * M + packetGap : ℕ) : ℤ) ≤
      (capEscapeLeadTail (q i) (z i) height wide lead (upperAt i)).upper 0 -
        (capEscapeLeadTail (q i) (z i) height wide lead (upperAt i)).lower 0 := by
    have hd : ((a * M + packetGap : ℕ) : ℤ) ≤ lead := Int.ofNat_le.mpr ((Nat.le_add_left _ _).trans hLead)
    have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
    cases upperAt i <;> simp [capEscapeLeadTail, tailPrismBox, Nat.cast_add] <;> omega
  apply producerWindowSeed_separated_of_host_and_farLayer _ (foreign r) (square wide (q i)) outputHeight
    (guard : ℤ) (X i) hW hDepth hOutput (Int.natCast_pos.mpr hGuard) (hForeignOrder r hr) (hForeign i r hr).1
  rw [hRef]
  exact (hForeign i r hr).2

end ContinuousRectangleTilings
