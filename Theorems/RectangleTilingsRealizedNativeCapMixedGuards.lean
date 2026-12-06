import Theorems.RectangleTilingsRealizedBilateralCapGuardPackage
import Theorems.RectangleTilingsMixedProducerNormalGuardMatrix

/-! Combine actual native host growth and the active-clear fields of
the two real cap partitions into the four mixed collector guard fields. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 3)} {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2}
  {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {phase : Site 2} {mesh : ℕ} {lo hi : ℤ}
  (L : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh lo (phaseCapSideDepth A lo hi false) false)
  (U : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh hi (phaseCapSideDepth A lo hi true) true)

local notation "CapIndex" => InsetCapProducerIndex L U
local notation "corner" => insetCapProducerCorner L U
local notation "upperAt" => insetCapProducerUpper L U
local notation "cutAt" => insetCapProducerCut L U

theorem realizedNativeCap_mixed_guards {M a capK capGap : ℕ}
    (native physical : κ → HalfOpenLatticeBox 3) (nativeWindow : κ → HalfOpenLatticeBox 2)
    (nativeK nativeGap : κ → ℕ) (nativeX : ∀ i, ExteriorReceiver P M a (nativeK i) (nativeGap i) (native i))
    (nativeEntry : κ → ι) (hEntry : ∀ i, nativeEntry i ∈ I ∧ R (nativeEntry i) = native i)
    (q : CapIndex → Site 2) (band : CapIndex → ℤ) (envelope : CapIndex → HalfOpenLatticeBox 2)
    (height wide lead outputHeight guard : ℕ) (lowerBand upperBand : EventInterval)
    (reach bandReach normalMargin growth rim : ℤ) (seedDepth : ℕ)
    (capX : ∀ i, ExteriorReceiver P M a capK capGap
      (capEscapeLeadTail (q i) (capEscapeTurnStart (band i) lead outputHeight (upperAt i)) height wide lead (upperAt i)))
    (hLo : A.lower 0 ≤ lo) (hHi : hi ≤ A.upper 0) (hMesh : 0 < mesh)
    (hLower : lo ≤ lowerBand.lower) (hUpper : upperBand.upper ≤ hi)
    (hBand : ∀ i, if upperAt i then
      upperBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ upperBand.upper
      else lowerBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ lowerBand.upper)
    (hBandReach : lowerBand.upper ≤ A.lower 0 + bandReach ∧ A.upper 0 - bandReach ≤ upperBand.lower)
    (hNative : ∀ i, (physical i).IsNestedIn (native i) ∧ (native i).IsNestedIn A)
    (hPositive : ∀ i j, (native i).lower j < (native i).upper j)
    (hNativeWindow : ∀ i, (nativeWindow i).IsNestedIn (tailLatticeBox (native i)))
    (hGrow : ∀ i, (physical i).lower 0 - (native i).lower 0 ≤ growth ∧
      (native i).upper 0 - (physical i).upper 0 ≤ growth)
    (hPhysicalWalls : ∀ i,
      ((physical i).lower 0 = A.lower 0 ∨ A.lower 0 + growth + normalMargin ≤ (physical i).lower 0) ∧
      ((physical i).upper 0 = A.upper 0 ∨ (physical i).upper 0 + growth + normalMargin ≤ A.upper 0))
    (hLateralWalls : ∀ i (j : Fin 2),
      ((native i).lower j.succ = A.lower j.succ ∨ rim ≤ (native i).lower j.succ - A.lower j.succ) ∧
      ((native i).upper j.succ = A.upper j.succ ∨ rim ≤ A.upper j.succ - (native i).upper j.succ))
    (hRim : reach + (guard : ℤ) ≤ rim) (hMargin : bandReach + (guard : ℤ) + (seedDepth : ℤ) ≤ normalMargin)
    (hDepth : ∀ i, a * M + nativeGap i ≤ seedDepth)
    (hNear : ∀ i, NearSameCapCorner (tailLatticeBox A) (corner i) (envelope i) reach)
    (hCapRef : ∀ i, (capX i).reflected = upperAt i)
    (hEnvelope : ∀ i v, (tailLatticeBox (capEscapeLeadCell (corner i) (q i) (cutAt i)
      (capEscapeTurnStart (band i) lead outputHeight (upperAt i)) height wide lead (upperAt i)
      (decide ((corner i).lower 1 = A.lower 2)) v)).IsNestedIn (envelope i))
    (hLead : a * M + capGap ≤ lead) (hOutput : a * M + capGap ≤ outputHeight)
    (hShape : ∀ b : Bool, ∀ r ∈ I,
      let cap := inwardCapPrism (phaseCapSideCut lo hi b) (phaseCapSideDepth A lo hi b) (!b) (tailLatticeBox A)
      ((R r).upper 0 ≤ cap.lower 0 ∨ cap.upper 0 ≤ (R r).lower 0) ∨
        (R r).lower 0 ≤ cap.lower 0 ∧ cap.upper 0 ≤ (R r).upper 0) :
    let z := fun i => capEscapeTurnStart (band i) lead outputHeight (upperAt i)
    let cell := fun i => capEscapeTopologyCell (corner i) (q i) (cutAt i) (z i) height wide lead (upperAt i)
      (decide ((corner i).lower 1 = A.lower 2))
    let nativeSeed := fun i => producerWindowSeed (nativeX i) (nativeWindow i)
    let capSeed := fun i => producerWindowSeed (capX i) (square wide (q i))
    ∀ i j,
      (nativeSeed i).SeparatedBy (capSeed j) (guard : ℤ) ∧
      (∀ v, (nativeSeed i).SeparatedBy (cell j v) (guard : ℤ)) ∧
      (capSeed j).SeparatedBy (native i) (guard : ℤ) ∧
      (∀ v, (native i).SeparatedBy (cell j v) (guard : ℤ)) := by
  intro z cell nativeSeed capSeed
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
  let capLower := fun i => capReservedLower (cutAt i) (band i) (upperAt i)
  let capUpper := fun i => capReservedUpper (cutAt i) (band i) height lead outputHeight (upperAt i)
  have hNWall (i : κ) :
      ((native i).lower 0 = A.lower 0 ∨ A.lower 0 + normalMargin ≤ (native i).lower 0) ∧
      ((native i).upper 0 = A.upper 0 ∨ (native i).upper 0 + normalMargin ≤ A.upper 0) := by
    have hg := hGrow i
    have hn := hNative i
    constructor
    · rcases (hPhysicalWalls i).1 with h | h
      · exact Or.inl (by have hs := hn.1 0; have ht := hn.2 0; omega)
      · exact Or.inr (by omega)
    · rcases (hPhysicalWalls i).2 with h | h
      · exact Or.inl (by have hs := hn.1 0; have ht := hn.2 0; omega)
      · exact Or.inr (by omega)
  have hLWall (i : κ) (j : Fin 2) :
      ((native i).lower j.succ = A.lower j.succ ∨ A.lower j.succ + reach + (guard : ℤ) ≤ (native i).lower j.succ) ∧
      ((native i).upper j.succ = A.upper j.succ ∨ (native i).upper j.succ + (guard : ℤ) + reach ≤ A.upper j.succ) := by
    constructor
    · exact ((hLateralWalls i j).1).imp id (fun h => by omega)
    · exact ((hLateralWalls i j).2).imp id (fun h => by omega)
  have hAlt (c : CapIndex) (n : κ) : (envelope c).SeparatedBy (RodPrivateColumns.transverse (native n)) (guard : ℤ) ∨
      capUpper c + (guard : ℤ) + ((a * M + nativeGap n : ℕ) : ℤ) ≤ (native n).lower 0 ∨
      (native n).upper 0 + (guard : ℤ) + ((a * M + nativeGap n : ℕ) : ℤ) ≤ capLower c := by
    have hd : ((a * M + nativeGap n : ℕ) : ℤ) ≤ seedDepth := Int.ofNat_le.mpr (hDepth n)
    have hm : bandReach + (guard : ℤ) + ((a * M + nativeGap n : ℕ) : ℤ) ≤ normalMargin := by omega
    have hCapEq := phaseCapSide_box_eq_slab A lo hi hLo hHi
    cases c with
    | inl c =>
      have hb := hBand (.inl c)
      change lowerBand.lower ≤ band (.inl c) ∧ _ at hb
      have hnb : capUpper (.inl c) ≤ A.lower 0 + bandReach := by
        dsimp only [capUpper, insetCapProducerUpper, insetCapProducerCut, Sum.elim_inl, capReservedUpper]
        push_cast at hb
        omega
      have h := L.native_guard_alternative c (envelope (.inl c)) (nativeEntry n) (hEntry n).1 hMesh
        (capLower (.inl c)) (capUpper (.inl c)) reach bandReach normalMargin (guard : ℤ)
        ((a * M + nativeGap n : ℕ) : ℤ) (hCapEq false)
        (by rw [(hEntry n).2]; exact (hNative n).2)
        (by rw [(hEntry n).2]; exact hPositive n) (hNear (.inl c))
        (by rw [(hEntry n).2]; exact hLWall n) (by rw [(hEntry n).2]; exact hNWall n)
        hnb hm (hShape false (nativeEntry n) (hEntry n).1)
      simpa only [(hEntry n).2] using h
    | inr c =>
      have hb := hBand (.inr c)
      change upperBand.lower ≤ band (.inr c) ∧ _ at hb
      have hnb : A.upper 0 - bandReach ≤ capLower (.inr c) := by
        dsimp only [capLower, insetCapProducerUpper, insetCapProducerCut, Sum.elim_inr, capReservedLower]
        omega
      have h := U.native_guard_alternative c (envelope (.inr c)) (nativeEntry n) (hEntry n).1 hMesh
        (capLower (.inr c)) (capUpper (.inr c)) reach bandReach normalMargin (guard : ℤ)
        ((a * M + nativeGap n : ℕ) : ℤ) (hCapEq true)
        (by rw [(hEntry n).2]; exact (hNative n).2)
        (by rw [(hEntry n).2]; exact hPositive n) (hNear (.inr c))
        (by rw [(hEntry n).2]; exact hLWall n) (by rw [(hEntry n).2]; exact hNWall n)
        hnb hm (hShape true (nativeEntry n) (hEntry n).1)
      simpa only [(hEntry n).2] using h
  exact capNative_lateral_or_normal_guard_matrix native nativeSeed (fun i => ((a * M + nativeGap i : ℕ) : ℤ))
    capSeed cell envelope capLower capUpper (guard : ℤ) (fun _ => Int.natCast_nonneg _) hNativeWindow
    (fun i => producerWindowSeed_normal_bounds (native i) (nativeWindow i) (nativeX i) (hPositive i 0).le (hNativeWindow i))
    (fun i => hEnvelope i 3)
    (fun i => capEscapeLeadTail_seed_reserved_normal (q i) (square wide (q i)) (cutAt i) (z i) (band i)
      height wide lead outputHeight (upperAt i) rfl (hDirection i) hLead hOutput (capX i) (hCapRef i))
    (fun i => capEscapeTopologyCell_transverse_nested (corner i) (envelope i) (q i) (cutAt i) (z i)
      height wide lead (upperAt i) (decide ((corner i).lower 1 = A.lower 2)) (hEnvelope i))
    (fun i => capEscapeTopologyCell_reserved_normal (corner i) (q i) (cutAt i) (z i) (band i)
      height wide lead outputHeight (upperAt i) (decide ((corner i).lower 1 = A.lower 2)) rfl (hDirection i)) hAlt

end ContinuousRectangleTilings
