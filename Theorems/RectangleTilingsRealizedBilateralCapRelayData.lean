import Theorems.RectangleTilingsRealizedBilateralInsetCapRelays
import Theorems.RectangleTilingsBilateralInsetCapProducerGuards
import Theorems.RectangleTilingsProducerCollarInventory

/-! Choose the actual bilateral cap relay witnesses once, retaining
their literal positive regions, placements, grid and phase readbacks. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes
open scoped Classical

structure InsetCapRelayParameters where
  M : ℕ
  a : ℕ
  K : ℕ
  packetGap : ℕ
  height : ℕ
  wide : ℕ
  lead : ℕ
  outputHeight : ℕ
  earlyGap : ℕ
  geometryGap : ℕ
  margin : ℕ
  fat : ℕ
  phase : Site 2
  fine : ℕ
  reach : ℤ

def insetCapRelayCell (p : InsetCapRelayParameters) (A : HalfOpenLatticeBox 3)
    (C : HalfOpenLatticeBox 2) (cut band : ℤ) (q : Site 2) (upper : Bool) : Fin 4 → HalfOpenLatticeBox 3 :=
  capEscapeLeadCell C q cut (capEscapeTurnStart band p.lead p.outputHeight upper) p.height p.wide p.lead upper
    (decide (C.lower 1 = A.lower 2))

def insetCapRelayBody (p : InsetCapRelayParameters) (A : HalfOpenLatticeBox 3)
    (C : HalfOpenLatticeBox 2) (cut band : ℤ) (q : Site 2) (upper : Bool) : Finset (Site 3) :=
  Finset.univ.biUnion (fun v => (insetCapRelayCell p A C cut band q upper v).finsetCells)

structure InsetCapRelayWitness {ν : Type} (P : Finset (Box 3)) (p : InsetCapRelayParameters)
    (A : HalfOpenLatticeBox 3) (B C : HalfOpenLatticeBox 2) (cut : ℤ) (capHeight : ℕ) (upper : Bool)
    (J : Finset ν) (foreign : ν → HalfOpenLatticeBox 3) (interval : EventInterval) where
  band : ℤ
  q : Site 2
  receiver : ExteriorReceiver P p.M p.a p.K p.packetGap (insetCapRelayCell p A C cut band q upper 3)
  band_bounds : interval.lower ≤ band ∧ band + ((p.height + p.lead + p.outputHeight : ℕ) : ℤ) ≤ interval.upper
  q_margin : ∀ j, B.lower j + (p.margin : ℤ) ≤ q j ∧ q j + (p.wide : ℤ) + p.margin ≤ B.upper j
  turn_gap : if decide (C.lower 1 = A.lower 2) then C.upper 1 + (p.fat : ℤ) ≤ q 1
    else q 1 + (p.wide : ℤ) + p.fat ≤ C.lower 1
  square_inside : (square p.wide q).IsNestedIn B
  near_corner : NearSameCapCorner (tailLatticeBox A) C (capEscapeEnvelope C q p.wide) p.reach
  envelope : ∀ v, (tailLatticeBox (insetCapRelayCell p A C cut band q upper v)).IsNestedIn (capEscapeEnvelope C q p.wide)
  far_envelope : (tailLatticeBox ((insetCapRelayCell p A C cut band q upper 3).farLayerBox 0 upper p.outputHeight)).IsNestedIn
    (capEscapeEnvelope C q p.wide)
  grid : ∀ v j, (insetCapRelayCell p A C cut band q upper v).lower j.succ ∈
      wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (p.phase j) p.fine ∧
    (insetCapRelayCell p A C cut band q upper v).upper j.succ ∈
      wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (p.phase j) p.fine
  normal_phase : ∀ v, (insetCapRelayCell p A C cut band q upper v).lower 0 ≡ cut [ZMOD (p.M : ℤ)] ∧
    (insetCapRelayCell p A C cut band q upper v).upper 0 ≡ cut [ZMOD (p.M : ℤ)]
  body_charge : finiteRegionCharge P (insetCapRelayBody p A C cut band q upper) = 0
  foreign_clear : ∀ r ∈ J,
    (insetCapRelayCell p A C cut band q upper 0).SeparatedBy (foreign r) (p.earlyGap : ℤ) ∧
    (insetCapRelayCell p A C cut band q upper 1).SeparatedBy (foreign r) (p.earlyGap : ℤ) ∧
    (insetCapRelayCell p A C cut band q upper 2).SeparatedBy (foreign r) (p.geometryGap : ℤ) ∧
    (insetCapRelayCell p A C cut band q upper 3).SeparatedBy (foreign r) (p.geometryGap : ℤ) ∧
    ((insetCapRelayCell p A C cut band q upper 3).farLayerBox 0 upper p.outputHeight).SeparatedBy (foreign r) (p.geometryGap : ℤ)
  source_eq : receiver.source = insetCapRelayCell p A C cut band q upper 3
  axis_eq : receiver.axis = 0
  reflected_eq : receiver.reflected = upper
  height_eq : receiver.height = p.outputHeight
  frame_inside : ∀ j : Fin 2, (insetCapRelayCell p A C cut band q upper 3).lower j.succ ≤ receiver.frame.frame.box.lower j.succ ∧
    receiver.frame.frame.box.upper j.succ ≤ (insetCapRelayCell p A C cut band q upper 3).upper j.succ
  positive : FiniteRegionTiling P (((inwardCapPrism cut capHeight (!upper) C).finsetCells ∪
    insetCapRelayBody p A C cut band q upper) ∪ receiver.output)
  inverse_charge : finiteRegionCharge P receiver.output = -finiteRegionCharge P (inwardCapPrism cut capHeight (!upper) C).finsetCells

def InsetCapRelayCallback {ι ν : Type} {P : Finset (Box 3)} (p : InsetCapRelayParameters)
    (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2) {I : Finset ι} {R : ι → HalfOpenLatticeBox 3}
    {cut : ℤ} {capHeight : ℕ} {upper : Bool}
    (S : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine cut capHeight upper)
    (J : Finset ν) (foreign : ν → HalfOpenLatticeBox 3) (interval : EventInterval) : Prop :=
  ∀ C : ↥S.corners, ∃ (band : ℤ) (q : Site 2),
    let cell := insetCapRelayCell p A C.val cut band q upper
    let body := insetCapRelayBody p A C.val cut band q upper
    let envelope := capEscapeEnvelope C.val q p.wide
    interval.lower ≤ band ∧ band + ((p.height + p.lead + p.outputHeight : ℕ) : ℤ) ≤ interval.upper ∧
    (∀ j, B.lower j + (p.margin : ℤ) ≤ q j ∧ q j + (p.wide : ℤ) + p.margin ≤ B.upper j) ∧
    (if decide (C.val.lower 1 = A.lower 2) then C.val.upper 1 + (p.fat : ℤ) ≤ q 1
      else q 1 + (p.wide : ℤ) + p.fat ≤ C.val.lower 1) ∧
    (square p.wide q).IsNestedIn B ∧ NearSameCapCorner (tailLatticeBox A) C.val envelope p.reach ∧
    (∀ v, (tailLatticeBox (cell v)).IsNestedIn envelope) ∧
    (tailLatticeBox ((cell 3).farLayerBox 0 upper p.outputHeight)).IsNestedIn envelope ∧
    (∀ v j, (cell v).lower j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (p.phase j) p.fine ∧
      (cell v).upper j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (p.phase j) p.fine) ∧
    (∀ v, (cell v).lower 0 ≡ cut [ZMOD (p.M : ℤ)] ∧ (cell v).upper 0 ≡ cut [ZMOD (p.M : ℤ)]) ∧
    finiteRegionCharge P body = 0 ∧
    (∀ r ∈ J, (cell 0).SeparatedBy (foreign r) (p.earlyGap : ℤ) ∧ (cell 1).SeparatedBy (foreign r) (p.earlyGap : ℤ) ∧
      (cell 2).SeparatedBy (foreign r) (p.geometryGap : ℤ) ∧ (cell 3).SeparatedBy (foreign r) (p.geometryGap : ℤ) ∧
      ((cell 3).farLayerBox 0 upper p.outputHeight).SeparatedBy (foreign r) (p.geometryGap : ℤ)) ∧
    ∃ X : ExteriorReceiver P p.M p.a p.K p.packetGap (cell 3),
      X.source = cell 3 ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = p.outputHeight ∧
      (∀ j : Fin 2, (cell 3).lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
        X.frame.frame.box.upper j.succ ≤ (cell 3).upper j.succ) ∧
      FiniteRegionTiling P (((inwardCapPrism cut capHeight (!upper) C.val).finsetCells ∪ body) ∪ X.output) ∧
      finiteRegionCharge P X.output = -finiteRegionCharge P (inwardCapPrism cut capHeight (!upper) C.val).finsetCells

theorem InsetCapRelayCallback.choose_witnesses {ι ν : Type} {P : Finset (Box 3)} {p : InsetCapRelayParameters}
    {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2} {I : Finset ι} {R : ι → HalfOpenLatticeBox 3}
    {cut : ℤ} {capHeight : ℕ} {upper : Bool}
    {S : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine cut capHeight upper}
    {J : Finset ν} {foreign : ν → HalfOpenLatticeBox 3} {interval : EventInterval}
    (h : InsetCapRelayCallback p A B S J foreign interval) :
    Nonempty (∀ C : ↥S.corners, InsetCapRelayWitness P p A B C.val cut capHeight upper J foreign interval) := by
  have make (C : ↥S.corners) : Nonempty (InsetCapRelayWitness P p A B C.val cut capHeight upper J foreign interval) := by
    obtain ⟨band, q, hStart, hFinish, hQ, hTurn, hSquare, hNear, hEnvelope, hFarEnvelope, hGrid, hPhase,
      hZero, hForeign, X, hSource, hAxis, hRef, hHeight, hFrame, hPositive, hCharge⟩ := h C
    exact ⟨⟨band, q, X, ⟨hStart, hFinish⟩, hQ, hTurn, hSquare, hNear, hEnvelope, hFarEnvelope,
      hGrid, hPhase, hZero, hForeign, hSource, hAxis, hRef, hHeight, hFrame, hPositive, hCharge⟩⟩
  exact ⟨fun C => Classical.choice (make C)⟩

structure RealizedBilateralCapRelayData {ι ν : Type} {P : Finset (Box 3)} (p : InsetCapRelayParameters)
    (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2) {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} (lo hi : ℤ)
    (L : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine lo (phaseCapSideDepth A lo hi false) false)
    (U : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine hi (phaseCapSideDepth A lo hi true) true)
    (J : Finset ν) (foreign : ν → HalfOpenLatticeBox 3) (lowerBand upperBand : EventInterval) where
  left : ∀ C : ↥L.corners, InsetCapRelayWitness P p A B C.val lo (phaseCapSideDepth A lo hi false) false J foreign lowerBand
  right : ∀ C : ↥U.corners, InsetCapRelayWitness P p A B C.val hi (phaseCapSideDepth A lo hi true) true J foreign upperBand

theorem exists_realizedBilateralCapRelayData {ι ν : Type} {P : Finset (Box 3)} {p : InsetCapRelayParameters}
    {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2} {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {lo hi : ℤ}
    (L : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine lo (phaseCapSideDepth A lo hi false) false)
    (U : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine hi (phaseCapSideDepth A lo hi true) true)
    {J : Finset ν} {foreign : ν → HalfOpenLatticeBox 3} {lowerBand upperBand : EventInterval}
    (hL : InsetCapRelayCallback p A B L J foreign lowerBand) (hU : InsetCapRelayCallback p A B U J foreign upperBand) :
    Nonempty (RealizedBilateralCapRelayData p A B lo hi L U J foreign lowerBand upperBand) := by
  obtain ⟨left⟩ := hL.choose_witnesses
  obtain ⟨right⟩ := hU.choose_witnesses
  exact ⟨⟨left, right⟩⟩

namespace RealizedBilateralCapRelayData

variable {ι ν : Type} {P : Finset (Box 3)} {p : InsetCapRelayParameters}
  {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2} {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {lo hi : ℤ}
  {L : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine lo (phaseCapSideDepth A lo hi false) false}
  {U : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine hi (phaseCapSideDepth A lo hi true) true}
  {J : Finset ν} {foreign : ν → HalfOpenLatticeBox 3} {lowerBand upperBand : EventInterval}
  (D : RealizedBilateralCapRelayData p A B lo hi L U J foreign lowerBand upperBand)

def witness (i : InsetCapProducerIndex L U) : InsetCapRelayWitness P p A B (insetCapProducerCorner L U i)
    (insetCapProducerCut L U i) (phaseCapSideDepth A lo hi (insetCapProducerUpper L U i)) (insetCapProducerUpper L U i)
    J foreign (if insetCapProducerUpper L U i then upperBand else lowerBand) := by
  cases i with
  | inl i => exact D.left i
  | inr i => exact D.right i

def band (i : InsetCapProducerIndex L U) : ℤ := (D.witness i).band

def q (i : InsetCapProducerIndex L U) : Site 2 := (D.witness i).q

def cell (i : InsetCapProducerIndex L U) : Fin 4 → HalfOpenLatticeBox 3 :=
  insetCapRelayCell p A (insetCapProducerCorner L U i) (insetCapProducerCut L U i) (D.band i) (D.q i) (insetCapProducerUpper L U i)

def body (i : InsetCapProducerIndex L U) : Finset (Site 3) := Finset.univ.biUnion fun v => (D.cell i v).finsetCells

def receiver (i : InsetCapProducerIndex L U) : ExteriorReceiver P p.M p.a p.K p.packetGap (D.cell i 3) := (D.witness i).receiver

def output (i : InsetCapProducerIndex L U) : Finset (Site 3) := (D.receiver i).output

def cornerRegion : InsetCapProducerIndex L U → Finset (Site 3) := by
  let _keepData := D
  exact Sum.elim
    (fun C => (inwardCapPrism lo (phaseCapSideDepth A lo hi false) true C.val).finsetCells)
    (fun C => (inwardCapPrism hi (phaseCapSideDepth A lo hi true) false C.val).finsetCells)

theorem positive (i : InsetCapProducerIndex L U) :
    FiniteRegionTiling P ((D.cornerRegion i ∪ D.body i) ∪ D.output i) := by
  cases i with
  | inl i => exact (D.left i).positive
  | inr i => exact (D.right i).positive

theorem inverse_charge (i : InsetCapProducerIndex L U) :
    finiteRegionCharge P (D.output i) = -finiteRegionCharge P (D.cornerRegion i) := by
  cases i with
  | inl i => exact (D.left i).inverse_charge
  | inr i => exact (D.right i).inverse_charge

theorem inventory (hLo : A.lower 0 ≤ lo) (hSpan : lo ≤ hi) (hHi : hi ≤ A.upper 0) :
    Fintype.card (InsetCapProducerIndex L U) ≤ 8 ∧
    (L.ordinary ∪ U.ordinary) ∪ Finset.univ.biUnion D.cornerRegion =
      phaseCapCells A 0 lo hi \ I.biUnion (fun i => (R i).finsetCells) ∧
    Disjoint (L.ordinary ∪ U.ordinary) (Finset.univ.biUnion D.cornerRegion) ∧
    (Pairwise fun i j => Disjoint (D.cornerRegion i) (D.cornerRegion j)) ∧
    FiniteRegionTiling P (L.ordinary ∪ U.ordinary) :=
  InsetLiteralCapPartition.combine_originalCaps A B I R p.phase p.fine lo hi hLo hSpan hHi L U

theorem sourceCollar_phases (collarHeight : ℕ) (hHeight : p.M ∣ collarHeight)
    (hHi : hi ≡ lo [ZMOD (p.M : ℤ)]) (i : InsetCapProducerIndex L U) :
    (D.receiver i).sourceCollarStart collarHeight ≡ lo [ZMOD (p.M : ℤ)] ∧
      (D.receiver i).sourceCollarStart collarHeight + (collarHeight : ℤ) ≡ lo [ZMOD (p.M : ℤ)] := by
  have hCut : insetCapProducerCut L U i ≡ lo [ZMOD (p.M : ℤ)] := by
    cases i with
    | inl i => exact Int.ModEq.refl lo
    | inr i => exact hHi
  have hPh := (D.witness i).normal_phase 3
  apply (D.receiver i).sourceCollar_normal_phases collarHeight p.M lo hHeight
  cases h : (D.receiver i).reflected <;> simp only [h, Bool.false_eq_true, if_false, if_true]
  · exact hPh.2.trans hCut
  · exact hPh.1.trans hCut

end RealizedBilateralCapRelayData

end ContinuousRectangleTilings
