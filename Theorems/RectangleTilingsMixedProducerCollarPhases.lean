import Theorems.RectangleTilingsProducerNormalPhases
import Theorems.RectangleTilingsCapCornerReservedBand

/-! The mixed producers enter the second spine at their true normal
faces, in one common phase and within the original phase interval. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

theorem RawWholeFingerGeometry.fullNative_outputCollar_readback {κ : Type}
    {P : Finset (Box 3)} {M a K gap : ℕ}
    {mesh : ℕ+} {bound capDepth period : ℕ} {A : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth A physical room lo hi phase period)
    (height : ℕ) (hHeight : period ∣ height)
    (hRoom : (wholeFingerWidth bound mesh capDepth : ℤ) + 2 * (height : ℤ) ≤ hi - lo)
    (i : κ) (E : HalfOpenLatticeBox 3) (hE : E.lower 0 = (room i).lower 0 ∧ E.upper 0 = (room i).upper 0)
    (X : ExteriorReceiver P M a K gap E)
    (hRef : X.reflected = inwardProducerOrientation hi ((room i).upper 0) height) :
    lo ≤ X.sourceCollarStart height ∧ X.sourceCollarStart height + (height : ℤ) ≤ hi ∧
    X.sourceCollarStart height ≡ phase [ZMOD (period : ℤ)] ∧
    X.sourceCollarStart height + (height : ℤ) ≡ phase [ZMOD (period : ℤ)] := by
  have hRange := G.native_outlet_orientation_range height hRoom i
  obtain ⟨hl, hu⟩ : lo ≤ X.sourceCollarStart height ∧ X.sourceCollarStart height + (height : ℤ) ≤ hi := by
    simpa only [ExteriorReceiver.sourceCollarStart, hRef, hE.1, hE.2] using hRange
  exact ⟨hl, hu, X.sourceCollar_normal_phases height period phase hHeight
    (by simpa only [hRef, hE.1, hE.2] using G.native_outlet_orientation_phase height hRoom i)⟩

theorem capEscapeLeadTail_outputCollar_readback {P : Finset (Box 3)} {M a K gap : ℕ}
    (C : HalfOpenLatticeBox 2) (q : Site 2) (cut band lo hi : ℤ)
    (height wide lead collar period : ℕ) (upper lowerWall : Bool)
    (hBand : lo ≤ band ∧ band + ((height + lead + collar : ℕ) : ℤ) ≤ hi)
    (hStart : capEscapeTurnStart band lead collar upper ≡ cut [ZMOD (period : ℤ)])
    (hHeight : period ∣ height) (hLead : period ∣ lead) (hCollar : period ∣ collar)
    (hCut : cut ≡ lo [ZMOD (period : ℤ)])
    (X : ExteriorReceiver P M a K gap
      (capEscapeLeadTail q (capEscapeTurnStart band lead collar upper) height wide lead upper))
    (hRef : X.reflected = upper) :
    lo ≤ X.sourceCollarStart collar ∧ X.sourceCollarStart collar + (collar : ℤ) ≤ hi ∧
    X.sourceCollarStart collar ≡ lo [ZMOD (period : ℤ)] ∧
    X.sourceCollarStart collar + (collar : ℤ) ≡ lo [ZMOD (period : ℤ)] := by
  let z := capEscapeTurnStart band lead collar upper
  have hEnds := capEscapeLeadTail_endpoints q z height wide lead upper
  have hRange : lo ≤ X.sourceCollarStart collar ∧ X.sourceCollarStart collar + (collar : ℤ) ≤ hi := by
    have hc : (0 : ℤ) ≤ collar := Int.natCast_nonneg _
    change lo ≤ (if X.reflected then (capEscapeLeadTail q z height wide lead upper).lower 0 - (collar : ℤ)
        else (capEscapeLeadTail q z height wide lead upper).upper 0) ∧ _ 
    rw [ExteriorReceiver.sourceCollarStart, hRef, hEnds.1, hEnds.2.1]
    cases upper <;> simp [z, capEscapeTurnStart, Nat.cast_add] at hBand ⊢ <;> omega
  have hp := capEscapeLeadCell_normal_phases C q cut z height wide lead period upper lowerWall hStart hHeight hLead 3
  change (capEscapeLeadTail q z height wide lead upper).lower 0 ≡ cut [ZMOD (period : ℤ)] ∧
    (capEscapeLeadTail q z height wide lead upper).upper 0 ≡ cut [ZMOD (period : ℤ)] at hp
  have hFace : (if X.reflected then (capEscapeLeadTail q z height wide lead upper).lower 0
      else (capEscapeLeadTail q z height wide lead upper).upper 0) ≡ lo [ZMOD (period : ℤ)] := by
    rw [hRef]
    cases upper
    · exact hp.2.trans hCut
    · exact hp.1.trans hCut
  exact ⟨hRange.1, hRange.2, X.sourceCollar_normal_phases collar period lo hCollar hFace⟩

end ContinuousRectangleTilings

