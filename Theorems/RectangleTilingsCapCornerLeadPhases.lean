import Theorems.RectangleTilingsCapCornerLeadTail
import Theorems.RectangleTilingsCapCornerEscapeChainReadback

/-! The added receiver lead changes only the outgoing normal endpoint.
The cap and its extended body still end on the actual period lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

theorem capEscapeLeadCell_normal_bounds (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead : ℕ) (upper lowerWall : Bool)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z) :
    ∀ v, (if upper then z - (lead : ℤ) else cut) ≤
        (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).lower 0 ∧
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).upper 0 ≤
        (if upper then cut else z + (height : ℤ) + lead) := by
  have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
  intro v
  by_cases hv : v = 3
  · simp only [capEscapeLeadCell, if_pos hv, (capEscapeLeadTail_endpoints q z height wide lead upper).1,
      (capEscapeLeadTail_endpoints q z height wide lead upper).2.1]
    cases upper <;> simp at hDirection ⊢ <;> omega
  · have hb := capEscapeChainCell_normal_bounds C q cut z height wide upper lowerWall hDirection v
    simp only [capEscapeLeadCell, if_neg hv]
    cases upper <;> simp at hb ⊢ <;> omega

theorem capEscapeLeadCell_normal_phases (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead M : ℕ) (upper lowerWall : Bool)
    (hStart : z ≡ cut [ZMOD (M : ℤ)]) (hHeight : M ∣ height) (hLead : M ∣ lead) :
    ∀ v, (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).lower 0 ≡ cut [ZMOD (M : ℤ)] ∧
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v).upper 0 ≡ cut [ZMOD (M : ℤ)] := by
  have hH : (height : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hHeight)
  have hL : (lead : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hLead)
  have hEnd : z + (height : ℤ) ≡ cut [ZMOD (M : ℤ)] := by
    simpa only [add_zero] using hStart.add hH
  have hBefore : z - (lead : ℤ) ≡ cut [ZMOD (M : ℤ)] := by
    simpa only [sub_zero] using hStart.sub hL
  have hAfter : z + (height : ℤ) + lead ≡ cut [ZMOD (M : ℤ)] := by
    simpa only [add_zero] using hEnd.add hL
  intro v
  by_cases hv : v = 3
  · simp only [capEscapeLeadCell, if_pos hv, (capEscapeLeadTail_endpoints q z height wide lead upper).1,
      (capEscapeLeadTail_endpoints q z height wide lead upper).2.1]
    cases upper
    · simpa using And.intro hStart hAfter
    · simpa using And.intro hBefore hEnd
  · simpa only [capEscapeLeadCell, if_neg hv] using
      capEscapeChainCell_normal_phases C q cut z height wide M upper lowerWall hStart hHeight v

theorem capEscapeLead_separation (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide lead capHeight outputHeight : ℕ) (upper lowerWall : Bool)
    (hDir : if upper then z + (height : ℤ) ≤ cut else cut ≤ z) :
    let cap := (inwardCapPrism cut capHeight (!upper) C).finsetCells
    let cell := capEscapeLeadCell C q cut z height wide lead upper lowerWall
    let body := Finset.univ.biUnion (fun v => (cell v).finsetCells)
    let far := ((cell 3).farLayerBox 0 upper outputHeight).finsetCells
    Disjoint body cap ∧ Disjoint cap far ∧ Disjoint body far := by
  classical
  intro cap cell body far
  have capSide (u : Site 3) (hu : u ∈ cap) : if upper then cut ≤ u 0 else u 0 < cut := by
    have h := ((inwardCapPrism cut capHeight (!upper) C).mem_finsetCells_iff u).mp hu 0
    cases upper <;> simp [inwardCapPrism, tailPrismBox] at h ⊢ <;> omega
  have bodySide (u : Site 3) (hu : u ∈ body) :
      (if upper then z - (lead : ℤ) else cut) ≤ u 0 ∧
        u 0 < (if upper then cut else z + (height : ℤ) + lead) := by
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
    have hb := capEscapeLeadCell_normal_bounds C q cut z height wide lead upper lowerWall hDir v
    have h := ((cell v).mem_finsetCells_iff u).mp hv 0
    exact ⟨hb.1.trans h.1, h.2.trans_le hb.2⟩
  have farSide (u : Site 3) (hu : u ∈ far) :
      if upper then u 0 < z - (lead : ℤ) else z + (height : ℤ) + lead ≤ u 0 := by
    have h := (((cell 3).farLayerBox 0 upper outputHeight).mem_finsetCells_iff u).mp hu 0
    cases upper <;> simp [cell, capEscapeLeadCell, capEscapeLeadTail, HalfOpenLatticeBox.farLayerBox,
      HalfOpenLatticeBox.axisSlab, tailPrismBox, Nat.cast_add] at h ⊢ <;> omega
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
  · intro u hb hc
    have hc := capSide u hc
    have hb := bodySide u hb
    cases upper <;> simp at hc hb <;> omega
  · intro u hc hf
    have hc := capSide u hc
    have hf := farSide u hf
    have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
    have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
    cases upper <;> simp at hc hf hDir <;> omega
  · intro u hb hf
    have hb := bodySide u hb
    have hf := farSide u hf
    cases upper <;> simp at hb hf <;> omega

end ContinuousRectangleTilings

