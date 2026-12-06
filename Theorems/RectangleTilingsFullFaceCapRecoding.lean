import Theorems.RectangleTilingsBoundaryCapRecoding
import Theorems.RectangleTilingsBoundaryReceiverBand

/-! A fixed periodic band restores the entire boundary face around an inset cap receiver. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

theorem FiniteRegionTiling.join_receiverBand {P : Finset (Box 3)}
    {cap receiver later output band : Finset (Site 3)}
    (hReceiver : receiver ⊆ band) (hCap : Disjoint cap band)
    (hLater : Disjoint later band) (hOutput : Disjoint output band)
    (hRecoder : FiniteRegionTiling P ((cap ∪ (receiver ∪ later)) ∪ output))
    (hBand : FiniteRegionTiling P (band \ receiver)) :
    FiniteRegionTiling P (((cap ∪ band) ∪ later) ∪ output) := by
  have hd : Disjoint ((cap ∪ (receiver ∪ later)) ∪ output) (band \ receiver) := by
    apply Finset.disjoint_left.mpr
    intro u hu hb
    obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hb
    rcases Finset.mem_union.mp hu with hc | ho
    · rcases Finset.mem_union.mp hc with hc | hr
      · exact Finset.disjoint_left.mp hCap hc hb
      · rcases Finset.mem_union.mp hr with hr | hl
        · exact hn hr
        · exact Finset.disjoint_left.mp hLater hl hb
    · exact Finset.disjoint_left.mp hOutput ho hb
  have he : (((cap ∪ (receiver ∪ later)) ∪ output) ∪ (band \ receiver)) =
      (((cap ∪ band) ∪ later) ∪ output) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (((hc | (hr | hl)) | ho) | ⟨hb, _⟩)
      · exact Or.inl (Or.inl (Or.inl hc))
      · exact Or.inl (Or.inl (Or.inr (hReceiver hr)))
      · exact Or.inl (Or.inr hl)
      · exact Or.inr ho
      · exact Or.inl (Or.inl (Or.inr hb))
    · rintro (((hc | hb) | hl) | ho)
      · exact Or.inl (Or.inl (Or.inl hc))
      · by_cases hr : u ∈ receiver
        · exact Or.inl (Or.inl (Or.inr (Or.inl hr)))
        · exact Or.inr ⟨hb, hr⟩
      · exact Or.inl (Or.inl (Or.inr (Or.inr hl)))
      · exact Or.inl (Or.inr ho)
  exact he ▸ hRecoder.union hBand hd

theorem receiverBand_charge_readback {P : Finset (Box 3)}
    {cap receiver later band : Finset (Site 3)}
    (hReceiver : receiver ⊆ band) (hCap : Disjoint cap band) (hLater : Disjoint later band)
    (hBand : FiniteRegionTiling P (band \ receiver)) :
    finiteRegionCharge P ((cap ∪ band) ∪ later) = finiteRegionCharge P (cap ∪ (receiver ∪ later)) := by
  have hd : Disjoint (cap ∪ (receiver ∪ later)) (band \ receiver) := by
    apply Finset.disjoint_left.mpr
    intro u hu hb
    obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hb
    rcases Finset.mem_union.mp hu with hc | hr
    · exact Finset.disjoint_left.mp hCap hc hb
    · rcases Finset.mem_union.mp hr with hr | hl
      · exact hn hr
      · exact Finset.disjoint_left.mp hLater hl hb
  have he : (cap ∪ (receiver ∪ later)) ∪ (band \ receiver) = (cap ∪ band) ∪ later := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((hc | (hr | hl)) | ⟨hb, _⟩)
      · exact Or.inl (Or.inl hc)
      · exact Or.inl (Or.inr (hReceiver hr))
      · exact Or.inr hl
      · exact Or.inl (Or.inr hb)
    · rintro ((hc | hb) | hl)
      · exact Or.inl (Or.inl hc)
      · by_cases hr : u ∈ receiver
        · exact Or.inl (Or.inr (Or.inl hr))
        · exact Or.inr ⟨hb, hr⟩
      · exact Or.inl (Or.inr (Or.inr hl))
  rw [← he, finiteRegionCharge_union _ _ _ hd, hBand.charge_eq_zero, add_zero]

theorem boundaryReceiverBand_disjoint_host_cap (host : HalfOpenLatticeBox 3)
    (axis : Fin 3) (reflected : Bool) (oldHeight buffer wing capHeight : ℕ) :
    Disjoint host.finsetCells (boundaryReceiverBand host axis reflected oldHeight buffer wing).finsetCells ∧
      Disjoint (boundaryReceiverCap host axis reflected oldHeight buffer wing capHeight).finsetCells
        (boundaryReceiverBand host axis reflected oldHeight buffer wing).finsetCells := by
  have hNear := boundaryBufferedReceiver_near host axis reflected oldHeight buffer wing
  have hMeet := boundaryReceiverCap_seed_meet host axis reflected oldHeight buffer wing capHeight
  have hKeep := (fixedReceiverBuffer_keeps_cap_face
    (boundaryReceiverSeed host axis reflected oldHeight buffer wing) axis reflected buffer).1
  constructor
  · apply Finset.disjoint_left.mpr
    intro u hh hb
    have hh := (host.mem_finsetCells_iff u).mp hh axis
    have hbu := ((boundaryReceiverBand host axis reflected oldHeight buffer wing).mem_finsetCells_iff u).mp hb axis
    simp only [boundaryReceiverBand, HalfOpenLatticeBox.axisSlab, Function.update_self] at hbu
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hNear <;> omega
  · apply Finset.disjoint_left.mpr
    intro u hc hb
    have hc := ((boundaryReceiverCap host axis reflected oldHeight buffer wing capHeight).mem_finsetCells_iff u).mp hc axis
    have hb := ((boundaryReceiverBand host axis reflected oldHeight buffer wing).mem_finsetCells_iff u).mp hb axis
    simp only [boundaryReceiverBand, HalfOpenLatticeBox.axisSlab, Function.update_self] at hb
    change (if reflected then (boundaryBufferedReceiver host axis reflected oldHeight buffer wing).upper axis =
      (boundaryReceiverSeed host axis reflected oldHeight buffer wing).upper axis else
      (boundaryBufferedReceiver host axis reflected oldHeight buffer wing).lower axis =
      (boundaryReceiverSeed host axis reflected oldHeight buffer wing).lower axis) at hKeep
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hMeet hKeep <;> omega

def boundaryFullCap (host : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (oldHeight buffer wing capHeight : ℕ) : HalfOpenLatticeBox 3 :=
  let cap := boundaryReceiverCap host axis reflected oldHeight buffer wing capHeight
  host.axisSlab axis (if reflected then host.upper axis else cap.lower axis)
    (if reflected then cap.upper axis else host.lower axis)

theorem boundaryCap_band_union (host : HalfOpenLatticeBox 3)
    (axis : Fin 3) (reflected : Bool) (oldHeight buffer wing capHeight : ℕ) :
    (boundaryReceiverCap host axis reflected oldHeight buffer wing capHeight).finsetCells ∪
      (boundaryReceiverBand host axis reflected oldHeight buffer wing).finsetCells =
        (boundaryFullCap host axis reflected oldHeight buffer wing capHeight).finsetCells := by
  classical
  ext u
  simp only [Finset.mem_union, boundaryFullCap, boundaryReceiverCap, boundaryReceiverBand,
    HalfOpenLatticeBox.mem_axisSlab_finsetCells]
  cases reflected
  · simp only [Bool.false_eq_true, if_false, if_true, boundaryBufferedReceiver, fixedReceiverBuffer,
      HalfOpenLatticeBox.axisSlab, Function.update_self, boundaryReceiverSeed]
    constructor
    · rintro (⟨ha, hb, ht⟩ | ⟨ha, hb, ht⟩) <;> exact ⟨by omega, by omega, ht⟩
    · rintro ⟨ha, hb, ht⟩
      by_cases hm : u axis < host.lower axis - (buffer : ℤ) - oldHeight
      · exact Or.inl ⟨ha, hm, ht⟩
      · exact Or.inr ⟨by omega, by omega, ht⟩
  · simp only [Bool.false_eq_true, if_false, if_true, boundaryBufferedReceiver, fixedReceiverBuffer,
      HalfOpenLatticeBox.axisSlab, Function.update_self, boundaryReceiverSeed]
    constructor
    · rintro (⟨ha, hb, ht⟩ | ⟨ha, hb, ht⟩) <;> exact ⟨by omega, by omega, ht⟩
    · rintro ⟨ha, hb, ht⟩
      by_cases hm : u axis < host.upper axis + (buffer : ℤ) + oldHeight
      · exact Or.inr ⟨by omega, hm, ht⟩
      · exact Or.inl ⟨by omega, hb, ht⟩

theorem FiniteRegionTiling.close_boundaryCap_band {P : Finset (Box 3)}
    (host : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (oldHeight buffer wing capHeight depth : ℕ) (output : Finset (Site 3))
    (hCross : ∀ j ≠ axis, 2 * (wing : ℤ) ≤ host.upper j - host.lower j)
    (hGeometry : LateCapReceiverCellGeometry wing host
      (boundaryBufferedReceiver host axis reflected oldHeight buffer wing)
      (lateCapReceiverPrefix host (boundaryBufferedReceiver host axis reflected oldHeight buffer wing) axis reflected depth) axis reflected)
    (hOutput : output ⊆ host.finsetCells)
    (hRecoder : FiniteRegionTiling P
      (((boundaryReceiverCap host axis reflected oldHeight buffer wing capHeight).finsetCells ∪
        ((boundaryBufferedReceiver host axis reflected oldHeight buffer wing).finsetCells ∪
          (lateCapReceiverPrefix host (boundaryBufferedReceiver host axis reflected oldHeight buffer wing) axis reflected depth).finsetCells)) ∪ output))
    (hBand : FiniteRegionTiling P
      ((boundaryReceiverBand host axis reflected oldHeight buffer wing).finsetCells \
        (boundaryBufferedReceiver host axis reflected oldHeight buffer wing).finsetCells)) :
    FiniteRegionTiling P
      (((boundaryFullCap host axis reflected oldHeight buffer wing capHeight).finsetCells ∪
        (lateCapReceiverPrefix host (boundaryBufferedReceiver host axis reflected oldHeight buffer wing) axis reflected depth).finsetCells) ∪ output) := by
  have hNested := (boundaryReceiverBand_geometry host axis reflected oldHeight buffer wing hCross).1
  obtain ⟨hHost, hCap⟩ := boundaryReceiverBand_disjoint_host_cap host axis reflected oldHeight buffer wing capHeight
  have hLate := Finset.disjoint_left.mpr fun u hu hb => Finset.disjoint_left.mp hHost
    (hGeometry.nested.finsetCells_subset hu) hb
  have hOut := Finset.disjoint_left.mpr fun u hu hb => Finset.disjoint_left.mp hHost (hOutput hu) hb
  have hh := hRecoder.join_receiverBand hNested.finsetCells_subset hCap hLate hOut hBand
  rw [boundaryCap_band_union] at hh
  exact hh

end ContinuousRectangleTilings
