import Theorems.RectangleTilingsExteriorReceiverWindow

/-! Actual frame geometry separates fragments from different unchanged packets. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem DirectedFacePacket.subbox_frame_clearance
    {P : Finset (Box 3)} {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {M a K gap : ℕ} {src dst : V} (W : OrientedFatFaceFrame cell (a * M + gap) src dst)
    {q : RectangleChargeRing P}
    (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) q gap)
    (H : HalfOpenLatticeBox 3) (hPos : ∀ j, H.lower j < H.upper j)
    (hSub : H.finsetCells ⊆ packet.region) :
    ∀ j, W.frame.box.lower j + (gap : ℤ) ≤ H.lower j ∧
      H.upper j + (gap : ℤ) ≤ W.frame.box.upper j := by
  have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos (hSub.trans packet.inside)
  intro j
  have hh := W.frame.trim_clearance (a * M) gap le_rfl j
  have he := hb j
  change W.frame.box.lower j + (gap : ℤ) ≤ ((W.trim (a * M) gap le_rfl).frame.box).lower j ∧
    ((W.trim (a * M) gap le_rfl).frame.box).upper j + (gap : ℤ) ≤ W.frame.box.upper j at hh
  omega

theorem ExteriorReceiver.output_subset_frame {P : Finset (Box 3)} {M a K gap : ℕ}
    {R : HalfOpenLatticeBox 3} (X : ExteriorReceiver P M a K gap R) :
    X.output ⊆ X.frame.frame.box.finsetCells := by
  intro x hx
  have hp := X.packet.inside (Finset.mem_inter.mp hx).2
  apply (X.frame.frame.box.mem_finsetCells_iff _).mpr
  intro j
  have hh := X.frame.frame.trim_clearance (a * M) gap le_rfl j
  change X.frame.frame.box.lower j + (gap : ℤ) ≤ ((X.frame.trim (a * M) gap le_rfl).frame.box).lower j ∧
    ((X.frame.trim (a * M) gap le_rfl).frame.box).upper j + (gap : ℤ) ≤ X.frame.frame.box.upper j at hh
  have he := (((X.frame.trim (a * M) gap le_rfl).frame.box).mem_finsetCells_iff _).mp hp j
  have hg : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
  exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings
