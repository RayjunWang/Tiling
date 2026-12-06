import Theorems.RectangleTilingsRunMetadataTransport

/-!
# Relative positive packet certificates determined by actual source charts

Packet geometry, original-tile positivity and the schedule slot are stored
in relative coordinates. The input-dependent part is just the actual
adjacency of the two source owners. Bounded source witnesses make that
validity predicate a proved function of the normalized coarse chart.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

structure RelativeRunPacket (P : Finset (Box 4)) (window slots extent clearance pitch guard : ℕ) where
  box : HalfOpenLatticeBox 4
  negativeOwner : HalfOpenLatticeBox 4
  positiveOwner : HalfOpenLatticeBox 4
  face : Fin 4
  run : Fin 4
  level : ℤ
  source : Finset (Site 4)
  source_bound : ∀ u ∈ source, u ∈ latticeCube 4 window
  fits : FitsOrientedSharedFace negativeOwner positiveOwner face level box
  slot : ℕ
  slot_lt : slot < slots
  crossed : level - (extent : ℤ) ≤ box.lower face ∧ box.upper face ≤ level+(extent : ℤ)
  lane : ∀ j, j ≠ face → j ≠ run →
    sharedFaceLower negativeOwner positiveOwner j + (clearance : ℤ) + (slot : ℤ)*(pitch : ℤ) ≤ box.lower j ∧
      box.upper j+(guard : ℤ) ≤ sharedFaceLower negativeOwner positiveOwner j+
        (clearance : ℤ)+((slot : ℤ)+1)*(pitch : ℤ)
  tiling : FiniteRegionTiling P box.finsetCells

def RelativeRunPacket.IsRealized {nearFactor gap window slots extent clearance pitch guard : ℕ}
    {P : Finset (Box 4)} (packet : RelativeRunPacket P window slots extent clearance pitch guard)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4) : Prop :=
  ActualCarrierOwnersAdjacent F x (packet.source.image (fun u => anchor+u))
    (packet.negativeOwner.translate anchor) (packet.positiveOwner.translate anchor)

def RelativeRunPacket.toGlobalCarrier {nearFactor gap window slots extent clearance pitch guard : ℕ}
    {P : Finset (Box 4)} (packet : RelativeRunPacket P window slots extent clearance pitch guard)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4)
    (hreal : packet.IsRealized F x anchor) : GlobalRunCarrier F x P slots extent clearance pitch guard where
  box := packet.box.translate anchor
  negativeOwner := packet.negativeOwner.translate anchor
  positiveOwner := packet.positiveOwner.translate anchor
  face := packet.face
  run := packet.run
  level := anchor packet.face+packet.level
  source := packet.source.image (fun u => anchor+u)
  adjacent := hreal
  fits := packet.fits.translate anchor
  slot := packet.slot
  slot_lt := packet.slot_lt
  crossed := by
    have h := packet.crossed
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
    omega
  lane := by
    intro j hjface hjrun
    have h := packet.lane j hjface hjrun
    simp only [sharedFaceLower, HalfOpenLatticeBox.translate, Pi.add_apply]
    simp only [sharedFaceLower] at h
    omega
  tiling := by
    rw [HalfOpenLatticeBox.finsetCells_translate_image]
    exact packet.tiling.translate_image anchor

theorem siteImage_translate_add {d : ℕ} (U : Finset (Site d)) (g h : Site d) :
    (U.image (fun u => h+u)).image (fun u => g+u) = U.image (fun u => (g+h)+u) := by
  rw [Finset.image_image]
  apply Finset.image_congr
  intro u _
  exact (add_assoc g h u).symm

theorem RelativeRunPacket.isRealized_congr {nearFactor gap window slots extent clearance pitch guard : ℕ}
    {P : Finset (Box 4)} (packet : RelativeRunPacket P window slots extent clearance pitch guard)
    (F : RegulatedFaceFamily 4 nearFactor gap) {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : normalizedCoarseChartCode F window x p = normalizedCoarseChartCode F window y q) :
    packet.IsRealized F x p ↔ packet.IsRealized F y q := by
  have transport {x y : FreeBinaryShift 4} {p q : Site 4}
      (he : normalizedCoarseChartCode F window x p = normalizedCoarseChartCode F window y q)
      (hreal : packet.IsRealized F x p) : packet.IsRealized F y q := by
    have hboxes : ∀ u ∈ packet.source.image (fun u => p+u),
        F.boxAt y (q-p+u) = (F.boxAt x u).translate (q-p) := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      apply normalizedCoarseChartCode_site_transport F he
      intro i
      simpa only [Pi.add_apply, add_sub_cancel_left] using (mem_latticeCube v).mp (packet.source_bound v hv) i
    have h := ActualCarrierOwnersAdjacent.transport F x y (q-p)
      (packet.source.image (fun u => p+u)) (packet.negativeOwner.translate p) (packet.positiveOwner.translate p) hboxes hreal
    rw [siteImage_translate_add, HalfOpenLatticeBox.translate_add, HalfOpenLatticeBox.translate_add, sub_add_cancel] at h
    exact h
  exact ⟨transport he, transport he.symm⟩

/-- Relative packet metadata can be selected once per real finite chart.
No pointwise choice is assumed to commute with the lattice action. -/
theorem exists_coherent_relative_run_packet_selection {nearFactor gap window slots extent clearance pitch guard : ℕ}
    {P : Finset (Box 4)} (F : RegulatedFaceFamily 4 nearFactor gap)
    (Allowed : RelativeRunPacket P window slots extent clearance pitch guard → Prop)
    (hexists : ∀ x p, ∃ packet, Allowed packet ∧ packet.IsRealized F x p) :
    ∃ selected : FreeBinaryShift 4 → Site 4 → RelativeRunPacket P window slots extent clearance pitch guard,
      (∀ x p, Allowed (selected x p) ∧ (selected x p).IsRealized F x p) ∧
      (∀ p, IsLocallyConstant (fun x => selected x p)) ∧
      (∀ g x p, selected (shiftFree g x) (g+p) = selected x p) ∧
      ∃ catalogue : Finset (RelativeRunPacket P window slots extent clearance pitch guard), ∀ x p, selected x p ∈ catalogue := by
  apply exists_coherent_relative_chart_selection F window
    (fun x p packet => Allowed packet ∧ packet.IsRealized F x p) hexists
  intro x p y q he packet
  exact and_congr Iff.rfl (packet.isRealized_congr F he)

theorem RelativeRunPacket.realizations_normalized_vector {nearFactor gap window slots extent clearance pitch guard : ℕ}
    {P : Finset (Box 4)} (packet : RelativeRunPacket P window slots extent clearance pitch guard)
    (F : RegulatedFaceFamily 4 nearFactor gap) {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : normalizedCoarseChartCode F window x p = normalizedCoarseChartCode F window y q)
    (hx : packet.IsRealized F x p) (hy : packet.IsRealized F y q) (D : HalfOpenLatticeBox 4) :
    normalizedActualCarrierVector F y P q (packet.toGlobalCarrier F y q hy).box.finsetCells (D.translate q) =
      normalizedActualCarrierVector F x P p (packet.toGlobalCarrier F x p hx).box.finsetCells (D.translate p) := by
  let A := packet.toGlobalCarrier F x p hx
  have hboxes : ∀ u ∈ A.source, F.boxAt y (q-p+u) = (F.boxAt x u).translate (q-p) := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    apply normalizedCoarseChartCode_site_transport F he
    intro i
    simpa only [Pi.add_apply, add_sub_cancel_left] using (mem_latticeCube v).mp (packet.source_bound v hv) i
  have h := A.transport_normalized_vector y p q hboxes (D.translate p)
  change normalizedActualCarrierVector F y P q
    ((packet.box.translate p).translate (q-p)).finsetCells ((D.translate p).translate (q-p)) = _ at h
  rw [HalfOpenLatticeBox.translate_add, HalfOpenLatticeBox.translate_add, sub_add_cancel] at h
  exact h

end ContinuousRectangleTilings
