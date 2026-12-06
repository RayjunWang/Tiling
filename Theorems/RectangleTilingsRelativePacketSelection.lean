import Theorems.RectangleTilingsRelativeRunPackets

/-!
# Finite-key selection of normalized positive packet metadata

An auxiliary finite key can include a request color. It is not assumed to
be determined by the coarse chart. Relative positive carriers can be
normalized from actual ones and selected coherently by the joint key.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem exists_coherent_finite_key_selection {d : ℕ} {Key Y : Type*} [Finite Key]
    (key : FreeBinaryShift d → Site d → Key)
    (hlocal : ∀ p, IsLocallyConstant (fun x => key x p))
    (hshift : ∀ g x p, key (shiftFree g x) (g+p) = key x p)
    (Valid : FreeBinaryShift d → Site d → Y → Prop) (hexists : ∀ x p, ∃ y, Valid x p y)
    (hcongr : ∀ x p x' p', key x p = key x' p' → ∀ y, Valid x p y ↔ Valid x' p' y) :
    ∃ selected : FreeBinaryShift d → Site d → Y,
      (∀ x p, Valid x p (selected x p)) ∧
      (∀ p, IsLocallyConstant (fun x => selected x p)) ∧
      (∀ g x p, selected (shiftFree g x) (g+p) = selected x p) ∧
      ∃ catalogue : Finset Y, ∀ x p, selected x p ∈ catalogue := by
  let realized := {c : Key // ∃ x p, key x p = c}
  have hvalid (c : realized) : ∃ y, ∀ x p, key x p = c.val → Valid x p y := by
    obtain ⟨x, p, hxp⟩ := c.property
    obtain ⟨y, hy⟩ := hexists x p
    exact ⟨y, fun x' p' he => (hcongr x p x' p' (hxp.trans he.symm) y).mp hy⟩
  choose choice hchoice using hvalid
  let code (x : FreeBinaryShift d) (p : Site d) : realized := ⟨key x p, x, p, rfl⟩
  have hcode (p : Site d) : IsLocallyConstant (fun x => code x p) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [(hlocal p).eventually_eq x] with y hy
    exact Subtype.ext hy
  refine ⟨fun x p => choice (code x p), ?_, ?_, ?_, ?_⟩
  · intro x p
    exact hchoice (code x p) x p rfl
  · intro p
    exact (hcode p).comp choice
  · intro g x p
    exact congrArg choice (Subtype.ext (hshift g x p))
  · letI : Fintype realized := Fintype.ofFinite realized
    exact ⟨Finset.univ.image choice, fun x p => Finset.mem_image.mpr ⟨code x p, Finset.mem_univ _, rfl⟩⟩

def GlobalRunCarrier.normalize {nearFactor gap window slots extent clearance pitch guard : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    (A : GlobalRunCarrier F x P slots extent clearance pitch guard) (anchor : Site 4)
    (hsource : ∀ u ∈ A.source, CoordinateDistLE window u anchor) :
    RelativeRunPacket P window slots extent clearance pitch guard where
  box := A.box.translate (-anchor)
  negativeOwner := A.negativeOwner.translate (-anchor)
  positiveOwner := A.positiveOwner.translate (-anchor)
  face := A.face
  run := A.run
  level := -anchor A.face+A.level
  source := A.source.image (fun u => -anchor+u)
  source_bound := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have h := (coordinateDistLE_iff_sub_mem_cube v anchor).mp (hsource v hv)
    simpa only [show -anchor+v = v-anchor by abel] using h
  fits := A.fits.translate (-anchor)
  slot := A.slot
  slot_lt := A.slot_lt
  crossed := by
    have h := A.crossed
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
    omega
  lane := by
    intro j hjface hjrun
    have h := A.lane j hjface hjrun
    simp only [sharedFaceLower, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
    simp only [sharedFaceLower] at h
    omega
  tiling := by
    rw [HalfOpenLatticeBox.finsetCells_translate_image]
    exact A.tiling.translate_image (-anchor)

theorem GlobalRunCarrier.normalize_isRealized {nearFactor gap window slots extent clearance pitch guard : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    (A : GlobalRunCarrier F x P slots extent clearance pitch guard) (anchor : Site 4)
    (hsource : ∀ u ∈ A.source, CoordinateDistLE window u anchor) :
    (A.normalize anchor hsource).IsRealized F x anchor := by
  change ActualCarrierOwnersAdjacent F x
    ((A.source.image (fun u => -anchor+u)).image (fun u => anchor+u))
    ((A.negativeOwner.translate (-anchor)).translate anchor)
    ((A.positiveOwner.translate (-anchor)).translate anchor)
  rw [siteImage_translate_add, HalfOpenLatticeBox.translate_add, HalfOpenLatticeBox.translate_add, add_neg_cancel,
    HalfOpenLatticeBox.translate_zero, HalfOpenLatticeBox.translate_zero]
  simpa only [zero_add, Finset.image_id'] using A.adjacent

theorem GlobalRunCarrier.normalize_reconstruct_box {nearFactor gap window slots extent clearance pitch guard : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    (A : GlobalRunCarrier F x P slots extent clearance pitch guard) (anchor : Site 4)
    (hsource : ∀ u ∈ A.source, CoordinateDistLE window u anchor) :
    ((A.normalize anchor hsource).toGlobalCarrier F x anchor (A.normalize_isRealized anchor hsource)).box = A.box := by
  change (A.box.translate (-anchor)).translate anchor = A.box
  rw [HalfOpenLatticeBox.translate_add, add_neg_cancel, HalfOpenLatticeBox.translate_zero]

def optionRelativeRunPacketRealized {nearFactor gap window slots extent clearance pitch guard : ℕ}
    {P : Finset (Box 4)} (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4) :
    Option (RelativeRunPacket P window slots extent clearance pitch guard) → Prop
  | none => True
  | some packet => packet.IsRealized F x p

theorem exists_coherent_relative_packet_choices_with_aux
    {nearFactor gap window slots extent clearance pitch guard : ℕ} {P : Finset (Box 4)}
    {Aux : Type*} [Finite Aux] (F : RegulatedFaceFamily 4 nearFactor gap)
    (aux : FreeBinaryShift 4 → Site 4 → Aux)
    (hauxlocal : ∀ p, IsLocallyConstant (fun x => aux x p))
    (hauxshift : ∀ g x p, aux (shiftFree g x) (g+p) = aux x p)
    (Allowed : (NormalizedCoarseChartCode 4 window (window+3*F.scale) × Aux) →
      Option (RelativeRunPacket P window slots extent clearance pitch guard) → Prop)
    (hexists : ∀ x p, ∃ packet,
      Allowed (normalizedCoarseChartCode F window x p, aux x p) packet ∧ optionRelativeRunPacketRealized F x p packet) :
    ∃ selected : FreeBinaryShift 4 → Site 4 → Option (RelativeRunPacket P window slots extent clearance pitch guard),
      (∀ x p, Allowed (normalizedCoarseChartCode F window x p, aux x p) (selected x p) ∧
        optionRelativeRunPacketRealized F x p (selected x p)) ∧
      (∀ p, IsLocallyConstant (fun x => selected x p)) ∧
      (∀ g x p, selected (shiftFree g x) (g+p) = selected x p) ∧
      ∃ catalogue : Finset (Option (RelativeRunPacket P window slots extent clearance pitch guard)),
        ∀ x p, selected x p ∈ catalogue := by
  let key (x : FreeBinaryShift 4) (p : Site 4) := (normalizedCoarseChartCode F window x p, aux x p)
  apply exists_coherent_finite_key_selection key
    (fun p => (normalizedCoarseChartCode_isLocallyConstant F window p).prodMk (hauxlocal p))
    (fun g x p => Prod.ext (normalizedCoarseChartCode_translate F window g x p) (hauxshift g x p))
    (fun x p packet => Allowed (key x p) packet ∧ optionRelativeRunPacketRealized F x p packet) hexists
  intro x p y q he packet
  rw [he]
  apply and_congr Iff.rfl
  cases packet with
  | none => rfl
  | some packet => exact packet.isRealized_congr F (congrArg Prod.fst he)

end ContinuousRectangleTilings
