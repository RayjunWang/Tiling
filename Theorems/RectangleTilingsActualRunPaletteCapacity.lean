import Theorems.RectangleTilingsActualGlobalPositiveUnion

/-!
# Positive run room from actual regulated face intervals

The face origin is a literal shared lower endpoint. Actual regulated widths
and tangential overlaps, together with one finite slot budget, derive every
room inequality. No full face-room layout is an input.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def actualFacePaletteBase (D E : HalfOpenLatticeBox 4) (face : Fin 4) (level : ℤ) : Site 4 :=
  fun i => if i = face then level else sharedFaceLower D E i

theorem actual_protectedRunFaceRoom {nearFactor gap slots pitch clearance extent : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {U : Finset (Site 4)} {D E : HalfOpenLatticeBox 4}
    (hadj : ActualCarrierOwnersAdjacent F x U D E) (hnear : 1 ≤ nearFactor * F.scale)
    (face run : Fin 4) (level start : ℤ) (L : ℕ)
    (hDface : D.upper face = level) (hEface : E.lower face = level)
    (hoverlap : ∀ i ≠ face, sharedFaceLower D E i < sharedFaceUpper D E i)
    (hextent : extent ≤ gap) (hbudget : 2 * clearance + slots * pitch ≤ gap)
    (slot : Fin slots)
    (hinterval : sharedFaceLower D E run ≤ start ∧ start + (L : ℤ) ≤ sharedFaceUpper D E run) :
    ProtectedRunFaceRoom D E (actualFacePaletteBase D E face level) face run
      (extent : ℤ) (pitch : ℤ) (clearance : ℤ) slot.val (fun _ => true) start L := by
  have hadj' := hadj
  obtain ⟨_, u, _, v, _, _, huD, hvE⟩ := hadj
  have hDw := (F.boxAt_width x u face).1
  have hEw := (F.boxAt_width x v face).1
  rw [huD] at hDw
  rw [hvE] at hEw
  have he : (extent : ℤ) ≤ gap := by exact_mod_cast hextent
  have hbase : actualFacePaletteBase D E face level face = level := by simp [actualFacePaletteBase]
  refine ⟨by simpa [actualFacePaletteBase] using hDface,
    by simpa [actualFacePaletteBase] using hEface, ?_, ?_, hinterval, ?_⟩
  · rw [hbase]
    omega
  · rw [hbase]
    omega
  · intro i hiface _
    have hwidth := hadj'.tangent_overlap_gap hnear i (hoverlap i hiface)
    have hf := private_slots_fit_interval (sharedFaceLower D E i) (sharedFaceUpper D E i)
      gap slots pitch clearance hwidth hbudget slot
    have hc : (0 : ℤ) ≤ clearance := Nat.cast_nonneg _
    simp only [protectedLaneLower, if_true, actualFacePaletteBase, if_neg hiface]
    simp only [add_mul, one_mul] at hf
    exact ⟨by omega, by omega⟩

theorem actualFacePaletteBase_levels {nearFactor gap A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4)
    {D E : HalfOpenLatticeBox 4} (hD : D ∈ nearbyAssignedBoxes F x A anchor)
    (hE : E ∈ nearbyAssignedBoxes F x A anchor) (face : Fin 4) (level : ℤ)
    (hface : D.upper face = level) (i : Fin 4) :
    actualFacePaletteBase D E face level i ∈ actualEndpointLevels F x A anchor i := by
  apply (mem_actualEndpointLevels F x A anchor i _).mpr
  by_cases hi : i = face
  · subst i
    exact ⟨D, hD, Or.inr (by simpa [actualFacePaletteBase] using hface.symm)⟩
  · simp only [actualFacePaletteBase, if_neg hi]
    by_cases hle : D.lower i ≤ E.lower i
    · exact ⟨E, hE, Or.inl (max_eq_right hle)⟩
    · exact ⟨D, hD, Or.inl (max_eq_left (le_of_not_ge hle))⟩

theorem actual_sharedFace_carrier_near_chart {nearFactor gap A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4)
    {D E B : HalfOpenLatticeBox 4} {face : Fin 4} {level : ℤ}
    (hD : D ∈ nearbyAssignedBoxes F x A anchor) (hE : E ∈ nearbyAssignedBoxes F x A anchor)
    (hfit : FitsOrientedSharedFace D E face level B) {z : Site 4} (hz : z ∈ B.cells) :
    CoordinateDistLE ((A + 3) * F.scale) z anchor := by
  have hnear {C : HalfOpenLatticeBox 4} (hC : C ∈ nearbyAssignedBoxes F x A anchor)
      (hzC : z ∈ C.cells) : CoordinateDistLE ((A + 3) * F.scale) z anchor := by
    obtain ⟨u, hu, huc⟩ := nearbyAssignedBoxes_site_witness F x A anchor hC
    have hzu : CoordinateDistLE (3 * F.scale) z u :=
      actual_coarse_site_near_reference F x u (hu.symm ▸ hzC)
    exact (hzu.triangle huc).mono (by nlinarith)
  by_cases hneg : z face < level
  · exact hnear hD ((hfit.owner_cells hz).1 hneg)
  · exact hnear hE ((hfit.owner_cells hz).2 (by omega))

def CenteredPositiveRunPacket.toActualProtectedPositivePacket
    {nearFactor gap A M a K slots pitch clearance guard : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4)
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3}
    {hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    {U : Finset (Site 4)} {D E : HalfOpenLatticeBox 4} (level : ℤ)
    (hadj : ActualCarrierOwnersAdjacent F x U D E) (hnear : 1 ≤ nearFactor * F.scale)
    (hD : D ∈ nearbyAssignedBoxes F x A anchor) (hE : E ∈ nearbyAssignedBoxes F x A anchor)
    (hDface : D.upper (run.succAbove (axes 0)) = level)
    (hEface : E.lower (run.succAbove (axes 0)) = level)
    (hoverlap : ∀ i ≠ run.succAbove (axes 0), sharedFaceLower D E i < sharedFaceUpper D E i)
    (hextent : a * M ≤ gap) (hbudget : 2 * clearance + slots * pitch ≤ gap)
    (slot : Fin slots) (hm : m ≤ K)
    (hwidth : (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch)
    (hinterval : sharedFaceLower D E run ≤ start ∧ start + (L : ℤ) ≤ sharedFaceUpper D E run)
    (packet : CenteredPositiveRunPacket P run axes M a hM c
      (protectedRunOrigin run (actualFacePaletteBase D E (run.succAbove (axes 0)) level)
        pitch clearance slot.val (fun _ => true)) guard start L hL m) :
    ActualProtectedPositivePacket F x P A (A + 3) (a * M) pitch clearance anchor slot.val
      (.rod (run.succAbove (axes 0)) run) := by
  let center := actualFacePaletteBase D E (run.succAbove (axes 0)) level
  have hcenter : center (run.succAbove (axes 0)) = level := by simp [center, actualFacePaletteBase]
  have hroom := actual_protectedRunFaceRoom hadj hnear (run.succAbove (axes 0)) run level start L
    hDface hEface hoverlap hextent hbudget slot hinterval
  refine ⟨center, packet.toProtectedPositivePacket center pitch clearance slot.val (fun _ => true) hm hwidth,
    actualFacePaletteBase_levels F x anchor hD hE _ level hDface, ?_⟩
  intro k z hz
  have hfit := packet.protected_fits center pitch clearance slot.val (fun _ => true) hm hwidth D E
    hroom.negative_face hroom.positive_face hroom.negative_room hroom.positive_room
    hroom.literal_interval hroom.private_room k
  exact actual_sharedFace_carrier_near_chart F x anchor hD hE hfit hz

/-- For a finite projected alphabet, packet size is fixed before every
physical face, private index and literal normal interval. Actual face room
then follows from regulated widths and the scalar capacity budget. -/
theorem TwoAxisCondition.exists_actualRunPalette_bound {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (run : Fin 4) (M a : ℕ) (hMpos : 0 < M)
    (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P run))) :
    ∃ K : ℕ, ∀ {nearFactor gap slots pitch clearance guard : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
      (axes : Fin 3 ≃ Fin 3) (c : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P run)),
      c ∈ W → ∀ (U : Finset (Site 4)) (D E : HalfOpenLatticeBox 4)
      (_hadj : ActualCarrierOwnersAdjacent F x U D E) (level start : ℤ) (L : ℕ) (hL : M ∣ L),
      1 ≤ nearFactor * F.scale →
      D.upper (run.succAbove (axes 0)) = level → E.lower (run.succAbove (axes 0)) = level →
      (∀ i ≠ run.succAbove (axes 0), sharedFaceLower D E i < sharedFaceUpper D E i) →
      a * M ≤ gap → 2 * clearance + slots * pitch ≤ gap →
      (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch →
      ∀ slot : Fin slots,
      sharedFaceLower D E run ≤ start ∧ start + (L : ℤ) ≤ sharedFaceUpper D E run →
      let center := actualFacePaletteBase D E (run.succAbove (axes 0)) level
      ∃ m ≤ K, ∃ packet : CenteredPositiveRunPacket P run axes M a hM
        (projectedAxisShift (ContinuousRectangleTilings.deleteAxisPalette P run) (axes 0) (-level) c)
        (protectedRunOrigin run center pitch clearance slot.val (fun _ => true)) guard start L hL m,
        FiniteRegionTiling P (packet.shiftedRegion level) ∧ ∀ H,
          actualCarrierVector F x P (packet.shiftedRegion level) H =
            (if H = D then projectedRunChargeMap P run M (fun C hC => hM C hC run) start L hL c else 0) +
            (if H = E then -(projectedRunChargeMap P run M (fun C hC => hM C hC run) start L hL c) else 0) := by
  obtain ⟨K, hK⟩ := hP.uniform_shifted_run_packet_bound run M a hMpos ha haM hM W
  refine ⟨K, ?_⟩
  intro nearFactor gap slots pitch clearance guard F x axes c hc U D E hadj level start L hL
    hnear hDface hEface hoverlap hextent hbudget hwidth slot hinterval
  dsimp only
  let center := actualFacePaletteBase D E (run.succAbove (axes 0)) level
  have hcenter : center (run.succAbove (axes 0)) = level := by simp [center, actualFacePaletteBase]
  obtain ⟨m, hm, hpacket⟩ := hK axes c hc level
  obtain ⟨packet⟩ := hpacket (protectedRunOrigin run center pitch clearance slot.val (fun _ => true)) guard start L hL
  have hroom := actual_protectedRunFaceRoom hadj hnear (run.succAbove (axes 0)) run level start L
    hDface hEface hoverlap hextent hbudget slot hinterval
  have hD : ∃ u, F.boxAt x u = D := by obtain ⟨_, u, _, _, _, _, hu, _⟩ := hadj; exact ⟨u, hu⟩
  have hE : ∃ u, F.boxAt x u = E := by obtain ⟨_, _, _, u, _, _, _, hu⟩ := hadj; exact ⟨u, hu⟩
  refine ⟨m, hm, packet, ?_⟩
  apply packet.shifted_positive_owner_packet F x level D E hadj.1 hD hE
  intro k
  have hfit := packet.protected_fits center pitch clearance slot.val (fun _ => true)
    hm hwidth D E hroom.negative_face hroom.positive_face hroom.negative_room hroom.positive_room
    hroom.literal_interval hroom.private_room k
  simpa only [hcenter, protectedRunBox] using hfit

end ContinuousRectangleTilings
