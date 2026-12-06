import Theorems.RectangleTilingsProtectedCorePlacement

/-!
# Positive face packets inside protected private blocks

A private block is assigned to a whole finite packet. Its internal rods
retain their given normal intervals and their existing disjointness. This
also permits mixed positive/negative choices in the two bounded coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def protectedRunOrigin (run : Fin 4) (center : Site 4) (pitch clearance : ℤ)
    (slot : ℕ) (side : Fin 4 → Bool) : Site 3 :=
  fun j => protectedLaneLower (center (run.succAbove j)) pitch clearance slot (side (run.succAbove j))

def protectedRunBox {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {origin : Site 3} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (packet : CenteredPositiveRunPacket P run axes M a hM c origin guard start L hL m)
    (level : ℤ) (k : Fin m) : HalfOpenLatticeBox 4 :=
  (packet.box k).translate (Pi.single (run.succAbove (axes 0)) level)

theorem CenteredPositiveRunPacket.protectedRun_normal
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {origin : Site 3} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (packet : CenteredPositiveRunPacket P run axes M a hM c origin guard start L hL m)
    (level : ℤ) (k : Fin m) :
    (protectedRunBox packet level k).lower run = start ∧
      (protectedRunBox packet level k).upper run = start + (L : ℤ) := by
  have hne : run ≠ run.succAbove (axes 0) := (Fin.succAbove_ne run (axes 0)).symm
  simpa only [protectedRunBox, HalfOpenLatticeBox.translate, Pi.add_apply,
    Pi.single_eq_of_ne hne, zero_add] using packet.normal k

def CenteredPositiveRunPacket.protected_palette
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a K : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (center : Site 4) (pitch clearance : ℤ) (slot : ℕ) (side : Fin 4 → Bool)
    (packet : CenteredPositiveRunPacket P run axes M a hM c
      (protectedRunOrigin run center pitch clearance slot side) guard start L hL m)
    (hm : m ≤ K) (hwidth : (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch)
    (k : Fin m) :
    ProtectedRodPalette (protectedRunBox packet (center (run.succAbove (axes 0))) k)
      center ((a * M : ℕ) : ℤ) pitch clearance (run.succAbove (axes 0)) run slot := by
  refine ⟨side, ?_, ?_⟩
  · have hf := packet.face k
    simp only [protectedRunBox, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.single_eq_same]
    exact ⟨by omega, by omega⟩
  · intro i hface hrun
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hrun
    have hj : j ≠ axes 0 := fun h => hface (congrArg run.succAbove h)
    have hlane := packet.lane k j hj
    have hp : ((a * M : ℕ) : ℤ) + (M : ℤ) + (guard : ℤ) =
        (positiveFacePacketPitch M a guard : ℤ) := by simp [positiveFacePacketPitch]
    rw [hp] at hlane
    have hp0 : (0 : ℤ) ≤ (positiveFacePacketPitch M a guard : ℤ) := Nat.cast_nonneg _
    have hlow : 0 ≤ (k.val : ℤ) * (positiveFacePacketPitch M a guard : ℤ) :=
      mul_nonneg (Nat.cast_nonneg _) hp0
    have hk : (k.val : ℤ) + 1 ≤ (K : ℤ) := by have h := k.isLt; omega
    have hhigh := mul_le_mul_of_nonneg_right hk hp0
    simp only [InProtectedLane, protectedRunBox, HalfOpenLatticeBox.translate, Pi.add_apply,
      Pi.single_eq_of_ne hface, zero_add]
    change protectedLaneLower (center (run.succAbove j)) pitch clearance slot
        (side (run.succAbove j)) ≤ (packet.box k).lower (run.succAbove j) ∧
      (packet.box k).upper (run.succAbove j) ≤
        protectedLaneLower (center (run.succAbove j)) pitch clearance slot
          (side (run.succAbove j)) + pitch
    dsimp only [protectedRunOrigin] at hlane
    have hg : (0 : ℤ) ≤ (guard : ℤ) := Nat.cast_nonneg _
    exact ⟨by omega, by omega⟩

theorem CenteredPositiveRunPacket.protected_fits
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a K : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (center : Site 4) (pitch clearance : ℤ) (slot : ℕ) (side : Fin 4 → Bool)
    (packet : CenteredPositiveRunPacket P run axes M a hM c
      (protectedRunOrigin run center pitch clearance slot side) guard start L hL m)
    (hm : m ≤ K) (hwidth : (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch)
    (D E : HalfOpenLatticeBox 4)
    (hD : D.upper (run.succAbove (axes 0)) = center (run.succAbove (axes 0)))
    (hE : E.lower (run.succAbove (axes 0)) = center (run.succAbove (axes 0)))
    (hDroom : D.lower (run.succAbove (axes 0)) + ((a * M : ℕ) : ℤ) ≤ center (run.succAbove (axes 0)))
    (hEroom : center (run.succAbove (axes 0)) + ((a * M : ℕ) : ℤ) ≤ E.upper (run.succAbove (axes 0)))
    (hinterval : sharedFaceLower D E run ≤ start ∧ start + (L : ℤ) ≤ sharedFaceUpper D E run)
    (hroom : ∀ j, j ≠ run.succAbove (axes 0) → j ≠ run →
      sharedFaceLower D E j ≤ protectedLaneLower (center j) pitch clearance slot (side j) ∧
      protectedLaneLower (center j) pitch clearance slot (side j) + pitch ≤ sharedFaceUpper D E j)
    (k : Fin m) :
    FitsOrientedSharedFace D E (run.succAbove (axes 0)) (center (run.succAbove (axes 0)))
      (protectedRunBox packet (center (run.succAbove (axes 0))) k) := by
  let hp := packet.protected_palette center pitch clearance slot side hm hwidth k
  refine ⟨hD, hE, ?_, ?_, ?_⟩
  · exact (by have h := hp.face_tube.1; omega)
  · exact (by have h := hp.face_tube.2; omega)
  · intro j hj
    by_cases hrun : j = run
    · subst j
      rw [(packet.protectedRun_normal (center (run.succAbove (axes 0))) k).1,
        (packet.protectedRun_normal (center (run.succAbove (axes 0))) k).2]
      exact hinterval
    · have hlane := hp.free_lane j hj hrun
      have hside : hp.side = side := rfl
      rw [hside] at hlane
      have hr := hroom j hj hrun
      exact ⟨hr.1.trans hlane.1, hlane.2.trans hr.2⟩

/-- Uniform packet size is chosen before the palette positions or literal
normal endpoints. Fitting and the full actual owner vector then follow from
the displayed physical room inequalities. -/
theorem TwoAxisCondition.exists_protectedRunPlacement_bound {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (run : Fin 4) (M a : ℕ) (hMpos : 0 < M)
    (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P run))) :
    ∃ K : ℕ, ∀ (axes : Fin 3 ≃ Fin 3)
      (c : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P run)), c ∈ W →
      ∀ (center : Site 4)
      (pitch clearance : ℤ) (slot : ℕ) (side : Fin 4 → Bool)
      (guard : ℕ) (start : ℤ) (L : ℕ) (hL : M ∣ L),
      (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch →
      ∃ m ≤ K, ∃ packet : CenteredPositiveRunPacket P run axes M a hM
        (projectedAxisShift (ContinuousRectangleTilings.deleteAxisPalette P run) (axes 0)
          (-center (run.succAbove (axes 0))) c)
        (protectedRunOrigin run center pitch clearance slot side) guard start L hL m,
        (∀ k, Nonempty (ProtectedRodPalette
          (protectedRunBox packet (center (run.succAbove (axes 0))) k)
          center ((a * M : ℕ) : ℤ) pitch clearance (run.succAbove (axes 0)) run slot)) ∧
        (∀ k, (protectedRunBox packet (center (run.succAbove (axes 0))) k).lower run = start ∧
          (protectedRunBox packet (center (run.succAbove (axes 0))) k).upper run = start + (L : ℤ)) ∧
        FiniteRegionTiling P (packet.shiftedRegion (center (run.succAbove (axes 0)))) := by
  obtain ⟨K, hK⟩ := hP.uniform_shifted_run_packet_bound run M a hMpos ha haM hM W
  refine ⟨K, ?_⟩
  intro axes c hc center pitch clearance slot side guard start L hL hwidth
  obtain ⟨m, hm, hpacket⟩ := hK axes c hc (center (run.succAbove (axes 0)))
  obtain ⟨packet⟩ := hpacket (protectedRunOrigin run center pitch clearance slot side) guard start L hL
  exact ⟨m, hm, packet, fun k => ⟨packet.protected_palette center pitch clearance slot side hm hwidth k⟩,
    fun k => packet.protectedRun_normal (center (run.succAbove (axes 0))) k,
    packet.shifted_tiling _⟩

/-- Explicit physical room in one literal shared face. -/
structure ProtectedRunFaceRoom (D E : HalfOpenLatticeBox 4) (center : Site 4)
    (face run : Fin 4) (extent pitch clearance : ℤ) (slot : ℕ)
    (side : Fin 4 → Bool) (start : ℤ) (L : ℕ) : Prop where
  negative_face : D.upper face = center face
  positive_face : E.lower face = center face
  negative_room : D.lower face + extent ≤ center face
  positive_room : center face + extent ≤ E.upper face
  literal_interval : sharedFaceLower D E run ≤ start ∧ start + (L : ℤ) ≤ sharedFaceUpper D E run
  private_room : ∀ j, j ≠ face → j ≠ run →
    sharedFaceLower D E j ≤ protectedLaneLower (center j) pitch clearance slot (side j) ∧
      protectedLaneLower (center j) pitch clearance slot (side j) + pitch ≤ sharedFaceUpper D E j

/-- The protected construction gives its full literal actual owner vector,
including owners other than the two selected ones. -/
theorem CenteredPositiveRunPacket.protected_actual_owner_vector
    {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a K : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (center : Site 4) (pitch clearance : ℤ) (slot : ℕ) (side : Fin 4 → Bool)
    (packet : CenteredPositiveRunPacket P run axes M a hM
      (projectedAxisShift (deleteAxisPalette P run) (axes 0) (-center (run.succAbove (axes 0))) c)
      (protectedRunOrigin run center pitch clearance slot side) guard start L hL m)
    (hm : m ≤ K) (hwidth : (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch)
    (D E : HalfOpenLatticeBox 4) (hne : D ≠ E)
    (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (hroom : ProtectedRunFaceRoom D E center (run.succAbove (axes 0)) run
      ((a * M : ℕ) : ℤ) pitch clearance slot side start L) :
    FiniteRegionTiling P (packet.shiftedRegion (center (run.succAbove (axes 0)))) ∧ ∀ H,
      actualCarrierVector F x P (packet.shiftedRegion (center (run.succAbove (axes 0)))) H =
        (if H = D then projectedRunChargeMap P run M (fun A hA => hM A hA run) start L hL c else 0) +
        (if H = E then -(projectedRunChargeMap P run M (fun A hA => hM A hA run) start L hL c) else 0) := by
  exact packet.shifted_positive_owner_packet F x _ D E hne hD hE
    (fun k => packet.protected_fits center pitch clearance slot side hm hwidth D E
      hroom.negative_face hroom.positive_face hroom.negative_room hroom.positive_room
      hroom.literal_interval hroom.private_room k)

end ContinuousRectangleTilings
