import Theorems.RectangleTilingsActualCompactCorrectionConservation

/-!
# Selected actual positive compact correction families

Each component's real correction route is selected once. All its active
requests then use the prescribed private indices. The resulting actual
positive packets retain bounded request labels and literal endpoint runs,
and together with the relocated core preserve the complete original vector.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def ActualProtectedPositivePacket.empty {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (A R extent pitch clearance : ℕ) (anchor : Site 4) (slot : ℕ) (kind : CoreRodPaletteKind) :
    ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind where
  center := (F.boxAt x anchor).lower
  packet := {
    count := 0
    box := Fin.elim0
    internal_disjoint := fun k => Fin.elim0 k
    palette := fun k => Fin.elim0 k
    tiling := by simpa using FiniteRegionTiling.empty P }
  levels i := (mem_actualEndpointLevels F x A anchor i _).mpr
    ⟨F.boxAt x anchor, nearbyAssignedBoxes_mem F x A anchor anchor (CoordinateDistLE.refl _ _), Or.inl rfl⟩
  near k := Fin.elim0 k

@[simp] theorem ActualProtectedPositivePacket.empty_region {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (A R extent pitch clearance : ℕ) (anchor : Site 4) (slot : ℕ) (kind : CoreRodPaletteKind) :
    (ActualProtectedPositivePacket.empty F x P A R extent pitch clearance anchor slot kind).region = ∅ := by
  simp [ActualProtectedPositivePacket.empty, ActualProtectedPositivePacket.region, ProtectedPositivePacket.region]

def ActualCompactCorrectionActive {nearFactor gap M padding extent pitch clearance componentSlot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (r : ActualCompactCorrectionRequest C) : Prop :=
  if h : 0 < (C.placement.move r.1).distance then (route r.1 h).weight r.2.2.1 r.2.2.2 ≠ 0 else False

def actualCompactCorrectionRequestVector {nearFactor gap M padding extent pitch clearance componentSlot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (r : ActualCompactCorrectionRequest C) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  if h : 0 < (C.placement.move r.1).distance then
    faceOwnerCharge r.2.2.2.val r.2.2.1.val H
      (projectedRunChargeMap P (C.placement.move r.1).axis M (fun R hR => hM R hR (C.placement.move r.1).axis)
        (((C.placement.move r.1).endpointRun r.2.1).lower (C.placement.move r.1).axis)
        (C.placement.move r.1).distance (C.placement.move_distance_dvd r.1)
        (signedRunTransfer (relocationEndpointSign (C.placement.move r.1).forward r.2.1)
          ((route r.1 h).weight r.2.2.1 r.2.2.2))) else 0

structure BoundedActualRunPacketChoice {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (minimum extent pitch clearance : ℕ) (anchor : Site 4) (slot : ℕ)
    (run : Fin 4) (start finish : ℤ) (source target : HalfOpenLatticeBox 4) (active : Prop)
    (vector : HalfOpenLatticeBox 4 → RectangleChargeRing P) (K : ℕ) where
  face : Fin 4
  face_ne : face ≠ run
  packet : ActualProtectedPositivePacket F x P 3 6 extent pitch clearance anchor slot (.rod face run)
  count_le : packet.packet.count ≤ K
  literal : ∀ k, (packet.packet.box k).lower run = start ∧ (packet.packet.box k).upper run = finish
  transverse_width : ∀ k j, j ≠ run → (minimum : ℤ) ≤ (packet.packet.box k).upper j - (packet.packet.box k).lower j ∧
    (packet.packet.box k).upper j - (packet.packet.box k).lower j ≤ 2 * (extent : ℤ)
  face_depths : ∀ k, (minimum : ℤ) ≤ packet.center face - (packet.packet.box k).lower face ∧
    (minimum : ℤ) ≤ (packet.packet.box k).upper face - packet.center face
  fits : ∀ k, FitsOrientedSharedFace source target face (packet.center face) (packet.packet.box k) ∨
    FitsOrientedSharedFace target source face (packet.center face) (packet.packet.box k)
  internal_margin : ℕ
  internal_separated : Pairwise fun k l => (packet.packet.box k).SeparatedBy (packet.packet.box l) (internal_margin : ℤ)
  inactive_empty : ¬ active → packet.region = ∅
  charge : ∀ H, actualCarrierVector F x P packet.region H = vector H

abbrev ActualCompactCorrectionChoice {nearFactor gap M padding extent pitch clearance componentSlot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (a K : ℕ) (r : ActualCompactCorrectionRequest C) (slot : ℕ) :=
  BoundedActualRunPacketChoice F x P a (a * M) pitch clearance B.lower slot (C.placement.move r.1).axis
    (((C.placement.move r.1).endpointRun r.2.1).lower (C.placement.move r.1).axis)
    (((C.placement.move r.1).endpointRun r.2.1).upper (C.placement.move r.1).axis)
    r.2.2.1.val r.2.2.2.val (ActualCompactCorrectionActive C route r) (actualCompactCorrectionRequestVector C hM route r) K

def differentAxis (run : Fin 4) : Fin 4 := if run = 0 then 1 else 0

theorem differentAxis_ne (run : Fin 4) : differentAxis run ≠ run := by
  by_cases h : run = 0
  · subst run
    decide
  · simpa only [differentAxis, if_neg h] using Ne.symm h

theorem exists_actual_compact_positive_correction_family
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M a : ℕ) (hMpos : 0 < M)
    (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M) :
    ∃ K : ℕ, ∀ {nearFactor gap padding extent pitch clearance componentSlot slots guard : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
      (B : HalfOpenLatticeBox 4)
      (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
      (R : ↥P) (slot : ActualCompactCorrectionRequest C → Fin slots),
      (∀ j, B.lower j < B.upper j) → (∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j) →
      6 ≤ nearFactor → a * M ≤ gap → 2 * clearance + slots * pitch ≤ gap →
      (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch →
      ∃ route : ∀ i (_hD : 0 < (C.placement.move i).distance),
        CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
          (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val),
      ∃ chosen : ∀ r, ActualCompactCorrectionChoice C hM route a K r (slot r).val,
        (∀ r, (chosen r).internal_margin = guard) ∧
        ∀ H, actualCarrierVector F x P C.packet.region H +
          (∑ r : ActualCompactCorrectionRequest C, actualCarrierVector F x P (chosen r).packet.region H) =
            actualCarrierVector F x P (runGeometryCells B) H := by
  obtain ⟨K, gen⟩ := exists_actual_private_compact_correction_routes hP M a hMpos ha haM hM
  refine ⟨K, ?_⟩
  intro nf gap padding extent pitch clearance componentSlot slots guard F x B C R slot
    hB hgrid hnear hextent hbudget hpitch
  have hroutes i (hD : 0 < (C.placement.move i).distance) :=
    gen F x B C R i hB hgrid hD hnear hextent hbudget hpitch
  let route i hD := (hroutes i hD).choose
  have hex (r : ActualCompactCorrectionRequest C) :
      ∃ choice : ActualCompactCorrectionChoice C hM route a K r (slot r).val, choice.internal_margin = guard := by
    by_cases hD : 0 < (C.placement.move r.1).distance
    · by_cases hw : (route r.1 hD).weight r.2.2.1 r.2.2.2 ≠ 0
      · obtain ⟨face, hface, packet, hcount, hnormal, hwidths, hdepths, hfits, hinternal, hcharge⟩ :=
          (hroutes r.1 hD).choose_spec.2 r.2.1 r.2.2.1 r.2.2.2 hw (slot r)
        refine ⟨⟨face, hface, packet, hcount, hnormal, hwidths, hdepths, hfits, guard, hinternal, ?_, ?_⟩, rfl⟩
        · intro hn
          exact False.elim (hn (by simpa only [ActualCompactCorrectionActive, dif_pos hD] using hw))
        · intro H
          simpa only [actualCompactCorrectionRequestVector, dif_pos hD] using hcharge H
      · let packet := ActualProtectedPositivePacket.empty F x P 3 6 (a * M) pitch clearance B.lower
          (slot r).val (.rod (differentAxis (C.placement.move r.1).axis) (C.placement.move r.1).axis)
        refine ⟨⟨_, differentAxis_ne _, packet, Nat.zero_le _,
          (fun k => Fin.elim0 k), (fun k => Fin.elim0 k), (fun k => Fin.elim0 k), (fun k => Fin.elim0 k),
          guard, (fun k => Fin.elim0 k), fun _ => ActualProtectedPositivePacket.empty_region .., ?_⟩, rfl⟩
        intro H
        have hz : (route r.1 hD).weight r.2.2.1 r.2.2.2 = 0 := not_ne_iff.mp hw
        simp [packet, actualCompactCorrectionRequestVector, hD, hz, signedRunTransfer,
          actualCarrierVector, actualCarrierFragment, finiteRegionCharge, faceOwnerCharge]
    · let packet := ActualProtectedPositivePacket.empty F x P 3 6 (a * M) pitch clearance B.lower
        (slot r).val (.rod (differentAxis (C.placement.move r.1).axis) (C.placement.move r.1).axis)
      refine ⟨⟨_, differentAxis_ne _, packet, Nat.zero_le _,
        (fun k => Fin.elim0 k), (fun k => Fin.elim0 k), (fun k => Fin.elim0 k), (fun k => Fin.elim0 k),
        guard, (fun k => Fin.elim0 k), fun _ => ActualProtectedPositivePacket.empty_region .., ?_⟩, rfl⟩
      intro H
      simp [packet, actualCompactCorrectionRequestVector, hD, actualCarrierVector,
        actualCarrierFragment, finiteRegionCharge]
  let chosen r := (hex r).choose
  refine ⟨route, chosen, fun r => (hex r).choose_spec, ?_⟩
  apply C.positive_corrections_exact_owner_vector hM hB route
    (fun r => (chosen r).packet.region)
  · intro i hz r
    apply (chosen ⟨i, r⟩).inactive_empty
    simp [ActualCompactCorrectionActive, hz]
  · intro i hD endpoint D E hw
    apply (chosen ⟨i, endpoint, D, E⟩).inactive_empty
    simp [ActualCompactCorrectionActive, hD, hw]
  · intro i hD endpoint D E _ H
    simpa only [actualCompactCorrectionRequestVector, dif_pos hD] using
      (chosen ⟨i, endpoint, D, E⟩).charge H

end ContinuousRectangleTilings
