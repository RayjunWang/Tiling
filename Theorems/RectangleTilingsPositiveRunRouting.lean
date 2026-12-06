import Theorems.RectangleTilingsCoherentRunCompression
import Theorems.RectangleTilingsRunFacePackets
import Theorems.RectangleTilingsAssembly

/-!
# Positive packet requests for actual run routing

Packet counts are fixed for a finite projected charge alphabet before lane
origins, lane gaps or literal normal lengths are selected. Physical owner
identification is certified by explicit coordinate window containment.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def faceLevelCharge {d : ℕ} (P : Finset (Box d)) (j : Fin d) (level : ℤ)
    (positive : Bool) (U : Finset (Site d)) : RectangleChargeRing P :=
  finiteRegionCharge P (U.filter (fun u => if positive then level ≤ u j else u j < level))

theorem faceLevelCharge_zero {d : ℕ} (P : Finset (Box d)) (j : Fin d)
    (positive : Bool) (U : Finset (Site d)) :
    faceLevelCharge P j 0 positive U = faceSideCharge P j positive U := rfl

theorem faceLevelCharge_translate {d : ℕ} (P : Finset (Box d)) (j : Fin d)
    (level : ℤ) (positive : Bool) (U : Finset (Site d)) :
    faceLevelCharge P j level positive (U.image (fun u => (Pi.single j level : Site d) + u)) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (Pi.single j level)) *
        faceSideCharge P j positive U := by
  classical
  have he : (U.image (fun u => (Pi.single j level : Site d) + u)).filter
      (fun u => if positive then level ≤ u j else u j < level) =
      (U.filter (fun u => if positive then 0 ≤ u j else u j < 0)).image
        (fun u => (Pi.single j level : Site d) + u) := by
    rw [Finset.filter_image]
    congr 1
    apply Finset.filter_congr
    intro u _
    simp only [Pi.add_apply, Pi.single_eq_same]
    cases positive <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
  unfold faceLevelCharge faceSideCharge
  rw [he, finiteRegionCharge_translate_image]

def projectedAxisShift (P : Finset (Box 3)) (j : Fin 3) (level : ℤ)
    (c : RectangleChargeRing P) : RectangleChargeRing P :=
  (((chargeCoordinate P j) ^ level : (RectangleChargeRing P)ˣ) : RectangleChargeRing P) * c

theorem projectedExtrusionChargeMap_axisShift (P : Finset (Box 4)) (i : Fin 4)
    (start : ℤ) (L : ℕ) (hL : ∀ A ∈ P, (A i : ℕ) ∣ L)
    (j : Fin 3) (level : ℤ) (c : RectangleChargeRing (deleteAxisPalette P i)) :
    projectedExtrusionChargeMap P i start L hL (projectedAxisShift (deleteAxisPalette P i) j level c) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (Pi.single (i.succAbove j) level)) *
        projectedExtrusionChargeMap P i start L hL c := by
  refine Quotient.inductionOn' c ?_
  intro f
  change projectedExtrusionChargeMap P i start L hL
      (projectedAxisShift (deleteAxisPalette P i) j level
        (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f)) =
    Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (Pi.single (i.succAbove j) level)) *
      projectedExtrusionChargeMap P i start L hL
        (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f)
  have hm : projectedAxisShift (deleteAxisPalette P i) j level
      (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f) =
      Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i))
        (latticeMonomial (Pi.single j level) * f) := by
    rw [map_mul]
    exact congrArg (fun a => a * Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f)
      (faceChargeMonomial_axis (deleteAxisPalette P i) j level).symm
  rw [hm, projectedExtrusionChargeMap_mk, projectedExtrusionChargeMap_mk]
  simp only [map_mul, insertedLaurentCharge_monomial]
  have hs : insertZeroSite i (Pi.single j level) = (Pi.single (i.succAbove j) level : Site 4) := by
    change Fin.insertNth (α := fun _ : Fin 4 => ℤ) i 0 (Pi.single j level) = _
    apply Fin.insertNth_eq_iff.mpr
    constructor
    · simp [(Fin.succAbove_ne i j).symm]
    · funext k
      change (Pi.single j level : Site 3) k =
        (Pi.single (i.succAbove j) level : Site 4) (i.succAbove k)
      by_cases hkj : k = j
      · subst k; simp
      · have hne : i.succAbove k ≠ i.succAbove j := fun he => hkj (Fin.succAbove_right_injective he)
        simp [hkj, hne]
  rw [hs]
  ring

theorem projectedExtrusionChargeMap_cancel_face_shift (P : Finset (Box 4)) (i : Fin 4)
    (start : ℤ) (L : ℕ) (hL : ∀ A ∈ P, (A i : ℕ) ∣ L)
    (j : Fin 3) (level : ℤ) (c : RectangleChargeRing (deleteAxisPalette P i)) :
    Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (Pi.single (i.succAbove j) level)) *
      projectedExtrusionChargeMap P i start L hL
        (projectedAxisShift (deleteAxisPalette P i) j (-level) c) =
      projectedExtrusionChargeMap P i start L hL c := by
  rw [projectedExtrusionChargeMap_axisShift]
  rw [← mul_assoc, ← map_mul, ← latticeMonomial_add]
  have he : (Pi.single (i.succAbove j) level : Site 4) + Pi.single (i.succAbove j) (-level) = 0 := by
    funext k; by_cases hk : k = i.succAbove j <;> simp [hk]
  rw [he]
  change Ideal.Quotient.mk (rectangleChargeIdeal P) (1 : LaurentRing 4) * _ = _
  rw [map_one, one_mul]

structure CenteredPositiveRunPacket (P : Finset (Box 4)) (i : Fin 4) (axes : Fin 3 ≃ Fin 3)
    (M a : ℕ) (hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M)
    (c : RectangleChargeRing (deleteAxisPalette P i)) (origin : Site 3) (gap : ℕ)
    (start : ℤ) (L : ℕ) (hML : M ∣ L) (m : ℕ) where
  tile : Fin m → ↥P
  box : Fin m → HalfOpenLatticeBox 4
  disjoint : Pairwise fun k l => Disjoint (box k).cells (box l).cells
  normal : ∀ k, (box k).lower i = start ∧ (box k).upper i = start + (L : ℤ)
  grid : ∀ k j, ((tile k).val j : ℤ) ∣ (box k).upper j - (box k).lower j
  fat : ∀ k j, (a : ℤ) ≤ (box k).upper (i.succAbove j) - (box k).lower (i.succAbove j)
  face : ∀ k, -((a * M : ℕ) : ℤ) ≤ (box k).lower (i.succAbove (axes 0)) ∧
    (box k).lower (i.succAbove (axes 0)) ≤ -(a : ℤ) ∧
    (a : ℤ) ≤ (box k).upper (i.succAbove (axes 0)) ∧
    (box k).upper (i.succAbove (axes 0)) ≤ ((a * M : ℕ) : ℤ)
  lane : ∀ k j, j ≠ axes 0 →
    origin j + (k.val : ℤ) * (((a * M : ℕ) : ℤ) + (M : ℤ) + (gap : ℤ)) ≤ (box k).lower (i.succAbove j) ∧
    (box k).upper (i.succAbove j) + (gap : ℤ) ≤
      origin j + ((k.val : ℤ) + 1) * (((a * M : ℕ) : ℤ) + (M : ℤ) + (gap : ℤ))
  tiling : FiniteRegionTiling P ((Finset.univ : Finset (Fin m)).biUnion (fun k => (box k).finsetCells))
  negative : faceSideCharge P (i.succAbove (axes 0)) false
      ((Finset.univ : Finset (Fin m)).biUnion (fun k => (box k).finsetCells)) =
    projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c
  positive : faceSideCharge P (i.succAbove (axes 0)) true
      ((Finset.univ : Finset (Fin m)).biUnion (fun k => (box k).finsetCells)) =
    -(projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c)

theorem TwoAxisCondition.exists_centered_positive_run_packet {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) (axes : Fin 3 ≃ Fin 3)
    (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M)
    (c : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P i)) :
    ∃ m : ℕ, ∀ origin gap start L hML,
      Nonempty (CenteredPositiveRunPacket P i axes M a hM c origin gap start L hML m) := by
  obtain ⟨m, hm⟩ := hP.exists_positive_run_face_packet i axes M a hMpos ha haM hM c
  refine ⟨m, fun origin gap start L hML => ?_⟩
  obtain ⟨tile, box, hd, hn, hg, hf, hface, hlane, ht, hneg, hpos⟩ := hm origin gap start L hML
  exact ⟨⟨tile, box, hd, hn, hg, hf, hface, hlane, ht, hneg, hpos⟩⟩

/-- Uniform positive carrier count for a finite transfer alphabet. This
bound is selected before every lane origin, lane gap and normal length. -/
theorem TwoAxisCondition.uniform_centered_run_packet_bound {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) (M a : ℕ)
    (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P i))) :
    ∃ K : ℕ, ∀ axes : Fin 3 ≃ Fin 3, ∀ c ∈ W, ∃ m ≤ K,
      ∀ origin gap start L hML,
        Nonempty (CenteredPositiveRunPacket P i axes M a hM c origin gap start L hML m) := by
  classical
  let index := (Fin 3 ≃ Fin 3) × ↥W
  have hex (v : index) := hP.exists_centered_positive_run_packet i v.1 M a hMpos ha haM hM v.2.val
  choose m hm using hex
  refine ⟨Finset.univ.sup m, fun axes c hc => ⟨m (axes, ⟨c, hc⟩), ?_, hm (axes, ⟨c, hc⟩)⟩⟩
  exact Finset.le_sup (Finset.mem_univ _)

def faceAdjustedChargeCatalogue (Q : Finset (Box 3)) (M : ℕ)
    (W : Finset (RectangleChargeRing Q)) : Finset (RectangleChargeRing Q) := by
  classical
  exact (Finset.univ : Finset (Fin 3 × Fin M)).biUnion
    (fun p => W.image (projectedAxisShift Q p.1 (p.2.val : ℤ)))

theorem TwoAxisCondition.axisShift_mem_faceAdjustedCatalogue {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ A ∈ Q, ∀ j : Fin 3, (A j : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing Q)) (c : RectangleChargeRing Q) (hc : c ∈ W)
    (j : Fin 3) (level : ℤ) : projectedAxisShift Q j level c ∈ faceAdjustedChargeCatalogue Q M W := by
  classical
  have hMp : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hMpos
  let r : Fin M := ⟨(level % (M : ℤ)).toNat, by
    have he := Int.toNat_of_nonneg (Int.emod_nonneg level hMp.ne')
    have hb := Int.emod_lt_of_pos level hMp
    rw [← he] at hb
    exact_mod_cast hb⟩
  have hmod : Int.ModEq (M : ℤ) level (r.val : ℤ) := by
    have he := Int.toNat_of_nonneg (Int.emod_nonneg level hMp.ne')
    simpa only [r, he] using (Int.mod_modEq level (M : ℤ)).symm
  have he := unit_zpow_eq_of_modEq_of_geometricFactor_zero (chargeCoordinate Q j) M
    (hQ.singleAxisCharge_eq_zero j M hM) level (r.val : ℤ) hmod
  unfold faceAdjustedChargeCatalogue
  apply Finset.mem_biUnion.mpr
  refine ⟨(j, r), Finset.mem_univ _, Finset.mem_image.mpr ⟨c, hc, ?_⟩⟩
  unfold projectedAxisShift
  rw [he]

theorem TwoAxisCondition.uniform_shifted_run_packet_bound {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) (M a : ℕ)
    (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P i))) :
    ∃ K : ℕ, ∀ axes : Fin 3 ≃ Fin 3, ∀ c ∈ W, ∀ level : ℤ, ∃ m ≤ K,
      ∀ origin gap start L hML,
        Nonempty (CenteredPositiveRunPacket P i axes M a hM
          (projectedAxisShift (ContinuousRectangleTilings.deleteAxisPalette P i) (axes 0) (-level) c)
          origin gap start L hML m) := by
  let Q := ContinuousRectangleTilings.deleteAxisPalette P i
  have hQ : TwoAxisCondition Q := hP.deleteAxisPalette i
  have hMQ : ∀ A ∈ Q, ∀ j : Fin 3, (A j : ℕ) ∣ M := by
    intro A hA j
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact hM B hB (i.succAbove j)
  obtain ⟨K, hK⟩ := hP.uniform_centered_run_packet_bound i M a hMpos ha haM hM
    (faceAdjustedChargeCatalogue Q M W)
  exact ⟨K, fun axes c hc level => hK axes _
    (hQ.axisShift_mem_faceAdjustedCatalogue M hMpos hMQ W c hc (axes 0) (-level))⟩

namespace CenteredPositiveRunPacket

variable {P : Finset (Box 4)} {i : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
  {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
  {c : RectangleChargeRing (deleteAxisPalette P i)} {origin : Site 3} {gap : ℕ}
  {start : ℤ} {L : ℕ} {hML : M ∣ L} {m : ℕ}

def region (T : CenteredPositiveRunPacket P i axes M a hM c origin gap start L hML m) : Finset (Site 4) :=
  (Finset.univ : Finset (Fin m)).biUnion (fun k => (T.box k).finsetCells)

def shiftedRegion (T : CenteredPositiveRunPacket P i axes M a hM c origin gap start L hML m)
    (level : ℤ) : Finset (Site 4) :=
  T.region.image (fun u => (Pi.single (i.succAbove (axes 0)) level : Site 4) + u)

theorem shifted_half_charges (level : ℤ)
    (T : CenteredPositiveRunPacket P i axes M a hM
      (projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level) c) origin gap start L hML m) :
    faceLevelCharge P (i.succAbove (axes 0)) level false (T.shiftedRegion level) =
        projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c ∧
      faceLevelCharge P (i.succAbove (axes 0)) level true (T.shiftedRegion level) =
        -(projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c) := by
  constructor
  · rw [shiftedRegion, faceLevelCharge_translate]
    change _ * faceSideCharge P (i.succAbove (axes 0)) false T.region = _
    unfold region
    rw [T.negative]
    exact projectedExtrusionChargeMap_cancel_face_shift P i start L _ (axes 0) level c
  · rw [shiftedRegion, faceLevelCharge_translate]
    change _ * faceSideCharge P (i.succAbove (axes 0)) true T.region = _
    unfold region
    rw [T.positive]
    change Ideal.Quotient.mk (rectangleChargeIdeal P)
      (latticeMonomial (Pi.single (i.succAbove (axes 0)) level)) *
        (-(projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML
          (projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level) c))) =
      -(projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c)
    apply Eq.trans (mul_neg
      (Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (Pi.single (i.succAbove (axes 0)) level)))
      (projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML
        (projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level) c)))
    exact congrArg Neg.neg (projectedExtrusionChargeMap_cancel_face_shift P i start L _ (axes 0) level c)

theorem shifted_normal (T : CenteredPositiveRunPacket P i axes M a hM c origin gap start L hML m)
    (level : ℤ) {u : Site 4} (hu : u ∈ T.shiftedRegion level) : start ≤ u i ∧ u i < start + (L : ℤ) := by
  classical
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨k, _, hv⟩ := Finset.mem_biUnion.mp hv
  have hk := ((T.box k).mem_finsetCells_iff v).mp hv i
  rw [(T.normal k).1, (T.normal k).2] at hk
  simpa only [Pi.add_apply, Pi.single_eq_of_ne (Fin.succAbove_ne i (axes 0)).symm, zero_add] using hk

end CenteredPositiveRunPacket

theorem AnchoredBox.finsetCells_translate {d : ℕ} {P : Finset (Box d)}
    (A : AnchoredBox P) (g : Site d) :
    (A.translate g).finsetCells = A.finsetCells.image (fun u => g + u) := by
  classical
  ext u
  constructor
  · intro hu
    refine Finset.mem_image.mpr ⟨u - g, ?_, by abel⟩
    apply (A.mem_finsetCells_iff _).mpr
    apply (A.mem_translate_iff g (u - g)).mp
    have he : g + (u - g) = u := by abel
    rw [he]
    exact ((A.translate g).mem_finsetCells_iff u).mp hu
  · intro hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    apply ((A.translate g).mem_finsetCells_iff _).mpr
    exact (A.mem_translate_iff g v).mpr ((A.mem_finsetCells_iff v).mp hv)

theorem FiniteRegionTiling.translate_image {d : ℕ} {P : Finset (Box d)} {U : Finset (Site d)}
    (h : FiniteRegionTiling P U) (g : Site d) :
    FiniteRegionTiling P (U.image (fun u => g + u)) := by
  classical
  obtain ⟨tiles, hd, rfl⟩ := h
  refine ⟨tiles.image (AnchoredBox.translate g), ?_, ?_⟩
  · intro B hB C hC hne
    obtain ⟨B, hBmem, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨C, hCmem, rfl⟩ := Finset.mem_image.mp hC
    change Disjoint (B.translate g).finsetCells (C.translate g).finsetCells
    rw [B.finsetCells_translate g, C.finsetCells_translate g]
    exact (Finset.disjoint_image (fun u v he => add_left_cancel he)).mpr
      (hd hBmem hCmem (fun he => hne (he ▸ rfl)))
  · ext u
    constructor
    · intro hu
      obtain ⟨Bg, hBg, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hBg
      rw [B.finsetCells_translate g] at hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨v, Finset.mem_biUnion.mpr ⟨B, hB, hv⟩, rfl⟩
    · intro hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨B, hB, hv⟩ := Finset.mem_biUnion.mp hv
      refine Finset.mem_biUnion.mpr ⟨B.translate g, Finset.mem_image.mpr ⟨B, hB, rfl⟩, ?_⟩
      rw [B.finsetCells_translate g]
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩

theorem CenteredPositiveRunPacket.shifted_tiling
    {P : Finset (Box 4)} {i : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P i)} {origin : Site 3} {gap : ℕ}
    {start : ℤ} {L : ℕ} {hML : M ∣ L} {m : ℕ}
    (T : CenteredPositiveRunPacket P i axes M a hM c origin gap start L hML m) (level : ℤ) :
    FiniteRegionTiling P (T.shiftedRegion level) := T.tiling.translate_image _

/-- Concrete coordinate windows sufficient to put a crossing box into
exactly its prescribed negative and positive coarse owners. -/
structure FitsOrientedSharedFace {d : ℕ} (D E : HalfOpenLatticeBox d) (j : Fin d)
    (level : ℤ) (B : HalfOpenLatticeBox d) : Prop where
  negative_face : D.upper j = level
  positive_face : E.lower j = level
  negative_room : D.lower j ≤ B.lower j
  positive_room : B.upper j ≤ E.upper j
  tangent : ∀ k ≠ j, max (D.lower k) (E.lower k) ≤ B.lower k ∧
    B.upper k ≤ min (D.upper k) (E.upper k)

theorem FitsOrientedSharedFace.owner_cells {d : ℕ} {D E B : HalfOpenLatticeBox d}
    {j : Fin d} {level : ℤ} (h : FitsOrientedSharedFace D E j level B)
    {u : Site d} (hu : u ∈ B.cells) :
    (u j < level → u ∈ D.cells) ∧ (level ≤ u j → u ∈ E.cells) := by
  constructor
  · intro hneg k
    by_cases hkj : k = j
    · subst k
      exact ⟨h.negative_room.trans (hu j).1, by rw [h.negative_face]; exact hneg⟩
    · have hk := h.tangent k hkj
      have hu := hu k
      omega
  · intro hpos k
    by_cases hkj : k = j
    · subst k
      exact ⟨by rw [h.positive_face]; exact hpos, (hu j).2.trans_le h.positive_room⟩
    · have hk := h.tangent k hkj
      have hu := hu k
      omega

structure PairedOwnerPlacement {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (U : Finset (Site d)) (D E : HalfOpenLatticeBox d) (j : Fin d) (level : ℤ) : Prop where
  distinct : D ≠ E
  negative : ∀ u ∈ U, u j < level → F.boxAt x u = D
  positive : ∀ u ∈ U, level ≤ u j → F.boxAt x u = E

theorem pairedOwnerPlacement_of_box_windows {d nearFactor gap : ℕ} {ι : Type*} [Fintype ι]
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (boxes : ι → HalfOpenLatticeBox d) (D E : HalfOpenLatticeBox d) (j : Fin d) (level : ℤ)
    (hne : D ≠ E) (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (hfit : ∀ k, FitsOrientedSharedFace D E j level (boxes k)) :
    PairedOwnerPlacement F x (Finset.univ.biUnion (fun k => (boxes k).finsetCells)) D E j level := by
  classical
  obtain ⟨v, hv⟩ := hD
  obtain ⟨w, hw⟩ := hE
  constructor
  · exact hne
  · intro u hu hneg
    obtain ⟨k, _, huk⟩ := Finset.mem_biUnion.mp hu
    have huD := ((hfit k).owner_cells (((boxes k).mem_finsetCells_iff u).mp huk)).1 hneg
    rw [← hv] at huD
    exact (F.boxAt_agrees_on_box x huD).trans hv
  · intro u hu hpos
    obtain ⟨k, _, huk⟩ := Finset.mem_biUnion.mp hu
    have huE := ((hfit k).owner_cells (((boxes k).mem_finsetCells_iff u).mp huk)).2 hpos
    rw [← hw] at huE
    exact (F.boxAt_agrees_on_box x huE).trans hw

theorem PairedOwnerPlacement.actual_vector {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {U : Finset (Site d)} {D E : HalfOpenLatticeBox d} {j : Fin d} {level : ℤ}
    (h : PairedOwnerPlacement F x U D E j level) (P : Finset (Box d)) (H : HalfOpenLatticeBox d)
    [DecidableEq (HalfOpenLatticeBox d)] :
    actualCarrierVector F x P U H =
      (if H = D then faceLevelCharge P j level false U else 0) +
      (if H = E then faceLevelCharge P j level true U else 0) := by
  classical
  have hneg : actualCarrierFragment F x U D = U.filter (fun u => u j < level) := by
    ext u
    simp only [actualCarrierFragment, Finset.mem_filter]
    constructor
    · rintro ⟨hu, he⟩
      refine ⟨hu, ?_⟩
      by_contra hb
      exact h.distinct (he.symm.trans (h.positive u hu (by omega)))
    · rintro ⟨hu, he⟩
      exact ⟨hu, h.negative u hu he⟩
  have hpos : actualCarrierFragment F x U E = U.filter (fun u => level ≤ u j) := by
    ext u
    simp only [actualCarrierFragment, Finset.mem_filter]
    constructor
    · rintro ⟨hu, he⟩
      refine ⟨hu, ?_⟩
      by_contra hb
      exact h.distinct ((h.negative u hu (by omega)).symm.trans he)
    · rintro ⟨hu, he⟩
      exact ⟨hu, h.positive u hu he⟩
  by_cases hHD : H = D
  · subst H
    simp only [actualCarrierVector, hneg, faceLevelCharge, Bool.false_eq_true, if_false,
      if_true, h.distinct, add_zero]
  · by_cases hHE : H = E
    · subst H
      simp only [actualCarrierVector, hpos, faceLevelCharge, if_true, hHD, if_false, zero_add]
    · have hempty : actualCarrierFragment F x U H = ∅ := by
        ext u
        simp only [actualCarrierFragment, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hu he
        by_cases hn : u j < level
        · exact hHD (he.symm.trans (h.negative u hu hn))
        · exact hHE (he.symm.trans (h.positive u hu (by omega)))
      simp only [actualCarrierVector, hempty, finiteRegionCharge, Finset.sum_empty, hHD, hHE,
        if_false, add_zero]

theorem CenteredPositiveRunPacket.shifted_owner_vector
    {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} {i : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P i)} {origin : Site 3} {gapSize : ℕ}
    {start : ℤ} {L : ℕ} {hML : M ∣ L} {m : ℕ} (level : ℤ)
    (T : CenteredPositiveRunPacket P i axes M a hM
      (projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level) c) origin gapSize start L hML m)
    (D E : HalfOpenLatticeBox 4)
    (hplace : PairedOwnerPlacement F x (T.shiftedRegion level) D E (i.succAbove (axes 0)) level)
    (H : HalfOpenLatticeBox 4) [DecidableEq (HalfOpenLatticeBox 4)] :
    actualCarrierVector F x P (T.shiftedRegion level) H =
      (if H = D then projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c else 0) +
      (if H = E then -(projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c) else 0) := by
  rw [hplace.actual_vector P H, (T.shifted_half_charges level).1, (T.shifted_half_charges level).2]

theorem CenteredPositiveRunPacket.shifted_placement
    {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} {i : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P i)} {origin : Site 3} {gapSize : ℕ}
    {start : ℤ} {L : ℕ} {hML : M ∣ L} {m : ℕ}
    (T : CenteredPositiveRunPacket P i axes M a hM c origin gapSize start L hML m)
    (level : ℤ) (D E : HalfOpenLatticeBox 4) (hne : D ≠ E)
    (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (hfit : ∀ k, FitsOrientedSharedFace D E (i.succAbove (axes 0)) level
      ((T.box k).translate (Pi.single (i.succAbove (axes 0)) level))) :
    PairedOwnerPlacement F x (T.shiftedRegion level) D E (i.succAbove (axes 0)) level := by
  classical
  obtain ⟨s, hs⟩ := hD
  obtain ⟨t, ht⟩ := hE
  have hmem {u : Site 4} (hu : u ∈ T.shiftedRegion level) :
      ∃ k, u ∈ ((T.box k).translate (Pi.single (i.succAbove (axes 0)) level)).cells := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨k, _, hv⟩ := Finset.mem_biUnion.mp hv
    exact ⟨k, ((T.box k).mem_translate_iff _ _).mpr (((T.box k).mem_finsetCells_iff v).mp hv)⟩
  constructor
  · exact hne
  · intro u hu hneg
    obtain ⟨k, huk⟩ := hmem hu
    have huD := ((hfit k).owner_cells huk).1 hneg
    rw [← hs] at huD
    exact (F.boxAt_agrees_on_box x huD).trans hs
  · intro u hu hpos
    obtain ⟨k, huk⟩ := hmem hu
    have huE := ((hfit k).owner_cells huk).2 hpos
    rw [← ht] at huE
    exact (F.boxAt_agrees_on_box x huE).trans ht

/-- A literal positive packet placed in the displayed coordinate windows
realizes its prescribed entire owner vector, not just its total charge. -/
theorem CenteredPositiveRunPacket.shifted_positive_owner_packet
    {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} {i : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P i)} {origin : Site 3} {gapSize : ℕ}
    {start : ℤ} {L : ℕ} {hML : M ∣ L} {m : ℕ} (level : ℤ)
    (T : CenteredPositiveRunPacket P i axes M a hM
      (projectedAxisShift (deleteAxisPalette P i) (axes 0) (-level) c) origin gapSize start L hML m)
    (D E : HalfOpenLatticeBox 4) (hne : D ≠ E)
    (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (hfit : ∀ k, FitsOrientedSharedFace D E (i.succAbove (axes 0)) level
      ((T.box k).translate (Pi.single (i.succAbove (axes 0)) level)))
    [DecidableEq (HalfOpenLatticeBox 4)] :
    FiniteRegionTiling P (T.shiftedRegion level) ∧ ∀ H,
      actualCarrierVector F x P (T.shiftedRegion level) H =
        (if H = D then projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c else 0) +
        (if H = E then -(projectedRunChargeMap P i M (fun A hA => hM A hA i) start L hML c) else 0) := by
  exact ⟨T.shifted_tiling level, fun H => T.shifted_owner_vector F x level D E
    (T.shifted_placement F x level D E hne hD hE hfit) H⟩

theorem actualCarrierVector_biUnion {d nearFactor gap : ℕ} {ι : Type*} [DecidableEq ι]
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (P : Finset (Box d))
    (requests : Finset ι) (region : ι → Finset (Site d))
    (hdisjoint : (requests : Set ι).PairwiseDisjoint region) (D : HalfOpenLatticeBox d) :
    actualCarrierVector F x P (requests.biUnion region) D =
      ∑ e ∈ requests, actualCarrierVector F x P (region e) D := by
  classical
  have he : actualCarrierFragment F x (requests.biUnion region) D =
      requests.biUnion (fun e => actualCarrierFragment F x (region e) D) := by
    ext u
    simp only [actualCarrierFragment, Finset.mem_filter, Finset.mem_biUnion]
    aesop
  have hd : (requests : Set ι).PairwiseDisjoint (fun e => actualCarrierFragment F x (region e) D) := by
    intro e he f hf hne
    exact (hdisjoint he hf hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold actualCarrierVector
  rw [he]
  unfold finiteRegionCharge
  exact Finset.sum_biUnion hd

theorem sum_edge_transfer_vector {V A : Type*} [Fintype V] [DecidableEq V] [AddCommGroup A]
    (f : V → V → A) (v : V) :
    (∑ e : V × V, ((if v = e.2 then f e.1 e.2 else 0) -
      (if v = e.1 then f e.1 e.2 else 0))) = (∑ u, f u v) - (∑ u, f v u) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_sub_distrib]
  simp

/-- Once positive packets have been put in disjoint real interface
windows, their complete actual vector is exactly the routed run vector. -/
theorem positive_run_packets_preserve_vector {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (P : Finset (Box 4)) (B : HalfOpenLatticeBox 4) (i : Fin 4)
    {V : Type*} [Fintype V] [DecidableEq V] (owner : V → HalfOpenLatticeBox 4)
    (T : CommonIntervalOwnerRouting F x P B i owner) (hstable : NormalOwnerInvariant F x B i)
    (L : ℕ) (hLpos : 0 < L) (hside : B.upper i = B.lower i + (L : ℤ))
    (hL : ∀ A ∈ P, (A i : ℕ) ∣ L) (region : V × V → Finset (Site 4))
    (htile : ∀ e, FiniteRegionTiling P (region e))
    (hdisjoint : (Set.univ : Set (V × V)).PairwiseDisjoint region)
    (hpacket : ∀ e v, actualCarrierVector F x P (region e) (owner v) =
      (if v = e.2 then projectedExtrusionChargeMap P i (B.lower i) L hL (T.weight e.1 e.2) else 0) -
      (if v = e.1 then projectedExtrusionChargeMap P i (B.lower i) L hL (T.weight e.1 e.2) else 0)) :
    let U := (Finset.univ : Finset (V × V)).biUnion region
    FiniteRegionTiling P U ∧ ∀ v, actualCarrierVector F x P U (owner v) =
      actualCarrierVector F x P (runGeometryCells B) (owner v) := by
  classical
  constructor
  · apply FiniteRegionTiling.biUnion
    · simpa only [Finset.coe_univ] using hdisjoint
    · intro e _; exact htile e
  · intro v
    rw [actualCarrierVector_biUnion F x P _ _ (by simpa only [Finset.coe_univ] using hdisjoint)]
    simp only [hpacket]
    rw [sum_edge_transfer_vector (fun u w => projectedExtrusionChargeMap P i (B.lower i) L hL (T.weight u w)) v]
    exact T.lift_balance hstable L hLpos hside hL v

theorem positive_run_residual_charge {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (P : Finset (Box d))
    (U : Finset (Site d)) (D : HalfOpenLatticeBox d) (hD : ∃ z, F.boxAt x z = D) :
    finiteRegionCharge P (runGeometryCells D \ actualCarrierFragment F x U D) =
      finiteRegionCharge P (runGeometryCells D) - actualCarrierVector F x P U D := by
  unfold actualCarrierVector
  apply finiteRegionCharge_sdiff_of_subset
  rw [actualCarrierFragment_eq_inter F x U hD]
  exact Finset.inter_subset_right

/-- Uniform request count after a packet bound is fixed. A zero transfer
creates no request; the bound does not use a normal length or lane gap. -/
theorem positive_run_request_count_le {V A : Type*} [Fintype V] [Zero A]
    (f : V → V → A) (count : V × V → ℕ) (N K : ℕ)
    (hV : Fintype.card V ≤ N) (hcount : ∀ e ∈ nonzeroEdgeDescriptions f, count e ≤ K) :
    (∑ e ∈ nonzeroEdgeDescriptions f, count e) ≤ N ^ 2 * K := by
  classical
  calc
    _ ≤ ∑ _e ∈ nonzeroEdgeDescriptions f, K := Finset.sum_le_sum hcount
    _ = (nonzeroEdgeDescriptions f).card * K := by simp
    _ ≤ (Fintype.card V * Fintype.card V) * K := by
      apply Nat.mul_le_mul_right
      unfold nonzeroEdgeDescriptions nonzeroDescriptions
      exact (Finset.card_filter_le _ _).trans (by simp)
    _ ≤ _ := by
      rw [pow_two]
      exact Nat.mul_le_mul_right K (Nat.mul_le_mul hV hV)

def projectedLatticeBox (B : HalfOpenLatticeBox 4) (i : Fin 4) : HalfOpenLatticeBox 3 :=
  ⟨Fin.removeNth i B.lower, Fin.removeNth i B.upper⟩

theorem projectedRegionSlice_box (B : HalfOpenLatticeBox 4) (i : Fin 4) (z : ℤ)
    (hz : B.lower i ≤ z ∧ z < B.upper i) :
    projectedRegionSlice i z (runGeometryCells B) = (projectedLatticeBox B i).finsetCells := by
  ext v
  rw [mem_projectedRegionSlice, mem_runGeometryCells, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro hv j
    simpa only [projectedLatticeBox, Fin.removeNth, Fin.insertNth_apply_succAbove] using hv (i.succAbove j)
  · intro hv j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
    · simpa only [Fin.insertNth_apply_same] using hz
    · simpa only [projectedLatticeBox, Fin.removeNth, Fin.insertNth_apply_succAbove] using hv k

theorem projectedRegionSlice_box_empty (B : HalfOpenLatticeBox 4) (i : Fin 4) (z : ℤ)
    (hz : ¬ (B.lower i ≤ z ∧ z < B.upper i)) :
    projectedRegionSlice i z (runGeometryCells B) = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false, mem_projectedRegionSlice, mem_runGeometryCells]
  intro hv
  apply hz
  simpa only [Fin.insertNth_apply_same] using hv i

/-- Every literal actual run-owner slice charge belongs to the fixed
three-dimensional box catalogue, including all empty intersections. -/
theorem actual_owner_slice_charge_mem_catalogue {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M)
    (B D : HalfOpenLatticeBox 4) (hD : ∃ u, F.boxAt x u = D) (i : Fin 4) (z : ℤ) :
    finiteRegionCharge (deleteAxisPalette P i)
      (projectedRegionSlice i z (actualCarrierFragment F x (runGeometryCells B) D)) ∈
      boxChargeCatalogueThree (deleteAxisPalette P i) M := by
  classical
  let Q := deleteAxisPalette P i
  have hQ : TwoAxisCondition Q := hP.deleteAxisPalette i
  have hMQ : ∀ A ∈ Q, ∀ j : Fin 3, (A j : ℕ) ∣ M := by
    intro A hA j
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
    exact hM C hC (i.succAbove j)
  rw [actualCarrierFragment_eq_inter F x _ hD, ← runGeometryCells_literalBoxIntersection]
  by_cases hz : (literalBoxIntersection B D).lower i ≤ z ∧ z < (literalBoxIntersection B D).upper i
  · rw [projectedRegionSlice_box _ _ _ hz]
    exact hQ.latticeBoxCharge_mem_catalogue_three M hMpos hMQ _
  · rw [projectedRegionSlice_box_empty _ _ _ hz]
    simp only [finiteRegionCharge, Finset.sum_empty]
    exact Finset.mem_insert_self _ _

theorem actual_subcarrier_slots_card_le {d nearFactor gap meshBound : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site d) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (B : HalfOpenLatticeBox d)
    (hB : B.cells ⊆ (localCatalogueFamily F x R phase reach margin hexcl owner q).family.assembledBox.cells)
    (A : ℕ) (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreachScale : reach ≤ A * F.scale) :
    (actualCarrierSlots F x (runGeometryCells B)).card ≤ actualCoarseChartBound d (4 + A) := by
  classical
  have hs : actualCarrierSlots F x (runGeometryCells B) ⊆ actualCarrierSlots F x
      (runGeometryCells (localCatalogueFamily F x R phase reach margin hexcl owner q).family.assembledBox) := by
    intro D hD
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hD
    exact Finset.mem_image.mpr ⟨z, (mem_runGeometryCells _ _).mpr (hB ((mem_runGeometryCells _ _).mp hz)), rfl⟩
  exact (Finset.card_le_card hs).trans (localCatalogueFamily_slots_card_le F x R phase reach margin
    hexcl owner q hmesh hreach A hscale hreachScale)

/-- The owner count for a real selected run's physical slice is derived
from the actual coarse chart, independently of the run length and scale. -/
theorem actual_run_slice_slot_card_le {nearFactor gap meshBound M base h0 : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ k, (R k : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (T : VariableRunTemplate
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family M base h0)
    (hMpos : 0 < M) (i : Fin 4) (hi : T.tails i ≠ 0)
    (A : ℕ) (hscale : ∀ k, (R k : ℕ) ≤ F.scale) (hreachScale : reach ≤ A * F.scale) :
    Fintype.card (CommonIntervalSlot F x (T.rod i) i) ≤ actualCoarseChartBound 4 (4 + A) := by
  have hLpos := Nat.mul_pos hMpos (Nat.pos_of_ne_zero hi)
  have ha : (T.rod i).lower i ≤ (T.rod i).lower i ∧ (T.rod i).lower i < (T.rod i).upper i := by
    refine ⟨le_rfl, ?_⟩
    rw [T.rod_normal_length i]
    exact lt_add_of_pos_right _ (by exact_mod_cast hLpos)
  rw [Fintype.card_coe]
  apply actual_subcarrier_slots_card_le F x R phase reach margin hexcl owner q hmesh hreach
    (literalSliceBox (T.rod i) i ((T.rod i).lower i)) _ A hscale hreachScale
  intro z hz
  exact T.rod_subset i ((mem_literalSliceBox _ _ _ ha z).mp hz).1

theorem actual_positive_run_request_count_le {nearFactor gap meshBound M base h0 : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ k, (R k : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (T : VariableRunTemplate
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family M base h0)
    (hMpos : 0 < M) (i : Fin 4) (hi : T.tails i ≠ 0)
    (A : ℕ) (hscale : ∀ k, (R k : ℕ) ≤ F.scale) (hreachScale : reach ≤ A * F.scale)
    {P : Finset (Box 4)}
    (routing : CommonIntervalOwnerRouting F x P (T.rod i) i
      (fun D : CommonIntervalSlot F x (T.rod i) i => D.val))
    (count : CommonIntervalSlot F x (T.rod i) i × CommonIntervalSlot F x (T.rod i) i → ℕ)
    (K : ℕ) (hcount : ∀ e ∈ nonzeroEdgeDescriptions routing.weight, count e ≤ K) :
    (∑ e ∈ nonzeroEdgeDescriptions routing.weight, count e) ≤ actualCoarseChartBound 4 (4 + A) ^ 2 * K :=
  positive_run_request_count_le routing.weight count _ K
    (actual_run_slice_slot_card_le F x R phase reach margin hexcl owner q hmesh hreach T hMpos i hi
      A hscale hreachScale) hcount

end ContinuousRectangleTilings
