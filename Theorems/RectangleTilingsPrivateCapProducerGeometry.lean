import Theorems.RectangleTilingsFixedCapOutletRecoding
import Theorems.RectangleTilingsFixedReceiverBufferPhase
import Theorems.RectangleTilingsPrivateCollectorCharge

/-! A fixed-depth cap source and its narrow inward producer rib retain
literal endpoints. The fixed buffer and the late receiver form one prism. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

def inwardCapPrism (cut : ℤ) (height : ℕ) (reflected : Bool) (E : HalfOpenLatticeBox 2) : HalfOpenLatticeBox 3 :=
  tailPrismBox (if reflected then cut - (height : ℤ) else cut) height E

def inwardCapLater (cut : ℤ) (oldHeight buffer height : ℕ) (reflected : Bool)
    (E : HalfOpenLatticeBox 2) : HalfOpenLatticeBox 3 :=
  inwardCapPrism (if reflected then cut - (oldHeight : ℤ) - buffer else cut + (oldHeight : ℤ) + buffer)
    height reflected E

theorem inwardCapPrism_buffer (cut : ℤ) (oldHeight buffer : ℕ) (reflected : Bool) (E : HalfOpenLatticeBox 2) :
    fixedReceiverBuffer (inwardCapPrism cut oldHeight reflected E) 0 reflected buffer =
      inwardCapPrism cut (oldHeight + buffer) reflected E := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> refine Fin.cases ?_ (fun _ => ?_) j <;>
    cases reflected <;>
    simp [inwardCapPrism, fixedReceiverBuffer, tailPrismBox, HalfOpenLatticeBox.axisSlab, Nat.cast_add] <;> ring

theorem inwardCapPrism_enclosure (cut : ℤ) (oldHeight buffer height : ℕ)
    (reflected : Bool) (E : HalfOpenLatticeBox 2) :
    receiverExtensionEnclosure (fixedReceiverBuffer (inwardCapPrism cut oldHeight reflected E) 0 reflected buffer)
      (inwardCapLater cut oldHeight buffer height reflected E) 0 =
      inwardCapPrism cut (oldHeight + buffer + height) reflected E := by
  rw [inwardCapPrism_buffer]
  apply HalfOpenLatticeBox.ext <;> funext j <;> refine Fin.cases ?_ (fun _ => ?_) j
  all_goals
    cases reflected <;>
      simp [receiverExtensionEnclosure, inwardCapPrism, inwardCapLater,
        tailPrismBox, HalfOpenLatticeBox.axisSlab, Nat.cast_add] <;> omega

theorem inwardCapPrism_rib_union (cut : ℤ) (oldHeight buffer height : ℕ)
    (reflected : Bool) (E : HalfOpenLatticeBox 2) :
    (fixedReceiverBuffer (inwardCapPrism cut oldHeight reflected E) 0 reflected buffer).finsetCells ∪
      (inwardCapLater cut oldHeight buffer height reflected E).finsetCells =
      (inwardCapPrism cut (oldHeight + buffer + height) reflected E).finsetCells := by
  rw [inwardCapPrism_buffer]
  ext u
  cases reflected
  · simp only [inwardCapPrism, inwardCapLater, Bool.false_eq_true, if_false,
      ← tailPrismCells_box, Finset.mem_union, mem_tailPrismCells, Nat.cast_add]
    constructor
    · rintro (⟨hl, hh, hp⟩ | ⟨hl, hh, hp⟩) <;> exact ⟨by omega, by omega, hp⟩
    · rintro ⟨hl, hh, hp⟩
      by_cases hs : u 0 < cut + (oldHeight : ℤ) + buffer
      · exact Or.inl ⟨by omega, by omega, hp⟩
      · exact Or.inr ⟨by omega, by omega, hp⟩
  · simp only [inwardCapPrism, inwardCapLater, if_true,
      ← tailPrismCells_box, Finset.mem_union, mem_tailPrismCells, Nat.cast_add]
    constructor
    · rintro (⟨hl, hh, hp⟩ | ⟨hl, hh, hp⟩) <;> exact ⟨by omega, by omega, hp⟩
    · rintro ⟨hl, hh, hp⟩
      by_cases hs : u 0 < cut - (oldHeight : ℤ) - buffer
      · exact Or.inr ⟨by omega, by omega, hp⟩
      · exact Or.inl ⟨by omega, by omega, hp⟩

theorem inwardCapPrism_adjacent (cut : ℤ) (capHeight oldHeight aperture : ℕ)
    (reflected : Bool) (C E : HalfOpenLatticeBox 2)
    (hNested : E.IsNestedIn C) (hWidth : ∀ j, (aperture : ℤ) ≤ E.upper j - E.lower j) :
    FatRectangularFaceAdjacent (aperture : ℤ) (inwardCapPrism cut oldHeight reflected E)
      (inwardCapPrism cut capHeight (!reflected) C) := by
  refine ⟨0, ?_, ?_⟩
  · cases reflected <;> simp [inwardCapPrism, tailPrismBox]
  · intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    change (aperture : ℤ) ≤ min (E.upper k) (C.upper k) - max (E.lower k) (C.lower k)
    rw [min_eq_left (hNested k).2.2, max_eq_left (hNested k).1]
    exact hWidth k

theorem inwardCapPrism_face_phases (cut phase : ℤ) (height M : ℕ) (reflected : Bool)
    (E : HalfOpenLatticeBox 2) (hCut : cut ≡ phase [ZMOD (M : ℤ)]) (hHeight : M ∣ height) :
    (inwardCapPrism cut height reflected E).lower 0 ≡ phase [ZMOD (M : ℤ)] ∧
      (inwardCapPrism cut height reflected E).upper 0 ≡ phase [ZMOD (M : ℤ)] := by
  have hh : (height : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hHeight)
  cases reflected
  · exact ⟨hCut, by simpa only [add_zero] using hCut.add hh⟩
  · simpa only [inwardCapPrism, if_true, tailPrismBox, Fin.cons_zero, sub_add_cancel, sub_zero]
      using And.intro (hCut.sub hh) hCut

theorem TwoAxisCondition.inwardCapPrism_charge_zero {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (cut : ℤ) (height : ℕ) (reflected : Bool) (E : HalfOpenLatticeBox 2) (hHeight : M ∣ height) :
    finiteRegionCharge P (inwardCapPrism cut height reflected E).finsetCells = 0 := by
  apply hP.box_charge_zero_of_phased_side M hM _ 0
  simpa only [inwardCapPrism, tailPrismBox, Fin.cons_zero, add_sub_cancel_left] using
    Int.natCast_dvd_natCast.mpr hHeight

end ContinuousRectangleTilings
