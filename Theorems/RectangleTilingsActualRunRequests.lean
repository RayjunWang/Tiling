import Theorems.RectangleTilingsGlobalRunPlacement
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Int.ModEq

/-!
# Relative actual coarse charts and coherent local request selection

The actual coarse boxes in a fixed physical window have a finite relative
code. The code is locally constant and invariant under joint translation
of the input and its anchor. Choices made once per realized code therefore
inherit both properties, provided their validity depends on that code.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

abbrev RelativeBoxCode (d H : ℕ) := (Fin d → Fin (2 * H + 1)) × (Fin d → Fin (2 * H + 1))

def decodeRelativeBox {d H : ℕ} (c : RelativeBoxCode d H) : HalfOpenLatticeBox d :=
  ⟨fun i => ((c.1 i).val : ℤ) - (H : ℤ), fun i => ((c.2 i).val : ℤ) - (H : ℤ)⟩

theorem decodeRelativeBox_injective {d H : ℕ} : Function.Injective (@decodeRelativeBox d H) := by
  intro c e h
  apply Prod.ext
  · funext i
    apply Fin.ext
    have he := congrArg (fun B : HalfOpenLatticeBox d => B.lower i) h
    change ((c.1 i).val : ℤ) - (H : ℤ) = ((e.1 i).val : ℤ) - (H : ℤ) at he
    omega
  · funext i
    apply Fin.ext
    have he := congrArg (fun B : HalfOpenLatticeBox d => B.upper i) h
    change ((c.2 i).val : ℤ) - (H : ℤ) = ((e.2 i).val : ℤ) - (H : ℤ) at he
    omega

def encodeRelativeBox {d : ℕ} (H : ℕ) (B : HalfOpenLatticeBox d)
    (hlower : ∀ i, -(H : ℤ) ≤ B.lower i ∧ B.lower i ≤ (H : ℤ))
    (hupper : ∀ i, -(H : ℤ) ≤ B.upper i ∧ B.upper i ≤ (H : ℤ)) : RelativeBoxCode d H :=
  (fun i => ⟨(B.lower i + (H : ℤ)).toNat, by have hi := hlower i; omega⟩,
    fun i => ⟨(B.upper i + (H : ℤ)).toNat, by have hi := hupper i; omega⟩)

theorem decode_encodeRelativeBox {d : ℕ} (H : ℕ) (B : HalfOpenLatticeBox d)
    (hlower : ∀ i, -(H : ℤ) ≤ B.lower i ∧ B.lower i ≤ (H : ℤ))
    (hupper : ∀ i, -(H : ℤ) ≤ B.upper i ∧ B.upper i ≤ (H : ℤ)) :
    decodeRelativeBox (encodeRelativeBox H B hlower hupper) = B := by
  apply HalfOpenLatticeBox.ext
  · funext i
    have hi := hlower i
    change (((B.lower i + (H : ℤ)).toNat : ℕ) : ℤ) - (H : ℤ) = B.lower i
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  · funext i
    have hi := hupper i
    change (((B.upper i + (H : ℤ)).toNat : ℕ) : ℤ) - (H : ℤ) = B.upper i
    rw [Int.toNat_of_nonneg (by omega)]
    omega

def normalizedCoarseBox {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (anchor delta : Site d) : HalfOpenLatticeBox d :=
  (F.boxAt x (anchor + delta)).translate (-anchor)

theorem normalizedCoarseBox_bounds {d nearFactor gap R : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (anchor : Site d)
    (delta : ↥(latticeCube d R)) :
    (∀ i, -((R + 3 * F.scale : ℕ) : ℤ) ≤ (normalizedCoarseBox F x anchor delta.val).lower i ∧
      (normalizedCoarseBox F x anchor delta.val).lower i ≤ ((R + 3 * F.scale : ℕ) : ℤ)) ∧
    (∀ i, -((R + 3 * F.scale : ℕ) : ℤ) ≤ (normalizedCoarseBox F x anchor delta.val).upper i ∧
      (normalizedCoarseBox F x anchor delta.val).upper i ≤ ((R + 3 * F.scale : ℕ) : ℤ)) := by
  have hd (i : Fin d) := abs_le.mp ((mem_latticeCube delta.val).mp delta.property i)
  have hc (i : Fin d) := F.boxAt_contains x (anchor + delta.val) i
  have hw (i : Fin d) := (F.boxAt_width x (anchor + delta.val) i).2
  constructor <;> intro i <;> have hdi := hd i <;> have hci := hc i <;> have hwi := hw i
  all_goals
    simp only [normalizedCoarseBox, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
    simp only [Pi.add_apply] at hci
    push_cast at hwi ⊢
    constructor <;> omega

abbrev NormalizedCoarseChartCode (d R H : ℕ) := ↥(latticeCube d R) → RelativeBoxCode d H

def normalizedCoarseChartCode {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (R : ℕ) (x : FreeBinaryShift d) (anchor : Site d) :
    NormalizedCoarseChartCode d R (R + 3 * F.scale) :=
  fun delta => encodeRelativeBox (R + 3 * F.scale) (normalizedCoarseBox F x anchor delta.val)
    (normalizedCoarseBox_bounds F x anchor delta).1 (normalizedCoarseBox_bounds F x anchor delta).2

theorem normalizedCoarseChartCode_decodes {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (R : ℕ) (x : FreeBinaryShift d) (anchor : Site d)
    (delta : ↥(latticeCube d R)) :
    decodeRelativeBox (normalizedCoarseChartCode F R x anchor delta) = normalizedCoarseBox F x anchor delta.val :=
  decode_encodeRelativeBox _ _ _ _

theorem normalizedCoarseChartCode_isLocallyConstant {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (R : ℕ) (anchor : Site d) :
    IsLocallyConstant (fun x => normalizedCoarseChartCode F R x anchor) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have h (delta : ↥(latticeCube d R)) : ∀ᶠ y in 𝓝 x,
      F.boxAt y (anchor + delta.val) = F.boxAt x (anchor + delta.val) :=
    ((IsLocallyConstant.iff_continuous _).mpr (F.continuous_boxAt _)).eventually_eq x
  filter_upwards [Filter.eventually_all.mpr h] with y hy
  funext delta
  apply decodeRelativeBox_injective
  rw [normalizedCoarseChartCode_decodes, normalizedCoarseChartCode_decodes]
  unfold normalizedCoarseBox
  rw [hy delta]

theorem normalizedCoarseChartCode_translate {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (R : ℕ) (g : Site d) (x : FreeBinaryShift d) (anchor : Site d) :
    normalizedCoarseChartCode F R (shiftFree g x) (g + anchor) = normalizedCoarseChartCode F R x anchor := by
  funext delta
  apply decodeRelativeBox_injective
  rw [normalizedCoarseChartCode_decodes, normalizedCoarseChartCode_decodes]
  unfold normalizedCoarseBox
  rw [show g + anchor + delta.val = g + (anchor + delta.val) by abel, F.boxAt_translate]
  apply HalfOpenLatticeBox.ext <;> funext i
  all_goals simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]; omega

/-- Choose a relative output once for each realized actual chart code.
The congruence hypothesis states precisely the remaining locality
obligation for a proposed request/metadata construction. -/
theorem exists_coherent_relative_chart_selection {d nearFactor gap : ℕ} {Y : Type*}
    (F : RegulatedFaceFamily d nearFactor gap) (R : ℕ)
    (Valid : FreeBinaryShift d → Site d → Y → Prop)
    (hexists : ∀ x p, ∃ y, Valid x p y)
    (hcongr : ∀ x p x' p', normalizedCoarseChartCode F R x p = normalizedCoarseChartCode F R x' p' →
      ∀ y, Valid x p y ↔ Valid x' p' y) :
    ∃ selected : FreeBinaryShift d → Site d → Y,
      (∀ x p, Valid x p (selected x p)) ∧
      (∀ p, IsLocallyConstant (fun x => selected x p)) ∧
      (∀ g x p, selected (shiftFree g x) (g + p) = selected x p) ∧
      ∃ catalogue : Finset Y, ∀ x p, selected x p ∈ catalogue := by
  classical
  let realized := {c : NormalizedCoarseChartCode d R (R + 3 * F.scale) //
    ∃ x p, normalizedCoarseChartCode F R x p = c}
  have hvalid (c : realized) : ∃ y, ∀ x p, normalizedCoarseChartCode F R x p = c.val → Valid x p y := by
    obtain ⟨x, p, hxp⟩ := c.property
    obtain ⟨y, hy⟩ := hexists x p
    exact ⟨y, fun x' p' he => (hcongr x p x' p' (hxp.trans he.symm) y).mp hy⟩
  choose choice hchoice using hvalid
  let code (x : FreeBinaryShift d) (p : Site d) : realized :=
    ⟨normalizedCoarseChartCode F R x p, x, p, rfl⟩
  have hlocal (p : Site d) : IsLocallyConstant (fun x => code x p) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [(normalizedCoarseChartCode_isLocallyConstant F R p).eventually_eq x] with y hy
    exact Subtype.ext hy
  refine ⟨fun x p => choice (code x p), ?_, ?_, ?_, ?_⟩
  · intro x p
    exact hchoice (code x p) x p rfl
  · intro p
    exact (hlocal p).comp choice
  · intro g x p
    exact congrArg choice (Subtype.ext (normalizedCoarseChartCode_translate F R g x p))
  · refine ⟨Finset.univ.image choice, fun x p => Finset.mem_image.mpr ⟨code x p, Finset.mem_univ _, rfl⟩⟩

def relativeBoxEndpoints {d : ℕ} (anchor : Site d) (B : HalfOpenLatticeBox d) : Site d × Site d :=
  (B.lower - anchor, B.upper - anchor)

theorem relativeBoxEndpoints_injective {d : ℕ} (anchor : Site d) :
    Function.Injective (relativeBoxEndpoints anchor) := by
  intro B C he
  apply HalfOpenLatticeBox.ext
  · have h := congrArg (fun z : Site d × Site d => z.1 + anchor) he
    simpa only [relativeBoxEndpoints, sub_add_cancel] using h
  · have h := congrArg (fun z : Site d × Site d => z.2 + anchor) he
    simpa only [relativeBoxEndpoints, sub_add_cancel] using h

abbrev ActualRunRelativeDescriptor (d : ℕ) :=
  (Site d × Site d) × ((Fin d → ℕ) × (Fin d → ℕ)) × (Site d × Site d) × Fin (d + 1) × (Site d × Site d)

/-- Source owner, joint class ranks, the two literal owner slots and the
core/run kind, all in coordinates relative to the target anchor. -/
def incomingRunRelativeDescriptor {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d)
    (label : IncomingRunTransferLabel F x R phase reach margin target) : ActualRunRelativeDescriptor d :=
  (relativeBoxEndpoints target label.1.1.val,
    ((fun i => (label.1.2.1.val.1 i).val), fun i => (label.1.2.1.val.2 i).val),
    relativeBoxEndpoints target label.1.2.2.1.val, label.1.2.2.2,
    relativeBoxEndpoints target label.2.val)

theorem incomingRunRelativeDescriptor_injective {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d) :
    Function.Injective (incomingRunRelativeDescriptor F x R phase reach margin target) := by
  intro a b he
  rcases a with ⟨⟨sa, qa, da, ka⟩, ea⟩
  rcases b with ⟨⟨sb, qb, db, kb⟩, eb⟩
  have hs : sa = sb := by
    apply Subtype.ext
    apply relativeBoxEndpoints_injective target
    exact congrArg Prod.fst he
  cases hs
  have hq : qa = qb := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      apply Fin.ext
      exact congrFun (congrArg (fun z : ActualRunRelativeDescriptor d => z.2.1.1) he) i
    · funext i
      apply Fin.ext
      exact congrFun (congrArg (fun z : ActualRunRelativeDescriptor d => z.2.1.2) he) i
  have hd : da = db := by
    apply Subtype.ext
    apply relativeBoxEndpoints_injective target
    exact congrArg (fun z : ActualRunRelativeDescriptor d => z.2.2.1) he
  have hk : ka = kb := congrArg (fun z : ActualRunRelativeDescriptor d => z.2.2.2.1) he
  have ht : ea = eb := by
    apply Subtype.ext
    apply relativeBoxEndpoints_injective target
    exact congrArg (fun z : ActualRunRelativeDescriptor d => z.2.2.2.2) he
  cases hq
  cases hd
  cases hk
  cases ht
  rfl

def incomingRunDescriptorCode {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d)
    (label : IncomingRunTransferLabel F x R phase reach margin target) : ℕ :=
  Encodable.encode (incomingRunRelativeDescriptor F x R phase reach margin target label)

theorem incomingRunDescriptorCode_injective {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d) :
    Function.Injective (incomingRunDescriptorCode F x R phase reach margin target) := by
  intro a b he
  exact incomingRunRelativeDescriptor_injective F x R phase reach margin target (Encodable.encode_injective he)

def selectedActualRunCodes {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d)
    (active : IncomingRunTransferLabel F x R phase reach margin target → Prop) : Finset ℕ := by
  classical
  exact ((Finset.univ : Finset (IncomingRunTransferLabel F x R phase reach margin target)).filter active).image
    (incomingRunDescriptorCode F x R phase reach margin target)

theorem selectedActualRunCodes_card {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d)
    (active : IncomingRunTransferLabel F x R phase reach margin target → Prop) :
    (selectedActualRunCodes F x R phase reach margin target active).card =
      ((Finset.univ : Finset (IncomingRunTransferLabel F x R phase reach margin target)).filter active).card := by
  classical
  exact Finset.card_image_of_injective _ (incomingRunDescriptorCode_injective F x R phase reach margin target)

def selectedActualRunCodeLabel {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d)
    (active : IncomingRunTransferLabel F x R phase reach margin target → Prop)
    (code : ↥(selectedActualRunCodes F x R phase reach margin target active)) :
    IncomingRunTransferLabel F x R phase reach margin target := by
  classical
  exact (Finset.mem_image.mp code.property).choose

theorem selectedActualRunCodeLabel_code {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d)
    (active : IncomingRunTransferLabel F x R phase reach margin target → Prop)
    (code : ↥(selectedActualRunCodes F x R phase reach margin target active)) :
    incomingRunDescriptorCode F x R phase reach margin target
      (selectedActualRunCodeLabel F x R phase reach margin target active code) = code.val := by
  classical
  exact (Finset.mem_image.mp code.property).choose_spec.2

def selectedActualRunCodeEmbedding {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d)
    (active : IncomingRunTransferLabel F x R phase reach margin target → Prop) :
    ↥(selectedActualRunCodes F x R phase reach margin target active) ↪
      IncomingRunTransferLabel F x R phase reach margin target where
  toFun := selectedActualRunCodeLabel F x R phase reach margin target active
  inj' := by
    intro a b he
    apply Subtype.ext
    rw [← selectedActualRunCodeLabel_code F x R phase reach margin target active a,
      ← selectedActualRunCodeLabel_code F x R phase reach margin target active b, he]

theorem selectedActualRunCodeLabel_active {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d)
    (active : IncomingRunTransferLabel F x R phase reach margin target → Prop)
    (code : ↥(selectedActualRunCodes F x R phase reach margin target active)) :
    active (selectedActualRunCodeLabel F x R phase reach margin target active code) := by
  exact (Finset.mem_filter.mp (Finset.mem_image.mp code.property).choose_spec.1).2

theorem selectedActualRunCodeLabel_unique {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d)
    (active : IncomingRunTransferLabel F x R phase reach margin target → Prop)
    (code : ↥(selectedActualRunCodes F x R phase reach margin target active))
    (label : IncomingRunTransferLabel F x R phase reach margin target)
    (hcode : incomingRunDescriptorCode F x R phase reach margin target label = code.val) :
    selectedActualRunCodeLabel F x R phase reach margin target active code = label := by
  apply incomingRunDescriptorCode_injective F x R phase reach margin target
  exact (selectedActualRunCodeLabel_code F x R phase reach margin target active code).trans hcode.symm

/-- Register requests only at the actual coarse owner's lower corner.
Activity is explicit: the encoding itself does not turn zero weights or
candidate incidences into positive packet requests. -/
def ownerActualRunCodes {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d)
    (active : IncomingRunTransferLabel F x R phase reach margin target → Prop) : Finset ℕ :=
  if (F.boxAt x target).lower = target then
    selectedActualRunCodes F x R phase reach margin target active else ∅

theorem ownerActualRunCodes_subset {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d)
    (active : IncomingRunTransferLabel F x R phase reach margin target → Prop) :
    ownerActualRunCodes F x R phase reach margin target active ⊆
      selectedActualRunCodes F x R phase reach margin target active := by
  unfold ownerActualRunCodes
  split_ifs <;> simp

theorem ownerActualRunCodes_canonical {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d)
    (active : IncomingRunTransferLabel F x R phase reach margin target → Prop)
    (hne : (ownerActualRunCodes F x R phase reach margin target active).Nonempty) :
    (F.boxAt x target).lower = target := by
  by_contra h
  simp only [ownerActualRunCodes, if_neg h, Finset.not_nonempty_empty] at hne

def ownerActualRunCodeEmbedding {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d)
    (active : IncomingRunTransferLabel F x R phase reach margin target → Prop) :
    ↥(ownerActualRunCodes F x R phase reach margin target active) ↪
      IncomingRunTransferLabel F x R phase reach margin target where
  toFun c := selectedActualRunCodeEmbedding F x R phase reach margin target active
    ⟨c.val, ownerActualRunCodes_subset F x R phase reach margin target active c.property⟩
  inj' := by
    intro a b he
    apply Subtype.ext
    have h := congrArg (fun c : ↥(selectedActualRunCodes F x R phase reach margin target active) => c.val)
      ((selectedActualRunCodeEmbedding F x R phase reach margin target active).injective he)
    exact h

theorem ownerActualRunCodes_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin A : ℕ) (target : Site d)
    (active : IncomingRunTransferLabel F x R phase reach margin target → Prop)
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale) :
    (ownerActualRunCodes F x R phase reach margin target active).card ≤ incomingRunTransferLoadBound d A := by
  have hc := Fintype.card_le_of_injective
    (ownerActualRunCodeEmbedding F x R phase reach margin target active)
    (ownerActualRunCodeEmbedding F x R phase reach margin target active).injective
  rw [Fintype.card_coe] at hc
  exact hc.trans (incomingRunTransferLabel_card_le F x R phase reach margin A target hscale hreach)

theorem ownerActualRunCodes_requestChart_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin A : ℕ)
    (active : ∀ p, IncomingRunTransferLabel F x R phase reach margin p → Prop)
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale) (center : Site d) :
    (requestChart (fun p => ownerActualRunCodes F x R phase reach margin p (active p)) F.scale center).card ≤
      actualCoarseChartBound d 1 * incomingRunTransferLoadBound d A := by
  exact actual_encoded_run_requestChart_card_le F x R phase reach margin A hscale hreach _
    (fun p => ownerActualRunCodes_canonical F x R phase reach margin p (active p))
    (fun p => ownerActualRunCodeEmbedding F x R phase reach margin p (active p)) center

theorem ownerActualRunCodes_isLocallyConstant {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (R : Box d) (phase : Offset R)
    (reach margin : ℕ) (target : Site d)
    (active : ∀ x, IncomingRunTransferLabel F x R phase reach margin target → Prop)
    (hselected : IsLocallyConstant (fun x => selectedActualRunCodes F x R phase reach margin target (active x))) :
    IsLocallyConstant (fun x => ownerActualRunCodes F x R phase reach margin target (active x)) := by
  have howner : IsLocallyConstant (fun x => F.boxAt x target) :=
    (IsLocallyConstant.iff_continuous _).mpr (F.continuous_boxAt target)
  exact (howner.prodMk hselected).comp
    (fun data : HalfOpenLatticeBox d × Finset ℕ => if data.1.lower = target then data.2 else ∅)

/-- This packages genuine metadata selection with actual label extraction.
The chart-congruence obligation is explicit; arbitrary pointwise choices
of routes or packet generators do not supply it automatically. -/
theorem exists_coherent_actual_run_metadata {d nearFactor gap : ℕ} {Y : Type*}
    (F : RegulatedFaceFamily d nearFactor gap) (R : Box d) (phase : Offset R)
    (reach margin A window : ℕ)
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale)
    (active : ∀ x p, IncomingRunTransferLabel F x R phase reach margin p → Prop)
    (Valid : FreeBinaryShift d → Site d → Y → Prop) (codes : Y → Finset ℕ)
    (hexists : ∀ x p, ∃ y, Valid x p y)
    (hcongr : ∀ x p x' p', normalizedCoarseChartCode F window x p = normalizedCoarseChartCode F window x' p' →
      ∀ y, Valid x p y ↔ Valid x' p' y)
    (hcodes : ∀ x p y, Valid x p y → codes y = ownerActualRunCodes F x R phase reach margin p (active x p)) :
    ∃ selected : FreeBinaryShift d → Site d → Y,
      (∀ x p, Valid x p (selected x p)) ∧
      (∀ p, IsLocallyConstant (fun x => selected x p)) ∧
      (∀ g x p, selected (shiftFree g x) (g + p) = selected x p) ∧
      (∃ catalogue : Finset Y, ∀ x p, selected x p ∈ catalogue) ∧
      (∀ x p, codes (selected x p) = ownerActualRunCodes F x R phase reach margin p (active x p)) ∧
      (∀ x p, (codes (selected x p)).card ≤ incomingRunTransferLoadBound d A) ∧
      (∀ x center, (requestChart (fun p => codes (selected x p)) F.scale center).card ≤
        actualCoarseChartBound d 1 * incomingRunTransferLoadBound d A) := by
  obtain ⟨selected, hvalid, hlocal, hshift, hfinite⟩ :=
    exists_coherent_relative_chart_selection F window Valid hexists hcongr
  have heq (x : FreeBinaryShift d) (p : Site d) := hcodes x p (selected x p) (hvalid x p)
  refine ⟨selected, hvalid, hlocal, hshift, hfinite, heq, ?_, ?_⟩
  · intro x p
    rw [heq]
    exact ownerActualRunCodes_card_le F x R phase reach margin A p (active x p) hscale hreach
  · intro x center
    have hfun : (fun p => codes (selected x p)) =
        (fun p => ownerActualRunCodes F x R phase reach margin p (active x p)) := funext (heq x)
    rw [hfun]
    exact ownerActualRunCodes_requestChart_card_le F x R phase reach margin A (active x) hscale hreach center

/-- A phase is recorded modulo the mesh relative to the request anchor.
Absolute phase labels would fail to transport with the physical input. -/
def relativeRunPhase {d : ℕ} (R : Box d) (phase : Offset R) (anchor : Site d) : Offset R :=
  fun i => ⟨((offsetVector phase i - anchor i) % (R i : ℤ)).toNat, by
    have hp : (0 : ℤ) < (R i : ℤ) := by exact_mod_cast (R i).property
    have hnonneg := Int.emod_nonneg (offsetVector phase i - anchor i) hp.ne'
    have hlt := Int.emod_lt_of_pos (offsetVector phase i - anchor i) hp
    omega⟩

theorem relativeRunPhase_coord {d : ℕ} (R : Box d) (phase : Offset R) (anchor : Site d) (i : Fin d) :
    (relativeRunPhase R phase anchor i).val = ((offsetVector phase i - anchor i) % (R i : ℤ)).toNat := rfl

theorem relativeRunPhase_cast {d : ℕ} (R : Box d) (phase : Offset R) (anchor : Site d) (i : Fin d) :
    ((relativeRunPhase R phase anchor i).val : ℤ) = (offsetVector phase i - anchor i) % (R i : ℤ) := by
  rw [relativeRunPhase_coord, Int.toNat_of_nonneg]
  exact Int.emod_nonneg _ (by exact_mod_cast (R i).property.ne')

theorem relativeRunPhase_injective {d : ℕ} (R : Box d) (anchor : Site d) :
    Function.Injective (fun phase => relativeRunPhase R phase anchor) := by
  intro phase phase' he
  funext i
  apply Fin.ext
  have hi := congrArg (fun f : Offset R => ((f i).val : ℤ)) he
  change ((relativeRunPhase R phase anchor i).val : ℤ) = ((relativeRunPhase R phase' anchor i).val : ℤ) at hi
  rw [relativeRunPhase_cast, relativeRunPhase_cast] at hi
  have hm : offsetVector phase i - anchor i ≡ offsetVector phase' i - anchor i [ZMOD (R i : ℤ)] := hi
  have hm' : offsetVector phase i ≡ offsetVector phase' i [ZMOD (R i : ℤ)] := by
    simpa only [sub_add_cancel] using hm.add_right (anchor i)
  change offsetVector phase i % (R i : ℤ) = offsetVector phase' i % (R i : ℤ) at hm'
  have hlt : offsetVector phase i < (R i : ℤ) := by
    change ((phase i).val : ℤ) < (R i : ℤ)
    exact_mod_cast (phase i).isLt
  have hlt' : offsetVector phase' i < (R i : ℤ) := by
    change ((phase' i).val : ℤ) < (R i : ℤ)
    exact_mod_cast (phase' i).isLt
  have hnonneg : (0 : ℤ) ≤ offsetVector phase i := Int.natCast_nonneg _
  have hnonneg' : (0 : ℤ) ≤ offsetVector phase' i := Int.natCast_nonneg _
  rw [Int.emod_eq_of_lt hnonneg hlt, Int.emod_eq_of_lt hnonneg' hlt'] at hm'
  change ((phase i).val : ℤ) = ((phase' i).val : ℤ) at hm'
  exact_mod_cast hm'

def translateRunPhase {d : ℕ} (R : Box d) (g : Site d) (phase : Offset R) : Offset R :=
  relativeRunPhase R phase (-g)

theorem translateRunPhase_cast {d : ℕ} (R : Box d) (g : Site d) (phase : Offset R) (i : Fin d) :
    offsetVector (translateRunPhase R g phase) i = (offsetVector phase i + g i) % (R i : ℤ) := by
  change ((relativeRunPhase R phase (-g) i).val : ℤ) = _
  rw [relativeRunPhase_cast]
  simp only [Pi.neg_apply, sub_neg_eq_add]

/-- Translating a phase also reindexes its cells by the Euclidean carry.
The equality is about the actual physical anchors, not just residues. -/
def translateRunIndexCarry {d : ℕ} (R : Box d) (g : Site d) (phase : Offset R) : Site d :=
  fun i => (offsetVector phase i + g i) / (R i : ℤ)

theorem periodicGridAnchor_translateRunPhase {d : ℕ} (R : Box d) (g k : Site d) (phase : Offset R) :
    periodicGridAnchor R (translateRunPhase R g phase) (k + translateRunIndexCarry R g phase) =
      g + periodicGridAnchor R phase k := by
  funext i
  change offsetVector (translateRunPhase R g phase) i +
      (k i + (offsetVector phase i + g i) / (R i : ℤ)) * (R i : ℤ) =
    g i + (offsetVector phase i + k i * (R i : ℤ))
  rw [translateRunPhase_cast]
  have h := Int.emod_add_mul_ediv (offsetVector phase i + g i) (R i : ℤ)
  nlinarith

theorem relativeRunPhase_translate {d : ℕ} (R : Box d) (g anchor : Site d) (phase : Offset R) :
    relativeRunPhase R (translateRunPhase R g phase) (g + anchor) = relativeRunPhase R phase anchor := by
  funext i
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [relativeRunPhase_cast, relativeRunPhase_cast]
  have ht : offsetVector (translateRunPhase R g phase) i ≡ offsetVector phase i + g i [ZMOD (R i : ℤ)] := by
    change (offsetVector (relativeRunPhase R phase (-g)) i) % (R i : ℤ) = _
    change ((relativeRunPhase R phase (-g) i).val : ℤ) % (R i : ℤ) = _
    rw [relativeRunPhase_cast]
    simp only [Pi.neg_apply, sub_neg_eq_add, Int.emod_emod]
  have hm := ht.sub (Int.ModEq.refl (g i + anchor i))
  rw [show offsetVector phase i + g i - (g i + anchor i) = offsetVector phase i - anchor i by omega] at hm
  exact hm.eq

theorem translateRunPhase_injective {d : ℕ} (R : Box d) (g : Site d) :
    Function.Injective (translateRunPhase R g) := by
  intro phase phase' he
  apply relativeRunPhase_injective R 0
  have h := congrArg (fun p => relativeRunPhase R p (g + 0)) he
  change relativeRunPhase R (translateRunPhase R g phase) (g + 0) =
    relativeRunPhase R (translateRunPhase R g phase') (g + 0) at h
  rw [relativeRunPhase_translate, relativeRunPhase_translate] at h
  exact h

def translateRunPhaseEquiv {d : ℕ} (R : Box d) (g : Site d) : Offset R ≃ Offset R :=
  Equiv.ofBijective (translateRunPhase R g)
    ⟨translateRunPhase_injective R g, Finite.surjective_of_injective (translateRunPhase_injective R g)⟩

abbrev AllPhaseIncomingRunLabel {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (reach margin : ℕ) (target : Site d) :=
  Σ phase : Offset R, IncomingRunTransferLabel F x R phase reach margin target

def allPhaseIncomingRunDescriptor {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (reach margin : ℕ) (target : Site d)
    (label : AllPhaseIncomingRunLabel F x R reach margin target) : Offset R × ActualRunRelativeDescriptor d :=
  (relativeRunPhase R label.1 target, incomingRunRelativeDescriptor F x R label.1 reach margin target label.2)

theorem allPhaseIncomingRunDescriptor_injective {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (reach margin : ℕ) (target : Site d) :
    Function.Injective (allPhaseIncomingRunDescriptor F x R reach margin target) := by
  rintro ⟨phase, label⟩ ⟨phase', label'⟩ he
  have hp : phase = phase' := relativeRunPhase_injective R target (congrArg Prod.fst he)
  cases hp
  have hl : label = label' := incomingRunRelativeDescriptor_injective F x R phase reach margin target
    (congrArg Prod.snd he)
  cases hl
  rfl

def allPhaseIncomingRunCode {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (reach margin : ℕ) (target : Site d)
    (label : AllPhaseIncomingRunLabel F x R reach margin target) : ℕ :=
  Encodable.encode (allPhaseIncomingRunDescriptor F x R reach margin target label)

theorem allPhaseIncomingRunCode_injective {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (reach margin : ℕ) (target : Site d) :
    Function.Injective (allPhaseIncomingRunCode F x R reach margin target) := by
  intro a b he
  exact allPhaseIncomingRunDescriptor_injective F x R reach margin target (Encodable.encode_injective he)

theorem allPhaseIncomingRunLabel_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (reach margin A : ℕ) (target : Site d)
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale) :
    Fintype.card (AllPhaseIncomingRunLabel F x R reach margin target) ≤
      volume R * incomingRunTransferLoadBound d A := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _phase : Offset R, incomingRunTransferLoadBound d A :=
      Finset.sum_le_sum (fun phase _ => incomingRunTransferLabel_card_le F x R phase reach margin A target hscale hreach)
    _ = _ := by simp [Offset, volume, Fintype.card_pi]

def selectedAllPhaseRunCodes {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (reach margin : ℕ) (target : Site d)
    (active : AllPhaseIncomingRunLabel F x R reach margin target → Prop) : Finset ℕ :=
  (Finset.univ.filter active).image (allPhaseIncomingRunCode F x R reach margin target)

def selectedAllPhaseRunCodeEmbedding {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (reach margin : ℕ) (target : Site d)
    (active : AllPhaseIncomingRunLabel F x R reach margin target → Prop) :
    ↥(selectedAllPhaseRunCodes F x R reach margin target active) ↪ AllPhaseIncomingRunLabel F x R reach margin target where
  toFun c := (Finset.mem_image.mp c.property).choose
  inj' := by
    intro a b he
    apply Subtype.ext
    exact (Finset.mem_image.mp a.property).choose_spec.2.symm.trans
      ((congrArg (allPhaseIncomingRunCode F x R reach margin target) he).trans
        (Finset.mem_image.mp b.property).choose_spec.2)

theorem selectedAllPhaseRunCodes_card {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (reach margin : ℕ) (target : Site d)
    (active : AllPhaseIncomingRunLabel F x R reach margin target → Prop) :
    (selectedAllPhaseRunCodes F x R reach margin target active).card =
      ((Finset.univ : Finset (AllPhaseIncomingRunLabel F x R reach margin target)).filter active).card :=
  Finset.card_image_of_injective _ (allPhaseIncomingRunCode_injective F x R reach margin target)

theorem selectedAllPhaseRunCodes_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (reach margin A : ℕ) (target : Site d)
    (active : AllPhaseIncomingRunLabel F x R reach margin target → Prop)
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale) :
    (selectedAllPhaseRunCodes F x R reach margin target active).card ≤
      volume R * incomingRunTransferLoadBound d A := by
  rw [selectedAllPhaseRunCodes_card]
  exact (Finset.card_filter_le _ _).trans (by
    simpa only [Finset.card_univ] using allPhaseIncomingRunLabel_card_le F x R reach margin A target hscale hreach)

end ContinuousRectangleTilings
