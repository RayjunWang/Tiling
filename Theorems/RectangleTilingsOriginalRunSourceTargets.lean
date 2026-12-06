import Theorems.RectangleTilingsRunChargeNormalization

/-!
# Literal original-run source targets determined by the complete finite key

The target uses the actual decoded owner pair and the selected relative
whole-class route. Normalization is proved from the physical route,
including source offset and interval start. Equality of retained tuple
lookups and actual candidate charts transports the entire source target.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}

def RunCandidateCoordinates.MatchesSelectedEdge (c : RunCandidateCoordinates R)
    (data : WholeClassRunTuple P R M base h0 A window N) (e : ChosenDirectedRunEdge data) : Prop :=
  c.kind = e.axis.succ ∧
    ((data.route e.axis e.active).owner e.fromIndex).translate c.source.lower = c.fromOwner ∧
    ((data.route e.axis e.active).owner e.toIndex).translate c.source.lower = c.toOwner ∧
    (data.route e.axis e.active).weight e.fromIndex e.toIndex ≠ 0 ∧
    NegativeOwnerAtZero e.axis c.fromOwner c.toOwner

theorem RunCandidateCoordinates.exists_selected_edge (c : RunCandidateCoordinates R)
    (data : WholeClassRunTuple P R M base h0 A window N) (h : c.IsChosenActiveEdge (some data)) :
    ∃ e : ChosenDirectedRunEdge data, c.MatchesSelectedEdge data e := by
  obtain ⟨_, _, i, hi, D, E, hk, hf, ht, hw, hn⟩ := h
  exact ⟨⟨i, hi, D, E⟩, hk, hf, ht, hw, hn⟩

theorem RunCandidateCoordinates.matches_selected_edge_unique {c : RunCandidateCoordinates R}
    {data : WholeClassRunTuple P R M base h0 A window N} {e f : ChosenDirectedRunEdge data}
    (he : c.MatchesSelectedEdge data e) (hf : c.MatchesSelectedEdge data f) : e = f := by
  apply chosenDirectedEdgeDescriptor_injective data c.source.lower
  exact Prod.ext (he.1.symm.trans hf.1)
    (Prod.ext (he.2.1.trans hf.2.1.symm) (he.2.2.1.trans hf.2.2.1.symm))

def RunCandidateCoordinates.chosenSelectedEdge (c : RunCandidateCoordinates R)
    (data : WholeClassRunTuple P R M base h0 A window N) (h : c.IsChosenActiveEdge (some data)) :
    ChosenDirectedRunEdge data := (c.exists_selected_edge data h).choose

def relativeOriginalRunTarget (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (negative : Bool) (c : RunCandidateCoordinates R)
    (data : Option (WholeClassRunTuple P R M base h0 A window N)) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  match data with
  | none => 0
  | some data => if h : c.IsChosenActiveEdge (some data) then
      let e := c.chosenSelectedEdge data h
      faceOwnerCharge c.toOwner c.fromOwner H
        (projectedRunChargeMap P e.axis M (fun C hC => hM C hC e.axis)
          (c.source.lower e.axis + (data.route e.axis e.active).region.lower e.axis)
          (M * data.template.tails e.axis) (dvd_mul_right M _)
          (chargeShift (deleteAxisPalette P e.axis) (Fin.removeNth e.axis c.source.lower)
            (signedRunTransfer negative ((data.route e.axis e.active).weight e.fromIndex e.toIndex))))
    else 0

theorem relativeOriginalRunTarget_of_matches
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (c : RunCandidateCoordinates R) (data : WholeClassRunTuple P R M base h0 A window N)
    (hactive : c.IsChosenActiveEdge (some data)) (e : ChosenDirectedRunEdge data)
    (he : c.MatchesSelectedEdge data e) (H : HalfOpenLatticeBox 4) :
    relativeOriginalRunTarget hM negative c (some data) H =
      faceOwnerCharge c.toOwner c.fromOwner H
        (projectedRunChargeMap P e.axis M (fun C hC => hM C hC e.axis)
          (c.source.lower e.axis + (data.route e.axis e.active).region.lower e.axis)
          (M * data.template.tails e.axis) (dvd_mul_right M _)
          (chargeShift (deleteAxisPalette P e.axis) (Fin.removeNth e.axis c.source.lower)
            (signedRunTransfer negative ((data.route e.axis e.active).weight e.fromIndex e.toIndex)))) := by
  simp only [relativeOriginalRunTarget, dif_pos hactive]
  have heq : c.chosenSelectedEdge data hactive = e := c.matches_selected_edge_unique
    (c.exists_selected_edge data hactive).choose_spec he
  cases heq
  rfl

theorem normalized_actual_edge_eq_relativeOriginalRunTarget
    {nearFactor gap reach : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (x : FreeBinaryShift 4) (p : Site 4) (c : RunCandidateCoordinates R)
    (data : WholeClassRunTuple P R M base h0 A window N)
    (hreal : data.IsRealized F margin hexcl x (p + c.source.lower))
    (hactive : c.IsChosenActiveEdge (some data)) (e : ChosenDirectedRunEdge data)
    (he : c.MatchesSelectedEdge data e) (H : HalfOpenLatticeBox 4) :
    let source := p + c.source.lower
    let routing := (data.route e.axis e.active).routing F x source (hreal.2 e.axis e.active)
    chargeShift P (-p)
      (faceOwnerCharge (((data.route e.axis e.active).owner e.toIndex).translate source)
        (((data.route e.axis e.active).owner e.fromIndex).translate source) (H.translate p)
        (projectedRunChargeMap P e.axis M (fun C hC => hM C hC e.axis)
          (((data.route e.axis e.active).region.translate source).lower e.axis)
          (M * data.template.tails e.axis) (dvd_mul_right M _)
          (signedRunTransfer negative (routing.weight e.fromIndex e.toIndex)))) =
      relativeOriginalRunTarget hM negative c (some data) H := by
  dsimp only
  rw [relativeOriginalRunTarget_of_matches hM negative c data hactive e he H,
    RelativeRunRouting.routing_weight]
  have hsign (g : Site 3) (w : RectangleChargeRing (deleteAxisPalette P e.axis)) :
      signedRunTransfer negative (chargeShift (deleteAxisPalette P e.axis) g w) =
        chargeShift (deleteAxisPalette P e.axis) g (signedRunTransfer negative w) := by
    cases negative <;> simp only [signedRunTransfer, Bool.false_eq_true, if_false, if_true, map_neg]
  rw [hsign]
  have hfrom : ((data.route e.axis e.active).owner e.fromIndex).translate (p + c.source.lower) = c.fromOwner.translate p := by
    rw [← he.2.1, HalfOpenLatticeBox.translate_add]
  have hto : ((data.route e.axis e.active).owner e.toIndex).translate (p + c.source.lower) = c.toOwner.translate p := by
    rw [← he.2.2.1, HalfOpenLatticeBox.translate_add]
  rw [hfrom, hto]
  exact normalize_run_transfer_from_relative_source P e.axis M (fun C hC => hM C hC e.axis)
    ((data.route e.axis e.active).region.lower e.axis) (M * data.template.tails e.axis) (dvd_mul_right M _)
    c.toOwner c.fromOwner H p c.source.lower (signedRunTransfer negative ((data.route e.axis e.active).weight e.fromIndex e.toIndex))

def originalRunCodeTarget (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (x : FreeBinaryShift 4) (p : Site 4) (code : ℕ) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  match decodeRunCandidateCoordinates R code with
  | none => 0
  | some c => relativeOriginalRunTarget hM negative c (selected c.sourcePhase c.rank x (p + c.source.lower)) H

theorem originalRunCodeTarget_congr
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (codes : Finset ℕ) (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q)
    (code : ℕ) (hc : code ∈ codes) (H : HalfOpenLatticeBox 4) :
    originalRunCodeTarget selected hM negative x p code H = originalRunCodeTarget selected hM negative y q code H := by
  cases hd : decodeRunCandidateCoordinates R code with
  | none => simp only [originalRunCodeTarget, hd]
  | some c =>
    have hv := wholeClassLookupCode_readback selected codes catalogue hbound he code hc hd
    simp only [originalRunCodeTarget, hd, hv]

def originalRunSourceTarget {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (x : FreeBinaryShift 4) (p : Site 4) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  ∑ code ∈ chosenActiveRunRequests (reach := reach) F margin selected x p,
    originalRunCodeTarget selected hM negative x p code H

theorem originalRunSourceTarget_congr
    {nearFactor gap reach L : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (codes : Finset ℕ) (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hL : reach + 12 * F.scale ≤ L)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hcandidate : ∀ x p, actualRunCandidateCodes F R reach margin x p ⊆ codes)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (hcoarse : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (hlookup : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q)
    (H : HalfOpenLatticeBox 4) :
    originalRunSourceTarget (reach := reach) F margin selected hM negative x p H =
      originalRunSourceTarget (reach := reach) F margin selected hM negative y q H := by
  have hfields := actual_selected_request_fields_congr selected codes catalogue hbound F margin hmesh hL
    hexcl hcandidate hcoarse hlookup
  unfold originalRunSourceTarget
  rw [hfields.1]
  apply Finset.sum_congr rfl
  intro code hcode
  have hc : code ∈ codes := hcandidate x p
    ((mem_chosenActiveRunRequests_iff F margin selected x p code).mp hcode).1
  exact originalRunCodeTarget_congr selected hM negative codes catalogue hbound hlookup code hc H

end

end ContinuousRectangleTilings
