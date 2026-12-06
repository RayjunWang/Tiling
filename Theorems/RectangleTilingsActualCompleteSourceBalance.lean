import Theorems.RectangleTilingsActualRequestWindows

/-!
# Complete actual request fields give the literal owner balance

Every nonzero contribution is both in the actual incoming catalogue and
in the proved fourteen-scale owner window. Consequently the complete
request field in that window has exactly the signed macrocurrent charge.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem mem_map_equiv_symm_iff {α β : Type*} (e : α ≃ β) (S : Finset β) (a : α) :
    a ∈ S.map e.symm.toEmbedding ↔ e a ∈ S := by
  constructor
  · intro ha
    obtain ⟨b, hb, he⟩ := Finset.mem_map.mp ha
    have hh := congrArg e he
    simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] at hh
    exact hh ▸ hb
  · intro ha
    exact Finset.mem_map.mpr ⟨e a, ha, e.symm_apply_apply a⟩

theorem sum_eq_of_same_nonzero_members {α G : Type*} [AddCommMonoid G]
    (S T : Finset α) (f : α → G) (h : ∀ a, f a ≠ 0 → (a ∈ S ↔ a ∈ T)) :
    (∑ a ∈ S, f a) = ∑ a ∈ T, f a := by
  have hf : S.filter (fun a => f a ≠ 0) = T.filter (fun a => f a ≠ 0) := by
    ext a
    simp only [Finset.mem_filter]
    by_cases ha : f a = 0
    · simp only [ha, ne_eq, not_true_eq_false, and_false]
    · exact and_congr (h a ha) Iff.rfl
  calc
    _ = ∑ a ∈ S.filter (fun a => f a ≠ 0), f a :=
      (Finset.sum_filter_of_ne (fun _ _ hn => hn)).symm
    _ = ∑ a ∈ T.filter (fun a => f a ≠ 0), f a := by rw [hf]
    _ = _ := Finset.sum_filter_of_ne (fun _ _ hn => hn)

section

variable {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (x : FreeBinaryShift 4) (reference : Site 4)

theorem compact_request_nonzero_incomingCatalogue (negative : Bool)
    (href : (F.boxAt x reference).lower = reference)
    (r : ChosenCompactRequestIndex (reach := reach) F margin selected x)
    (hne : (compactRequestSelectedClass (reach := reach) F margin selected x r).coreVector negative (F.boxAt x reference) ≠ 0) :
    r ∈ incomingCompactRequestCatalogue F margin hexcl selected hvalid x reference hmesh hreach hscale := by
  let cls := compactRequestSelectedClass (reach := reach) F margin selected x r
  have hv := hvalid cls.val.2.1 cls.val.2.2 x cls.val.1
  rw [cls.selected_eq] at hv
  have hsource : F.boxAt x cls.val.1 ∈ nearbyAssignedBoxes F x 5 reference := by
    by_contra hs
    have hz := cls.data.core_vector_eq_zero_of_source_outside_chart F margin hexcl x cls.val.1 hv.1 hscale reference href hs
    apply hne
    change signedRunTransfer negative (actualCarrierVector F x P (runGeometryCells
      (runGeometryBox (cls.val.1 + cls.data.family.origin) cls.data.template.core)) (F.boxAt x reference)) = 0
    rw [hz]
    cases negative <;> simp [signedRunTransfer]
  apply (mem_map_equiv_symm_iff (compactRequestEquivSelectedClass F margin selected x hexcl hmesh hreach hscale hvalid)
    (incomingSelectedClassCatalogue F margin hexcl selected hvalid x reference) r).mpr
  exact (mem_incomingSelectedClassCatalogue_iff F margin hexcl selected hvalid x reference cls).mpr hsource

theorem original_request_nonzero_incomingCatalogue
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (href : (F.boxAt x reference).lower = reference)
    (r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x)
    (hne : (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r).ownerVector hM negative (F.boxAt x reference) ≠ 0) :
    r ∈ incomingOriginalRunRequestCatalogue F margin hexcl selected hvalid x reference hmesh hreach hscale := by
  let e := runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r
  have hv := hvalid e.phase e.rank x e.source
  rw [e.selected_eq] at hv
  have hsource : F.boxAt x e.source ∈ nearbyAssignedBoxes F x 5 reference := by
    by_contra hs
    exact hne (e.data.edge_vector_eq_zero_of_source_outside_chart F margin hexcl x e.source hv.1 hmesh hreach hscale hM negative e.edge reference href hs)
  apply (mem_map_equiv_symm_iff (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid)
    (incomingSelectedRunEdgeCatalogue F margin hexcl selected hvalid x reference) r).mpr
  exact (mem_incomingSelectedRunEdgeCatalogue_iff F margin hexcl selected hvalid x reference e).mpr hsource

theorem compact_window_current (negative : Bool)
    (href : (F.boxAt x reference).lower = reference)
    (hsize : 3 * F.scale + (base + M + h0) ≤ 11 * F.scale) :
    (∑ r ∈ requestsOnAnchors (chosenCompactCoreRequests (reach := reach) F margin selected x) (actualRequestOwnerWindow F reference),
      (compactRequestSelectedClass (reach := reach) F margin selected x r).coreVector negative (F.boxAt x reference)) =
      ∑ r ∈ incomingCompactRequestCatalogue F margin hexcl selected hvalid x reference hmesh hreach hscale,
        (compactRequestSelectedClass (reach := reach) F margin selected x r).coreVector negative (F.boxAt x reference) := by
  apply sum_eq_of_same_nonzero_members
  intro r hn
  have hw := compact_request_anchor_in_ownerWindow F margin selected x negative hsize r reference hn
  have hi := compact_request_nonzero_incomingCatalogue F margin hexcl selected hvalid hmesh hreach hscale x reference negative href r hn
  exact iff_of_true ((mem_requestsOnAnchors _ _ r).mpr hw) hi

theorem original_window_current (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (href : (F.boxAt x reference).lower = reference) :
    (∑ r ∈ requestsOnAnchors (chosenActiveRunRequests (reach := reach) F margin selected x) (actualRequestOwnerWindow F reference),
      (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r).ownerVector hM negative (F.boxAt x reference)) =
      ∑ r ∈ incomingOriginalRunRequestCatalogue F margin hexcl selected hvalid x reference hmesh hreach hscale,
        (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r).ownerVector hM negative (F.boxAt x reference) := by
  apply sum_eq_of_same_nonzero_members
  intro r hn
  have hw := original_request_anchor_in_ownerWindow F margin selected x hexcl hmesh hreach hscale hvalid hM negative r reference hn
  have hi := original_request_nonzero_incomingCatalogue F margin hexcl selected hvalid hmesh hreach hscale x reference hM negative href r hn
  exact iff_of_true ((mem_requestsOnAnchors _ _ r).mpr hw) hi

theorem window_source_target_current (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (negative : Bool) (anchors : Finset (Site 4)) (H : HalfOpenLatticeBox 4) :
    (∑ p ∈ anchors, chargeShift P p
      (compactSourceTarget (reach := reach) F margin selected negative x p (H.translate (-p)) +
        originalRunSourceTarget (reach := reach) F margin selected hM negative x p (H.translate (-p)))) =
      (∑ r ∈ requestsOnAnchors (chosenCompactCoreRequests (reach := reach) F margin selected x) anchors,
        (compactRequestSelectedClass (reach := reach) F margin selected x r).coreVector negative H) +
      (∑ r ∈ requestsOnAnchors (chosenActiveRunRequests (reach := reach) F margin selected x) anchors,
        (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r).ownerVector hM negative H) := by
  have hc (p : Site 4) :
      (∑ code : ↥(chosenCompactCoreRequests (reach := reach) F margin selected x p),
        (compactRequestSelectedClass (reach := reach) F margin selected x ⟨p, code⟩).coreVector negative H) =
      chargeShift P p (compactSourceTarget (reach := reach) F margin selected negative x p (H.translate (-p))) := by
    calc
      _ = ∑ code : ↥(chosenCompactCoreRequests (reach := reach) F margin selected x p),
          chargeShift P p (compactCodeTarget F selected negative x p code.val (H.translate (-p))) := by
        apply Finset.sum_congr rfl
        intro code _
        exact compact_request_vector_eq_target F margin selected x negative ⟨p, code⟩ H
      _ = ∑ code ∈ chosenCompactCoreRequests (reach := reach) F margin selected x p,
          chargeShift P p (compactCodeTarget F selected negative x p code (H.translate (-p))) :=
        Finset.sum_coe_sort _ (fun code => chargeShift P p (compactCodeTarget F selected negative x p code (H.translate (-p))))
      _ = _ := by simp only [compactSourceTarget, map_sum]
  have hr (p : Site 4) :
      (∑ code : ↥(chosenActiveRunRequests (reach := reach) F margin selected x p),
        (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid ⟨p, code⟩).ownerVector hM negative H) =
      chargeShift P p (originalRunSourceTarget (reach := reach) F margin selected hM negative x p (H.translate (-p))) := by
    calc
      _ = ∑ code : ↥(chosenActiveRunRequests (reach := reach) F margin selected x p),
          chargeShift P p (originalRunCodeTarget selected hM negative x p code.val (H.translate (-p))) := by
        apply Finset.sum_congr rfl
        intro code _
        exact original_request_vector_eq_target F margin selected x hexcl hmesh hreach hscale hvalid hM negative ⟨p, code⟩ H
      _ = ∑ code ∈ chosenActiveRunRequests (reach := reach) F margin selected x p,
          chargeShift P p (originalRunCodeTarget selected hM negative x p code (H.translate (-p))) :=
        Finset.sum_coe_sort _ (fun code => chargeShift P p (originalRunCodeTarget selected hM negative x p code (H.translate (-p))))
      _ = _ := by simp only [originalRunSourceTarget, map_sum]
  rw [sum_requestsOnAnchors, sum_requestsOnAnchors, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [hc, hr, map_add]

end

/-- The complete, finite-key source target has the original owner charge.
Its sum uses every actual active request in the proved owner window. -/
theorem tagged_actual_source_target_owner_balance
    {nearFactor gap meshBound reach margin M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (palette P : Finset (Box 4)) (a b : ℕ+) (c : Box 4 → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant 4,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (hmesh : ∀ tag : MacroCoefficientCopy palette c, ∀ i, (tag.box a b i : ℕ) ≤ meshBound)
    (hscale : meshBound ≤ F.scale) (hreach : 2 * meshBound ≤ reach)
    (hexcl : ∀ (x : FreeBinaryShift 4) (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b)),
      MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (tag.box a b) phase reach margin))
    (selected : ∀ tag : MacroCoefficientCopy palette c, WholeClassSelectorFamily P (tag.box a b) M base h0 A window N)
    (hvalid : ∀ tag phase rank x p,
      WholeClassProfileSelectionValid F margin (fun x phase => hexcl x tag phase) phase rank x p
        (selected tag phase rank x p))
    (hP : TwoAxisCondition P) (hMpos : 0 < M)
    (hM : ∀ C ∈ P, ∀ i : Fin 4, (C i : ℕ) ∣ M) (reference : Site 4)
    (href : (F.boxAt x reference).lower = reference)
    (hsize : 3 * F.scale + (base + M + h0) ≤ 11 * F.scale) :
    (∑ p ∈ actualRequestOwnerWindow F reference, chargeShift P p
      (taggedActualSourceTarget (reach := reach) F (fun tag : MacroCoefficientCopy palette c => tag.box a b)
        selected margin hM MacroCoefficientCopy.negative x p ((F.boxAt x reference).translate (-p)))) =
      finiteRegionCharge P (runGeometryCells (F.boxAt x reference)) := by
  unfold taggedActualSourceTarget
  simp only [map_sum]
  rw [Finset.sum_comm]
  have hwindow (tag : MacroCoefficientCopy palette c) :=
    window_source_target_current F margin (fun x phase => hexcl x tag phase) (selected tag) (hvalid tag)
      (hmesh tag) hreach (fun i => (hmesh tag i).trans hscale) x hM tag.negative
      (actualRequestOwnerWindow F reference) (F.boxAt x reference)
  simp_rw [hwindow]
  have hc (tag : MacroCoefficientCopy palette c) :=
    compact_window_current F margin (fun x phase => hexcl x tag phase) (selected tag) (hvalid tag)
      (hmesh tag) hreach (fun i => (hmesh tag i).trans hscale) x reference tag.negative href hsize
  have hr (tag : MacroCoefficientCopy palette c) :=
    original_window_current F margin (fun x phase => hexcl x tag phase) (selected tag) (hvalid tag)
      (hmesh tag) hreach (fun i => (hmesh tag i).trans hscale) x reference hM tag.negative href
  simp_rw [hc, hr]
  exact signed_tagged_incoming_request_catalogue_current F x palette P a b c hweights hmesh hscale hreach
    hexcl selected hvalid hP hMpos hM reference

end ContinuousRectangleTilings
