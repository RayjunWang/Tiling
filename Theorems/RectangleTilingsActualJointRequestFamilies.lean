import Theorems.RectangleTilingsActualRunRequestFamilies

/-!
# Joint indexing of all actual tagged source requests

Compact and original-run codes are disjoint by their decoded kind.
Outer tags and finite decorations therefore give a literal injective
packet-label alphabet. The number of actual base requests has a bound
before the physical guard and regulated scale.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem chosenCompactCoreRequests_disjoint_active
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (p : Site 4) :
    Disjoint (chosenCompactCoreRequests (reach := reach) F margin selected x p)
      (chosenActiveRunRequests (reach := reach) F margin selected x p) := by
  apply Finset.disjoint_left.mpr
  intro code hc ha
  obtain ⟨_, c, hd, hcore⟩ := (mem_chosenCompactCoreRequests_iff F margin selected x p code).mp hc
  obtain ⟨_, e, he, hactive⟩ := (mem_chosenActiveRunRequests_iff F margin selected x p code).mp ha
  have hce : e = c := Option.some.inj (he.symm.trans hd)
  subst e
  cases hs : selected c.sourcePhase c.rank x (p + c.source.lower) with
  | none => simp only [hs, RunCandidateCoordinates.IsChosenCompactCore] at hcore
  | some data =>
    rw [hs] at hcore hactive
    obtain ⟨_, _, i, _, _, _, hkind, _, _, _, _⟩ := hactive
    have hh := congrArg Fin.val (hcore.2.2.1.symm.trans hkind)
    change 0 = i.val + 1 at hh
    omega

section

variable {I : Type*} [Fintype I] {nearFactor gap reach : ℕ} {P : Finset (Box 4)}
    {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (selected : ∀ tag, WholeClassSelectorFamily P (boxes tag) M base h0 A window N)
    (x : FreeBinaryShift 4) (p : Site 4)

abbrev ActualSourceRequestIndex :=
  (Σ tag : I, ↥(chosenCompactCoreRequests (reach := reach) F margin (selected tag) x p)) ⊕
    (Σ tag : I, ↥(chosenActiveRunRequests (reach := reach) F margin (selected tag) x p))

def actualSourceRequestBasePair : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p → I × ℕ :=
  Sum.elim (fun j => (j.1, j.2.val)) (fun j => (j.1, j.2.val))

omit [Fintype I] in
theorem actualSourceRequestBasePair_injective :
    Function.Injective (actualSourceRequestBasePair (reach := reach) F boxes margin selected x p) := by
  intro a b he
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have ht : a.1 = b.1 := congrArg Prod.fst he
      rcases a with ⟨t, a⟩
      rcases b with ⟨s, b⟩
      dsimp only at ht
      subst s
      have hab : a = b := Subtype.ext (congrArg Prod.snd he)
      cases hab
      rfl
    | inr b =>
      have ht : a.1 = b.1 := congrArg Prod.fst he
      rcases a with ⟨t, a⟩
      rcases b with ⟨s, b⟩
      dsimp only at ht
      subst s
      have hab : a.val = b.val := congrArg Prod.snd he
      exact False.elim (Finset.disjoint_left.mp (chosenCompactCoreRequests_disjoint_active F margin (selected t) x p)
        (hab ▸ a.property) b.property)
  | inr a =>
    cases b with
    | inl b =>
      have ht : a.1 = b.1 := congrArg Prod.fst he
      rcases a with ⟨t, a⟩
      rcases b with ⟨s, b⟩
      dsimp only at ht
      subst s
      have hab : a.val = b.val := congrArg Prod.snd he
      exact False.elim (Finset.disjoint_left.mp (chosenCompactCoreRequests_disjoint_active F margin (selected t) x p)
        b.property (hab ▸ a.property))
    | inr b =>
      have ht : a.1 = b.1 := congrArg Prod.fst he
      rcases a with ⟨t, a⟩
      rcases b with ⟨s, b⟩
      dsimp only at ht
      subst s
      have hab : a = b := Subtype.ext (congrArg Prod.snd he)
      cases hab
      rfl

omit [Fintype I] in
theorem actualSourceRequest_candidate_mem
    (j : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p) :
    (actualSourceRequestBasePair F boxes margin selected x p j).2 ∈
      actualRunCandidateCodes F (boxes (actualSourceRequestBasePair F boxes margin selected x p j).1) reach margin x p := by
  cases j with
  | inl j => exact ((mem_chosenCompactCoreRequests_iff F margin (selected j.1) x p j.2.val).mp j.2.property).1
  | inr j => exact ((mem_chosenActiveRunRequests_iff F margin (selected j.1) x p j.2.val).mp j.2.property).1

def actualSourcePacketRequestCode {components : ℕ}
    (j : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p)
    (decoration : JointPaletteDecoration components (actualCoarseChartBound 4 3)) : ℕ :=
  taggedRunRequestCode (Fintype.equivFin I (actualSourceRequestBasePair F boxes margin selected x p j).1)
    (decoratedPaletteCode (actualSourceRequestBasePair F boxes margin selected x p j).2 decoration)

theorem actualSourcePacketRequestCode_injective {components : ℕ} :
    Function.Injective (fun jd : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p ×
        JointPaletteDecoration components (actualCoarseChartBound 4 3) =>
      actualSourcePacketRequestCode F boxes margin selected x p jd.1 jd.2) := by
  intro a b he
  have hout :
      (Fintype.equivFin I (actualSourceRequestBasePair F boxes margin selected x p a.1).1,
        decoratedPaletteCode (actualSourceRequestBasePair F boxes margin selected x p a.1).2 a.2) =
      (Fintype.equivFin I (actualSourceRequestBasePair F boxes margin selected x p b.1).1,
        decoratedPaletteCode (actualSourceRequestBasePair F boxes margin selected x p b.1).2 b.2) := Encodable.encode_injective he
  have hin : ((actualSourceRequestBasePair F boxes margin selected x p a.1).2, a.2) =
      ((actualSourceRequestBasePair F boxes margin selected x p b.1).2, b.2) :=
    decoratedPaletteCode_injective (congrArg Prod.snd hout)
  have hdec : a.2 = b.2 := congrArg (fun pair : ℕ × JointPaletteDecoration components (actualCoarseChartBound 4 3) => pair.2) hin
  exact Prod.ext (actualSourceRequestBasePair_injective F boxes margin selected x p
    (Prod.ext ((Fintype.equivFin I).injective (congrArg Prod.fst hout)) (congrArg Prod.fst hin))) hdec

def actualSourcePotentialPacketRequests (components : ℕ) : Finset ℕ :=
  Finset.univ.biUnion (fun tag : I =>
    (jointPalettePotentialRequests F (boxes tag) reach margin components (actualCoarseChartBound 4 3) x p).image
      (taggedRunRequestCode (Fintype.equivFin I tag)))

theorem actualSourcePacketRequestCode_mem {components : ℕ}
    (j : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p)
    (decoration : JointPaletteDecoration components (actualCoarseChartBound 4 3)) :
    actualSourcePacketRequestCode F boxes margin selected x p j decoration ∈
      actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components := by
  exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, Finset.mem_image.mpr ⟨_,
    mem_jointPalettePotentialRequests F _ reach margin x p (actualSourceRequest_candidate_mem F boxes margin selected x p j) decoration, rfl⟩⟩

theorem actualSourceRequestIndex_card_le
    (hmesh : ∀ tag j, (boxes tag j : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale) :
    Fintype.card (ActualSourceRequestIndex (reach := reach) F boxes margin selected x p) ≤
      2 * (∑ tag, volume (boxes tag) * incomingRunTransferLoadBound 4 A) := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_coe]
  have hc (tag : I) := chosenCompactCoreRequests_card_le F margin (selected tag) (hmesh tag) hreach x p
  have hr (tag : I) := chosenActiveRunRequests_card_le F margin (selected tag) (hmesh tag) hreach x p
  have hcs : (∑ tag, (chosenCompactCoreRequests (reach := reach) F margin (selected tag) x p).card) ≤
      ∑ tag, volume (boxes tag) * incomingRunTransferLoadBound 4 A := Finset.sum_le_sum (fun tag _ => hc tag)
  have hrs : (∑ tag, (chosenActiveRunRequests (reach := reach) F margin (selected tag) x p).card) ≤
      ∑ tag, volume (boxes tag) * incomingRunTransferLoadBound 4 A := Finset.sum_le_sum (fun tag _ => hr tag)
  have hh := add_le_add hcs hrs
  omega

def actualSourceRequestTarget
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : I → Bool)
    (j : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  Sum.elim (fun j => compactCodeTarget F (selected j.1) (negative j.1) x p j.2.val H)
    (fun j => originalRunCodeTarget (selected j.1) hM (negative j.1) x p j.2.val H) j

theorem sum_actualSourceRequestTarget
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : I → Bool) (H : HalfOpenLatticeBox 4) :
    (∑ j : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p,
      actualSourceRequestTarget F boxes margin selected x p hM negative j H) =
      taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p H := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  unfold taggedActualSourceTarget
  apply Finset.sum_congr rfl
  intro tag _
  dsimp only [actualSourceRequestTarget, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_coe_sort (chosenCompactCoreRequests (reach := reach) F margin (selected tag) x p)
    (fun code => compactCodeTarget F (selected tag) (negative tag) x p code H)]
  rw [Finset.sum_coe_sort (chosenActiveRunRequests (reach := reach) F margin (selected tag) x p)
    (fun code => originalRunCodeTarget (selected tag) hM (negative tag) x p code H)]
  rfl

end

end ContinuousRectangleTilings
