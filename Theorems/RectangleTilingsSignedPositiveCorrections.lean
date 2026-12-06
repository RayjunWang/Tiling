import Theorems.RectangleTilingsProtectedPositiveUnion

/-!
# Independent endpoint and sign choices for positive relocation corrections

For a leftward move, the same two literal endpoint intervals occur with
opposite transfer signs.  Endpoint geometry and transfer sign are separate
parameters throughout this module.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

private theorem signedCorrection_nested_cells_subset {d : ℕ} {A B : HalfOpenLatticeBox d}
    (hn : A.IsNestedIn B) : A.cells ⊆ B.cells := by
  intro u hu i
  exact ⟨(hn i).1.trans (hu i).1, (hu i).2.trans_le (hn i).2.2⟩

theorem literalEndpoint_signed_edge_sum {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} (M : ℕ) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 4) (i : Fin 4) (D : ℕ) (hD : 0 < D) (hMd : M ∣ D)
    (hB : ∀ j, B.lower j ≤ B.upper j) (endpoint negative : Bool)
    (hstable : NormalOwnerInvariant F x (compactRelocationHull B i D) i)
    (T : CommonIntervalOwnerRouting F x P (compactRelocationHull B i D) i
      (fun E : CommonIntervalSlot F x (compactRelocationHull B i D) i => E.val))
    (H : HalfOpenLatticeBox 4) :
    let run := compactRelocationRun B i D endpoint
    let Φ := projectedRunChargeMap P i M (fun C hC => hM C hC i) (run.lower i) D hMd
    let V := CommonIntervalSlot F x (compactRelocationHull B i D) i
    (∑ e : V × V, faceOwnerCharge e.2.val e.1.val H (Φ (signedRunTransfer negative (T.weight e.1 e.2)))) =
      signedRunTransfer negative (actualCarrierVector F x P (runGeometryCells run) H) := by
  dsimp only
  let W := compactRelocationHull B i D
  let run := compactRelocationRun B i D endpoint
  let Φ := projectedRunChargeMap P i M (fun C hC => hM C hC i) (run.lower i) D hMd
  let V := CommonIntervalSlot F x W i
  have hn := compactRelocationRun_nested_hull B i D endpoint hB
  by_cases hH : H ∈ actualCarrierSlots F x (runGeometryCells (literalSliceBox W i (W.lower i)))
  · let v : V := ⟨H, hH⟩
    let f (E G : V) := Φ (signedRunTransfer negative (T.weight E G))
    have hTerm (e : V × V) : faceOwnerCharge e.2.val e.1.val H (f e.1 e.2) =
        (if v = e.2 then f e.1 e.2 else 0) - (if v = e.1 then f e.1 e.2 else 0) := by
      have h1 : H = e.1.val ↔ v = e.1 := ⟨fun he => Subtype.ext he, congrArg Subtype.val⟩
      have h2 : H = e.2.val ↔ v = e.2 := ⟨fun he => Subtype.ext he, congrArg Subtype.val⟩
      unfold faceOwnerCharge
      rw [h1, h2]
      split <;> split <;> abel
    change (∑ e : V × V, faceOwnerCharge e.2.val e.1.val H (f e.1 e.2)) = _
    trans (∑ E, f E v) - (∑ E, f v E)
    · calc
        _ = ∑ e : V × V, ((if v = e.2 then f e.1 e.2 else 0) -
            (if v = e.1 then f e.1 e.2 else 0)) := Finset.sum_congr rfl (fun e _ => hTerm e)
        _ = _ := sum_edge_transfer_vector f v
    let T' := T.compactRelocationRun (hB i) endpoint
    have hEnd : run.upper i = run.lower i + (D : ℤ) := by
      rw [(compactRelocationRun_endpoints B i D endpoint).1,
        (compactRelocationRun_endpoints B i D endpoint).2]
    have hBase := T'.lift_balance (hstable.mono (signedCorrection_nested_cells_subset hn)) D hD hEnd
      (fun A hA => (hM A hA i).trans hMd) v
    change (∑ E, Φ (T.weight E v)) - (∑ E, Φ (T.weight v E)) =
      actualCarrierVector F x P (runGeometryCells run) H at hBase
    cases negative
    · exact hBase
    · change (∑ E, Φ (-T.weight E v)) - (∑ E, Φ (-T.weight v E)) =
        -actualCarrierVector F x P (runGeometryCells run) H
      simp only [map_neg, Finset.sum_neg_distrib, ← hBase]
      abel
  · have hRun : H ∉ actualCarrierSlots F x (runGeometryCells run) := by
      intro he
      apply hH
      apply hstable.owner_mem_commonIntervalSlot_of_subset _ _ he
      intro u hu
      exact (mem_runGeometryCells _ _).mpr (signedCorrection_nested_cells_subset hn ((mem_runGeometryCells _ _).mp hu))
    have hzero := actualCarrierVector_eq_zero_outside F x P (runGeometryCells run) hRun
    rw [hzero]
    have hz (e : V × V) :
        faceOwnerCharge e.2.val e.1.val H (Φ (signedRunTransfer negative (T.weight e.1 e.2))) = 0 := by
      have h1 : H ≠ e.1.val := fun he => hH (he.symm ▸ e.1.property)
      have h2 : H ≠ e.2.val := fun he => hH (he.symm ▸ e.2.property)
      simp [faceOwnerCharge, h1, h2]
    change (∑ e : V × V, faceOwnerCharge e.2.val e.1.val H
      (Φ (signedRunTransfer negative (T.weight e.1 e.2)))) = _
    rw [Finset.sum_eq_zero (fun e _ => hz e)]
    simp [signedRunTransfer]

/-- All four endpoint/sign combinations are positively realized on their
literal normal intervals, using one actual common-interval routing. -/
theorem exists_positive_literalEndpointCorrections
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M a N : ℕ) (hMpos : 0 < M)
    (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M) (i : Fin 4) :
    ∃ K : ℕ, ∀ {nearFactor gap : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
      (B : HalfOpenLatticeBox 4) (D : ℕ) (R : ↥P) (clearance guard : ℕ),
      let W := compactRelocationHull B i D
      let V := CommonIntervalSlot F x W i
      (∀ j, B.lower j < B.upper j) →
      (∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j) →
      0 < D → ∀ hMd : M ∣ D,
      (∀ E ∈ actualCarrierSlots F x (runGeometryCells W),
        E.lower i ≤ W.lower i ∧ W.upper i ≤ E.upper i) →
      Fintype.card V ≤ N → 1 ≤ nearFactor * F.scale → a * M ≤ gap →
      2 * clearance + K * positiveFacePacketPitch M a guard ≤ gap →
      ∃ (T : CommonIntervalOwnerRouting F x P W i (fun E : V => E.val))
        (region : Bool → Bool → V × V → Finset (Site 4)),
        (∀ endpoint negative e, FiniteRegionTiling P (region endpoint negative e)) ∧
        (∀ endpoint negative e, T.weight e.1 e.2 = 0 → region endpoint negative e = ∅) ∧
        (∀ endpoint negative e, T.weight e.1 e.2 ≠ 0 →
          let start := (compactRelocationRun B i D endpoint).lower i
          let charge := projectedRunChargeMap P i M (fun C hC => hM C hC i)
            start D hMd (signedRunTransfer negative (T.weight e.1 e.2))
          ∃ packet : LiteralOwnerTransferPacket F x P i start D e.1.val e.2.val charge,
            packet.count ≤ K ∧ region endpoint negative e = packet.region) ∧
        (∀ endpoint negative H,
          (∑ e : V × V, actualCarrierVector F x P (region endpoint negative e) H) =
            signedRunTransfer negative
              (actualCarrierVector F x P (runGeometryCells (compactRelocationRun B i D endpoint)) H)) := by
  let C := actualRunWeightCatalogue P i M N
  let signed := C ∪ C.image Neg.neg
  obtain ⟨K, hPacketBound⟩ := hP.uniform_shifted_run_packet_bound i M a hMpos ha haM hM signed
  refine ⟨K, ?_⟩
  intro nearFactor gap F x B D R clearance guard
  dsimp only
  intro hB hGrid hD hMd hOwner hN hNear hExtent hCap
  let W := compactRelocationHull B i D
  let V := CommonIntervalSlot F x W i
  have hstable := normalOwnerInvariant_of_full_interval F x W i hOwner
  obtain ⟨T, hT⟩ := exists_compactRelocation_commonRouting F x hP M hMpos hM
    B i D R hB hGrid hstable N hN
  have hSigned (c : RectangleChargeRing (deleteAxisPalette P i)) (hc : c ∈ C)
      (negative negate : Bool) : signedRunTransfer negate (signedRunTransfer negative c) ∈ signed := by
    cases negative <;> cases negate
    · exact Finset.mem_union_left _ hc
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
    · simpa only [signedRunTransfer, if_true, neg_neg] using (Finset.mem_union_left (C.image Neg.neg) hc)
  have hExists (endpoint negative : Bool) (e : V × V) (he : T.weight e.1 e.2 ≠ 0) :
      let start := (compactRelocationRun B i D endpoint).lower i
      let charge := projectedRunChargeMap P i M (fun C hC => hM C hC i)
        start D hMd (signedRunTransfer negative (T.weight e.1 e.2))
      ∃ packet : LiteralOwnerTransferPacket F x P i start D e.1.val e.2.val charge,
        packet.count ≤ K := by
    let run := compactRelocationRun B i D endpoint
    let Tr := T.compactRelocationRun (hB i).le endpoint
    have hEnd : run.upper i = run.lower i + (D : ℤ) :=
      (compactRelocationRun_endpoints B i D endpoint).2.trans
        (congrArg (fun z : ℤ => z + (D : ℤ)) (compactRelocationRun_endpoints B i D endpoint).1.symm)
    apply exists_literalRoutedEdgePacket F x Tr e.1 e.2 he M a D K clearance guard hMd hD
      hEnd hM (signedRunTransfer negative (T.weight e.1 e.2)) _ hNear hExtent hCap
    intro axes level negate
    obtain ⟨m, hm, hgen⟩ := hPacketBound axes _ (hSigned _ (hT e.1 e.2) negative negate) level
    exact ⟨m, hm, fun origin gapSize => hgen origin gapSize (run.lower i) D hMd⟩
  let packet (endpoint negative : Bool) (e : V × V) (he : T.weight e.1 e.2 ≠ 0) :=
    (hExists endpoint negative e he).choose
  let region (endpoint negative : Bool) (e : V × V) : Finset (Site 4) :=
    if he : T.weight e.1 e.2 ≠ 0 then (packet endpoint negative e he).region else ∅
  refine ⟨T, region, ?_, ?_, ?_, ?_⟩
  · intro endpoint negative e
    dsimp only [region]
    split
    · rename_i he
      exact (packet endpoint negative e he).tiling
    · exact FiniteRegionTiling.empty P
  · intro endpoint negative e he
    simp [region, he]
  · intro endpoint negative e he
    exact ⟨packet endpoint negative e he, (hExists endpoint negative e he).choose_spec, by simp [region, he]⟩
  · intro endpoint negative H
    let start := (compactRelocationRun B i D endpoint).lower i
    let Φ := projectedRunChargeMap P i M (fun C hC => hM C hC i) start D hMd
    trans ∑ e : V × V, faceOwnerCharge e.2.val e.1.val H
      (Φ (signedRunTransfer negative (T.weight e.1 e.2)))
    · apply Finset.sum_congr rfl
      intro e _
      dsimp only [region]
      split
      · rename_i he
        exact (packet endpoint negative e he).charge H
      · rename_i he
        have hz : T.weight e.1 e.2 = 0 := not_ne_iff.mp he
        simp only [hz, signedRunTransfer, neg_zero, ite_self, map_zero, faceOwnerCharge]
        simp [actualCarrierVector, actualCarrierFragment, finiteRegionCharge]
    · exact literalEndpoint_signed_edge_sum F x M hM B i D hD hMd
        (fun j => (hB j).le) endpoint negative hstable T H

def relocationEndpointSign (forward endpoint : Bool) : Bool :=
  if forward then endpoint else !endpoint

/-- Either direction of a physical compact move has positive literal
correction packets. In the backwards direction only the transfer signs
change; the two normal endpoint intervals stay fixed. -/
theorem exists_positive_signedCompactMoveCorrections
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M a N : ℕ) (hMpos : 0 < M)
    (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M) (i : Fin 4) :
    ∃ K : ℕ, ∀ {nearFactor gap : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
      (B : HalfOpenLatticeBox 4) (D : ℕ) (R : ↥P) (clearance guard : ℕ) (forward : Bool),
      let S : SignedCompactMove 4 := ⟨B, i, D, forward⟩
      let W := compactRelocationHull B i D
      let V := CommonIntervalSlot F x W i
      (∀ j, B.lower j < B.upper j) →
      (∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j) →
      0 < D → ∀ hMd : M ∣ D,
      (∀ E ∈ actualCarrierSlots F x (runGeometryCells W),
        E.lower i ≤ W.lower i ∧ W.upper i ≤ E.upper i) →
      Fintype.card V ≤ N → 1 ≤ nearFactor * F.scale → a * M ≤ gap →
      2 * clearance + K * positiveFacePacketPitch M a guard ≤ gap →
      ∃ (T : CommonIntervalOwnerRouting F x P W i (fun E : V => E.val))
        (region : Bool → V × V → Finset (Site 4)),
        (∀ endpoint e, FiniteRegionTiling P (region endpoint e)) ∧
        (∀ endpoint e, T.weight e.1 e.2 = 0 → region endpoint e = ∅) ∧
        (∀ endpoint e, T.weight e.1 e.2 ≠ 0 →
          let start := (S.endpointRun endpoint).lower i
          let charge := projectedRunChargeMap P i M (fun C hC => hM C hC i)
            start D hMd (signedRunTransfer (relocationEndpointSign forward endpoint) (T.weight e.1 e.2))
          ∃ packet : LiteralOwnerTransferPacket F x P i start D e.1.val e.2.val charge,
            packet.count ≤ K ∧ region endpoint e = packet.region) ∧
        (∀ H, actualCarrierVector F x P (runGeometryCells S.target) H +
          (∑ e : V × V, actualCarrierVector F x P (region false e) H) +
          (∑ e : V × V, actualCarrierVector F x P (region true e) H) =
            actualCarrierVector F x P (runGeometryCells S.source) H) := by
  obtain ⟨K, hK⟩ := exists_positive_literalEndpointCorrections hP M a N hMpos ha haM hM i
  refine ⟨K, ?_⟩
  intro nearFactor gap F x B D R clearance guard forward
  dsimp only
  intro hB hGrid hD hMd hOwner hN hNear hExtent hCap
  obtain ⟨T, region, hTile, hZero, hPacket, hVector⟩ :=
    hK F x B D R clearance guard hB hGrid hD hMd hOwner hN hNear hExtent hCap
  refine ⟨T, fun endpoint => region endpoint (relocationEndpointSign forward endpoint),
    fun endpoint e => hTile endpoint _ e,
    fun endpoint e => hZero endpoint _ e,
    fun endpoint e => hPacket endpoint _ e, ?_⟩
  intro H
  rw [hVector false, hVector true]
  let S : SignedCompactMove 4 := ⟨B, i, D, forward⟩
  have h := S.exact_owner_vector F x P (fun j => (hB j).le) H
  cases forward <;>
    simpa only [S, SignedCompactMove.source, SignedCompactMove.target,
      SignedCompactMove.correction, SignedCompactMove.endpointRun, relocationEndpointSign,
      Bool.false_eq_true, if_false, if_true, Bool.not_false, Bool.not_true,
      signedRunTransfer, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h

theorem ProtectedCoreRelocation.move_distance_dvd {M : ℕ}
    {B stratum : HalfOpenLatticeBox 4} {center : Site 4} {extent pitch clearance padding : ℤ}
    {cuts : Finset (Fin 4)} {slot : ℕ}
    (T : ProtectedCoreRelocation M B stratum center extent pitch clearance padding cuts slot)
    (i : Fin 4) : M ∣ (T.move i).distance := by
  obtain ⟨k, hk⟩ := T.period i
  rw [T.distance i, hk, Int.natAbs_mul]
  simp

theorem SignedCompactMove.source_eq_target_of_distance_zero {d : ℕ}
    (S : SignedCompactMove d) (hzero : S.distance = 0) : S.source = S.target := by
  have hm : S.base.translate (Pi.single S.axis (S.distance : ℤ)) = S.base := by
    apply HalfOpenLatticeBox.ext <;> funext j <;>
      simp [HalfOpenLatticeBox.translate, hzero]
  cases hf : S.forward <;> simp [SignedCompactMove.source, SignedCompactMove.target, hf, hm]

end ContinuousRectangleTilings
