import Theorems.RectangleTilingsReceiverGridClosure
import Theorems.RectangleTilingsPacketFrameSeparation
import Theorems.RectangleTilingsMergeReceiverInventories

/-! Several unchanged native packets in a common actual marked receiver. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

/-- Mixed endpoint charts can use several packets in the same marked
cell. Separation is checked on the actual full source/target frames. -/
theorem TwoAxisCondition.exists_positiveMarkedReceiverFamilies_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N packetBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ gap : ℕ, clearance ≤ gap →
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region),
        A.count ≤ N →
      ∀ {κ : Type} [Fintype κ] (R : κ → HalfOpenLatticeBox 3)
        (X : ∀ i, ExteriorReceiver P M a K gap (R i)) (mark : κ → Fin A.count),
      Fintype.card κ ≤ packetBound → (∀ i, Disjoint region (R i).finsetCells) →
      (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, (A.cell (mark i)).lower (X i).axis ≤ (X i).receivingBox.lower (X i).axis ∧
        (X i).receivingBox.upper (X i).axis ≤ (A.cell (mark i)).upper (X i).axis) →
      (∀ i j, j ≠ (X i).axis → (A.cell (mark i)).lower j ≤ (X i).frame.frame.box.lower j ∧
        (X i).frame.frame.box.upper j ≤ (A.cell (mark i)).upper j) →
      (∀ i j, j ≠ (X i).axis → (R i).lower j ≤ (A.cell (mark i)).lower j ∧
        (A.cell (mark i)).upper j ≤ (R i).upper j) →
      (∀ i, if (X i).reflected then (A.cell (mark i)).upper (X i).axis = (R i).lower (X i).axis
        else (A.cell (mark i)).lower (X i).axis = (R i).upper (X i).axis) →
      (∀ i k, i ≠ k → mark i = mark k →
        (X i).frame.frame.box.SeparatedBy (X k).frame.frame.box 0) →
      let outputs := Finset.univ.biUnion fun i => (X i).output
      outputs ⊆ region ∧ (Pairwise fun i k => Disjoint (X i).output (X k).output) ∧
        (finiteRegionCharge P (region \ outputs) = 0 → FiniteRegionTiling P (region \ outputs)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hP.exists_positiveMarkedFaceHoleFamilies_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N packetBound hMinA => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := fill N (packetBound * K) (2 * (a * M))
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro gap hGap region A hN κ _ R X mark hCard
    hOmit hR hNormal hTangent hCover hShared hFramePair outputs
  have ha : 0 < a := hMin.trans_le hMinA
  choose H hLiteral hNest hWidth hHoleClear hSep using fun i =>
    (X i).exists_windowFragments ha A (Int.natCast_pos.mpr hFat) (mark i) (hOmit i) (hR i)
      (hNormal i) (hTangent i) (hCover i) (hShared i) hGap
  have hFrameBounds (i : κ) (p : Fin (X i).packet.count) :=
    (X i).packet.subbox_frame_clearance (X i).frame (H i p)
      (fun j => by have hh := (hWidth i p j).1; have hp := Int.natCast_pos.mpr ha; omega)
      (fun x hx => (Finset.mem_inter.mp ((hLiteral i) ▸
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩)).2)
  have hCross (i k : κ) (hik : i ≠ k) (he : mark i = mark k)
      (p : Fin (X i).packet.count) (q : Fin (X k).packet.count) :
      (H i p).SeparatedBy (H k q) (clearance : ℤ) := by
    obtain ⟨j, hs | hs⟩ := hFramePair i k hik he
    all_goals
      have hi := hFrameBounds i p j
      have hk := hFrameBounds k q j
      have hc : (clearance : ℤ) ≤ gap := Int.ofNat_le.mpr hGap
      have hg : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
    · exact ⟨j, Or.inl (by omega)⟩
    · exact ⟨j, Or.inr (by omega)⟩
  let labels (v : Fin A.count) := (Finset.univ : Finset κ).filter fun i => mark i = v
  have perCell (v : Fin A.count) : ∃ (n : ℕ) (B : Fin n → HalfOpenLatticeBox 3),
      n ≤ packetBound * K ∧
      (Finset.univ.biUnion fun p => (B p).finsetCells) = (labels v).biUnion (fun i => (X i).output) ∧
      (∀ p, (B p).IsNestedIn (A.cell v)) ∧
      (∀ p j, (a : ℤ) ≤ (B p).upper j - (B p).lower j ∧
        (B p).upper j - (B p).lower j ≤ ((2 * (a * M) : ℕ) : ℤ)) ∧
      (∀ p, A.HoleClear clearance v (B p)) ∧
      Pairwise (fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) := by
    have hLabel (i : κ) (hi : i ∈ labels v) : mark i = v := (Finset.mem_filter.mp hi).2
    have hCountLabel : (labels v).card ≤ packetBound := by
      have hh := Finset.card_le_card (Finset.filter_subset (fun i => mark i = v) (Finset.univ : Finset κ))
      exact (by simpa only [Finset.card_univ] using hh : (labels v).card ≤ Fintype.card κ).trans hCard
    obtain ⟨n, B, hn, hLit, hNested, hWidths, hClearance, hSeparate⟩ :=
      A.merge_receiverInventories v (labels v) (fun i => (X i).packet.count) H K a (2 * (a * M)) clearance
        (fun i _ => (X i).packet.count_le)
        (fun i hi => by rw [← hLabel i hi]; exact hNest i)
        (fun i _ p j => ⟨(hWidth i p j).1, by simpa only [Nat.cast_mul] using (hWidth i p j).2⟩)
        (fun i hi => by rw [← hLabel i hi]; exact hHoleClear i)
        (fun i _ => hSep i)
        (fun i hi k hk hik => hCross i k hik ((hLabel i hi).trans (hLabel k hk).symm))
    refine ⟨n, B, hn.trans (Nat.mul_le_mul_right K hCountLabel), ?_, hNested, hWidths, hClearance, hSeparate⟩
    exact hLit.trans (Finset.biUnion_congr rfl (fun i _ => hLiteral i))
  choose n B hn hLit hNested hWidths hClearance hSeparate using perCell
  have hOutSub : outputs ⊆ region := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    rw [← hLiteral i] at hi
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hi
    exact A.cell_subset (mark i) ((hNest i p).finsetCells_subset hp)
  have hOutPair : Pairwise fun i k => Disjoint (X i).output (X k).output := by
    intro i k hik
    by_cases he : mark i = mark k
    · exact ((hFramePair i k hik he).disjoint_finsetCells (by norm_num)).mono
        (X i).output_subset_frame (X k).output_subset_frame
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      rw [← hLiteral i] at hx
      rw [← hLiteral k] at hy
      obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hy
      exact Set.disjoint_left.mp (A.disjoint he)
        (((A.cell (mark i)).mem_finsetCells_iff x).mp ((hNest i p).finsetCells_subset hp))
        (((A.cell (mark k)).mem_finsetCells_iff x).mp ((hNest k q).finsetCells_subset hq))
  refine ⟨hOutSub, hOutPair, ?_⟩
  have hExact : (Finset.univ.biUnion fun v => Finset.univ.biUnion fun p => (B v p).finsetCells) = outputs := by
    ext x
    simp only [hLit, labels, outputs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, i, _, hx⟩ => ⟨i, hx⟩, fun ⟨i, hx⟩ => ⟨mark i, i, rfl, hx⟩⟩
  have hFinish := fill A id n B Function.injective_id hN hn hNested
    (fun v p j => ⟨(Int.ofNat_le.mpr hMinA).trans (hWidths v p j).1, (hWidths v p j).2⟩)
    hClearance hSeparate
  rw [hExact] at hFinish
  exact hFinish

end ContinuousRectangleTilings
