import Theorems.RectangleTilingsBottomEmission
import Theorems.RectangleTilingsHoleEventThree

/-!
# Literal side-port emission

The work carrier is a grid of macro squares. Each square keeps a literal
height at the lower or upper endpoint of the port. This realizes the side
port as a positive stage with an actual outgoing particle boundary.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ParticleBoundaryStages TypedParticle SparseDetours

def sidePortCarrierBoundary (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (F : Finset (Site 2)) (front depth : ℕ) : Boundary a :=
  { Boundary.macro p a ha sizes front with
    height := fun x => if (square a x).finsetCells ⊆ F then front + depth else front }

theorem sidePortCarrierBoundary_footprints (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (F : Finset (Site 2)) (front depth : ℕ) :
    (sidePortCarrierBoundary p a ha sizes F front depth).footprints =
      (macroGridBox p a sizes).finsetCells := Boundary.macro_footprints p a ha sizes front

theorem sidePortCarrierBoundary_aligned (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (lo hi : Fin 2 → ℕ)
    (hlo : ∀ i, lo i ≤ regularBoxWidth (macroGridBox p a sizes) i / a)
    (hhi : ∀ i, hi i ≤ regularBoxWidth (macroGridBox p a sizes) i / a) (front depth : ℕ) :
    let F := (regularBoxEnclosure (macroGridBox p a sizes) a lo hi).finsetCells
    let S := sidePortCarrierBoundary p a ha sizes F front depth
    F ⊆ S.footprints ∧ ∀ x ∈ S.anchors, ∀ v ∈ (square a x).finsetCells,
      v ∈ F → (square a x).finsetCells ⊆ F := by
  dsimp only
  rw [sidePortCarrierBoundary_footprints]
  refine ⟨regularBoxEnclosure_subset _ _ ha (macroGrid_thick p a sizes) lo hi hlo hhi, ?_⟩
  intro x hx v hv hF
  change x ∈ (Finset.univ : Finset (Offset sizes)).map _ at hx
  obtain ⟨o, _, he⟩ := Finset.mem_map.mp hx
  change macroCellAnchor p a o = x at he
  subst x
  change v ∈ (macroCellBox p a o).finsetCells at hv
  change (macroCellBox p a o).finsetCells ⊆ _
  rw [macroCellBox_eq_regularCell p a ha sizes] at hv ⊢
  exact regularBoxCell_meets_enclosure_subset _ _ ha lo hi hlo hhi _
    ⟨v, Finset.mem_inter.mpr ⟨hv, hF⟩⟩

theorem sidePortCarrierBoundary_height_at (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (F : Finset (Site 2)) (front depth : ℕ)
    (hWhole : ∀ x ∈ (sidePortCarrierBoundary p a ha sizes F front depth).anchors,
      ∀ v ∈ (square a x).finsetCells, v ∈ F → (square a x).finsetCells ⊆ F)
    {x v : Site 2} (hx : x ∈ (sidePortCarrierBoundary p a ha sizes F front depth).anchors)
    (hv : v ∈ (square a x).finsetCells) :
    (sidePortCarrierBoundary p a ha sizes F front depth).height x =
      if v ∈ F then front + depth else front := by
  by_cases hf : v ∈ F
  · simp only [sidePortCarrierBoundary, if_pos (hWhole x hx v hv hf), if_pos hf]
  · have hnot : ¬ (square a x).finsetCells ⊆ F := fun h => hf (h hv)
    simp only [sidePortCarrierBoundary, if_neg hnot, if_neg hf]

/-- The exact prefix represents the lower carrier and the port. The
same square cuts give the geometric output tails. -/
theorem sidePortCarrierBoundary_reserves (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (F : Finset (Site 2)) (front depth rear : ℕ) (start : ℤ)
    (hF : F ⊆ (macroGridBox p a sizes).finsetCells)
    (hWhole : ∀ x ∈ (sidePortCarrierBoundary p a ha sizes F front depth).anchors,
      ∀ v ∈ (square a x).finsetCells, v ∈ F → (square a x).finsetCells ⊆ F) :
    let C := (macroGridBox p a sizes).finsetCells
    let S := sidePortCarrierBoundary p a ha sizes F front depth
    S.prefix start =
      tailPrismCells start front C ∪ tailPrismCells (start + (front : ℤ)) depth F ∧
    S.tail start (front + depth + rear) = holeEventTails C F start front depth rear := by
  let C := (macroGridBox p a sizes).finsetCells
  let S := sidePortCarrierBoundary p a ha sizes F front depth
  have hFoot : S.footprints = C := sidePortCarrierBoundary_footprints p a ha sizes F front depth
  have hAt {x v : Site 2} (hx : x ∈ S.anchors) (hv : v ∈ (square a x).finsetCells) :
      S.height x = if v ∈ F then front + depth else front :=
    sidePortCarrierBoundary_height_at p a ha sizes F front depth hWhole hx hv
  have hLookup (v : Site 2) (hv : v ∈ C) : ∃ x ∈ S.anchors, v ∈ (square a x).finsetCells := by
    rw [← hFoot] at hv
    exact Finset.mem_biUnion.mp hv
  have hCell {x v : Site 2} (hx : x ∈ S.anchors) (hv : v ∈ (square a x).finsetCells) : v ∈ C :=
    hFoot ▸ (Finset.mem_biUnion.mpr ⟨x, hx, hv⟩ : v ∈ S.footprints)
  change S.prefix start = _ ∧ S.tail start (front + depth + rear) = _
  constructor
  · ext u
    let v : Site 2 := fun j => u j.succ
    constructor
    · intro hu
      obtain ⟨x, hx, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp hu
      have hh' := hAt hx hv
      by_cases he : u 0 < start + (front : ℤ)
      · exact Finset.mem_union_left _ ((mem_tailPrismCells _ _ _ u).mpr ⟨hl, he, hCell hx hv⟩)
      · by_cases hf : v ∈ F
        · rw [if_pos hf] at hh'
          rw [hh', Nat.cast_add] at hh
          exact Finset.mem_union_right _ ((mem_tailPrismCells _ _ _ u).mpr ⟨by omega, by omega, hf⟩)
        · rw [if_neg hf] at hh'
          rw [hh'] at hh
          contradiction
    · intro hu
      have hAdd (hv : v ∈ C) (hl : start ≤ u 0)
          (hh : u 0 < start + ((if v ∈ F then front + depth else front : ℕ) : ℤ)) :
          u ∈ S.prefix start := by
        obtain ⟨x, hx, hxs⟩ := hLookup v hv
        exact Finset.mem_biUnion.mpr ⟨x, hx,
          (mem_tailPrismCells _ _ _ u).mpr ⟨hl, by simpa only [hAt hx hxs] using hh, hxs⟩⟩
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp hu
        apply hAdd hv hl
        split <;> push_cast <;> omega
      · obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp hu
        apply hAdd (hF hv) (by omega)
        rw [if_pos hv, Nat.cast_add]
        omega
  · ext u
    let v : Site 2 := fun j => u j.succ
    constructor
    · intro hu
      obtain ⟨x, hx, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp hu
      have he := hAt hx hv
      by_cases hf : v ∈ F
      · rw [if_pos hf] at he
        simp only [he, Nat.add_sub_cancel_left] at hl hh
        exact Finset.mem_union_right _ ((mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, hf⟩)
      · rw [if_neg hf] at he
        simp only [he, Nat.add_assoc, Nat.add_sub_cancel_left] at hl hh
        exact Finset.mem_union_left _ ((mem_tailPrismCells _ _ _ u).mpr
          ⟨hl, hh, Finset.mem_sdiff.mpr ⟨hCell hx hv, hf⟩⟩)
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp hu
        obtain ⟨hvC, hvF⟩ := Finset.mem_sdiff.mp hv
        obtain ⟨x, hx, hxs⟩ := hLookup v hvC
        have he : S.height x = front := (hAt hx hxs).trans (if_neg hvF)
        apply Finset.mem_biUnion.mpr
        refine ⟨x, hx, (mem_tailPrismCells _ _ _ u).mpr ⟨?_, ?_, hxs⟩⟩
        · simpa only [he] using hl
        · simpa only [he, Nat.add_assoc, Nat.add_sub_cancel_left] using hh
      · obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp hu
        obtain ⟨x, hx, hxs⟩ := hLookup v (hF hv)
        have he : S.height x = front + depth := (hAt hx hxs).trans (if_pos hv)
        apply Finset.mem_biUnion.mpr
        refine ⟨x, hx, (mem_tailPrismCells _ _ _ u).mpr ⟨?_, ?_, hxs⟩⟩
        · simpa only [he] using hl
        · simpa only [he, Nat.add_sub_cancel_left] using hh

private theorem sidePortBoundary_charge {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) {a : ℕ}
    (ha : Nat.ModEq (M : ℕ) a 1) (start : ℤ) (hstart : start ≡ 0 [ZMOD (M : ℕ)])
    (S : Boundary a) :
    Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
      finiteRegionCharge P (S.prefix start) :=
  bottomPortBoundary_inventory_charge hP M hM S.anchors (square a) S.height start ha hstart S rfl

/-- Absorb one literal side port inside a protected period-divisible
macro carrier. The output keeps the two physical heights of the event. -/
theorem TwoAxisCondition.exists_sidePortCarrierEmission_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2) (lo hi : Fin 2 → ℕ)
      (start : ℤ) (front depth rear : ℕ),
      let B := macroGridBox p a sizes
      let F := (regularBoxEnclosure B a lo hi).finsetCells
      let S := sidePortCarrierBoundary p a ha sizes F front depth
      (∀ i, lo i ≤ regularBoxWidth B i / a) →
      (∀ i, hi i ≤ regularBoxWidth B i / a) →
      (∀ i, (C : ℤ) ≤ B.upper i - B.lower i) →
      (∃ i, ((M : ℕ) : ℤ) ∣ B.upper i - B.lower i) →
      (front = 0 ∨ C ≤ front) → C ≤ front + depth + rear →
      Nat.ModEq (M : ℕ) a 1 → start ≡ 0 [ZMOD (M : ℕ)] →
        let lower := tailPrismCells start front B.finsetCells
        let hole := tailPrismCells (start + (front : ℤ)) depth F
        S.Fits B.finsetCells (front + depth + rear) ∧
          S.prefix start = lower ∪ hole ∧
          S.tail start (front + depth + rear) = holeEventTails B.finsetCells F start front depth rear ∧
          Disjoint lower hole ∧ Disjoint (lower ∪ hole) (S.tail start (front + depth + rear)) ∧
          (lower ∪ hole) ∪ S.tail start (front + depth + rear) =
            tailPrismCells start (front + depth + rear) B.finsetCells ∧
          FiniteRegionTiling P lower ∧
          Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
            finiteRegionCharge P hole ∧
          finiteRegionCharge P (S.tail start (front + depth + rear)) = -finiteRegionCharge P hole := by
  obtain ⟨C, hfill⟩ := hP.exists_holeEvent_threshold_three M hM
  refine ⟨C, fun p a ha sizes lo hi start front depth rear hlo hhi hB hPeriod hFront hH hPhase hStart => ?_⟩
  let B := macroGridBox p a sizes
  let F := (regularBoxEnclosure B a lo hi).finsetCells
  let S := sidePortCarrierBoundary p a ha sizes F front depth
  let lower := tailPrismCells start front B.finsetCells
  let hole := tailPrismCells (start + (front : ℤ)) depth F
  have hFoot := sidePortCarrierBoundary_footprints p a ha sizes F front depth
  obtain ⟨hF, hWhole⟩ := sidePortCarrierBoundary_aligned p a ha sizes lo hi hlo hhi front depth
  have hSub : F ⊆ B.finsetCells := hF.trans (le_of_eq hFoot)
  obtain ⟨hPrefix, hTail⟩ := sidePortCarrierBoundary_reserves p a ha sizes F front depth rear start hSub hWhole
  obtain ⟨hTiling, hPrefixCharge, hTailCharge⟩ := hfill B F hSub hB hPeriod start front depth rear hFront hH
  obtain ⟨hLowerHole, hHT, hC⟩ := holeEvent_partition B.finsetCells F hSub start front depth rear
  have hFits : S.Fits B.finsetCells (front + depth + rear) := by
    apply S.fits_of_footprints (le_of_eq hFoot)
    intro x _
    change (if (square a x).finsetCells ⊆ F then front + depth else front) ≤ front + depth + rear
    split <;> omega
  refine ⟨hFits, hPrefix, hTail, hLowerHole, ?_, ?_, hTiling, ?_, ?_⟩
  · rwa [hTail]
  · rwa [hTail]
  · rw [sidePortBoundary_charge hP M hM hPhase start hStart, hPrefix]
    exact hPrefixCharge
  · rwa [hTail]

private theorem exists_sidePortBoundary_union {ι : Type} {a : ℕ} (ha : 0 < a)
    (ports : Finset ι) (states : ι → Boundary a) (start : ℤ) (H : ℕ)
    (hs : (ports : Set ι).PairwiseDisjoint (fun p => (states p).footprints)) :
    ∃ S : Boundary a,
      S.footprints = ports.biUnion (fun p => (states p).footprints) ∧
      S.prefix start = ports.biUnion (fun p => (states p).prefix start) ∧
      S.tail start H = ports.biUnion (fun p => (states p).tail start H) ∧
      ∀ x ∈ S.anchors, ∃ p ∈ ports, x ∈ (states p).anchors ∧ S.height x = (states p).height x := by
  classical
  induction ports using Finset.induction_on with
  | empty =>
      exact ⟨Boundary.empty a, by simp [Boundary.empty_footprints],
        by simp [Boundary.empty_prefix], by simp [Boundary.empty_tail], by simp [Boundary.empty]⟩
  | @insert p ports hp ih =>
      have hmem : ∀ q ∈ ports, q ∈ insert p ports := fun _ hq => Finset.mem_insert_of_mem hq
      obtain ⟨T, hTF, hTP, hTT, hType⟩ := ih (fun q hq r hr he => hs (hmem q hq) (hmem r hr) he)
      let U := states p
      have hCross : Disjoint U.footprints T.footprints := by
        rw [hTF]
        apply Finset.disjoint_left.mpr
        intro v hv hw
        obtain ⟨q, hq, hw⟩ := Finset.mem_biUnion.mp hw
        have hpq : p ≠ q := fun h => hp (h.symm ▸ hq)
        exact Finset.disjoint_left.mp (hs (Finset.mem_insert_self p ports) (hmem q hq) hpq) hv hw
      refine ⟨U.append T hCross, ?_, ?_, ?_, ?_⟩
      · rw [Finset.biUnion_insert, ← hTF]
        change (U.append T hCross).footprints = U.footprints ∪ T.footprints
        ext v
        simp only [Boundary.footprints, Boundary.append, Finset.mem_biUnion, Finset.mem_union]
        aesop
      · rw [Finset.biUnion_insert, ← hTP]
        exact U.prefix_append T ha hCross start
      · rw [Finset.biUnion_insert, ← hTT]
        exact U.tail_append T ha hCross start H
      · intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact ⟨p, Finset.mem_insert_self p ports, hx, by simp [Boundary.append, hx, U]⟩
        · obtain ⟨q, hq, hxq, ht⟩ := hType x hx
          have hn : x ∉ U.anchors := fun h => Finset.disjoint_left.mp (U.anchor_disjoint T ha hCross) h hx
          exact ⟨q, hmem q hq, hxq, by simpa only [Boundary.append, if_neg hn] using ht⟩

private theorem sidePort_union_partition {α ι : Type} [DecidableEq α]
    (full passive outside : Finset α) (ports : Finset ι)
    (carrier lower hole tail : ι → Finset α)
    (hc : (ports : Set ι).PairwiseDisjoint carrier)
    (hPassive : ∀ p ∈ ports, Disjoint passive (carrier p))
    (hSub : ∀ p ∈ ports, carrier p ⊆ full)
    (hOutside : outside = full \ (passive ∪ ports.biUnion carrier))
    (hLocal : ∀ p ∈ ports, Disjoint (lower p) (hole p) ∧
      Disjoint (lower p ∪ hole p) (tail p) ∧ ((lower p ∪ hole p) ∪ tail p = carrier p)) :
    full \ ((ports.biUnion hole) ∪ (passive ∪ ports.biUnion tail)) =
      outside ∪ ports.biUnion lower := by
  classical
  have hLower (p : ι) (hp : p ∈ ports) : lower p ⊆ carrier p := by
    rw [← (hLocal p hp).2.2]
    exact (Finset.subset_union_left).trans Finset.subset_union_left
  have hHole (p : ι) (hp : p ∈ ports) : hole p ⊆ carrier p := by
    rw [← (hLocal p hp).2.2]
    exact (Finset.subset_union_right).trans Finset.subset_union_left
  have hTail (p : ι) (hp : p ∈ ports) : tail p ⊆ carrier p := by
    rw [← (hLocal p hp).2.2]
    exact Finset.subset_union_right
  ext u
  constructor
  · intro hu
    obtain ⟨hFull, hRes⟩ := Finset.mem_sdiff.mp hu
    have hNPass : u ∉ passive := fun hp => hRes (Finset.mem_union_right _ (Finset.mem_union_left _ hp))
    by_cases hCar : u ∈ ports.biUnion carrier
    · obtain ⟨p, hp, hCar⟩ := Finset.mem_biUnion.mp hCar
      rw [← (hLocal p hp).2.2] at hCar
      rcases Finset.mem_union.mp hCar with hLH | ht
      · rcases Finset.mem_union.mp hLH with hl | hh
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hl⟩)
        · exact (hRes (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp, hh⟩))).elim
      · exact (hRes (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, ht⟩)))).elim
    · apply Finset.mem_union_left
      rw [hOutside]
      exact Finset.mem_sdiff.mpr ⟨hFull, fun h => (Finset.mem_union.mp h).elim hNPass hCar⟩
  · intro hu
    rcases Finset.mem_union.mp hu with hOut | hl
    · rw [hOutside] at hOut
      obtain ⟨hFull, hExclude⟩ := Finset.mem_sdiff.mp hOut
      refine Finset.mem_sdiff.mpr ⟨hFull, ?_⟩
      intro h
      rcases Finset.mem_union.mp h with hh | hpt
      · obtain ⟨p, hp, hh⟩ := Finset.mem_biUnion.mp hh
        exact hExclude (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hHole p hp hh⟩))
      · rcases Finset.mem_union.mp hpt with hp | ht
        · exact hExclude (Finset.mem_union_left _ hp)
        · obtain ⟨p, hp, ht⟩ := Finset.mem_biUnion.mp ht
          exact hExclude (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hTail p hp ht⟩))
    · obtain ⟨p, hp, hl⟩ := Finset.mem_biUnion.mp hl
      have hpc := hLower p hp hl
      have hUnique (q : ι) (hq : q ∈ ports) (hqc : u ∈ carrier q) : p = q := by
        by_contra hne
        exact Finset.disjoint_left.mp (hc hp hq hne) hpc hqc
      refine Finset.mem_sdiff.mpr ⟨hSub p hp hpc, ?_⟩
      intro h
      rcases Finset.mem_union.mp h with hh | hpt
      · obtain ⟨q, hq, hh⟩ := Finset.mem_biUnion.mp hh
        obtain rfl := hUnique q hq (hHole q hq hh)
        exact Finset.disjoint_left.mp (hLocal p hp).1 hl hh
      · rcases Finset.mem_union.mp hpt with hb | ht
        · exact Finset.disjoint_left.mp (hPassive p hp) hb hpc
        · obtain ⟨q, hq, ht⟩ := Finset.mem_biUnion.mp ht
          obtain rfl := hUnique q hq (hTail q hq ht)
          exact Finset.disjoint_left.mp (hLocal p hp).2.1 (Finset.mem_union_left _ hl) ht

/-- Choose a bounded period-divisible stage height, with the requested
clearance above every hole in a common-front schedule. -/
theorem exists_sidePortEmissionHeight {ι : Type} (ports : Finset ι) (depth : ι → ℕ)
    (M cutoff front upper margin : ℕ) (hM : 0 < M) (hDepth : ∀ p ∈ ports, depth p ≤ upper) :
    ∃ H : ℕ, M ∣ H ∧ cutoff ≤ H ∧ H < max cutoff (front + upper) + margin + M ∧
      ∀ p ∈ ports, front + depth p + margin ≤ H := by
  obtain ⟨H, hDiv, hLo, hHi, hEach⟩ := exists_bottomPortEmissionHeight ports (fun p => front + depth p)
    M (max cutoff (front + upper)) margin hM
    (fun p hp => (Nat.add_le_add_left (hDepth p hp) front).trans (le_max_right _ _))
  exact ⟨H, hDiv, (le_max_left _ _).trans ((Nat.le_add_right _ _).trans hLo), hHi, hEach⟩

set_option maxHeartbeats 1000000 in
/-- Absorb simultaneously scheduled literal side ports with disjoint
protected carriers. Passive columns retain their anchors and heights. -/
theorem TwoAxisCondition.exists_sidePortBoundaryStage_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (B : HalfOpenLatticeBox 2) (ports : Finset ι)
      (origin : ι → Site 2) (sizes : ι → Box 2) (lo hi : ι → Fin 2 → ℕ)
      (depth : ι → ℕ) (a : ℕ) (_ha : 0 < a) (passive : Boundary a)
      (start : ℤ) (front H : ℕ),
      let car := fun p => macroGridBox (origin p) a (sizes p)
      let F := fun p => (regularBoxEnclosure (car p) a (lo p) (hi p)).finsetCells
      let hole := fun p => tailPrismCells (start + (front : ℤ)) (depth p) (F p)
      BottomPortClearance C B (ports.disjSum passive.anchors) (Sum.elim car (square a)) →
      (∀ p ∈ ports, ∀ i, lo p i ≤ regularBoxWidth (car p) i / a) →
      (∀ p ∈ ports, ∀ i, hi p i ≤ regularBoxWidth (car p) i / a) →
      (∀ p ∈ ports, ∃ i, ((M : ℕ) : ℤ) ∣ (car p).upper i - (car p).lower i) →
      (∀ p ∈ ports, front + depth p ≤ H) →
      (front = 0 ∨ C ≤ front) → C ≤ H → (M : ℕ) ∣ H →
      passive.Fits B.finsetCells H →
      Nat.ModEq (M : ℕ) a 1 → start ≡ 0 [ZMOD (M : ℕ)] →
      ∃ (active : Boundary a) (hCross : Disjoint passive.footprints active.footprints),
        let holes := ports.biUnion hole
        let output := passive.append active hCross
        active.footprints = ports.biUnion (fun p => (car p).finsetCells) ∧
        (∀ x ∈ active.anchors, ∃ p ∈ ports,
          (square a x).finsetCells ⊆ (car p).finsetCells ∧
          active.height x = if (square a x).finsetCells ⊆ F p then front + depth p else front) ∧
        (∀ x ∈ passive.anchors, x ∈ output.anchors ∧ output.height x = passive.height x) ∧
        output.Fits B.finsetCells H ∧
        holes ⊆ tailPrismCells start H B.finsetCells ∧
        Disjoint (passive.prefix start) (output.tail start H) ∧
        FiniteRegionTiling P (stageRegion B.finsetCells passive output holes start H) ∧
        finiteRegionCharge P (active.prefix start) = finiteRegionCharge P holes ∧
        Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (output.inventory M)) =
          Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (passive.inventory M)) +
            finiteRegionCharge P holes := by
  classical
  obtain ⟨E, hE, hExt⟩ := hP.exists_periodicPuncturedBackground_three M (fun R hR => hM R hR 0)
  obtain ⟨L, hLoc⟩ := hP.exists_sidePortCarrierEmission_threshold_three M hM
  let C := max E L
  have hEL : E ≤ C := le_max_left _ _
  have hLL : L ≤ C := le_max_right _ _
  refine ⟨C, hE.trans_le hEL, ?_⟩
  intro ι B ports origin sizes lo hi depth a ha passive start front H
  dsimp only
  intro hG hlo hhi hPeriod hDepth hFront hHeight hDiv hPass hPhase hStart
  let car (p : ι) := macroGridBox (origin p) a (sizes p)
  let F (p : ι) := (regularBoxEnclosure (car p) a (lo p) (hi p)).finsetCells
  let packet (p : ι) := sidePortCarrierBoundary (origin p) a ha (sizes p) (F p) front (depth p)
  let c3 (p : ι) := tailPrismCells start H (car p).finsetCells
  let lower (p : ι) := tailPrismCells start front (car p).finsetCells
  let hole (p : ι) := tailPrismCells (start + (front : ℤ)) (depth p) (F p)
  let tail (p : ι) := (packet p).tail start H
  let full := tailPrismCells start H B.finsetCells
  let parked := tailPrismCells start H passive.footprints
  let outside := tailPrismCells start H
    (B.finsetCells \ (ports.biUnion (fun p => (car p).finsetCells) ∪ passive.footprints))
  have htagL {p : ι} (hp : p ∈ ports) : Sum.inl p ∈ ports.disjSum passive.anchors :=
    Finset.inl_mem_disjSum.mpr hp
  have htagR {x : Site 2} (hx : x ∈ passive.anchors) : Sum.inr x ∈ ports.disjSum passive.anchors :=
    Finset.inr_mem_disjSum.mpr hx
  let boxes : ι ⊕ Site 2 → HalfOpenLatticeBox 2 := Sum.elim car (square a)
  have tagDisjoint (p q : ι ⊕ Site 2) (hp : p ∈ ports.disjSum passive.anchors)
      (hq : q ∈ ports.disjSum passive.anchors) (hne : p ≠ q) :
      Disjoint (boxes p).finsetCells (boxes q).finsetCells :=
    (hG.separated p hp q hq hne).disjoint_finsetCells (by positivity)
  have hNest (p : ι) (hp : p ∈ ports) : (car p).IsNestedIn B := hG.nested _ (htagL hp)
  have hCW (p : ι) : (packet p).footprints = (car p).finsetCells :=
    sidePortCarrierBoundary_footprints _ a ha _ _ _ _
  have hDisj : (ports : Set _).PairwiseDisjoint (fun p => (car p).finsetCells) := by
    intro p hp q hq hpq
    exact tagDisjoint (Sum.inl p) (Sum.inl q) (htagL hp) (htagL hq) (fun h => hpq (Sum.inl.inj h))
  have hPassCar (p : _) (hp : p ∈ ports) : Disjoint passive.footprints (car p).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨x, hx, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.disjoint_left.mp
      (tagDisjoint (Sum.inr x) (Sum.inl p) (htagR hx) (htagL hp) (by simp)) hu hv
  have hSpec (p : _) (hp : p ∈ ports) :
      (packet p).Fits (car p).finsetCells H ∧ (packet p).prefix start = lower p ∪ hole p ∧
      Disjoint (lower p) (hole p) ∧ Disjoint (lower p ∪ hole p) (tail p) ∧
      (lower p ∪ hole p) ∪ tail p = c3 p ∧ FiniteRegionTiling P (lower p) := by
    have he : front + depth p + (H - (front + depth p)) = H := Nat.add_sub_of_le (hDepth p hp)
    have hfat (i : Fin 2) : (L : ℤ) ≤ (car p).upper i - (car p).lower i :=
      (Int.ofNat_le.mpr hLL).trans (hG.portThick _ (htagL hp) i)
    obtain ⟨hFit, hPre, _, hLH, hLT, hCover, hPos, _, _⟩ :=
      hLoc (origin p) a ha (sizes p) (lo p) (hi p) start front (depth p) (H - (front + depth p))
        (hlo p hp) (hhi p hp) hfat (hPeriod p hp) (hFront.imp_right (hLL.trans ·))
        (by rw [he]; exact hLL.trans hHeight) hPhase hStart
    rw [he] at hFit hLT hCover
    exact ⟨hFit, hPre, hLH, hLT, hCover, hPos⟩
  obtain ⟨active, hFoot, hPrefix, hTails, hAt⟩ :=
    exists_sidePortBoundary_union ha ports packet start H (by simpa only [hCW] using hDisj)
  have hFoot' : active.footprints = ports.biUnion (fun p => (car p).finsetCells) := by
    simpa only [hCW] using hFoot
  have hCross : Disjoint passive.footprints active.footprints := by
    rw [hFoot']
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (hPassCar p hp) hu hv
  let output := passive.append active hCross
  have hAct : active.Fits B.finsetCells H := by
    intro x hx
    obtain ⟨p, hp, hx', hxH⟩ := hAt x hx
    obtain ⟨hh, hC⟩ := (hSpec p hp).1 x hx'
    exact ⟨hxH ▸ hh, hC.trans (hNest p hp).finsetCells_subset⟩
  have hOut := Boundary.fits_append ha hCross hPass hAct
  have hFullSub (p : _) (hp : p ∈ ports) : c3 p ⊆ full := by
    intro u hu
    obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, (hNest p hp).finsetCells_subset hv⟩
  have hCar3 : (ports : Set _).PairwiseDisjoint c3 := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hDisj hp hq hpq)
      ((mem_tailPrismCells _ _ _ u).mp hu).2.2 ((mem_tailPrismCells _ _ _ u).mp hv).2.2
  have hPass3 (p : _) (hp : p ∈ ports) : Disjoint parked (c3 p) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hPassCar p hp)
      ((mem_tailPrismCells _ _ _ u).mp hu).2.2 ((mem_tailPrismCells _ _ _ u).mp hv).2.2
  have hLowerSub (p : _) (hp : p ∈ ports) : lower p ⊆ c3 p := by
    rw [← (hSpec p hp).2.2.2.2.1]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hHoleSub (p : _) (hp : p ∈ ports) : hole p ⊆ c3 p := by
    rw [← (hSpec p hp).2.2.2.2.1]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have hOutside : outside = full \ (parked ∪ ports.biUnion c3) := by
    ext u
    simp only [outside, full, parked, c3, Finset.mem_sdiff, Finset.mem_union, mem_tailPrismCells,
      Finset.mem_biUnion]
    aesop
  have hBackground : FiniteRegionTiling P outside := by
    let tagged := ports.disjSum passive.anchors
    have he : tagged.biUnion (fun x => (boxes x).finsetCells) =
        ports.biUnion (fun p => (car p).finsetCells) ∪ passive.footprints := by
      ext u
      constructor
      · intro hu
        obtain ⟨p | x, hmem, hcell⟩ := Finset.mem_biUnion.mp hu
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.inl_mem_disjSum.mp hmem, hcell⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.inr_mem_disjSum.mp hmem, hcell⟩)
      · intro hu
        rcases Finset.mem_union.mp hu with hu | hu
        · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
          exact Finset.mem_biUnion.mpr ⟨Sum.inl p, htagL hp, hu⟩
        · obtain ⟨x, hx, hu⟩ := Finset.mem_biUnion.mp hu
          exact Finset.mem_biUnion.mpr ⟨Sum.inr x, htagR hx, hu⟩
    have hCast : (E : ℤ) ≤ C := Int.ofNat_le.mpr hEL
    have h := hExt B tagged boxes (fun i => hCast.trans (hG.baseThick i)) hG.nested
      (fun t ht i => hCast.trans (hG.portThick t ht i))
      (fun t ht i => (hG.lowerGap t ht i).imp_right (hCast.trans ·))
      (fun t ht i => (hG.upperGap t ht i).imp_right (hCast.trans ·))
      (fun t ht s hs hne => by
        have hSep : (boxes t).SeparatedBy (boxes s) (6 * (C : ℤ)) := hG.separated t ht s hs hne
        obtain ⟨i, h | h⟩ := hSep
        exacts [⟨i, Or.inl (by omega)⟩, ⟨i, Or.inr (by omega)⟩])
      start H hDiv
    rw [he] at h
    exact h
  have hLow : FiniteRegionTiling P (ports.biUnion lower) := by
    apply FiniteRegionTiling.biUnion
    · intro p hp q hq hpq
      exact (hCar3 hp hq hpq).mono (hLowerSub p hp) (hLowerSub q hq)
    · exact fun p hp => (hSpec p hp).2.2.2.2.2
  have hOutsideLow : Disjoint outside (ports.biUnion lower) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    rw [hOutside] at hu
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨p, hp, hLowerSub p hp hv⟩))
  have hPositive : FiniteRegionTiling P (stageRegion B.finsetCells passive output (ports.biUnion hole) start H) := by
    have hRes := sidePort_union_partition full parked outside ports c3 lower hole tail hCar3 hPass3
      hFullSub hOutside (fun p hp => ⟨(hSpec p hp).2.2.1, (hSpec p hp).2.2.2.1, (hSpec p hp).2.2.2.2.1⟩)
    unfold stageRegion output
    rw [passive.tail_append active ha hCross,
      ← Finset.union_assoc (passive.prefix start) (passive.tail start H) (active.tail start H),
      passive.reserves_of_stationary start H (fun x hx => (hPass x hx).1), hTails]
    change FiniteRegionTiling P (full \ (ports.biUnion hole ∪ (parked ∪ ports.biUnion tail)))
    rw [hRes]
    exact hBackground.union hLow hOutsideLow
  have hCharge : finiteRegionCharge P (active.prefix start) = finiteRegionCharge P (ports.biUnion hole) := by
    rw [hPrefix]
    have hSub (p : _) (hp : p ∈ ports) : (packet p).prefix start ⊆ c3 p := by
      rw [(hSpec p hp).2.1, ← (hSpec p hp).2.2.2.2.1]
      exact Finset.subset_union_left
    have hPair : (ports : Set _).PairwiseDisjoint (fun p => (packet p).prefix start) :=
      fun p hp q hq hpq => (hCar3 hp hq hpq).mono (hSub p hp) (hSub q hq)
    have hPair' : (ports : Set _).PairwiseDisjoint hole :=
      fun p hp q hq hpq => (hCar3 hp hq hpq).mono (hHoleSub p hp) (hHoleSub q hq)
    have sumLocal : finiteRegionCharge P (ports.biUnion (fun p => (packet p).prefix start)) =
        ∑ p ∈ ports, finiteRegionCharge P ((packet p).prefix start) := by
      unfold finiteRegionCharge
      exact Finset.sum_biUnion hPair
    have sumHole : finiteRegionCharge P (ports.biUnion hole) =
        ∑ p ∈ ports, finiteRegionCharge P (hole p) := by
      unfold finiteRegionCharge
      exact Finset.sum_biUnion hPair'
    rw [sumLocal, sumHole]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨_, hPre, hLH, _, _, hTile⟩ := hSpec p hp
    rw [hPre, finiteRegionCharge_union P _ _ hLH, hTile.charge_eq_zero, zero_add]
  refine ⟨active, hCross, hFoot', ?_, ?_, hOut, ?_, ?_, hPositive, hCharge, ?_⟩
  · intro x hx
    obtain ⟨p, hp, hx', he⟩ := hAt x hx
    exact ⟨p, hp, ((hSpec p hp).1 x hx').2, he⟩
  · intro x hx
    exact ⟨Finset.mem_union_left _ hx, by simp [Boundary.append, hx]⟩
  · intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact hFullSub p hp (hHoleSub p hp hu)
  · rw [show output.tail start H = passive.tail start H ∪ active.tail start H from
      passive.tail_append active ha hCross start H]
    apply Finset.disjoint_union_right.mpr
    refine ⟨passive.prefix_tail_disjoint start H, Finset.disjoint_left.mpr ?_⟩
    intro u hu hv
    obtain ⟨x, hx, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨y, hy, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp hCross
      (Finset.mem_biUnion.mpr ⟨x, hx, ((mem_tailPrismCells _ _ _ u).mp hu).2.2⟩)
      (Finset.mem_biUnion.mpr ⟨y, hy, ((mem_tailPrismCells _ _ _ u).mp hv).2.2⟩)
  · change Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (output.inventory M)) = _
    rw [show output.inventory M = passive.inventory M + active.inventory M from
      passive.append_inventory active ha M hCross]
    rw [map_add, map_add, sidePortBoundary_charge hP M hM hPhase start hStart active, hCharge]

end ContinuousRectangleTilings


