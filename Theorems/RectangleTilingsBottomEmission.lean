import Theorems.RectangleTilingsParticleBoundaryRealization
import Theorems.RectangleTilingsPuncturedBackground
import Theorems.RectangleTilingsStageJoins

/-!
# Literal bottom-port emission

Each bottom hole occupies the prefix of its own footprint prism. The
remaining height on that footprint is reserved as the outgoing tail.
The protected background supports the positive filling between ports.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def bottomPortHoles {ι : Type} (ports : Finset ι) (F : ι → HalfOpenLatticeBox 2)
    (depth : ι → ℕ) (start : ℤ) : Finset (Site 3) :=
  ports.biUnion fun p => tailPrismCells start (depth p) (F p).finsetCells

def bottomPortTails {ι : Type} (ports : Finset ι) (F : ι → HalfOpenLatticeBox 2)
    (depth : ι → ℕ) (start : ℤ) (height : ℕ) : Finset (Site 3) :=
  ports.biUnion fun p =>
    tailPrismCells (start + (depth p : ℤ)) (height - depth p) (F p).finsetCells

/-- Prepared clearance of the original bottom-port footprints in the base. -/
structure BottomPortClearance {ι : Type} (C : ℕ) (B : HalfOpenLatticeBox 2)
    (ports : Finset ι) (F : ι → HalfOpenLatticeBox 2) : Prop where
  baseThick : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i
  nested : ∀ p ∈ ports, (F p).IsNestedIn B
  portThick : ∀ p ∈ ports, ∀ i, (C : ℤ) ≤ (F p).upper i - (F p).lower i
  lowerGap : ∀ p ∈ ports, ∀ i,
    (F p).lower i = B.lower i ∨ (C : ℤ) ≤ (F p).lower i - B.lower i
  upperGap : ∀ p ∈ ports, ∀ i,
    (F p).upper i = B.upper i ∨ (C : ℤ) ≤ B.upper i - (F p).upper i
  separated : ∀ p ∈ ports, ∀ q ∈ ports, p ≠ q → (F p).SeparatedBy (F q) (6 * (C : ℤ))

theorem BottomPortClearance.pairwiseDisjoint {ι : Type} {C : ℕ} {B : HalfOpenLatticeBox 2}
    {ports : Finset ι} {F : ι → HalfOpenLatticeBox 2} (h : BottomPortClearance C B ports F) :
    (ports : Set ι).PairwiseDisjoint (fun p => (F p).finsetCells) := by
  intro p hp q hq hpq
  exact (h.separated p hp q hq hpq).disjoint_finsetCells (by positivity)

theorem bottomPortHoles_pairwiseDisjoint {ι : Type} {ports : Finset ι}
    {F : ι → HalfOpenLatticeBox 2} (depth : ι → ℕ) (start : ℤ)
    (hD : (ports : Set ι).PairwiseDisjoint (fun p => (F p).finsetCells)) :
    (ports : Set ι).PairwiseDisjoint (fun p => tailPrismCells start (depth p) (F p).finsetCells) := by
  intro p hp q hq hpq
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact Finset.disjoint_left.mp (hD hp hq hpq)
    ((mem_tailPrismCells _ _ _ u).mp hu).2.2 ((mem_tailPrismCells _ _ _ u).mp hv).2.2

/-- The bottom holes and outgoing tails partition their full-height
footprint prisms. -/
theorem bottomPort_partition {ι : Type} (ports : Finset ι) (F : ι → HalfOpenLatticeBox 2)
    (depth : ι → ℕ) (start : ℤ) (height : ℕ)
    (hD : (ports : Set ι).PairwiseDisjoint (fun p => (F p).finsetCells))
    (hdepth : ∀ p ∈ ports, depth p ≤ height) :
    Disjoint (bottomPortHoles ports F depth start) (bottomPortTails ports F depth start height) ∧
      bottomPortHoles ports F depth start ∪ bottomPortTails ports F depth start height =
        tailPrismCells start height (ports.biUnion fun p => (F p).finsetCells) := by
  classical
  have hLocal (p : ι) :=
    tailPrismCells_append (F p).finsetCells start (depth p) (height - depth p)
  refine ⟨?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    by_cases he : p = q
    · subst q
      exact Finset.disjoint_left.mp (hLocal p).1 hu hv
    · exact Finset.disjoint_left.mp (hD hp hq he)
        ((mem_tailPrismCells _ _ _ u).mp hu).2.2 ((mem_tailPrismCells _ _ _ u).mp hv).2.2
  · have hFull (p : ι) (hp : p ∈ ports) :
        tailPrismCells start (depth p) (F p).finsetCells ∪
          tailPrismCells (start + (depth p : ℤ)) (height - depth p) (F p).finsetCells =
          tailPrismCells start height (F p).finsetCells := by
      simpa only [Nat.add_sub_of_le (hdepth p hp)] using (hLocal p).2
    ext u
    constructor
    · intro hu
      have hLift (p : ι) (hp : p ∈ ports) (hu : u ∈ tailPrismCells start height (F p).finsetCells) :
          u ∈ tailPrismCells start height (ports.biUnion fun p => (F p).finsetCells) := by
        obtain ⟨hl, hh, hf⟩ := (mem_tailPrismCells _ _ _ u).mp hu
        exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, Finset.mem_biUnion.mpr ⟨p, hp, hf⟩⟩
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
        exact hLift p hp ((hFull p hp) ▸ Finset.mem_union_left _ hu)
      · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
        exact hLift p hp ((hFull p hp) ▸ Finset.mem_union_right _ hu)
    · intro hu
      obtain ⟨hl, hh, hf⟩ := (mem_tailPrismCells _ _ _ u).mp hu
      obtain ⟨p, hp, hf⟩ := Finset.mem_biUnion.mp hf
      have hu' := (mem_tailPrismCells start height (F p).finsetCells u).mpr ⟨hl, hh, hf⟩
      rw [← hFull p hp] at hu'
      rcases Finset.mem_union.mp hu' with hu' | hu'
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp, hu'⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hu'⟩)

/-- A positive filling of the literal complement and the charge of the
physical tails, at any admissible period-divisible stage height. -/
theorem TwoAxisCondition.exists_bottomPortEmission_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, (R 0 : ℕ) ∣ M) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (B : HalfOpenLatticeBox 2) (ports : Finset ι)
      (F : ι → HalfOpenLatticeBox 2) (depth : ι → ℕ) (start : ℤ) (height : ℕ),
      BottomPortClearance C B ports F → (∀ p ∈ ports, depth p ≤ height) → M ∣ height →
        let holes := bottomPortHoles ports F depth start
        let tails := bottomPortTails ports F depth start height
        Disjoint holes tails ∧
          FiniteRegionTiling P (tailPrismCells start height B.finsetCells \ (holes ∪ tails)) ∧
          finiteRegionCharge P tails = -finiteRegionCharge P holes := by
  classical
  obtain ⟨C, hC, hfill⟩ := hP.exists_periodicPuncturedBackground_three M hM
  refine ⟨C, hC, fun B ports F depth start height hG hDepth hHeight => ?_⟩
  let holes := bottomPortHoles ports F depth start
  let tails := bottomPortTails ports F depth start height
  let footprint := ports.biUnion fun p => (F p).finsetCells
  let full := tailPrismCells start height B.finsetCells
  obtain ⟨hD, hUnion⟩ := bottomPort_partition ports F depth start height hG.pairwiseDisjoint hDepth
  have hSub : holes ∪ tails ⊆ full := by
    rw [hUnion]
    intro u hu
    obtain ⟨hl, hh, hf⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    obtain ⟨p, hp, hf⟩ := Finset.mem_biUnion.mp hf
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, (hG.nested p hp).finsetCells_subset hf⟩
  have hComp : full \ (holes ∪ tails) = tailPrismCells start height (B.finsetCells \ footprint) := by
    rw [hUnion]
    ext u
    simp only [full, Finset.mem_sdiff, mem_tailPrismCells]
    constructor
    · rintro ⟨⟨hl, hh, hb⟩, h⟩
      exact ⟨hl, hh, hb, fun hf => h ⟨hl, hh, hf⟩⟩
    · rintro ⟨hl, hh, hb, hf⟩
      exact ⟨⟨hl, hh, hb⟩, fun h => hf h.2.2⟩
  have hExt : FiniteRegionTiling P (full \ (holes ∪ tails)) := by
    rw [hComp]
    exact hfill B ports F hG.baseThick hG.nested hG.portThick hG.lowerGap hG.upperGap hG.separated
      start height hHeight
  have hFull : FiniteRegionTiling P full := by
    simpa [full] using hfill B (∅ : Finset Unit) (fun _ => B) hG.baseThick (by simp) (by simp)
      (by simp) (by simp) (by simp) start height hHeight
  have hReserve : finiteRegionCharge P (holes ∪ tails) = 0 := by
    have h := finiteRegionCharge_sdiff_of_subset P full (holes ∪ tails) hSub
    rw [hExt.charge_eq_zero, hFull.charge_eq_zero, zero_sub] at h
    exact neg_eq_zero.mp h.symm
  rw [finiteRegionCharge_union P holes tails hD] at hReserve
  exact ⟨hD, hExt, eq_neg_of_add_eq_zero_right hReserve⟩

open ParticleBoundaryStages TypedParticle

private theorem macroGridBox_eq_footprint (F : HalfOpenLatticeBox 2) (a : ℕ) (sizes : Box 2)
    (hs : ∀ i, F.upper i - F.lower i = ((a * (sizes i : ℕ) : ℕ) : ℤ)) :
    macroGridBox F.lower a sizes = F := by
  apply HalfOpenLatticeBox.ext
  · rfl
  · funext i
    change F.lower i + ((a * (sizes i : ℕ) : ℕ) : ℤ) = F.upper i
    rw [← hs]
    omega

/-- The literal bottom holes and outgoing tails use the same disjoint
macro squares. Every square carries its original port's literal depth. -/
theorem exists_bottomPortBoundary {ι : Type} (ports : Finset ι) (F : ι → HalfOpenLatticeBox 2)
    (depth : ι → ℕ) (a : ℕ) (ha : 0 < a)
    (hD : (ports : Set ι).PairwiseDisjoint (fun p => (F p).finsetCells))
    (hGrid : ∀ p ∈ ports, ∀ i, ∃ n : ℕ+,
      (F p).upper i - (F p).lower i = ((a * (n : ℕ) : ℕ) : ℤ)) :
    ∃ S : Boundary a,
      S.footprints = ports.biUnion (fun p => (F p).finsetCells) ∧
      (∀ start, S.prefix start = bottomPortHoles ports F depth start) ∧
      (∀ start height, S.tail start height = bottomPortTails ports F depth start height) ∧
      ∀ x ∈ S.anchors, ∃ p ∈ ports,
        (SparseDetours.square a x).finsetCells ⊆ (F p).finsetCells ∧ S.height x = depth p := by
  classical
  induction ports using Finset.induction_on with
  | empty =>
      exact ⟨Boundary.empty a, by simp [Boundary.empty_footprints],
        by simp [Boundary.empty_prefix, bottomPortHoles], by simp [Boundary.empty_tail, bottomPortTails],
        by simp [Boundary.empty]⟩
  | @insert p ports hp ih =>
      have hmem : ∀ q ∈ ports, q ∈ insert p ports := fun q hq => Finset.mem_insert_of_mem hq
      obtain ⟨T, hTF, hTP, hTT, hType⟩ := ih (fun q hq r hr hqr => hD (hmem q hq) (hmem r hr) hqr)
        (fun q hq => hGrid q (hmem q hq))
      choose sizes hSizes using hGrid p (Finset.mem_insert_self p ports)
      let U := Boundary.macro (F p).lower a ha sizes (depth p)
      have hUF : U.footprints = (F p).finsetCells := by
        rw [Boundary.macro_footprints, macroGridBox_eq_footprint (F p) a sizes hSizes]
      have hUT : ∀ x ∈ U.anchors, U.height x = depth p := fun _ _ => rfl
      have hCross : Disjoint U.footprints T.footprints := by
        rw [hUF, hTF]
        apply Finset.disjoint_left.mpr
        intro v hv hw
        obtain ⟨q, hq, hw⟩ := Finset.mem_biUnion.mp hw
        have hpq : p ≠ q := fun h => hp (h.symm ▸ hq)
        exact Finset.disjoint_left.mp (hD (Finset.mem_insert_self p ports) (hmem q hq) hpq) hv hw
      refine ⟨U.append T hCross, ?_, ?_, ?_, ?_⟩
      · rw [Finset.biUnion_insert, ← hUF, ← hTF]
        ext v
        simp only [Boundary.footprints, Boundary.append, Finset.mem_biUnion, Finset.mem_union]
        constructor
        · rintro ⟨x, hx | hx, hv⟩
          · exact Or.inl ⟨x, hx, hv⟩
          · exact Or.inr ⟨x, hx, hv⟩
        · rintro (⟨x, hx, hv⟩ | ⟨x, hx, hv⟩)
          · exact ⟨x, Or.inl hx, hv⟩
          · exact ⟨x, Or.inr hx, hv⟩
      · intro start
        rw [Boundary.prefix_append _ _ ha, U.prefix_constant start _ hUT, hUF, hTP]
        simp only [bottomPortHoles, Finset.biUnion_insert]
      · intro start height
        rw [Boundary.tail_append _ _ ha, U.tail_constant start height _ hUT, hUF, hTT]
        simp only [bottomPortTails, Finset.biUnion_insert]
      · intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · refine ⟨p, Finset.mem_insert_self p ports, fun v hv => ?_, ?_⟩
          · rw [← hUF]
            exact Finset.mem_biUnion.mpr ⟨x, hx, hv⟩
          · simpa only [Boundary.append, if_pos hx] using hUT x hx
        · obtain ⟨q, hq, hSub, he⟩ := hType x hx
          have hnot : x ∉ U.anchors := fun hu =>
            Finset.disjoint_left.mp (U.anchor_disjoint T ha hCross) hu hx
          exact ⟨q, hmem q hq, hSub, by simpa only [Boundary.append, if_neg hnot] using he⟩

theorem bottomPortBoundary_inventory_charge {ι : Type} {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ))
    (ports : Finset ι) (F : ι → HalfOpenLatticeBox 2) (depth : ι → ℕ) (start : ℤ)
    {a : ℕ} (ha : Nat.ModEq (M : ℕ) a 1) (hstart : start ≡ 0 [ZMOD (M : ℕ)])
    (S : Boundary a) (hPrefix : S.prefix start = bottomPortHoles ports F depth start) :
    Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
      finiteRegionCharge P (bottomPortHoles ports F depth start) := by
  rw [← hPrefix, S.prefix_eq_placedPrefixRegion]
  symm
  apply placed_inventory_charge hP M hM a ha start hstart
  intro p hp q hq hpq
  simp only [particlePrefix_eq_tailPrismBox, ← tailPrismCells_box]
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact Finset.disjoint_left.mp (S.disjoint hp hq hpq)
    ((mem_tailPrismCells _ _ _ u).mp hu).2.2 ((mem_tailPrismCells _ _ _ u).mp hv).2.2

/-- A bounded period-divisible stage height leaves the prescribed
vertical clearance above every original port. -/
theorem exists_bottomPortEmissionHeight {ι : Type} (ports : Finset ι) (depth : ι → ℕ)
    (M upper margin : ℕ) (hM : 0 < M) (hDepth : ∀ p ∈ ports, depth p ≤ upper) :
    ∃ height : ℕ, M ∣ height ∧ upper + margin ≤ height ∧ height < upper + margin + M ∧
      ∀ p ∈ ports, depth p + margin ≤ height := by
  let H := roundUpMultiple M ((upper + margin : ℕ) : ℤ)
  obtain ⟨hDiv, hLo, hHi⟩ := roundUpMultiple_spec hM ((upper + margin : ℕ) : ℤ)
  have hNonneg : 0 ≤ H := (Int.natCast_nonneg _).trans hLo
  have hc : ((H.toNat : ℕ) : ℤ) = H := Int.toNat_of_nonneg hNonneg
  have hLo' : upper + margin ≤ H.toNat := by
    apply Int.ofNat_le.mp
    rw [hc]
    exact hLo
  refine ⟨H.toNat, ?_, hLo', ?_, fun p hp => (Nat.add_le_add_right (hDepth p hp) margin).trans hLo'⟩
  · exact Int.natCast_dvd_natCast.mp (hc.symm ▸ hDiv)
  · apply Int.ofNat_lt.mp
    rw [hc, Nat.cast_add]
    exact hHi

/-- Emit the actual outgoing boundary and tile its stage. The inventory
charge is the charge of the original bottom holes. -/
theorem TwoAxisCondition.exists_bottomPortBoundaryStage_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (B : HalfOpenLatticeBox 2) (ports : Finset ι)
      (F : ι → HalfOpenLatticeBox 2) (depth : ι → ℕ) (start : ℤ) (height a : ℕ),
      BottomPortClearance C B ports F →
      (∀ p ∈ ports, ∀ i, ∃ n : ℕ+, (F p).upper i - (F p).lower i = ((a * (n : ℕ) : ℕ) : ℤ)) →
      0 < a → Nat.ModEq (M : ℕ) a 1 → start ≡ 0 [ZMOD (M : ℕ)] →
      (∀ p ∈ ports, depth p ≤ height) → (M : ℕ) ∣ height →
        let holes := bottomPortHoles ports F depth start
        ∃ S : Boundary a, S.Fits B.finsetCells height ∧ S.prefix start = holes ∧
          S.tail start height = bottomPortTails ports F depth start height ∧
          (∀ x ∈ S.anchors, ∃ p ∈ ports,
            (SparseDetours.square a x).finsetCells ⊆ (F p).finsetCells ∧ S.height x = depth p) ∧
          holes ⊆ tailPrismCells start height B.finsetCells ∧
          Disjoint holes (S.tail start height) ∧
          FiniteRegionTiling P (stageRegion B.finsetCells (Boundary.empty a) S holes start height) ∧
          Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
            finiteRegionCharge P holes ∧ finiteRegionCharge P (S.tail start height) = -finiteRegionCharge P holes := by
  obtain ⟨C, hC, hfill⟩ := hP.exists_bottomPortEmission_threshold_three M (fun R hR => hM R hR 0)
  refine ⟨C, hC, fun B ports F depth start height a hG hGrid ha haPhase hStart hDepth hHeight => ?_⟩
  obtain ⟨S, hFoot, hPrefix, hTail, hType⟩ :=
    exists_bottomPortBoundary ports F depth a ha hG.pairwiseDisjoint hGrid
  have hFits : S.Fits B.finsetCells height := by
    apply S.fits_of_footprints
    · rw [hFoot]
      intro v hv
      obtain ⟨p, hp, hpv⟩ := Finset.mem_biUnion.mp hv
      exact (hG.nested p hp).finsetCells_subset hpv
    · intro x hx
      obtain ⟨p, hp, _, he⟩ := hType x hx
      exact he.symm ▸ hDepth p hp
  obtain ⟨hDisj, hTiling, hTailCharge⟩ := hfill B ports F depth start height hG hDepth hHeight
  refine ⟨S, hFits, hPrefix start, hTail start height, hType, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hPrefix]
    exact S.prefix_subset hFits start
  · rwa [hTail]
  · simpa only [stageRegion, Boundary.empty_prefix, Finset.empty_union, hTail] using hTiling
  · exact bottomPortBoundary_inventory_charge hP M hM ports F depth start haPhase hStart S (hPrefix start)
  · rwa [hTail]

end ContinuousRectangleTilings

