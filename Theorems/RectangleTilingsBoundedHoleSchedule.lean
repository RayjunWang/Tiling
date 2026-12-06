import Theorems.RectangleTilingsSidePortSchedule
import Theorems.RectangleTilingsTerminalCapThree
import Theorems.RectangleTilingsVerticalStageTranslation

/-!
# Exact physical classification of bounded three-dimensional holes

The classification uses the original integer endpoints.  No hole is enlarged,
moved, or replaced by a congruent port.  The interior class means interior in
the first (time) coordinate; it need not meet a transverse face.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings
namespace BoundedHoleSchedule

variable {ι : Type}

def depth (Q : HalfOpenLatticeBox 3) : ℕ := (Q.upper 0 - Q.lower 0).toNat

def footprint (Q : HalfOpenLatticeBox 3) : HalfOpenLatticeBox 2 := tailLatticeBox Q

def bottomPorts (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3) (start : ℤ) : Finset ι :=
  ports.filter (fun p => (Q p).lower 0 = start)

def topPorts (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3) (finish : ℤ) : Finset ι :=
  ports.filter (fun p => (Q p).upper 0 = finish)

def interiorPorts (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3)
    (start finish : ℤ) : Finset ι :=
  ports.filter (fun p => (Q p).lower 0 ≠ start ∧ (Q p).upper 0 ≠ finish)

@[simp] theorem mem_bottomPorts {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}
    {start : ℤ} {p : ι} :
    p ∈ bottomPorts ports Q start ↔ p ∈ ports ∧ (Q p).lower 0 = start := by
  simp [bottomPorts]

@[simp] theorem mem_topPorts {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}
    {finish : ℤ} {p : ι} :
    p ∈ topPorts ports Q finish ↔ p ∈ ports ∧ (Q p).upper 0 = finish := by
  simp [topPorts]

@[simp] theorem mem_interiorPorts {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}
    {start finish : ℤ} {p : ι} :
    p ∈ interiorPorts ports Q start finish ↔
      p ∈ ports ∧ (Q p).lower 0 ≠ start ∧ (Q p).upper 0 ≠ finish := by
  simp [interiorPorts]

theorem depth_cast (Q : HalfOpenLatticeBox 3) (hQ : Q.lower 0 ≤ Q.upper 0) :
    (depth Q : ℤ) = Q.upper 0 - Q.lower 0 :=
  Int.toNat_of_nonneg (sub_nonneg.mpr hQ)

theorem prism_eq (Q : HalfOpenLatticeBox 3) (hQ : Q.lower 0 ≤ Q.upper 0) :
    tailPrismBox (Q.lower 0) (depth Q) (footprint Q) = Q := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [tailPrismBox, footprint, tailLatticeBox, depth_cast Q hQ]

theorem prismCells_eq (Q : HalfOpenLatticeBox 3) (hQ : Q.lower 0 ≤ Q.upper 0) :
    tailPrismCells (Q.lower 0) (depth Q) (footprint Q).finsetCells = Q.finsetCells := by
  rw [tailPrismCells_box, prism_eq Q hQ]

theorem port_partition [DecidableEq ι] (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3)
    (start finish : ℤ) :
    bottomPorts ports Q start ∪ interiorPorts ports Q start finish ∪ topPorts ports Q finish = ports := by
  classical
  ext p
  simp only [Finset.mem_union, mem_bottomPorts, mem_interiorPorts, mem_topPorts]
  tauto

theorem no_through_hole {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}
    {start : ℤ} {height bound : ℕ} (hbound : bound < height)
    (hsmall : ∀ p ∈ ports, (Q p).upper 0 - (Q p).lower 0 ≤ (bound : ℤ))
    {p : ι} (hp : p ∈ ports) :
    ¬((Q p).lower 0 = start ∧ (Q p).upper 0 = start + (height : ℤ)) := by
  obtain h := hsmall p hp
  omega

theorem port_disjoint {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}
    {start : ℤ} {height bound : ℕ} (hbound : bound < height)
    (hsmall : ∀ p ∈ ports, (Q p).upper 0 - (Q p).lower 0 ≤ (bound : ℤ)) :
    Disjoint (bottomPorts ports Q start) (interiorPorts ports Q start (start + height)) ∧
      Disjoint (bottomPorts ports Q start) (topPorts ports Q (start + height)) ∧
      Disjoint (interiorPorts ports Q start (start + height)) (topPorts ports Q (start + height)) := by
  classical
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
  · intro p hb hi
    exact (mem_interiorPorts.mp hi).2.1 (mem_bottomPorts.mp hb).2
  · intro p hb ht
    exact no_through_hole hbound hsmall (mem_bottomPorts.mp hb).1
      ⟨(mem_bottomPorts.mp hb).2, (mem_topPorts.mp ht).2⟩
  · intro p hi ht
    exact (mem_interiorPorts.mp hi).2.2 (mem_topPorts.mp ht).2

theorem port_card_sum {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}
    {start : ℤ} {height bound : ℕ} (hbound : bound < height)
    (hsmall : ∀ p ∈ ports, (Q p).upper 0 - (Q p).lower 0 ≤ (bound : ℤ)) :
    (bottomPorts ports Q start).card + (interiorPorts ports Q start (start + height)).card +
      (topPorts ports Q (start + height)).card = ports.card := by
  classical
  obtain ⟨hbi, hbt, hit⟩ := port_disjoint hbound hsmall
  have hu : Disjoint (bottomPorts ports Q start ∪ interiorPorts ports Q start (start + height))
      (topPorts ports Q (start + height)) := Finset.disjoint_union_left.mpr ⟨hbt, hit⟩
  rw [← Finset.card_union_of_disjoint hbi, ← Finset.card_union_of_disjoint hu, port_partition]

theorem port_card_le (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3) (start finish : ℤ) :
    (bottomPorts ports Q start).card ≤ ports.card ∧
      (interiorPorts ports Q start finish).card ≤ ports.card ∧
      (topPorts ports Q finish).card ≤ ports.card :=
  ⟨Finset.card_le_card (Finset.filter_subset _ _),
    Finset.card_le_card (Finset.filter_subset _ _), Finset.card_le_card (Finset.filter_subset _ _)⟩

theorem physical_union_eq {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}
    (start : ℤ) (height : ℕ) (hNested : ∀ p ∈ ports,
      start ≤ (Q p).lower 0 ∧ (Q p).lower 0 ≤ (Q p).upper 0 ∧
        (Q p).upper 0 ≤ start + (height : ℤ)) :
    bottomPortHoles (bottomPorts ports Q start) (fun p => footprint (Q p))
        (fun p => depth (Q p)) start ∪
      absoluteSidePortHoles (interiorPorts ports Q start (start + height))
        (fun p => footprint (Q p)) (fun p => (Q p).lower 0) (fun p => depth (Q p)) ∪
      terminalTopHoles start height (topPorts ports Q (start + height))
        (fun p => (footprint (Q p)).finsetCells) (fun p => depth (Q p)) =
      ports.biUnion (fun p => (Q p).finsetCells) := by
  classical
  have hBottom (p : ι) (hp : p ∈ bottomPorts ports Q start) :
      tailPrismCells start (depth (Q p)) (footprint (Q p)).finsetCells = (Q p).finsetCells := by
    obtain ⟨hm, he⟩ := mem_bottomPorts.mp hp
    rw [← he]
    exact prismCells_eq _ (hNested p hm).2.1
  have hTop (p : ι) (hp : p ∈ topPorts ports Q (start + height)) :
      terminalTopHole start height (depth (Q p)) (footprint (Q p)).finsetCells =
        (Q p).finsetCells := by
    obtain ⟨hm, he⟩ := mem_topPorts.mp hp
    have hn := hNested p hm
    have hd := depth_cast (Q p) hn.2.1
    have hdh : depth (Q p) ≤ height := by omega
    have hs : start + ((height - depth (Q p) : ℕ) : ℤ) = (Q p).lower 0 := by omega
    rw [terminalTopHole, hs]
    exact prismCells_eq _ hn.2.1
  conv_rhs => rw [← port_partition ports Q start (start + height)]
  ext u
  simp only [bottomPortHoles, absoluteSidePortHoles, terminalTopHoles,
    Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ((⟨p, hp, hu⟩ | ⟨p, hp, hu⟩) | ⟨p, hp, hu⟩)
    · exact ⟨p, Or.inl (Or.inl hp), (hBottom p hp) ▸ hu⟩
    · exact ⟨p, Or.inl (Or.inr hp),
        (prismCells_eq _ (hNested p (mem_interiorPorts.mp hp).1).2.1) ▸ hu⟩
    · exact ⟨p, Or.inr hp, (hTop p hp) ▸ hu⟩
  · rintro ⟨p, ((hp | hp) | hp), hu⟩
    · exact Or.inl (Or.inl ⟨p, hp, (hBottom p hp).symm ▸ hu⟩)
    · exact Or.inl (Or.inr ⟨p, hp,
        (prismCells_eq _ (hNested p (mem_interiorPorts.mp hp).1).2.1).symm ▸ hu⟩)
    · exact Or.inr ⟨p, hp, (hTop p hp).symm ▸ hu⟩

/-- Original geometric hypotheses, including contact with any ambient
face.  Every bound applies to the literal boxes, before classification. -/
structure Geometry (C bound margin : ℕ) (gap : ℤ) (start : ℤ) (height : ℕ)
    (base : HalfOpenLatticeBox 2) (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3) : Prop where
  nested : ∀ p ∈ ports, (Q p).IsNestedIn (tailPrismBox start height base)
  thick : ∀ p ∈ ports, ∀ j, (C : ℤ) ≤ (Q p).upper j - (Q p).lower j
  bounded : ∀ p ∈ ports, ∀ j, (Q p).upper j - (Q p).lower j ≤ (bound : ℤ)
  lowerGap : ∀ p ∈ ports, ∀ j,
    (Q p).lower j = (tailPrismBox start height base).lower j ∨
      (margin : ℤ) ≤ (Q p).lower j - (tailPrismBox start height base).lower j
  upperGap : ∀ p ∈ ports, ∀ j,
    (Q p).upper j = (tailPrismBox start height base).upper j ∨
      (margin : ℤ) ≤ (tailPrismBox start height base).upper j - (Q p).upper j
  separated : ∀ p ∈ ports, ∀ q ∈ ports, p ≠ q → (Q p).SeparatedBy (Q q) gap

namespace Geometry

variable {C bound margin : ℕ} {gap start : ℤ} {height : ℕ} {base : HalfOpenLatticeBox 2}
    {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}

theorem normal_nested (h : Geometry C bound margin gap start height base ports Q) (p : ι) (hp : p ∈ ports) :
    start ≤ (Q p).lower 0 ∧ (Q p).lower 0 ≤ (Q p).upper 0 ∧
      (Q p).upper 0 ≤ start + (height : ℤ) := by
  simpa only [tailPrismBox, Fin.cons_zero] using h.nested p hp 0

theorem depth_le (h : Geometry C bound margin gap start height base ports Q) (p : ι) (hp : p ∈ ports) :
    depth (Q p) ≤ bound := by
  have hd := depth_cast (Q p) (h.normal_nested p hp).2.1
  have hb := h.bounded p hp 0
  omega

theorem depth_le_height (h : Geometry C bound margin gap start height base ports Q) (p : ι) (hp : p ∈ ports) :
    depth (Q p) ≤ height := by
  have hd := depth_cast (Q p) (h.normal_nested p hp).2.1
  have hn := h.normal_nested p hp
  omega

theorem depth_pos (h : Geometry C bound margin gap start height base ports Q) (hC : 0 < C)
    (p : ι) (hp : p ∈ ports) : 0 < depth (Q p) := by
  have hd := depth_cast (Q p) (h.normal_nested p hp).2.1
  have ht := h.thick p hp 0
  omega

theorem footprint_nested (h : Geometry C bound margin gap start height base ports Q)
    (p : ι) (hp : p ∈ ports) : (footprint (Q p)).IsNestedIn base := by
  intro j
  simpa only [footprint, tailLatticeBox, tailPrismBox, Fin.cons_succ] using h.nested p hp j.succ

theorem footprint_thick (h : Geometry C bound margin gap start height base ports Q)
    (p : ι) (hp : p ∈ ports) (j : Fin 2) :
    (C : ℤ) ≤ (footprint (Q p)).upper j - (footprint (Q p)).lower j :=
  h.thick p hp j.succ

theorem footprint_bounded (h : Geometry C bound margin gap start height base ports Q)
    (p : ι) (hp : p ∈ ports) (j : Fin 2) :
    (footprint (Q p)).upper j - (footprint (Q p)).lower j ≤ (bound : ℤ) :=
  h.bounded p hp j.succ

theorem footprint_lowerGap (h : Geometry C bound margin gap start height base ports Q)
    (p : ι) (hp : p ∈ ports) (j : Fin 2) :
    (footprint (Q p)).lower j = base.lower j ∨
      (margin : ℤ) ≤ (footprint (Q p)).lower j - base.lower j := by
  simpa only [footprint, tailLatticeBox, tailPrismBox, Fin.cons_succ] using h.lowerGap p hp j.succ

theorem footprint_upperGap (h : Geometry C bound margin gap start height base ports Q)
    (p : ι) (hp : p ∈ ports) (j : Fin 2) :
    (footprint (Q p)).upper j = base.upper j ∨
      (margin : ℤ) ≤ base.upper j - (footprint (Q p)).upper j := by
  simpa only [footprint, tailLatticeBox, tailPrismBox, Fin.cons_succ] using h.upperGap p hp j.succ

/-- Interior temporal events retain the full original endpoint margins. -/
theorem interior_margins (h : Geometry C bound margin gap start height base ports Q)
    (p : ι) (hp : p ∈ interiorPorts ports Q start (start + height)) :
    start + (margin : ℤ) ≤ (Q p).lower 0 ∧
      (Q p).lower 0 + (depth (Q p) : ℤ) + (margin : ℤ) ≤ start + (height : ℤ) := by
  obtain ⟨hm, hl, hu⟩ := mem_interiorPorts.mp hp
  have hlo := (h.lowerGap p hm 0).resolve_left (by simpa only [tailPrismBox, Fin.cons_zero] using hl)
  have hhi := (h.upperGap p hm 0).resolve_left (by simpa only [tailPrismBox, Fin.cons_zero] using hu)
  simp only [tailPrismBox, Fin.cons_zero] at hlo hhi
  have hd := depth_cast (Q p) (h.normal_nested p hm).2.1
  omega

theorem bottom_end_le (h : Geometry C bound margin gap start height base ports Q)
    (p : ι) (hp : p ∈ bottomPorts ports Q start) : (Q p).upper 0 ≤ start + (bound : ℤ) := by
  obtain ⟨hm, hl⟩ := mem_bottomPorts.mp hp
  have hb := h.bounded p hm 0
  omega

theorem top_start_ge (h : Geometry C bound margin gap start height base ports Q)
    (p : ι) (hp : p ∈ topPorts ports Q (start + height)) :
    start + (height : ℤ) - (bound : ℤ) ≤ (Q p).lower 0 := by
  obtain ⟨hm, hu⟩ := mem_topPorts.mp hp
  have hb := h.bounded p hm 0
  omega

/-- The original physical side margins leave a quantitative gap after
every bottom hole and before every top hole. -/
theorem outer_layer_gaps (h : Geometry C bound margin gap start height base ports Q)
    (reserve : ℕ) (hreserve : bound + reserve ≤ margin) :
    (∀ p ∈ bottomPorts ports Q start, ∀ q ∈ interiorPorts ports Q start (start + height),
      (Q p).upper 0 + (reserve : ℤ) ≤ (Q q).lower 0) ∧
    (∀ p ∈ interiorPorts ports Q start (start + height), ∀ q ∈ topPorts ports Q (start + height),
      (Q p).upper 0 + (reserve : ℤ) ≤ (Q q).lower 0) := by
  constructor
  · intro p hp q hq
    have hb := h.bottom_end_le p hp
    have hi := (h.interior_margins q hq).1
    omega
  · intro p hp q hq
    have hi := (h.interior_margins p hp).2
    have ht := h.top_start_ge q hq
    have hd := depth_cast (Q p) (h.normal_nested p (mem_interiorPorts.mp hp).1).2.1
    omega

theorem physical_union (h : Geometry C bound margin gap start height base ports Q) :
    bottomPortHoles (bottomPorts ports Q start) (fun p => footprint (Q p))
        (fun p => depth (Q p)) start ∪
      absoluteSidePortHoles (interiorPorts ports Q start (start + height))
        (fun p => footprint (Q p)) (fun p => (Q p).lower 0) (fun p => depth (Q p)) ∪
      terminalTopHoles start height (topPorts ports Q (start + height))
        (fun p => (footprint (Q p)).finsetCells) (fun p => depth (Q p)) =
      ports.biUnion (fun p => (Q p).finsetCells) :=
  physical_union_eq start height h.normal_nested

theorem bottom_holes (h : Geometry C bound margin gap start height base ports Q) :
    bottomPortHoles (bottomPorts ports Q start) (fun p => footprint (Q p))
      (fun p => depth (Q p)) start =
        (bottomPorts ports Q start).biUnion (fun p => (Q p).finsetCells) := by
  classical
  apply Finset.biUnion_congr rfl
  intro p hp
  obtain ⟨hm, he⟩ := mem_bottomPorts.mp hp
  rw [← he]
  exact prismCells_eq _ (h.normal_nested p hm).2.1

theorem interior_holes (h : Geometry C bound margin gap start height base ports Q) :
    absoluteSidePortHoles (interiorPorts ports Q start (start + height))
      (fun p => footprint (Q p)) (fun p => (Q p).lower 0) (fun p => depth (Q p)) =
        (interiorPorts ports Q start (start + height)).biUnion (fun p => (Q p).finsetCells) := by
  classical
  apply Finset.biUnion_congr rfl
  intro p hp
  exact prismCells_eq _ (h.normal_nested p (mem_interiorPorts.mp hp).1).2.1

theorem top_holes (h : Geometry C bound margin gap start height base ports Q) :
    terminalTopHoles start height (topPorts ports Q (start + height))
      (fun p => (footprint (Q p)).finsetCells) (fun p => depth (Q p)) =
        (topPorts ports Q (start + height)).biUnion (fun p => (Q p).finsetCells) := by
  classical
  apply Finset.biUnion_congr rfl
  intro p hp
  obtain ⟨hm, he⟩ := mem_topPorts.mp hp
  have hn := h.normal_nested p hm
  have hd := depth_cast (Q p) hn.2.1
  have hdh : depth (Q p) ≤ height := by omega
  have hs : start + ((height - depth (Q p) : ℕ) : ℤ) = (Q p).lower 0 := by omega
  rw [terminalTopHole, hs]
  exact prismCells_eq _ hn.2.1

theorem cells_pairwiseDisjoint (h : Geometry C bound margin gap start height base ports Q)
    (hgap : 0 ≤ gap) : (ports : Set ι).PairwiseDisjoint (fun p => (Q p).finsetCells) := by
  intro p hp q hq hpq
  exact (h.separated p hp q hq hpq).disjoint_finsetCells hgap

end Geometry

theorem disjoint_biUnion_of_indices {ports S T : Finset ι}
    {cells : ι → Finset (Site 3)} (hD : (ports : Set ι).PairwiseDisjoint cells)
    (hS : S ⊆ ports) (hT : T ⊆ ports) (hST : Disjoint S T) :
    Disjoint (S.biUnion cells) (T.biUnion cells) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨p, hp, hup⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨q, hq, huq⟩ := Finset.mem_biUnion.mp hv
  have hpq : p ≠ q := by
    rintro rfl
    exact Finset.disjoint_left.mp hST hp hq
  exact Finset.disjoint_left.mp (hD (hS hp) (hT hq) hpq) hup huq

namespace Geometry

variable {C bound margin : ℕ} {gap start : ℤ} {height : ℕ} {base : HalfOpenLatticeBox 2}
    {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}

theorem physical_disjoint (h : Geometry C bound margin gap start height base ports Q)
    (hgap : 0 ≤ gap) (hbound : bound < height) :
    let bottom := bottomPortHoles (bottomPorts ports Q start) (fun p => footprint (Q p))
      (fun p => depth (Q p)) start
    let interior := absoluteSidePortHoles (interiorPorts ports Q start (start + height))
      (fun p => footprint (Q p)) (fun p => (Q p).lower 0) (fun p => depth (Q p))
    let top := terminalTopHoles start height (topPorts ports Q (start + height))
      (fun p => (footprint (Q p)).finsetCells) (fun p => depth (Q p))
    Disjoint bottom interior ∧ Disjoint bottom top ∧ Disjoint interior top := by
  classical
  dsimp only
  rw [h.bottom_holes, h.interior_holes, h.top_holes]
  obtain ⟨hbi, hbt, hit⟩ := port_disjoint hbound (fun p hp => h.bounded p hp 0)
  have hb : bottomPorts ports Q start ⊆ ports := fun p hp => (mem_bottomPorts.mp hp).1
  have hi : interiorPorts ports Q start (start + height) ⊆ ports := fun p hp => (mem_interiorPorts.mp hp).1
  have ht : topPorts ports Q (start + height) ⊆ ports := fun p hp => (mem_topPorts.mp hp).1
  exact ⟨disjoint_biUnion_of_indices (h.cells_pairwiseDisjoint hgap) hb hi hbi,
    disjoint_biUnion_of_indices (h.cells_pairwiseDisjoint hgap) hb ht hbt,
    disjoint_biUnion_of_indices (h.cells_pairwiseDisjoint hgap) hi ht hit⟩

/-- Charge bookkeeping uses the same three literal physical regions. -/
theorem physical_charge (h : Geometry C bound margin gap start height base ports Q)
    (P : Finset (Box 3)) (hgap : 0 ≤ gap) (hbound : bound < height) :
    finiteRegionCharge P (ports.biUnion (fun p => (Q p).finsetCells)) =
      finiteRegionCharge P (bottomPortHoles (bottomPorts ports Q start) (fun p => footprint (Q p))
        (fun p => depth (Q p)) start) +
      finiteRegionCharge P (absoluteSidePortHoles (interiorPorts ports Q start (start + height))
        (fun p => footprint (Q p)) (fun p => (Q p).lower 0) (fun p => depth (Q p))) +
      finiteRegionCharge P (terminalTopHoles start height (topPorts ports Q (start + height))
        (fun p => (footprint (Q p)).finsetCells) (fun p => depth (Q p))) := by
  obtain ⟨hbi, hbt, hit⟩ := h.physical_disjoint hgap hbound
  rw [← h.physical_union,
    finiteRegionCharge_union _ _ _ (Finset.disjoint_union_left.mpr ⟨hbt, hit⟩),
    finiteRegionCharge_union _ _ _ hbi]

end Geometry

/-- Convert an arbitrary ambient integer box to its exact normal prism
representation. This does not require an ambient anchor at the origin. -/
theorem geometry_of_ambient (ambient : HalfOpenLatticeBox 3)
    (hordered : ambient.lower 0 ≤ ambient.upper 0) (C bound margin : ℕ) (gap : ℤ)
    (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3)
    (hnested : ∀ p ∈ ports, (Q p).IsNestedIn ambient)
    (hthick : ∀ p ∈ ports, ∀ j, (C : ℤ) ≤ (Q p).upper j - (Q p).lower j)
    (hbounded : ∀ p ∈ ports, ∀ j, (Q p).upper j - (Q p).lower j ≤ (bound : ℤ))
    (hlower : ∀ p ∈ ports, ∀ j, (Q p).lower j = ambient.lower j ∨
      (margin : ℤ) ≤ (Q p).lower j - ambient.lower j)
    (hupper : ∀ p ∈ ports, ∀ j, (Q p).upper j = ambient.upper j ∨
      (margin : ℤ) ≤ ambient.upper j - (Q p).upper j)
    (hseparated : ∀ p ∈ ports, ∀ q ∈ ports, p ≠ q → (Q p).SeparatedBy (Q q) gap) :
    Geometry C bound margin gap (ambient.lower 0) (depth ambient) (footprint ambient) ports Q := by
  have hp := prism_eq ambient hordered
  exact ⟨by simpa only [hp] using hnested, hthick, hbounded,
    by simpa only [hp] using hlower, by simpa only [hp] using hupper, hseparated⟩

/-- Work-band size is monotone in the number of original holes. -/
theorem sidePortWorkBound_mono (M : ℕ+) (initial padding : ℕ) (work : ℕ → ℕ)
    (hwork : Monotone work) : Monotone (sidePortWorkBound M initial padding work) := by
  intro n m hnm
  have hh := eventClusterHullBound_mono initial padding M (fun D => work D + M) hnm
  unfold sidePortWorkBound eventClusterWorkBound
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add hh (Nat.add_le_add_right (hwork hh) _)) _) _

namespace Geometry

variable {C bound margin : ℕ} {gap start : ℤ} {height : ℕ} {base : HalfOpenLatticeBox 2}
    {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}

/-- The original endpoint clearance supplies prescribed bottom and top
work buffers. The schedule bounds depend on the original finite count,
even though only the normal-interior holes are scheduled. -/
theorem exists_buffered_interiorSchedule [DecidableEq ι]
    (h : Geometry C bound margin gap start height base ports Q)
    (M : ℕ+) (padding : ℕ) (work : ℕ → ℕ) (hwork : Monotone work)
    (before after : ℕ) (hheight : before + after ≤ height)
    (hbefore : before + sidePortWorkBound M bound padding work ports.card ≤ margin)
    (hafter : after + sidePortWorkBound M bound padding work ports.card ≤ margin) :
    let events := interiorPorts ports Q start (start + height)
    let hull := fun S => eventPhysicalHull (fun p => sidePortEvent ((Q p).lower 0) (depth (Q p))) S
    let env := fun S => sidePortWorkInterval M padding work (hull S)
    ∃ (clusters : Finset (Finset ι)) (ordered : List (Finset ι)),
      IsEventPartition events clusters ∧ clusters.card ≤ ports.card ∧
      ordered.Nodup ∧ ordered.toFinset = clusters ∧
      ordered.Pairwise (fun A B => (env A).upper < (env B).lower) ∧
      clusters.biUnion (fun S => absoluteSidePortHoles S (fun p => footprint (Q p))
        (fun p => (Q p).lower 0) (fun p => depth (Q p))) =
          absoluteSidePortHoles events (fun p => footprint (Q p))
            (fun p => (Q p).lower 0) (fun p => depth (Q p)) ∧
      (∀ S ∈ clusters, (env S).width ≤ sidePortWorkBound M bound padding work ports.card ∧
        start + (before : ℤ) ≤ (env S).lower ∧
        (env S).upper + (after : ℤ) ≤ start + (height : ℤ) ∧
        (M : ℤ) ∣ (env S).lower ∧ (M : ℤ) ∣ (env S).upper ∧
        (hull S).width ≤ eventClusterHullBound bound padding M (fun D => work D + M) ports.card) := by
  classical
  let events := interiorPorts ports Q start (start + height)
  let hull := fun S => eventPhysicalHull (fun p => sidePortEvent ((Q p).lower 0) (depth (Q p))) S
  let env := fun S => sidePortWorkInterval M padding work (hull S)
  let ambient : EventInterval :=
    ⟨start + (before : ℤ), start + (height : ℤ) - (after : ℤ), by omega⟩
  have hCard : events.card ≤ ports.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hBudget := sidePortWorkBound_mono M bound padding work hwork hCard
  have hMargin (p : ι) (hp : p ∈ events) :
      ambient.lower + (sidePortWorkBound M bound padding work events.card : ℤ) ≤ (Q p).lower 0 ∧
        (Q p).lower 0 + (depth (Q p) : ℤ) +
          (sidePortWorkBound M bound padding work events.card : ℤ) ≤ ambient.upper := by
    obtain ⟨hl, hu⟩ := h.interior_margins p hp
    change start + (before : ℤ) + _ ≤ _ ∧ _ ≤ start + (height : ℤ) - (after : ℤ)
    constructor <;> omega
  obtain ⟨clusters, hPart, hc, hHull, hEnv, hApart⟩ :=
    exists_sidePortWorkSchedule M bound padding work hwork events (fun p => (Q p).lower 0)
      (fun p => depth (Q p)) ambient
      (fun p hp => h.depth_le p (mem_interiorPorts.mp hp).1) hMargin
  obtain ⟨ordered, hNodup, hList, hOrder⟩ := EventInterval.exists_chronological_list clusters env hApart
  refine ⟨clusters, ordered, hPart, hc.trans hCard, hNodup, hList, hOrder,
    hPart.absoluteSidePortHoles (fun p => footprint (Q p)) (fun p => (Q p).lower 0)
      (fun p => depth (Q p)), ?_⟩
  intro S hS
  obtain ⟨hw, hl, hu⟩ := hEnv S hS
  have hd := eventWorkEnvelope_dvd (M : ℕ) padding (fun D => work D + M) M.pos (hull S)
  have hu' : (env S).upper + (after : ℤ) ≤ start + (height : ℤ) := by
    have hu'' : (env S).upper ≤ start + (height : ℤ) - (after : ℤ) := hu
    omega
  exact ⟨hw.trans hBudget, hl, hu', hd.1, hd.2,
    (hHull S hS).trans (eventClusterHullBound_mono bound padding M (fun D => work D + M) hCard)⟩

end Geometry

/-- Equal lower endpoints exclude separation in the normal direction. -/
theorem footprint_separated_of_same_lower {A B : HalfOpenLatticeBox 3} {gap : ℤ}
    (hsep : A.SeparatedBy B gap) (hgap : 0 ≤ gap)
    (hA : A.lower 0 < A.upper 0) (hB : B.lower 0 < B.upper 0)
    (he : A.lower 0 = B.lower 0) : (footprint A).SeparatedBy (footprint B) gap := by
  obtain ⟨j, hj⟩ := hsep
  refine Fin.cases ?_ (fun k hk => ⟨k, hk⟩) j hj
  rintro (h | h) <;> omega

/-- Equal upper endpoints exclude separation in the normal direction. -/
theorem footprint_separated_of_same_upper {A B : HalfOpenLatticeBox 3} {gap : ℤ}
    (hsep : A.SeparatedBy B gap) (hgap : 0 ≤ gap)
    (hA : A.lower 0 < A.upper 0) (hB : B.lower 0 < B.upper 0)
    (he : A.upper 0 = B.upper 0) : (footprint A).SeparatedBy (footprint B) gap := by
  obtain ⟨j, hj⟩ := hsep
  refine Fin.cases ?_ (fun k hk => ⟨k, hk⟩) j hj
  rintro (h | h) <;> omega

/-- If both normal intervals lie in a shorter common event hull, their
original separation must be transverse. -/
theorem footprint_separated_of_short_hull {A B : HalfOpenLatticeBox 3} {gap : ℤ}
    (hsep : A.SeparatedBy B gap) (hA : A.lower 0 ≤ A.upper 0) (hB : B.lower 0 ≤ B.upper 0)
    (hull : EventInterval)
    (hAin : hull.lower ≤ A.lower 0 ∧ A.upper 0 ≤ hull.upper)
    (hBin : hull.lower ≤ B.lower 0 ∧ B.upper 0 ≤ hull.upper)
    (hshort : (hull.width : ℤ) < gap) : (footprint A).SeparatedBy (footprint B) gap := by
  obtain ⟨j, hj⟩ := hsep
  refine Fin.cases ?_ (fun k hk => ⟨k, hk⟩) j hj
  have hw := hull.width_cast
  obtain ⟨hAl, hAu⟩ := hAin
  obtain ⟨hBl, hBu⟩ := hBin
  rintro (h | h) <;> omega

namespace Geometry

variable {C bound margin : ℕ} {gap start : ℤ} {height : ℕ} {base : HalfOpenLatticeBox 2}
    {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}

theorem bottom_clearance (h : Geometry C bound margin gap start height base ports Q) (hC : 0 < C)
    (hmargin : C ≤ margin) (hgap : 6 * (C : ℤ) ≤ gap)
    (hbase : ∀ j, (C : ℤ) ≤ base.upper j - base.lower j) :
    BottomPortClearance C base (bottomPorts ports Q start) (fun p => footprint (Q p)) := by
  refine ⟨hbase, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact h.footprint_nested p (mem_bottomPorts.mp hp).1
  · intro p hp
    exact h.footprint_thick p (mem_bottomPorts.mp hp).1
  · intro p hp
    intro j
    exact (h.footprint_lowerGap p (mem_bottomPorts.mp hp).1 j).imp id (fun hj => by omega)
  · intro p hp
    intro j
    exact (h.footprint_upperGap p (mem_bottomPorts.mp hp).1 j).imp id (fun hj => by omega)
  · intro p hp q hq hpq
    obtain ⟨hpm, hpl⟩ := mem_bottomPorts.mp hp
    obtain ⟨hqm, hql⟩ := mem_bottomPorts.mp hq
    have hpos (r : ι) (hr : r ∈ ports) : (Q r).lower 0 < (Q r).upper 0 := by
      have ht := h.thick r hr 0
      omega
    obtain ⟨j, hj⟩ := footprint_separated_of_same_lower (h.separated p hpm q hqm hpq)
      (by omega) (hpos p hpm) (hpos q hqm) (hpl.trans hql.symm)
    exact ⟨j, hj.imp (fun hx => by omega) (fun hx => by omega)⟩

theorem top_clearance (h : Geometry C bound margin gap start height base ports Q) (hC : 0 < C)
    (hmargin : C ≤ margin) (hgap : 6 * (C : ℤ) ≤ gap)
    (hbase : ∀ j, (C : ℤ) ≤ base.upper j - base.lower j) :
    BottomPortClearance C base (topPorts ports Q (start + height)) (fun p => footprint (Q p)) := by
  refine ⟨hbase, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact h.footprint_nested p (mem_topPorts.mp hp).1
  · intro p hp
    exact h.footprint_thick p (mem_topPorts.mp hp).1
  · intro p hp
    intro j
    exact (h.footprint_lowerGap p (mem_topPorts.mp hp).1 j).imp id (fun hj => by omega)
  · intro p hp
    intro j
    exact (h.footprint_upperGap p (mem_topPorts.mp hp).1 j).imp id (fun hj => by omega)
  · intro p hp q hq hpq
    obtain ⟨hpm, hpu⟩ := mem_topPorts.mp hp
    obtain ⟨hqm, hqu⟩ := mem_topPorts.mp hq
    have hpos (r : ι) (hr : r ∈ ports) : (Q r).lower 0 < (Q r).upper 0 := by
      have ht := h.thick r hr 0
      omega
    obtain ⟨j, hj⟩ := footprint_separated_of_same_upper (h.separated p hpm q hqm hpq)
      (by omega) (hpos p hpm) (hpos q hqm) (hpu.trans hqu.symm)
    exact ⟨j, hj.imp (fun hx => by omega) (fun hx => by omega)⟩

theorem cluster_footprints_separated [DecidableEq ι]
    (h : Geometry C bound margin gap start height base ports Q) (S : Finset ι) (hS : S ⊆ ports)
    (hshort : ((eventPhysicalHull
      (fun p => sidePortEvent ((Q p).lower 0) (depth (Q p))) S).width : ℤ) < gap) :
    ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (footprint (Q p)).SeparatedBy (footprint (Q q)) gap := by
  intro p hp q hq hpq
  have hpin := inside_eventPhysicalHull (fun p => sidePortEvent ((Q p).lower 0) (depth (Q p))) hp
  have hqin := inside_eventPhysicalHull (fun p => sidePortEvent ((Q p).lower 0) (depth (Q p))) hq
  have hdp := depth_cast (Q p) (h.normal_nested p (hS hp)).2.1
  have hdq := depth_cast (Q q) (h.normal_nested q (hS hq)).2.1
  have hpin' : (eventPhysicalHull (fun p => sidePortEvent ((Q p).lower 0) (depth (Q p))) S).lower ≤
      (Q p).lower 0 ∧ (Q p).upper 0 ≤
        (eventPhysicalHull (fun p => sidePortEvent ((Q p).lower 0) (depth (Q p))) S).upper := by
    change _ ≤ (Q p).lower 0 ∧ (Q p).lower 0 + (depth (Q p) : ℤ) ≤ _ at hpin
    exact ⟨hpin.1, by omega⟩
  have hqin' : (eventPhysicalHull (fun p => sidePortEvent ((Q p).lower 0) (depth (Q p))) S).lower ≤
      (Q q).lower 0 ∧ (Q q).upper 0 ≤
        (eventPhysicalHull (fun p => sidePortEvent ((Q p).lower 0) (depth (Q p))) S).upper := by
    change _ ≤ (Q q).lower 0 ∧ (Q q).lower 0 + (depth (Q q) : ℤ) ≤ _ at hqin
    exact ⟨hqin.1, by omega⟩
  exact footprint_separated_of_short_hull (h.separated p (hS hp) q (hS hq) hpq)
    (h.normal_nested p (hS hp)).2.1 (h.normal_nested q (hS hq)).2.1 _ hpin' hqin' hshort

/-- A scheduled cluster of arbitrary physical holes has the exact
transverse clearance needed by the positive contact-carrier geometry. -/
theorem cluster_clearance [DecidableEq ι]
    (h : Geometry C bound margin gap start height base ports Q) (S : Finset ι) (hS : S ⊆ ports)
    (hmargin : C ≤ margin) (hgap : 6 * (C : ℤ) ≤ gap)
    (hbase : ∀ j, (C : ℤ) ≤ base.upper j - base.lower j)
    (hshort : ((eventPhysicalHull
      (fun p => sidePortEvent ((Q p).lower 0) (depth (Q p))) S).width : ℤ) < gap) :
    BottomPortClearance C base S (fun p => footprint (Q p)) := by
  refine ⟨hbase, (fun p hp => h.footprint_nested p (hS hp)),
    (fun p hp => h.footprint_thick p (hS hp)),
    (fun p hp j => (h.footprint_lowerGap p (hS hp) j).imp id (fun hj => by omega)),
    (fun p hp j => (h.footprint_upperGap p (hS hp) j).imp id (fun hj => by omega)), ?_⟩
  intro p hp q hq hpq
  obtain ⟨j, hj⟩ := h.cluster_footprints_separated S hS hshort p hp q hq hpq
  exact ⟨j, hj.imp (fun hx => by omega) (fun hx => by omega)⟩

end Geometry

def normalShift (shift : ℤ) : Site 3 := Pi.single 0 shift

theorem tailPrismBox_translate_normal (start shift : ℤ) (height : ℕ) (base : HalfOpenLatticeBox 2) :
    (tailPrismBox start height base).translate (normalShift shift) =
      tailPrismBox (start + shift) height base := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [HalfOpenLatticeBox.translate, tailPrismBox, normalShift, Fin.succ_ne_zero] <;> omega

@[simp] theorem footprint_translate_normal (Q : HalfOpenLatticeBox 3) (shift : ℤ) :
    footprint (Q.translate (normalShift shift)) = footprint Q := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [footprint, tailLatticeBox, HalfOpenLatticeBox.translate, normalShift, Fin.succ_ne_zero]

@[simp] theorem depth_translate_normal (Q : HalfOpenLatticeBox 3) (shift : ℤ) :
    depth (Q.translate (normalShift shift)) = depth Q := by
  simp [depth, HalfOpenLatticeBox.translate, normalShift]

namespace Geometry

variable {C bound margin : ℕ} {gap start : ℤ} {height : ℕ} {base : HalfOpenLatticeBox 2}
    {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}

/-- Literal translation in the normal coordinate preserves every
geometric hypothesis and leaves the transverse footprints unchanged. -/
theorem translate_normal (h : Geometry C bound margin gap start height base ports Q) (shift : ℤ) :
    Geometry C bound margin gap (start + shift) height base ports
      (fun p => (Q p).translate (normalShift shift)) := by
  have hAmbient := tailPrismBox_translate_normal start shift height base
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [← hAmbient]
    intro j
    simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_le_add_iff_left] using h.nested p hp j
  · intro p hp j
    simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_sub_add_left_eq_sub] using h.thick p hp j
  · intro p hp j
    simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_sub_add_left_eq_sub] using h.bounded p hp j
  · intro p hp j
    rw [← hAmbient]
    simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_right_inj,
      add_sub_add_left_eq_sub] using h.lowerGap p hp j
  · intro p hp j
    rw [← hAmbient]
    simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_right_inj,
      add_sub_add_left_eq_sub] using h.upperGap p hp j
  · intro p hp q hq hpq
    obtain ⟨j, hj⟩ := h.separated p hp q hq hpq
    refine ⟨j, ?_⟩
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
    rcases hj with hj | hj
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- One common normal translation puts the complete physical problem at
phase zero, for every possible period, without changing any size bound. -/
theorem normalize_start (h : Geometry C bound margin gap start height base ports Q) :
    Geometry C bound margin gap 0 height base ports (fun p => (Q p).translate (normalShift (-start))) := by
  simpa only [add_neg_cancel] using h.translate_normal (-start)

end Geometry

theorem normal_translation_classes (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3)
    (start : ℤ) (height : ℕ) :
    bottomPorts ports (fun p => (Q p).translate (normalShift (-start))) 0 = bottomPorts ports Q start ∧
      interiorPorts ports (fun p => (Q p).translate (normalShift (-start))) 0 height =
        interiorPorts ports Q start (start + height) ∧
      topPorts ports (fun p => (Q p).translate (normalShift (-start))) height =
        topPorts ports Q (start + height) := by
  classical
  have hLower (p : ι) : ((Q p).translate (normalShift (-start))).lower 0 = 0 ↔ (Q p).lower 0 = start := by
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, normalShift, Pi.single_eq_same]
    omega
  have hUpper (p : ι) : ((Q p).translate (normalShift (-start))).upper 0 = (height : ℤ) ↔
      (Q p).upper 0 = start + (height : ℤ) := by
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, normalShift, Pi.single_eq_same]
    omega
  exact ⟨by ext p; simp only [mem_bottomPorts, hLower],
    by ext p; simp only [mem_interiorPorts, ne_eq, hLower, hUpper],
    by ext p; simp only [mem_topPorts, hUpper]⟩

/-- The normalized forbidden region is precisely the translate of all
original physical cells, with the same index set. -/
theorem physical_cells_normalize (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3) (start : ℤ) :
    ports.biUnion (fun p => ((Q p).translate (normalShift (-start))).finsetCells) =
      (ports.biUnion (fun p => (Q p).finsetCells)).image (fun u => normalShift (-start) + u) := by
  classical
  rw [Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro p _
  ext u
  constructor
  · intro hu
    refine Finset.mem_image.mpr ⟨u - normalShift (-start), ?_, by abel⟩
    apply ((Q p).mem_finsetCells_iff _).mpr
    apply ((Q p).mem_translate_iff (normalShift (-start)) (u - normalShift (-start))).mp
    have he : normalShift (-start) + (u - normalShift (-start)) = u := by abel
    rw [he]
    exact (((Q p).translate (normalShift (-start))).mem_finsetCells_iff u).mp hu
  · intro hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    apply (((Q p).translate (normalShift (-start))).mem_finsetCells_iff _).mpr
    exact ((Q p).mem_translate_iff (normalShift (-start)) v).mpr (((Q p).mem_finsetCells_iff v).mp hv)

theorem punctured_region_normalize (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3)
    (start : ℤ) (height : ℕ) (base : HalfOpenLatticeBox 2) :
    tailPrismCells 0 height base.finsetCells \
        ports.biUnion (fun p => ((Q p).translate (normalShift (-start))).finsetCells) =
      (tailPrismCells start height base.finsetCells \
        ports.biUnion (fun p => (Q p).finsetCells)).image (fun u => normalShift (-start) + u) := by
  classical
  have hinj : Function.Injective (fun u : Site 3 => normalShift (-start) + u) :=
    fun _ _ h => add_left_cancel h
  rw [physical_cells_normalize, Finset.image_sdiff _ _ hinj]
  have hPrism := tailPrismCells_rebase start (-start) height base.finsetCells
  simpa only [add_neg_cancel] using congrArg
    (fun U => U \ (ports.biUnion (fun p => (Q p).finsetCells)).image (fun u => normalShift (-start) + u)) hPrism

/-- Solving the phase-zero translated puncture problem solves exactly
the original physical problem, and conversely. -/
theorem tiling_normalize_iff (P : Finset (Box 3)) (ports : Finset ι)
    (Q : ι → HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ) (base : HalfOpenLatticeBox 2) :
    FiniteRegionTiling P (tailPrismCells 0 height base.finsetCells \
      ports.biUnion (fun p => ((Q p).translate (normalShift (-start))).finsetCells)) ↔
    FiniteRegionTiling P (tailPrismCells start height base.finsetCells \
      ports.biUnion (fun p => (Q p).finsetCells)) := by
  rw [punctured_region_normalize]
  constructor
  · intro h
    have ht := h.translate_image (-normalShift (-start))
    simpa only [Finset.image_image, Function.comp_def, neg_add_cancel_left, Finset.image_id'] using ht
  · intro h
    exact h.translate_image (normalShift (-start))

end BoundedHoleSchedule
end ContinuousRectangleTilings
