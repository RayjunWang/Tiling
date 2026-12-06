import Theorems.RectangleTilingsRelativeProtectedPackets

/-!
# A locally finite positive overlay

Relative finite tile lists with a common support bound determine a partial
tiling.  Compatibility is only required where actual translated tiles meet.
The assignment is canonical even when one physical tile has several labels.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

variable {d : ℕ} {P : Finset (Box d)}

def RelativeTilesCover
    (tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P))
    (x : FreeBinaryShift d) (u : Site d) (A : AnchoredBox P) : Prop :=
  ∃ p B, B ∈ tiles x p ∧ A = B.translate p ∧ u ∈ A.cells

def RelativeTilesCompatible
    (tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)) : Prop :=
  ∀ x p q B C, B ∈ tiles x p → C ∈ tiles x q →
    ∀ u, u ∈ (B.translate p).cells → u ∈ (C.translate q).cells →
      B.translate p = C.translate q

theorem RelativeTilesCompatible.unique
    {tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)}
    (hc : RelativeTilesCompatible tiles) {x : FreeBinaryShift d} {u : Site d}
    {A B : AnchoredBox P} (hA : RelativeTilesCover tiles x u A)
    (hB : RelativeTilesCover tiles x u B) : A = B := by
  obtain ⟨p, C, hC, rfl, huC⟩ := hA
  obtain ⟨q, D, hD, rfl, huD⟩ := hB
  exact hc x p q C D hC hD u huC huD

def positiveTileAssignment
    (tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P))
    (x : FreeBinaryShift d) (u : Site d) : Option (AnchoredBox P) :=
  if h : ∃ A, RelativeTilesCover tiles x u A then some h.choose else none

theorem positiveTileAssignment_eq_some_iff
    {tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)}
    (hc : RelativeTilesCompatible tiles) (x : FreeBinaryShift d) (u : Site d)
    (A : AnchoredBox P) :
    positiveTileAssignment tiles x u = some A ↔ RelativeTilesCover tiles x u A := by
  unfold positiveTileAssignment
  split_ifs with h
  · constructor
    · intro he
      exact (Option.some.inj he) ▸ h.choose_spec
    · intro hA
      exact congrArg some (hc.unique h.choose_spec hA)
  · simp only [false_iff]
    exact fun hA => h ⟨A, hA⟩

theorem positiveTileAssignment_none_iff
    (tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P))
    (x : FreeBinaryShift d) (u : Site d) :
    positiveTileAssignment tiles x u = none ↔ ¬ ∃ A, RelativeTilesCover tiles x u A := by
  unfold positiveTileAssignment
  split_ifs <;> simp_all

theorem positiveTileAssignment_closure
    {tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)}
    (hc : RelativeTilesCompatible tiles) {x : FreeBinaryShift d} {u : Site d}
    {A : AnchoredBox P} (hA : positiveTileAssignment tiles x u = some A) :
    u ∈ A.cells ∧ ∀ v ∈ A.cells, positiveTileAssignment tiles x v = some A := by
  obtain ⟨p, B, hB, he, hu⟩ := (positiveTileAssignment_eq_some_iff hc x u A).mp hA
  exact ⟨hu, fun v hv => (positiveTileAssignment_eq_some_iff hc x v A).mpr ⟨p, B, hB, he, hv⟩⟩

theorem positiveTileAssignment_congr
    {tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)}
    (hc : RelativeTilesCompatible tiles) {x y : FreeBinaryShift d} {u : Site d}
    (he : ∀ A, RelativeTilesCover tiles x u A ↔ RelativeTilesCover tiles y u A) :
    positiveTileAssignment tiles x u = positiveTileAssignment tiles y u := by
  cases hx : positiveTileAssignment tiles x u with
  | none =>
    symm
    apply (positiveTileAssignment_none_iff tiles y u).mpr
    rintro ⟨A, hA⟩
    exact (positiveTileAssignment_none_iff tiles x u).mp hx ⟨A, (he A).mpr hA⟩
  | some A =>
    symm
    exact (positiveTileAssignment_eq_some_iff hc y u A).mpr
      ((he A).mp ((positiveTileAssignment_eq_some_iff hc x u A).mp hx))

theorem relativeTilesCover_anchor_near
    {tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)} {window : ℕ}
    (hb : ∀ x p B, B ∈ tiles x p → ∀ z ∈ B.cells, z ∈ latticeCube d window)
    {x : FreeBinaryShift d} {u p : Site d} {B : AnchoredBox P}
    (hB : B ∈ tiles x p) (hu : u ∈ (B.translate p).cells) :
    p - u ∈ latticeCube d window := by
  have he : p + (u - p) = u := by abel
  have hz : u - p ∈ B.cells := (B.mem_translate_iff p (u - p)).mp (he.symm ▸ hu)
  have hn := neg_mem_latticeCube (hb x p B hB (u - p) hz)
  simpa only [neg_sub] using hn

theorem positiveTileAssignment_isLocallyConstant
    {tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)} {window : ℕ}
    (hc : RelativeTilesCompatible tiles)
    (hb : ∀ x p B, B ∈ tiles x p → ∀ z ∈ B.cells, z ∈ latticeCube d window)
    (hl : ∀ p, IsLocallyConstant (fun x => tiles x p)) (u : Site d) :
    IsLocallyConstant (fun x => positiveTileAssignment tiles x u) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hf (delta : ↥(latticeCube d window)) :
      ∀ᶠ y in 𝓝 x, tiles y (u + delta.val) = tiles x (u + delta.val) :=
    (hl _).eventually_eq x
  filter_upwards [Filter.eventually_all.mpr hf] with y hy
  apply positiveTileAssignment_congr hc
  intro A
  constructor
  · rintro ⟨p, B, hB, he, hu⟩
    have hd := relativeTilesCover_anchor_near hb hB (he ▸ hu)
    have hp : u + (p - u) = p := by abel
    have hlist := hy ⟨p - u, hd⟩
    rw [hp] at hlist
    exact ⟨p, B, hlist ▸ hB, he, hu⟩
  · rintro ⟨p, B, hB, he, hu⟩
    have hd := relativeTilesCover_anchor_near hb hB (he ▸ hu)
    have hp : u + (p - u) = p := by abel
    have hlist := hy ⟨p - u, hd⟩
    rw [hp] at hlist
    exact ⟨p, B, hlist.symm ▸ hB, he, hu⟩

theorem relativeTilesCover_shift
    {tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)}
    (hs : ∀ g x p, tiles (shiftFree g x) (g + p) = tiles x p)
    (g : Site d) (x : FreeBinaryShift d) (u : Site d) (A : AnchoredBox P)
    (hA : RelativeTilesCover tiles x u A) :
    RelativeTilesCover tiles (shiftFree g x) (g + u) (A.translate g) := by
  obtain ⟨p, B, hB, rfl, hu⟩ := hA
  exact ⟨g + p, B, by simpa only [hs] using hB,
    B.translate_add g p, ((B.translate p).mem_translate_iff g u).mpr hu⟩

theorem positiveTileAssignment_translate
    {tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)}
    (hc : RelativeTilesCompatible tiles)
    (hs : ∀ g x p, tiles (shiftFree g x) (g + p) = tiles x p)
    (g : Site d) (x : FreeBinaryShift d) (u : Site d) :
    positiveTileAssignment tiles (shiftFree g x) (g + u) =
      (positiveTileAssignment tiles x u).map (AnchoredBox.translate g) := by
  cases hx : positiveTileAssignment tiles x u with
  | some A =>
    simp only [Option.map_some]
    exact (positiveTileAssignment_eq_some_iff hc _ _ _).mpr
      (relativeTilesCover_shift hs g x u A ((positiveTileAssignment_eq_some_iff hc _ _ _).mp hx))
  | none =>
    simp only [Option.map_none]
    apply (positiveTileAssignment_none_iff tiles _ _).mpr
    rintro ⟨A, p, B, hB, rfl, hu⟩
    have hp : g + (p - g) = p := by abel
    have hBo : B ∈ tiles x (p - g) := by
      rw [← hs g x (p - g), hp]
      exact hB
    have he : (B.translate (p - g)).translate g = B.translate p := by
      rw [B.translate_add g (p - g), hp]
    have huo : u ∈ (B.translate (p - g)).cells :=
      ((B.translate (p - g)).mem_translate_iff g u).mp (he.symm ▸ hu)
    exact (positiveTileAssignment_none_iff tiles x u).mp hx
      ⟨B.translate (p - g), p - g, B, hBo, rfl, huo⟩

/- The finite tiling choice is made in relative coordinates.  Thus it
depends on the region alone, including when two certificates prove tilability. -/
def finitePositiveTileList (U : Finset (Site d)) : Finset (AnchoredBox P) :=
  if h : FiniteRegionTiling P U then h.choose else ∅

theorem finitePositiveTileList_spec {U : Finset (Site d)} (h : FiniteRegionTiling P U) :
    ((finitePositiveTileList (P := P) U : Finset (AnchoredBox P)) : Set (AnchoredBox P)).PairwiseDisjoint
      AnchoredBox.finsetCells ∧
    (finitePositiveTileList (P := P) U).biUnion AnchoredBox.finsetCells = U := by
  simpa only [finitePositiveTileList, dif_pos h] using h.choose_spec

theorem finitePositiveTileList_subset {U : Finset (Site d)} (h : FiniteRegionTiling P U)
    {B : AnchoredBox P} (hB : B ∈ finitePositiveTileList (P := P) U) : B.finsetCells ⊆ U := by
  intro z hz
  rw [← (finitePositiveTileList_spec h).2]
  exact Finset.mem_biUnion.mpr ⟨B, hB, hz⟩

theorem finitePositiveTileList_compatible
    (regions : FreeBinaryShift d → Site d → Finset (Site d))
    (ht : ∀ x p, FiniteRegionTiling P (regions x p))
    (hd : ∀ x p q, p ≠ q → Disjoint ((regions x p).image (fun z => p + z))
      ((regions x q).image (fun z => q + z))) :
    RelativeTilesCompatible (fun x p => finitePositiveTileList (P := P) (regions x p)) := by
  intro x p q B C hB hC u huB huC
  have hbu : u - p ∈ B.finsetCells := by
    apply (B.mem_finsetCells_iff _).mpr
    have he : p + (u - p) = u := by abel
    exact (B.mem_translate_iff p (u - p)).mp (he.symm ▸ huB)
  have hcu : u - q ∈ C.finsetCells := by
    apply (C.mem_finsetCells_iff _).mpr
    have he : q + (u - q) = u := by abel
    exact (C.mem_translate_iff q (u - q)).mp (he.symm ▸ huC)
  by_cases hpq : p = q
  · subst q
    have he : B = C := by
      by_contra hne
      exact Finset.disjoint_left.mp ((finitePositiveTileList_spec (ht x p)).1 hB hC hne) hbu hcu
    exact congrArg (AnchoredBox.translate p) he
  · exfalso
    have hpu : u ∈ (regions x p).image (fun z => p + z) :=
      Finset.mem_image.mpr ⟨u - p, finitePositiveTileList_subset (ht x p) hB hbu, by abel⟩
    have hqu : u ∈ (regions x q).image (fun z => q + z) :=
      Finset.mem_image.mpr ⟨u - q, finitePositiveTileList_subset (ht x q) hC hcu, by abel⟩
    exact Finset.disjoint_left.mp (hd x p q hpq) hpu hqu

theorem finitePositiveTileList_cover_iff
    (regions : FreeBinaryShift d → Site d → Finset (Site d))
    (ht : ∀ x p, FiniteRegionTiling P (regions x p)) (x : FreeBinaryShift d) (u : Site d) :
    (∃ A, RelativeTilesCover (fun y p => finitePositiveTileList (P := P) (regions y p)) x u A) ↔
      ∃ p, u ∈ (regions x p).image (fun z => p + z) := by
  constructor
  · rintro ⟨A, p, B, hB, rfl, hu⟩
    have he : p + (u - p) = u := by abel
    have hBu := (B.mem_finsetCells_iff _).mpr
      ((B.mem_translate_iff p (u - p)).mp (he.symm ▸ hu))
    exact ⟨p, Finset.mem_image.mpr ⟨u - p, finitePositiveTileList_subset (ht x p) hB hBu, he⟩⟩
  · rintro ⟨p, hu⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    rw [← (finitePositiveTileList_spec (ht x p)).2] at hz
    obtain ⟨B, hB, hz⟩ := Finset.mem_biUnion.mp hz
    exact ⟨B.translate p, p, B, hB, rfl,
      (B.mem_translate_iff p z).mpr ((B.mem_finsetCells_iff _).mp hz)⟩

/-- An actual family of disjoint positive finite regions supplies every
partial-tiling hypothesis needed by regulated residual assembly. -/
theorem exists_positive_overlay_assignment
    (regions : FreeBinaryShift d → Site d → Finset (Site d)) (window : ℕ)
    (ht : ∀ x p, FiniteRegionTiling P (regions x p))
    (hb : ∀ x p z, z ∈ regions x p → z ∈ latticeCube d window)
    (hd : ∀ x p q, p ≠ q → Disjoint ((regions x p).image (fun z => p + z))
      ((regions x q).image (fun z => q + z)))
    (hl : ∀ p, IsLocallyConstant (fun x => regions x p))
    (hs : ∀ g x p, regions (shiftFree g x) (g + p) = regions x p) :
    ∃ prescribed : FreeBinaryShift d → Site d → Option (AnchoredBox P),
      (∀ x u A, prescribed x u = some A → u ∈ A.cells ∧ ∀ v ∈ A.cells, prescribed x v = some A) ∧
      (∀ u, IsLocallyConstant (fun x => prescribed x u)) ∧
      (∀ g x u, prescribed (shiftFree g x) (g + u) = (prescribed x u).map (AnchoredBox.translate g)) ∧
      (∀ x u, prescribed x u = none ↔ ¬ ∃ p, u ∈ (regions x p).image (fun z => p + z)) := by
  let tiles := fun x p => finitePositiveTileList (P := P) (regions x p)
  have hc : RelativeTilesCompatible tiles := finitePositiveTileList_compatible regions ht hd
  refine ⟨positiveTileAssignment tiles, ?_, ?_, ?_, ?_⟩
  · intro x u A hA
    exact positiveTileAssignment_closure hc hA
  · intro u
    apply positiveTileAssignment_isLocallyConstant hc (window := window)
    · intro x p B hB z hz
      exact hb x p z (finitePositiveTileList_subset (ht x p) hB ((B.mem_finsetCells_iff z).mpr hz))
    · intro p
      exact (hl p).comp (finitePositiveTileList (P := P))
  · exact positiveTileAssignment_translate hc (by intro g x p; dsimp [tiles]; rw [hs])
  · intro x u
    rw [positiveTileAssignment_none_iff, finitePositiveTileList_cover_iff regions ht]

end ContinuousRectangleTilings
