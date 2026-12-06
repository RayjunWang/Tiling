import Theorems.RectangleTilingsAttachExteriorCharts
import Theorems.RectangleTilingsPreparedPhysicalBand

/-! Exceptional local exterior charts with zero, one or two actual native exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings

inductive OpenCornerExteriorMode
  | parked
  | ending
  | startingParked
  | startAndEnd

namespace OpenCornerExteriorMode

def obstacleBoxes (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) : Fin 3 → HalfOpenLatticeBox 3 :=
  let A := openCornerArenas a s f L
  let empty := openCornerHull a s 0
  match mode with
  | .parked => ![A.footprint, empty, empty]
  | .ending => ![A.fArena, empty, empty]
  | .startingParked => ![A.carrier, A.gArm, empty]
  | .startAndEnd => ![A.fArena, A.gCell 0, A.gCell 1]

def nativeObstacle (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) : Finset (Site 3) :=
  Finset.univ.biUnion fun t => (mode.obstacleBoxes a s f L t).finsetCells

private theorem empty_hull_cells (a : Site 3) (s : Fin 3 → Bool) :
    (openCornerHull a s 0).finsetCells = ∅ := by
  ext u
  simp only [openCornerHull, mem_openCornerBox, Finset.notMem_empty, iff_false]
  intro h
  have h0 := h 0
  simp at h0
  omega

theorem nativeObstacle_parked (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    parked.nativeObstacle a s f L = (openCornerArenas a s f L).footprint.finsetCells := by
  ext u
  simp [nativeObstacle, obstacleBoxes, empty_hull_cells, Fin.exists_fin_succ]

theorem nativeObstacle_ending (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    ending.nativeObstacle a s f L = (openCornerArenas a s f L).fArena.finsetCells := by
  ext u
  simp [nativeObstacle, obstacleBoxes, empty_hull_cells, Fin.exists_fin_succ]

private theorem nativeObstacle_starting_eq_carrier_arm (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    startingParked.nativeObstacle a s f L = (openCornerArenas a s f L).carrier.finsetCells ∪
      (openCornerArenas a s f L).gArm.finsetCells := by
  ext u
  simp [nativeObstacle, obstacleBoxes, empty_hull_cells, Fin.exists_fin_succ]

theorem nativeObstacle_startingParked (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) :
    startingParked.nativeObstacle a s f L = (openCornerArenas a s f L).footprint.finsetCells ∪
      (openCornerArenas a s f L).gArena := by
  let A := openCornerArenas a s f L
  have h := openCornerArenas_partitions a s f L hL
  have he : startingParked.nativeObstacle a s f L = A.carrier.finsetCells ∪ A.gArm.finsetCells :=
    nativeObstacle_starting_eq_carrier_arm a s f L
  rw [he, ← h.gArena_split, h.gTerminal_eq]
  ext u
  have hF : u ∈ A.footprint.finsetCells → u ∈ A.carrier.finsetCells := fun hu => h.footprint_inCarrier hu
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem nativeObstacle_both (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    (startAndEnd.nativeObstacle a s f L : Set (Site 3)) = openCornerNode a s f L := by
  ext u
  simp [nativeObstacle, obstacleBoxes, openCornerNode, OpenCornerArenas.gArena, Fin.exists_fin_succ]

private theorem union_downSet (a : Site 3) (s : Fin 3 → Bool) {U V : Set (Site 3)}
    (hU : OpenCornerDownSet a s U) (hV : OpenCornerDownSet a s V) :
    OpenCornerDownSet a s (U ∪ V) := by
  intro p q hp hq hle
  rcases hp with h | h
  · exact Or.inl (hU h hq hle)
  · exact Or.inr (hV h hq hle)

private theorem originBox_downSet (a : Site 3) (s : Fin 3 → Bool) (r : Site 3) :
    OpenCornerDownSet a s ((openCornerBox a s 0 r).finsetCells : Set (Site 3)) := by
  intro p q hp hq hle
  change p ∈ (openCornerBox a s 0 r).finsetCells at hp
  change q ∈ (openCornerBox a s 0 r).finsetCells
  rw [mem_openCornerBox] at hp ⊢
  exact fun j => ⟨hq j, (hle j).trans_lt (hp j).2⟩

private theorem originRect_downSet (a : Site 3) (s : Fin 3 → Bool) (x y z : ℤ) :
    OpenCornerDownSet a s ((openCornerRect a s 0 x 0 y 0 z).finsetCells : Set (Site 3)) := by
  have h : (![0, 0, 0] : Site 3) = 0 := by funext j; fin_cases j <;> rfl
  rw [openCornerRect, h]
  exact originBox_downSet _ _ _

theorem nativeObstacle_downSet (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j) :
    OpenCornerDownSet a s (mode.nativeObstacle a s f L : Set (Site 3)) := by
  cases mode
  · rw [nativeObstacle_parked]
    exact originRect_downSet _ _ _ _ _
  · rw [nativeObstacle_ending]
    exact originRect_downSet _ _ _ _ _
  · have h : (startingParked.nativeObstacle a s f L : Set (Site 3)) =
        ((openCornerRect a s 0 (f 0) 0 (L 1) 0 (L 2)).finsetCells : Set (Site 3)) ∪
        ((openCornerRect a s 0 (f 0) 0 ((L 1 : ℤ) + f 1) 0 (f 2)).finsetCells : Set (Site 3)) := by
      ext u
      have hz : (f 2 : ℤ) ≤ L 2 := Int.ofNat_le.mpr (hL 2)
      rw [nativeObstacle_starting_eq_carrier_arm]
      simp only [Finset.mem_coe, Finset.mem_union, Set.mem_union, openCornerArenas, mem_openCornerRect]
      omega
    rw [h]
    exact union_downSet _ _ (originRect_downSet _ _ _ _ _) (originRect_downSet _ _ _ _ _)
  · rw [nativeObstacle_both]
    exact openCornerNode_downSet a s f L hL

theorem nativeObstacle_subset_full (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j) :
    (mode.nativeObstacle a s f L : Set (Site 3)) ⊆ openCornerNode a s f L := by
  let A := openCornerArenas a s f L
  have hSplit := (openCornerArenas_partitions a s f L hL).fArena_split
  have hFoot : A.footprint.finsetCells ⊆ A.fArena.finsetCells := by
    rw [← hSplit]
    exact Finset.subset_union_left
  have hF : (A.fArena.finsetCells : Set (Site 3)) ⊆ openCornerNode a s f L :=
    fun _ hu => Finset.mem_union_left _ hu
  cases mode
  · rw [nativeObstacle_parked]
    exact fun _ hu => hF (hFoot hu)
  · rw [nativeObstacle_ending]
    exact hF
  · rw [nativeObstacle_startingParked _ _ _ _ hL]
    intro u hu
    exact (Finset.mem_union.mp hu).elim (fun h => hF (hFoot h)) (Finset.mem_union_right _)
  · rw [nativeObstacle_both]

def hasExit (mode : OpenCornerExteriorMode) (axis : Fin 3) : Prop :=
  match mode with
  | .parked => False
  | .ending => axis = 0
  | .startingParked => axis = 1
  | .startAndEnd => axis = 0 ∨ axis = 1

theorem hasExit_ne_vertical {mode : OpenCornerExteriorMode} {i : Fin 3} (h : mode.hasExit i) : i ≠ 2 := by
  cases mode <;> simp_all [hasExit]
  all_goals grind

private theorem exit_source_face_mem (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j)
    (hf : ∀ j, 0 < f j) (axis : Fin 3) (hAxis : mode.hasExit axis)
    {u : Site 3} (hcut : openCornerCoordinate a s u axis = (openCornerReach f L axis : ℤ) - 1)
    (hWindow : ∀ j ≠ axis, 0 ≤ openCornerCoordinate a s u j ∧ openCornerCoordinate a s u j < (f j : ℤ)) :
    u ∈ mode.nativeObstacle a s f L := by
  have hF (h : axis = 0) : u ∈ (openCornerArenas a s f L).fArena.finsetCells := by
    subst axis
    have h1 := hWindow 1 (by decide)
    have h2 := hWindow 2 (by decide)
    have ha : (0 : ℤ) < L 0 := Int.ofNat_lt.mpr ((hf 0).trans_le (hL 0))
    simp [openCornerReach] at hcut
    simp [openCornerArenas, mem_openCornerRect]
    omega
  have hG (h : axis = 1) : u ∈ (openCornerArenas a s f L).gArm.finsetCells := by
    subst axis
    have h0 := hWindow 0 (by decide)
    have h2 := hWindow 2 (by decide)
    have ha : (0 : ℤ) < f 1 := Int.ofNat_lt.mpr (hf 1)
    simp [openCornerReach, Nat.cast_add] at hcut
    simp [openCornerArenas, mem_openCornerRect]
    omega
  cases mode with
  | parked => exact (show False from hAxis).elim
  | ending => rw [nativeObstacle_ending]; exact hF hAxis
  | startingParked =>
    rw [nativeObstacle_starting_eq_carrier_arm]
    exact Finset.mem_union_right _ (hG hAxis)
  | startAndEnd =>
    have h := (show (startAndEnd.nativeObstacle a s f L : Set (Site 3)) = _ from nativeObstacle_both a s f L)
    change u ∈ (startAndEnd.nativeObstacle a s f L : Set (Site 3))
    rw [h]
    rcases (show axis = 0 ∨ axis = 1 from hAxis) with he | he
    · exact Finset.mem_union_left _ (hF he)
    · rw [openCornerNode, ← (openCornerArenas_partitions a s f L hL).gArena_split]
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (hG he))

end OpenCornerExteriorMode

def localExitBox (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hi : Site 3) (axis : Fin 3) (q : Fin 3 → ℕ) (T : ℕ) (margin : ℤ) : HalfOpenLatticeBox 3 :=
  openCornerBox a s (fun j => if j = axis then (openCornerReach f L j : ℤ) else (q j : ℤ) - margin)
    (fun j => if j = axis then hi j else (q j : ℤ) + 3 * (T : ℤ) + margin)

private theorem localExitBox_shell (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hi : Site 3) (axis : Fin 3) (q : Fin 3 → ℕ) (T : ℕ) (g : ℤ)
    (hlen : (openCornerReach f L axis : ℤ) + g ≤ hi axis) (hT : g ≤ 3 * (T : ℤ)) :
    StraightCorridorShell (localExitBox a s f L hi axis q T g) (localExitBox a s f L hi axis q T 0) axis g := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [localExitBox, openCornerBox]
  · simp [localExitBox, openCornerBox]
  · simp [localExitBox, openCornerBox_width]
    omega
  · intro j hj tag
    cases hs : s j <;> cases tag with
    | none => simp [localExitBox, annularGridInterval, openCornerBox, hs, hj]; omega
    | some b => cases b <;> simp [localExitBox, annularGridInterval, openCornerBox, hs, hj]

private theorem mem_cells_oriented (a : Site 3) (s : Fin 3 → Bool) (lo hi u : Site 3) :
    u ∈ (openCornerBox a s lo hi).cells ↔
      ∀ j, lo j ≤ openCornerCoordinate a s u j ∧ openCornerCoordinate a s u j < hi j :=
  ((openCornerBox a s lo hi).mem_finsetCells_iff u).symm.trans (mem_openCornerBox a s lo hi u)

private theorem nativeObstacle_coordinate_bounds (mode : OpenCornerExteriorMode)
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j)
    {u : Site 3} (hu : u ∈ mode.nativeObstacle a s f L) :
    ∀ j, 0 ≤ openCornerCoordinate a s u j ∧
      openCornerCoordinate a s u j < (openCornerReach f L j : ℤ) := by
  obtain ⟨_, hF, hG⟩ := openCornerArenas_hull_cover a s f L hL
  have h := mode.nativeObstacle_subset_full a s f L hL hu
  change u ∈ (openCornerArenas a s f L).fArena.finsetCells ∪ (openCornerArenas a s f L).gArena at h
  have hm : u ∈ (openCornerHull a s (openCornerReach f L)).finsetCells :=
    (Finset.mem_union.mp h).elim (fun hu => hF hu) (fun hu => hG hu)
  rw [openCornerHull, mem_openCornerBox] at hm
  exact hm

/-- Cut each native link at an enclosure face and keep its exact inner
stub. The common exterior in this enclosure remains connected after the
native station and every such protected stub are removed. -/
theorem localOpenCornerExitExterior_connected (mode : OpenCornerExteriorMode)
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (T : ℕ) (g : ℤ)
    (lo hi : Site 3) (S : Finset (Fin 3)) (q : Fin 3 → Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) (hf : ∀ j, 0 < f j) (hg : 0 < g) (hT : g ≤ 3 * (T : ℤ))
    (hLo : ∀ j, lo j ≤ 0) (hHi : ∀ j, (openCornerReach f L j : ℤ) + g ≤ hi j)
    (hAxis : ∀ i ∈ S, mode.hasExit i)
    (hQ : ∀ i ∈ S, ∀ j ≠ i, g ≤ (q i j : ℤ) ∧
      (q i j : ℤ) + 3 * (T : ℤ) + g ≤ (f j : ℤ)) :
    let core := fun i => localExitBox a s f L hi i (q i) T 0
    RegionPathConnected WireGridAdjacent
      ((openCornerBox a s lo hi).cells \
        ((mode.nativeObstacle a s f L : Set (Site 3)) ∪ {u | ∃ i ∈ S, u ∈ (core i).cells})) := by
  intro core
  let A := openCornerBox a s lo hi
  let outer := fun i => localExitBox a s f L hi i (q i) T g
  let outside := A.cells \ (mode.nativeObstacle a s f L : Set (Site 3))
  have hSize (j : Fin 3) : (f j : ℤ) ≤ openCornerReach f L j := by
    have hl (k : Fin 3) : (f k : ℤ) ≤ L k := Int.ofNat_le.mpr (hL k)
    fin_cases j
    · simpa [openCornerReach] using hl 0
    · simp [openCornerReach]
    · simpa [openCornerReach] using hl 2
  have hNative : RegionPathConnected WireGridAdjacent outside := by
    apply (mode.nativeObstacle_downSet a s f L hL).complement_connected_with_entry_margins a s lo hi hLo
    · intro j
      have hw := hHi j
      have hz : (0 : ℤ) ≤ openCornerReach f L j := Int.natCast_nonneg _
      omega
    · intro u hu j
      have h := nativeObstacle_coordinate_bounds mode a s f L hL hu j
      have hh := hHi j
      exact ⟨h.1, by omega⟩
  have hOuter (i : Fin 3) (hiS : i ∈ S) {u : Site 3} (hu : u ∈ (outer i).cells) :
      u ∈ outside := by
    have h := (mem_cells_oriented _ _ _ _ _).mp hu
    refine ⟨(mem_cells_oriented a s lo hi u).mpr (fun j => ?_), fun hn => ?_⟩
    · have hw := h j
      have hl := hLo j
      by_cases he : j = i
      · subst j
        have hw' : (openCornerReach f L i : ℤ) ≤ openCornerCoordinate a s u i ∧
            openCornerCoordinate a s u i < hi i := by simpa [outer, localExitBox] using hw
        have hn : (0 : ℤ) ≤ openCornerReach f L i := Int.natCast_nonneg _
        exact ⟨by omega, hw'.2⟩
      · have hw' : (q i j : ℤ) - g ≤ openCornerCoordinate a s u j ∧
            openCornerCoordinate a s u j < (q i j : ℤ) + 3 * (T : ℤ) + g := by
          simpa [outer, localExitBox, he] using hw
        have hb := hQ i hiS j he
        have hh := hHi j
        have hs := hSize j
        exact ⟨by omega, by omega⟩
    · have hn' := nativeObstacle_coordinate_bounds mode a s f L hL hn i
      have hh : (openCornerReach f L i : ℤ) ≤ openCornerCoordinate a s u i := by
        simpa [outer, localExitBox] using (h i).1
      omega
  have hEnd (i : Fin 3) (hiS : i ∈ S) :
      Disjoint outside (StraightCorridorShell.endSites (outer i) (core i) i) := by
    apply Set.disjoint_left.mpr
    intro u hu he
    have hA := (mem_cells_oriented a s lo hi u).mp hu.1
    have hend : openCornerCoordinate a s u i = (openCornerReach f L i : ℤ) - 1 ∨
        openCornerCoordinate a s u i = hi i := by
      have hm := he.1
      cases hs : s i <;> simp [outer, localExitBox, openCornerBox, openCornerCoordinate, hs] at hm ⊢ <;>
        omega
    rcases hend with hNear | hFar
    · apply hu.2 (OpenCornerExteriorMode.exit_source_face_mem mode a s f L hL hf i (hAxis i hiS) hNear ?_)
      intro j hj
      have hh := he.2 j hj
      have hh' := hQ i hiS j hj
      have hcoord : (q i j : ℤ) ≤ openCornerCoordinate a s u j ∧
          openCornerCoordinate a s u j < (q i j : ℤ) + 3 * (T : ℤ) := by
        cases hs : s j <;>
          simp [core, localExitBox, openCornerBox, openCornerCoordinate, hs, hj] at hh ⊢ <;> omega
      omega
    · exact (not_lt_of_ge hFar.ge) (hA i).2
  have hSep (i : Fin 3) (_hiS : i ∈ S) (j : Fin 3) (hjS : j ∈ S) (hne : i ≠ j) :
      Disjoint ((outer i).cells \ (core i).cells) (core j).cells := by
    apply Set.disjoint_left.mpr
    intro u hu hv
    have ha : (openCornerReach f L i : ℤ) ≤ openCornerCoordinate a s u i := by
      have hw := (mem_cells_oriented _ _ _ _ _).mp hu.1 i
      simpa [outer, localExitBox] using hw.1
    have hb : openCornerCoordinate a s u i < (q j i : ℤ) + 3 * (T : ℤ) := by
      have hw := (mem_cells_oriented _ _ _ _ _).mp hv i
      simpa [core, localExitBox, hne] using hw.2
    have hc := hQ j hjS i hne
    have hd := hSize i
    omega
  have h := StraightCorridorShell.ambient_sdiff_finite_cores_connected S outer core id (fun _ => g)
    (fun i _ => localExitBox_shell a s f L hi i (q i) T g (hHi i) hT) (fun _ _ => hg) hNative
    (fun i hiS _ hu => hOuter i hiS hu.1) hEnd hSep
  have he : outside \ {u | ∃ i ∈ S, u ∈ (core i).cells} =
      A.cells \ ((mode.nativeObstacle a s f L : Set (Site 3)) ∪ {u | ∃ i ∈ S, u ∈ (core i).cells}) := by
    ext u
    simp only [outside, Set.mem_diff, Set.mem_union]
    tauto
  rwa [he] at h

/-- Retain the literal external part of an initial link after the local
enclosure cut. Its two endpoints are the chosen enclosure face and the
already chosen adjacent mesh room. -/
def StackedPhysicalExit.outsideEnclosureLink {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis) (hi : Site 3) : HalfOpenLatticeBox 3 :=
  openCornerBox (openCornerAnchor F s) s (fun j => if j = axis then hi j else (E.offset j : ℤ))
    (fun j => if j = axis then (openCornerReach f L j : ℤ) + (E.span : ℤ)
      else (E.offset j : ℤ) + 3 * (T : ℤ))

theorem StackedPhysicalExit.partition_at_localEnclosure {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis) (hi : Site 3)
    (hCut : (openCornerReach f L axis : ℤ) ≤ hi axis ∧ hi axis ≤ (openCornerReach f L axis : ℤ) + E.span) :
    let inside := localExitBox (openCornerAnchor F s) s f L hi axis E.offset T 0
    let outside := E.outsideEnclosureLink hi
    Disjoint inside.finsetCells outside.finsetCells ∧
      inside.finsetCells ∪ outside.finsetCells = E.outerLink.finsetCells := by
  intro inside outside
  let v := openCornerCoordinate (openCornerAnchor F s) s
  have hin (u : Site 3) : u ∈ inside.finsetCells ↔
      ((openCornerReach f L axis : ℤ) ≤ v u axis ∧ v u axis < hi axis) ∧
      ∀ j ≠ axis, (E.offset j : ℤ) ≤ v u j ∧ v u j < (E.offset j : ℤ) + 3 * (T : ℤ) := by
    simp only [inside, localExitBox, mem_openCornerBox, sub_zero, add_zero]
    constructor
    · intro h
      exact ⟨by simpa using h axis, fun j hj => by simpa only [if_neg hj] using h j⟩
    · intro h j
      by_cases hj : j = axis
      · subst j
        simpa using h.1
      · simpa only [if_neg hj] using h.2 j hj
  have hout (u : Site 3) : u ∈ outside.finsetCells ↔
      (hi axis ≤ v u axis ∧ v u axis < (openCornerReach f L axis : ℤ) + E.span) ∧
      ∀ j ≠ axis, (E.offset j : ℤ) ≤ v u j ∧ v u j < (E.offset j : ℤ) + 3 * (T : ℤ) := by
    simp only [outside, StackedPhysicalExit.outsideEnclosureLink, mem_openCornerBox]
    constructor
    · intro h
      exact ⟨by simpa using h axis, fun j hj => by simpa only [if_neg hj] using h j⟩
    · intro h j
      by_cases hj : j = axis
      · subst j
        simpa using h.1
      · simpa only [if_neg hj] using h.2 j hj
  have hall (u : Site 3) : u ∈ E.outerLink.finsetCells ↔
      ((openCornerReach f L axis : ℤ) ≤ v u axis ∧ v u axis < (openCornerReach f L axis : ℤ) + E.span) ∧
      ∀ j ≠ axis, (E.offset j : ℤ) ≤ v u j ∧ v u j < (E.offset j : ℤ) + 3 * (T : ℤ) := by
    simp only [StackedPhysicalExit.outerLink, openCornerGridExitLink, mem_openCornerBox, Nat.cast_mul, Nat.cast_ofNat]
    constructor
    · intro h
      exact ⟨by simpa using h axis, fun j hj => by simpa only [if_neg hj] using h j⟩
    · intro h j
      by_cases hj : j = axis
      · subst j
        simpa using h.1
      · simpa only [if_neg hj] using h.2 j hj
  constructor
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (not_lt_of_ge ((hout u).mp hv).1.1) ((hin u).mp hu).1.2
  · ext u
    rw [Finset.mem_union, hin, hout, hall]
    constructor
    · rintro (h | h)
      · exact ⟨⟨h.1.1, h.1.2.trans_le hCut.2⟩, h.2⟩
      · exact ⟨⟨hCut.1.trans h.1.1, h.1.2⟩, h.2⟩
    · intro h
      by_cases he : v u axis < hi axis
      · exact Or.inl ⟨⟨h.1.1, he⟩, h.2⟩
      · exact Or.inr ⟨⟨le_of_not_gt he, h.1.2⟩, h.2⟩

/-- The entire far third-coordinate face of a local enclosure is free.
It supplies a full interface to a coarse neighboring cell. -/
theorem localOpenCornerExitExterior_farFace (mode : OpenCornerExteriorMode)
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (T : ℕ) (g : ℤ)
    (lo hi : Site 3) (S : Finset (Fin 3)) (q : Fin 3 → Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) (hg : 0 < g)
    (hHi : (L 2 : ℤ) + g ≤ hi 2)
    (hAxis : ∀ i ∈ S, mode.hasExit i)
    (hQ : ∀ i ∈ S, (q i 2 : ℤ) + 3 * (T : ℤ) + g ≤ (f 2 : ℤ))
    {u : Site 3} (hu : u ∈ (openCornerBox a s lo hi).cells)
    (hFar : openCornerCoordinate a s u 2 = hi 2 - 1) :
    u ∈ (openCornerBox a s lo hi).cells \
      ((mode.nativeObstacle a s f L : Set (Site 3)) ∪
        {u | ∃ i ∈ S, u ∈ (localExitBox a s f L hi i (q i) T 0).cells}) := by
  refine ⟨hu, ?_⟩
  rintro (hn | ⟨i, hiS, hc⟩)
  · have h := (nativeObstacle_coordinate_bounds mode a s f L hL hn 2).2
    simp [openCornerReach] at h
    omega
  · have hb := (mem_cells_oriented _ _ _ _ _).mp hc 2
    have hne := (OpenCornerExteriorMode.hasExit_ne_vertical (hAxis i hiS)).symm
    have hq := hQ i hiS
    have hf : (f 2 : ℤ) ≤ L 2 := Int.ofNat_le.mpr (hL 2)
    have hh : openCornerCoordinate a s u 2 < (q i 2 : ℤ) + 3 * (T : ℤ) := by
      simpa [localExitBox, hne] using hb.2
    omega

/-- An exact fat chart for an exceptional enclosure with its literal
0, 1 or 2 native stubs. The supplied cut spacing concerns only these
local endpoints and produces the bound independent of all foreign cuts. -/
theorem exists_localOpenCornerExitExterior_fatChart_of_cuts
    (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (T fat N : ℕ) (lo hi : Site 3) (S : Finset (Fin 3)) (q : Fin 3 → Fin 3 → ℕ)
    (levels : Fin 3 → Finset ℤ)
    (hL : ∀ j, f j ≤ L j) (hf : ∀ j, 0 < f j) (hg : 0 < fat) (hT : fat ≤ 3 * T)
    (hLo : ∀ j, lo j ≤ 0) (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (hAxis : ∀ i ∈ S, mode.hasExit i)
    (hQ : ∀ i ∈ S, ∀ j ≠ i, (fat : ℤ) ≤ (q i j : ℤ) ∧
      (q i j : ℤ) + 3 * (T : ℤ) + (fat : ℤ) ≤ (f j : ℤ))
    (hN : ∀ j, (levels j).card ≤ N)
    (hGap : ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x) :
    let enclosure := openCornerBox a s lo hi
    let core := fun i => localExitBox a s f L hi i (q i) T 0
    (∀ j, enclosure.lower j ∈ levels j ∧ enclosure.upper j ∈ levels j) →
    (∀ t j, (mode.obstacleBoxes a s f L t).lower j ∈ levels j ∧
      (mode.obstacleBoxes a s f L t).upper j ∈ levels j) →
    (∀ i ∈ S, ∀ j, (core i).lower j ∈ levels j ∧ (core i).upper j ∈ levels j) →
    ∃ chart : ExteriorFatChart fat
      (enclosure.finsetCells \ (mode.nativeObstacle a s f L ∪ S.biUnion (fun i => (core i).finsetCells))),
      chart.count ≤ (N * N) ^ 3 := by
  classical
  intro enclosure core hEnclosure hNode hStub
  let marks := (Finset.univ : Finset (Fin 3)).disjSum S
  let boxes : Fin 3 ⊕ Fin 3 → HalfOpenLatticeBox 3 := Sum.elim (mode.obstacleBoxes a s f L) core
  let outside := enclosure.finsetCells \ (mode.nativeObstacle a s f L ∪ S.biUnion (fun i => (core i).finsetCells))
  have hExpl : cohortCommonExterior enclosure marks boxes = outside := by
    ext u
    simp only [cohortCommonExterior, outside, OpenCornerExteriorMode.nativeObstacle, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    apply and_congr_right
    intro _
    apply not_congr
    constructor
    · rintro ⟨p, hp, hu⟩
      cases p with
      | inl t => exact Or.inl ⟨t, hu⟩
      | inr i => exact Or.inr ⟨i, Finset.inr_mem_disjSum.mp hp, hu⟩
    · rintro (⟨t, ht⟩ | ⟨i, hiS, hu⟩)
      · exact ⟨.inl t, Finset.inl_mem_disjSum.mpr (Finset.mem_univ _), ht⟩
      · exact ⟨.inr i, Finset.inr_mem_disjSum.mpr hiS, hu⟩
  have hSet : (outside : Set (Site 3)) = enclosure.cells \
      ((mode.nativeObstacle a s f L : Set (Site 3)) ∪ {u | ∃ i ∈ S, u ∈ (core i).cells}) := by
    ext u
    simp only [outside, Finset.mem_coe, Finset.mem_sdiff, enclosure.mem_finsetCells_iff, Set.mem_diff,
      Finset.mem_union, Finset.mem_biUnion, Set.mem_union, Set.mem_setOf_eq, HalfOpenLatticeBox.mem_finsetCells_iff]
  have hObs (t : Fin 3 ⊕ Fin 3) (ht : t ∈ marks) (j : Fin 3) :
      (boxes t).lower j ∈ levels j ∧ (boxes t).upper j ∈ levels j := by
    cases t with
    | inl t => exact hNode t j
    | inr i => exact hStub i (Finset.inr_mem_disjSum.mp ht) j
  have hNat : (0 : ℤ) < fat := Int.ofNat_lt.mpr hg
  have hT' : (fat : ℤ) ≤ 3 * (T : ℤ) := by exact_mod_cast hT
  have hConn : RegionPathConnected WireGridAdjacent (cohortCommonExterior enclosure marks boxes : Set (Site 3)) := by
    rw [hExpl, hSet]
    exact localOpenCornerExitExterior_connected mode a s f L T fat lo hi S q hL hf hNat hT' hLo hHi hAxis hQ
  have he (j : Fin 3) : 0 < hi j := by
    have h := hHi j
    have h' : (0 : ℤ) ≤ openCornerReach f L j := Int.natCast_nonneg _
    omega
  let far : Site 3 := fun j => if s j then a j - hi j else a j + hi j - 1
  have hFar (j : Fin 3) : openCornerCoordinate a s far j = hi j - 1 := by
    cases hs : s j <;> simp [far, openCornerCoordinate, hs]
    all_goals omega
  have hu : far ∈ enclosure.cells := (mem_cells_oriented a s lo hi far).mpr (fun j => by
    rw [hFar]; have h₁ := hLo j; have h₂ := he j; omega)
  have hNear : (L 2 : ℤ) + (fat : ℤ) ≤ hi 2 := by simpa [openCornerReach] using hHi 2
  have hNE : (cohortCommonExterior enclosure marks boxes).Nonempty := by
    rw [hExpl]
    refine ⟨far, ?_⟩
    change far ∈ (outside : Set (Site 3))
    rw [hSet]
    exact localOpenCornerExitExterior_farFace mode a s f L T fat lo hi S q hL hNat hNear hAxis
      (fun i hi => (hQ i hi 2 (OpenCornerExteriorMode.hasExit_ne_vertical (hAxis i hi)).symm).2) hu (hFar 2)
  obtain ⟨count, cell, root, hc, hExact, hDisj, hWidth, hConn⟩ :=
    exists_fatCohortCommonExterior_grid levels enclosure marks boxes N fat hN hEnclosure hObs hGap hConn hNE
  exact ⟨⟨count, cell, root, hExact.trans hExpl, hDisj, hWidth, hConn⟩, hc⟩

private def nativeChartCuts (lo hi : Site 3) (f L : Fin 3 → ℕ) (j : Fin 3) : Finset ℤ :=
  {lo j, 0, (f j : ℤ), (L j : ℤ), hi j} ∪
    if j = 1 then {((L j : ℤ) + f j)} else ∅

private def tubeChartCuts (S : Finset (Fin 3)) (q : Fin 3 → Fin 3 → ℕ) (T : ℕ) (j : Fin 3) : Finset ℤ :=
  (S.filter fun i => i ≠ j).biUnion fun i => {(q i j : ℤ), (q i j : ℤ) + 3 * (T : ℤ)}

def physicalChartCut (a : Site 3) (s : Fin 3 → Bool) (j : Fin 3) (u : ℤ) : ℤ :=
  if s j then a j - u else a j + u

private theorem nativeChartCuts_bound (lo hi : Site 3) (f L : Fin 3 → ℕ) (j : Fin 3) :
    (nativeChartCuts lo hi f L j).card ≤ 6 := by
  classical
  have hFive : ({lo j, 0, (f j : ℤ), (L j : ℤ), hi j} : Finset ℤ).card ≤ 5 := by
    simpa only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty, List.length_cons, List.length_nil] using
      List.toFinset_card_le [lo j, 0, (f j : ℤ), (L j : ℤ), hi j]
  have hOne : (if j = 1 then {((L j : ℤ) + f j)} else (∅ : Finset ℤ)).card ≤ 1 := by
    split <;> simp
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hFive hOne)

private theorem nativeChartCuts_gap (lo hi : Site 3) (f L : Fin 3 → ℕ) (fat : ℕ) (j : Fin 3)
    (hLo : lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : (fat : ℤ) ≤ (f j : ℤ)) (hL : (f j : ℤ) + (fat : ℤ) ≤ (L j : ℤ))
    (hHi : (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (x y : ℤ) (hx : x ∈ nativeChartCuts lo hi f L j) (hy : y ∈ nativeChartCuts lo hi f L j)
    (hxy : x < y) : (fat : ℤ) ≤ y - x := by
  have hv : (openCornerReach f L j : ℤ) = (L j : ℤ) + if j = 1 then (f j : ℤ) else 0 := by
    fin_cases j <;> simp [openCornerReach, Nat.cast_add]
  rw [hv] at hHi
  by_cases hj : j = 1
  · subst j
    simp only [nativeChartCuts, if_true, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx hy
    simp only [if_true] at hHi
    rcases hx with (rfl | rfl | rfl | rfl | rfl) | rfl <;>
      rcases hy with (rfl | rfl | rfl | rfl | rfl) | rfl <;> omega
  · simp only [nativeChartCuts, hj, if_false, Finset.union_empty, Finset.mem_insert,
      Finset.mem_singleton] at hx hy
    simp only [hj, if_false, add_zero] at hHi
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem tubeChartCuts_spec (S : Finset (Fin 3)) (q : Fin 3 → Fin 3 → ℕ) (T fat : ℕ)
    (f : Fin 3 → ℕ) (phase : Site 3) (j : Fin 3)
    (hQ : ∀ i ∈ S, ∀ j ≠ i, (fat : ℤ) ≤ (q i j : ℤ) ∧
      (q i j : ℤ) + 3 * (T : ℤ) + (fat : ℤ) ≤ (f j : ℤ))
    (hPhase : ∀ i ∈ S, ∀ j ≠ i, (T : ℤ) ∣ (q i j : ℤ) - phase j)
    {x : ℤ} (hx : x ∈ tubeChartCuts S q T j) :
    (fat : ℤ) ≤ x ∧ x + (fat : ℤ) ≤ f j ∧ (T : ℤ) ∣ x - phase j := by
  classical
  obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hiS, hij⟩ := Finset.mem_filter.mp hi
  obtain ⟨hLo, hHi⟩ := hQ i hiS j hij.symm
  have hp := hPhase i hiS j hij.symm
  have hT : (0 : ℤ) ≤ T := Int.natCast_nonneg _
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · exact ⟨hLo, by omega, hp⟩
  · refine ⟨by omega, hHi, ?_⟩
    rw [show (q i j : ℤ) + 3 * T - phase j = ((q i j : ℤ) - phase j) + 3 * T by ring]
    exact dvd_add hp (dvd_mul_left _ _)

private theorem localChartCuts_gap (lo hi : Site 3) (f L : Fin 3 → ℕ)
    (S : Finset (Fin 3)) (q : Fin 3 → Fin 3 → ℕ) (T fat : ℕ) (phase : Site 3) (j : Fin 3)
    (hFat : fat ≤ T) (hLo : lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : (fat : ℤ) ≤ (f j : ℤ)) (hL : (f j : ℤ) + (fat : ℤ) ≤ (L j : ℤ))
    (hHi : (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (hQ : ∀ i ∈ S, ∀ j ≠ i, (fat : ℤ) ≤ (q i j : ℤ) ∧
      (q i j : ℤ) + 3 * (T : ℤ) + (fat : ℤ) ≤ (f j : ℤ))
    (hPhase : ∀ i ∈ S, ∀ j ≠ i, (T : ℤ) ∣ (q i j : ℤ) - phase j)
    (x y : ℤ) (hx : x ∈ nativeChartCuts lo hi f L j ∪ tubeChartCuts S q T j)
    (hy : y ∈ nativeChartCuts lo hi f L j ∪ tubeChartCuts S q T j)
    (hxy : x < y) : (fat : ℤ) ≤ y - x := by
  classical
  have hn (z : ℤ) (hz : z ∈ nativeChartCuts lo hi f L j) : z ≤ 0 ∨ (f j : ℤ) ≤ z := by
    have hv : (openCornerReach f L j : ℤ) = (L j : ℤ) + if j = 1 then (f j : ℤ) else 0 := by
      fin_cases j <;> simp [openCornerReach, Nat.cast_add]
    rw [hv] at hHi
    by_cases hj : j = 1
    · subst j
      simp only [nativeChartCuts, if_true, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hz
      simp only [if_true] at hHi
      rcases hz with (rfl | rfl | rfl | rfl | rfl) | rfl <;> omega
    · simp only [nativeChartCuts, hj, if_false, Finset.union_empty, Finset.mem_insert,
        Finset.mem_singleton] at hz
      simp only [hj, if_false, add_zero] at hHi
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> omega
  rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
  · exact nativeChartCuts_gap lo hi f L fat j hLo hf hL hHi x y hx hy hxy
  · have hx' := hn x hx
    have hy' := tubeChartCuts_spec S q T fat f phase j hQ hPhase hy
    omega
  · have hx' := tubeChartCuts_spec S q T fat f phase j hQ hPhase hx
    have hy' := hn y hy
    omega
  · obtain ⟨_, _, dx⟩ := tubeChartCuts_spec S q T fat f phase j hQ hPhase hx
    obtain ⟨_, _, dy⟩ := tubeChartCuts_spec S q T fat f phase j hQ hPhase hy
    have h : (T : ℤ) ∣ y - x := by
      rw [show y - x = (y - phase j) - (x - phase j) by ring]
      exact dvd_sub dy dx
    exact (Int.ofNat_le.mpr hFat).trans (Int.le_of_dvd (sub_pos.mpr hxy) h)

theorem StackedPhysicalExit.offset_modEq_of_room_mesh {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis) (j : Fin 3) (hj : j ≠ axis) :
    (T : ℤ) ∣ (E.offset j : ℤ) -
      (if s j then openCornerAnchor F s j else -openCornerAnchor F s j) := by
  let base := E.site j * RectilinearNetworkSkeleton.gridPitch T
  have hbase : (T : ℤ) ∣ base := by
    refine ⟨4 * E.site j, ?_⟩
    dsimp [base, RectilinearNetworkSkeleton.gridPitch]
    ring
  obtain ⟨hl, hu, _, _⟩ := E.profile.transverse j hj
  cases hs : s j
  · have he : base = openCornerAnchor F s j + (E.offset j : ℤ) := by
      simpa [base, RectilinearNetworkSkeleton.placedGridRoom, openCornerGridExitLink, openCornerBox, hs, hj] using hl
    simp only [Bool.false_eq_true, if_false]
    rw [show (E.offset j : ℤ) - -openCornerAnchor F s j = base by omega]
    exact hbase
  · have he : base + 3 * (T : ℤ) = openCornerAnchor F s j - (E.offset j : ℤ) := by
      simpa [base, RectilinearNetworkSkeleton.placedGridRoom, openCornerGridExitLink, openCornerBox, hs, hj] using hu
    simp only [if_true]
    rw [show (E.offset j : ℤ) - openCornerAnchor F s j = -(base + 3 * (T : ℤ)) by omega]
    exact dvd_neg.mpr (dvd_add hbase (dvd_mul_left _ _))

/-- Exact fat endpoint partition of the actual local node and clipped
stubs. Clearance keeps the tube cuts away from all original planes, and
their common mesh phase handles the two tubes' transverse cuts. -/
theorem exists_localOpenCornerExitExterior_fatChart
    (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (T fat : ℕ) (lo hi : Site 3) (S : Finset (Fin 3)) (q : Fin 3 → Fin 3 → ℕ) (phase : Site 3)
    (hg : 0 < fat) (hFat : fat ≤ T)
    (hLo : ∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : ∀ j, fat ≤ f j) (hL : ∀ j, f j + fat ≤ L j)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (hAxis : ∀ i ∈ S, mode.hasExit i)
    (hQ : ∀ i ∈ S, ∀ j ≠ i, (fat : ℤ) ≤ (q i j : ℤ) ∧
      (q i j : ℤ) + 3 * (T : ℤ) + (fat : ℤ) ≤ (f j : ℤ))
    (hPhase : ∀ i ∈ S, ∀ j ≠ i, (T : ℤ) ∣ (q i j : ℤ) - phase j) :
    let enclosure := openCornerBox a s lo hi
    let core := fun i => localExitBox a s f L hi i (q i) T 0
    ∃ chart : ExteriorFatChart fat
      (enclosure.finsetCells \ (mode.nativeObstacle a s f L ∪ S.biUnion (fun i => (core i).finsetCells))),
      chart.count ≤ (10 * 10) ^ 3 := by
  classical
  intro enclosure core
  let cuts (j : Fin 3) := nativeChartCuts lo hi f L j ∪ tubeChartCuts S q T j
  let levels (j : Fin 3) := (cuts j).image (physicalChartCut a s j)
  have hS : S.card ≤ 2 := by
    have hSub : S ⊆ ({0, 1} : Finset (Fin 3)) := by
      intro i hi
      have hn := OpenCornerExteriorMode.hasExit_ne_vertical (hAxis i hi)
      fin_cases i <;> simp_all
    exact (Finset.card_le_card hSub).trans (by decide)
  have htube (j : Fin 3) : (tubeChartCuts S q T j).card ≤ S.card * 2 := by
    calc
      _ ≤ ∑ i ∈ S.filter (fun i => i ≠ j), ({(q i j : ℤ), (q i j : ℤ) + 3 * (T : ℤ)} : Finset ℤ).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ S.filter (fun i => i ≠ j), 2 := by
        apply Finset.sum_le_sum
        exact fun _ _ => Finset.card_insert_le _ _
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact Nat.mul_le_mul_right 2 (Finset.card_filter_le _ _)
  have hN (j : Fin 3) : (levels j).card ≤ 10 := by
    refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
    have h := nativeChartCuts_bound lo hi f L j
    have h' := htube j
    omega
  have hf' (j : Fin 3) : (fat : ℤ) ≤ (f j : ℤ) := Int.ofNat_le.mpr (hf j)
  have hL' (j : Fin 3) : (f j : ℤ) + (fat : ℤ) ≤ L j := by exact_mod_cast hL j
  have hg' : (0 : ℤ) < fat := Int.ofNat_lt.mpr hg
  have hGap (j : Fin 3) (x y : ℤ) (hx : x ∈ levels j) (hy : y ∈ levels j) (hxy : x < y) :
      (fat : ℤ) ≤ y - x := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have h := localChartCuts_gap lo hi f L S q T fat phase j hFat (hLo j) (hf' j) (hL' j) (hHi j) hQ hPhase
    cases hs : s j
    · simp [physicalChartCut, hs] at hxy ⊢
      have hx := h u v hu hv (by omega)
      omega
    · simp [physicalChartCut, hs] at hxy ⊢
      have hx := h v u hv hu (by omega)
      omega
  have hEnds (j : Fin 3) (l r : Site 3) (hl : l j ∈ cuts j) (hr : r j ∈ cuts j) :
      (openCornerBox a s l r).lower j ∈ levels j ∧ (openCornerBox a s l r).upper j ∈ levels j := by
    have hlo : physicalChartCut a s j (l j) ∈ levels j := Finset.mem_image_of_mem _ hl
    have hhi : physicalChartCut a s j (r j) ∈ levels j := Finset.mem_image_of_mem _ hr
    cases hs : s j <;> simp [openCornerBox, physicalChartCut, hs] at hlo hhi ⊢ <;> exact ⟨by assumption, by assumption⟩
  apply exists_localOpenCornerExitExterior_fatChart_of_cuts mode a s f L T fat 10 lo hi S q levels
    (fun j => (Nat.le_add_right _ _).trans (hL j)) (fun j => hg.trans_le (hf j)) hg (by omega)
    (fun j => by have h := hLo j; omega) hHi hAxis hQ hN hGap
  · intro j
    apply hEnds
    · exact Finset.mem_union_left _ (by simp [nativeChartCuts])
    · exact Finset.mem_union_left _ (by simp [nativeChartCuts])
  · intro t j
    cases mode <;> fin_cases t <;>
      simp only [OpenCornerExteriorMode.obstacleBoxes, openCornerArenas, openCornerRect, openCornerHull,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      (apply hEnds <;> apply Finset.mem_union_left <;> fin_cases j <;> simp [nativeChartCuts])
  · intro i hiS j
    change (localExitBox a s f L hi i (q i) T 0).lower j ∈ levels j ∧
      (localExitBox a s f L hi i (q i) T 0).upper j ∈ levels j
    unfold localExitBox
    apply hEnds
    · by_cases he : j = i
      · subst j
        apply Finset.mem_union_left
        fin_cases i <;> simp [nativeChartCuts, openCornerReach, Nat.cast_add]
      · apply Finset.mem_union_right
        simp only [if_neg he, sub_zero]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, Ne.symm he⟩,
          Finset.mem_insert_self _ _⟩
    · by_cases he : j = i
      · subst j
        exact Finset.mem_union_left _ (by simp [nativeChartCuts])
      · apply Finset.mem_union_right
        simp only [if_neg he, add_zero]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, Ne.symm he⟩,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

/-- Endpoints of the ambient written as planes in the reflected open-corner coordinates. -/
def openCornerAmbientLo (a : Site 3) (s : Fin 3 → Bool) (A : HalfOpenLatticeBox 3) : Site 3 :=
  fun j => if s j then a j - A.upper j else A.lower j - a j

def openCornerAmbientHi (a : Site 3) (s : Fin 3 → Bool) (A : HalfOpenLatticeBox 3) : Site 3 :=
  fun j => if s j then a j - A.lower j else A.upper j - a j

/-- The far enclosure planes are actual mesh planes. A near plane either has a
fat buffer and lies on the mesh, or retains the literal contact with the ambient. -/
theorem exists_alignedOpenCornerEnclosure (a : Site 3) (s : Fin 3 → Bool)
    (A : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (T fat : ℕ) (hT : 0 < T)
    (hLo : ∀ j, openCornerAmbientLo a s A j = 0 ∨
      openCornerAmbientLo a s A j ≤ -(fat : ℤ) - (T : ℤ))
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) + (T : ℤ) ≤ openCornerAmbientHi a s A j) :
    ∃ lo hi : Site 3,
      (openCornerBox a s lo hi).finsetCells ⊆ A.finsetCells ∧
      (∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0) ∧
      (∀ j, -(fat : ℤ) - (T : ℤ) ≤ lo j) ∧
      (∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j ∧
          hi j < (openCornerReach f L j : ℤ) + (fat : ℤ) + (T : ℤ)) ∧
      (∀ j, (T : ℤ) ∣ physicalChartCut a s j (hi j)) ∧
      (∀ j, lo j = openCornerAmbientLo a s A j ∨ (T : ℤ) ∣ physicalChartCut a s j (lo j)) := by
  let phase : Site 3 := fun j => if s j then a j else -a j
  let lo : Site 3 := fun j => if openCornerAmbientLo a s A j = 0 then 0 else
    phase j - roundUpMultiple T (phase j + (fat : ℤ))
  let hi : Site 3 := fun j =>
    roundUpMultiple T ((openCornerReach f L j : ℤ) + (fat : ℤ) - phase j) + phase j
  have hDiv (j : Fin 3) (u : ℤ) (hu : (T : ℤ) ∣ u - phase j) :
      (T : ℤ) ∣ physicalChartCut a s j u := by
    cases hs : s j
    · simpa [physicalChartCut, phase, hs, add_comm] using hu
    · simpa [physicalChartCut, phase, hs] using (Int.dvd_neg.mpr hu)
  have hRoundHi (j : Fin 3) := roundUpMultiple_spec hT
    ((openCornerReach f L j : ℤ) + (fat : ℤ) - phase j)
  have hRoundLo (j : Fin 3) := roundUpMultiple_spec hT (phase j + (fat : ℤ))
  have hiSpec (j : Fin 3) :
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j ∧
        hi j < (openCornerReach f L j : ℤ) + (fat : ℤ) + (T : ℤ) := by
    obtain ⟨_, h₁, h₂⟩ := hRoundHi j
    dsimp only [hi]
    omega
  have loSpec (j : Fin 3) : -(fat : ℤ) - (T : ℤ) ≤ lo j ∧
      (lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0) ∧ openCornerAmbientLo a s A j ≤ lo j := by
    by_cases h : openCornerAmbientLo a s A j = 0
    · simp only [lo, if_pos h, h, true_or, le_refl, and_true]
      omega
    · have hA := (hLo j).resolve_left h
      obtain ⟨_, h₁, h₂⟩ := hRoundLo j
      simp only [lo, if_neg h]
      omega
  refine ⟨lo, hi, ?_, fun j => (loSpec j).2.1, fun j => (loSpec j).1, hiSpec, ?_, ?_⟩
  · intro x hx
    apply (A.mem_finsetCells_iff x).mpr
    have hh := (mem_openCornerBox a s lo hi x).mp hx
    intro j
    obtain ⟨hxl, hxu⟩ := hh j
    have h₁ := (loSpec j).2.2
    have h₂ := (hiSpec j).2
    have h₃ := hHi j
    cases hs : s j <;>
      simp [openCornerAmbientLo, openCornerAmbientHi, openCornerCoordinate, hs] at h₁ h₃ hxl hxu <;> omega
  · intro j
    apply hDiv
    simpa [hi] using (hRoundHi j).1
  · intro j
    by_cases h : openCornerAmbientLo a s A j = 0
    · exact Or.inl (by simp [lo, h])
    · apply Or.inr
      apply hDiv
      have hEq : lo j - phase j = -roundUpMultiple T (phase j + (fat : ℤ)) := by
        simp [lo, h]
      exact hEq ▸ Int.dvd_neg.mpr (hRoundLo j).1

/-- The clipped outside part of an actual native link belongs entirely to
the regular mesh, while its end at the first room is kept literally. -/
theorem StackedPhysicalExit.outsideEnclosureLink_meshAndWidth {T minSpan extra fat : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis) (hi : Site 3)
    (hDiv : (T : ℤ) ∣ physicalChartCut (openCornerAnchor F s) s axis (hi axis))
    (hFat : fat ≤ T) (hSpan : (fat : ℤ) ≤ (openCornerReach f L axis : ℤ) + E.span - hi axis) :
    let B := E.outsideEnclosureLink hi
    (∀ j, (T : ℤ) ∣ B.lower j ∧ (T : ℤ) ∣ B.upper j) ∧
      (∀ j, (fat : ℤ) ≤ B.upper j - B.lower j) := by
  let a := openCornerAnchor F s
  let B := E.outsideEnclosureLink hi
  have hBase (j : Fin 3) : (T : ℤ) ∣ E.site j * RectilinearNetworkSkeleton.gridPitch T := by
    refine ⟨4 * E.site j, ?_⟩
    unfold RectilinearNetworkSkeleton.gridPitch
    ring
  have hRoom (j : Fin 3) :
      (T : ℤ) ∣ (RectilinearNetworkSkeleton.placedGridRoom T E.site).lower j ∧
      (T : ℤ) ∣ (RectilinearNetworkSkeleton.placedGridRoom T E.site).upper j :=
    ⟨hBase j, dvd_add (hBase j) (dvd_mul_left _ _)⟩
  have hWide : ∀ j, (fat : ℤ) ≤ B.upper j - B.lower j := by
    intro j
    have hFat' : (fat : ℤ) ≤ T := by exact_mod_cast hFat
    have hZero : (0 : ℤ) ≤ T := Int.natCast_nonneg _
    by_cases hj : j = axis
    · subst j
      cases hs : s axis <;>
        simp [B, StackedPhysicalExit.outsideEnclosureLink, openCornerBox, hs] <;> omega
    · cases hs : s j <;>
        simp [B, StackedPhysicalExit.outsideEnclosureLink, openCornerBox, hs, hj] <;> omega
  refine ⟨fun j => ?_, hWide⟩
  by_cases hj : j = axis
  · subst j
    have hEnd := E.profile.end_face
    cases hs : s axis
    · have hl : (T : ℤ) ∣ a axis + hi axis := by simpa [a, physicalChartCut, hs] using hDiv
      have hu : (T : ℤ) ∣ a axis + ((openCornerReach f L axis : ℤ) + E.span) := by
        have he : a axis + ((openCornerReach f L axis : ℤ) + E.span) =
            (RectilinearNetworkSkeleton.placedGridRoom T E.site).lower axis := by
          simpa [a, openCornerGridExitLink, openCornerBox, hs, Nat.cast_add] using hEnd
        rw [he]
        exact (hRoom axis).1
      simpa [B, a, StackedPhysicalExit.outsideEnclosureLink, openCornerBox, hs] using And.intro hl hu
    · have hu : (T : ℤ) ∣ a axis - hi axis := by simpa [a, physicalChartCut, hs] using hDiv
      have hl : (T : ℤ) ∣ a axis - ((openCornerReach f L axis : ℤ) + E.span) := by
        have he : (RectilinearNetworkSkeleton.placedGridRoom T E.site).upper axis =
            a axis - ((openCornerReach f L axis : ℤ) + E.span) := by
          simpa [a, openCornerGridExitLink, openCornerBox, hs, Nat.cast_add] using hEnd
        rw [← he]
        exact (hRoom axis).2
      simpa [B, a, StackedPhysicalExit.outsideEnclosureLink, openCornerBox, hs] using And.intro hl hu
  · obtain ⟨hl, hu, _, _⟩ := E.profile.transverse j hj
    have hl' : (RectilinearNetworkSkeleton.placedGridRoom T E.site).lower j = B.lower j := by
      simpa [B, StackedPhysicalExit.outsideEnclosureLink, openCornerGridExitLink,
        openCornerBox, hj, Nat.cast_mul, Nat.cast_ofNat] using hl
    have hu' : (RectilinearNetworkSkeleton.placedGridRoom T E.site).upper j = B.upper j := by
      simpa [B, StackedPhysicalExit.outsideEnclosureLink, openCornerGridExitLink,
        openCornerBox, hj, Nat.cast_mul, Nat.cast_ofNat] using hu
    rw [← hl', ← hu']
    exact hRoom j

/-- The lower-face counterpart of the full upper-interface attachment. -/
theorem ExteriorFatChart.face_of_full_lower_interface {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (enclosure neighbor : HalfOpenLatticeBox 3)
    (axis : Fin 3) (hFat : 0 < fat) (hNested : region ⊆ enclosure.finsetCells)
    (hMeet : enclosure.lower axis = neighbor.upper axis)
    (hCover : ∀ j ≠ axis, neighbor.lower j ≤ enclosure.lower j ∧ enclosure.upper j ≤ neighbor.upper j)
    (x : Site 3) (hx : x ∈ region) (hX : x axis = enclosure.lower axis) :
    ∃ v, FatRectangularFaceAdjacent fat neighbor (A.cell v) := by
  rw [← A.cover] at hx
  obtain ⟨v, _, hx⟩ := Finset.mem_biUnion.mp hx
  have hSub : (A.cell v).finsetCells ⊆ enclosure.finsetCells :=
    (A.cell_subset v).trans hNested
  have hWide (j : Fin 3) : (A.cell v).lower j < (A.cell v).upper j := by
    have h := A.width v j
    omega
  have hLower : (A.cell v).lower ∈ (A.cell v).finsetCells :=
    ((A.cell v).mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hWide j⟩)
  have hL (j : Fin 3) : enclosure.lower j ≤ (A.cell v).lower j :=
    ((enclosure.mem_finsetCells_iff _).mp (hSub hLower) j).1
  let last : Site 3 := fun j => (A.cell v).upper j - 1
  have hLast : last ∈ (A.cell v).finsetCells := by
    apply ((A.cell v).mem_finsetCells_iff _).mpr
    intro j
    have h := hWide j
    change (A.cell v).lower j ≤ (A.cell v).upper j - 1 ∧ (A.cell v).upper j - 1 < (A.cell v).upper j
    omega
  have hU (j : Fin 3) : (A.cell v).upper j ≤ enclosure.upper j := by
    have h := ((enclosure.mem_finsetCells_iff _).mp (hSub hLast) j).2
    change (A.cell v).upper j - 1 < enclosure.upper j at h
    omega
  refine ⟨v, axis, Or.inl ?_, ?_⟩
  · have hx' := ((A.cell v).mem_finsetCells_iff _).mp hx axis |>.1
    have h := hL axis
    omega
  · intro j hj
    obtain ⟨hl, hu⟩ := hCover j hj
    rw [min_eq_right ((hU j).trans hu), max_eq_right (hl.trans (hL j))]
    exact A.width v j

/-- The connected local exterior keeps its entire oriented far vertical face
for either reflection in the vertical coordinate. -/
theorem localOpenCornerExitExterior_farLayer
    (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (T fat : ℕ) (lo hi : Site 3) (S : Finset (Fin 3)) (q : Fin 3 → Fin 3 → ℕ)
    (hg : 0 < fat)
    (hL : ∀ j, f j ≤ L j)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (hAxis : ∀ i ∈ S, mode.hasExit i)
    (hQ : ∀ i ∈ S, (q i 2 : ℤ) + 3 * (T : ℤ) + (fat : ℤ) ≤ (f 2 : ℤ)) :
    let E := openCornerBox a s lo hi
    let B := E.finsetCells \ (mode.nativeObstacle a s f L ∪
      S.biUnion (fun i => (localExitBox a s f L hi i (q i) T 0).finsetCells))
    ∀ x ∈ E.finsetCells, (if s 2 then x 2 = E.lower 2 else x 2 + 1 = E.upper 2) → x ∈ B := by
  intro E B x hx hEdge
  have hFar : openCornerCoordinate a s x 2 = hi 2 - 1 := by
    cases hs : s 2 <;> simp [E, openCornerCoordinate, openCornerBox, hs] at hEdge ⊢ <;> omega
  have hNear : (L 2 : ℤ) + (fat : ℤ) ≤ hi 2 := by simpa [openCornerReach] using hHi 2
  have h := localOpenCornerExitExterior_farFace mode a s f L T fat lo hi S q
    hL (Int.ofNat_lt.mpr hg) hNear hAxis hQ (E.mem_finsetCells_iff _ |>.mp hx) hFar
  simpa only [B, Finset.mem_sdiff, Finset.mem_coe, Set.mem_diff, Finset.mem_union, Set.mem_union,
    Finset.mem_biUnion, Set.mem_setOf_eq, HalfOpenLatticeBox.mem_finsetCells_iff] using h

end ContinuousRectangleTilings
