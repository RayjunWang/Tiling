import Theorems.RectangleTilingsPrivateCohortComb
import Theorems.RectangleTilingsOpenCornerGridPorts
import Mathlib.Data.Finset.Sort

/-!
# Connecting prescribed aligned first-room sites to the private comb

Terminal order is induced by the globally distinct column labels.
The room coordinates, including both transverse offsets and the
height, are preserved exactly.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_privateCohortComb_of_terminalSites {ι : Type*} (J : Finset ι) (n : ℕ)
    (hCard : J.card = n + 1) (p : ι → Site 3)
    (hx : (J : Set ι).InjOn (fun t => p t 0)) (level spineY : ℤ)
    (hLevel : ∀ t ∈ J, p t 2 < level) (hSpine : ∀ t ∈ J, p t 1 < spineY) :
    ∃ (W : PrivateCohortComb n) (order : Fin (n + 1) ≃ ↥J),
      W.level = level ∧ W.spineY = spineY ∧
      ∀ j, W.roomSite (PrivateCohortComb.terminal j) = p (order j).val := by
  classical
  let S := J.image (fun t => p t 0)
  have hS : S.card = n + 1 := (Finset.card_image_of_injOn hx).trans hCard
  let sorted := S.orderIsoOfFin hS
  let labelOf (t : ↥J) : ↥S :=
    ⟨p t.val 0, Finset.mem_image.mpr ⟨t.val, t.property, rfl⟩⟩
  have bijective : Function.Bijective labelOf := by
    constructor
    · intro a b h
      exact Subtype.ext (hx a.property b.property (congrArg Subtype.val h))
    · intro x
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp x.property
      exact ⟨⟨a, ha⟩, Subtype.ext he⟩
  let labelEquiv := Equiv.ofBijective labelOf bijective
  let order := sorted.toEquiv.trans labelEquiv.symm
  let W : PrivateCohortComb n := {
    label := fun j => (sorted j).val
    height := fun j => p (order j).val 2
    lane := fun j => p (order j).val 1
    level := level
    spineY := spineY
    labels_ordered := fun _ _ h => sorted.strictMono h
    below_level := fun j => hLevel _ (order j).property
    before_spine := fun j => hSpine _ (order j).property }
  refine ⟨W, order, rfl, rfl, ?_⟩
  intro j
  have hLabel : p (order j).val 0 = (sorted j).val :=
    congrArg Subtype.val (labelEquiv.apply_symm_apply (sorted j))
  funext i
  fin_cases i
  · exact hLabel.symm
  · rfl
  · rfl

namespace ProtectedNetworkLayout

variable {V E : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g)

/-- Reserve extra physical entrance arms in the existing terminal
rooms. These are part of the inner region and leave the protective
shell connected. The original arena boxes and normal cuts are fixed. -/
def addEntranceArms (A : V → Finset AnnularRoomIndex)
    (hA : ∀ v, A v ⊆ annularRoomArms) : ProtectedNetworkLayout V E g :=
  { L with
    arms := fun v => L.arms v ∪ A v
    arms_valid := fun v => Finset.union_subset (L.arms_valid v) (hA v)
    left_arm := fun e => Finset.mem_union_left _ (L.left_arm e)
    right_arm := fun e => Finset.mem_union_left _ (L.right_arm e) }

theorem entranceArm_attaches_externalCorridor (A : V → Finset AnnularRoomIndex)
    (hA : ∀ v, A v ⊆ annularRoomArms) (v : V)
    {outer core : HalfOpenLatticeBox 3} {i : Fin 3} {s : Bool}
    (G : StraightCorridorShell outer core i g)
    (C : CorridorRoomProfile outer core (L.room v) (L.roomCore v) i s)
    (hIn : annularArmIndex i s ∈ A v) :
    let L' := L.addEntranceArms A hA
    annularArmIndex i s ∈ L'.arms v ∧
      FatRectangularFaceAdjacent g (annularGridCell (L'.room v) (L'.roomCore v) (annularArmIndex i s)) core :=
  ⟨Finset.mem_union_right _ hIn, C.attach_inner_arm G⟩

end ProtectedNetworkLayout

namespace PrivateCohortComb

variable {n : ℕ} (W : PrivateCohortComb n)

def terminalEntrances (axis : Fin (n + 1) → Fin 3) (side : Fin (n + 1) → Bool) :
    Room n → Finset AnnularRoomIndex
  | .inl j => {annularArmIndex (axis j) (side j)}
  | .inr _ => ∅

private theorem terminalEntrances_valid (axis : Fin (n + 1) → Fin 3)
    (side : Fin (n + 1) → Bool) (v : Room n) :
    terminalEntrances axis side v ⊆ annularRoomArms := by
  cases v with
  | inl j =>
    intro c hc
    have hc' : c = annularArmIndex (axis j) (side j) := Finset.mem_singleton.mp hc
    exact mem_annularRoomArms.mpr ⟨axis j, side j, hc'⟩
  | inr _ => exact Finset.empty_subset _

def physicalWithEntrances (T : ℕ) (hT : 0 < T) (axis : Fin (n + 1) → Fin 3)
    (side : Fin (n + 1) → Bool) : ProtectedNetworkLayout (Room n) (Link n) (T : ℤ) :=
  (W.physical T hT).addEntranceArms (terminalEntrances axis side)
    (terminalEntrances_valid axis side)

theorem physicalWithEntrances_arena (T : ℕ) (hT : 0 < T)
    (axis : Fin (n + 1) → Fin 3) (side : Fin (n + 1) → Bool) :
    (W.physicalWithEntrances T hT axis side).arena = (W.physical T hT).arena := rfl

theorem physicalWithEntrances_connected (T : ℕ) (hT : 0 < T)
    (axis : Fin (n + 1) → Fin 3) (side : Fin (n + 1) → Bool) (v : Room n) :
    Relation.ReflTransGen (W.physicalWithEntrances T hT axis side).roomAdjacent (spine 0) v :=
  W.physical_connected T hT v

theorem physicalWithEntrances_has_arm (T : ℕ) (hT : 0 < T) (axis : Fin (n + 1) → Fin 3)
    (side : Fin (n + 1) → Bool) (j : Fin (n + 1)) :
    annularArmIndex (axis j) (side j) ∈ (W.physicalWithEntrances T hT axis side).arms (terminal j) :=
  Finset.mem_union_right _ (Finset.mem_singleton_self _)

/-- Below the literal private connection plane, a physical comb can
only occupy its reserved terminal columns. -/
theorem physical_below_level_in_terminalColumn (T : ℕ) (hT : 0 < T) {u : Site 3}
    (hu : u ∈ (W.physical T hT).arena)
    (hbelow : u 2 < W.level * RectilinearNetworkSkeleton.gridPitch T) :
    ∃ j : Fin (n + 1),
      W.label j * RectilinearNetworkSkeleton.gridPitch T ≤ u 0 ∧
      u 0 < (W.label j + 1) * RectilinearNetworkSkeleton.gridPitch T ∧
      W.lane j * RectilinearNetworkSkeleton.gridPitch T ≤ u 1 ∧
      u 1 < (W.lane j + 1) * RectilinearNetworkSkeleton.gridPitch T := by
  obtain ⟨p, hp, huBlock⟩ := Finset.mem_biUnion.mp (W.physical_arena_subset T hT hu)
  have huQ := (HalfOpenLatticeBox.mem_finsetCells_iff _ u).mp huBlock
  have hBlock (i : Fin 3) : p i * RectilinearNetworkSkeleton.gridPitch T ≤ u i ∧
      u i < (p i + 1) * RectilinearNetworkSkeleton.gridPitch T := huQ i
  have hn : p 2 ≠ W.level := fun he =>
    (not_lt_of_ge (by simpa only [he] using (hBlock 2).1)) hbelow
  rcases (W.mem_gridCells p).mp hp with ⟨j, hx, hz | hz⟩ | ⟨_, hz, _⟩
  · refine ⟨j, ?_, ?_⟩
    · simpa only [hx] using (hBlock 0).1
    · simpa only [hx, hz.1] using And.intro (hBlock 0).2 (hBlock 1)
  · exact (hn hz.2.2).elim
  · exact (hn hz).elim

/-- A lower obstacle misses the actual comb whenever its horizontal
footprint misses the reserved column footprints. It may have arbitrary
length in either horizontal direction. -/
theorem physical_disjoint_lowerObstacle (T : ℕ) (hT : 0 < T) (B : HalfOpenLatticeBox 3)
    (hbelow : B.upper 2 ≤ W.level * RectilinearNetworkSkeleton.gridPitch T)
    (hFoot : ∀ j : Fin (n + 1),
      (W.label j + 1) * RectilinearNetworkSkeleton.gridPitch T ≤ B.lower 0 ∨
      B.upper 0 ≤ W.label j * RectilinearNetworkSkeleton.gridPitch T ∨
      (W.lane j + 1) * RectilinearNetworkSkeleton.gridPitch T ≤ B.lower 1 ∨
      B.upper 1 ≤ W.lane j * RectilinearNetworkSkeleton.gridPitch T) :
    Disjoint (W.physical T hT).arena B.finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hw hb
  have hB := (B.mem_finsetCells_iff u).mp hb
  obtain ⟨j, hx, hx', hy, hy'⟩ := W.physical_below_level_in_terminalColumn T hT hw
    (lt_of_lt_of_le (hB 2).2 hbelow)
  have h0 := hB 0
  have h1 := hB 1
  rcases hFoot j with h | h | h | h <;> omega

/-- List every projected mesh column meeting a finite collection
of lower protected boxes. Only their label-axis widths enter the bound. -/
def lowerObstacleLabels {ι : Type*} (J : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (T : ℕ) : Finset ℤ :=
  J.biUnion fun t =>
    (Finset.Ico ((B t).lower 0) ((B t).upper 0)).image
      (fun x => x / RectilinearNetworkSkeleton.gridPitch T)

theorem lowerObstacleLabels_card_le {ι : Type*} (J : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (T width : ℕ) (hWidth : ∀ t ∈ J, (B t).upper 0 - (B t).lower 0 ≤ (width : ℤ)) :
    (lowerObstacleLabels J B T).card ≤ J.card * width := by
  calc
    _ ≤ ∑ t ∈ J, ((Finset.Ico ((B t).lower 0) ((B t).upper 0)).image
      (fun x => x / RectilinearNetworkSkeleton.gridPitch T)).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ J, width := by
      apply Finset.sum_le_sum
      intro t ht
      refine Finset.card_image_le.trans ?_
      rw [Int.card_Ico]
      exact Int.toNat_le.mpr (hWidth t ht)
    _ = _ := by simp

theorem physical_disjoint_lowerObstacles {ι : Type*} (J : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (T : ℕ) (hT : 0 < T)
    (hBelow : ∀ t ∈ J, (B t).upper 2 ≤ W.level * RectilinearNetworkSkeleton.gridPitch T)
    (hLabels : ∀ j, W.label j ∉ lowerObstacleLabels J B T) :
    Disjoint (W.physical T hT).arena (J.biUnion fun t => (B t).finsetCells) := by
  apply Finset.disjoint_left.mpr
  intro u hu huBad
  obtain ⟨t, ht, hB⟩ := Finset.mem_biUnion.mp huBad
  have huB := ((B t).mem_finsetCells_iff u).mp hB
  obtain ⟨j, hLo, hHi, -⟩ := W.physical_below_level_in_terminalColumn T hT hu
    (lt_of_lt_of_le (huB 2).2 (hBelow t ht))
  have hTp : (0 : ℤ) < T := by exact_mod_cast hT
  have hP : 0 < RectilinearNetworkSkeleton.gridPitch T := by
    dsimp only [RectilinearNetworkSkeleton.gridPitch]
    omega
  have hEq : u 0 / RectilinearNetworkSkeleton.gridPitch T = W.label j := by
    have hl := (Int.le_ediv_iff_mul_le hP).mpr hLo
    have hh := (Int.ediv_lt_iff_lt_mul hP).mpr hHi
    omega
  exact hLabels j (Finset.mem_biUnion.mpr ⟨t, ht,
    Finset.mem_image.mpr ⟨u 0, Finset.mem_Ico.mpr (huB 0), hEq⟩⟩)

end PrivateCohortComb

/-- Actual supplied exit corridors attach to the exact first rooms
of one connected periodic cohort. This preserves the additional entrance
arms and all unchanged disjoint arena formulas of the comb. -/
theorem exists_cohort_with_matched_terminal_corridors {ι : Type*} (J : Finset ι) (n : ℕ)
    (hCard : J.card = n + 1) (p : ι → Site 3) (hx : (J : Set ι).InjOn (fun t => p t 0))
    (level spineY : ℤ) (hLevel : ∀ t ∈ J, p t 2 < level) (hSpine : ∀ t ∈ J, p t 1 < spineY)
    (T : ℕ) (hT : 0 < T) (axis : ι → Fin 3) (side : ι → Bool) (outer core : ι → HalfOpenLatticeBox 3)
    (hProf : ∀ t ∈ J, CorridorRoomProfile (outer t) (core t)
      (RectilinearNetworkSkeleton.placedGridRoom T (p t)) (RectilinearNetworkSkeleton.placedGridCore T (p t))
      (axis t) (side t)) :
    ∃ (W : PrivateCohortComb n) (order : Fin (n + 1) ≃ ↥J),
      W.level = level ∧ W.spineY = spineY ∧
      let L := W.physicalWithEntrances T hT (fun j => axis (order j).val) (fun j => side (order j).val)
      ∀ j, let t := (order j).val
        let v := PrivateCohortComb.terminal j
        W.roomSite v = p t ∧
        annularArmIndex (axis t) (side t) ∈ L.arms v ∧
        CorridorRoomProfile (outer t) (core t) (L.room v) (L.roomCore v) (axis t) (side t) := by
  obtain ⟨W, order, hZ, hY, hSites⟩ :=
    exists_privateCohortComb_of_terminalSites J n hCard p hx level spineY hLevel hSpine
  refine ⟨W, order, hZ, hY, ?_⟩
  dsimp only
  intro j
  refine ⟨hSites j, W.physicalWithEntrances_has_arm T hT _ _ j, ?_⟩
  change CorridorRoomProfile _ _
    (RectilinearNetworkSkeleton.placedGridRoom T (W.roomSite (PrivateCohortComb.terminal j)))
    (RectilinearNetworkSkeleton.placedGridCore T (W.roomSite (PrivateCohortComb.terminal j))) _ _
  rw [hSites j]
  exact hProf (order j).val (order j).property

end ContinuousRectangleTilings

