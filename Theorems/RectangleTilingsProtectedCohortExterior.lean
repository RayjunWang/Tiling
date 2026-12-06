import Theorems.RectangleTilingsCohortEscapeGuards
import Theorems.RectangleTilingsCohortShellFilling

/-!
# Actual mixed F/G exterior in one protected cohort arena

A terminal keeps its original footprint and arm. Its outer link has
the literal cut, and both its ring contacts are part of the data.
The chart covers exactly the regular shell plus the two exterior
annuli of each supplied physical terminal.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

structure CohortTerminalBranch {V E : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g) where
  input : Finset (Site 3)
  arm : HalfOpenLatticeBox 3
  window : HalfOpenLatticeBox 3
  outerLink : HalfOpenLatticeBox 3
  linkCore : HalfOpenLatticeBox 3
  axis : Fin 3
  side : Bool
  room : V
  inputDisjointArm : Disjoint input arm.finsetCells
  armShell : StraightCorridorShell arm window axis g
  linkShell : StraightCorridorShell outerLink linkCore axis g
  armAttach : ∀ c : ↥(annularGridChoices outerLink linkCore), c.val ∈ annularGridChoices arm window ∧
    FatRectangularFaceAdjacent g (annularGridCell arm window c.val) (annularGridCell outerLink linkCore c.val)
  windowAttach : FatRectangularFaceAdjacent g window linkCore
  roomAttach : CorridorRoomProfile outerLink linkCore (L.room room) (L.roomCore room) axis side
  entrance : annularArmIndex axis side ∈ L.arms room

namespace CohortTerminalBranch

variable {V E : Type} {g : ℤ} {L : ProtectedNetworkLayout V E g} (T : CohortTerminalBranch L)

def outerNode : Finset (Site 3) := T.input ∪ T.arm.finsetCells

def innerNode : Finset (Site 3) := T.input ∪ T.window.finsetCells

end CohortTerminalBranch

section Finite

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {g : ℤ}
  (L : ProtectedNetworkLayout V E g) (branch : I → CohortTerminalBranch L)

abbrev CohortExteriorPiece (I : Type) := Option (I ⊕ I)

def cohortExteriorOuter : CohortExteriorPiece I → Finset (Site 3)
  | none => L.arena
  | some (.inl t) => (branch t).outerNode
  | some (.inr t) => (branch t).outerLink.finsetCells

def cohortExteriorInner : CohortExteriorPiece I → Finset (Site 3)
  | none => L.innerNetwork
  | some (.inl t) => (branch t).innerNode
  | some (.inr t) => (branch t).linkCore.finsetCells

structure ProtectedCohortExterior where
  outerDisjoint : Pairwise (fun t s => Disjoint
    (cohortExteriorOuter L branch t) (cohortExteriorOuter L branch s))

namespace ProtectedCohortExterior

variable {L branch}
variable (X : ProtectedCohortExterior L branch)

def Choice (_X : ProtectedCohortExterior L branch) : CohortExteriorPiece I → Type
  | none => L.ShellSlot
  | some (.inl t) => ↥(annularGridChoices (branch t).arm (branch t).window)
  | some (.inr t) => ↥(annularGridChoices (branch t).outerLink (branch t).linkCore)

instance (p : CohortExteriorPiece I) : Fintype (X.Choice p) := by
  rcases p with _ | ⟨t | t⟩ <;> dsimp [Choice] <;> infer_instance

abbrev Slot := Σ p, X.Choice p

def boxAt (p : CohortExteriorPiece I) : X.Choice p → HalfOpenLatticeBox 3 :=
  match p with
  | none => L.shellBox
  | some (.inl t) => fun c => annularGridCell (branch t).arm (branch t).window c.val
  | some (.inr t) => fun c => annularGridCell (branch t).outerLink (branch t).linkCore c.val

def box (c : X.Slot) : HalfOpenLatticeBox 3 := X.boxAt c.1 c.2

def shellPiece (p : CohortExteriorPiece I) : Finset (Site 3) :=
  Finset.univ.biUnion fun c : X.Choice p => (X.boxAt p c).finsetCells

def cells : Finset (Site 3) := Finset.univ.biUnion fun c : X.Slot => (X.box c).finsetCells

def arena (_X : ProtectedCohortExterior L branch) : Finset (Site 3) :=
  Finset.univ.biUnion (cohortExteriorOuter L branch)

def inner (_X : ProtectedCohortExterior L branch) : Finset (Site 3) :=
  Finset.univ.biUnion (cohortExteriorInner L branch)

omit [Fintype V] [Fintype E] [Fintype I] in
private theorem univ_subtype_period_union {ι α : Type*} [DecidableEq α] (S : Finset ι)
    (f : ι → Finset α) : (Finset.univ : Finset ↥S).biUnion (fun t => f t.val) = S.biUnion f := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨t, ht⟩ => ⟨t.val, t.property, ht⟩, fun ⟨t, ht, hu⟩ => ⟨⟨t, ht⟩, hu⟩⟩

theorem cells_eq_biUnion : X.cells = Finset.univ.biUnion X.shellPiece := by
  ext u
  simp only [cells, shellPiece, box, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨p, c⟩, h⟩ => ⟨p, c, h⟩, fun ⟨p, c, h⟩ => ⟨⟨p, c⟩, h⟩⟩

omit [Fintype I] in
theorem piece_partition (hg : 0 < g) (p : CohortExteriorPiece I) :
    Disjoint (X.shellPiece p) (cohortExteriorInner L branch p) ∧
      X.shellPiece p ∪ cohortExteriorInner L branch p = cohortExteriorOuter L branch p := by
  cases p with
  | none => exact L.partition hg
  | some p =>
    cases p with
    | inl t =>
      let T := branch t
      let S := (annularGridChoices T.arm T.window).biUnion fun c => (annularGridCell T.arm T.window c).finsetCells
      have he : X.shellPiece (some (.inl t)) = S := by
        change (Finset.univ : Finset ↥(annularGridChoices T.arm T.window)).biUnion
          (fun c => (annularGridCell T.arm T.window c.val).finsetCells) = S
        exact univ_subtype_period_union (annularGridChoices T.arm T.window)
          (fun c => (annularGridCell T.arm T.window c).finsetCells)
      have h := T.armShell.partition hg.le
      change Disjoint S T.window.finsetCells ∧ S ∪ T.window.finsetCells = T.arm.finsetCells at h
      rw [he]
      change Disjoint S (T.input ∪ T.window.finsetCells) ∧
        S ∪ (T.input ∪ T.window.finsetCells) = T.input ∪ T.arm.finsetCells
      have hs : S ⊆ T.arm.finsetCells := h.2 ▸ Finset.subset_union_left
      refine ⟨Finset.disjoint_union_right.mpr ⟨T.inputDisjointArm.symm.mono_left hs, h.1⟩, ?_⟩
      rw [← h.2]
      ac_rfl
    | inr t =>
      let T := branch t
      let S := (annularGridChoices T.outerLink T.linkCore).biUnion
        (fun c => (annularGridCell T.outerLink T.linkCore c).finsetCells)
      have he : X.shellPiece (some (.inr t)) = S := by
        change (Finset.univ : Finset ↥(annularGridChoices T.outerLink T.linkCore)).biUnion
          (fun c => (annularGridCell T.outerLink T.linkCore c.val).finsetCells) = S
        exact univ_subtype_period_union (annularGridChoices T.outerLink T.linkCore)
          (fun c => (annularGridCell T.outerLink T.linkCore c).finsetCells)
      rw [he]
      exact T.linkShell.partition hg.le

omit [Fintype I] in
theorem shellPiece_subset_outer (hg : 0 < g) (p : CohortExteriorPiece I) :
    X.shellPiece p ⊆ cohortExteriorOuter L branch p := (X.piece_partition hg p).2 ▸ Finset.subset_union_left

omit [Fintype I] in
include X in
theorem innerPiece_subset_outer (hg : 0 < g) (p : CohortExteriorPiece I) :
    cohortExteriorInner L branch p ⊆ cohortExteriorOuter L branch p :=
  (X.piece_partition hg p).2 ▸ Finset.subset_union_right

theorem partition (hg : 0 < g) : Disjoint X.cells X.inner ∧ X.cells ∪ X.inner = X.arena := by
  rw [X.cells_eq_biUnion]
  constructor
  · apply Finset.disjoint_left.mpr
    intro u ha hb
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hb
    by_cases he : a = b
    · subst b
      exact Finset.disjoint_left.mp (X.piece_partition hg a).1 ha hb
    · exact Finset.disjoint_left.mp (X.outerDisjoint he)
        (X.shellPiece_subset_outer hg a ha) (X.innerPiece_subset_outer hg b hb)
  · ext u
    simp only [arena, inner, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      · exact ⟨a, X.shellPiece_subset_outer hg a ha⟩
      · exact ⟨a, X.innerPiece_subset_outer hg a ha⟩
    · rintro ⟨a, ha⟩
      rw [← (X.piece_partition hg a).2, Finset.mem_union] at ha
      exact ha.imp (fun h => ⟨a, h⟩) (fun h => ⟨a, h⟩)

theorem cells_eq_sdiff (hg : 0 < g) : X.cells = X.arena \ X.inner := by
  obtain ⟨hd, hu⟩ := X.partition hg
  rw [← hu, Finset.union_sdiff_cancel_right hd]

omit [Fintype I] in
theorem box_width (hg : 0 < g) (t : X.Slot) (j : Fin 3) :
    g ≤ (X.box t).upper j - (X.box t).lower j := by
  rcases t with ⟨_ | ⟨t | t⟩, c⟩
  · exact L.shellCell_width hg c j
  · exact (branch t).armShell.cell_width hg c j
  · exact (branch t).linkShell.cell_width hg c j

omit [Fintype I] in
private theorem boxAt_subset_shellPiece (p : CohortExteriorPiece I) (c : X.Choice p) :
    (X.boxAt p c).finsetCells ⊆ X.shellPiece p := by
  intro u hu
  exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hu⟩

omit [Fintype I] in
theorem box_pairwiseDisjoint (hg : 0 < g) :
    Pairwise (fun t s : X.Slot => Disjoint (X.box t).finsetCells (X.box s).finsetCells) := by
  rintro ⟨p, t⟩ ⟨q, s⟩ hne
  by_cases hp : p = q
  · subst q
    have he : t ≠ s := fun he => hne (congrArg (fun c : X.Choice p => (⟨p, c⟩ : X.Slot)) he)
    cases p with
    | none => exact L.shellBox_pairwiseDisjoint hg he
    | some p =>
      cases p with
      | inl j =>
        exact annularGridCells_pairwiseDisjoint ((branch j).armShell.nested hg.le)
          t.property s.property (fun e => he (Subtype.ext e))
      | inr j =>
        exact annularGridCells_pairwiseDisjoint ((branch j).linkShell.nested hg.le)
          t.property s.property (fun e => he (Subtype.ext e))
  · exact (X.outerDisjoint hp).mono
      ((X.boxAt_subset_shellPiece p t).trans (X.shellPiece_subset_outer hg p))
      ((X.boxAt_subset_shellPiece q s).trans (X.shellPiece_subset_outer hg q))

def adjacent (t s : X.Slot) : Prop := FatRectangularFaceAdjacent g (X.box t) (X.box s)

omit [Fintype I] in
theorem adjacent_symm : Symmetric X.adjacent := fun _ _ h => fatRectangularFaceAdjacent_symm g h

omit [Fintype I] in
theorem connected (hg : 0 < g) (root : V)
    (hconn : ∀ v, Relation.ReflTransGen L.roomAdjacent root v) :
    ∀ c : X.Slot, Relation.ReflTransGen X.adjacent
      ⟨none, L.roomShellSlot root (L.roomShellRoot hg root)⟩ c := by
  let regular (c : L.ShellSlot) : X.Slot := ⟨none, c⟩
  let start := regular (L.roomShellSlot root (L.roomShellRoot hg root))
  have hRegular (c : L.ShellSlot) : Relation.ReflTransGen X.adjacent start (regular c) :=
    (L.shell_connected hg root hconn c).lift regular (fun _ _ h => h)
  have hLink (t : I) (c : X.Choice (some (.inr t))) :
      Relation.ReflTransGen X.adjacent start ⟨some (.inr t), c⟩ := by
    let T := branch t
    obtain ⟨r, _, hEdge, _⟩ := T.roomAttach.attach_retained_ring T.linkShell
      (L.roomMargins T.room) hg (L.arms_valid T.room) c
    exact (hRegular (L.roomShellSlot T.room r)).tail hEdge
  rintro ⟨_ | ⟨t | t⟩, c⟩
  · exact hRegular c
  · let T := branch t
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (show 0 < (annularGridChoices T.outerLink T.linkCore).card by
      rw [T.linkShell.choices_card hg]
      decide)
    obtain ⟨hArm, hFace⟩ := T.armAttach ⟨c₀, hc₀⟩
    let atArm (s : X.Choice (some (.inl t))) : X.Slot := ⟨some (.inl t), s⟩
    have hEntry : Relation.ReflTransGen X.adjacent start (atArm ⟨c₀, hArm⟩) :=
      (hLink t ⟨c₀, hc₀⟩).tail (fatRectangularFaceAdjacent_symm g hFace)
    exact hEntry.trans ((T.armShell.subtype_connected hg ⟨c₀, hArm⟩ c).lift atArm (fun _ _ h => h))
  · exact hLink t c

theorem slot_card_le (hg : 0 < g) :
    Fintype.card X.Slot ≤ 26 * Fintype.card V + 8 * Fintype.card E + 16 * Fintype.card I := by
  rw [Fintype.card_sigma, Fintype.sum_option, Fintype.sum_sum_type]
  have hL := L.shellSlot_card_le hg
  have hA (t : I) : Fintype.card (X.Choice (some (.inl t))) = 8 := by
    change Fintype.card ↥(annularGridChoices (branch t).arm (branch t).window) = 8
    rw [Fintype.card_coe, (branch t).armShell.choices_card hg]
  have hE (t : I) : Fintype.card (X.Choice (some (.inr t))) = 8 := by
    change Fintype.card ↥(annularGridChoices (branch t).outerLink (branch t).linkCore) = 8
    rw [Fintype.card_coe, (branch t).linkShell.choices_card hg]
  simp only [hA, hE, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change Fintype.card L.ShellSlot + (Fintype.card I * 8 + Fintype.card I * 8) ≤ _
  calc
    _ ≤ (26 * Fintype.card V + 8 * Fintype.card E) + (Fintype.card I * 8 + Fintype.card I * 8) :=
      Nat.add_le_add_right hL _
    _ = _ := by ring

omit [Fintype I] in
theorem exists_faceFrame (hg : 0 < g) (D : ℕ) (hD : (D : ℤ) ≤ g)
    {t s : X.Slot} (h : X.adjacent t s) :
    ∃ W : OrientedFatFaceFrame X.box D t s, ∀ j ≠ W.frame.axis,
      g - 2 * (D : ℤ) ≤ W.frame.box.upper j - W.frame.box.lower j :=
  exists_orientedFatFaceFrame_of_contact X.box D g h
    (fun j => ⟨hD.trans (X.box_width hg t j), hD.trans (X.box_width hg s j)⟩)

end ProtectedCohortExterior

end Finite

end ContinuousRectangleTilings

