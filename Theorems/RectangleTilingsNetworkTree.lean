import Theorems.RectangleTilingsNetworkCorridorShell

/-!
# A finite protected network of rooms and straight links

The disjoint primitive boxes have a literal inner network and a
protective shell. Matching profiles provide the face contacts, and
a finite connected room graph assembles those contacts globally.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

structure ProtectedNetworkLayout (V E : Type) (g : ℤ) where
  room : V → HalfOpenLatticeBox 3
  roomCore : V → HalfOpenLatticeBox 3
  arms : V → Finset AnnularRoomIndex
  corridor : E → HalfOpenLatticeBox 3
  corridorCore : E → HalfOpenLatticeBox 3
  axis : E → Fin 3
  left : E → V
  right : E → V
  roomMargins : ∀ v, AnnularRoomMargins (room v) (roomCore v) g
  arms_valid : ∀ v, arms v ⊆ annularRoomArms
  corridorShell : ∀ e, StraightCorridorShell (corridor e) (corridorCore e) (axis e) g
  leftProfile : ∀ e, CorridorRoomProfile (corridor e) (corridorCore e)
    (room (left e)) (roomCore (left e)) (axis e) true
  rightProfile : ∀ e, CorridorRoomProfile (corridor e) (corridorCore e)
    (room (right e)) (roomCore (right e)) (axis e) false
  left_arm : ∀ e, annularArmIndex (axis e) true ∈ arms (left e)
  right_arm : ∀ e, annularArmIndex (axis e) false ∈ arms (right e)
  outer_disjoint : Pairwise fun u v : V ⊕ E =>
    Disjoint ((Sum.elim room corridor u).finsetCells) ((Sum.elim room corridor v).finsetCells)

namespace ProtectedNetworkLayout

variable {V E : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g)

def outerBox : (V ⊕ E) → HalfOpenLatticeBox 3 := Sum.elim L.room L.corridor

def roomAdjacent (v w : V) : Prop :=
  ∃ e, (L.left e = v ∧ L.right e = w) ∨ (L.left e = w ∧ L.right e = v)

theorem roomAdjacent_symm : Symmetric L.roomAdjacent := by
  rintro v w ⟨e, he⟩
  exact ⟨e, he.symm⟩

def ShellChoice : (V ⊕ E) → Type
  | .inl v => AnnularRetainedRoom (L.room v) (L.roomCore v) (L.arms v)
  | .inr e => ↥(annularGridChoices (L.corridor e) (L.corridorCore e))

instance (p : V ⊕ E) : Fintype (L.ShellChoice p) := by
  cases p <;> dsimp [ShellChoice] <;> infer_instance

abbrev ShellSlot := Σ p : V ⊕ E, L.ShellChoice p

def shellBoxAt (p : V ⊕ E) : L.ShellChoice p → HalfOpenLatticeBox 3 :=
  match p with
  | .inl _ => fun c => c.cell
  | .inr e => fun c => annularGridCell (L.corridor e) (L.corridorCore e) c.val

def shellBox (s : L.ShellSlot) : HalfOpenLatticeBox 3 := L.shellBoxAt s.1 s.2

def shellAdj (u v : L.ShellSlot) : Prop := FatRectangularFaceAdjacent g (L.shellBox u) (L.shellBox v)

theorem shellAdj_symm : Symmetric L.shellAdj :=
  fun _ _ h => fatRectangularFaceAdjacent_symm g h

def innerPiece : V ⊕ E → Finset (Site 3)
  | .inl v => roomInnerNetwork (L.room v) (L.roomCore v) (L.arms v)
  | .inr e => (L.corridorCore e).finsetCells

def shellPiece (p : V ⊕ E) : Finset (Site 3) :=
  Finset.univ.biUnion (fun s : L.ShellChoice p => (L.shellBoxAt p s).finsetCells)

private theorem univ_subtype_cell_union {I A : Type*} [DecidableEq A] (s : Finset I) (f : I → Finset A) :
    (Finset.univ : Finset ↥s).biUnion (fun a => f a.val) = s.biUnion f := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, ha⟩ => ⟨a.val, a.property, ha⟩, fun ⟨a, ha, hu⟩ => ⟨⟨a, ha⟩, hu⟩⟩

/-- Exact partition of each primitive on the same literal layout. -/
theorem piece_partition (hg : 0 < g) (p : V ⊕ E) :
    Disjoint (L.shellPiece p) (L.innerPiece p) ∧ L.shellPiece p ∪ L.innerPiece p = (L.outerBox p).finsetCells := by
  cases p with
  | inl v => exact retainedRoom_partition_innerNetwork (L.roomMargins v) hg (L.arms_valid v)
  | inr e =>
    change Disjoint ((Finset.univ : Finset ↥(annularGridChoices (L.corridor e) (L.corridorCore e))).biUnion
      (fun a => (annularGridCell (L.corridor e) (L.corridorCore e) a.val).finsetCells))
      (L.corridorCore e).finsetCells ∧
      ((Finset.univ : Finset ↥(annularGridChoices (L.corridor e) (L.corridorCore e))).biUnion
      (fun a => (annularGridCell (L.corridor e) (L.corridorCore e) a.val).finsetCells)) ∪
        (L.corridorCore e).finsetCells = (L.corridor e).finsetCells
    rw [univ_subtype_cell_union (annularGridChoices (L.corridor e) (L.corridorCore e))
      (fun a => (annularGridCell (L.corridor e) (L.corridorCore e) a).finsetCells)]
    exact (L.corridorShell e).partition hg.le

theorem innerPiece_subset_outer (hg : 0 < g) (p : V ⊕ E) :
    L.innerPiece p ⊆ (L.outerBox p).finsetCells :=
  (L.piece_partition hg p).2 ▸ Finset.subset_union_right

theorem shellPiece_subset_outer (hg : 0 < g) (p : V ⊕ E) :
    L.shellPiece p ⊆ (L.outerBox p).finsetCells :=
  (L.piece_partition hg p).2 ▸ Finset.subset_union_left

theorem shellBox_subset_piece (p : V ⊕ E) (s : L.ShellChoice p) :
    (L.shellBoxAt p s).finsetCells ⊆ L.shellPiece p := by
  intro u hu
  exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hu⟩

theorem shellCell_width (hg : 0 < g) (s : L.ShellSlot) (j : Fin 3) :
    g ≤ (L.shellBox s).upper j - (L.shellBox s).lower j := by
  rcases s with ⟨v | e, s⟩
  · exact AnnularRetainedRoom.cell_width (L.roomMargins v) s j
  · exact (L.corridorShell e).cell_width hg s j

theorem shellBox_pairwiseDisjoint (hg : 0 < g) :
    Pairwise fun a b : L.ShellSlot => Disjoint (L.shellBox a).finsetCells (L.shellBox b).finsetCells := by
  intro a b hab
  rcases a with ⟨p, a⟩
  rcases b with ⟨q, b⟩
  by_cases hpq : p = q
  · subst q
    have hne : a ≠ b := fun he => hab (congrArg (fun x => (⟨p, x⟩ : L.ShellSlot)) he)
    cases p with
    | inl v =>
      have h := AnnularRetainedRoom.pairwiseDisjoint ((L.roomMargins v).nested hg.le) hne
      apply Finset.disjoint_left.mpr
      intro u hu hv
      exact Set.disjoint_left.mp h ((a.cell.mem_finsetCells_iff u).mp hu) ((b.cell.mem_finsetCells_iff u).mp hv)
    | inr e =>
      exact annularGridCells_pairwiseDisjoint ((L.corridorShell e).nested hg.le)
        a.property b.property (fun h => hne (Subtype.ext h))
  · exact (L.outer_disjoint hpq).mono ((L.shellBox_subset_piece p a).trans (L.shellPiece_subset_outer hg p))
      ((L.shellBox_subset_piece q b).trans (L.shellPiece_subset_outer hg q))

theorem shellBox_disjointCells (hg : 0 < g) :
    Pairwise fun a b : L.ShellSlot => Disjoint (L.shellBox a).cells (L.shellBox b).cells := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro u ha hb
  exact Finset.disjoint_left.mp (L.shellBox_pairwiseDisjoint hg hab)
    (((L.shellBox a).mem_finsetCells_iff u).mpr ha) (((L.shellBox b).mem_finsetCells_iff u).mpr hb)

def roomShellSlot (v : V) (c : AnnularRetainedRoom (L.room v) (L.roomCore v) (L.arms v)) : L.ShellSlot :=
  ⟨.inl v, c⟩

def linkShellSlot (e : E) (c : ↥(annularGridChoices (L.corridor e) (L.corridorCore e))) : L.ShellSlot :=
  ⟨.inr e, c⟩

def roomShellRoot (hg : 0 < g) (v : V) : AnnularRetainedRoom (L.room v) (L.roomCore v) (L.arms v) :=
  let h := annularRetainedChoices_nonempty (L.roomMargins v) hg (L.arms_valid v)
  ⟨h.choose, h.choose_spec⟩

private theorem roomShell_path (hg : 0 < g) (v : V)
    (a b : AnnularRetainedRoom (L.room v) (L.roomCore v) (L.arms v)) :
    Relation.ReflTransGen L.shellAdj (L.roomShellSlot v a) (L.roomShellSlot v b) :=
  Relation.ReflTransGen.lift (L.roomShellSlot v) (fun _ _ h =>
    AnnularRetainedRoom.adjacent_fatFace (L.roomMargins v) h)
    (AnnularRetainedRoom.connected (L.roomMargins v) hg (L.arms_valid v) a b)

private theorem linkShell_nonempty (hg : 0 < g) (e : E) :
    (annularGridChoices (L.corridor e) (L.corridorCore e)).Nonempty := by
  apply Finset.card_pos.mp
  rw [(L.corridorShell e).choices_card hg]
  decide

private theorem roomShell_to_link (hg : 0 < g) (e : E)
    (c : ↥(annularGridChoices (L.corridor e) (L.corridorCore e))) :
    Relation.ReflTransGen L.shellAdj
      (L.roomShellSlot (L.left e) (L.roomShellRoot hg (L.left e))) (L.linkShellSlot e c) := by
  obtain ⟨d, _, hf, _⟩ := (L.leftProfile e).attach_retained_ring (L.corridorShell e)
    (L.roomMargins (L.left e)) hg (L.arms_valid (L.left e)) c
  exact (L.roomShell_path hg (L.left e) _ d).tail hf

private theorem roomShell_roots_along_link (hg : 0 < g) (e : E) :
    Relation.ReflTransGen L.shellAdj (L.roomShellSlot (L.left e) (L.roomShellRoot hg (L.left e)))
      (L.roomShellSlot (L.right e) (L.roomShellRoot hg (L.right e))) := by
  let h := L.linkShell_nonempty hg e
  let c : ↥(annularGridChoices (L.corridor e) (L.corridorCore e)) := ⟨h.choose, h.choose_spec⟩
  obtain ⟨d, _, hf, _⟩ := (L.rightProfile e).attach_retained_ring (L.corridorShell e)
    (L.roomMargins (L.right e)) hg (L.arms_valid (L.right e)) c
  have hF : L.shellAdj (L.roomShellSlot (L.right e) d) (L.linkShellSlot e c) := hf
  exact ((L.roomShell_to_link hg e c).tail (L.shellAdj_symm hF)).trans
    (L.roomShell_path hg (L.right e) d _)

/-- A connected abstract room graph gives a connected physical shell.
Every abstract link is replaced by actual fat contacts, even when all
six arms at a room are open. -/
theorem shell_connected (hg : 0 < g) (v₀ : V)
    (hconn : ∀ v, Relation.ReflTransGen L.roomAdjacent v₀ v) :
    ∀ s : L.ShellSlot,
      Relation.ReflTransGen L.shellAdj (L.roomShellSlot v₀ (L.roomShellRoot hg v₀)) s := by
  let r (v : V) := L.roomShellSlot v (L.roomShellRoot hg v)
  have hEdge {v w : V} (h : L.roomAdjacent v w) :
      Relation.ReflTransGen L.shellAdj (r v) (r w) := by
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact L.roomShell_roots_along_link hg e
    · exact Relation.ReflTransGen.symmetric L.shellAdj_symm (L.roomShell_roots_along_link hg e)
  have hRoom (v : V) : Relation.ReflTransGen L.shellAdj (r v₀) (r v) := by
    induction hconn v with
    | refl => exact .refl
    | tail _ hEdge' ih => exact ih.trans (hEdge hEdge')
  rintro ⟨v | e, s⟩
  · exact (hRoom v).trans (L.roomShell_path hg v _ s)
  · exact (hRoom (L.left e)).trans (L.roomShell_to_link hg e s)

def InnerChoice : (V ⊕ E) → Type
  | .inl v => Option ↥(L.arms v)
  | .inr _ => Unit

instance (p : V ⊕ E) : Fintype (L.InnerChoice p) := by
  cases p <;> dsimp [InnerChoice] <;> infer_instance

abbrev InnerSlot := Σ p : V ⊕ E, L.InnerChoice p

def innerBoxAt (p : V ⊕ E) : L.InnerChoice p → HalfOpenLatticeBox 3 :=
  match p with
  | .inl v => fun c => match c with
    | none => L.roomCore v
    | some a => annularGridCell (L.room v) (L.roomCore v) a.val
  | .inr e => fun _ => L.corridorCore e

def innerBox (s : L.InnerSlot) : HalfOpenLatticeBox 3 := L.innerBoxAt s.1 s.2

theorem innerPiece_eq_biUnion (p : V ⊕ E) :
    L.innerPiece p = Finset.univ.biUnion (fun a : L.InnerChoice p => (L.innerBoxAt p a).finsetCells) := by
  cases p with
  | inl v =>
    change roomInnerNetwork (L.room v) (L.roomCore v) (L.arms v) =
      (Finset.univ : Finset (Option ↥(L.arms v))).biUnion (fun a => (L.innerBoxAt (.inl v) a).finsetCells)
    ext u
    simp only [roomInnerNetwork, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (hu | ⟨c, hc, hu⟩)
      · exact ⟨none, hu⟩
      · exact ⟨some ⟨c, hc⟩, hu⟩
    · rintro ⟨c | c, hu⟩
      · exact Or.inl hu
      · exact Or.inr ⟨c.val, c.property, hu⟩
  | inr e =>
    change (L.corridorCore e).finsetCells =
      (Finset.univ : Finset Unit).biUnion (fun _ => (L.corridorCore e).finsetCells)
    simp

theorem innerBox_subset_piece (p : V ⊕ E) (s : L.InnerChoice p) :
    (L.innerBoxAt p s).finsetCells ⊆ L.innerPiece p := by
  rw [L.innerPiece_eq_biUnion p]
  intro u hu
  exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hu⟩

private theorem arm_disjoint_centre (hg : 0 < g) (v : V) (a : ↥(L.arms v)) :
    Disjoint (annularGridCell (L.room v) (L.roomCore v) a.val).finsetCells (L.roomCore v).finsetCells := by
  have ha := annularRoomArms_subset_choices (L.roomMargins v) hg (L.arms_valid v a.property)
  apply Finset.disjoint_left.mpr
  intro u hu hc
  have h : u ∈ (annularGridChoices (L.room v) (L.roomCore v)).biUnion
      (fun c => (annularGridCell (L.room v) (L.roomCore v) c).finsetCells) :=
    Finset.mem_biUnion.mpr ⟨a.val, ha, hu⟩
  rw [annularGridCells_cover ((L.roomMargins v).nested hg.le)] at h
  exact (Finset.mem_sdiff.mp h).2 hc

theorem innerBox_pairwiseDisjoint (hg : 0 < g) :
    Pairwise fun a b : L.InnerSlot => Disjoint (L.innerBox a).finsetCells (L.innerBox b).finsetCells := by
  intro a b hab
  rcases a with ⟨p, a⟩
  rcases b with ⟨q, b⟩
  by_cases hpq : p = q
  · subst q
    have hne : a ≠ b := fun he => hab (congrArg (fun x => (⟨p, x⟩ : L.InnerSlot)) he)
    cases p with
    | inr e =>
      change Unit at a b
      exact (hne (Subsingleton.elim a b)).elim
    | inl v =>
      change Option ↥(L.arms v) at a b
      rcases a with a | a <;> rcases b with b | b
      · exact (hne rfl).elim
      · exact (L.arm_disjoint_centre hg v b).symm
      · exact L.arm_disjoint_centre hg v a
      · have hArms := (L.arms_valid v).trans (annularRoomArms_subset_choices (L.roomMargins v) hg)
        exact annularGridCells_pairwiseDisjoint ((L.roomMargins v).nested hg.le)
          (hArms a.property) (hArms b.property) (fun he => hne (congrArg some (Subtype.ext he)))
  · exact (L.outer_disjoint hpq).mono ((L.innerBox_subset_piece p a).trans (L.innerPiece_subset_outer hg p))
      ((L.innerBox_subset_piece q b).trans (L.innerPiece_subset_outer hg q))

theorem innerCell_width (s : L.InnerSlot) (j : Fin 3) :
    g ≤ (L.innerBox s).upper j - (L.innerBox s).lower j := by
  rcases s with ⟨v | e, s⟩
  · change Option ↥(L.arms v) at s
    cases s with
    | none => exact L.roomMargins v j none
    | some a => exact L.roomMargins v j (a.val j)
  · have G := L.corridorShell e
    by_cases hj : j = L.axis e
    · subst j
      change g ≤ (L.corridorCore e).upper (L.axis e) - (L.corridorCore e).lower (L.axis e)
      rw [G.lower_end, G.upper_end]
      exact G.length
    · exact G.transverse j hj none

theorem innerCell_two_periodicSides (M : ℕ)
    (hRoom : ∀ v j, (M : ℤ) ∣ (L.roomCore v).upper j - (L.roomCore v).lower j)
    (hLink : ∀ e j, j ≠ L.axis e → (M : ℤ) ∣ (L.corridorCore e).upper j - (L.corridorCore e).lower j)
    (s : L.InnerSlot) :
    ∃ free : Fin 3, ∀ j ≠ free, (M : ℤ) ∣ (L.innerBox s).upper j - (L.innerBox s).lower j := by
  rcases s with ⟨v | e, s⟩
  · change Option ↥(L.arms v) at s
    cases s with
    | none => exact ⟨0, fun j _ => hRoom v j⟩
    | some a =>
      obtain ⟨i, side, ha⟩ := mem_annularRoomArms.mp (L.arms_valid v a.property)
      refine ⟨i, fun j hj => ?_⟩
      change (M : ℤ) ∣ (annularGridInterval (L.room v) (L.roomCore v) j (a.val j)).2 -
        (annularGridInterval (L.room v) (L.roomCore v) j (a.val j)).1
      rw [ha]
      simpa only [annularArmIndex, Function.update_of_ne hj, annularGridInterval] using hRoom v j
  · exact ⟨L.axis e, fun j hj => hLink e j hj⟩

def roomCoreSlot (v : V) : L.InnerSlot := ⟨.inl v, none⟩

def roomArmSlot (v : V) (c : ↥(L.arms v)) : L.InnerSlot := ⟨.inl v, some c⟩

def linkCoreSlot (e : E) : L.InnerSlot := ⟨.inr e, ()⟩

def innerAdj (a b : L.InnerSlot) : Prop := FatRectangularFaceAdjacent g (L.innerBox a) (L.innerBox b)

private theorem innerAdj_symm : Symmetric L.innerAdj :=
  fun _ _ h => fatRectangularFaceAdjacent_symm g h

theorem centre_attaches_arm (v : V) (c : ↥(L.arms v)) :
    L.innerAdj (L.roomCoreSlot v) (L.roomArmSlot v c) := by
  obtain ⟨i, s, h⟩ := mem_annularRoomArms.mp (L.arms_valid v c.property)
  change FatRectangularFaceAdjacent g (L.roomCore v) (annularGridCell (L.room v) (L.roomCore v) c.val)
  rw [h]
  exact annularArm_attaches_roomCore (L.roomMargins v) i s

private theorem inner_room_cores_along_link (e : E) :
    Relation.ReflTransGen L.innerAdj (L.roomCoreSlot (L.left e)) (L.roomCoreSlot (L.right e)) := by
  let a : ↥(L.arms (L.left e)) := ⟨annularArmIndex (L.axis e) true, L.left_arm e⟩
  let b : ↥(L.arms (L.right e)) := ⟨annularArmIndex (L.axis e) false, L.right_arm e⟩
  have ha : L.innerAdj (L.roomArmSlot (L.left e) a) (L.linkCoreSlot e) :=
    (L.leftProfile e).attach_inner_arm (L.corridorShell e)
  have hb : L.innerAdj (L.roomArmSlot (L.right e) b) (L.linkCoreSlot e) :=
    (L.rightProfile e).attach_inner_arm (L.corridorShell e)
  exact (((Relation.ReflTransGen.single (L.centre_attaches_arm _ a)).tail ha).tail
    (L.innerAdj_symm hb)).tail (L.innerAdj_symm (L.centre_attaches_arm _ b))

/-- The actual core rooms, open arms, and inner corridors also form
a connected fat cell complex. -/
theorem inner_connected (v₀ : V) (hconn : ∀ v, Relation.ReflTransGen L.roomAdjacent v₀ v) :
    ∀ s : L.InnerSlot, Relation.ReflTransGen L.innerAdj (L.roomCoreSlot v₀) s := by
  have hEdge {v w : V} (h : L.roomAdjacent v w) :
      Relation.ReflTransGen L.innerAdj (L.roomCoreSlot v) (L.roomCoreSlot w) := by
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact L.inner_room_cores_along_link e
    · exact Relation.ReflTransGen.symmetric L.innerAdj_symm (L.inner_room_cores_along_link e)
  have hRoom (v : V) : Relation.ReflTransGen L.innerAdj (L.roomCoreSlot v₀) (L.roomCoreSlot v) := by
    induction hconn v with
    | refl => exact .refl
    | tail _ he ih => exact ih.trans (hEdge he)
  rintro ⟨v | e, a⟩
  · change Option ↥(L.arms v) at a
    cases a with
    | none => exact hRoom v
    | some a => exact (hRoom v).tail (L.centre_attaches_arm v a)
  · change Unit at a
    cases a
    let a : ↥(L.arms (L.left e)) := ⟨annularArmIndex (L.axis e) true, L.left_arm e⟩
    have hf : L.innerAdj (L.roomArmSlot (L.left e) a) (L.linkCoreSlot e) :=
      (L.leftProfile e).attach_inner_arm (L.corridorShell e)
    exact ((hRoom (L.left e)).tail (L.centre_attaches_arm _ a)).tail hf

section Finite

variable [Fintype V] [Fintype E]

def arena : Finset (Site 3) :=
  Finset.univ.biUnion (fun p : V ⊕ E => (L.outerBox p).finsetCells)

def innerNetwork : Finset (Site 3) := Finset.univ.biUnion L.innerPiece

def outerShell : Finset (Site 3) :=
  Finset.univ.biUnion (fun s : L.ShellSlot => (L.shellBox s).finsetCells)

private theorem biUnion_univ_sigma {I A : Type*} {S : I → Type*}
    [Fintype I] [∀ i, Fintype (S i)] [DecidableEq A] (F : (Σ i, S i) → Finset A) :
    Finset.univ.biUnion F = Finset.univ.biUnion (fun i => Finset.univ.biUnion (fun s => F ⟨i, s⟩)) := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨i, s⟩, h⟩ => ⟨i, s, h⟩, fun ⟨i, s, h⟩ => ⟨⟨i, s⟩, h⟩⟩

theorem outerShell_eq_biUnion : L.outerShell = Finset.univ.biUnion L.shellPiece :=
  biUnion_univ_sigma _

theorem innerNetwork_eq_biUnion :
    L.innerNetwork = Finset.univ.biUnion (fun s : L.InnerSlot => (L.innerBox s).finsetCells) := by
  symm
  rw [biUnion_univ_sigma]
  apply Finset.biUnion_congr rfl
  intro p _
  exact (L.innerPiece_eq_biUnion p).symm

/-- All local exclusions glue exactly. In particular the shell is the
literal finite exterior of the inner network within this arena. -/
theorem partition (hg : 0 < g) :
    Disjoint L.outerShell L.innerNetwork ∧ L.outerShell ∪ L.innerNetwork = L.arena := by
  rw [L.outerShell_eq_biUnion]
  constructor
  · apply Finset.disjoint_left.mpr
    intro u ha hb
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hb
    by_cases he : a = b
    · subst b
      exact Finset.disjoint_left.mp (L.piece_partition hg a).1 ha hb
    · exact Finset.disjoint_left.mp (L.outer_disjoint he)
        (L.shellPiece_subset_outer hg a ha) (L.innerPiece_subset_outer hg b hb)
  · ext u
    simp only [arena, innerNetwork, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      · exact ⟨a, L.shellPiece_subset_outer hg a ha⟩
      · exact ⟨a, L.innerPiece_subset_outer hg a ha⟩
    · rintro ⟨a, ha⟩
      rw [← (L.piece_partition hg a).2, Finset.mem_union] at ha
      exact ha.imp (fun h => ⟨a, h⟩) (fun h => ⟨a, h⟩)

theorem outerShell_eq_sdiff (hg : 0 < g) : L.outerShell = L.arena \ L.innerNetwork := by
  have h := L.partition hg
  rw [← h.2, Finset.union_sdiff_cancel_right h.1]

theorem shellSlot_card_le (hg : 0 < g) :
    Fintype.card L.ShellSlot ≤ 26 * Fintype.card V + 8 * Fintype.card E := by
  rw [Fintype.card_sigma, Fintype.sum_sum_type]
  have hV : ∀ v : V, Fintype.card (L.ShellChoice (.inl v)) ≤ 26 := by
    intro v
    change Fintype.card ↥(annularRetainedChoices (L.room v) (L.roomCore v) (L.arms v)) ≤ 26
    rw [Fintype.card_coe]
    exact annularRetainedChoices_card_le (L.roomMargins v) hg (L.arms v) (L.arms_valid v)
  have hE : ∀ e : E, Fintype.card (L.ShellChoice (.inr e)) = 8 := by
    intro e
    change Fintype.card ↥(annularGridChoices (L.corridor e) (L.corridorCore e)) = 8
    rw [Fintype.card_coe]
    exact (L.corridorShell e).choices_card hg
  calc
    _ ≤ (∑ _ : V, 26) + (∑ _ : E, 8) :=
        add_le_add (Finset.sum_le_sum (fun v _ => hV v)) (Finset.sum_le_sum (fun e _ => (hE e).le))
    _ = _ := by simp [Nat.mul_comm]

theorem innerSlot_card_le :
    Fintype.card L.InnerSlot ≤ 7 * Fintype.card V + Fintype.card E := by
  rw [Fintype.card_sigma, Fintype.sum_sum_type]
  have hv (v : V) : Fintype.card (L.InnerChoice (.inl v)) ≤ 7 := by
    change Fintype.card (Option ↥(L.arms v)) ≤ 7
    rw [Fintype.card_option, Fintype.card_coe]
    have h := Finset.card_le_card (L.arms_valid v)
    rw [annularRoomArms_card] at h
    omega
  have he (e : E) : Fintype.card (L.InnerChoice (.inr e)) = 1 := by
    change Fintype.card Unit = 1
    simp
  calc
    _ ≤ (∑ _ : V, 7) + (∑ _ : E, 1) :=
      add_le_add (Finset.sum_le_sum (fun v _ => hv v)) (Finset.sum_le_sum (fun e _ => (he e).le))
    _ = _ := by simp [Nat.mul_comm]

end Finite

/-- Actual fat face frames for any shell adjacency, with capacity
obtained by trimming just two literal strip depths from the overlap. -/
theorem shell_faceFrame (hg : 0 < g) (D : ℕ) (hD : (D : ℤ) ≤ g)
    {u v : L.ShellSlot} (h : L.shellAdj u v) :
    ∃ F : OrientedFatFaceFrame L.shellBox D u v, ∀ j ≠ F.frame.axis,
      g - 2 * (D : ℤ) ≤ F.frame.box.upper j - F.frame.box.lower j :=
  exists_orientedFatFaceFrame_of_contact L.shellBox D g h
    (fun j => ⟨hD.trans (L.shellCell_width hg u j), hD.trans (L.shellCell_width hg v j)⟩)

end ProtectedNetworkLayout

/-- Tile the full inner network over one sufficiently long literal
prefix without requiring that prefix height to be period-divisible. -/
theorem TwoAxisCondition.exists_positiveFiniteNetworkPrefix {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) : ∃ C : ℕ, 0 < C ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] {g : ℤ} (L : ProtectedNetworkLayout V E g),
        (C : ℤ) ≤ g → ∀ M : ℕ,
        (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) →
        (∀ v j, (M : ℤ) ∣ (L.roomCore v).upper j - (L.roomCore v).lower j) →
        (∀ e j, j ≠ L.axis e → (M : ℤ) ∣ (L.corridorCore e).upper j - (L.corridorCore e).lower j) →
        ∀ (transport : Fin 4) (start : ℤ) (front : ℕ), C ≤ front →
          FiniteRegionTiling P (extrudedRegion transport start front L.innerNetwork) := by
  obtain ⟨C, hC, hFill⟩ := hP.exists_networkPrefixCells_threshold_four
  have hC' : (0 : ℤ) < C := by exact_mod_cast hC
  refine ⟨C, hC, ?_⟩
  intro V E _ _ g L hg M hM hr he i start front hfront
  rw [L.innerNetwork_eq_biUnion]
  exact hFill M hM i Finset.univ L.innerBox start front hfront
    (fun _ _ _ _ hne => L.innerBox_pairwiseDisjoint (hC'.trans_le hg) hne)
    (fun c _ j => hg.trans (L.innerCell_width c j))
    (fun c _ => L.innerCell_two_periodicSides M hr he c)

end ContinuousRectangleTilings
