import Theorems.RectangleTilingsAnnularGrid
import Theorems.RectangleTilingsPrivateCorridorBoxes
import Theorems.RectangleTilingsFatComplexRouting

/-!
# Annular room shells with removed face arms

The 3-by-3-by-3 partition leaves an edge-and-corner scaffold.
Any retained arm attaches to this scaffold. Every step crosses a full
transverse face of the literal half-open cells.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

abbrev AnnularRoomIndex := Fin 3 → Option Bool

def annularArmIndex (i : Fin 3) (side : Bool) : AnnularRoomIndex :=
  Function.update (fun _ => none) i (some side)

def annularRoomArms : Finset AnnularRoomIndex :=
  (Finset.univ : Finset (Fin 3 × Bool)).image (fun p => annularArmIndex p.1 p.2)

theorem mem_annularRoomArms {c : AnnularRoomIndex} :
    c ∈ annularRoomArms ↔ ∃ i side, c = annularArmIndex i side := by
  simp only [annularRoomArms, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.1, p.2, hp.symm⟩
  · rintro ⟨i, side, rfl⟩
    exact ⟨(i, side), rfl⟩

theorem annularRoomArms_card : annularRoomArms.card = 6 := by
  unfold annularRoomArms
  rw [Finset.card_image_of_injective]
  · simp
  · intro p q h
    have hi : p.1 = q.1 := by
      by_contra hne
      have hp := congrFun h p.1
      simp [annularArmIndex, Function.update_of_ne hne] at hp
    have hb := congrFun h p.1
    have hp : annularArmIndex p.1 p.2 p.1 = some p.2 := by simp [annularArmIndex]
    have hq : annularArmIndex q.1 q.2 p.1 = some q.2 := by rw [hi]; simp [annularArmIndex]
    exact Prod.ext hi (Option.some.inj (hp.symm.trans (hb.trans hq)))

def annularRetainedChoices (outer inner : HalfOpenLatticeBox 3)
    (removed : Finset AnnularRoomIndex) : Finset AnnularRoomIndex :=
  annularGridChoices outer inner \ removed

abbrev AnnularRetainedRoom (outer inner : HalfOpenLatticeBox 3)
    (removed : Finset AnnularRoomIndex) := ↥(annularRetainedChoices outer inner removed)

def annularRetainedAdjacent (outer inner : HalfOpenLatticeBox 3)
    (removed : Finset AnnularRoomIndex) (u v : AnnularRoomIndex) : Prop :=
  (u ∈ annularRetainedChoices outer inner removed ∧ v ∈ annularRetainedChoices outer inner removed) ∧
    AnnularGridAdjacent outer inner u v

theorem annularRetainedAdjacent_symm (outer inner : HalfOpenLatticeBox 3)
    (removed : Finset AnnularRoomIndex) : Symmetric (annularRetainedAdjacent outer inner removed) := by
  rintro u v ⟨⟨hu, hv⟩, h⟩
  exact ⟨⟨hv, hu⟩, annularGridAdjacent_symm outer inner h⟩

abbrev AnnularRoomMargins (outer inner : HalfOpenLatticeBox 3) (g : ℤ) : Prop :=
  ∀ i c, g ≤ (annularGridInterval outer inner i c).2 - (annularGridInterval outer inner i c).1

theorem AnnularRoomMargins.nested {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 ≤ g) : inner.IsNestedIn outer := by
  intro i
  have h₁ := hfat i (some false)
  have h₂ := hfat i none
  have h₃ := hfat i (some true)
  simp only [annularGridInterval] at h₁ h₂ h₃
  omega

private theorem two_active_not_arm {c : AnnularRoomIndex} (i j : Fin 3) (hij : i ≠ j)
    (hi : c i ≠ none) (hj : c j ≠ none) :
    c ∉ annularRoomArms := by
  intro hc
  obtain ⟨k, b, rfl⟩ := mem_annularRoomArms.mp hc
  by_cases hik : i = k
  · subst k
    exact hj (by simp [annularArmIndex, Function.update_of_ne hij.symm])
  · exact hi (by simp [annularArmIndex, Function.update_of_ne hik])

private theorem room_valid_of_active {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g) {c : AnnularRoomIndex}
    (h : ∃ i, c i ≠ none) : AnnularGridValid outer inner c := by
  refine ⟨fun i => ?_, h⟩
  have hi := hfat i (c i)
  change (annularGridInterval outer inner i (c i)).1 < (annularGridInterval outer inner i (c i)).2
  omega

private theorem room_mem_of_two_active {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g) {removed : Finset AnnularRoomIndex}
    (hremoved : removed ⊆ annularRoomArms) {c : AnnularRoomIndex}
    (i j : Fin 3) (hij : i ≠ j) (hi : c i ≠ none) (hj : c j ≠ none) :
    c ∈ annularRetainedChoices outer inner removed := by
  exact Finset.mem_sdiff.mpr ⟨(mem_annularGridChoices outer inner c).mpr
    (room_valid_of_active hfat hg ⟨i, hi⟩), fun h => two_active_not_arm i j hij hi hj (hremoved h)⟩

private theorem room_add_coordinate {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g)
    {removed : Finset AnnularRoomIndex} (hremoved : removed ⊆ annularRoomArms)
    {c : AnnularRoomIndex} (hc : c ∈ annularRetainedChoices outer inner removed)
    (i : Fin 3) (hi : c i = none) (b : Bool) :
    annularRetainedAdjacent outer inner removed c (Function.update c i (some b)) := by
  have hc' := (mem_annularGridChoices outer inner c).mp (Finset.mem_sdiff.mp hc).1
  obtain ⟨j, hj⟩ := hc'.2
  have hji : j ≠ i := fun he => hj (he ▸ hi)
  have hNew : Function.update c i (some b) ∈ annularRetainedChoices outer inner removed :=
    room_mem_of_two_active hfat hg hremoved i j hji.symm
      (by simp) (by simpa only [Function.update_of_ne hji] using hj)
  exact ⟨⟨hc, hNew⟩, hc', (mem_annularGridChoices outer inner _).mp (Finset.mem_sdiff.mp hNew).1,
    i, Or.inl ⟨hi, by simp⟩, fun j hj' => (Function.update_of_ne hj' _ _).symm⟩

private def room_corner (c : AnnularRoomIndex) : AnnularRoomIndex :=
  fun i => some ((c i).getD false)

private theorem room_path_to_corner {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g)
    {removed : Finset AnnularRoomIndex} (hremoved : removed ⊆ annularRoomArms)
    (c : AnnularRoomIndex) (hc : c ∈ annularRetainedChoices outer inner removed) :
    Relation.ReflTransGen (annularRetainedAdjacent outer inner removed) c (room_corner c) := by
  let mask (S : Finset (Fin 3)) (j : Fin 3) := if j ∈ S then room_corner c j else c j
  have hReach (S : Finset (Fin 3)) :
      mask S ∈ annularRetainedChoices outer inner removed ∧
        Relation.ReflTransGen (annularRetainedAdjacent outer inner removed) c (mask S) := by
    induction S using Finset.induction_on with
    | empty =>
      have h : mask ∅ = c := by funext j; simp [mask]
      rw [h]
      exact ⟨hc, .refl⟩
    | @insert i S hi ih =>
      have hUpdate : mask (insert i S) = Function.update (mask S) i (room_corner c i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [mask]
        · simp [mask, Finset.mem_insert, hj]
      rw [hUpdate]
      have hmask : mask S i = c i := by simp [mask, hi]
      cases hci : c i with
      | none =>
        have hStep := room_add_coordinate hfat hg hremoved ih.1 i (hmask.trans hci) false
        have hc0 : room_corner c i = some false := by simp [room_corner, hci]
        rw [hc0]
        exact ⟨hStep.1.2, ih.2.tail hStep⟩
      | some b =>
        have he : room_corner c i = mask S i := by simp [room_corner, hci, hmask]
        rw [he, Function.update_eq_self]
        exact ih
  have hu : mask Finset.univ = room_corner c := by funext j; simp [mask]
  exact hu ▸ (hReach Finset.univ).2

private theorem two_other_room_axes (i : Fin 3) :
    ∃ j k : Fin 3, j ≠ k ∧ j ≠ i ∧ k ≠ i := by
  fin_cases i
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private theorem room_corners_connected {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g)
    {removed : Finset AnnularRoomIndex} (hremoved : removed ⊆ annularRoomArms)
    (c e : AnnularRoomIndex) (hc : ∀ j, c j ≠ none) (he : ∀ j, e j ≠ none) :
    Relation.ReflTransGen (annularRetainedAdjacent outer inner removed) c e := by
  let mask (S : Finset (Fin 3)) (j : Fin 3) := if j ∈ S then e j else c j
  have hActive (S : Finset (Fin 3)) (j : Fin 3) : mask S j ≠ none := by
    unfold mask
    split
    · exact he j
    · exact hc j
  have hReach (S : Finset (Fin 3)) :
      Relation.ReflTransGen (annularRetainedAdjacent outer inner removed) c (mask S) := by
    induction S using Finset.induction_on with
    | empty =>
      have h : mask ∅ = c := by funext j; simp [mask]
      rw [h]
    | @insert i S hi ih =>
      let bridge := Function.update (mask S) i none
      have hb : bridge i = none := Function.update_self ..
      obtain ⟨j, k, hjk, hji, hki⟩ := two_other_room_axes i
      have hBridge : bridge ∈ annularRetainedChoices outer inner removed :=
        room_mem_of_two_active hfat hg hremoved j k hjk
          (by simpa only [bridge, Function.update_of_ne hji] using hActive S j)
          (by simpa only [bridge, Function.update_of_ne hki] using hActive S k)
      obtain ⟨b, hb'⟩ : ∃ b, mask S i = some b := by
        cases h : mask S i with
        | none => exact (hActive S i h).elim
        | some b => exact ⟨b, rfl⟩
      obtain ⟨a, ha⟩ : ∃ a, e i = some a := by
        cases h : e i with
        | none => exact (he i h).elim
        | some a => exact ⟨a, rfl⟩
      have hPre : Function.update bridge i (some b) = mask S := by
        funext l
        by_cases hl : l = i
        · subst l; simp [hb']
        · simp [bridge, Function.update_of_ne hl]
      have hPost : Function.update bridge i (some a) = mask (insert i S) := by
        funext l
        by_cases hl : l = i
        · subst l; simp [mask, ha]
        · simp [bridge, mask, Finset.mem_insert, hl]
      have h₁ := room_add_coordinate hfat hg hremoved hBridge i hb b
      have h₂ := room_add_coordinate hfat hg hremoved hBridge i hb a
      rw [hPre] at h₁
      rw [hPost] at h₂
      exact (ih.tail (annularRetainedAdjacent_symm outer inner removed h₁)).tail h₂
  have hu : mask Finset.univ = e := by funext j; simp [mask]
  exact hu ▸ hReach Finset.univ

/-- Removing any subset of the face-centre arms preserves the
face-neighbour graph of all remaining literal cells. -/
theorem annularRetained_connected {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g)
    {removed : Finset AnnularRoomIndex} (hremoved : removed ⊆ annularRoomArms)
    {c e : AnnularRoomIndex} (hc : c ∈ annularRetainedChoices outer inner removed)
    (he : e ∈ annularRetainedChoices outer inner removed) :
    Relation.ReflTransGen (annularRetainedAdjacent outer inner removed) c e := by
  have h1 := room_path_to_corner hfat hg hremoved c hc
  have h2 := room_path_to_corner hfat hg hremoved e he
  have h3 := room_corners_connected hfat hg hremoved (room_corner c) (room_corner e)
    (by simp [room_corner]) (by simp [room_corner])
  exact (h1.trans h3).trans
    (Relation.ReflTransGen.symmetric (annularRetainedAdjacent_symm outer inner removed) h2)

/-- On the border grid every fat noncentral choice is a shell cell. -/
theorem annularGridChoices_eq_erase_centre {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g) :
    annularGridChoices outer inner =
      (Finset.univ : Finset AnnularRoomIndex).erase (fun _ => none) := by
  classical
  ext c
  rw [mem_annularGridChoices, Finset.mem_erase]
  constructor
  · intro hc
    obtain ⟨i, hi⟩ := hc.2
    exact ⟨fun he => hi (congrFun he i), Finset.mem_univ _⟩
  · rintro ⟨hc, _⟩
    apply room_valid_of_active hfat hg
    by_contra! hn
    exact hc (funext hn)

theorem annularRoomArms_subset_choices {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g) :
    annularRoomArms ⊆ annularGridChoices outer inner := by
  intro c hc
  obtain ⟨i, s, rfl⟩ := mem_annularRoomArms.mp hc
  exact (mem_annularGridChoices outer inner _).mpr (room_valid_of_active hfat hg
    ⟨i, by simp [annularArmIndex]⟩)

/-- Exactly the listed face arms are removed from the 26 shell cells. -/
theorem annularRetainedChoices_card {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g)
    (removed : Finset AnnularRoomIndex) (hremoved : removed ⊆ annularRoomArms) :
    (annularRetainedChoices outer inner removed).card = 26 - removed.card := by
  classical
  unfold annularRetainedChoices
  rw [Finset.card_sdiff_of_subset (hremoved.trans (annularRoomArms_subset_choices hfat hg)),
    annularGridChoices_eq_erase_centre hfat hg, Finset.card_erase_of_mem (Finset.mem_univ _)]
  norm_num [Fintype.card_pi]

theorem annularRetainedChoices_card_le {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g)
    (removed : Finset AnnularRoomIndex) (hremoved : removed ⊆ annularRoomArms) :
    (annularRetainedChoices outer inner removed).card ≤ 26 := by
  rw [annularRetainedChoices_card hfat hg removed hremoved]
  exact Nat.sub_le _ _

theorem annularRetainedChoices_nonempty {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g)
    {removed : Finset AnnularRoomIndex} (hremoved : removed ⊆ annularRoomArms) :
    (annularRetainedChoices outer inner removed).Nonempty := by
  refine ⟨fun _ => some false, room_mem_of_two_active hfat hg hremoved 0 1 (by decide) ?_ ?_⟩
  · simp
  · simp

theorem annularRetainedCells_cover {outer inner : HalfOpenLatticeBox 3}
    (hnest : inner.IsNestedIn outer) {removed : Finset AnnularRoomIndex}
    (hremoved : removed ⊆ annularGridChoices outer inner) :
    (annularRetainedChoices outer inner removed).biUnion
        (fun c => (annularGridCell outer inner c).finsetCells) =
      (outer.finsetCells \ inner.finsetCells) \
        removed.biUnion (fun c => (annularGridCell outer inner c).finsetCells) := by
  classical
  rw [← annularGridCells_cover hnest]
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_sdiff, annularRetainedChoices]
  constructor
  · rintro ⟨c, ⟨hc, hc'⟩, hz⟩
    refine ⟨⟨c, hc, hz⟩, ?_⟩
    rintro ⟨e, he, hze⟩
    by_cases h : c = e
    · exact hc' (h.symm ▸ he)
    · exact Finset.disjoint_left.mp (annularGridCells_pairwiseDisjoint hnest hc (hremoved he) h) hz hze
  · rintro ⟨⟨c, hc, hz⟩, hr⟩
    exact ⟨c, ⟨hc, fun h => hr ⟨c, h, hz⟩⟩, hz⟩

namespace AnnularRetainedRoom

variable {outer inner : HalfOpenLatticeBox 3} {removed : Finset AnnularRoomIndex}

def cell (u : AnnularRetainedRoom outer inner removed) : HalfOpenLatticeBox 3 :=
  annularGridCell outer inner u.val

def Adjacent (u v : AnnularRetainedRoom outer inner removed) : Prop :=
  AnnularGridAdjacent outer inner u.val v.val

theorem adjacent_symm : Symmetric (@Adjacent outer inner removed) :=
  fun _ _ h => annularGridAdjacent_symm outer inner h

private theorem lift_path {u v : AnnularRoomIndex}
    (h : Relation.ReflTransGen (annularRetainedAdjacent outer inner removed) u v) :
    ∀ (hu : u ∈ annularRetainedChoices outer inner removed)
      (hv : v ∈ annularRetainedChoices outer inner removed),
      Relation.ReflTransGen (@Adjacent outer inner removed) ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction h with
  | refl =>
    intro _ _
    exact .refl
  | tail _ hE ih =>
    intro hu _
    exact (ih hu hE.1.1).tail hE.2

theorem connected {g : ℤ} (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g)
    (hremoved : removed ⊆ annularRoomArms) (u v : AnnularRetainedRoom outer inner removed) :
    Relation.ReflTransGen (@Adjacent outer inner removed) u v :=
  lift_path (annularRetained_connected hfat hg hremoved u.property v.property) u.property v.property

theorem pairwiseDisjoint (hnest : inner.IsNestedIn outer) :
    Pairwise fun u v : AnnularRetainedRoom outer inner removed => Disjoint u.cell.cells v.cell.cells := by
  intro u v hne
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hD := annularGridCells_pairwiseDisjoint hnest
    (Finset.mem_sdiff.mp u.property).1 (Finset.mem_sdiff.mp v.property).1
    (fun he => hne (Subtype.ext he))
  exact Finset.disjoint_left.mp hD
    ((u.cell.mem_finsetCells_iff z).mpr hz) ((v.cell.mem_finsetCells_iff z).mpr hz')

theorem cell_width {g : ℤ} (hfat : AnnularRoomMargins outer inner g)
    (u : AnnularRetainedRoom outer inner removed) (i : Fin 3) :
    g ≤ u.cell.upper i - u.cell.lower i := hfat i (u.val i)

/-- The common side spans the full transverse intervals on both cells. -/
theorem adjacent_fullFace {g : ℤ} (hfat : AnnularRoomMargins outer inner g)
    {u v : AnnularRetainedRoom outer inner removed} (h : u.Adjacent v) :
    ∃ i, (u.cell.upper i = v.cell.lower i ∨ v.cell.upper i = u.cell.lower i) ∧
      ∀ j ≠ i, u.cell.lower j = v.cell.lower j ∧ u.cell.upper j = v.cell.upper j ∧
        g ≤ min (u.cell.upper j) (v.cell.upper j) - max (u.cell.lower j) (v.cell.lower j) := by
  obtain ⟨i, hi, hEq⟩ := annularGridAdjacent_share_face h
  refine ⟨i, hi, fun j hj => ?_⟩
  obtain ⟨hl, hh⟩ := hEq j hj
  refine ⟨hl, hh, ?_⟩
  change g ≤ min ((annularGridCell outer inner u.val).upper j) ((annularGridCell outer inner v.val).upper j) -
    max ((annularGridCell outer inner u.val).lower j) ((annularGridCell outer inner v.val).lower j)
  rw [← hl, ← hh, min_self, max_self]
  exact cell_width hfat u j

theorem cover (hnest : inner.IsNestedIn outer)
    (hremoved : removed ⊆ annularGridChoices outer inner) :
    (Finset.univ : Finset (AnnularRetainedRoom outer inner removed)).biUnion
        (fun c => c.cell.finsetCells) =
      (outer.finsetCells \ inner.finsetCells) \
        removed.biUnion (fun c => (annularGridCell outer inner c).finsetCells) := by
  rw [← annularRetainedCells_cover hnest hremoved]
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨c, hz⟩ => ⟨c.val, c.property, hz⟩, fun ⟨c, h, hz⟩ => ⟨⟨c, h⟩, hz⟩⟩

end AnnularRetainedRoom

/-- A rectangular face contact with lower bounds for both lengths of the
transverse intersection, allowing unequal faces. -/
def FatRectangularFaceAdjacent (g : ℤ) (A B : HalfOpenLatticeBox 3) : Prop :=
  ∃ i, (A.upper i = B.lower i ∨ B.upper i = A.lower i) ∧
    ∀ j ≠ i, g ≤ min (A.upper j) (B.upper j) - max (A.lower j) (B.lower j)

theorem fatRectangularFaceAdjacent_symm (g : ℤ) : Symmetric (FatRectangularFaceAdjacent g) := by
  rintro A B ⟨i, hFace, hWidth⟩
  exact ⟨i, hFace.symm, fun j hj => by simpa only [min_comm, max_comm] using hWidth j hj⟩

theorem AnnularRetainedRoom.adjacent_fatFace
    {outer inner : HalfOpenLatticeBox 3} {removed : Finset AnnularRoomIndex} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g)
    {u v : AnnularRetainedRoom outer inner removed} (h : u.Adjacent v) :
    FatRectangularFaceAdjacent g u.cell v.cell := by
  obtain ⟨i, hFace, hWidth⟩ := adjacent_fullFace hfat h
  exact ⟨i, hFace, fun j hj => (hWidth j hj).2.2⟩

theorem AnnularRetainedRoom.cell_subset_outer
    {outer inner : HalfOpenLatticeBox 3} {removed : Finset AnnularRoomIndex}
    (c : AnnularRetainedRoom outer inner removed) (hnest : inner.IsNestedIn outer) :
    c.cell.cells ⊆ outer.cells := by
  intro z hz
  have h : z ∈ (annularGridChoices outer inner).biUnion
      (fun r => (annularGridCell outer inner r).finsetCells) :=
    Finset.mem_biUnion.mpr ⟨c.val, (Finset.mem_sdiff.mp c.property).1,
      (c.cell.mem_finsetCells_iff z).mpr hz⟩
  rw [annularGridCells_cover hnest] at h
  exact (outer.mem_finsetCells_iff z).mp (Finset.mem_sdiff.mp h).1

private theorem fatFace_of_window {g : ℤ} {A B : HalfOpenLatticeBox 3} (i : Fin 3)
    (hFace : A.upper i = B.lower i ∨ B.upper i = A.lower i) (lo hi : Site 3)
    (hA : ∀ j ≠ i, A.lower j ≤ lo j ∧ hi j ≤ A.upper j)
    (hB : ∀ j ≠ i, B.lower j ≤ lo j ∧ hi j ≤ B.upper j)
    (hFat : ∀ j ≠ i, g ≤ hi j - lo j) :
    FatRectangularFaceAdjacent g A B := by
  refine ⟨i, hFace, fun j hj => ?_⟩
  have hlo : max (A.lower j) (B.lower j) ≤ lo j := max_le (hA j hj).1 (hB j hj).1
  have hhi : hi j ≤ min (A.upper j) (B.upper j) := le_min (hA j hj).2 (hB j hj).2
  have hw := hFat j hj
  omega

private def literalFatContactFrame {V : Type} (cell : V → HalfOpenLatticeBox 3) (D : ℕ)
    (u v : V) (i : Fin 3) (hContact : (cell u).upper i = (cell v).lower i)
    (hU : (D : ℤ) ≤ (cell u).upper i - (cell u).lower i)
    (hV : (D : ℤ) ≤ (cell v).upper i - (cell v).lower i) : FatFaceFrame cell D where
  lowerCell := u
  upperCell := v
  axis := i
  level := (cell u).upper i
  box := ⟨fun j => if j = i then (cell u).upper i - D
            else max ((cell u).lower j) ((cell v).lower j) + D,
          fun j => if j = i then (cell u).upper i + D
            else min ((cell u).upper j) ((cell v).upper j) - D⟩
  lowerFace := rfl
  upperFace := hContact.symm
  boxLower := by simp
  boxUpper := by simp
  lowerDepth := by
    change (cell u).lower i ≤ (if i = i then (cell u).upper i - (D : ℤ)
      else max ((cell u).lower i) ((cell v).lower i) + D)
    rw [if_pos rfl]
    omega
  upperDepth := by
    change (if i = i then (cell u).upper i + (D : ℤ)
      else min ((cell u).upper i) ((cell v).upper i) - D) ≤ (cell v).upper i
    rw [if_pos rfl]
    omega
  inset := by
    intro j hj
    simp only [if_neg hj]
    have l₁ := le_max_left ((cell u).lower j) ((cell v).lower j)
    have l₂ := le_max_right ((cell u).lower j) ((cell v).lower j)
    have h₁ := min_le_left ((cell u).upper j) ((cell v).upper j)
    have h₂ := min_le_right ((cell u).upper j) ((cell v).upper j)
    omega

/-- An actual fat contact supplies exactly the oriented frame used by the
connected-complex tiling theorem. Its inset removes only two strip depths. -/
theorem exists_orientedFatFaceFrame_of_contact {V : Type}
    (cell : V → HalfOpenLatticeBox 3) (D : ℕ) (g : ℤ) {u v : V}
    (h : FatRectangularFaceAdjacent g (cell u) (cell v))
    (hWidth : ∀ j, (D : ℤ) ≤ (cell u).upper j - (cell u).lower j ∧
      (D : ℤ) ≤ (cell v).upper j - (cell v).lower j) :
    ∃ F : OrientedFatFaceFrame cell D u v, ∀ j ≠ F.frame.axis,
      g - 2 * (D : ℤ) ≤ F.frame.box.upper j - F.frame.box.lower j := by
  obtain ⟨i, hFace, hw⟩ := h
  rcases hFace with h | h
  · let A := literalFatContactFrame cell D u v i h (hWidth i).1 (hWidth i).2
    refine ⟨⟨A, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    intro j hj
    have hji : j ≠ i := hj
    have h := hw j hji
    change g - 2 * (D : ℤ) ≤ A.box.upper j - A.box.lower j
    simp only [A, literalFatContactFrame, if_neg hji]
    omega
  · let A := literalFatContactFrame cell D v u i h (hWidth i).2 (hWidth i).1
    refine ⟨⟨A, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
    intro j hj
    have hji : j ≠ i := hj
    have h := hw j hji
    change g - 2 * (D : ℤ) ≤ A.box.upper j - A.box.lower j
    simp only [A, literalFatContactFrame, if_neg hji]
    rw [min_comm ((cell v).upper j) ((cell u).upper j), max_comm ((cell v).lower j) ((cell u).lower j)]
    omega

namespace PrivateWireSpec

/-- Select the source or target shoulder. -/
def corridorShoulder (side : Bool) : Fin 3 := if side then 1 else 0

def corridorEndpoint (W : PrivateWireSpec) (side : Bool) : Site 3 :=
  if side then W.target else W.source

private theorem corridorBox_window (W : PrivateWireSpec) (side : Bool) (z : ℤ)
    (hz : z = (W.corridorEndpoint side) 2 ∨ z = W.level) :
    ∀ j ≠ (1 : Fin 3),
      (W.corridorBox (corridorShoulder side)).lower j ≤
        (Function.update (W.corridorEndpoint side) 2 z) j ∧
      (Function.update (W.corridorEndpoint side) 2 z) j + 1 ≤
        (W.corridorBox (corridorShoulder side)).upper j := by
  intro j hj
  cases side <;> fin_cases j
  all_goals first
    | exact (hj rfl).elim
    | rcases hz with h | h <;> rw [h] <;>
        simp [corridorBox, corridorShoulder, corridorEndpoint, PrivateWireSpec.source,
          PrivateWireSpec.target, wireSite]

private theorem bridgeBox_window (W : PrivateWireSpec) (side : Bool) :
    ∀ j ≠ (1 : Fin 3),
      (W.corridorBox 2).lower j ≤ (Function.update (W.corridorEndpoint side) 2 W.level) j ∧
      (Function.update (W.corridorEndpoint side) 2 W.level) j + 1 ≤ (W.corridorBox 2).upper j := by
  intro j hj
  cases side <;> fin_cases j
  all_goals first
    | exact (hj rfl).elim
    | simp [corridorBox, corridorEndpoint, PrivateWireSpec.source, PrivateWireSpec.target, wireSite]

/-- Each shoulder meets the crossbar over one full mesh unit in each
transverse direction at the wire's private height. -/
theorem liftedCorridor_shoulder_adjacent (W : PrivateWireSpec) (φ : Fin 3 → ℤ → ℤ)
    (hmono : ∀ j, StrictMono (φ j)) (g : ℤ)
    (hfat : ∀ j t, g ≤ φ j (t + 1) - φ j t) (side : Bool) :
    FatRectangularFaceAdjacent g (stretchedLatticeBox φ (W.corridorBox (corridorShoulder side)))
      (stretchedLatticeBox φ (W.corridorBox 2)) := by
  let u := Function.update (W.corridorEndpoint side) 2 W.level
  refine fatFace_of_window 1 ?_ (fun j => φ j (u j)) (fun j => φ j (u j + 1)) ?_ ?_ ?_
  · left
    cases side <;> rfl
  · intro j hj
    have h := W.corridorBox_window side W.level (Or.inr rfl) j hj
    exact ⟨(hmono j).monotone h.1, (hmono j).monotone h.2⟩
  · intro j hj
    have h := W.bridgeBox_window side j hj
    exact ⟨(hmono j).monotone h.1, (hmono j).monotone h.2⟩
  · intro j _
    exact hfat j (u j)

/-- An outer room below the corridor joins the corresponding shoulder
through its actual endpoint mesh window on the shared face. -/
theorem liftedCorridor_attaches_at_window (W : PrivateWireSpec) (φ : Fin 3 → ℤ → ℤ)
    (hmono : ∀ j, StrictMono (φ j)) (g : ℤ)
    (hfat : ∀ j t, g ≤ φ j (t + 1) - φ j t) (side : Bool)
    (roomCell : HalfOpenLatticeBox 3)
    (hFace : roomCell.upper 1 = φ 1 0)
    (hWindow : ∀ j ≠ (1 : Fin 3), roomCell.lower j ≤ φ j (W.corridorEndpoint side j) ∧
      φ j (W.corridorEndpoint side j + 1) ≤ roomCell.upper j) :
    FatRectangularFaceAdjacent g roomCell (stretchedLatticeBox φ (W.corridorBox (corridorShoulder side))) := by
  let u := W.corridorEndpoint side
  refine fatFace_of_window 1 ?_ (fun j => φ j (u j)) (fun j => φ j (u j + 1)) ?_ ?_ ?_
  · left
    exact hFace.trans (by cases side <;> rfl)
  · exact hWindow
  · intro j hj
    have h := W.corridorBox_window side (u 2) (Or.inl rfl) j hj
    rw [Function.update_eq_self] at h
    exact ⟨(hmono j).monotone h.1, (hmono j).monotone h.2⟩
  · intro j _
    exact hfat j (u j)

end PrivateWireSpec

/-- A pair of retained annular rooms and the three bricks of one wire. -/
abbrev AnnularWireCellIndex (outerL innerL outerR innerR : HalfOpenLatticeBox 3)
    (removedL removedR : Finset AnnularRoomIndex) :=
  (AnnularRetainedRoom outerL innerL removedL ⊕ AnnularRetainedRoom outerR innerR removedR) ⊕ Fin 3

def annularWireCell {outerL innerL outerR innerR : HalfOpenLatticeBox 3}
    {removedL removedR : Finset AnnularRoomIndex} (W : PrivateWireSpec) (φ : Fin 3 → ℤ → ℤ) :
    AnnularWireCellIndex outerL innerL outerR innerR removedL removedR → HalfOpenLatticeBox 3
  | .inl (.inl c) => c.cell
  | .inl (.inr c) => c.cell
  | .inr k => stretchedLatticeBox φ (W.corridorBox k)

/-- Literal attachments at both endpoint windows join the two shell graphs
through the three positive-width corridor bricks. -/
theorem annularWire_connected {outerL innerL outerR innerR : HalfOpenLatticeBox 3}
    {removedL removedR : Finset AnnularRoomIndex} {g : ℤ}
    (hL : AnnularRoomMargins outerL innerL g) (hR : AnnularRoomMargins outerR innerR g) (hg : 0 < g)
    (hrL : removedL ⊆ annularRoomArms) (hrR : removedR ⊆ annularRoomArms)
    (start : AnnularRetainedRoom outerL innerL removedL) (finish : AnnularRetainedRoom outerR innerR removedR)
    (W : PrivateWireSpec) (φ : Fin 3 → ℤ → ℤ) (hmono : ∀ j, StrictMono (φ j))
    (hfat : ∀ j t, g ≤ φ j (t + 1) - φ j t)
    (hStart : start.cell.upper 1 = φ 1 0) (hFinish : finish.cell.upper 1 = φ 1 0)
    (hSWindow : ∀ j ≠ (1 : Fin 3),
      start.cell.lower j ≤ φ j (W.source j) ∧ φ j (W.source j + 1) ≤ start.cell.upper j)
    (hFWindow : ∀ j ≠ (1 : Fin 3),
      finish.cell.lower j ≤ φ j (W.target j) ∧ φ j (W.target j + 1) ≤ finish.cell.upper j) :
    ∀ v : AnnularWireCellIndex outerL innerL outerR innerR removedL removedR,
      Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent g (annularWireCell W φ u) (annularWireCell W φ v))
        (.inl (.inl start)) v := by
  let I := AnnularWireCellIndex outerL innerL outerR innerR removedL removedR
  let cell : I → HalfOpenLatticeBox 3 := annularWireCell W φ
  let adj (u v : I) := FatRectangularFaceAdjacent g (cell u) (cell v)
  let root : I := .inl (.inl start)
  let exit : I := .inl (.inr finish)
  have hA : adj root (.inr 0) := W.liftedCorridor_attaches_at_window φ hmono g hfat false start.cell hStart hSWindow
  have hB : adj (.inr 0) (.inr 2) := W.liftedCorridor_shoulder_adjacent φ hmono g hfat false
  have hC : adj (.inr 2) (.inr 1) := fatRectangularFaceAdjacent_symm g
    (W.liftedCorridor_shoulder_adjacent φ hmono g hfat true)
  have hD : adj (.inr 1) exit := fatRectangularFaceAdjacent_symm g
    (W.liftedCorridor_attaches_at_window φ hmono g hfat true finish.cell hFinish hFWindow)
  have hTo0 := Relation.ReflTransGen.single hA
  have hTo2 := hTo0.tail hB
  have hTo1 := hTo2.tail hC
  intro v
  change Relation.ReflTransGen adj root v
  rcases v with (v | v) | k
  · apply Relation.ReflTransGen.lift (fun z : AnnularRetainedRoom outerL innerL removedL => (Sum.inl (Sum.inl z) : I))
      (fun _ _ h => AnnularRetainedRoom.adjacent_fatFace hL h)
    exact AnnularRetainedRoom.connected hL hg hrL start v
  · apply (hTo1.tail hD).trans
    apply Relation.ReflTransGen.lift (fun z : AnnularRetainedRoom outerR innerR removedR => (Sum.inl (Sum.inr z) : I))
      (fun _ _ h => AnnularRetainedRoom.adjacent_fatFace hR h)
    exact AnnularRetainedRoom.connected hR hg hrR finish v
  · fin_cases k
    · exact hTo0
    · exact hTo1
    · exact hTo2

/-- The entire physical decomposition has at most 55 cells independent
of the wire length. The exact count subtracts both sets of removed arms. -/
theorem annularWireCellIndex_card {outerL innerL outerR innerR : HalfOpenLatticeBox 3}
    {removedL removedR : Finset AnnularRoomIndex} {g : ℤ}
    (hL : AnnularRoomMargins outerL innerL g) (hR : AnnularRoomMargins outerR innerR g) (hg : 0 < g)
    (hrL : removedL ⊆ annularRoomArms) (hrR : removedR ⊆ annularRoomArms) :
    Fintype.card (AnnularWireCellIndex outerL innerL outerR innerR removedL removedR) =
      (26 - removedL.card) + (26 - removedR.card) + 3 := by
  simp only [AnnularWireCellIndex, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin,
    annularRetainedChoices_card hL hg removedL hrL, annularRetainedChoices_card hR hg removedR hrR]

theorem annularWireCellIndex_card_le {outerL innerL outerR innerR : HalfOpenLatticeBox 3}
    {removedL removedR : Finset AnnularRoomIndex} {g : ℤ}
    (hL : AnnularRoomMargins outerL innerL g) (hR : AnnularRoomMargins outerR innerR g) (hg : 0 < g)
    (hrL : removedL ⊆ annularRoomArms) (hrR : removedR ⊆ annularRoomArms) :
    Fintype.card (AnnularWireCellIndex outerL innerL outerR innerR removedL removedR) ≤ 55 := by
  rw [annularWireCellIndex_card hL hR hg hrL hrR]
  omega

private theorem univ_biUnion_sum {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq A]
    (f : I ⊕ J → Finset A) :
    Finset.univ.biUnion f =
       (Finset.univ.biUnion (fun i => f (.inl i))) ∪ (Finset.univ.biUnion (fun j => f (.inr j))) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i | j, hu⟩
    · exact Or.inl ⟨i, hu⟩
    · exact Or.inr ⟨j, hu⟩
  · rintro (⟨i, hu⟩ | ⟨j, hu⟩)
    · exact ⟨.inl i, hu⟩
    · exact ⟨.inr j, hu⟩

/-- The assembled cell union is exactly the two punctured shells and the
literal lifted private-wire region. -/
theorem annularWireCells_cover
    {outerL innerL outerR innerR : HalfOpenLatticeBox 3} {removedL removedR : Finset AnnularRoomIndex}
    {g : ℤ} (hL : AnnularRoomMargins outerL innerL g) (hR : AnnularRoomMargins outerR innerR g) (hg : 0 < g)
    (hrL : removedL ⊆ annularRoomArms) (hrR : removedR ⊆ annularRoomArms)
    (W : PrivateWireSpec) (φ : Fin 3 → ℤ → ℤ) (hmono : ∀ j, StrictMono (φ j)) :
    (Finset.univ : Finset (AnnularWireCellIndex outerL innerL outerR innerR removedL removedR)).biUnion
        (fun k => (annularWireCell W φ k).finsetCells) =
      (((outerL.finsetCells \ innerL.finsetCells) \
        removedL.biUnion (fun c => (annularGridCell outerL innerL c).finsetCells)) ∪
        ((outerR.finsetCells \ innerR.finsetCells) \
          removedR.biUnion (fun c => (annularGridCell outerR innerR c).finsetCells))) ∪ W.liftedCells φ := by
  rw [univ_biUnion_sum, univ_biUnion_sum]
  change ((Finset.univ.biUnion (fun c : AnnularRetainedRoom outerL innerL removedL => c.cell.finsetCells)) ∪
    (Finset.univ.biUnion (fun c : AnnularRetainedRoom outerR innerR removedR => c.cell.finsetCells))) ∪
    (Finset.univ.biUnion (fun k => (stretchedLatticeBox φ (W.corridorBox k)).finsetCells)) = _
  rw [AnnularRetainedRoom.cover (hL.nested hg.le) (hrL.trans (annularRoomArms_subset_choices hL hg)),
    AnnularRetainedRoom.cover (hR.nested hg.le) (hrR.trans (annularRoomArms_subset_choices hR hg)),
    W.liftedCorridorBoxes_cover φ hmono]

theorem annularWireCell_width
    {outerL innerL outerR innerR : HalfOpenLatticeBox 3} {removedL removedR : Finset AnnularRoomIndex}
    {g : ℤ} (hL : AnnularRoomMargins outerL innerL g) (hR : AnnularRoomMargins outerR innerR g)
    (W : PrivateWireSpec) (φ : Fin 3 → ℤ → ℤ) (hmono : ∀ j, StrictMono (φ j))
    (hfat : ∀ j t, g ≤ φ j (t + 1) - φ j t)
    (v : AnnularWireCellIndex outerL innerL outerR innerR removedL removedR) (j : Fin 3) :
    g ≤ (annularWireCell W φ v).upper j - (annularWireCell W φ v).lower j := by
  rcases v with (v | v) | k
  · exact AnnularRetainedRoom.cell_width hL v j
  · exact AnnularRetainedRoom.cell_width hR v j
  · have hl := W.corridorBox_width_ge k j
    have ha := (hmono j).monotone (show (W.corridorBox k).lower j + 1 ≤ (W.corridorBox k).upper j by omega)
    have hw := hfat j ((W.corridorBox k).lower j)
    change g ≤ φ j ((W.corridorBox k).upper j) - φ j ((W.corridorBox k).lower j)
    omega

private theorem corridor_disjoint_room_below (W : PrivateWireSpec) (φ : Fin 3 → ℤ → ℤ)
    (hmono : ∀ j, StrictMono (φ j)) (B : HalfOpenLatticeBox 3) (hB : B.upper 1 ≤ φ 1 0)
    (k : Fin 3) :
    Disjoint B.cells (stretchedLatticeBox φ (W.corridorBox k)).cells := by
  have hlo' : 0 ≤ (W.corridorBox k).lower 1 := by
    fin_cases k <;> simp [PrivateWireSpec.corridorBox, wireSite]
  have hlo : φ 1 0 ≤ (stretchedLatticeBox φ (W.corridorBox k)).lower 1 :=
    (hmono 1).monotone hlo'
  apply Set.disjoint_left.mpr
  intro z hz hzc
  exact (not_lt_of_ge (hB.trans (hlo.trans (hzc 1).1))) (hz 1).2

/-- The two disjoint rooms below the wire and its three private bricks
give a disjoint cell decomposition. -/
theorem annularWireCells_pairwiseDisjoint
    {outerL innerL outerR innerR : HalfOpenLatticeBox 3} {removedL removedR : Finset AnnularRoomIndex}
    (hL : innerL.IsNestedIn outerL) (hR : innerR.IsNestedIn outerR)
    (hRooms : Disjoint outerL.cells outerR.cells)
    (W : PrivateWireSpec) (φ : Fin 3 → ℤ → ℤ) (hmono : ∀ j, StrictMono (φ j))
    (hne : W.sourceLabel ≠ W.targetLabel)
    (hLoL : outerL.upper 1 ≤ φ 1 0) (hLoR : outerR.upper 1 ≤ φ 1 0) :
    Pairwise fun u v : AnnularWireCellIndex outerL innerL outerR innerR removedL removedR =>
      Disjoint (annularWireCell W φ u).cells (annularWireCell W φ v).cells := by
  have hLC (s : AnnularRetainedRoom outerL innerL removedL) (k : Fin 3) :
      Disjoint s.cell.cells (stretchedLatticeBox φ (W.corridorBox k)).cells :=
    (corridor_disjoint_room_below W φ hmono outerL hLoL k).mono_left (s.cell_subset_outer hL)
  have hRC (s : AnnularRetainedRoom outerR innerR removedR) (k : Fin 3) :
      Disjoint s.cell.cells (stretchedLatticeBox φ (W.corridorBox k)).cells :=
    (corridor_disjoint_room_below W φ hmono outerR hLoR k).mono_left (s.cell_subset_outer hR)
  intro u v huv
  rcases u with (u | u) | u <;> rcases v with (v | v) | v
  · exact AnnularRetainedRoom.pairwiseDisjoint hL (fun he => huv (by rw [he]))
  · exact hRooms.mono (u.cell_subset_outer hL) (v.cell_subset_outer hR)
  · exact hLC u v
  · exact hRooms.symm.mono (u.cell_subset_outer hR) (v.cell_subset_outer hL)
  · exact AnnularRetainedRoom.pairwiseDisjoint hR (fun he => huv (by rw [he]))
  · exact hRC u v
  · exact (hLC v u).symm
  · exact (hRC v u).symm
  · apply Set.disjoint_left.mpr
    intro z hz hz'
    have huv' : u ≠ v := fun he => huv (by rw [he])
    have h := W.liftedCorridorBoxes_pairwiseDisjoint φ hmono hne huv'
    exact Finset.disjoint_left.mp h
      ((HalfOpenLatticeBox.mem_finsetCells_iff _ z).mpr hz)
      ((HalfOpenLatticeBox.mem_finsetCells_iff _ z).mpr hz')

end ContinuousRectangleTilings
