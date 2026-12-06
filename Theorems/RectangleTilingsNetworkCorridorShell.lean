import Theorems.RectangleTilingsNetworkAnnularShell
import Theorems.RectangleTilingsPositiveAnnulus

/-!
# Nested straight network corridors

The inner corridor retains both literal normal endpoints. Its two
transverse strips have aligned margins, giving eight shell cells.
At a matching room face the annular cross-section attaches to the
room's retained edge and corner cells, and the inner corridor meets
the removed centre arm.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

structure StraightCorridorShell (outer core : HalfOpenLatticeBox 3) (axis : Fin 3) (g : ℤ) : Prop where
  lower_end : core.lower axis = outer.lower axis
  upper_end : core.upper axis = outer.upper axis
  length : g ≤ outer.upper axis - outer.lower axis
  transverse : ∀ j ≠ axis, ∀ c,
    g ≤ (annularGridInterval outer core j c).2 - (annularGridInterval outer core j c).1

namespace StraightCorridorShell

variable {outer core : HalfOpenLatticeBox 3} {axis : Fin 3} {g : ℤ}

theorem nested (G : StraightCorridorShell outer core axis g) (hg : 0 ≤ g) :
    core.IsNestedIn outer := by
  intro j
  by_cases hj : j = axis
  · subst j
    rw [G.lower_end, G.upper_end]
    exact ⟨le_rfl, sub_nonneg.mp (hg.trans G.length), le_rfl⟩
  · have hL := G.transverse j hj (some false)
    have hC := G.transverse j hj none
    have hR := G.transverse j hj (some true)
    simp only [annularGridInterval] at hL hC hR
    omega

theorem valid_iff (G : StraightCorridorShell outer core axis g) (hg : 0 < g) (c : AnnularRoomIndex) :
    AnnularGridValid outer core c ↔ c axis = none ∧ c ≠ fun _ => none := by
  constructor
  · intro h
    have hW := h.1 axis
    change (annularGridInterval outer core axis (c axis)).1 <
      (annularGridInterval outer core axis (c axis)).2 at hW
    refine ⟨?_, ?_⟩
    · cases hc : c axis with
      | none => rfl
      | some b =>
        cases b <;> simp [hc, annularGridInterval, G.lower_end, G.upper_end] at hW
    · obtain ⟨j, hj⟩ := h.2
      exact fun he => hj (congrFun he j)
  · rintro ⟨haxis, hn⟩
    refine ⟨fun j => ?_, ?_⟩
    · change (annularGridInterval outer core j (c j)).1 < (annularGridInterval outer core j (c j)).2
      by_cases hj : j = axis
      · subst j
        rw [haxis]
        change core.lower axis < core.upper axis
        rw [G.lower_end, G.upper_end]
        have h := G.length
        omega
      · have h := G.transverse j hj (c j)
        omega
    · by_contra! h
      exact hn (funext h)

theorem choices_card (G : StraightCorridorShell outer core axis g) (hg : 0 < g) :
    (annularGridChoices outer core).card = 8 := by
  classical
  let S (i : Fin 3) : Finset AnnularRoomIndex :=
    Finset.univ.filter (fun c => c i = none ∧ c ≠ fun _ => none)
  have hS : annularGridChoices outer core = S axis := by
    ext c
    simp only [mem_annularGridChoices, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact G.valid_iff hg c
  rw [hS]
  have hCount (i : Fin 3) : (S i).card = 8 := by
    fin_cases i <;> decide
  exact hCount axis

theorem cell_width (G : StraightCorridorShell outer core axis g) (hg : 0 < g)
    (c : ↥(annularGridChoices outer core)) (j : Fin 3) :
    g ≤ (annularGridCell outer core c.val).upper j - (annularGridCell outer core c.val).lower j := by
  change g ≤ (annularGridInterval outer core j (c.val j)).2 - (annularGridInterval outer core j (c.val j)).1
  by_cases hj : j = axis
  · subst j
    have h := (G.valid_iff hg c.val).mp ((mem_annularGridChoices outer core c.val).mp c.property)
    rw [h.1]
    simpa only [annularGridInterval, G.lower_end, G.upper_end] using G.length
  · exact G.transverse j hj (c.val j)

/-- The exact eight-cell shell wraps both transverse directions. -/
theorem connected (G : StraightCorridorShell outer core axis g) (hg : 0 < g)
    (a b : AnnularRoomIndex) (ha : a ∈ annularGridChoices outer core)
    (hb : b ∈ annularGridChoices outer core) :
    Relation.ReflTransGen (AnnularGridAdjacent outer core) a b := by
  have hInner (j : Fin 3) : core.lower j < core.upper j := by
    by_cases hj : j = axis
    · subst j
      rw [G.lower_end, G.upper_end]
      have h := G.length
      omega
    · have h := G.transverse j hj none
      simp only [annularGridInterval] at h
      omega
  have hWide (j : Fin 3) (hj : j ≠ axis) :
      (annularGridInterval outer core j (some false)).1 <
        (annularGridInterval outer core j (some false)).2 := by
    have h := G.transverse j hj (some false)
    omega
  exact annularGrid_connected hInner (axis.succAbove (0 : Fin 2)) (axis.succAbove (1 : Fin 2))
    (fun h => (show (0 : Fin 2) ≠ 1 by decide) (Fin.succAbove_right_injective h))
    false false (hWide _ (Fin.succAbove_ne axis _)) (hWide _ (Fin.succAbove_ne axis _))
    a b ((mem_annularGridChoices outer core a).mp ha) ((mem_annularGridChoices outer core b).mp hb)

theorem adjacent_fatFace (G : StraightCorridorShell outer core axis g) (hg : 0 < g)
    {a b : AnnularRoomIndex} (h : AnnularGridAdjacent outer core a b) :
    FatRectangularFaceAdjacent g (annularGridCell outer core a) (annularGridCell outer core b) := by
  obtain ⟨i, hi, hT⟩ := annularGridAdjacent_share_face h
  have ha := (mem_annularGridChoices outer core a).mpr h.1
  refine ⟨i, hi, fun j hj => ?_⟩
  obtain ⟨hL, hU⟩ := hT j hj
  rw [← hL, ← hU, min_self, max_self]
  exact G.cell_width hg ⟨a, ha⟩ j

end StraightCorridorShell

/-- Inset a corridor on its two transverse sides and preserve both
normal endpoints exactly. -/
def insetCorridorCore (outer : HalfOpenLatticeBox 3) (axis : Fin 3) (margin : ℤ) :
    HalfOpenLatticeBox 3 :=
  ⟨fun j => if j = axis then outer.lower j else outer.lower j + margin,
    fun j => if j = axis then outer.upper j else outer.upper j - margin⟩

/-- Round a chosen guard to the common period once. The corridor core
and both complementary strips keep their exact transverse phases. -/
theorem exists_periodicStraightCorridorShell (outer : HalfOpenLatticeBox 3) (axis : Fin 3)
    (M : ℕ) (hM : 0 < M) (g : ℤ) (hg : 0 < g)
    (hLength : g ≤ outer.upper axis - outer.lower axis)
    (hTransverse : ∀ j ≠ axis, g + 2 * (g + (M : ℤ)) ≤ outer.upper j - outer.lower j ∧
      (M : ℤ) ∣ outer.upper j - outer.lower j) :
    ∃ margin : ℤ, 0 < margin ∧ g ≤ margin ∧ margin < g + (M : ℤ) ∧ (M : ℤ) ∣ margin ∧
      let core := insetCorridorCore outer axis margin
      StraightCorridorShell outer core axis g ∧
      ∀ j ≠ axis, (M : ℤ) ∣ core.upper j - core.lower j := by
  let m := roundUpMultiple M g
  obtain ⟨hd, hl, hu⟩ := roundUpMultiple_spec hM g
  let core := insetCorridorCore outer axis m
  have hLo (j : Fin 3) (hj : j ≠ axis) : core.lower j = outer.lower j + m := by
    simp [core, insetCorridorCore, hj]
  have hHi (j : Fin 3) (hj : j ≠ axis) : core.upper j = outer.upper j - m := by
    simp [core, insetCorridorCore, hj]
  have hG : StraightCorridorShell outer core axis g := by
    refine ⟨by simp [core, insetCorridorCore], by simp [core, insetCorridorCore], hLength, ?_⟩
    intro j hj c
    have h := (hTransverse j hj).1
    cases c with
    | none => rw [annularGridInterval, hLo j hj, hHi j hj]; omega
    | some b => cases b <;> simp only [annularGridInterval, hLo j hj, hHi j hj] <;> omega
  refine ⟨m, hg.trans_le hl, hl, hu, hd, hG, ?_⟩
  intro j hj
  rw [hLo j hj, hHi j hj, show outer.upper j - m - (outer.lower j + m) =
      (outer.upper j - outer.lower j) - (m + m) by ring]
  exact dvd_sub (hTransverse j hj).2 (dvd_add hd hd)

/-- The exact four transverse endpoints agree at a room's corridor
interface. Side true uses the room's upper face. -/
structure CorridorRoomProfile (outer core room roomCore : HalfOpenLatticeBox 3)
    (axis : Fin 3) (side : Bool) : Prop where
  end_face : if side then room.upper axis = outer.lower axis else outer.upper axis = room.lower axis
  transverse : ∀ j ≠ axis, room.lower j = outer.lower j ∧ room.upper j = outer.upper j ∧
    roomCore.lower j = core.lower j ∧ roomCore.upper j = core.upper j

namespace CorridorRoomProfile

variable {outer core room roomCore : HalfOpenLatticeBox 3} {axis : Fin 3} {side : Bool}

theorem interval_eq (A : CorridorRoomProfile outer core room roomCore axis side)
    (j : Fin 3) (hj : j ≠ axis) (v : Option Bool) :
    annularGridInterval room roomCore j v = annularGridInterval outer core j v := by
  obtain ⟨l, u, l', u'⟩ := A.transverse j hj
  cases v with
  | none => simp [annularGridInterval, l', u']
  | some v => cases v <;> simp [annularGridInterval, l, u, l', u']

/-- Every ring box meets an edge or corner of the room over its entire
transverse face. In particular, that room cell survives every arm removal. -/
theorem attach_retained_ring (A : CorridorRoomProfile outer core room roomCore axis side)
    {g : ℤ} (G : StraightCorridorShell outer core axis g)
    (hRoom : AnnularRoomMargins room roomCore g) (hg : 0 < g)
    {removed : Finset AnnularRoomIndex} (hRemoved : removed ⊆ annularRoomArms)
    (c : ↥(annularGridChoices outer core)) :
    ∃ v : AnnularRetainedRoom room roomCore removed,
      v.val = Function.update c.val axis (some side) ∧
      FatRectangularFaceAdjacent g v.cell (annularGridCell outer core c.val) ∧
      ∀ j ≠ axis, v.cell.lower j = (annularGridCell outer core c.val).lower j ∧
        v.cell.upper j = (annularGridCell outer core c.val).upper j := by
  have hv := (mem_annularGridChoices outer core c.val).mp c.property
  have ha := ((G.valid_iff hg c.val).mp hv).1
  obtain ⟨b, hb⟩ := hv.2
  have hba : b ≠ axis := fun he => hb (by rwa [he])
  let v := Function.update c.val axis (some side)
  have hv₁ : v axis ≠ none := by simp [v]
  have hv₂ : v b ≠ none := by simpa only [v, Function.update_of_ne hba] using hb
  have hvalid : AnnularGridValid room roomCore v := by
    refine ⟨fun j => ?_, ⟨axis, hv₁⟩⟩
    have hw := hRoom j (v j)
    change (annularGridInterval room roomCore j (v j)).1 < (annularGridInterval room roomCore j (v j)).2
    omega
  have hkeep : v ∈ annularRetainedChoices room roomCore removed := by
    apply Finset.mem_sdiff.mpr
    refine ⟨(mem_annularGridChoices room roomCore v).mpr hvalid, ?_⟩
    intro hr
    obtain ⟨j, s, he⟩ := mem_annularRoomArms.mp (hRemoved hr)
    by_cases hj : axis = j
    · have hn : b ≠ j := hba.trans_eq hj
      exact hv₂ (by simp [he, annularArmIndex, Function.update_of_ne hn])
    · exact hv₁ (by simp [he, annularArmIndex, Function.update_of_ne hj])
  let u : AnnularRetainedRoom room roomCore removed := ⟨v, hkeep⟩
  have ht (j : Fin 3) (hj : j ≠ axis) :
      u.cell.lower j = (annularGridCell outer core c.val).lower j ∧
        u.cell.upper j = (annularGridCell outer core c.val).upper j := by
    have he := A.interval_eq j hj (c.val j)
    change (annularGridInterval room roomCore j (v j)).1 =
      (annularGridInterval outer core j (c.val j)).1 ∧
      (annularGridInterval room roomCore j (v j)).2 = (annularGridInterval outer core j (c.val j)).2
    simp only [v, Function.update_of_ne hj]
    rw [he]
    exact ⟨rfl, rfl⟩
  refine ⟨u, rfl, ⟨axis, ?_, ?_⟩, ht⟩
  · have hFace := A.end_face
    have hvAxis : v axis = some side := Function.update_self ..
    change (annularGridInterval room roomCore axis (v axis)).2 =
        (annularGridInterval outer core axis (c.val axis)).1 ∨
      (annularGridInterval outer core axis (c.val axis)).2 =
        (annularGridInterval room roomCore axis (v axis)).1
    rw [hvAxis, ha]
    cases side
    · exact Or.inr (G.upper_end.trans hFace)
    · exact Or.inl (hFace.trans G.lower_end.symm)
  · intro j hj
    obtain ⟨hl, hu⟩ := ht j hj
    rw [hl, hu, min_self, max_self]
    exact G.cell_width hg c j

/-- The deleted face-centre block belongs to the inner network and
shares its full transverse interval with the inner corridor. -/
theorem attach_inner_arm (A : CorridorRoomProfile outer core room roomCore axis side)
    {g : ℤ} (G : StraightCorridorShell outer core axis g) :
    FatRectangularFaceAdjacent g (annularGridCell room roomCore (annularArmIndex axis side)) core := by
  refine ⟨axis, ?_, ?_⟩
  · have hFace := A.end_face
    change (annularGridInterval room roomCore axis (annularArmIndex axis side axis)).2 = core.lower axis ∨
      core.upper axis = (annularGridInterval room roomCore axis (annularArmIndex axis side axis)).1
    have hAxis : annularArmIndex axis side axis = some side := by simp [annularArmIndex]
    rw [hAxis]
    cases side
    · exact Or.inr (G.upper_end.trans hFace)
    · exact Or.inl (hFace.trans G.lower_end.symm)
  · intro j hj
    have hu : annularArmIndex axis side j = none := by simp [annularArmIndex, Function.update_of_ne hj]
    obtain ⟨_, _, hl, hh⟩ := A.transverse j hj
    change g ≤ min ((annularGridInterval room roomCore j (annularArmIndex axis side j)).2) (core.upper j) -
      max ((annularGridInterval room roomCore j (annularArmIndex axis side j)).1) (core.lower j)
    rw [hu]
    simp only [annularGridInterval, hl, hh, min_self, max_self]
    exact G.transverse j hj none

end CorridorRoomProfile

/-- An open arm starts exactly at the full matching side of its core room. -/
theorem annularArm_attaches_roomCore {room core : HalfOpenLatticeBox 3} {g : ℤ}
    (hRoom : AnnularRoomMargins room core g) (axis : Fin 3) (side : Bool) :
    FatRectangularFaceAdjacent g core (annularGridCell room core (annularArmIndex axis side)) := by
  refine ⟨axis, ?_, ?_⟩
  · change core.upper axis = (annularGridInterval room core axis (annularArmIndex axis side axis)).1 ∨
      (annularGridInterval room core axis (annularArmIndex axis side axis)).2 = core.lower axis
    have h : annularArmIndex axis side axis = some side := by simp [annularArmIndex]
    rw [h]
    cases side
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro j hj
    have h : annularArmIndex axis side j = none := by simp [annularArmIndex, Function.update_of_ne hj]
    change g ≤ min (core.upper j) ((annularGridInterval room core j (annularArmIndex axis side j)).2) -
      max (core.lower j) ((annularGridInterval room core j (annularArmIndex axis side j)).1)
    rw [h]
    simpa only [annularGridInterval, min_self, max_self] using hRoom j none

/-- The core room and its open arms are precisely the room's inner
network region. -/
def roomInnerNetwork (room core : HalfOpenLatticeBox 3) (removed : Finset AnnularRoomIndex) :
    Finset (Site 3) :=
  core.finsetCells ∪ removed.biUnion (fun c => (annularGridCell room core c).finsetCells)

theorem retainedRoom_partition_innerNetwork {room core : HalfOpenLatticeBox 3} {g : ℤ}
    (hRoom : AnnularRoomMargins room core g) (hg : 0 < g)
    {removed : Finset AnnularRoomIndex} (hRemoved : removed ⊆ annularRoomArms) :
    let U := (Finset.univ : Finset (AnnularRetainedRoom room core removed)).biUnion (fun c => c.cell.finsetCells)
    let N := roomInnerNetwork room core removed
    Disjoint U N ∧ U ∪ N = room.finsetCells := by
  dsimp only
  have hn := hRoom.nested hg.le
  have hr := hRemoved.trans (annularRoomArms_subset_choices hRoom hg)
  rw [AnnularRetainedRoom.cover hn hr]
  let arms := removed.biUnion (fun c => (annularGridCell room core c).finsetCells)
  have ha : arms ⊆ room.finsetCells := by
    intro u hu
    obtain ⟨c, hc, huc⟩ := Finset.mem_biUnion.mp hu
    have h : u ∈ (annularGridChoices room core).biUnion (fun c => (annularGridCell room core c).finsetCells) :=
      Finset.mem_biUnion.mpr ⟨c, hr hc, huc⟩
    rw [annularGridCells_cover hn] at h
    exact (Finset.mem_sdiff.mp h).1
  unfold roomInnerNetwork
  change Disjoint ((room.finsetCells \ core.finsetCells) \ arms) (core.finsetCells ∪ arms) ∧
    ((room.finsetCells \ core.finsetCells) \ arms) ∪ (core.finsetCells ∪ arms) = room.finsetCells
  rw [sdiff_sdiff]
  exact ⟨Finset.sdiff_disjoint, Finset.sdiff_union_of_subset
    (Finset.union_subset hn.finsetCells_subset ha)⟩

/-- Build an actual outer corridor and its inner interval between two
aligned vertex profiles. Only the length along the joining axis varies. -/
theorem straightCorridor_between_rooms
    (left leftCore right rightCore : HalfOpenLatticeBox 3) (axis : Fin 3) (g : ℤ)
    (hL : AnnularRoomMargins left leftCore g)
    (hLength : g ≤ right.lower axis - left.upper axis)
    (hAligned : ∀ j ≠ axis, left.lower j = right.lower j ∧ left.upper j = right.upper j ∧
      leftCore.lower j = rightCore.lower j ∧ leftCore.upper j = rightCore.upper j) :
    let outer := left.axisSlab axis (left.upper axis) (right.lower axis)
    let core := leftCore.axisSlab axis (left.upper axis) (right.lower axis)
    StraightCorridorShell outer core axis g ∧
      CorridorRoomProfile outer core left leftCore axis true ∧
      CorridorRoomProfile outer core right rightCore axis false := by
  dsimp only
  let outer := left.axisSlab axis (left.upper axis) (right.lower axis)
  let core := leftCore.axisSlab axis (left.upper axis) (right.lower axis)
  have hOuterL : outer.lower axis = left.upper axis := by simp [outer, HalfOpenLatticeBox.axisSlab]
  have hOuterR : outer.upper axis = right.lower axis := by simp [outer, HalfOpenLatticeBox.axisSlab]
  have hLeft (j : Fin 3) (hj : j ≠ axis) :
      left.lower j = outer.lower j ∧ left.upper j = outer.upper j ∧
        leftCore.lower j = core.lower j ∧ leftCore.upper j = core.upper j := by
    simp [outer, core, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  have hS : StraightCorridorShell outer core axis g := by
    refine ⟨by simp [outer, core, HalfOpenLatticeBox.axisSlab],
      by simp [outer, core, HalfOpenLatticeBox.axisSlab], by rwa [hOuterL, hOuterR], ?_⟩
    intro j hj c
    obtain ⟨l, u, l', u'⟩ := hLeft j hj
    cases c with
    | none => simpa only [annularGridInterval, ← l', ← u'] using hL j none
    | some c =>
      cases c
      · simpa only [annularGridInterval, ← l, ← l'] using hL j (some false)
      · simpa only [annularGridInterval, ← u, ← u'] using hL j (some true)
  refine ⟨hS, ⟨hOuterL.symm, hLeft⟩, ⟨hOuterR, ?_⟩⟩
  intro j hj
  obtain ⟨l, u, l', u'⟩ := hAligned j hj
  obtain ⟨m, n, m', n'⟩ := hLeft j hj
  exact ⟨l.symm.trans m, u.symm.trans n, l'.symm.trans m', u'.symm.trans n'⟩

namespace StraightCorridorShell

variable {outer core : HalfOpenLatticeBox 3} {axis : Fin 3} {g : ℤ}

private theorem index_path {a b : AnnularRoomIndex}
    (h : Relation.ReflTransGen (AnnularGridAdjacent outer core) a b) :
    ∀ (ha : a ∈ annularGridChoices outer core) (hb : b ∈ annularGridChoices outer core),
      Relation.ReflTransGen (fun (u v : ↥(annularGridChoices outer core)) => AnnularGridAdjacent outer core u.val v.val)
        ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | refl =>
    intro _ _
    exact .refl
  | tail _ hE ih =>
    intro ha _
    exact (ih ha ((mem_annularGridChoices outer core _).mpr hE.1)).tail hE

theorem subtype_connected (G : StraightCorridorShell outer core axis g) (hg : 0 < g)
    (c e : ↥(annularGridChoices outer core)) :
    Relation.ReflTransGen (fun (u v : ↥(annularGridChoices outer core)) =>
      FatRectangularFaceAdjacent g (annularGridCell outer core u.val) (annularGridCell outer core v.val)) c e :=
  (index_path (G.connected hg c.val e.val c.property e.property) c.property e.property).mono
    (fun _ _ h => G.adjacent_fatFace hg h)

theorem partition (G : StraightCorridorShell outer core axis g) (hg : 0 ≤ g) :
    let U := (annularGridChoices outer core).biUnion (fun c => (annularGridCell outer core c).finsetCells)
    Disjoint U core.finsetCells ∧ U ∪ core.finsetCells = outer.finsetCells := by
  dsimp only
  rw [annularGridCells_cover (G.nested hg)]
  exact ⟨Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (G.nested hg).finsetCells_subset⟩

end StraightCorridorShell

abbrev StraightNetworkShellSlot (left leftCore right rightCore outer core : HalfOpenLatticeBox 3)
    (removeL removeR : Finset AnnularRoomIndex) :=
  (AnnularRetainedRoom left leftCore removeL ⊕ AnnularRetainedRoom right rightCore removeR) ⊕
    ↥(annularGridChoices outer core)

def straightNetworkShellCell {left leftCore right rightCore outer core : HalfOpenLatticeBox 3}
    {removeL removeR : Finset AnnularRoomIndex} :
    StraightNetworkShellSlot left leftCore right rightCore outer core removeL removeR →
      HalfOpenLatticeBox 3
  | .inl (.inl c) => c.cell
  | .inl (.inr c) => c.cell
  | .inr c => annularGridCell outer core c.val

/-- The protective shell of two aligned rooms and their nested corridor
is connected through literal fat face contacts. Both room arm sets may
contain all six centre blocks. -/
theorem straightNetworkShell_connected {left leftCore right rightCore outer core : HalfOpenLatticeBox 3}
    {removeL removeR : Finset AnnularRoomIndex} {axis : Fin 3} {g : ℤ} (hg : 0 < g)
    (G : StraightCorridorShell outer core axis g)
    (hL : AnnularRoomMargins left leftCore g) (hR : AnnularRoomMargins right rightCore g)
    (HL : CorridorRoomProfile outer core left leftCore axis true)
    (HR : CorridorRoomProfile outer core right rightCore axis false)
    (hrL : removeL ⊆ annularRoomArms) (hrR : removeR ⊆ annularRoomArms) :
    ∃ root : StraightNetworkShellSlot left leftCore right rightCore outer core removeL removeR,
      ∀ v, Relation.ReflTransGen (fun a b =>
        FatRectangularFaceAdjacent g (straightNetworkShellCell a) (straightNetworkShellCell b)) root v := by
  let I := StraightNetworkShellSlot left leftCore right rightCore outer core removeL removeR
  let adj (a b : I) := FatRectangularFaceAdjacent g (straightNetworkShellCell a) (straightNetworkShellCell b)
  have hNonempty : (annularGridChoices outer core).Nonempty := by
    apply Finset.card_pos.mp
    rw [G.choices_card hg]
    decide
  obtain ⟨c, hc⟩ := hNonempty
  let r : ↥(annularGridChoices outer core) := ⟨c, hc⟩
  obtain ⟨eL, _, hLeftFace, _⟩ := HL.attach_retained_ring G hL hg hrL r
  obtain ⟨eR, _, hRightFace, _⟩ := HR.attach_retained_ring G hR hg hrR r
  let root : I := .inr r
  have hLinkL : adj root (.inl (.inl eL)) := fatRectangularFaceAdjacent_symm g hLeftFace
  have hLinkR : adj root (.inl (.inr eR)) := fatRectangularFaceAdjacent_symm g hRightFace
  refine ⟨root, ?_⟩
  intro v
  change Relation.ReflTransGen adj root v
  rcases v with (v | v) | v
  · apply (Relation.ReflTransGen.single hLinkL).trans
    apply Relation.ReflTransGen.lift
      (fun u : AnnularRetainedRoom left leftCore removeL => (Sum.inl (Sum.inl u) : I))
      (fun _ _ h => AnnularRetainedRoom.adjacent_fatFace hL h)
    exact AnnularRetainedRoom.connected hL hg hrL eL v
  · apply (Relation.ReflTransGen.single hLinkR).trans
    apply Relation.ReflTransGen.lift
      (fun u : AnnularRetainedRoom right rightCore removeR => (Sum.inl (Sum.inr u) : I))
      (fun _ _ h => AnnularRetainedRoom.adjacent_fatFace hR h)
    exact AnnularRetainedRoom.connected hR hg hrR eR v
  · exact Relation.ReflTransGen.lift (fun u : ↥(annularGridChoices outer core) => (Sum.inr u : I))
      (fun _ _ h => h) (G.subtype_connected hg r v)

theorem straightNetworkShellSlot_card_le {left leftCore right rightCore outer core : HalfOpenLatticeBox 3}
    {removeL removeR : Finset AnnularRoomIndex} {axis : Fin 3} {g : ℤ} (hg : 0 < g)
    (G : StraightCorridorShell outer core axis g)
    (hL : AnnularRoomMargins left leftCore g) (hR : AnnularRoomMargins right rightCore g)
    (hrL : removeL ⊆ annularRoomArms) (hrR : removeR ⊆ annularRoomArms) :
    Fintype.card (StraightNetworkShellSlot left leftCore right rightCore outer core removeL removeR) ≤ 60 := by
  simp only [StraightNetworkShellSlot, Fintype.card_sum, Fintype.card_coe,
    G.choices_card hg, annularRetainedChoices_card hL hg removeL hrL,
    annularRetainedChoices_card hR hg removeR hrR]
  omega

theorem straightNetworkShellCell_width {left leftCore right rightCore outer core : HalfOpenLatticeBox 3}
    {removeL removeR : Finset AnnularRoomIndex} {axis : Fin 3} {g : ℤ} (hg : 0 < g)
    (G : StraightCorridorShell outer core axis g)
    (hL : AnnularRoomMargins left leftCore g) (hR : AnnularRoomMargins right rightCore g)
    (c : StraightNetworkShellSlot left leftCore right rightCore outer core removeL removeR) (j : Fin 3) :
    g ≤ (straightNetworkShellCell c).upper j - (straightNetworkShellCell c).lower j := by
  rcases c with (c | c) | c
  · exact AnnularRetainedRoom.cell_width hL c j
  · exact AnnularRetainedRoom.cell_width hR c j
  · exact G.cell_width hg c j

private theorem rectangular_regions_disjoint_at {A B : HalfOpenLatticeBox 3} (i : Fin 3)
    (h : A.upper i ≤ B.lower i) : Disjoint A.finsetCells B.finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hA hB
  have a := (A.mem_finsetCells_iff u).mp hA i
  have b := (B.mem_finsetCells_iff u).mp hB i
  omega

private theorem unite_disjoint_region_partitions
    {UL UR NL NR DL DR : Finset (Site 3)}
    (hL : Disjoint UL NL ∧ UL ∪ NL = DL) (hR : Disjoint UR NR ∧ UR ∪ NR = DR)
    (h : Disjoint DL DR) :
    Disjoint (UL ∪ UR) (NL ∪ NR) ∧ (UL ∪ UR) ∪ (NL ∪ NR) = DL ∪ DR := by
  refine ⟨?_, ?_⟩
  · have hUL : UL ⊆ DL := hL.2 ▸ Finset.subset_union_left
    have hNL : NL ⊆ DL := hL.2 ▸ Finset.subset_union_right
    have hUR : UR ⊆ DR := hR.2 ▸ Finset.subset_union_left
    have hNR : NR ⊆ DR := hR.2 ▸ Finset.subset_union_right
    exact Finset.disjoint_union_left.mpr ⟨
      Finset.disjoint_union_right.mpr ⟨hL.1, h.mono hUL hNR⟩,
      Finset.disjoint_union_right.mpr ⟨h.symm.mono hUR hNL, hR.1⟩⟩
  · rw [← hL.2, ← hR.2]
    ac_rfl

private theorem biUnion_univ_of_disjoint_sum {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq C]
    (F : A ⊕ B → Finset C) :
    Finset.univ.biUnion F =
      (Finset.univ.biUnion fun a => F (.inl a)) ∪ (Finset.univ.biUnion fun b => F (.inr b)) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨a | b, h⟩
    · exact Or.inl ⟨a, h⟩
    · exact Or.inr ⟨b, h⟩
  · rintro (⟨a, h⟩ | ⟨b, h⟩)
    · exact ⟨.inl a, h⟩
    · exact ⟨.inr b, h⟩

private theorem corridor_shell_union_subtype (outer core : HalfOpenLatticeBox 3) :
    (Finset.univ : Finset ↥(annularGridChoices outer core)).biUnion
        (fun c => (annularGridCell outer core c.val).finsetCells) =
      (annularGridChoices outer core).biUnion (fun c => (annularGridCell outer core c).finsetCells) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨c, h⟩ => ⟨c.val, c.property, h⟩, fun ⟨c, hc, h⟩ => ⟨⟨c, hc⟩, h⟩⟩

/-- The physical arena is the disjoint union of the inner network
and the connected protective shell. The identities use actual cells
of the two rooms and their straight corridor. -/
theorem straightNetwork_protected_partition {left leftCore right rightCore outer core : HalfOpenLatticeBox 3}
    {removeL removeR : Finset AnnularRoomIndex} {axis : Fin 3} {g : ℤ} (hg : 0 < g)
    (G : StraightCorridorShell outer core axis g)
    (hL : AnnularRoomMargins left leftCore g) (hR : AnnularRoomMargins right rightCore g)
    (HL : CorridorRoomProfile outer core left leftCore axis true)
    (HR : CorridorRoomProfile outer core right rightCore axis false)
    (hrL : removeL ⊆ annularRoomArms) (hrR : removeR ⊆ annularRoomArms) :
    let U := (Finset.univ : Finset (StraightNetworkShellSlot left leftCore right rightCore outer core removeL removeR)).biUnion
        (fun c => (straightNetworkShellCell c).finsetCells)
    let N := (roomInnerNetwork left leftCore removeL ∪ roomInnerNetwork right rightCore removeR) ∪ core.finsetCells
    let arena := (left.finsetCells ∪ right.finsetCells) ∪ outer.finsetCells
    Disjoint U N ∧ U ∪ N = arena := by
  dsimp only
  have hlo : left.upper axis = outer.lower axis := HL.end_face
  have hhi : outer.upper axis = right.lower axis := HR.end_face
  have hw : outer.lower axis ≤ outer.upper axis := sub_nonneg.mp (hg.le.trans G.length)
  have hLR := rectangular_regions_disjoint_at axis (hlo.trans_le (hw.trans_eq hhi))
  have hOuterL := rectangular_regions_disjoint_at axis hlo.le
  have hOuterR := (rectangular_regions_disjoint_at axis hhi.le).symm
  rw [biUnion_univ_of_disjoint_sum, biUnion_univ_of_disjoint_sum]
  let UL := (Finset.univ : Finset (AnnularRetainedRoom left leftCore removeL)).biUnion (fun c => c.cell.finsetCells)
  let UR := (Finset.univ : Finset (AnnularRetainedRoom right rightCore removeR)).biUnion (fun c => c.cell.finsetCells)
  let UC := (Finset.univ : Finset ↥(annularGridChoices outer core)).biUnion
    (fun c => (annularGridCell outer core c.val).finsetCells)
  let N := (roomInnerNetwork left leftCore removeL ∪ roomInnerNetwork right rightCore removeR) ∪ core.finsetCells
  change Disjoint ((UL ∪ UR) ∪ UC) N ∧
    ((UL ∪ UR) ∪ UC) ∪ N = (left.finsetCells ∪ right.finsetCells) ∪ outer.finsetCells
  have hUC : UC = (annularGridChoices outer core).biUnion (fun c => (annularGridCell outer core c).finsetCells) :=
    corridor_shell_union_subtype outer core
  rw [hUC]
  exact unite_disjoint_region_partitions
    (unite_disjoint_region_partitions (retainedRoom_partition_innerNetwork hL hg hrL)
      (retainedRoom_partition_innerNetwork hR hg hrR) hLR)
    (G.partition hg.le) (Finset.disjoint_union_left.mpr ⟨hOuterL, hOuterR⟩)

private theorem regular_corridorCell_subset_outer {outer core : HalfOpenLatticeBox 3}
    (h : core.IsNestedIn outer) (c : ↥(annularGridChoices outer core)) :
    (annularGridCell outer core c.val).finsetCells ⊆ outer.finsetCells := by
  intro u hu
  have hm : u ∈ (annularGridChoices outer core).biUnion (fun r => (annularGridCell outer core r).finsetCells) :=
    Finset.mem_biUnion.mpr ⟨c.val, c.property, hu⟩
  rw [annularGridCells_cover h] at hm
  exact (Finset.mem_sdiff.mp hm).1

theorem straightNetworkShellCells_pairwiseDisjoint
    {left leftCore right rightCore outer core : HalfOpenLatticeBox 3}
    {removeL removeR : Finset AnnularRoomIndex} {axis : Fin 3} {g : ℤ} (hg : 0 < g)
    (G : StraightCorridorShell outer core axis g)
    (hL : AnnularRoomMargins left leftCore g) (hR : AnnularRoomMargins right rightCore g)
    (HL : CorridorRoomProfile outer core left leftCore axis true)
    (HR : CorridorRoomProfile outer core right rightCore axis false) :
    Pairwise fun u v : StraightNetworkShellSlot left leftCore right rightCore outer core removeL removeR =>
      Disjoint (straightNetworkShellCell u).cells (straightNetworkShellCell v).cells := by
  have hnL := hL.nested hg.le
  have hnR := hR.nested hg.le
  have hn := G.nested hg.le
  have hlo : left.upper axis = outer.lower axis := HL.end_face
  have hhi : outer.upper axis = right.lower axis := HR.end_face
  have hw : outer.lower axis ≤ outer.upper axis := sub_nonneg.mp (hg.le.trans G.length)
  have hLR := rectangular_regions_disjoint_at axis (hlo.trans_le (hw.trans_eq hhi))
  have hLC := rectangular_regions_disjoint_at axis hlo.le
  have hCR := rectangular_regions_disjoint_at axis hhi.le
  have hLSub (a : AnnularRetainedRoom left leftCore removeL) : a.cell.finsetCells ⊆ left.finsetCells := by
    intro u hu
    exact (left.mem_finsetCells_iff u).mpr (a.cell_subset_outer hnL ((a.cell.mem_finsetCells_iff u).mp hu))
  have hRSub (a : AnnularRetainedRoom right rightCore removeR) : a.cell.finsetCells ⊆ right.finsetCells := by
    intro u hu
    exact (right.mem_finsetCells_iff u).mpr (a.cell_subset_outer hnR ((a.cell.mem_finsetCells_iff u).mp hu))
  have hs {A B : HalfOpenLatticeBox 3} (h : Disjoint A.finsetCells B.finsetCells) : Disjoint A.cells B.cells := by
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp h ((A.mem_finsetCells_iff u).mpr hu) ((B.mem_finsetCells_iff u).mpr hv)
  intro a b hab
  rcases a with (l | r) | c <;> rcases b with (l' | r') | c'
  · exact AnnularRetainedRoom.pairwiseDisjoint hnL (fun he => hab (by rw [he]))
  · exact hs (hLR.mono (hLSub l) (hRSub r'))
  · exact hs (hLC.mono (hLSub l) (regular_corridorCell_subset_outer hn c'))
  · exact hs (hLR.symm.mono (hRSub r) (hLSub l'))
  · exact AnnularRetainedRoom.pairwiseDisjoint hnR (fun he => hab (by rw [he]))
  · exact hs (hCR.symm.mono (hRSub r) (regular_corridorCell_subset_outer hn c'))
  · exact hs (hLC.symm.mono (regular_corridorCell_subset_outer hn c) (hLSub l'))
  · exact hs (hCR.mono (regular_corridorCell_subset_outer hn c) (hRSub r'))
  · exact hs (annularGridCells_pairwiseDisjoint hn c.property c'.property
      (fun he => hab (by rw [show c = c' from Subtype.ext he])))

/-- The inner room and any selected arms have an actual positive prefix
tiling. Every arm inherits the two period-divisible transverse sides
of the core, while the literal prefix height stays unrestricted. -/
theorem TwoAxisCondition.exists_positiveRoomInnerNetworkPrefixes {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) : ∃ C : ℕ, 0 < C ∧
      ∀ (M : ℕ), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) →
      ∀ (room core : HalfOpenLatticeBox 3) (removed : Finset AnnularRoomIndex),
        AnnularRoomMargins room core (C : ℤ) → removed ⊆ annularRoomArms →
        (∀ j, (M : ℤ) ∣ core.upper j - core.lower j) →
        ∀ (i : Fin 4) (start : ℤ) (front : ℕ), C ≤ front →
          FiniteRegionTiling P (extrudedRegion i start front (roomInnerNetwork room core removed)) := by
  obtain ⟨C, hC, hfill⟩ := hP.exists_networkPrefixCells_threshold_four
  refine ⟨C, hC, ?_⟩
  intro M hM room core removed hRoom hr hPeriod i start front hFront
  let centre : AnnularRoomIndex := fun _ => none
  let T := insert centre removed
  let B := annularGridCell room core
  have hCen : B centre = core := rfl
  have hC' : (0 : ℤ) < C := by exact_mod_cast hC
  have hn := hRoom.nested hC'.le
  have hAr := hr.trans (annularRoomArms_subset_choices hRoom hC')
  have hReg : T.biUnion (fun c => (B c).finsetCells) = roomInnerNetwork room core removed := by
    rw [show T = insert centre removed from rfl, Finset.biUnion_insert, hCen]
    rfl
  have hOne (c : AnnularRoomIndex) (hc : c ∈ removed) :
      Disjoint (B c).finsetCells core.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have ht : z ∈ (annularGridChoices room core).biUnion (fun c => (B c).finsetCells) :=
      Finset.mem_biUnion.mpr ⟨c, hAr hc, hz⟩
    rw [annularGridCells_cover hn] at ht
    exact (Finset.mem_sdiff.mp ht).2 hz'
  rw [← hReg]
  apply hfill M hM i T B start front hFront
  · intro c hc e he hne
    change Disjoint (B c).finsetCells (B e).finsetCells
    rcases Finset.mem_insert.mp hc with hc | hc <;> rcases Finset.mem_insert.mp he with he | he
    · exact (hne (hc.trans he.symm)).elim
    · rw [hc, hCen]
      exact (hOne e he).symm
    · rw [he, hCen]
      exact hOne c hc
    · exact annularGridCells_pairwiseDisjoint hn (hAr hc) (hAr he) hne
  · intro c _ j
    exact hRoom j (c j)
  · intro c hc
    rcases Finset.mem_insert.mp hc with hc | hc
    · exact ⟨0, fun j _ => by rw [hc, hCen]; exact hPeriod j⟩
    · obtain ⟨j, side, rfl⟩ := mem_annularRoomArms.mp (hr hc)
      refine ⟨j, fun k hk => ?_⟩
      change (M : ℤ) ∣ (annularGridInterval room core k (annularArmIndex j side k)).2 -
        (annularGridInterval room core k (annularArmIndex j side k)).1
      simpa only [annularArmIndex, Function.update_of_ne hk, annularGridInterval] using hPeriod k

private theorem extrudedRegion_union_of_base (i : Fin 4) (start : ℤ) (front : ℕ)
    (A B : Finset (Site 3)) :
    extrudedRegion i start front (A ∪ B) =
      extrudedRegion i start front A ∪ extrudedRegion i start front B := by
  ext u
  simp only [mem_extrudedRegion, Finset.mem_union]
  tauto

/-- The lower network of two attached rooms and a period-aligned inner
corridor tiles over the same arbitrary sufficiently long prefix. -/
theorem TwoAxisCondition.exists_positiveStraightNetworkPrefixes {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) : ∃ C : ℕ, 0 < C ∧
      ∀ (M : ℕ), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) →
      ∀ (left leftCore right rightCore outer core : HalfOpenLatticeBox 3) (axis : Fin 3)
        (removeL removeR : Finset AnnularRoomIndex),
        StraightCorridorShell outer core axis (C : ℤ) →
        AnnularRoomMargins left leftCore (C : ℤ) → AnnularRoomMargins right rightCore (C : ℤ) →
        CorridorRoomProfile outer core left leftCore axis true →
        CorridorRoomProfile outer core right rightCore axis false →
        removeL ⊆ annularRoomArms → removeR ⊆ annularRoomArms →
        (∀ j, (M : ℤ) ∣ leftCore.upper j - leftCore.lower j) →
        (∀ j, (M : ℤ) ∣ rightCore.upper j - rightCore.lower j) →
        (∀ j ≠ axis, (M : ℤ) ∣ core.upper j - core.lower j) →
        ∀ (i : Fin 4) (start : ℤ) (front : ℕ), C ≤ front →
          FiniteRegionTiling P (extrudedRegion i start front
            ((roomInnerNetwork left leftCore removeL ∪ roomInnerNetwork right rightCore removeR) ∪ core.finsetCells)) := by
  obtain ⟨CR, hCR, hRoom⟩ := hP.exists_positiveRoomInnerNetworkPrefixes
  obtain ⟨CC, _, hCorr⟩ := hP.exists_networkPrefixPrism_threshold_four
  let C := max CR CC
  have hRc : CR ≤ C := le_max_left _ _
  have hCc : CC ≤ C := le_max_right _ _
  have hRcz : (CR : ℤ) ≤ C := by exact_mod_cast hRc
  have hCcz : (CC : ℤ) ≤ C := by exact_mod_cast hCc
  have hC : 0 < C := hCR.trans_le hRc
  have hCz : (0 : ℤ) < C := by exact_mod_cast hC
  refine ⟨C, hC, ?_⟩
  intro M hM left leftCore right rightCore outer core axis removeL removeR G hL hR HL HR hrL hrR
    hpL hpR hpC i start front hFront
  have hLo : core.lower axis = outer.lower axis := G.lower_end
  have hHi : core.upper axis = outer.upper axis := G.upper_end
  have hLn : left.upper axis = outer.lower axis := HL.end_face
  have hRn : outer.upper axis = right.lower axis := HR.end_face
  have hUnd : outer.lower axis ≤ outer.upper axis := sub_nonneg.mp (hCz.le.trans G.length)
  have hT₁ := hRoom M hM left leftCore removeL
    (fun j c => hRcz.trans (hL j c)) hrL hpL i start front (hRc.trans hFront)
  have hT₂ := hRoom M hM right rightCore removeR
    (fun j c => hRcz.trans (hR j c)) hrR hpR i start front (hRc.trans hFront)
  have hG : (CC : ℤ) ≤ core.upper axis - core.lower axis := by
    rw [hHi, hLo]
    exact hCcz.trans G.length
  have hn := G.nested hCz.le
  have hTC := hCorr M hM i axis core start front (hCc.trans hFront) hG (fun j => (hn j).2.1) hpC
  have hSubL : roomInnerNetwork left leftCore removeL ⊆ left.finsetCells :=
    (retainedRoom_partition_innerNetwork hL hCz hrL).2 ▸ Finset.subset_union_right
  have hSubR : roomInnerNetwork right rightCore removeR ⊆ right.finsetCells :=
    (retainedRoom_partition_innerNetwork hR hCz hrR).2 ▸ Finset.subset_union_right
  have hSubC := hn.finsetCells_subset
  have hLR := (rectangular_regions_disjoint_at axis (hLn.trans_le (hUnd.trans_eq hRn))).mono hSubL hSubR
  have hLC := (rectangular_regions_disjoint_at axis hLn.le).mono hSubL hSubC
  have hRC := (rectangular_regions_disjoint_at axis hRn.le).symm.mono hSubR hSubC
  have hLRtile := hT₁.union hT₂ (extrudedRegion_disjoint i start front hLR)
  rw [extrudedRegion_union_of_base, extrudedRegion_union_of_base]
  refine hLRtile.union hTC ?_
  exact Finset.disjoint_union_left.mpr
    ⟨extrudedRegion_disjoint i start front hLC, extrudedRegion_disjoint i start front hRC⟩

end ContinuousRectangleTilings
