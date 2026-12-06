import Theorems.RectangleTilingsAttachExteriorCharts
import Theorems.RectangleTilingsNativeArmSleeveChart
import Theorems.RectangleTilingsProtectedPuncturePartition
import Theorems.RectangleTilingsNetworkAnnularShell

/-! Exact connected shell patches of regular rooms with selected open arms. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Keep only the actual room shell cells outside occupied entrance
or corridor arms. Each room contributes at most 26 literal cells. -/
theorem AnnularRoomMargins.exists_retainedExteriorChart
    {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (h : AnnularRoomMargins outer inner g) (hg : 0 < g)
    (removed : Finset AnnularRoomIndex) (hRemoved : removed ⊆ annularRoomArms) :
    ∃ A : ExteriorFatChart g ((outer.finsetCells \ inner.finsetCells) \
        removed.biUnion (fun c => (annularGridCell outer inner c).finsetCells)),
      A.count ≤ 26 ∧
      ∀ c : AnnularRetainedRoom outer inner removed, ∃ v, A.cell v = c.cell := by
  classical
  let I := AnnularRetainedRoom outer inner removed
  let count := (annularRetainedChoices outer inner removed).card
  let e : Fin count ≃ I := (annularRetainedChoices outer inner removed).equivFin.symm
  obtain ⟨r, hr⟩ := annularRetainedChoices_nonempty h hg hRemoved
  let root : I := ⟨r, hr⟩
  let box (v : Fin count) := (e v).cell
  have hNest := h.nested hg.le
  have hFull := AnnularRetainedRoom.cover hNest (hRemoved.trans (annularRoomArms_subset_choices h hg))
  have hCover : (Finset.univ : Finset (Fin count)).biUnion (fun v => (box v).finsetCells) =
        (outer.finsetCells \ inner.finsetCells) \ removed.biUnion (fun c => (annularGridCell outer inner c).finsetCells) := by
    rw [← hFull]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ => ⟨e v, hv⟩, fun ⟨v, hv⟩ => ⟨e.symm v, by simpa [box] using hv⟩⟩
  have hDis : Pairwise fun v w => Disjoint (box v).cells (box w).cells :=
    fun _ _ hn => AnnularRetainedRoom.pairwiseDisjoint hNest (fun he => hn (e.injective he))
  have hConn (v : Fin count) :
      Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent g (box u) (box v)) (e.symm root) v := by
    have hp := AnnularRetainedRoom.connected h hg hRemoved root (e v)
    have ht : Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent g (box u) (box v))
        (e.symm root) (e.symm (e v)) := Relation.ReflTransGen.lift e.symm
      (fun u v he => (by
        simpa only [box, Equiv.apply_symm_apply] using AnnularRetainedRoom.adjacent_fatFace h he :
        FatRectangularFaceAdjacent g (box (e.symm u)) (box (e.symm v)))) hp
    simpa only [Equiv.symm_apply_apply] using ht
  let A : ExteriorFatChart g _ := ⟨count, box, e.symm root, hCover, hDis,
    fun v => AnnularRetainedRoom.cell_width h (e v), hConn⟩
  exact ⟨A, annularRetainedChoices_card_le h hg removed hRemoved, fun c => ⟨e.symm c, by simp [A, box]⟩⟩

/-- On either wall, the actual outer corner is retained for every
collection of occupied central face arms. -/
theorem annularRetainedCorner_mem {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (h : AnnularRoomMargins outer inner g) (hg : 0 < g)
    {removed : Finset AnnularRoomIndex} (hRemoved : removed ⊆ annularRoomArms)
    (i : Fin 3) (side : Bool) :
    (fun j => some (if j = i then side else false)) ∈ annularRetainedChoices outer inner removed := by
  let c : AnnularRoomIndex := fun j => some (if j = i then side else false)
  apply Finset.mem_sdiff.mpr
  refine ⟨(mem_annularGridChoices outer inner c).mpr ⟨fun j => ?_, ⟨i, by simp [c]⟩⟩, ?_⟩
  · have hw := h j (c j)
    change (annularGridInterval outer inner j (c j)).1 < (annularGridInterval outer inner j (c j)).2
    omega
  · intro hm
    obtain ⟨k, b, he⟩ := mem_annularRoomArms.mp (hRemoved hm)
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ k := exists_ne k
    have hz := congrFun he j
    simp [annularArmIndex, Function.update_of_ne hj] at hz

/-- Restore the regular room shells in a common exterior while raw
native boxes and protected tube cores stay removed. An actual unit
neighbor at each corner supplies the full fat attachment in the common
endpoint atlas. Every original background receiver cell is retained. -/
theorem exists_attachRegularRoomShells {V : Type} [Fintype V]
    (base reserved : Finset (Site 3)) (room core : V → HalfOpenLatticeBox 3)
    (arms : V → Finset AnnularRoomIndex) (fat : ℤ) (hFat : 0 < fat)
    (hRoom : ∀ v, AnnularRoomMargins (room v) (core v) fat)
    (hArms : ∀ v, arms v ⊆ annularRoomArms)
    (hInside : ∀ v, (room v).finsetCells ⊆ base \ reserved)
    (hPair : Pairwise fun v w => Disjoint (room v).finsetCells (room w).finsetCells)
    (levels : Fin 3 → Finset ℤ) (hCuts : ∀ v j,
      ((room v).lower j ∈ levels j ∧ (room v).upper j ∈ levels j) ∧
      ((core v).lower j ∈ levels j ∧ (core v).upper j ∈ levels j))
    (hGap : ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → fat ≤ y - x) :
    let bulk := base \ (reserved ∪ Finset.univ.biUnion fun v => (room v).finsetCells)
    let occupied (v : V) := (core v).finsetCells ∪
      (arms v).biUnion fun a => (annularGridCell (room v) (core v) a).finsetCells
    ∀ (A : ExteriorFatChart fat bulk),
      (∀ v, (A.cell v).IsGridCell levels) →
      (∀ v, ∃ c : AnnularRetainedRoom (room v) (core v) (arms v),
        ∃ x ∈ c.cell.cells, ∃ y ∈ bulk, WireGridAdjacent y x) →
      ∃ B : ExteriorFatChart fat (base \ (reserved ∪ Finset.univ.biUnion occupied)),
        B.count ≤ A.count + 26 * Fintype.card V ∧
        (∀ v : Fin A.count, ∃ w, B.cell w = A.cell v) ∧
        ∀ v (c : AnnularRetainedRoom (room v) (core v) (arms v)), ∃ w, B.cell w = c.cell := by
  classical
  intro bulk occupied A hGrid hTouch
  let pieces (v : V) := ((room v).finsetCells \ (core v).finsetCells) \
    (arms v).biUnion (fun a => (annularGridCell (room v) (core v) a).finsetCells)
  choose patch hCounts hPatch using fun v => (hRoom v).exists_retainedExteriorChart hFat (arms v) (hArms v)
  have hPiece (v : V) : pieces v = (room v).finsetCells \ occupied v := by
    ext x
    simp only [pieces, occupied, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨⟨hR, hC⟩, hA⟩ => ⟨hR, fun h => h.elim hC hA⟩,
      fun ⟨hR, h⟩ => ⟨⟨hR, fun hC => h (Or.inl hC)⟩, fun hA => h (Or.inr hA)⟩⟩
  have hSub (v : V) : pieces v ⊆ (room v).finsetCells :=
    Finset.sdiff_subset.trans Finset.sdiff_subset
  have hOutside (v : V) : Disjoint bulk (pieces v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hv
    exact (Finset.mem_sdiff.mp hx).2
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hSub v hv⟩))
  have hApart : Pairwise fun v w => Disjoint (pieces v) (pieces w) :=
    fun v w h => (hPair h).mono (hSub v) (hSub w)
  have hAttach (v : V) : ∃ u j, FatRectangularFaceAdjacent fat (A.cell u) ((patch v).cell j) := by
    obtain ⟨c, x, hx, y, hy, hStep⟩ := hTouch v
    obtain ⟨j, hj⟩ := hPatch v c
    obtain ⟨u, _, hy'⟩ := Finset.mem_biUnion.mp (A.cover.symm ▸ hy)
    refine ⟨u, j, ?_⟩
    rw [hj]
    have hDis : Disjoint (A.cell u).cells c.cell.cells := by
      apply Set.disjoint_left.mpr
      intro z hz hc
      exact Finset.disjoint_left.mp (hOutside v) (A.cell_subset u (((A.cell u).mem_finsetCells_iff z).mpr hz))
        ((patch v).cell_subset j (hj.symm ▸ ((c.cell.mem_finsetCells_iff z).mpr hc)))
    apply FatRectangularFaceAdjacent.of_unit_contact_with_cut_gap (((A.cell u).mem_finsetCells_iff y).mp hy')
      hx hDis hStep levels (fun k => ⟨(hGrid u k).1, (hGrid u k).2.1⟩) _ hGap
    intro k
    obtain ⟨⟨hl, hu⟩, ⟨hcl, hcu⟩⟩ := hCuts v k
    change (annularGridInterval (room v) (core v) k (c.val k)).1 ∈ levels k ∧
      (annularGridInterval (room v) (core v) k (c.val k)).2 ∈ levels k
    cases he : c.val k with
    | none => exact ⟨hcl, hcu⟩
    | some b =>
      cases b
      · exact ⟨hl, hcl⟩
      · exact ⟨hcu, hu⟩
  obtain ⟨C, hC, hOld, hLocal⟩ := A.attach_preserving pieces patch hOutside hApart hAttach
  have hOccupied (v : V) : occupied v ⊆ (room v).finsetCells := by
    apply Finset.union_subset ((hRoom v).nested hFat.le).finsetCells_subset
    intro x hx
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hx
    apply ((room v).mem_finsetCells_iff x).mpr
    intro j
    have hn := (hRoom v).nested hFat.le j
    have hp := ((annularGridCell (room v) (core v) a).mem_finsetCells_iff x).mp ha j
    cases he : a j with
    | none => simp [annularGridCell, annularGridInterval, he] at hp; omega
    | some side =>
      cases side <;> simp [annularGridCell, annularGridInterval, he] at hp <;> omega
  have hExact := protected_enclosure_partition base reserved Finset.univ
    (fun v => (room v).finsetCells) occupied
    (fun v _ => hInside v) (fun v _ => hOccupied v) (fun _ _ _ _ hn => hPair hn)
  have hE : bulk ∪ Finset.univ.biUnion pieces = base \ (reserved ∪ Finset.univ.biUnion occupied) := by
    rw [show Finset.univ.biUnion pieces = Finset.univ.biUnion (fun v => (room v).finsetCells \ occupied v) from
      Finset.biUnion_congr rfl (fun i _ => hPiece i)]
    exact hExact
  have transport : ∀ {U U' : Finset (Site 3)} (he : U = U') (C : ExteriorFatChart fat U),
      ∃ D : ExteriorFatChart fat U', D.count = C.count ∧
        ∀ w : Fin C.count, ∃ j, D.cell j = C.cell w := by
    intro U U' he Q
    subst U'
    exact ⟨Q, rfl, fun w => ⟨w, rfl⟩⟩
  obtain ⟨B, hn, hKeep⟩ := transport hE C
  refine ⟨B, ?_, ?_, ?_⟩
  · calc
      B.count = A.count + ∑ v, (patch v).count := hn.trans hC
      _ ≤ A.count + ∑ _ : V, 26 := Nat.add_le_add_left (Finset.sum_le_sum (fun v _ => hCounts v)) _
      _ = _ := by simp [Nat.mul_comm]
  · intro v
    obtain ⟨w, hw⟩ := hOld v
    obtain ⟨j, hj⟩ := hKeep w
    exact ⟨j, hj.trans hw⟩
  · intro v c
    obtain ⟨w, hw⟩ := hPatch v c
    obtain ⟨j, hj⟩ := hLocal v w
    obtain ⟨k, hk⟩ := hKeep j
    exact ⟨k, hk.trans (hj.trans hw)⟩

end ContinuousRectangleTilings
