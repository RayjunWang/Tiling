import Theorems.RectangleTilingsWholeRoomAttachment

/-! Construct actual retained owner cells for bounded waiting obstacles,
while arbitrarily long separated lane enclosures remain removed. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior

def waitingExteriorCount (native lanes : ℕ) : ℕ :=
  ((2 * (native + lanes) + 2) * (2 * (native + lanes) + 2)) ^ 3 + 27 * lanes

theorem waitingExteriorCount_mono {a b c e : ℕ} (hab : a ≤ b) (hce : c ≤ e) :
    waitingExteriorCount a c ≤ waitingExteriorCount b e := by
  unfold waitingExteriorCount
  gcongr

/-- The room scale is chosen after the finite inventory and chart
processor thresholds, independently of all physical locations. -/
def waitingRoomScale (native lanes fat clearance : ℕ) : ℕ :=
  waitingExteriorCount native lanes * fat + 27 * fat + clearance + 1

theorem waitingRoomScale_bounds (native lanes fat clearance : ℕ) :
    0 < waitingRoomScale native lanes fat clearance ∧
      27 * fat < waitingRoomScale native lanes fat clearance ∧
      waitingExteriorCount native lanes * fat < waitingRoomScale native lanes fat clearance ∧
      clearance ≤ waitingRoomScale native lanes fat clearance := by
  unfold waitingRoomScale
  omega

/-- Every site immediately across a rectangular face avoids every
one-separated obstacle, including tangential points away from the corner. -/
theorem HalfOpenLatticeBox.face_neighbor_avoids
    (W R : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hPos : ∀ j, W.lower j < W.upper j) (x : Site 3)
    (hTang : ∀ j ≠ axis, W.lower j ≤ x j ∧ x j < W.upper j)
    (hPlane : x axis = (if reflected then W.lower axis - 1 else W.upper axis))
    (hSep : W.SeparatedBy R 1) : x ∉ R.finsetCells := by
  intro hx
  have hr := (R.mem_finsetCells_iff _).mp hx
  obtain ⟨j, hs | hs⟩ := hSep
  all_goals
    have hp := hPos j
    have hxj := hr j
    by_cases hj : j = axis
    · subst j
      cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hPlane <;> omega
    · have ht := hTang j hj
      omega

private theorem short_room_free_face
    (B W : HalfOpenLatticeBox 3) (hNest : W.IsNestedIn B)
    (hShort : W.upper 0 - W.lower 0 < B.upper 0 - B.lower 0) :
    ∃ reflected : Bool, if reflected then B.lower 0 < W.lower 0 else W.upper 0 < B.upper 0 := by
  by_cases h : W.upper 0 < B.upper 0
  · exact ⟨false, h⟩
  · refine ⟨true, ?_⟩
    have hn := hNest 0
    simp only [if_true]
    omega

private theorem exposed_room_face {V ι : Type} [Fintype V]
    (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3)
    (I : Finset ι) (R : ι → HalfOpenLatticeBox 3) (v : V)
    (hNest : (W v).IsNestedIn B) (hPos : ∀ j, (W v).lower j < (W v).upper j)
    (hShort : (W v).upper 0 - (W v).lower 0 < B.upper 0 - B.lower 0)
    (hPair : ∀ k, k ≠ v → (W v).SeparatedBy (W k) 1)
    (hClear : ∀ r ∈ I, (W v).SeparatedBy (R r) 1) :
    ∃ reflected : Bool, ∀ x : Site 3,
      (∀ j ≠ (0 : Fin 3), (W v).lower j ≤ x j ∧ x j < (W v).upper j) →
      x 0 = (if reflected then (W v).lower 0 - 1 else (W v).upper 0) →
      x ∈ B.finsetCells \ ((Finset.univ.biUnion fun k => (W k).finsetCells) ∪
        I.biUnion fun r => (R r).finsetCells) := by
  classical
  obtain ⟨reflected, hFace⟩ := short_room_free_face B (W v) hNest hShort
  refine ⟨reflected, fun x hTang hPlane => ?_⟩
  apply Finset.mem_sdiff.mpr
  constructor
  · apply (B.mem_finsetCells_iff _).mpr
    intro j
    by_cases hj : j = 0
    · subst j
      have hn := hNest 0
      have hp := hPos 0
      cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace hPlane <;> omega
    · exact ⟨(hNest j).1.trans (hTang j hj).1, (hTang j hj).2.trans_le (hNest j).2.2⟩
  · intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
      by_cases he : k = v
      · subst k
        have hh := ((W v).mem_finsetCells_iff _).mp hk 0
        cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hPlane <;> omega
      · exact (W v).face_neighbor_avoids (W k) 0 reflected hPos x hTang hPlane (hPair k he) hk
    · obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
      exact (W v).face_neighbor_avoids (R r) 0 reflected hPos x hTang hPlane (hClear r hr) hx

/-- Complete geometric ownership: the output chart is the exact lane
complement, and every whole bounded native room is one retained cell.
All ownership and free-face contacts are constructed from the boxes. -/
theorem exists_waitingChart_with_owned_rooms {V ι : Type} [Fintype V]
    (fat C : ℕ) (hFat : 0 < fat) (hC : 0 < C) (hGrid : 27 * fat < C)
    (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3)
    (I : Finset ι) (R : ι → HalfOpenLatticeBox 3)
    (hWide : waitingExteriorCount (Fintype.card V) I.card * fat < C)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hWEndpoints : ∀ v, HasRegularEndpoints B C (W v))
    (hWNest : ∀ v, (W v).IsNestedIn B)
    (hWWidth : ∀ v j, (C : ℤ) ≤ (W v).upper j - (W v).lower j)
    (hWShort : ∀ v j, (W v).upper j - (W v).lower j < B.upper j - B.lower j)
    (hWPair : Pairwise fun v w => (W v).SeparatedBy (W w) 1)
    (hNest : ∀ r ∈ I, (R r).IsNestedIn B)
    (hInner : ∀ r ∈ I, ∀ j, (C : ℤ) ≤ (R r).upper j - (R r).lower j)
    (hNonspan : ∀ r ∈ I, NonspanningTwo B (R r))
    (hLower : ∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (R r).lower j - B.lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (R r).upper j)
    (hPair : (I : Set ι).Pairwise fun r t => (R r).SeparatedBy (R t) (6 * (C : ℤ) + 1))
    (hClear : ∀ r ∈ I, ∀ v, (R r).SeparatedBy (W v) (3 * (C : ℤ) + 1)) :
    ∃ A : ExteriorFatChart fat (B.finsetCells \ I.biUnion fun r => (R r).finsetCells),
      A.count ≤ waitingExteriorCount (Fintype.card V) I.card + Fintype.card V ∧
      ∃ owner : V → Fin A.count, Function.Injective owner ∧
        ∀ v, A.cell (owner v) = W v := by
  classical
  have hC' : (0 : ℤ) < C := Int.natCast_pos.mpr hC
  have hWPos (v : V) (j : Fin 3) : (W v).lower j < (W v).upper j := by
    have hw := hWWidth v j
    omega
  have hWNonspan (v : V) : NonspanningTwo B (W v) := by
    have hg (j : Fin 3) : B.lower j < (W v).lower j ∨ (W v).upper j < B.upper j := by
      have hn := hWNest v j
      have hs := hWShort v j
      omega
    exact ⟨0, 1, by decide, hg 0, hg 1⟩
  have hWC : RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))) := by
    have hp := connected_exterior Finset.univ B W (fun v _ => hWNest v)
      (fun v _ => hWPos v) (fun v _ => hWNonspan v) (fun v _ w _ h => hWPair h)
    have he : (cohortCommonExterior B Finset.univ W : Set (Site 3)) =
        B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3)) := by
      ext x
      simp only [cohortCommonExterior, Finset.mem_coe, Finset.mem_sdiff,
        HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff]
    rw [he] at hp
    intro u v hu hv
    apply Relation.ReflTransGen.mono ?_ (hp hu hv)
    rintro x z ⟨hx, hz, axis, hs, he⟩
    exact ⟨hx, hz, axis, hs.imp Eq.symm Eq.symm, he⟩
  have hWNe : (B.finsetCells \ Finset.univ.biUnion fun v => (W v).finsetCells).Nonempty := by
    cases isEmpty_or_nonempty V with
    | inl he =>
      letI := he
      refine ⟨B.lower, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · apply (B.mem_finsetCells_iff _).mpr
        intro j
        have hb := hB j
        exact ⟨le_rfl, by omega⟩
      · simp
    | inr he =>
      let v : V := Classical.choice he
      obtain ⟨reflected, hFace⟩ := short_room_free_face B (W v) (hWNest v) (hWShort v 0)
      exact ⟨_, enclosureFaceNeighborSite_mem_exterior B Finset.univ W v (Finset.mem_univ _)
        (W v) rfl 0 reflected (hWNest v) (hWPos v) hFace
        (fun k _ hk => hWPair hk.symm)⟩
  obtain ⟨A, hCount⟩ := exists_centralForeignChart fat C hFat hC hGrid B W I R hB
    hWEndpoints hWC hWNe hNest hInner hNonspan hLower hUpper hPair hClear
  let exterior := B.finsetCells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪
    I.biUnion fun r => (R r).finsetCells)
  have hDis (v : V) : Disjoint exterior (W v).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx hv
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hv⟩))
  have hFace (v : V) : ∃ axis : Fin 3, ∃ reflected : Bool, ∀ x : Site 3,
      (∀ j ≠ axis, (W v).lower j ≤ x j ∧ x j < (W v).upper j) →
      x axis = (if reflected then (W v).lower axis - 1 else (W v).upper axis) → x ∈ exterior := by
    obtain ⟨reflected, h⟩ := exposed_room_face B W I R v (hWNest v) (hWPos v) (hWShort v 0)
      (fun k hk => hWPair hk.symm)
      (fun r hr => by
        obtain ⟨j, hs | hs⟩ := hClear r hr v
        · exact ⟨j, Or.inr (by omega)⟩
        · exact ⟨j, Or.inl (by omega)⟩)
    exact ⟨0, reflected, h⟩
  have hFatC : fat ≤ C := by omega
  obtain ⟨D, hDCount, _, owner, hOwner⟩ := A.attach_wholeRooms W
    (fun v j => (Int.ofNat_le.mpr hFatC).trans (hWWidth v j)) hWPos
    (fun v j => (Int.ofNat_lt.mpr (lt_of_le_of_lt (Nat.mul_le_mul_right fat hCount) hWide)).trans_le
      (hWWidth v j)) hDis (fun _ _ h => (hWPair h).disjoint_finsetCells (by omega)) hFace
  have hExact : exterior ∪ Finset.univ.biUnion (fun v => (W v).finsetCells) =
      B.finsetCells \ I.biUnion (fun r => (R r).finsetCells) := by
    ext x
    simp only [exterior, Finset.mem_union, Finset.mem_sdiff]
    have hWIn : x ∈ Finset.univ.biUnion (fun v => (W v).finsetCells) → x ∈ B.finsetCells := by
      rintro hx
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hx
      exact (B.mem_finsetCells_iff _).mpr (fun j =>
        ⟨(hWNest v j).1.trans (((W v).mem_finsetCells_iff _).mp hv j).1,
          (((W v).mem_finsetCells_iff _).mp hv j).2.trans_le (hWNest v j).2.2⟩)
    have hWR : Disjoint (Finset.univ.biUnion fun v => (W v).finsetCells)
        (I.biUnion fun r => (R r).finsetCells) := by
      apply Finset.disjoint_left.mpr
      intro y hy hz
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨r, hr, hz⟩ := Finset.mem_biUnion.mp hz
      exact Finset.disjoint_left.mp ((hClear r hr v).disjoint_finsetCells (by omega)) hz hv
    have hn : x ∈ Finset.univ.biUnion (fun v => (W v).finsetCells) →
        x ∉ I.biUnion (fun r => (R r).finsetCells) :=
      fun hx hz => Finset.disjoint_left.mp hWR hx hz
    tauto
  have hOwnerInj := D.mark_injective_of_disjoint_cells (Int.natCast_pos.mpr hFat) W owner hOwner
    (fun _ _ h => (hWPair h).disjoint_finsetCells (by omega))
  have hBound : D.count ≤ waitingExteriorCount (Fintype.card V) I.card + Fintype.card V := by
    rw [hDCount]
    exact Nat.add_le_add_right hCount _
  have hPackage : ∃ D : ExteriorFatChart fat
      (exterior ∪ Finset.univ.biUnion fun v => (W v).finsetCells),
      D.count ≤ waitingExteriorCount (Fintype.card V) I.card + Fintype.card V ∧
      ∃ owner : V → Fin D.count, Function.Injective owner ∧
        ∀ v, D.cell (owner v) = W v := ⟨D, hBound, owner, hOwnerInj, hOwner⟩
  exact hExact ▸ hPackage

/-- Starting with literal bounded raw boxes, select regular enclosing
rooms, construct their actual lane-complement chart, and derive exact
owner clearance. Only genuine ambient contacts can use closed faces.
The lane lengths have no upper bound. -/
theorem exists_waitingChart_owners_of_raw_boxes {V ι : Type} [Fintype V]
    (fat clearance C bound : ℕ) (hFat : 0 < fat) (hC : 0 < C)
    (hGrid : 27 * fat < C)
    (B : HalfOpenLatticeBox 3) (port : V → HalfOpenLatticeBox 3)
    (I : Finset ι) (R : ι → HalfOpenLatticeBox 3)
    (hWideLanes : waitingExteriorCount (Fintype.card V) I.card * fat < C)
    (hClearance : clearance ≤ C)
    (hB : ∀ j, ((bound + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper j - B.lower j)
    (hPortNest : ∀ v, (port v).IsNestedIn B)
    (hPortPos : ∀ v j, (port v).lower j < (port v).upper j)
    (hPortBound : ∀ v j, (port v).upper j - (port v).lower j ≤ (bound : ℤ))
    (hPortLower : ∀ v j, (port v).lower j = B.lower j ∨ (C : ℤ) ≤ (port v).lower j - B.lower j)
    (hPortUpper : ∀ v j, (port v).upper j = B.upper j ∨ (C : ℤ) ≤ B.upper j - (port v).upper j)
    (hPortPair : Pairwise fun v w => (port v).SeparatedBy (port w) (6 * (C : ℤ) + 1))
    (hNest : ∀ r ∈ I, (R r).IsNestedIn B)
    (hInner : ∀ r ∈ I, ∀ j, (C : ℤ) ≤ (R r).upper j - (R r).lower j)
    (hNonspan : ∀ r ∈ I, NonspanningTwo B (R r))
    (hLower : ∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (R r).lower j - B.lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (R r).upper j)
    (hPair : (I : Set ι).Pairwise fun r t => (R r).SeparatedBy (R t) (6 * (C : ℤ) + 1))
    (hClear : ∀ r ∈ I, ∀ v, (R r).SeparatedBy (port v) (6 * (C : ℤ) + 1)) :
    ∃ (room : V → HalfOpenLatticeBox 3), NativeRoomGeometry C bound B port room ∧
      ∃ A : ExteriorFatChart fat (B.finsetCells \ I.biUnion fun r => (R r).finsetCells),
        A.count ≤ waitingExteriorCount (Fintype.card V) I.card + Fintype.card V ∧
        ∃ owner : V → Fin A.count, Function.Injective owner ∧
          (∀ v, A.cell (owner v) = room v) ∧
          (∀ v, (port v).IsNestedIn (A.cell (owner v))) ∧
          (∀ v, A.HoleClear clearance (owner v) (port v)) := by
  classical
  obtain ⟨room, G⟩ := exists_nativeRoomGeometry C bound hC B port
    (fun j => by have h := hB j; push_cast at h ⊢; omega)
    hPortNest hPortPos hPortBound hPortLower hPortUpper
  have hWPair : Pairwise fun v w => (room v).SeparatedBy (room w) 1 := by
    intro v w hne
    exact controlled_enclosures_separated (port v) (port w) (room v) (room w) C 1
      (G.expansion v) (G.expansion w) (hPortPair hne)
  have hRWC (r : ι) (hr : r ∈ I) (v : V) :
      (R r).SeparatedBy (room v) (3 * (C : ℤ) + 1) := by
    obtain ⟨j, hs | hs⟩ := hClear r hr v
    · exact ⟨j, Or.inl (by have h := G.expansion v j; omega)⟩
    · exact ⟨j, Or.inr (by have h := G.expansion v j; omega)⟩
  obtain ⟨A, hCount, owner, hInj, hCell⟩ := exists_waitingChart_with_owned_rooms fat C
    hFat hC hGrid B room I R hWideLanes
    (fun j => by have h := hB j; push_cast at h; omega)
    G.endpoints G.inside (fun v j => (G.width v j).1)
    (fun v j => by have h := hB j; have hw := (G.width v j).2; push_cast at h hw; omega)
    hWPair hNest hInner hNonspan hLower hUpper hPair hRWC
  exact ⟨room, G, A, hCount, owner, hInj, hCell,
    (fun v => by rw [hCell v]; exact G.contains v),
    G.holeClear_in_markedChart A (Int.natCast_pos.mpr hFat) Finset.sdiff_subset owner hCell clearance hClearance⟩

end ContinuousRectangleTilings
