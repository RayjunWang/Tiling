import Theorems.RectangleTilingsOpenCornerPatchAttachment
import Theorems.RectangleTilingsWholeFingerPositiveOutlets

/-! Refine receiver host cells while retaining the original routing connections. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.face_of_wide_partial_interface_precise
    {fat : ℕ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (enclosure neighbor : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hFat : 0 < fat) (hNested : region ⊆ enclosure.finsetCells)
    (hMeet : if reflected then enclosure.lower axis = neighbor.upper axis
      else enclosure.upper axis = neighbor.lower axis)
    (hWindow : ∀ j ≠ axis, ((A.count * fat : ℕ) : ℤ) <
      min (enclosure.upper j) (neighbor.upper j) - max (enclosure.lower j) (neighbor.lower j))
    (hFree : ∀ x ∈ enclosure.finsetCells, (if reflected then x axis = enclosure.lower axis
      else x axis + 1 = enclosure.upper axis) → x ∈ region)
    (hInside : enclosure.lower axis < enclosure.upper axis)
    (hNeighbor : neighbor.lower axis < neighbor.upper axis) :
    ∃ v, (if reflected then (A.cell v).lower axis = neighbor.upper axis
      else (A.cell v).upper axis = neighbor.lower axis) ∧
      ∀ j ≠ axis, (fat : ℤ) ≤ min ((A.cell v).upper j) (neighbor.upper j) -
        max ((A.cell v).lower j) (neighbor.lower j) := by
  obtain ⟨v, k, hFace, hOverlap⟩ := A.face_of_wide_partial_interface enclosure neighbor axis reflected
    hFat hNested hMeet hWindow hFree hInside
  have hp (j) : (A.cell v).lower j < (A.cell v).upper j := by
    have hh := A.width v j
    have hf : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
    omega
  have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hp ((A.cell_subset v).trans hNested)
  have hk : k = axis := by
    by_contra hka
    have hh := hOverlap axis (Ne.symm hka)
    have hl := le_max_left (neighbor.lower axis) ((A.cell v).lower axis)
    have hr := le_max_right (neighbor.lower axis) ((A.cell v).lower axis)
    have hu := min_le_left (neighbor.upper axis) ((A.cell v).upper axis)
    have hv := min_le_right (neighbor.upper axis) ((A.cell v).upper axis)
    have hb := hb axis
    have hf : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hMeet <;> omega
  subst k
  refine ⟨v, ?_, fun j hj => by simpa only [min_comm, max_comm] using hOverlap j hj⟩
  have hb := hb axis
  have hp := hp axis
  cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hMeet ⊢
  · rcases hFace with h | h
    · omega
    · exact h
  · rcases hFace with h | h
    · exact h.symm
    · omega

/-- Replace every old cell by a constant-size connected patch. Every
nonclosed old face stays free, so the original chart graph survives.
All patch cells are retained verbatim, including old unmodified marks. -/
theorem ExteriorFatChart.refine_receiverCells_preserving
    {region : Finset (Site 3)} {coarse fat : ℕ} (A : ExteriorFatChart coarse region)
    (hFat : 0 < fat) (hCoarse : 27 * (27 * fat + 1) < coarse)
    (pieces : Fin A.count → Finset (Site 3))
    (patch : ∀ v, ExteriorFatChart (27 * fat + 1) (pieces v))
    (hCount : ∀ v, (patch v).count ≤ 27)
    (hInside : ∀ v, pieces v ⊆ (A.cell v).finsetCells)
    (hFree : ∀ v axis reflected, A.closedFace v axis (!reflected) ∨
      ∀ x ∈ (A.cell v).finsetCells,
        (if reflected then x axis = (A.cell v).lower axis else x axis + 1 = (A.cell v).upper axis) →
        x ∈ pieces v) :
    ∃ C : ExteriorFatChart fat (Finset.univ.biUnion pieces),
      C.count ≤ 27 * A.count ∧
      ∀ v (w : Fin (patch v).count), ∃ z, C.cell z = (patch v).cell w := by
  classical
  let mid := 27 * fat + 1
  have hMid : 0 < mid := by dsimp [mid]; omega
  have hFatMid : (fat : ℤ) ≤ mid := by dsimp [mid]; omega
  have hCoarsePos : (0 : ℤ) < coarse := by exact_mod_cast (by omega : 0 < coarse)
  have hOldPos (v) (j) : (A.cell v).lower j < (A.cell v).upper j := by
    have hh := A.width v j
    omega
  have hOpen (u v : Fin A.count) (axis : Fin 3) (reflected : Bool)
      (hAdj : FatRectangularFaceAdjacent coarse (A.cell u) (A.cell v))
      (hMeet : if reflected then (A.cell u).lower axis = (A.cell v).upper axis
        else (A.cell u).upper axis = (A.cell v).lower axis) :
      ∀ x ∈ (A.cell u).finsetCells,
        (if reflected then x axis = (A.cell u).lower axis else x axis + 1 = (A.cell u).upper axis) →
        x ∈ pieces u := by
    rcases hFree u axis reflected with hc | hf
    · have hh := hc v hAdj
      cases reflected <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true] at hh hMeet
      · exact (hh hMeet).elim
      · exact (hh hMeet).elim
    · exact hf
  have hAcross (u v : Fin A.count)
      (hAdj : FatRectangularFaceAdjacent coarse (A.cell u) (A.cell v)) :
      ∃ i j, FatRectangularFaceAdjacent fat ((patch u).cell i) ((patch v).cell j) := by
    obtain ⟨axis, hFace, hOverlap⟩ := hAdj
    have hAdj : FatRectangularFaceAdjacent coarse (A.cell u) (A.cell v) := ⟨axis, hFace, hOverlap⟩
    have hWithOrientation (reflected : Bool)
        (hMeet : if reflected then (A.cell u).lower axis = (A.cell v).upper axis
          else (A.cell u).upper axis = (A.cell v).lower axis) :
        ∃ i j, FatRectangularFaceAdjacent fat ((patch u).cell i) ((patch v).cell j) := by
      obtain ⟨i, hMeetI, hOverlapI⟩ := (patch u).face_of_wide_partial_interface_precise
        (A.cell u) (A.cell v) axis reflected hMid (hInside u) hMeet
        (fun j hj => by
          have hn := Nat.mul_le_mul_right mid (hCount u)
          have hc := Int.ofNat_lt.mpr hCoarse
          have ho := hOverlap j hj
          exact lt_of_le_of_lt (Int.ofNat_le.mpr hn) (hc.trans_le ho))
        (hOpen u v axis reflected hAdj hMeet) (hOldPos u axis) (hOldPos v axis)
      have hReverse : if !reflected then (A.cell v).lower axis = (A.cell u).upper axis
          else (A.cell v).upper axis = (A.cell u).lower axis := by
        cases reflected <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true] at hMeet ⊢ <;>
          exact hMeet.symm
      have hMeetII : if !reflected then (A.cell v).lower axis = ((patch u).cell i).upper axis
          else (A.cell v).upper axis = ((patch u).cell i).lower axis := by
        cases reflected <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true] at hMeetI ⊢ <;>
          exact hMeetI.symm
      obtain ⟨j, hj⟩ := ((patch v).lowerFat fat hFatMid).face_of_wide_partial_interface
        (A.cell v) ((patch u).cell i) axis (!reflected) hFat (hInside v) hMeetII
        (fun j hj => by
          have hn := Nat.mul_le_mul_right fat (hCount v)
          have hm : ((27 * fat : ℕ) : ℤ) < mid := by dsimp [mid]; omega
          have ho := hOverlapI j hj
          rw [min_comm, max_comm]
          exact lt_of_le_of_lt (Int.ofNat_le.mpr hn) (hm.trans_le ho))
        (hOpen v u axis (!reflected) (fatRectangularFaceAdjacent_symm coarse hAdj) hReverse)
        (hOldPos v axis)
      exact ⟨i, j, hj⟩
    rcases hFace with h | h
    · exact hWithOrientation false h
    · exact hWithOrientation true h.symm
  let ξ := Σ v : Fin A.count, Fin (patch v).count
  let box (v : ξ) := (patch v.1).cell v.2
  let rel := fun u v : ξ => FatRectangularFaceAdjacent fat (box u) (box v)
  let root : ξ := ⟨A.root, (patch A.root).root⟩
  have hLocal (v : Fin A.count) (w : Fin (patch v).count) :
      Relation.ReflTransGen rel ⟨v, (patch v).root⟩ ⟨v, w⟩ := by
    apply Relation.ReflTransGen.lift (fun w => (⟨v, w⟩ : ξ)) ?_ ((patch v).connected w)
    intro x z h
    obtain ⟨axis, hf, hw⟩ := h
    exact ⟨axis, hf, fun j hj => hFatMid.trans (hw j hj)⟩
  have hRoots {u v : Fin A.count}
      (hp : Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent coarse (A.cell u) (A.cell v)) u v) :
      Relation.ReflTransGen rel ⟨u, (patch u).root⟩ ⟨v, (patch v).root⟩ := by
    induction hp with
    | refl => exact .refl
    | @tail x v _ hXV ih =>
      obtain ⟨i, j, hEdge⟩ := hAcross x v hXV
      exact (ih.trans ((hLocal x i).tail hEdge)).trans
        (Relation.ReflTransGen.symmetric (fun _ _ h => fatRectangularFaceAdjacent_symm fat h) (hLocal v j))
  have hConnected (v : ξ) : Relation.ReflTransGen rel root v :=
    (hRoots (A.connected v.1)).trans (hLocal v.1 v.2)
  have hBoxInside (v : ξ) : (box v).finsetCells ⊆ (A.cell v.1).finsetCells :=
    ((patch v.1).cell_subset v.2).trans (hInside v.1)
  have hDisjoint : Pairwise fun u v : ξ => Disjoint (box u).cells (box v).cells := by
    intro u v huv
    by_cases he : u.1 = v.1
    · obtain ⟨u, i⟩ := u
      obtain ⟨v, j⟩ := v
      dsimp only at he
      subst v
      exact (patch u).disjoint (fun hij => huv (congrArg (Sigma.mk u) hij))
    · apply Set.disjoint_left.mpr
      intro x hx hy
      exact Set.disjoint_left.mp (A.disjoint he)
        (((A.cell u.1).mem_finsetCells_iff x).mp (hBoxInside u (((box u).mem_finsetCells_iff x).mpr hx)))
        (((A.cell v.1).mem_finsetCells_iff x).mp (hBoxInside v (((box v).mem_finsetCells_iff x).mpr hy)))
  have hCover : (Finset.univ.biUnion fun v : ξ => (box v).finsetCells) = Finset.univ.biUnion pieces := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v.1, (patch v.1).cell_subset v.2 hv⟩
    · rintro ⟨v, hv⟩
      rw [← (patch v).cover] at hv
      obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp hv
      exact ⟨⟨v, w⟩, hw⟩
  let e : Fin (Fintype.card ξ) ≃ ξ := (Fintype.equivFin ξ).symm
  let cell := fun v => box (e v)
  let C : ExteriorFatChart fat (Finset.univ.biUnion pieces) :=
    ⟨_, cell, e.symm root, (by
      rw [← hCover]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨v, hv⟩ => ⟨e v, hv⟩, fun ⟨v, hv⟩ => ⟨e.symm v, by
        simpa only [cell, Equiv.apply_symm_apply] using hv⟩⟩),
      (fun _ _ h => hDisjoint (e.injective.ne h)),
      (fun v j => hFatMid.trans ((patch (e v).1).width (e v).2 j)), (by
        intro v
        have hp : Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent fat (cell u) (cell v))
            (e.symm root) (e.symm (e v)) :=
          Relation.ReflTransGen.lift e.symm (fun _ _ h => by
            simpa only [cell, Equiv.apply_symm_apply] using h) (hConnected (e v))
        simpa only [Equiv.symm_apply_apply] using hp)⟩
  refine ⟨C, ?_, ?_⟩
  · change Fintype.card ξ ≤ 27 * A.count
    simp only [ξ, Fintype.card_sigma, Fintype.card_fin]
    have hh := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin A.count))) => hCount v)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] using hh
  · intro v w
    refine ⟨e.symm ⟨v, w⟩, ?_⟩
    change box (e (e.symm ⟨v, w⟩)) = _
    rw [Equiv.apply_symm_apply]

end ContinuousRectangleTilings
