import Theorems.RectangleTilingsPositiveExteriorFaceHoles
import Theorems.RectangleTilingsFaceOutletTargetInventory

/-! A literal receiver fragment remains a legal hole in an enlarged exterior collar. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

/-- An obstacle on the other side of the entire face precludes an
exterior chart edge across that face. -/
theorem ExteriorFatChart.closedFace_of_full_obstacle {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (hFat : 0 < fat) (v : Fin A.count)
    (R : HalfOpenLatticeBox 3) (j : Fin 3) (upper : Bool)
    (hOmit : Disjoint region R.finsetCells) (hR : ∀ k, R.lower k < R.upper k)
    (hTrans : ∀ k ≠ j, R.lower k ≤ (A.cell v).lower k ∧ (A.cell v).upper k ≤ R.upper k)
    (hMeet : if upper then (A.cell v).upper j = R.lower j else (A.cell v).lower j = R.upper j) :
    A.closedFace v j upper := by
  intro w hAdj
  obtain ⟨k, hContact, hOverlap⟩ := hAdj
  cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] at hMeet ⊢
  · intro hEqual
    have hk : k = j := by
      by_contra hn
      have hh := hOverlap j (Ne.symm hn)
      have hl := le_max_left ((A.cell v).lower j) ((A.cell w).lower j)
      have hu := min_le_right ((A.cell v).upper j) ((A.cell w).upper j)
      omega
    subst k
    let p : Site 3 := fun k => if k = j then (A.cell w).upper j - 1
      else max ((A.cell v).lower k) ((A.cell w).lower k)
    have hpW : p ∈ (A.cell w).finsetCells := by
      apply ((A.cell w).mem_finsetCells_iff p).mpr
      intro k
      by_cases hk : k = j
      · subst k
        simp only [p, if_true]
        have hf := A.width w j
        omega
      · have hh := hOverlap k hk
        simp only [p, if_neg hk, le_max_right, true_and]
        have hu := min_le_right ((A.cell v).upper k) ((A.cell w).upper k)
        omega
    have hpR : p ∈ R.finsetCells := by
      apply (R.mem_finsetCells_iff p).mpr
      intro k
      by_cases hk : k = j
      · subst k
        simp only [p, if_true]
        have hr := hR j
        omega
      · have hh := hOverlap k hk
        have ⟨hl, hu⟩ := hTrans k hk
        have hm := min_le_left ((A.cell v).upper k) ((A.cell w).upper k)
        simp only [p, if_neg hk]
        exact ⟨hl.trans (le_max_left _ _), by omega⟩
    exact Finset.disjoint_left.mp hOmit (A.cell_subset w hpW) hpR
  · intro hEqual
    have hk : k = j := by
      by_contra hn
      have hh := hOverlap j (Ne.symm hn)
      have hl := le_max_right ((A.cell v).lower j) ((A.cell w).lower j)
      have hu := min_le_left ((A.cell v).upper j) ((A.cell w).upper j)
      omega
    subst k
    let p : Site 3 := fun k => if k = j then (A.cell w).lower j
      else max ((A.cell v).lower k) ((A.cell w).lower k)
    have hpW : p ∈ (A.cell w).finsetCells := by
      apply ((A.cell w).mem_finsetCells_iff p).mpr
      intro k
      by_cases hk : k = j
      · subst k
        simp only [p, if_true, le_refl, true_and]
        have hf := A.width w j
        omega
      · have hh := hOverlap k hk
        simp only [p, if_neg hk, le_max_right, true_and]
        have hu := min_le_right ((A.cell v).upper k) ((A.cell w).upper k)
        omega
    have hpR : p ∈ R.finsetCells := by
      apply (R.mem_finsetCells_iff p).mpr
      intro k
      by_cases hk : k = j
      · subst k
        simp only [p, if_true]
        have hr := hR j
        omega
      · have hh := hOverlap k hk
        have ⟨hl, hu⟩ := hTrans k hk
        have hm := min_le_left ((A.cell v).upper k) ((A.cell w).upper k)
        simp only [p, if_neg hk]
        exact ⟨hl.trans (le_max_left _ _), by omega⟩
    exact Finset.disjoint_left.mp hOmit (A.cell_subset w hpW) hpR

/-- Widening a receiver without moving its shared face allows its
old holes to be used verbatim in a separate exterior chart. -/
theorem DirectedFacePacket.exists_closedFaceTargetInventory
    {P : Finset (Box 3)} {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {M a K gap clear : ℕ} {src dst : V}
    (W : OrientedFatFaceFrame cell (a * M + gap) src dst)
    {q : RectangleChargeRing P}
    (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) q gap) (ha : 0 < a)
    {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (v : Fin A.count) (upper : Bool) (hGap : clear ≤ gap)
    (hNested : (cell dst).IsNestedIn (A.cell v))
    (hLevel : W.frame.level = if upper then (cell dst).upper W.frame.axis
      else (cell dst).lower W.frame.axis)
    (hShared : if upper then (cell dst).upper W.frame.axis = (A.cell v).upper W.frame.axis
      else (cell dst).lower W.frame.axis = (A.cell v).lower W.frame.axis)
    (hClosed : A.closedFace v W.frame.axis upper)
    (hPos : (cell dst).lower W.frame.axis < (cell dst).upper W.frame.axis) :
    ∃ H : Fin packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = (cell dst).finsetCells ∩ packet.region ∧
      (∀ p, (H p).IsNestedIn (A.cell v)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p, A.HoleClear clear v (H p)) ∧
      (Pairwise fun p r => (H p).SeparatedBy (H r) (clear : ℤ)) := by
  obtain ⟨H, hUnion, hNest, hWidths, hBoundary, hSep⟩ := packet.exists_targetFragmentInventory W ha
  have hClear : (clear : ℤ) ≤ (gap : ℤ) := Int.ofNat_le.mpr hGap
  have hFrame (p : Fin packet.count) (j : Fin 3) :
      W.frame.box.lower j + (gap : ℤ) ≤ (H p).lower j ∧
      (H p).upper j + (gap : ℤ) ≤ W.frame.box.upper j := by
    have hSub : (H p).finsetCells ⊆ (W.trim (a * M) gap le_rfl).frame.box.finsetCells := by
      intro x hx
      exact packet.inside (Finset.mem_inter.mp (hUnion ▸ Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_univ _, hx⟩)).2
    have hNonempty (j : Fin 3) : (H p).lower j < (H p).upper j := by
      have h := (hWidths p j).1
      have hapos := Int.natCast_pos.mpr ha
      omega
    have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hNonempty hSub j
    have hh := W.frame.trim_clearance (a * M) gap le_rfl j
    change W.frame.box.lower j + (gap : ℤ) ≤ ((W.trim (a * M) gap le_rfl).frame.box).lower j ∧
      ((W.trim (a * M) gap le_rfl).frame.box).upper j + (gap : ℤ) ≤ W.frame.box.upper j at hh
    omega
  refine ⟨H, hUnion, ?_, hWidths, ?_, ?_⟩
  · exact fun p j => ⟨(hNested j).1.trans ((hNest p j).1), (hNest p j).2.1,
      (hNest p j).2.2.trans (hNested j).2.2⟩
  · intro p j
    have hFr := hFrame p j
    have hC := hNested j
    by_cases hj : j = W.frame.axis
    · subst j
      have hInc := (W.key_pair dst).mpr (Or.inr rfl)
      have hDepthNonneg : (0 : ℤ) ≤ ((a * M + gap : ℕ) : ℤ) := Int.natCast_nonneg _
      have hNear := hBoundary p W.frame.axis
      cases upper
      · simp only [Bool.false_eq_true, if_false] at hLevel hShared
        have hOwner : dst = W.frame.upperCell := hInc.resolve_left (by
          intro h
          have he := (congrArg (fun u => (cell u).upper W.frame.axis) h).trans W.frame.lowerFace
          omega)
        have hOpposite := W.frame.upperDepth
        rw [← hOwner] at hOpposite
        refine ⟨hNear.1.imp (fun h => ⟨h.trans hShared, hClosed⟩) (fun h => by omega),
          Or.inr (by omega)⟩
      · simp only [if_true] at hLevel hShared
        have hOwner : dst = W.frame.lowerCell := hInc.resolve_right (by
          intro h
          have he := (congrArg (fun u => (cell u).lower W.frame.axis) h).trans W.frame.upperFace
          omega)
        have hOpposite := W.frame.lowerDepth
        rw [← hOwner] at hOpposite
        refine ⟨Or.inr (by omega),
          hNear.2.imp (fun h => ⟨h.trans hShared, hClosed⟩) (fun h => by omega)⟩
    · have hIns := W.frame.inset j hj
      have hDepthNonneg : (0 : ℤ) ≤ ((a * M + gap : ℕ) : ℤ) := Int.natCast_nonneg _
      rcases (W.key_pair dst).mpr (Or.inr rfl) with he | he
      · rw [← he] at hIns
        exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
      · rw [← he] at hIns
        exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  · intro p r hpr
    obtain ⟨j, hj⟩ := hSep hpr
    exact ⟨j, hj.imp (fun h => by omega) (fun h => by omega)⟩

end ContinuousRectangleTilings
