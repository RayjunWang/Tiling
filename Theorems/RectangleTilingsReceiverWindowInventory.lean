import Theorems.RectangleTilingsNativeReceiverCollars

/-! Literal packet fragments in a partial coarse receiver window. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

/-- The target fragments fit in a coarse cell through their actual
frame window. The coarse cell need not contain the whole target box:
its normal interval contains the target interval, and its tangential
intervals contain the packet frame. -/
theorem DirectedFacePacket.exists_closedFaceWindowInventory
    {P : Finset (Box 3)} {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {M a K gap clear : ℕ} {src dst : V}
    (W : OrientedFatFaceFrame cell (a * M + gap) src dst)
    {q : RectangleChargeRing P}
    (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) q gap) (ha : 0 < a)
    {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (v : Fin A.count) (upper : Bool) (hGap : clear ≤ gap)
    (hNormal : (A.cell v).lower W.frame.axis ≤ (cell dst).lower W.frame.axis ∧
      (cell dst).upper W.frame.axis ≤ (A.cell v).upper W.frame.axis)
    (hTangent : ∀ j ≠ W.frame.axis, (A.cell v).lower j ≤ W.frame.box.lower j ∧
      W.frame.box.upper j ≤ (A.cell v).upper j)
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
      Pairwise (fun p r => (H p).SeparatedBy (H r) (clear : ℤ)) := by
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
      have hh := (hWidths p j).1
      have hapos := Int.natCast_pos.mpr ha
      omega
    have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hNonempty hSub j
    have hh := W.frame.trim_clearance (a * M) gap le_rfl j
    change W.frame.box.lower j + (gap : ℤ) ≤ ((W.trim (a * M) gap le_rfl).frame.box).lower j ∧
      ((W.trim (a * M) gap le_rfl).frame.box).upper j + (gap : ℤ) ≤ W.frame.box.upper j at hh
    omega
  refine ⟨H, hUnion, ?_, hWidths, ?_, ?_⟩
  · intro p j
    have hp := hNest p j
    by_cases hj : j = W.frame.axis
    · subst j
      exact ⟨hNormal.1.trans hp.1, hp.2.1, hp.2.2.trans hNormal.2⟩
    · have hf := hFrame p j
      have ht := hTangent j hj
      have hg : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
      exact ⟨by omega, hp.2.1, by omega⟩
  · intro p j
    have hFr := hFrame p j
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
    · have ht := hTangent j hj
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  · intro p r hpr
    obtain ⟨j, hj⟩ := hSep hpr
    exact ⟨j, hj.imp (fun h => by omega) (fun h => by omega)⟩

end ContinuousRectangleTilings
