import Theorems.RectangleTilingsPhaseCapWrapperCharge
import Theorems.RectangleTilingsBoxSubdivision

/-! The union of actual common-phase pieces has zero projected charge,
even when some ribs, rooms and enclosures overlap. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.phaseAlignedBoxUnion_charge_zero_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    {ι : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3) (axis : Fin 3) (phase : ℤ)
    (hPhase : ∀ r ∈ I, (W r).lower axis ≡ phase [ZMOD (M : ℤ)] ∧
      (W r).upper axis ≡ phase [ZMOD (M : ℤ)]) :
    finiteRegionCharge P (I.biUnion fun r => (W r).finsetCells) = 0 := by
  classical
  let B (r : ↥I) := W r.val
  let J := (Finset.univ : Finset ↥I)
  let eqv := Fintype.equivFin ↥I
  let order (r : ↥I) : ℕ := (eqv r).val
  let G := ownedGridBoxes J B order
  have hRank : Function.Injective order := fun _ _ he => eqv.injective (Fin.ext he)
  have hRank' : ∀ r ∈ J, ∀ s ∈ J, ((B r).cells ∩ (B s).cells).Nonempty →
      order r = order s → r = s := fun _ _ _ _ _ he => hRank he
  have hGrid : (G.biUnion fun c => c.2.finsetCells) = I.biUnion (fun r => (W r).finsetCells) := by
    ext x
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨r, C⟩, hC, hx⟩
      have hOwn := owner_of_mem_ownedGridBox hC ((C.mem_finsetCells_iff x).mp hx)
      exact ⟨r.val, r.property, ((W r.val).mem_finsetCells_iff x).mpr hOwn.2.1⟩
    · rintro ⟨r, hr, hx⟩
      obtain ⟨c, hc, _⟩ := existsUnique_ownedGridBox hRank'
        ⟨⟨r, hr⟩, Finset.mem_univ _, ((W r).mem_finsetCells_iff x).mp hx⟩
      exact ⟨c, hc.1, (c.2.mem_finsetCells_iff x).mpr hc.2⟩
  have hApart : (G : Set (↥I × HalfOpenLatticeBox 3)).PairwiseDisjoint (fun c => c.2.finsetCells) := by
    intro c hc d hd hcd
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hcx := (c.2.mem_finsetCells_iff x).mp hx
    have hdx := (d.2.mem_finsetCells_iff x).mp hy
    have hOwn := owner_of_mem_ownedGridBox hc hcx
    obtain ⟨e, _, hUnique⟩ := existsUnique_ownedGridBox hRank' ⟨c.1, hOwn.1, hOwn.2.1⟩
    exact hcd ((hUnique c ⟨hc, hcx⟩).trans (hUnique d ⟨hd, hdx⟩).symm)
  rw [← hGrid]
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion hApart]
  apply Finset.sum_eq_zero
  intro c hc
  obtain ⟨hOwner, hCell, _⟩ := mem_ownedGridBoxes.mp hc
  have phase_of_cut (q : ℤ) (hq : q ∈ interactingBoxLevels J B c.1 axis) :
      q ≡ phase [ZMOD (M : ℤ)] := by
    obtain ⟨r, _, _, he | he⟩ := interactingBoxLevel_source hOwner hq
    · exact he.symm ▸ (hPhase r.val r.property).1
    · exact he.symm ▸ (hPhase r.val r.property).2
  have hl := phase_of_cut (c.2.lower axis) (hCell axis).1
  have hu := phase_of_cut (c.2.upper axis) (hCell axis).2.1
  have hd : (M : ℤ) ∣ c.2.upper axis - c.2.lower axis := Int.modEq_iff_dvd.mp (hl.trans hu.symm)
  exact hP.finiteRegionCharge_periodicSide_three M hM c.2
    (fun j => ((hCell j).2.2.1).le) axis hd

end ContinuousRectangleTilings
