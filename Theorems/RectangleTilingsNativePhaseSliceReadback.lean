import Theorems.RectangleTilingsPhaseMovieFirstProjection
import Theorems.RectangleTilingsMovieSliceConnectivity
import Theorems.RectangleTilingsRegisteredRibSliceExterior

/-! The native normal-zero construction uses the literal lateral order
of the movie processor. Its planar paths lift to the exact slot products. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes
open scoped Classical

def phaseNativeFirstEquiv (axis : Fin 3) (f : Fin 2 ≃ Fin 2) : Fin 3 ≃ Fin 3 := by
  let c : Fin 3 → Fin 3 := Fin.cases axis (fun j => axis.succAbove (f j))
  have hinj : Function.Injective c := by
    intro i j h
    by_cases hi : i = 0
    · subst i
      by_contra hj
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (Ne.symm hj)
      exact Fin.succAbove_ne axis (f k) h.symm
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
      by_cases hj : j = 0
      · subst j
        exact (Fin.succAbove_ne axis (f k) h).elim
      · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr hj
        exact congrArg Fin.succ (f.injective (Fin.succAbove_right_injective h))
  exact Equiv.ofBijective c ⟨hinj, Finite.surjective_of_injective hinj⟩

@[simp] theorem phaseNativeFirstEquiv_zero (axis : Fin 3) (f : Fin 2 ≃ Fin 2) :
    phaseNativeFirstEquiv axis f 0 = axis := rfl

@[simp] theorem phaseNativeFirstEquiv_succ (axis : Fin 3) (f : Fin 2 ≃ Fin 2) (j : Fin 2) :
    phaseNativeFirstEquiv axis f j.succ = axis.succAbove (f j) := rfl

theorem tailLatticeBox_nativeFirst (A : HalfOpenLatticeBox 3) (axis : Fin 3) (f : Fin 2 ≃ Fin 2) :
    tailLatticeBox (A.reindex (phaseNativeFirstEquiv axis f)) = phaseLateralBox A axis f := rfl

theorem phaseLateralBox_reindex_nativeFirst_symm (R : HalfOpenLatticeBox 3)
    (axis : Fin 3) (f : Fin 2 ≃ Fin 2) :
    phaseLateralBox (R.reindex (phaseNativeFirstEquiv axis f).symm) axis f = tailLatticeBox R := by
  have inverse (j : Fin 2) : (phaseNativeFirstEquiv axis f).symm (axis.succAbove (f j)) = j.succ := by
    rw [← phaseNativeFirstEquiv_succ, Equiv.symm_apply_apply]
  apply HalfOpenLatticeBox.ext <;> funext j
  · change R.lower ((phaseNativeFirstEquiv axis f).symm (axis.succAbove (f j))) = R.lower j.succ
    rw [inverse]
  · change R.upper ((phaseNativeFirstEquiv axis f).symm (axis.succAbove (f j))) = R.upper j.succ
    rw [inverse]

theorem phaseNativeFirst_normal_lower_upper (R : HalfOpenLatticeBox 3) (axis : Fin 3) (f : Fin 2 ≃ Fin 2) :
    (R.reindex (phaseNativeFirstEquiv axis f).symm).lower axis = R.lower 0 ∧
      (R.reindex (phaseNativeFirstEquiv axis f).symm).upper axis = R.upper 0 := by
  have he := (phaseNativeFirstEquiv axis f).symm_apply_apply 0
  rw [phaseNativeFirstEquiv_zero] at he
  exact ⟨congrArg R.lower he, congrArg R.upper he⟩

theorem nativeFirst_phaseSlice_to_moviePrisms {ι : Type}
    (A : HalfOpenLatticeBox 3) (axis : Fin 3) (f : Fin 2 ≃ Fin 2)
    (I : Finset ι) (W : ι → HalfOpenLatticeBox 3) (M : ℕ+)
    (z time : ℤ) (height : ℕ) (hHeight : 0 < height)
    (hPhase : ∀ r ∈ I, (W r).upper 0 ≡ z [ZMOD (M : ℤ)]) :
    let e := phaseNativeFirstEquiv axis f
    let native := fun r => (W r).reindex e.symm
    let active := I.filter fun r => (native r).lower axis ≤ z ∧ z + (M : ℤ) ≤ (native r).upper axis
    let base := tailLatticeBox (A.reindex e)
    let planar := base.cells \ {p | liftSite z p ∈ I.biUnion (fun r => (W r).finsetCells)}
    RegionPathConnected LatticeUnitAdjacent planar → planar.Nonempty →
    let ambient := tailPrismBox time height (phaseLateralBox A axis f)
    let blocks := active.biUnion (fun r => (tailPrismBox time height (phaseLateralBox (native r) axis f)).finsetCells)
    RegionPathConnected LatticeUnitAdjacent (ambient.cells \ (blocks : Set (Site 3))) ∧
      (ambient.finsetCells \ blocks).Nonempty := by
  intro e native active base planar hConn hNE ambient blocks
  have hM : (0 : ℤ) < M := Int.natCast_pos.mpr M.pos
  have hExact : planar = (phaseLateralBox A axis f).cells \
      ((active.biUnion fun r => (phaseLateralBox (native r) axis f).finsetCells) : Set (Site 2)) := by
    have hFoot (r : ι) : phaseLateralBox (native r) axis f = tailLatticeBox (W r) :=
      phaseLateralBox_reindex_nativeFirst_symm (W r) axis f
    have hNormal (r : ι) (hr : r ∈ I) :
        ((native r).lower axis ≤ z ∧ z + (M : ℤ) ≤ (native r).upper axis) ↔
        ((W r).lower 0 ≤ z ∧ z < (W r).upper 0) := by
      rw [(phaseNativeFirst_normal_lower_upper (W r) axis f).1,
        (phaseNativeFirst_normal_lower_upper (W r) axis f).2]
      constructor
      · exact fun h => ⟨h.1, by omega⟩
      · intro h
        have hd : (M : ℤ) ∣ (W r).upper 0 - z := Int.modEq_iff_dvd.mp (hPhase r hr).symm
        have hu := Int.le_of_dvd (sub_pos.mpr h.2) hd
        exact ⟨h.1, by omega⟩
    ext p
    change (p ∈ base.cells ∧ liftSite z p ∉ I.biUnion (fun r => (W r).finsetCells)) ↔
      p ∈ (phaseLateralBox A axis f).cells ∧
        p ∉ active.biUnion (fun r => (phaseLateralBox (native r) axis f).finsetCells)
    have hBase : base = phaseLateralBox A axis f := tailLatticeBox_nativeFirst A axis f
    rw [hBase]
    constructor
    · rintro ⟨hb, hn⟩
      refine ⟨hb, fun h => ?_⟩
      obtain ⟨r, hr, hp⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hrI, hrA⟩ := Finset.mem_filter.mp hr
      have hnR := (hNormal r hrI).mp hrA
      rw [hFoot r] at hp
      have ht : p ∈ (RodPrivateColumns.transverse (W r)).cells :=
        ((tailLatticeBox (W r)).mem_finsetCells_iff p).mp hp
      exact hn (Finset.mem_biUnion.mpr ⟨r, hrI, (mem_liftSite_box _ _ _).mpr ⟨hnR.1, hnR.2, ht⟩⟩)
    · rintro ⟨hb, hn⟩
      refine ⟨hb, fun h => ?_⟩
      obtain ⟨r, hr, hm⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hl, hu, ht⟩ := (mem_liftSite_box (W r) z p).mp hm
      apply hn
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, (hNormal r hr).mpr ⟨hl, hu⟩⟩, ?_⟩
      rw [hFoot r]
      exact ((tailLatticeBox (W r)).mem_finsetCells_iff p).mpr ht
  obtain ⟨p, hp⟩ := hNE
  rw [hExact] at hConn hp
  refine ⟨phaseStationaryProjected_complement_connected active _ _ time height hConn, ?_⟩
  have hTime : time < time + (height : ℤ) := lt_add_of_pos_right _ (Int.natCast_pos.mpr hHeight)
  refine ⟨liftSite time p, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
  · change liftSite time p ∈ (tailPrismBox time height (phaseLateralBox A axis f)).finsetCells
    rw [← tailPrismCells_box, mem_tailPrismCells]
    exact ⟨le_rfl, hTime, ((phaseLateralBox A axis f).mem_finsetCells_iff p).mpr hp.1⟩
  · intro h
    obtain ⟨r, hr, hm⟩ := Finset.mem_biUnion.mp h
    rw [← tailPrismCells_box, mem_tailPrismCells] at hm
    exact hp.2 (Finset.mem_biUnion.mpr ⟨r, hr, hm.2.2⟩)

end ContinuousRectangleTilings
