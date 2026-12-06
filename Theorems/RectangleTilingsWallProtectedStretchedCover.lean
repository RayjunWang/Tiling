import Theorems.RectangleTilingsWallGapStretch
import Theorems.RectangleTilingsCohortStretchCover

/-! A positive compressed auxiliary cover inherits the real outer-wall guards on stretching. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover

theorem exists_stretch_with_wallMargins {M transverse bound : ℕ} {U : Finset (Site 3)}
    (C : AuxiliaryBasePrimitiveCover M transverse bound U) (hWide : 0 < transverse)
    (A : HalfOpenLatticeBox 3) (hU : U ⊆ A.finsetCells) (φ : Fin 3 → ℤ → ℤ)
    (hφ : ∀ j, StrictMono (φ j)) (hPhase : ∀ j u, φ j u ≡ u [ZMOD (M : ℤ)]) (buffer : ℕ)
    (hl : ∀ j, φ j (A.lower j) + (buffer : ℤ) ≤ φ j (A.lower j + 1))
    (hu : ∀ j, φ j (A.upper j - 1) + (buffer : ℤ) ≤ φ j (A.upper j)) :
    ∃ D : AuxiliaryBasePrimitiveCover M transverse bound (stretchRegion φ U),
      ∀ p, (D.box p).NormalWallMargins (stretchedLatticeBox φ A) (D.normal p) buffer ∧
        (D.box p).NormalContactWidth (stretchedLatticeBox φ A) (D.normal p) buffer := by
  classical
  let B (p : Fin C.count) := stretchedLatticeBox φ (C.box p)
  have hPositive (p : Fin C.count) (j : Fin 3) : (C.box p).lower j < (C.box p).upper j := by
    by_cases hj : j = C.normal p
    · subst j
      exact (C.geometry p).supportPositive
    · exact sub_pos.mp ((Int.natCast_pos.mpr hWide).trans_le ((C.geometry p).transverseFat j hj))
  have hPrim (p : Fin C.count) : AuxiliaryPeriodicPrimitive M transverse (B p) (C.normal p) := by
    refine ⟨(hφ _ ((C.geometry p).supportPositive)), ?_, ?_⟩
    · let j := C.normal p
      have h := (hPhase j ((C.box p).upper j)).sub (hPhase j ((C.box p).lower j))
      exact Int.modEq_zero_iff_dvd.mp (h.trans (Int.modEq_zero_iff_dvd.mpr (C.geometry p).supportPeriod))
    · intro j hj
      exact ((C.geometry p).transverseFat j hj).trans (intervalLength_le_of_strictMono _ (hφ j) (hPositive p j).le)
  have hDisjoint : Pairwise fun p q => Disjoint (B p).finsetCells (B q).finsetCells := by
    intro p q hpq
    change Disjoint (stretchedLatticeBox φ (C.box p)).finsetCells (stretchedLatticeBox φ (C.box q)).finsetCells
    rw [← stretchRegion_box φ hφ, ← stretchRegion_box φ hφ]
    exact wireGridLiftCells_disjoint φ hφ (C.disjoint hpq)
  have hCover : Finset.univ.biUnion (fun p => (B p).finsetCells) = stretchRegion φ U := by
    calc
      _ = Finset.univ.biUnion (fun p => stretchRegion φ (C.box p).finsetCells) :=
        Finset.biUnion_congr rfl fun p _ => (stretchRegion_box φ hφ (C.box p)).symm
      _ = stretchRegion φ (Finset.univ.biUnion fun p => (C.box p).finsetCells) := (stretchRegion_biUnion φ _ _).symm
      _ = _ := congrArg (stretchRegion φ) C.cover
  let D : AuxiliaryBasePrimitiveCover M transverse bound (stretchRegion φ U) :=
    ⟨C.count, C.count_le, B, C.normal, hPrim, hDisjoint, hCover⟩
  refine ⟨D, fun p => ?_⟩
  have hNested : (C.box p).IsNestedIn A := fun j => by
    obtain ⟨hL, hU⟩ := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset (hPositive p) ((C.box_subset p).trans hU) j
    exact ⟨hL, (hPositive p j).le, hU⟩
  refine ⟨stretchedBox_wallMargins_of_wallJumps φ hφ A (C.box p) (C.normal p) buffer hNested (hl _) (hu _), ?_⟩
  intro hContact
  let j := C.normal p
  have hpos : (C.box p).lower j < (C.box p).upper j := hPositive p j
  change φ j ((C.box p).lower j) = φ j (A.lower j) ∨ φ j ((C.box p).upper j) = φ j (A.upper j) at hContact
  change (buffer : ℤ) ≤ φ j ((C.box p).upper j) - φ j ((C.box p).lower j)
  rcases hContact with h | h
  · have he := (hφ j).injective h
    have hUp := (hφ j).monotone (show A.lower j + 1 ≤ (C.box p).upper j by omega)
    have hJump := hl j
    rw [h]
    omega
  · have he := (hφ j).injective h
    have hLo := (hφ j).monotone (show (C.box p).lower j ≤ A.upper j - 1 by omega)
    have hJump := hu j
    rw [h]
    omega

end ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover
