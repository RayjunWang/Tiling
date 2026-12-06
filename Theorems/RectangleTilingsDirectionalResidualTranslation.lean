import Theorems.RectangleTilingsActualPacketResiduals

/-!
# Normalizing literal directional residual certificates

Translate the complete ambient box, all labelled holes and the residual
by the same vector. Every designated kind and gap is preserved. Zero
charge is preserved by the actual translation-monomial identity, allowing
physical packet certificates to enter the normalized assembly interface.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem DirectionalHoleAdmissible.translate {movie : Fin 4} {M g0 B0 G : ℕ}
    {ambient B : HalfOpenLatticeBox 4} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible ambient B movie M g0 B0 G kind) (g : Site 4) :
    DirectionalHoleAdmissible (ambient.translate g) (B.translate g) movie M g0 B0 G kind := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hi := h.nested i
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
    constructor
    · omega
    · constructor <;> omega
  · intro i
    simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_sub_add_left_eq_sub] using h.minimum_width i
  · cases kind <;>
      simpa only [DirectionalHoleKind.sideCondition, HalfOpenLatticeBox.translate, Pi.add_apply,
        add_sub_add_left_eq_sub] using h.side_condition
  · intro i
    have hi := h.boundary_gaps i
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, add_sub_add_left_eq_sub]
    exact ⟨hi.1.imp (congrArg (fun z => g i + z)) id, hi.2.imp (congrArg (fun z => g i + z)) id⟩

theorem HalfOpenLatticeBox.SeparatedBy.translate {d : ℕ} {B C : HalfOpenLatticeBox d} {G : ℤ}
    (h : B.SeparatedBy C G) (g : Site d) : (B.translate g).SeparatedBy (C.translate g) G := by
  obtain ⟨i, h | h⟩ := h
  · refine ⟨i, Or.inl ?_⟩
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
    omega
  · refine ⟨i, Or.inr ?_⟩
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
    omega

def DirectionalResidualCertificate.translate
    {P : Finset (Box 4)} {M g0 K B0 G : ℕ} {movie : Fin 4}
    {ambient : HalfOpenLatticeBox 4} {residual : Finset (Site 4)}
    (C : DirectionalResidualCertificate P M movie g0 K B0 G ambient residual) (g : Site 4) :
    DirectionalResidualCertificate P M movie g0 K B0 G (ambient.translate g)
      (residual.image (fun z => g + z)) where
  holes := C.holes
  box h := (C.box h).translate g
  kind := C.kind
  admissible h hh := (C.admissible h hh).translate g
  separated _ hi _ hj hne := (C.separated hi hj hne).translate g
  literal_residual := by
    calc
      residual.image (fun z => g + z) =
          (ambient.finsetCells \ C.holes.biUnion (fun h => (C.box h).finsetCells)).image (fun z => g + z) :=
        congrArg (fun U : Finset (Site 4) => U.image (fun z => g + z)) C.literal_residual
      _ = _ := by
        rw [Finset.image_sdiff _ _ (fun u v h => add_left_cancel h)]
        simp_rw [HalfOpenLatticeBox.finsetCells_translate_image]
        rw [Finset.biUnion_image]
  charge_zero := by
    rw [finiteRegionCharge_translate_image, C.charge_zero, mul_zero]

end ContinuousRectangleTilings
