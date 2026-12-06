import Theorems.RectangleTilingsWideNativeLeadTube
import Theorems.RectangleTilingsTransverseNativeComb

/-! Coordinate transport of the literal native lead and its endpoint attachments. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

private theorem reindexedAxis_ne (e : Fin 3 ≃ Fin 3) {i j : Fin 3} (h : j ≠ e.symm i) : e j ≠ i :=
  fun he => h (e.injective (he.trans (e.apply_symm_apply i).symm))

theorem StraightCorridorShell.reindex {outer core : HalfOpenLatticeBox 3} {i : Fin 3} {g : ℤ}
    (A : StraightCorridorShell outer core i g) (e : Fin 3 ≃ Fin 3) :
    StraightCorridorShell (outer.reindex e) (core.reindex e) (e.symm i) g := by
  constructor
  · simpa [HalfOpenLatticeBox.reindex] using A.lower_end
  · simpa [HalfOpenLatticeBox.reindex] using A.upper_end
  · simpa [HalfOpenLatticeBox.reindex] using A.length
  · intro j hj c
    have h := A.transverse (e j) (reindexedAxis_ne e hj) c
    cases c with
    | none => exact h
    | some b => cases b <;> exact h

theorem CorridorRoomProfile.reindex {outer core room roomCore : HalfOpenLatticeBox 3} {i : Fin 3}
    {side : Bool} (A : CorridorRoomProfile outer core room roomCore i side) (e : Fin 3 ≃ Fin 3) :
    CorridorRoomProfile (outer.reindex e) (core.reindex e) (room.reindex e) (roomCore.reindex e) (e.symm i) side := by
  constructor
  · cases side <;> simpa [HalfOpenLatticeBox.reindex] using A.end_face
  · intro j hj
    exact A.transverse (e j) (reindexedAxis_ne e hj)

theorem TubeEndAttachment.reindex {ι : Type} {S : Finset ι} {B : HalfOpenLatticeBox 3}
    {node : ι → HalfOpenLatticeBox 3} {outer core : HalfOpenLatticeBox 3} {axis : Fin 3}
    (A : TubeEndAttachment S B node outer core axis) (e : Fin 3 ≃ Fin 3) :
    TubeEndAttachment S (B.reindex e) (fun i => (node i).reindex e)
      (outer.reindex e) (core.reindex e) (e.symm axis) := by
  constructor
  · rcases A.lower with h | ⟨i, hi, hf, hp, ht⟩
    · exact Or.inl (by simpa [HalfOpenLatticeBox.reindex] using h)
    · exact Or.inr ⟨i, hi, by simpa [HalfOpenLatticeBox.reindex] using hf,
        by simpa [HalfOpenLatticeBox.reindex] using hp,
        fun j hj => ht (e j) (reindexedAxis_ne e hj)⟩
  · rcases A.upper with h | ⟨i, hi, hf, hp, ht⟩
    · exact Or.inl (by simpa [HalfOpenLatticeBox.reindex] using h)
    · exact Or.inr ⟨i, hi, by simpa [HalfOpenLatticeBox.reindex] using hf,
        by simpa [HalfOpenLatticeBox.reindex] using hp,
        fun j hj => ht (e j) (reindexedAxis_ne e hj)⟩

end ContinuousRectangleTilings
