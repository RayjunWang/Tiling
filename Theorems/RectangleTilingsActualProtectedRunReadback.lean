import Theorems.RectangleTilingsActualOutsideMachineData
import Theorems.RectangleTilingsGlobalProtectedRunClips

/-! The owned machine sees the same real protected outlets selected by the
directional scheduler, including the physical backward outlet boxes. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

def protectedRunClipReadback
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK buffer : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
    (W : ScheduledMovieRealization S)
    (direction : Finset (PhysicalMovieEvent ι) → Bool)
    (Q : ∀ r : PhysicalRunIndex I kind,
      ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top W.expansion W.minSide W.portBound buffer
        (S.band (S.assign r)) (direction (S.assign r)))
    (hPacket : ∀ r, W.packet r = (Q r).packet) (ha : 0 < W.minSide) (upper : ℕ)
    (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
      ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ)) :
    ActualRunClipReadback W where
  key := S.ProtectedRunPortKey direction Q
  clips := Finset.univ
  original := S.protectedRunPortClip direction Q ha upper hWidth
  cover := S.protectedRunPortClips_cover_realization direction Q ha upper hWidth W
    (fun r => by rw [hPacket r])
  nested := fun p _ => (S.protectedRunPortClip_nested direction Q ha upper hWidth p).finsetCells_subset
  separated := by
    intro p _ q _ hne
    change Disjoint (S.protectedRunPortClip direction Q ha upper hWidth p).movieCells
      (S.protectedRunPortClip direction Q ha upper hWidth q).movieCells
    rw [S.protectedRunPortClip_cells direction Q ha upper hWidth p,
      S.protectedRunPortClip_cells direction Q ha upper hWidth q]
    rcases p with ⟨r, p⟩
    rcases q with ⟨s, q⟩
    by_cases hrs : r = s
    · subst s
      exact (Q r.val).packet.port_disjoint (fun h => hne (by cases h; rfl))
    · have hReserve (w : ↥(physicalRunInventory I kind)) (t : Fin (Q w.val).packet.count) :
          ((Q w.val).packet.port t).finsetCells ⊆ (W.packet w.val).reserve.finsetCells := by
        rw [hPacket]
        exact (Q w.val).packet.port_in_reserve t
      exact (W.run_disjoint (fun h => hrs (Subtype.ext h))).mono (hReserve r p) (hReserve s q)

end ContinuousRectangleTilings.ScheduledDirectionalMovie