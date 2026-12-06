import Theorems.RectangleTilingsActualProtectedRunBatches
import Theorems.RectangleTilingsPhaseTerminalNormalMargins

/-! The exact bounded source batch remembers the physical run and the
literal fragment that supplied each of its entries. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
  (direction : Finset (PhysicalMovieEvent ι) → Bool)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
      (S.band (S.assign r)) (direction (S.assign r)))

theorem protectedRunSourceBatch_exact_index
    (ha : 0 < a) (upper : ℕ)
    (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
      ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
    (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
    (b : Finset (PhysicalMovieEvent ι)) :
    let batch := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    ∃ e : Fin batch.count ≃ (Σ r : ↥(S.orientedSourceGroup b), Fin (Q r.val).packet.count),
      ∀ p,
        batch.box p = (Q (e p).1.val).packet.port (e p).2 ∧
        batch.normal p = (physicalRunAxis (e p).1.val).val ∧
        S.assign (e p).1.val = b := by
  intro batch
  let ξ := Σ r : ↥(S.orientedSourceGroup b), Fin (Q r.val).packet.count
  let e : Fin (Fintype.card ξ) ≃ ξ := (Fintype.equivFin ξ).symm
  refine ⟨e, fun p => ⟨rfl, rfl, ?_⟩⟩
  exact (Finset.mem_filter.mp (e p).1.property).2

theorem protectedRunSourceBatch_safe_normal_endpoints
    (ha : 0 < a) (upper : ℕ)
    (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
      ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
    (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
    {g0 bound clearance floor : ℕ}
    (hPhysical : ∀ r : PhysicalRunIndex I kind,
      DirectionalHoleAdmissible A (B r.val) movie M g0 bound clearance
        (.baseRun (physicalRunAxis r).val (physicalRunAxis r).property))
    (hG : floor ≤ g0) (hB : floor ≤ buffer)
    (b : Finset (PhysicalMovieEvent ι)) :
    let batch := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    ∀ p, (batch.asPeriodicMovieClip p).NormalWallMargins A floor := by
  intro batch p
  obtain ⟨e, hIndex⟩ := S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b
  obtain ⟨hBox, hNormal, _⟩ := hIndex p
  let clip := batch.asPeriodicMovieClip p
  have hAxis : clip.axis = (physicalRunAxis (e p).1.val).val :=
    (batch.clipNormal_eq p).trans hNormal
  have hLower : clip.normalStart = (batch.box p).lower clip.axis := rfl
  have hUpper : clip.normalStart + (clip.normalLength : ℤ) = (batch.box p).upper clip.axis := by
    rw [clip.normalLength_cast, add_sub_cancel]
    rfl
  change clip.NormalWallMargins A floor
  dsimp only [PeriodicMovieClip.NormalWallMargins]
  rw [hUpper, hLower, hAxis, hBox]
  exact (Q (e p).1.val).port_wallMargins (physicalRunAxis (e p).1.val).property
    (hPhysical (e p).1.val) hG hB (e p).2

theorem protectedRunSourceBatch_far_normal_endpoint
    (ha : 0 < a) (upper : ℕ)
    (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
      ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
    (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
    (b : Finset (PhysicalMovieEvent ι)) :
    let batch := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    ∀ p, let clip := batch.asPeriodicMovieClip p
      (buffer : ℤ) ≤ clip.normalStart - A.lower clip.axis ∨
      (buffer : ℤ) ≤ A.upper clip.axis - (clip.normalStart + (clip.normalLength : ℤ)) := by
  intro batch p clip
  obtain ⟨e, hIndex⟩ := S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b
  obtain ⟨hBox, hNormal, _⟩ := hIndex p
  have hAxis : clip.axis = (physicalRunAxis (e p).1.val).val :=
    (batch.clipNormal_eq p).trans hNormal
  have hLower : clip.normalStart = (batch.box p).lower clip.axis := rfl
  have hUpper : clip.normalStart + (clip.normalLength : ℤ) = (batch.box p).upper clip.axis := by
    rw [clip.normalLength_cast, add_sub_cancel]
    rfl
  rw [hUpper, hLower, hAxis, hBox]
  exact (Q (e p).1.val).far_port_end (e p).2

end ContinuousRectangleTilings.ScheduledDirectionalMovie

