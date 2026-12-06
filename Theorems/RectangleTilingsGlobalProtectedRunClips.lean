import Theorems.RectangleTilingsProtectedRunBatchReadback
import Theorems.RectangleTilingsLiteralMoviePortFootprintGuards

/-! A single global key for each real split-aware source, before any
parking.  The short-side bound is the actual export bound, rather than
the possibly much larger scheduled wrapper width. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace ContinuousRectangleTilings

open scoped Classical
open ProjectedArray

def ProtectedRunSource.literalPorts_withBound
    {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {M : ℕ+} {bottom top expansion a K buffer : ℕ} {band : EventInterval} {forward : Bool}
    (Q : ProtectedRunSource P A B movie normal M bottom top expansion a K buffer band forward)
    (ha : 0 < a) (hn : normal ≠ movie) (upper : ℕ)
    (hWidth : ∀ p j, j ≠ normal → (Q.packet.port p).upper j - (Q.packet.port p).lower j ≤ (upper : ℤ)) :
    LiteralMoviePorts M movie (if forward then band.upper else band.lower) upper K forward Q.packet.ports where
  count := Q.packet.count
  count_le := Q.packet.count_le
  box := Q.packet.port
  normal := fun _ => normal
  normal_ne := fun _ => hn
  normal_pos p := (Q.normal_periodic p).1
  periodic p := (Q.normal_periodic p).2
  transverse p j hj := ⟨(Int.natCast_pos.mpr ha).trans_le (Q.packet.port_minimum p j hj), hWidth p j hj⟩
  on_face := Q.on_face
  disjoint := Q.packet.port_disjoint
  cover := rfl

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
  (direction : Finset (PhysicalMovieEvent ι) → Bool)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
      (S.band (S.assign r)) (direction (S.assign r)))

abbrev ProtectedRunPortKey := Σ r : ↥(physicalRunInventory I kind), Fin (Q r.val).packet.count

theorem protectedRunPortKey_card_le : Fintype.card (S.ProtectedRunPortKey direction Q) ≤ I.card * K := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hRuns : (physicalRunInventory I kind).card ≤ I.card := by
    calc
      _ = ((physicalRunInventory I kind).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ _ := Finset.card_le_card (by
        intro p hp
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp
        exact r.property.1)
  calc
    _ ≤ ∑ _r : ↥(physicalRunInventory I kind), K := Finset.sum_le_sum (fun r _ => (Q r.val).packet.count_le)
    _ = (physicalRunInventory I kind).card * K := by simp
    _ ≤ _ := Nat.mul_le_mul_right K hRuns

def protectedRunPortClip (ha : 0 < a) (upper : ℕ)
    (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
      ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
    (p : S.ProtectedRunPortKey direction Q) : PeriodicMovieClip M movie :=
  ((Q p.1.val).literalPorts_withBound ha (physicalRunAxis p.1.val).property upper (hWidth p.1.val)).asPeriodicMovieClip p.2

variable (ha : 0 < a) (upper : ℕ)
  (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
    ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))

theorem protectedRunPortClip_cells (p : S.ProtectedRunPortKey direction Q) :
    (S.protectedRunPortClip direction Q ha upper hWidth p).movieCells = ((Q p.1.val).packet.port p.2).finsetCells :=
  ((Q p.1.val).literalPorts_withBound ha (physicalRunAxis p.1.val).property upper (hWidth p.1.val)).asPeriodicMovieClip_cells p.2

theorem protectedRunPortClip_axis (p : S.ProtectedRunPortKey direction Q) :
    (S.protectedRunPortClip direction Q ha upper hWidth p).axis = (physicalRunAxis p.1.val).val :=
  ((Q p.1.val).literalPorts_withBound ha (physicalRunAxis p.1.val).property upper (hWidth p.1.val)).clipNormal_eq p.2

theorem protectedRunPortClip_nested (p : S.ProtectedRunPortKey direction Q) :
    (S.protectedRunPortClip direction Q ha upper hWidth p).footprint.IsNestedIn (projectedLatticeBox A movie) := by
  have hPos (j : Fin 4) : ((Q p.1.val).packet.port p.2).lower j < ((Q p.1.val).packet.port p.2).upper j := by
    by_cases hj : j = (physicalRunAxis p.1.val).val
    · subst j; exact ((Q p.1.val).normal_periodic p.2).1
    · exact sub_pos.mp ((Int.natCast_pos.mpr ha).trans_le ((Q p.1.val).packet.port_minimum p.2 j hj))
  have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos ((Q p.1.val).packet.port_in_reserve p.2)
  intro j
  have hA := (Q p.1.val).packet.geometry.in_ambient (movie.succAbove j)
  exact ⟨hA.1.trans (h _).1, (hPos _).le, (h _).2.trans hA.2.2⟩

theorem protectedRunPortClip_width (p : S.ProtectedRunPortKey direction Q) (j : Fin 3)
    (hj : j ≠ (S.protectedRunPortClip direction Q ha upper hWidth p).normal) :
    (S.protectedRunPortClip direction Q ha upper hWidth p).footprint.upper j -
      (S.protectedRunPortClip direction Q ha upper hWidth p).footprint.lower j ≤ (upper : ℤ) := by
  let T := (Q p.1.val).literalPorts_withBound ha (physicalRunAxis p.1.val).property upper (hWidth p.1.val)
  have hn : movie.succAbove j ≠ (physicalRunAxis p.1.val).val := by
    intro he
    exact hj (Fin.succAbove_right_injective (he.trans (T.clipNormal_eq p.2).symm))
  exact hWidth p.1.val p.2 (movie.succAbove j) hn

theorem protectedRunPortClip_normalLength (p : S.ProtectedRunPortKey direction Q) :
    (M : ℕ) ≤ (S.protectedRunPortClip direction Q ha upper hWidth p).normalLength :=
  ((Q p.1.val).literalPorts_withBound ha (physicalRunAxis p.1.val).property upper (hWidth p.1.val)).one_period_le_normalLength p.2

theorem protectedRunPortClip_normalMargins {g0 bound clearance floor : ℕ}
    (hPhysical : ∀ r : PhysicalRunIndex I kind,
      DirectionalHoleAdmissible A (B r.val) movie M g0 bound clearance
        (.baseRun (physicalRunAxis r).val (physicalRunAxis r).property))
    (hG : floor ≤ g0) (hB : floor ≤ buffer) (p : S.ProtectedRunPortKey direction Q) :
    (S.protectedRunPortClip direction Q ha upper hWidth p).NormalWallMargins A floor := by
  let C := S.protectedRunPortClip direction Q ha upper hWidth p
  have hAxis : C.axis = (physicalRunAxis p.1.val).val := S.protectedRunPortClip_axis direction Q ha upper hWidth p
  have hLower : C.normalStart = ((Q p.1.val).packet.port p.2).lower C.axis := rfl
  have hUpper : C.normalStart + (C.normalLength : ℤ) = ((Q p.1.val).packet.port p.2).upper C.axis := by
    rw [C.normalLength_cast, add_sub_cancel]
    rfl
  change C.NormalWallMargins A floor
  dsimp only [PeriodicMovieClip.NormalWallMargins]
  rw [hUpper, hLower, hAxis]
  exact (Q p.1.val).port_wallMargins (physicalRunAxis p.1.val).property (hPhysical p.1.val) hG hB p.2

theorem protectedRunPortClip_far_normal_endpoint (p : S.ProtectedRunPortKey direction Q) :
    let C := S.protectedRunPortClip direction Q ha upper hWidth p
    (buffer : ℤ) ≤ C.normalStart - A.lower C.axis ∨
      (buffer : ℤ) ≤ A.upper C.axis - (C.normalStart + (C.normalLength : ℤ)) := by
  intro C
  have hAxis : C.axis = (physicalRunAxis p.1.val).val := S.protectedRunPortClip_axis direction Q ha upper hWidth p
  have hLower : C.normalStart = ((Q p.1.val).packet.port p.2).lower C.axis := rfl
  have hUpper : C.normalStart + (C.normalLength : ℤ) = ((Q p.1.val).packet.port p.2).upper C.axis := by
    rw [C.normalLength_cast, add_sub_cancel]
    rfl
  rw [hUpper, hLower, hAxis]
  exact (Q p.1.val).far_port_end p.2

theorem protectedRunPortClips_cover :
    (Finset.univ : Finset (S.ProtectedRunPortKey direction Q)).biUnion
      (fun p => (S.protectedRunPortClip direction Q ha upper hWidth p).movieCells) =
      (physicalRunInventory I kind).biUnion (fun r => (Q r).packet.ports) := by
  ext x
  constructor
  · intro hx
    obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨p.1.val, p.1.property,
      Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _, (S.protectedRunPortClip_cells direction Q ha upper hWidth p) ▸ hx⟩⟩
  · intro hx
    obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_biUnion.mpr ⟨⟨⟨r, hr⟩, p⟩, Finset.mem_univ _, ?_⟩
    rw [S.protectedRunPortClip_cells]
    exact hx

theorem protectedRunPortClips_cover_realization (W : ScheduledMovieRealization S)
    (hPorts : ∀ r, (W.packet r).ports = (Q r).packet.ports) :
    (Finset.univ : Finset (S.ProtectedRunPortKey direction Q)).biUnion
      (fun p => (S.protectedRunPortClip direction Q ha upper hWidth p).movieCells) = W.runChannels := by
  rw [S.protectedRunPortClips_cover direction Q ha upper hWidth]
  apply Finset.biUnion_congr rfl
  intro r _
  exact (hPorts r).symm

end ScheduledDirectionalMovie
end ContinuousRectangleTilings
