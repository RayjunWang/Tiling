import Theorems.RectangleTilingsProtectedRunBankReadback
import Theorems.RectangleTilingsStationaryUnaryRod
import Theorems.RectangleTilingsDirectionalAdmissibility

/-! The literal routed run batch satisfies the same unary stock geometry as
the exterior sources. Width and contact bounds use the early run floor. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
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
  (ha : 0 < a) (upper : ℕ)
  (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
    ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
  (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
  (b : Finset (PhysicalMovieEvent ι))

theorem protectedRunBatch_unary_geometry {g0 B0 G minimum rawBound clearance pad minimumPort : ℕ}
    (hGeom : ∀ q ∈ I, DirectionalHoleAdmissible A (B q) movie M g0 B0 G (kind q))
    (hUpper : upper ≤ rawBound) (hClear : clearance ≤ g0) (hBuffer : clearance ≤ buffer)
    (hBufferPos : 0 < buffer) (hMinimum : minimum ≤ a) (hPort : minimumPort ≤ a)
    (hPad : pad + (M : ℕ) ≤ a)
    (hNormal : ∀ r p, (a : ℤ) ≤ ((Q r).packet.port p).upper (physicalRunAxis r).val -
      ((Q r).packet.port p).lower (physicalRunAxis r).val)
    (hMargin : ∀ r p j, j ≠ (physicalRunAxis r).val → j ≠ movie →
      (clearance : ℤ) ≤ ((Q r).packet.port p).lower j - A.lower j ∧
      (clearance : ℤ) ≤ A.upper j - ((Q r).packet.port p).upper j)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    let x := T.orientedParkingClip p
    let base := projectedLatticeBox A movie
    StationaryUnaryRod base x minimum rawBound clearance ∧
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ x.footprint.upper x.normal - x.footprint.lower x.normal ∧
      ∀ j ≠ x.normal, (minimumPort : ℤ) ≤ x.footprint.upper j - x.footprint.lower j := by
  intro T x base
  let k := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
  let r := k.1.val
  let n := (physicalRunAxis r).val
  let R := Q r
  let port := R.packet.port k.2
  have hBox : T.box p = port := by
    have h := S.protectedRunBatchGlobalKey_box direction Q ha upper hWidth hDis b p
    exact h.symm.trans
      ((R.literalPorts_withBound ha (physicalRunAxis r).property upper (hWidth r)).asPeriodicMovieClip_box k.2)
  have hAxis : movie.succAbove x.normal = n := by
    change movie.succAbove (T.clipNormal p) = n
    exact (T.clipNormal_eq p).trans
      ((S.protectedRunBatchGlobalKey_axis direction Q ha upper hWidth hDis b p).symm.trans
        (S.protectedRunPortClip_axis direction Q ha upper hWidth k))
  have hDim (j : Fin 3) : x.footprint.lower j = port.lower (movie.succAbove j) ∧
      x.footprint.upper j = port.upper (movie.succAbove j) := by
    change (T.box p).lower (movie.succAbove j) = _ ∧ (T.box p).upper (movie.succAbove j) = _
    rw [hBox]
    exact ⟨rfl, rfl⟩
  have hNDim : x.footprint.lower x.normal = port.lower n ∧ x.footprint.upper x.normal = port.upper n := by
    simpa only [hAxis] using hDim x.normal
  have hShort (j : Fin 3) (hj : j ≠ x.normal) : movie.succAbove j ≠ n :=
    fun h => hj (Fin.succAbove_right_injective (h.trans hAxis.symm))
  have hPos (j : Fin 4) : port.lower j < port.upper j := by
    by_cases h : j = n
    · subst j
      exact (R.normal_periodic k.2).1
    · exact sub_pos.mp ((Int.natCast_pos.mpr ha).trans_le (R.packet.port_minimum k.2 j h))
  have hNest (j : Fin 4) : A.lower j ≤ port.lower j ∧ port.upper j ≤ A.upper j := by
    have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos (R.packet.port_in_reserve k.2) j
    have hA := R.packet.geometry.in_ambient j
    exact ⟨hA.1.trans h.1, h.2.trans hA.2.2⟩
  have hWShort (j : Fin 3) (hj : j ≠ x.normal) : (a : ℤ) ≤ x.footprint.upper j - x.footprint.lower j := by
    rw [(hDim j).1, (hDim j).2]
    exact R.packet.port_minimum k.2 _ (hShort j hj)
  have hWNormal : (a : ℤ) ≤ x.footprint.upper x.normal - x.footprint.lower x.normal := by
    rw [hNDim.1, hNDim.2]
    exact hNormal r k.2
  have hPhysical :
      ( (B r.val).lower n = A.lower n ∨ (g0 : ℤ) ≤ (B r.val).lower n - A.lower n) ∧
      ( (B r.val).upper n = A.upper n ∨ (g0 : ℤ) ≤ A.upper n - (B r.val).upper n) := by
    have h := hGeom r.val r.property.1
    have hEq : kind r.val = .baseRun n (physicalRunAxis r).property := physicalRunAxis_kind r
    rw [hEq] at h
    have hh := h.boundary_gaps n
    have hNe : n ≠ movie := (physicalRunAxis r).property
    simpa [DirectionalHoleKind.requiredGap, hNe] using hh
  have hEnds :
      (port.lower n = (B r.val).lower n ∨ (buffer : ℤ) ≤ port.lower n - (B r.val).lower n) ∧
      (port.upper n = (B r.val).upper n ∨ (buffer : ℤ) ≤ (B r.val).upper n - port.upper n) :=
    R.boundary_ports k.2
  have hOwner := (hGeom r.val r.property.1).nested n
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (Int.ofNat_le.mpr hPad).trans hWNormal,
    fun j hj => (Int.ofNat_le.mpr hPort).trans (hWShort j hj)⟩
  · intro j
    change A.lower (movie.succAbove j) ≤ x.footprint.lower j ∧
      x.footprint.lower j ≤ x.footprint.upper j ∧ x.footprint.upper j ≤ A.upper (movie.succAbove j)
    rw [(hDim j).1, (hDim j).2]
    exact ⟨(hNest _).1, (hPos _).le, (hNest _).2⟩
  · intro j
    by_cases hj : j = x.normal
    · subst j
      exact (Int.ofNat_le.mpr hMinimum).trans hWNormal
    · exact (Int.ofNat_le.mpr hMinimum).trans (hWShort j hj)
  · intro j hj
    rw [(hDim j).1, (hDim j).2]
    exact (hWidth r k.2 _ (hShort j hj)).trans (Int.ofNat_le.mpr hUpper)
  · intro j hj
    change A.lower (movie.succAbove j) + (clearance : ℤ) ≤ x.footprint.lower j ∧
      x.footprint.upper j + (clearance : ℤ) ≤ A.upper (movie.succAbove j)
    rw [(hDim j).1, (hDim j).2]
    have h : (clearance : ℤ) ≤ port.lower (movie.succAbove j) - A.lower (movie.succAbove j) ∧
        (clearance : ℤ) ≤ A.upper (movie.succAbove j) - port.upper (movie.succAbove j) :=
      hMargin r k.2 _ (hShort j hj) (Fin.succAbove_ne _ _)
    exact ⟨by have hh := h.1; omega, by have hh := h.2; omega⟩
  · change (x.footprint.lower x.normal = A.lower (movie.succAbove x.normal) ∨
        (clearance : ℤ) ≤ x.footprint.lower x.normal - A.lower (movie.succAbove x.normal)) ∧
      (x.footprint.upper x.normal = A.upper (movie.succAbove x.normal) ∨
        (clearance : ℤ) ≤ A.upper (movie.succAbove x.normal) - x.footprint.upper x.normal)
    rw [hNDim.1, hNDim.2, hAxis]
    have hg := Int.ofNat_le.mpr hClear
    have hb := Int.ofNat_le.mpr hBuffer
    constructor
    · rcases hEnds.1 with he | hb'
      · exact hPhysical.1.imp (he.trans) (fun h => by rw [he]; exact hg.trans h)
      · exact Or.inr (by have hn := hOwner.1; omega)
    · rcases hEnds.2 with he | hb'
      · exact hPhysical.2.imp (he.trans) (fun h => by rw [he]; exact hg.trans h)
      · exact Or.inr (by have hn := hOwner.2.2; omega)
  · change A.lower (movie.succAbove x.normal) < x.footprint.lower x.normal ∨
      x.footprint.upper x.normal < A.upper (movie.succAbove x.normal)
    rw [hAxis, hNDim.1, hNDim.2]
    have hb := Int.natCast_pos.mpr hBufferPos
    have hFar : (buffer : ℤ) ≤ port.lower n - A.lower n ∨
        (buffer : ℤ) ≤ A.upper n - port.upper n := R.far_port_end k.2
    exact hFar.imp (fun h => by omega) (fun h => by omega)

end ContinuousRectangleTilings.ScheduledDirectionalMovie
