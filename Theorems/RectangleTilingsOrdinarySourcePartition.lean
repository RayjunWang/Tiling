import Theorems.RectangleTilingsCombinedEventParkingSources
import Theorems.RectangleTilingsOutsideCellSourceReadback

/-! The ordinary exterior ports and already wrapped run ports retain
their two original labels in the common unary parking window. -/

set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (A : LiteralMoviePorts M movie face upper leftBound forward U)
  (B : LiteralMoviePorts M movie face upper rightBound forward V)
  (hDis : Disjoint U V)

def compositeLeft : Finset (Fin (A.append B hDis).count) :=
  Finset.univ.filter (fun p => ∃ a, A.appendIndex B hDis p = .inl a)

theorem compositeLeft_read (p : Fin (A.append B hDis).count) :
    p ∈ A.compositeLeft B hDis ↔ ∃ q, A.appendIndex B hDis p = .inl q := by
  simp only [compositeLeft, Finset.mem_filter, Finset.mem_univ, true_and]

theorem compositeRight_read (p : Fin (A.append B hDis).count) :
    p ∉ A.compositeLeft B hDis ↔ ∃ q, A.appendIndex B hDis p = .inr q := by
  rw [A.compositeLeft_read B hDis]
  cases A.appendIndex B hDis p <;> simp

theorem compositeLeft_biUnion {α : Type} (region : PeriodicMovieClip M movie → Finset α) :
    (A.compositeLeft B hDis).biUnion (fun p => region ((A.append B hDis).orientedParkingClip p)) =
      Finset.univ.biUnion (fun p => region (A.orientedParkingClip p)) := by
  let e := A.appendIndex B hDis
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, A.compositeLeft_read B hDis,
    A.append_orientedClip B hDis]
  constructor
  · rintro ⟨p, ⟨q, he⟩, hp⟩
    exact ⟨q, by simpa only [he, Sum.elim_inl] using hp⟩
  · rintro ⟨q, hq⟩
    have he : e (e.symm (.inl q)) = .inl q := e.apply_symm_apply _
    refine ⟨e.symm (.inl q), ⟨q, he⟩, ?_⟩
    change u ∈ region (Sum.elim A.orientedParkingClip B.orientedParkingClip (e (e.symm (.inl q))))
    simpa only [he, Sum.elim_inl] using hq

theorem orientedParkingClip_cover : Finset.univ.biUnion (fun p => (A.orientedParkingClip p).movieCells) =
    if forward then U else reflectRegion movie 0 U := by
  by_cases h : forward = true
  · rw [if_pos h]
    refine (Finset.biUnion_congr rfl (fun p _ => ?_)).trans A.cover
    rw [A.orientedParkingClip_region, if_pos h]
  · rw [if_neg h]
    calc
      _ = Finset.univ.biUnion (fun p => reflectRegion movie 0 (A.box p).finsetCells) := by
        apply Finset.biUnion_congr rfl
        intro p _
        rw [A.orientedParkingClip_region, if_neg h]
      _ = _ := by
        rw [← reflectRegion_biUnion]
        exact congrArg (reflectRegion movie 0) A.cover

namespace OrientedUnaryParkingPlan

variable {P : Finset (Box 4)} {κ : Type} {D : HalfOpenLatticeBox 3}
  {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {park : EventInterval}
  {arrival : ℤ} {gap margin minWidth slotNeed : ℕ}
  {T : LiteralMoviePorts M movie face upper leftBound forward U}
  (Q : OrientedUnaryParkingPlan (P := P) T D J O park arrival gap margin minWidth slotNeed)

theorem before_parking_is_source (p : Fin T.count) (u : Site 4) (hTime : u movie < park.lower) :
    u ∈ (Q.steps.X ⟨p, Finset.mem_univ _⟩).cells ↔ u ∈ (T.orientedParkingClip p).movieCells := by
  let X := Q.steps.X ⟨p, Finset.mem_univ _⟩
  have hClip : X.outgoing = T.orientedParkingClip p := Q.steps.sourceExact _
  have hCut : X.cut = park.lower := by rw [StraightMovieBridge.cut, hClip]; exact Q.source_end p
  have ho := X.ordered
  change X.cut ≤ X.arrival at ho
  have hw := Int.natCast_nonneg X.arrivalWidth
  have hEnd : u movie < X.arrival + ((X.arrivalWidth : ℕ) : ℤ) := by omega
  change u ∈ X.cells ↔ _
  rw [X.movieCells_mem, PeriodicMovieClip.movieCells, mem_extrudedRegion, hClip, Q.source_end p]
  simp only [hTime, hEnd, true_and]

end OrientedUnaryParkingPlan
end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
