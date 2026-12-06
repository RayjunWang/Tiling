import Theorems.RectangleTilingsLiteralMoviePortAppend
import Theorems.RectangleTilingsProtectedRunBankReadback

/-! Combine the actual ordinary and protected run sources at one band
face. Every geometric bound refers to the original port of its group. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (A : LiteralMoviePorts M movie face upper leftBound forward U)
  (B : LiteralMoviePorts M movie face upper rightBound forward V)

theorem disjoint_regions_of_orientedFootprints
    (hCross : ∀ p q, Disjoint (A.orientedParkingClip p).footprint.finsetCells
      (B.orientedParkingClip q).footprint.finsetCells) :
    Disjoint U V := by
  rw [← A.cover, ← B.cover]
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hv
  have hPA : movie.removeNth u ∈ (A.orientedParkingClip p).footprint.finsetCells := by
    rw [A.orientedParkingClip_footprint, HalfOpenLatticeBox.mem_finsetCells_iff]
    exact fun j => ((A.box p).mem_finsetCells_iff u).mp hp (movie.succAbove j)
  have hPB : movie.removeNth u ∈ (B.orientedParkingClip q).footprint.finsetCells := by
    rw [B.orientedParkingClip_footprint, HalfOpenLatticeBox.mem_finsetCells_iff]
    exact fun j => ((B.box q).mem_finsetCells_iff u).mp hq (movie.succAbove j)
  exact Finset.disjoint_left.mp (hCross p q) hPA hPB

theorem append_oriented_pairwise (hDis : Disjoint U V) (guard : ℤ)
    (hA : Pairwise fun p q => (A.orientedParkingClip p).footprint.SeparatedBy
      (A.orientedParkingClip q).footprint guard)
    (hB : Pairwise fun p q => (B.orientedParkingClip p).footprint.SeparatedBy
      (B.orientedParkingClip q).footprint guard)
    (hCross : ∀ p q, (A.orientedParkingClip p).footprint.SeparatedBy
      (B.orientedParkingClip q).footprint guard) :
    Pairwise fun p q => ((A.append B hDis).orientedParkingClip p).footprint.SeparatedBy
      ((A.append B hDis).orientedParkingClip q).footprint guard := by
  intro p q hne
  have hIndex : A.appendIndex B hDis p ≠ A.appendIndex B hDis q :=
    fun h => hne ((A.appendIndex B hDis).injective h)
  rw [A.append_orientedClip B hDis p, A.append_orientedClip B hDis q]
  cases hp : A.appendIndex B hDis p with
  | inl a =>
      cases hq : A.appendIndex B hDis q with
      | inl b => exact hA (fun h => hIndex (hp.trans ((congrArg Sum.inl h).trans hq.symm)))
      | inr b => exact hCross a b
  | inr a =>
      cases hq : A.appendIndex B hDis q with
      | inl b => exact (hCross b a).symm
      | inr b => exact hB (fun h => hIndex (hp.trans ((congrArg Sum.inr h).trans hq.symm)))

theorem append_oriented_geometry (hDis : Disjoint U V)
    (good : PeriodicMovieClip M movie → Prop)
    (hA : ∀ p, good (A.orientedParkingClip p)) (hB : ∀ p, good (B.orientedParkingClip p)) :
    ∀ p, good ((A.append B hDis).orientedParkingClip p) := by
  intro p
  rw [A.append_orientedClip B hDis p]
  cases A.appendIndex B hDis p with
  | inl q => exact hA q
  | inr q => exact hB q

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
