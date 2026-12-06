import Theorems.RectangleTilingsPreselectedTransverseLanes
import Theorems.RectangleTilingsRealizedPhysicalGeometry

/-! Select the common bank around every actual physical wrapper and
the shared machine room before any event emits ports. -/

set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (W : ScheduledMovieRealization S)

def bankObstacle (room : HalfOpenLatticeBox 3) : ι ⊕ Unit → HalfOpenLatticeBox 3 :=
  Sum.elim (fun p => projectedLatticeBox (W.physicalBox p) movie) (fun _ => room)

def bankObstacleKeys (I : Finset ι) : Finset (ι ⊕ Unit) := I.disjSum {()}

theorem physicalBox_projected_short {g0 B0 G : ℕ}
    (hNative : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (p : ι) (hp : p ∈ I) : ∃ normal : Fin 3, ∀ j ≠ normal,
      (projectedLatticeBox (W.physicalBox p) movie).upper j -
        (projectedLatticeBox (W.physicalBox p) movie).lower j ≤ ((max B0 W.expansion : ℕ) : ℤ) := by
  cases h : (kind p).isBaseRun
  · rw [W.physicalBox_eq_native p h]
    refine ⟨0, fun j _ => ?_⟩
    have hCondition := (hNative p hp).side_condition
    have hWidth : (B p).upper (movie.succAbove j) - (B p).lower (movie.succAbove j) ≤ (B0 : ℤ) := by
      cases hKind : kind p with
      | bounded => rw [hKind] at hCondition; exact hCondition _
      | movieLong => rw [hKind] at hCondition; exact hCondition _ (Fin.succAbove_ne _ _)
      | baseRun axis transverse => simp [hKind, DirectionalHoleKind.isBaseRun] at h
    exact hWidth.trans (Int.ofNat_le.mpr (le_max_left _ _))
  · let r : PhysicalRunIndex I kind := ⟨p, hp, h⟩
    obtain ⟨normal, hNormal⟩ := Fin.exists_succAbove_eq (physicalRunAxis r).property
    have hBox : W.physicalBox p = (W.packet r).reserve := W.physicalBox_eq_run r
    rw [hBox]
    refine ⟨normal, fun j hj => ?_⟩
    have hn : movie.succAbove j ≠ (physicalRunAxis r).val :=
      fun e => hj (Fin.succAbove_right_injective (e.trans hNormal.symm))
    exact ((W.packet r).geometry.transverse_width (movie.succAbove j)
      (Fin.succAbove_ne _ _) hn).trans (Int.ofNat_le.mpr (le_max_right _ _))

end ContinuousRectangleTilings.ScheduledMovieRealization

namespace ContinuousRectangleTilings

theorem exists_uniform_preselectedBank_forActualMovie (mesh : ℕ+)
    (keys physicalCount side bound guard margin : ℕ) (hSide : (mesh : ℕ) ∣ side) :
    ∃ wide : ℕ, 0 < wide ∧
    ∀ {ι τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
      {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
      (W : ScheduledMovieRealization S) (room : HalfOpenLatticeBox 3) (phase : Site 3) (K : Finset τ)
      (g0 B0 G : ℕ),
    K.card ≤ keys → I.card ≤ physicalCount → max B0 W.expansion ≤ bound →
    (∀ j, room.upper j - room.lower j ≤ (bound : ℤ)) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    (∀ j, (wide : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) →
    Nonempty (PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) K
      (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle room) side guard margin) := by
  obtain ⟨wide, hWide, bank⟩ := exists_uniform_preselectedTransverseLanes mesh
    keys (physicalCount + 1) side bound guard margin hSide
  refine ⟨wide, hWide, ?_⟩
  intro ι τ _ P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK S
    W room phase K g0 B0 G hKeys hCount hSize hRoom hGeometry hLarge
  apply bank (projectedLatticeBox A movie) phase K _ (W.bankObstacle room) hKeys _ _ hLarge
  · simp only [ScheduledMovieRealization.bankObstacleKeys, Finset.card_disjSum, Finset.card_singleton]
    exact Nat.add_le_add_right hCount _
  · intro q hq
    cases q with
    | inl p =>
        have hp : p ∈ I := Finset.inl_mem_disjSum.mp hq
        obtain ⟨n, hn⟩ := W.physicalBox_projected_short hGeometry p hp
        exact ⟨n, fun j hj => (hn j hj).trans (Int.ofNat_le.mpr hSize)⟩
    | inr _ => exact ⟨0, fun j _ => hRoom j⟩

end ContinuousRectangleTilings
