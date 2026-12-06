import Theorems.RectangleTilingsLiteralParkingCollectorCatalogue
import Theorems.RectangleTilingsGuardedMachineParkedFaces

/-! Literal machine source normal geometry comes from the actual shared
machine room and its positive birth/death stages, before any parking move. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
namespace ContinuousRectangleTilings.ProjectedArray
open scoped Classical

theorem SharedMovieEndpointGrid.machine_width_bound
    {ι : Type} {M : ℕ+} {events : ℕ} {A : HalfOpenLatticeBox 3} {I : Finset ι}
    {obstacle : ι → HalfOpenLatticeBox 3} {side width depth margin outerMargin guard : ℕ}
    (G : SharedMovieEndpointGrid M events A I obstacle side width depth margin outerMargin guard) :
    ∀ j, G.machine.upper j - G.machine.lower j ≤ ((max (((M : ℕ) + 1) * width) depth : ℕ) : ℤ) := by
  intro j
  by_cases hj : j = (2 : Fin 3)
  · subst j
    rw [G.depthSize]
    exact Int.ofNat_le.mpr (le_max_right _ _)
  · rw [G.lateralSize j hj, add_sub_cancel_left]
    exact_mod_cast (le_max_left (((M : ℕ) + 1) * width) depth)

theorem LiteralMoviePorts.oriented_normal_bound_of_stage
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ} {face : ℤ}
    {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (S : LiteralMoviePorts M movie face upper countBound forward U)
    {room : HalfOpenLatticeBox 3} {start : ℤ} {height normalBound : ℕ}
    {input output : ArrayBoundary P movie scale}
    (stage : PositiveArrayStage room.finsetCells input output U start height)
    (hWidth : ∀ j, room.upper j - room.lower j ≤ (normalBound : ℤ)) :
    ∀ p, (S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal -
      (S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal ≤ (normalBound : ℤ) := by
  intro p
  have hn := S.footprint_nested_of_subset_slab room start height stage.reserveSubset p (S.orientedParkingClip p).normal
  have hw := hWidth (S.orientedParkingClip p).normal
  change room.lower (S.orientedParkingClip p).normal ≤ (S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal ∧
    (S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal ≤ (S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal ∧
    (S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal ≤ room.upper (S.orientedParkingClip p).normal at hn
  omega

theorem LiteralMoviePorts.oriented_normal_walls_of_projected_buffer
    {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (S : LiteralMoviePorts M movie face upper countBound forward U)
    (A : HalfOpenLatticeBox 3) (cutoff pad buffer : ℕ)
    (hFloor : max cutoff (pad + (M : ℕ)) ≤ buffer)
    (hBuffer : ∀ p j, A.lower j + (buffer : ℤ) ≤ (S.footprint p).lower j ∧
      (S.footprint p).upper j + (buffer : ℤ) ≤ A.upper j) :
    ∀ p,
      ((S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal = A.lower (S.orientedParkingClip p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          (S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal - A.lower (S.orientedParkingClip p).normal) ∧
      ((S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal = A.upper (S.orientedParkingClip p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          A.upper (S.orientedParkingClip p).normal - (S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal) := by
  intro p
  have h := hBuffer p (S.orientedParkingClip p).normal
  have hf := Int.ofNat_le.mpr hFloor
  change A.lower (S.orientedParkingClip p).normal + (buffer : ℤ) ≤
      (S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal ∧
    (S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal + (buffer : ℤ) ≤
      A.upper (S.orientedParkingClip p).normal at h
  exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

theorem FixedOutsideSplitArrayMachine.literal_collector_normal_geometry
    {ι : Type} {M : ℕ+} {movie : Fin 4} {events : ℕ}
    {ambient : HalfOpenLatticeBox 4} {J : Finset ι} {obstacle : ι → HalfOpenLatticeBox 3}
    {side width depth margin outerMargin gridGuard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox ambient movie) J obstacle
      side width depth margin outerMargin gridGuard)
    {P : Finset (Box 4)} {scale : ℕ} {A B : ArrayBoundary P movie scale}
    {start : ℤ} {H mid upper bound upper' bound' : ℕ}
    (X : FixedOutsideSplitArrayMachine P M movie scale G.machine A B start H mid)
    (S : LiteralMoviePorts M movie (start + (H : ℤ)) upper bound true X.forward)
    (T : LiteralMoviePorts M movie (start + ((H + mid : ℕ) : ℤ)) upper' bound' false X.backward)
    (cutoff pad : ℕ) (hFloor : max cutoff (pad + (M : ℕ)) ≤ outerMargin) :
    let normalBound := max (((M : ℕ) + 1) * width) depth
    (∀ p, (S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal -
      (S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal ≤ (normalBound : ℤ)) ∧
    (∀ p, (T.orientedParkingClip p).footprint.upper (T.orientedParkingClip p).normal -
      (T.orientedParkingClip p).footprint.lower (T.orientedParkingClip p).normal ≤ (normalBound : ℤ)) ∧
    (∀ p,
      ((S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal =
          (projectedLatticeBox ambient movie).lower (S.orientedParkingClip p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          (S.orientedParkingClip p).footprint.lower (S.orientedParkingClip p).normal -
            (projectedLatticeBox ambient movie).lower (S.orientedParkingClip p).normal) ∧
      ((S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal =
          (projectedLatticeBox ambient movie).upper (S.orientedParkingClip p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          (projectedLatticeBox ambient movie).upper (S.orientedParkingClip p).normal -
            (S.orientedParkingClip p).footprint.upper (S.orientedParkingClip p).normal)) ∧
    (∀ p,
      ((T.orientedParkingClip p).footprint.lower (T.orientedParkingClip p).normal =
          (projectedLatticeBox ambient movie).lower (T.orientedParkingClip p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          (T.orientedParkingClip p).footprint.lower (T.orientedParkingClip p).normal -
            (projectedLatticeBox ambient movie).lower (T.orientedParkingClip p).normal) ∧
      ((T.orientedParkingClip p).footprint.upper (T.orientedParkingClip p).normal =
          (projectedLatticeBox ambient movie).upper (T.orientedParkingClip p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          (projectedLatticeBox ambient movie).upper (T.orientedParkingClip p).normal -
            (T.orientedParkingClip p).footprint.upper (T.orientedParkingClip p).normal)) := by
  intro normalBound
  obtain ⟨hS, hT, _, _, _, _⟩ := X.literal_source_endpoints_in_sharedRoom G S T
  exact ⟨S.oriented_normal_bound_of_stage X.parts.birthStage G.machine_width_bound,
    T.oriented_normal_bound_of_stage X.parts.deathStage G.machine_width_bound,
    S.oriented_normal_walls_of_projected_buffer _ cutoff pad outerMargin hFloor hS,
    T.oriented_normal_walls_of_projected_buffer _ cutoff pad outerMargin hFloor hT⟩

end ContinuousRectangleTilings.ProjectedArray
