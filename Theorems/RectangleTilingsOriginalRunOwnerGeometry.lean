import Theorems.RectangleTilingsOriginalRunDirectionalHoles

/-!
# Actual owner geometry of original run requests

Both face owners are in the radius-three chart of the negative owner's
lower corner. Every bottom-slice owner is in the core-origin endpoint atlas
when the bounded core fits that radius. This transfers the proved source
endpoint avoidance into literal normal boundary padding of route owners.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem ordered_transverse_face_owners_near_negative_lower
    {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {run : Fin 4} {D E : HalfOpenLatticeBox 4}
    (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (hface : OrderedTransverseFace run D E) :
    D ∈ nearbyAssignedBoxes F x 3 D.lower ∧ E ∈ nearbyAssignedBoxes F x 3 D.lower := by
  obtain ⟨u, hu⟩ := hD
  obtain ⟨v, hv⟩ := hE
  have hDw (i : Fin 4) : D.upper i - D.lower i ≤ 3 * (F.scale : ℤ) := by
    simpa only [hu] using (F.boxAt_width x u i).2
  have hEp (i : Fin 4) : E.lower i < E.upper i := by
    have hw := (F.boxAt_width x v i).1
    rw [hv] at hw
    have hg : (0 : ℤ) ≤ gap := Nat.cast_nonneg _
    omega
  have hDm : D ∈ nearbyAssignedBoxes F x 3 D.lower := by
    have href := assignedBox_lower_reference F x ⟨u, hu⟩
    have hm := nearbyAssignedBoxes_mem F x 3 D.lower D.lower (CoordinateDistLE.refl _ _)
    rw [href] at hm
    exact hm
  obtain ⟨face, _, hplane, htan⟩ := hface
  let z : Site 4 := Function.update (fun i => max (D.lower i) (E.lower i)) face (E.lower face)
  have hzE : z ∈ E.cells := by
    intro i
    by_cases hi : i = face
    · subst i
      exact ⟨by simpa only [z, Function.update_self] using (le_rfl : E.lower face ≤ E.lower face),
        by simpa only [z, Function.update_self] using hEp face⟩
    · have ht := htan i hi
      simp only [z, Function.update_of_ne hi]
      exact ⟨le_max_right _ _, lt_of_lt_of_le ht (min_le_right _ _)⟩
  have hnear : CoordinateDistLE (3 * F.scale) z D.lower := by
    intro i
    have hw := hDw i
    have hDp : D.lower i < D.upper i := by
      have hp := (F.boxAt_width x u i).1
      rw [hu] at hp
      have hg : (0 : ℤ) ≤ gap := Nat.cast_nonneg _
      omega
    rw [abs_le]
    by_cases hi : i = face
    · subst i
      simp only [z, Function.update_self, Nat.cast_mul, Nat.cast_ofNat]
      constructor <;> omega
    · have ht := htan i hi
      have hl := le_max_left (D.lower i) (E.lower i)
      have hh : max (D.lower i) (E.lower i) < D.upper i := lt_of_lt_of_le ht (min_le_left _ _)
      simp only [z, Function.update_of_ne hi, Nat.cast_mul, Nat.cast_ofNat]
      constructor <;> omega
  have hEz : F.boxAt x z = E := by
    rw [← hv] at hzE
    exact (F.boxAt_agrees_on_box x hzE).trans hv
  exact ⟨hDm, hEz ▸ nearbyAssignedBoxes_mem F x 3 D.lower z hnear⟩

theorem negative_owner_face_owners_in_chart_three
    {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {run : Fin 4} {D E : HalfOpenLatticeBox 4} (p : Site 4)
    (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (hnegative : NegativeOwnerAtZero run (D.translate (-p)) (E.translate (-p))) :
    D ∈ nearbyAssignedBoxes F x 3 p ∧ E ∈ nearbyAssignedBoxes F x 3 p := by
  rcases hnegative.anchor_cases p with ⟨hp, hface⟩ | ⟨hp, hface⟩
  · rw [hp]
    exact ordered_transverse_face_owners_near_negative_lower F x hD hE hface
  · rw [hp]
    exact (ordered_transverse_face_owners_near_negative_lower F x hE hD hface).symm

theorem VariableRunTemplate.bottom_owner_mem_nearby
    {nearFactor gap M base h0 : ℕ} {C : AlignedAnchorClass 4}
    (T : VariableRunTemplate C M base h0) (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (hM : 0 < M) (hcore : ∀ j, T.core j ≤ 3 * F.scale)
    (run : Fin 4) (hi : T.tails run ≠ 0) {D : HalfOpenLatticeBox 4}
    (hD : D ∈ actualCarrierSlots F x (runGeometryCells (literalSliceBox (T.rod run) run ((T.rod run).lower run)))) :
    D ∈ nearbyAssignedBoxes F x 3 C.origin := by
  have hheight : (T.rod run).lower run < (T.rod run).upper run := by
    rw [T.rod_normal_length]
    have hp : (0 : ℤ) < ((M * T.tails run : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hM (Nat.pos_of_ne_zero hi)
    omega
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hD
  have hz' := (mem_literalSliceBox (T.rod run) run ((T.rod run).lower run) ⟨le_rfl, hheight⟩ z).mp
    ((mem_runGeometryCells _ _).mp hz)
  have hnear : CoordinateDistLE (3 * F.scale) z C.origin := by
    intro j
    have hc : (T.core j : ℤ) ≤ 3 * (F.scale : ℤ) := by exact_mod_cast hcore j
    rw [abs_le]
    by_cases hj : j = run
    · subst j
      have heq := hz'.2
      rw [T.rod_normal_lower] at heq
      change z run = C.origin run + (T.core run : ℤ) at heq
      have hnonneg : (0 : ℤ) ≤ T.core run := Nat.cast_nonneg _
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      constructor <;> omega
    · have hh := hz'.1 j
      simp only [VariableRunTemplate.rod, runGeometryRod, runGeometryBox, Pi.add_apply,
        Pi.single_apply, hj, if_false, add_zero, Function.update_of_ne hj] at hh
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      constructor <;> omega
  exact he ▸ nearbyAssignedBoxes_mem F x 3 C.origin z hnear

theorem endpointBoundaryPadded_of_interval_avoidance (lo hi point : ℤ) (padding : ℕ)
    (hinside : lo ≤ point ∧ point ≤ hi)
    (hlo : (padding : ℤ) ≤ |point - lo|) (hhi : (padding : ℤ) ≤ |point - hi|) :
    EndpointBoundaryPadded lo hi (padding : ℤ) point := by
  refine ⟨Or.inr ?_, Or.inr ?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hinside.1)] at hlo
    omega
  · rw [abs_of_nonpos (sub_nonpos.mpr hinside.2)] at hhi
    omega

theorem VariableRunTemplate.original_run_bottom_owner_padding
    {nearFactor gap M base h0 padding : ℕ} {C : AlignedAnchorClass 4}
    (T : VariableRunTemplate C M base h0) (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (hM : 0 < M) (hcore : ∀ j, T.core j ≤ 3 * F.scale)
    (run : Fin 4) (hi : T.tails run ≠ 0) {D : HalfOpenLatticeBox 4}
    (hD : D ∈ actualCarrierSlots F x (runGeometryCells (literalSliceBox (T.rod run) run ((T.rod run).lower run))))
    (hinterval : D.lower run ≤ (T.rod run).lower run ∧ (T.rod run).upper run ≤ D.upper run)
    (havoid : ∀ level, level ∈ actualEndpointLevels F x 3 C.origin run →
      (padding : ℤ) ≤ |(T.rod run).lower run - level| ∧
        (padding : ℤ) ≤ |(T.rod run).upper run - level|) :
    EndpointBoundaryPadded (D.lower run) (D.upper run) (padding : ℤ) ((T.rod run).lower run) ∧
      EndpointBoundaryPadded (D.lower run) (D.upper run) (padding : ℤ) ((T.rod run).upper run) := by
  have hnear := T.bottom_owner_mem_nearby F x hM hcore run hi hD
  have hlo : D.lower run ∈ actualEndpointLevels F x 3 C.origin run :=
    (mem_actualEndpointLevels F x 3 C.origin run _).mpr ⟨D, hnear, Or.inl rfl⟩
  have hhi : D.upper run ∈ actualEndpointLevels F x 3 C.origin run :=
    (mem_actualEndpointLevels F x 3 C.origin run _).mpr ⟨D, hnear, Or.inr rfl⟩
  have hlength : (T.rod run).lower run ≤ (T.rod run).upper run := by
    rw [T.rod_normal_length]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact ⟨endpointBoundaryPadded_of_interval_avoidance _ _ _ padding
      ⟨hinterval.1, hlength.trans hinterval.2⟩ (havoid _ hlo).1 (havoid _ hhi).1,
    endpointBoundaryPadded_of_interval_avoidance _ _ _ padding
      ⟨hinterval.1.trans hlength, hinterval.2⟩ (havoid _ hlo).2 (havoid _ hhi).2⟩

end ContinuousRectangleTilings
