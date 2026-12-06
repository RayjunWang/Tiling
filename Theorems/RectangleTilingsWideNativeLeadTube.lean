import Theorems.RectangleTilingsWideNativeRoomBridge
import Theorems.RectangleTilingsEndpointNetworkExterior

/-! A real coarse tube keeps the native and regular nodes separated. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

def nativeWideLeadEnds (R : HalfOpenLatticeBox 3) (T : ℕ) (coarse : Site 3) (reflected : Bool) : ℤ × ℤ :=
  if reflected then ((placedGridRoom T coarse).upper 2, R.lower 2)
  else (R.upper 2, (placedGridRoom T coarse).lower 2)

/-- A straight lead from the literal wide native face to its separately
placed regular room. A positive lead length permits the two nodes to
remain separately removed in the late endpoint chart. -/
def nativeWideLeadTube (R : HalfOpenLatticeBox 3) (T : ℕ) (coarse : Site 3)
    (reflected core : Bool) : HalfOpenLatticeBox 3 :=
  (if core then placedGridCore T coarse else placedGridRoom T coarse).axisSlab 2
    (nativeWideLeadEnds R T coarse reflected).1 (nativeWideLeadEnds R T coarse reflected).2

theorem nativeWideLead_shell (R : HalfOpenLatticeBox 3) (T : ℕ) (coarse : Site 3) (reflected : Bool)
    (hLength : (T : ℤ) ≤ (nativeWideLeadEnds R T coarse reflected).2 -
      (nativeWideLeadEnds R T coarse reflected).1) :
    StraightCorridorShell (nativeWideLeadTube R T coarse reflected false) (nativeWideLeadTube R T coarse reflected true)
      2 (T : ℤ) := by
  refine ⟨rfl, rfl, hLength, ?_⟩
  intro j hj c
  have h := room_margins T coarse j c
  cases c with
  | none =>
    simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, annularGridInterval] using h
  | some b =>
    cases b <;>
      simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, annularGridInterval] using h

theorem nativeWideLead_roomProfile (R : HalfOpenLatticeBox 3) (T : ℕ) (coarse : Site 3) (reflected : Bool) :
    CorridorRoomProfile (nativeWideLeadTube R T coarse reflected false) (nativeWideLeadTube R T coarse reflected true)
      (placedGridRoom T coarse) (placedGridCore T coarse) 2 reflected := by
  constructor
  · cases reflected <;> simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab]
  · intro j hj
    simp [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]

theorem nativeWideLead_disjoint_ownNodes (R : HalfOpenLatticeBox 3) (T : ℕ) (coarse : Site 3) (reflected : Bool) :
    Disjoint (nativeWideLeadTube R T coarse reflected false).cells R.cells ∧
      Disjoint (nativeWideLeadTube R T coarse reflected false).cells (placedGridRoom T coarse).cells := by
  constructor <;> apply Set.disjoint_left.mpr <;> intro x hx hy
  all_goals
    have h := hx 2
    have h' := hy 2
    cases reflected <;> simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab] at h <;> omega

theorem nativeWideLead_attached {ι : Type} (I : Finset ι) (base : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (native late : ι) (hNative : native ∈ I) (hLate : late ∈ I)
    (T : ℕ) (coarse : Site 3) (reflected : Bool)
    (hRoom : node late = placedGridRoom T coarse)
    (hNativePos : (node native).lower 2 < (node native).upper 2) (hT : 0 < T)
    (hTangent : ∀ j ≠ (2 : Fin 3),
      (node native).lower j ≤ (placedGridCore T coarse).lower j ∧
        (placedGridCore T coarse).upper j ≤ (node native).upper j) :
    TubeEndAttachment I base node
      (nativeWideLeadTube (node native) T coarse reflected false)
      (nativeWideLeadTube (node native) T coarse reflected true) 2 := by
  have hRoomPos : (node late).lower 2 < (node late).upper 2 := by
    rw [hRoom]
    simp [placedGridRoom]
    have h := Int.natCast_pos.mpr hT
    omega
  have hCoreRoom (j : Fin 3) :
      (node late).lower j ≤ (placedGridCore T coarse).lower j ∧
        (placedGridCore T coarse).upper j ≤ (node late).upper j := by
    rw [hRoom]
    simp [placedGridRoom, placedGridCore]
    have h := Int.natCast_nonneg T
    omega
  cases reflected
  · refine ⟨Or.inr ⟨native, hNative, ?_, hNativePos, ?_⟩, Or.inr ⟨late, hLate, ?_, hRoomPos, ?_⟩⟩
    · simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab]
    · intro j hj
      simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hTangent j hj
    · simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab, hRoom]
    · intro j hj
      simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hCoreRoom j
  · refine ⟨Or.inr ⟨late, hLate, ?_, hRoomPos, ?_⟩, Or.inr ⟨native, hNative, ?_, hNativePos, ?_⟩⟩
    · simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab, hRoom]
    · intro j hj
      simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hCoreRoom j
    · simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab]
    · intro j hj
      simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hTangent j hj

theorem nativeLandingRoom_joins_wideLead (R : HalfOpenLatticeBox 3) (T enlargement : ℕ)
    (fine coarse : Site 3) (reflected : Bool) (cut : ℤ)
    (hLabel : ∀ j ≠ (2 : Fin 3), fine j = wideNativeFineLabel enlargement (coarse j)) :
    let scale := wideNativeGridScale T enlargement
    let tube := nativeWideLeadTube R scale coarse reflected true
    FatRectangularFaceAdjacent (scale : ℤ)
      (nativeLandingRoom R T (wideNativeGridWing T enlargement) fine reflected cut) tube := by
  intro scale tube
  apply nativeLandingRoom_joins_wideGrid T enlargement fine coarse reflected cut hLabel
  · intro j hj
    simp [tube, scale, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  · cases reflected <;> simp [tube, nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab]

def nativeWideLead_coreCover (R : HalfOpenLatticeBox 3) (T M width : ℕ) (coarse : Site 3) (reflected : Bool)
    (hWidth : width ≤ T) (hM : M ∣ T)
    (hLength : (T : ℤ) ≤ (nativeWideLeadEnds R T coarse reflected).2 -
      (nativeWideLeadEnds R T coarse reflected).1) :
    CohortCoreCover M width (nativeWideLeadTube R T coarse reflected true).finsetCells :=
  (nativeWideLead_shell R T coarse reflected hLength).coreCohortCover (Int.ofNat_le.mpr hWidth)
    (fun j hj => by
      simp only [nativeWideLeadTube, if_true, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore]
      have h : coarse j * gridPitch T + 2 * (T : ℤ) - (coarse j * gridPitch T + (T : ℤ)) = T := by omega
      rw [h]
      exact Int.natCast_dvd_natCast.mpr hM)

/-- The late room and its lead are chosen on the original regular
mesh, with bounded outward reach. Its two prescribed transverse
labels remain unchanged and the outward coordinate avoids the finite
forbidden list. -/
theorem exists_nativeWideLeadRoom_in_ambient (B R : HalfOpenLatticeBox 3) (T m : ℕ)
    (old : Site 3) (reflected : Bool) (used : Finset ℤ) (hT : 0 < T) (hR : R.IsNestedIn B)
    (hTang : ∀ j ≠ (2 : Fin 3), B.lower j ≤ (placedGridRoom T old).lower j ∧
      (placedGridRoom T old).upper j ≤ B.upper j)
    (hDepth : let cap := ((m + (used.card + 1) * (4 * T) + 3 * T : ℕ) : ℤ)
      if reflected then cap ≤ R.lower 2 - B.lower 2 else cap ≤ B.upper 2 - R.upper 2) :
    ∃ coarse : Site 3, coarse 2 ∉ used ∧ (∀ j ≠ (2 : Fin 3), coarse j = old j) ∧
      (placedGridRoom T coarse).IsNestedIn B ∧
      (nativeWideLeadTube R T coarse reflected false).IsNestedIn B ∧
      (m : ℤ) ≤ (nativeWideLeadEnds R T coarse reflected).2 - (nativeWideLeadEnds R T coarse reflected).1 := by
  let plane := if reflected then R.lower 2 else R.upper 2
  obtain ⟨n, z, hMin, hMax, hFree, hPhase⟩ := exists_gridAlignedOrientedInterval_avoiding plane reflected T m hT used
  let coarse := Function.update old 2 z
  have hc (j : Fin 3) (hj : j ≠ 2) : coarse j = old j := Function.update_of_ne hj _ _
  have hZ : coarse 2 = z := Function.update_self _ _ _
  have hb := hR 2
  have hT' := Int.natCast_nonneg T
  have hMin' := Int.ofNat_le.mpr hMin
  have hMax' : (n : ℤ) < (m : ℤ) + ((used.card : ℤ) + 1) * (4 * (T : ℤ)) := by
    exact_mod_cast hMax
  refine ⟨coarse, by simpa only [hZ], hc, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = 2
    · subst j
      cases hs : reflected <;>
        simp [hs, plane, placedGridRoom, hZ, ← hPhase] at hDepth ⊢ <;>
        omega
    · obtain ⟨hl, hu⟩ := hTang j hj
      refine ⟨?_, ?_, ?_⟩
      · simpa only [placedGridRoom, hc j hj] using hl
      · simp only [placedGridRoom]
        omega
      · simpa only [placedGridRoom, hc j hj] using hu
  · intro j
    by_cases hj : j = 2
    · subst j
      cases hs : reflected <;>
        simp [hs, plane, nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab,
          placedGridRoom, hZ, ← hPhase] at hDepth ⊢ <;>
        omega
    · obtain ⟨hl, hu⟩ := hTang j hj
      refine ⟨?_, ?_, ?_⟩
      · simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
          placedGridRoom, hc j hj] using hl
      · simp [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridRoom]
      · simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
          placedGridRoom, hc j hj] using hu
  · cases hs : reflected <;>
      simp [hs, plane, nativeWideLeadEnds, placedGridRoom, hZ, ← hPhase] <;> omega

end ContinuousRectangleTilings
