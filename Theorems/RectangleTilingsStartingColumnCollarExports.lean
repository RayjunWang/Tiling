import Theorems.RectangleTilingsStartingColumnCollarGeometry
import Theorems.RectangleTilingsCustomProtectedWindows

/-! Actual protected upper exports in the two free extensions of a starting column. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

private theorem exists_baseline_interval (M : ℕ+) (lo hi origin pad : ℤ)
    (hWidth : 2 * pad + (M : ℤ) ≤ hi - lo) :
    ∃ x : ℤ, lo + pad ≤ x ∧ x + pad < hi ∧ (M : ℤ) ∣ x - origin := by
  let m := roundUpMultiple (M : ℕ) (lo + pad - origin)
  obtain ⟨hd, hl, hu⟩ := roundUpMultiple_spec M.pos (lo + pad - origin)
  change (M : ℤ) ∣ m at hd
  change lo + pad - origin ≤ m at hl
  change m < lo + pad - origin + (M : ℤ) at hu
  refine ⟨origin + m, by omega, by omega, ?_⟩
  simpa only [add_sub_cancel_left] using hd

/-- The two prescribed collars export through the common upper
face, with no hypothetical normal-end inset. Only the chosen
free-x extension grows with clearance from the persistent F. -/
theorem exists_protectedFaceExports_four_with_x {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (floor : ℕ) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ width : ℕ, ∃ radius : ℤ, 0 < width ∧ floor ≤ width ∧ 0 < radius ∧
      ∀ (C : StartingColumnCollar) (B : HalfOpenLatticeBox 3) (clearance margin : ℤ)
        (movie : Fin 4) (start : ℤ) (height : ℕ),
      0 ≤ clearance → C.original.carrier.IsNestedIn B →
      (∀ k, margin ≤ (C.footprintWidth (normal k) : ℤ)) →
      (∀ k, margin ≤ (C.carrierWidth (normal k) : ℤ) - C.footprintWidth (normal k) - C.collarWidth k) →
      (∀ k, 0 < C.collarWidth k ∧ (M : ℕ) ∣ C.collarWidth k) →
      (∀ k, 2 * (clearance + radius + 1) + (M : ℤ) ≤ (C.extensionWidth k : ℤ)) →
      (∀ j ≠ (0 : Fin 3), 2 * (radius + 1) + (M : ℤ) ≤ (C.footprintWidth j : ℤ)) →
      2 * width + (M : ℕ) ≤ height →
      ∃ Q : Fin 2 → HalfOpenLatticeBox 4,
        (∀ k, let support := movie.succAbove (normal k)
          (Q k).lower support = (C.face k).lower (normal k) ∧
          (Q k).upper support = (C.face k).upper (normal k) ∧
          (Q k).upper movie = start + (height : ℤ) ∧
          (∀ j ≠ support, (width : ℤ) ≤ (Q k).upper j - (Q k).lower j ∧
            (Q k).upper j - (Q k).lower j < (width : ℤ) + M) ∧
          B.lower (normal k) + margin ≤ (Q k).lower support ∧
          (Q k).upper support + margin ≤ B.upper (normal k) ∧
          (projectedLatticeBox (Q k) movie).SeparatedBy C.original.footprint clearance ∧
          (Q k).finsetCells ⊆ extrudedRegion movie start height (C.face k).finsetCells ∧
          FiniteRegionTiling P (extrudedRegion movie start height (C.face k).finsetCells \ (Q k).finsetCells) ∧
          finiteRegionCharge P (Q k).finsetCells =
            finiteRegionCharge P (extrudedRegion movie start height (C.face k).finsetCells)) ∧
        (Pairwise fun k l => (projectedLatticeBox (Q k) movie).SeparatedBy (projectedLatticeBox (Q l) movie) guard) ∧
        (∀ k, if C.reflected 0 then
          (projectedLatticeBox (Q k) movie).upper 0 + clearance ≤ C.original.footprint.lower 0
          else C.original.footprint.upper 0 + clearance ≤ (projectedLatticeBox (Q k) movie).lower 0) := by
  obtain ⟨width, radius, hw, hFloor, hRadius, chooseExports⟩ :=
    hP.exists_protectedPrimitiveExports_at_baselines_four M hM floor guard hGuard
  refine ⟨width, radius, hw, hFloor, hRadius, ?_⟩
  intro C B clearance margin movie start height hClear hNest hNear hFar hPeriod hExtension hFootprint hTime
  let region (k : Fin 2) (j : Fin 3) := if j = 0 then C.extension k else C.face k
  let pad (j : Fin 3) := if j = 0 then clearance + radius + 1 else radius + 1
  have hBaseline (k : Fin 2) (j : Fin 3) : ∃ x : ℤ, j ≠ normal k →
      (region k j).lower j + pad j ≤ x ∧ x + pad j < (region k j).upper j ∧
      (M : ℤ) ∣ x - (C.face k).lower j := by
    by_cases hn : j = normal k
    · exact ⟨0, fun h => (h hn).elim⟩
    have hh : 2 * pad j + (M : ℤ) ≤ (region k j).upper j - (region k j).lower j := by
      by_cases hx : j = 0
      · subst j
        simp only [region, pad, if_true, C.extension_width_x]
        exact hExtension k
      · simp only [region, pad, if_neg hx, C.face_other_width k j hx hn]
        exact hFootprint j hx
    obtain ⟨x, hLow, hHigh, hCongr⟩ := exists_baseline_interval M ((region k j).lower j) ((region k j).upper j)
      ((C.face k).lower j) (pad j) hh
    exact ⟨x, fun _ => ⟨hLow, hHigh, hCongr⟩⟩
  choose x hX using hBaseline
  have hInside (k : Fin 2) (j : Fin 3) (hj : j ≠ normal k) :
      (C.face k).lower j + radius ≤ x k j ∧ x k j + radius < (C.face k).upper j ∧
      (M : ℤ) ∣ x k j - (C.face k).lower j := by
    obtain ⟨hl, hu, hd⟩ := hX k j hj
    by_cases hx : j = 0
    · subst j
      simp only [region, pad, if_true] at hl hu
      have hExt := C.extension_x_in_face k
      exact ⟨by omega, by omega, hd⟩
    · simp only [region, pad, if_neg hx] at hl hu
      exact ⟨by omega, by omega, hd⟩
  have hFaces : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint fun k => (C.face k).cells := by
    intro k _ l _ hne
    apply Set.disjoint_left.mpr
    intro u hu hv
    have h := C.upperPiece_disjoint (show (0 : Fin 5) ≠ 1 by decide)
    change Disjoint (C.face 0).finsetCells (C.face 1).finsetCells at h
    fin_cases k <;> fin_cases l <;> first
      | exact hne rfl
      | exact Finset.disjoint_left.mp h (((C.face 0).mem_finsetCells_iff u).mpr hu)
          (((C.face 1).mem_finsetCells_iff u).mpr hv)
      | exact Finset.disjoint_left.mp h (((C.face 0).mem_finsetCells_iff u).mpr hv)
          (((C.face 1).mem_finsetCells_iff u).mpr hu)
  obtain ⟨Q, hQ, hApart, _⟩ := chooseExports (Finset.univ : Finset (Fin 2)) C.face normal x movie
    (fun _ => start) (fun _ => height) hFaces (fun k _ => hInside k)
    (fun k _ => sub_pos.mp (by rw [C.face_normal_width]; exact Int.natCast_pos.mpr (hPeriod k).1))
    (fun k _ => by rw [C.face_normal_width]; exact Int.natCast_dvd_natCast.mpr (hPeriod k).2)
    (fun _ _ => hTime)

  have awayX (k : Fin 2) : if C.reflected 0 then
      (projectedLatticeBox (Q k) movie).upper 0 + clearance ≤ C.original.footprint.lower 0
      else C.original.footprint.upper 0 + clearance ≤ (projectedLatticeBox (Q k) movie).lower 0 := by
    obtain ⟨_, _, _, _, _, _, _, hBracket⟩ := hQ k (Finset.mem_univ k)
    have hX0 : (0 : Fin 3) ≠ normal k := by fin_cases k <;> decide
    obtain ⟨hLowX, hHighX, _⟩ := hX k 0 hX0
    simp only [region, pad, if_true] at hLowX hHighX
    obtain ⟨hLo, hHi⟩ := hBracket 0 hX0
    have hMeet := C.extension_x_meets_footprint k
    change if C.reflected 0 then
      (Q k).upper (movie.succAbove 0) + clearance ≤ C.original.footprint.lower 0
      else C.original.footprint.upper 0 + clearance ≤ (Q k).lower (movie.succAbove 0)
    cases h : C.reflected 0 <;>
      simp only [h, Bool.false_eq_true, if_false, if_true] at hMeet ⊢ <;> omega
  refine ⟨Q, ?_, (fun _ _ h => hApart (Finset.mem_univ _) (Finset.mem_univ _) h), awayX⟩
  intro k
  obtain ⟨hl, hu, hTop, hFat, hSub, hTile, hCharge, _⟩ := hQ k (Finset.mem_univ k)
  have hNormal := C.face_normal_margins B k margin hNest (hNear k) (hFar k)
  have hAway : (projectedLatticeBox (Q k) movie).SeparatedBy C.original.footprint clearance := by
    refine ⟨0, ?_⟩
    have h := awayX k
    cases hs : C.reflected 0
    · exact Or.inr (by simpa only [hs, Bool.false_eq_true, if_false] using h)
    · exact Or.inl (by simpa only [hs, if_true] using h)
  exact ⟨hl, hu, hTop, hFat, hl ▸ hNormal.1, hu ▸ hNormal.2, hAway, hSub, hTile, hCharge⟩

/-- The two projected streams retain guard separation and their physical clearances. -/
theorem exists_protectedFaceExports_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (floor : ℕ) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ width : ℕ, ∃ radius : ℤ, 0 < width ∧ floor ≤ width ∧ 0 < radius ∧
      ∀ (C : StartingColumnCollar) (B : HalfOpenLatticeBox 3) (clearance margin : ℤ)
        (movie : Fin 4) (start : ℤ) (height : ℕ),
      0 ≤ clearance → C.original.carrier.IsNestedIn B →
      (∀ k, margin ≤ (C.footprintWidth (normal k) : ℤ)) →
      (∀ k, margin ≤ (C.carrierWidth (normal k) : ℤ) - C.footprintWidth (normal k) - C.collarWidth k) →
      (∀ k, 0 < C.collarWidth k ∧ (M : ℕ) ∣ C.collarWidth k) →
      (∀ k, 2 * (clearance + radius + 1) + (M : ℤ) ≤ (C.extensionWidth k : ℤ)) →
      (∀ j ≠ (0 : Fin 3), 2 * (radius + 1) + (M : ℤ) ≤ (C.footprintWidth j : ℤ)) →
      2 * width + (M : ℕ) ≤ height →
      ∃ Q : Fin 2 → HalfOpenLatticeBox 4,
        (∀ k, let support := movie.succAbove (normal k)
          (Q k).lower support = (C.face k).lower (normal k) ∧
          (Q k).upper support = (C.face k).upper (normal k) ∧
          (Q k).upper movie = start + (height : ℤ) ∧
          (∀ j ≠ support, (width : ℤ) ≤ (Q k).upper j - (Q k).lower j ∧
            (Q k).upper j - (Q k).lower j < (width : ℤ) + M) ∧
          B.lower (normal k) + margin ≤ (Q k).lower support ∧
          (Q k).upper support + margin ≤ B.upper (normal k) ∧
          (projectedLatticeBox (Q k) movie).SeparatedBy C.original.footprint clearance ∧
          (Q k).finsetCells ⊆ extrudedRegion movie start height (C.face k).finsetCells ∧
          FiniteRegionTiling P (extrudedRegion movie start height (C.face k).finsetCells \ (Q k).finsetCells) ∧
          finiteRegionCharge P (Q k).finsetCells =
            finiteRegionCharge P (extrudedRegion movie start height (C.face k).finsetCells)) ∧
        Pairwise fun k l => (projectedLatticeBox (Q k) movie).SeparatedBy (projectedLatticeBox (Q l) movie) guard := by
  obtain ⟨width, radius, hW, hFloor, hRadius, place⟩ :=
    exists_protectedFaceExports_four_with_x hP M hM floor guard hGuard
  refine ⟨width, radius, hW, hFloor, hRadius, ?_⟩
  intro C B clearance margin movie start height hClear hNest hNear hFar hPeriod hExtension hFootprint hTime
  obtain ⟨Q, hQ, hApart, _⟩ :=
    place C B clearance margin movie start height hClear hNest hNear hFar hPeriod hExtension hFootprint hTime
  exact ⟨Q, hQ, hApart⟩

end ContinuousRectangleTilings.StartingColumnCollar
