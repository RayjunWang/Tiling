import Theorems.RectangleTilingsFreeAxisMarkedExteriorGrid
import Theorems.RectangleTilingsPrismConnectivity
import Theorems.RectangleTilingsNativeRegularEndpoints
import Theorems.RectangleTilingsPrivateEndpointGrid

/-! A cap annulus around one unchanged native escape has bounded complexity.
Its depth and emitting aperture do not depend on the number of native rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes

def nativeCapObstacle (start : ℤ) (height mesh : ℕ)
    (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (k : TerminalEscapePartition.Index) : HalfOpenLatticeBox 3 :=
  tailPrismBox start height (TerminalEscapePartition.primitive mesh T q y k)

def nativeCapAnnulus (start : ℤ) (height mesh : ℕ)
    (T E : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : Finset (Site 3) :=
  tailPrismCells start height (exterior mesh T E q y)

theorem nativeCapAnnulus_exact (start : ℤ) (height mesh : ℕ)
    (T E : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, T.lower j ≤ T.upper j)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (mesh : ℤ) ≤ T.lower 0) :
    cohortCommonExterior (tailPrismBox start height E) Finset.univ
      (nativeCapObstacle start height mesh T q y) = nativeCapAnnulus start height mesh T E q y := by
  classical
  have hCover := TerminalEscapePartition.primitive_cover mesh T q y hT hX
  ext u
  simp only [cohortCommonExterior, Finset.mem_sdiff, Finset.mem_biUnion,
    Finset.mem_univ, true_and, nativeCapObstacle, ← tailPrismCells_box,
    mem_tailPrismCells, nativeCapAnnulus, exterior]
  have hc : (∃ k, (fun j => u j.succ) ∈
      (TerminalEscapePartition.primitive mesh T q y k).finsetCells) ↔
      (fun j => u j.succ) ∈ cells mesh T q y := by
    rw [← hCover]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hl, hu, hE⟩, hNot⟩
    refine ⟨hl, hu, hE, ?_⟩
    intro hout
    obtain ⟨k, hk⟩ := hc.mpr hout
    exact hNot ⟨k, hl, hu, hk⟩
  · rintro ⟨hl, hu, hE, hOut⟩
    refine ⟨⟨hl, hu, hE⟩, ?_⟩
    rintro ⟨k, _, _, hk⟩
    exact hOut (hc.mp ⟨k, hk⟩)

theorem nativeCapAnnulus_connected (start : ℤ) (height mesh : ℕ)
    (hHeight : 0 < height) (hMesh : 0 < mesh)
    (T E : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ)
    (hT : T.IsNestedIn E) (hFat : ∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j)
    (hQInside : ∀ j, E.lower j < q j ∧ q j + (mesh : ℤ) < E.upper j)
    (hyInside : E.lower 1 ≤ y ∧ y + (mesh : ℤ) ≤ E.upper 1)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R)
    (hRoom : ∀ j, T.upper j - T.lower j + 2 * (D + R) < E.upper j - E.lower j) :
    RegionPathConnected WireGridAdjacent (nativeCapAnnulus start height mesh T E q y : Set (Site 3)) := by
  intro u v hu hv
  have hPath := prism_unit_connected start height hHeight (exterior mesh T E q y)
    (fun p hp r hr => exterior_unit_connected_of_local_bound mesh hMesh T E q y D R hT hFat
      hQInside hyInside hD hR hQ hy hRoom p r hp hr) u v hu hv
  apply Relation.ReflTransGen.mono ?_ hPath
  rintro x z ⟨hx, hz, j, hStep, hOther⟩
  exact ⟨hx, hz, j, hStep.imp Eq.symm Eq.symm, hOther⟩

theorem RegularCutAt.gap {d C : ℕ} {B : HalfOpenLatticeBox d} {j : Fin d} {x y : ℤ}
    (hC : 0 < C) (hx : RegularCutAt B C j x) (hy : RegularCutAt B C j y)
    (hxy : x < y) : (C : ℤ) ≤ y - x := by
  obtain ⟨l, hl, rfl⟩ := hx
  obtain ⟨r, hr, rfl⟩ := hy
  exact regularIntervalCut_gap_of_lt _ _ _ _ _ hC hl hr hxy

theorem nativeCapLevels_normal (start : ℤ) (height mesh : ℕ)
    (T E : HalfOpenLatticeBox 2) (q : Site 2) (y x : ℤ) :
    x ∈ bentTrackChartLevels (tailPrismBox start height E)
      (nativeCapObstacle start height mesh T q y) 0 ↔ x = start ∨ x = start + height := by
  classical
  simp [bentTrackChartLevels, nativeCapObstacle, tailPrismBox]

theorem nativeCapLevels_lateral {start : ℤ} {height mesh : ℕ}
    {T E B : HalfOpenLatticeBox 2} {q : Site 2} {y x : ℤ} (j : Fin 2)
    (hE : HasRegularEndpoints B mesh E)
    (hT : HasRegularEndpoints B mesh T)
    (hQ : ∀ j, RegularCutAt B mesh j (q j) ∧ RegularCutAt B mesh j (q j + (mesh : ℤ)))
    (hY : RegularCutAt B mesh 1 y ∧ RegularCutAt B mesh 1 (y + (mesh : ℤ)))
    (hx : x ∈ bentTrackChartLevels (tailPrismBox start height E)
      (nativeCapObstacle start height mesh T q y) j.succ) :
    RegularCutAt B mesh j x := by
  classical
  simp only [bentTrackChartLevels, nativeCapObstacle, tailPrismBox, Fin.cons_succ,
    Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hx
  rcases hx with hx | hx | ⟨k, hx | hx⟩
  · obtain ⟨l, hl, _, _, hL, _⟩ := hE j
    exact hx ▸ ⟨l, hl, hL⟩
  · obtain ⟨_, _, r, hr, _, hU⟩ := hE j
    exact hx ▸ ⟨r, hr, hU⟩
  · obtain ⟨l, hl, _, _, hL, _⟩ := TerminalEscapePartition.primitive_regularEndpoints hT hQ hY k j
    exact hx ▸ ⟨l, hl, hL⟩
  · obtain ⟨_, _, r, hr, _, hU⟩ := TerminalEscapePartition.primitive_regularEndpoints hT hQ hY k j
    exact hx ▸ ⟨r, hr, hU⟩

theorem TerminalEscapePartition.primitive_endpoints_below_hull (mesh : ℕ)
    (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, T.lower j ≤ T.upper j)
    (k : TerminalEscapePartition.Index) (j : Fin 2) :
    (TerminalEscapePartition.primitive mesh T q y k).lower j ≤ (hull mesh T q y).upper j ∧
      (TerminalEscapePartition.primitive mesh T q y k).upper j ≤ (hull mesh T q y).upper j := by
  have h0 := hT 0
  have h1 := hT 1
  cases k with
  | inl k =>
    fin_cases k <;> fin_cases j <;>
      dsimp [TerminalEscapePartition.primitive, TerminalEscapePartition.sourcePart,
        TerminalEscapePartition.verticalPart, TerminalEscapePartition.rectangle, hull] <;> omega
  | inr k =>
    cases k with
    | inl k =>
      fin_cases k <;> fin_cases j <;>
        dsimp [TerminalEscapePartition.primitive, TerminalEscapePartition.targetPart,
          TerminalEscapePartition.verticalPart, TerminalEscapePartition.rectangle, hull] <;> omega
    | inr k =>
      fin_cases j <;>
        dsimp [TerminalEscapePartition.primitive, TerminalEscapePartition.corridor,
          TerminalEscapePartition.rectangle, hull] <;> split_ifs <;>
        dsimp [TerminalEscapePartition.rectangle] <;> omega

/-- The number of cap-annulus cells is fixed at the seven local native
primitives. The lateral enclosure and the marked corner may be arbitrarily
large, while the normal depth is only bounded below by `normalRoom` and `fat`. -/
theorem exists_nativeCapAnnulusChart (start : ℤ) (height mesh fat normalRoom sideRoom : ℕ)
    (T E B : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ) (reflected : Bool)
    (hMesh : 0 < mesh) (hFat : 0 < fat) (hSide : 0 < sideRoom)
    (hFM : fat ≤ mesh) (hFH : fat ≤ height) (hNH : normalRoom ≤ height)
    (hT : T.IsNestedIn E) (hTFat : ∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (mesh : ℤ) ≤ T.lower 0)
    (hQInside : ∀ j, E.lower j < q j ∧ q j + (mesh : ℤ) < E.upper j)
    (hyInside : E.lower 1 ≤ y ∧ y + (mesh : ℤ) ≤ E.upper 1)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R)
    (hRoom : ∀ j, T.upper j - T.lower j + 2 * (D + R) < E.upper j - E.lower j)
    (hEGrid : HasRegularEndpoints B mesh E) (hTGrid : HasRegularEndpoints B mesh T)
    (hQGrid : ∀ j, RegularCutAt B mesh j (q j) ∧ RegularCutAt B mesh j (q j + (mesh : ℤ)))
    (hYGrid : RegularCutAt B mesh 1 y ∧ RegularCutAt B mesh 1 (y + (mesh : ℤ)))
    (hEWidth : ∀ j, (sideRoom : ℤ) ≤ E.upper j - E.lower j)
    (hCorner : ∀ j, (hull mesh T q y).upper j + (sideRoom : ℤ) ≤ E.upper j) :
    ∃ C : ExteriorFatChart fat (nativeCapAnnulus start height mesh T E q y),
      C.count ≤ ((2 + 2 * 7) * (2 + 2 * 7)) ^ 3 ∧
      (∀ v, (C.cell v).IsGridCell
        (bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y))) ∧
      ∃ v : Fin C.count, (C.cell v).IsNestedIn (tailPrismBox start height E) ∧
        (if reflected then (C.cell v).lower 0 = start else (C.cell v).upper 0 = start + height) ∧
        (normalRoom : ℤ) ≤ (C.cell v).upper 0 - (C.cell v).lower 0 ∧
        (∀ j : Fin 2, (C.cell v).upper j.succ = E.upper j ∧
          (sideRoom : ℤ) ≤ (C.cell v).upper j.succ - (C.cell v).lower j.succ) := by
  classical
  let A := tailPrismBox start height E
  let O := nativeCapObstacle start height mesh T q y
  let s : Fin 3 → Bool := Fin.cons reflected (fun _ => false)
  let room : Fin 3 → ℕ := Fin.cons normalRoom (fun _ => sideRoom)
  have hHeight : 0 < height := hFat.trans_le hFH
  have hOrdered (j : Fin 2) := (hT j).2.1
  have hExact := nativeCapAnnulus_exact start height mesh T E q y hOrdered hX
  have hBound (k : TerminalEscapePartition.Index) (j : Fin 2) :=
    TerminalEscapePartition.primitive_endpoints_below_hull mesh T q y hOrdered k j
  have hGap : ∀ j x z, x ∈ bentTrackChartLevels A O j → z ∈ bentTrackChartLevels A O j →
      x < z → (fat : ℤ) ≤ z - x := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · intro x z hx hz hxz
      have hx' := (nativeCapLevels_normal start height mesh T E q y x).mp hx
      have hz' := (nativeCapLevels_normal start height mesh T E q y z).mp hz
      rcases hx' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
        have hh : (fat : ℤ) ≤ height := Int.ofNat_le.mpr hFH <;> omega
    · intro x z hx hz hxz
      exact (Int.ofNat_le.mpr hFM).trans
        (RegularCutAt.gap hMesh (nativeCapLevels_lateral k hEGrid hTGrid hQGrid hYGrid hx)
          (nativeCapLevels_lateral k hEGrid hTGrid hQGrid hYGrid hz) hxz)
  have hMarked : ∀ j x, x ∈ bentTrackChartLevels A O j →
      if s j then A.lower j < x → (room j : ℤ) ≤ x - A.lower j
      else x < A.upper j → (room j : ℤ) ≤ A.upper j - x := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · intro x hx
      have hx' := (nativeCapLevels_normal start height mesh T E q y x).mp hx
      have hh : (normalRoom : ℤ) ≤ height := Int.ofNat_le.mpr hNH
      cases reflected <;> simp only [s, room, A, tailPrismBox, Fin.cons_zero, if_true, if_false]
      all_goals rcases hx' with rfl | rfl <;> intro h <;> omega
    · intro x hx
      change x < E.upper k → (sideRoom : ℤ) ≤ E.upper k - x
      intro hxUpper
      simp only [A, O, bentTrackChartLevels, nativeCapObstacle, tailPrismBox, Fin.cons_succ,
        Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | ⟨t, rfl | rfl⟩
      · exact hEWidth k
      · omega
      · have hb := (hBound t k).1; have hc := hCorner k; omega
      · have hb := (hBound t k).2; have hc := hCorner k; omega
  have hBefore (k : TerminalEscapePartition.Index) :
      if s 1 then A.lower 1 < (O k).lower 1 else (O k).upper 1 < A.upper 1 := by
    change (TerminalEscapePartition.primitive mesh T q y k).upper 0 < E.upper 0
    have hb := (hBound k 0).2
    have hc := hCorner 0
    have hs : (0 : ℤ) < sideRoom := Int.natCast_pos.mpr hSide
    omega
  have hPos (j : Fin 3) : A.lower j < A.upper j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · change start < start + (height : ℤ)
      have hh := Int.natCast_pos.mpr hHeight
      omega
    · change E.lower k < E.upper k
      have hs := Int.natCast_pos.mpr hSide
      have hw := hEWidth k
      omega
  have hConn : RegionPathConnected WireGridAdjacent
      (cohortCommonExterior A Finset.univ O : Set (Site 3)) := by
    rw [hExact]
    exact nativeCapAnnulus_connected start height mesh hHeight hMesh T E q y D R hT hTFat
      hQInside hyInside hD hR hQ hy hRoom
  obtain ⟨C, hCount, hGrid, v, hNest, hFaces, hWidths⟩ :=
    exists_wideMarkedExteriorGrid_free_axis A O s 1 fat room hFat 7
      (by simp [TerminalEscapePartition.Index]) hGap hMarked hBefore hPos hConn
  rw [← hExact]
  refine ⟨C, hCount, hGrid, v, hNest, ?_, ?_, ?_⟩
  · simpa only [s, A, tailPrismBox, Fin.cons_zero] using hFaces 0
  · exact hWidths 0
  · intro j
    exact ⟨by simpa only [s, A, tailPrismBox, Fin.cons_succ, Bool.false_eq_true, if_false] using hFaces j.succ,
      hWidths j.succ⟩

end ContinuousRectangleTilings
