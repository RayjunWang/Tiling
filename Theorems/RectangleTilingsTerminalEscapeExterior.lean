import Theorems.RectangleTilingsLatticeShellConnectivity

/-! Literal exterior rays for the boundary-attached three-box escape. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes

def exterior (a : ℕ) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : Finset (Site 2) :=
  B.finsetCells \ cells a T q y

def lineBox {d : ℕ} (p q : Site d) : HalfOpenLatticeBox d :=
  ⟨fun j => min (p j) (q j), fun j => max (p j) (q j) + 1⟩

def hull (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : HalfOpenLatticeBox 2 :=
  ⟨![min (T.lower 0) (q 0), min (min (T.lower 1) (q 1)) y],
   ![max (T.upper 0) (q 0 + a), max (max (T.upper 1) (q 1 + a)) (y + a)]⟩

theorem hull_contains (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) :
    cells a T q y ⊆ (hull a T q y).finsetCells := by
  intro u hu
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
  have hh := ((piece a T q y k).mem_finsetCells_iff u).mp hk
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases k <;> fin_cases j
  · exact ⟨(min_le_left _ _).trans (hh 0).1, (hh 0).2.trans_le (le_max_left _ _)⟩
  · have h0 := (hh 1).1
    have h1 := (hh 1).2
    change min (T.lower 1) y ≤ u 1 at h0
    change u 1 < max (T.upper 1) (y + a) at h1
    change min (min (T.lower 1) (q 1)) y ≤ u 1 ∧ u 1 < max (max (T.upper 1) (q 1 + a)) (y + a)
    constructor
    · exact (min_le_min (min_le_left _ _) le_rfl).trans h0
    · exact h1.trans_le (max_le_max (le_max_left _ _) le_rfl)
  · exact hh 0
  · have hl := min_le_right (min (T.lower 1) (q 1)) y
    have hu := le_max_right (max (T.upper 1) (q 1 + a)) (y + a)
    have h0 := (hh 1).1
    have h1 := (hh 1).2
    change y ≤ u 1 at h0
    change u 1 < y + a at h1
    exact ⟨hl.trans h0, h1.trans_le hu⟩
  · exact ⟨(min_le_right _ _).trans (hh 0).1, (hh 0).2.trans_le (le_max_right _ _)⟩
  · have h0 := (hh 1).1
    have h1 := (hh 1).2
    change min (q 1) y ≤ u 1 at h0
    change u 1 < max (q 1) y + a at h1
    rw [← max_add_add_right] at h1
    change min (min (T.lower 1) (q 1)) y ≤ u 1 ∧ u 1 < max (max (T.upper 1) (q 1 + a)) (y + a)
    exact ⟨(min_le_min (min_le_right _ _) le_rfl).trans h0,
      h1.trans_le (max_le_max (le_max_right _ _) le_rfl)⟩

theorem hull_nested (a : ℕ) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (ha : 0 < a) (hT : T.IsNestedIn B) (hQ : ∀ j, B.lower j ≤ q j ∧ q j + (a : ℤ) ≤ B.upper j)
    (hy : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1) : (hull a T q y).IsNestedIn B := by
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  intro j
  fin_cases j
  · change B.lower 0 ≤ min (T.lower 0) (q 0) ∧
      min (T.lower 0) (q 0) ≤ max (T.upper 0) (q 0 + a) ∧ max (T.upper 0) (q 0 + a) ≤ B.upper 0
    refine ⟨le_min (hT 0).1 (hQ 0).1, ?_, max_le (hT 0).2.2 (hQ 0).2⟩
    exact (min_le_left _ _).trans ((hT 0).2.1.trans (le_max_left _ _))
  · change B.lower 1 ≤ min (min (T.lower 1) (q 1)) y ∧
      min (min (T.lower 1) (q 1)) y ≤ max (max (T.upper 1) (q 1 + a)) (y + a) ∧
      max (max (T.upper 1) (q 1 + a)) (y + a) ≤ B.upper 1
    refine ⟨le_min (le_min (hT 1).1 (hQ 1).1) hy.1, ?_,
      max_le (max_le (hT 1).2.2 (hQ 1).2) hy.2⟩
    exact (min_le_left _ _).trans ((min_le_left _ _).trans
      ((hT 1).2.1.trans ((le_max_left _ _).trans (le_max_left _ _))))

theorem line_source_mem {d : ℕ} (p q : Site d) : p ∈ (lineBox p q).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  have hm := le_max_left (p j) (q j)
  exact ⟨min_le_left _ _, by change p j < max (p j) (q j) + 1; omega⟩

theorem line_target_mem {d : ℕ} (p q : Site d) : q ∈ (lineBox p q).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  have hm := le_max_right (p j) (q j)
  exact ⟨min_le_right _ _, by change q j < max (p j) (q j) + 1; omega⟩

theorem line_path {d : ℕ} (U : Finset (Site d)) (p q : Site d)
    (hSafe : (lineBox p q).finsetCells ⊆ U) :
    Relation.ReflTransGen (RegionUnitAdjacent U) p q := by
  apply Relation.ReflTransGen.mono ?_ ((lineBox p q).unit_connected
    (((lineBox p q).mem_finsetCells_iff p).mp (line_source_mem p q))
    (((lineBox p q).mem_finsetCells_iff q).mp (line_target_mem p q)))
  intro x z h
  exact ⟨hSafe (((lineBox p q).mem_finsetCells_iff x).mpr h.1),
    hSafe (((lineBox p q).mem_finsetCells_iff z).mpr h.2.1), h.2.2⟩

theorem lower_ray_free (a : ℕ) (T : HalfOpenLatticeBox 2) (q p z : Site 2) (y : ℤ)
    (hp : p ∉ cells a T q y) (hBand : p 1 < y + a)
    (hx : z 0 = p 0) (hy : z 1 ≤ p 1) : z ∉ cells a T q y := by
  intro hz
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hz
  have hzB := ((piece a T q y k).mem_finsetCells_iff z).mp hk
  have hb := common_band a T q y k
  apply hp
  refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · simpa only [hx] using hzB 0
  · exact ⟨(hzB 1).1.trans hy, hBand.trans_le hb.2⟩

theorem upper_ray_free (a : ℕ) (T : HalfOpenLatticeBox 2) (q p z : Site 2) (y : ℤ)
    (hp : p ∉ cells a T q y) (hBand : y ≤ p 1)
    (hx : z 0 = p 0) (hy : p 1 ≤ z 1) : z ∉ cells a T q y := by
  intro hz
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hz
  have hzB := ((piece a T q y k).mem_finsetCells_iff z).mp hk
  have hb := common_band a T q y k
  apply hp
  refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · simpa only [hx] using hzB 0
  · exact ⟨hb.1.trans hBand, hy.trans_lt (hzB 1).2⟩

theorem lower_boundary_path (a : ℕ) (T B : HalfOpenLatticeBox 2) (q p : Site 2) (y : ℤ)
    (hp : p ∈ exterior a T B q y) (hBand : p 1 < y + a) :
    Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) p ![p 0, B.lower 1] := by
  obtain ⟨hpB, hpFree⟩ := Finset.mem_sdiff.mp hp
  have hpB' := (B.mem_finsetCells_iff p).mp hpB
  apply line_path
  intro z hz
  have hz' := ((lineBox p ![p 0, B.lower 1]).mem_finsetCells_iff z).mp hz
  have hx := hz' 0
  have hy := hz' 1
  change min (p 0) (p 0) ≤ z 0 ∧ z 0 < max (p 0) (p 0) + 1 at hx
  change min (p 1) (B.lower 1) ≤ z 1 ∧ z 1 < max (p 1) (B.lower 1) + 1 at hy
  rw [min_self, max_self] at hx
  rw [min_eq_right (hpB' 1).1, max_eq_left (hpB' 1).1] at hy
  have hzx : z 0 = p 0 := by omega
  have hzy : z 1 ≤ p 1 := by omega
  refine Finset.mem_sdiff.mpr ⟨?_, lower_ray_free a T q p z y hpFree hBand hzx hzy⟩
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · change B.lower 0 ≤ z 0 ∧ z 0 < B.upper 0
    rw [hzx]
    exact hpB' 0
  · change B.lower 1 ≤ z 1 ∧ z 1 < B.upper 1
    exact ⟨hy.1, hzy.trans_lt (hpB' 1).2⟩

theorem upper_boundary_path (a : ℕ) (T B : HalfOpenLatticeBox 2) (q p : Site 2) (y : ℤ)
    (hp : p ∈ exterior a T B q y) (hBand : y ≤ p 1) :
    Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) p ![p 0, B.upper 1 - 1] := by
  obtain ⟨hpB, hpFree⟩ := Finset.mem_sdiff.mp hp
  have hpB' := (B.mem_finsetCells_iff p).mp hpB
  apply line_path
  intro z hz
  have hz' := ((lineBox p ![p 0, B.upper 1 - 1]).mem_finsetCells_iff z).mp hz
  have hx := hz' 0
  have hy := hz' 1
  change min (p 0) (p 0) ≤ z 0 ∧ z 0 < max (p 0) (p 0) + 1 at hx
  change min (p 1) (B.upper 1 - 1) ≤ z 1 ∧ z 1 < max (p 1) (B.upper 1 - 1) + 1 at hy
  rw [min_self, max_self] at hx
  have hpu : p 1 ≤ B.upper 1 - 1 := by have := (hpB' 1).2; omega
  rw [min_eq_left hpu, max_eq_right hpu] at hy
  have hzx : z 0 = p 0 := by omega
  refine Finset.mem_sdiff.mpr ⟨?_, upper_ray_free a T q p z y hpFree hBand hzx hy.1⟩
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · change B.lower 0 ≤ z 0 ∧ z 0 < B.upper 0
    rw [hzx]
    exact hpB' 0
  · change B.lower 1 ≤ z 1 ∧ z 1 < B.upper 1
    exact ⟨(hpB' 1).1.trans hy.1, by omega⟩

theorem bottom_row_mem (a : ℕ) (ha : 0 < a) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y x : ℤ)
    (hT : T.IsNestedIn B) (hFat : (a : ℤ) ≤ T.upper 1 - T.lower 1)
    (hq : B.lower 1 < q 1) (hy : B.lower 1 < y) :
    ![x, B.lower 1] ∈ cells a T q y ↔
      T.lower 1 = B.lower 1 ∧ T.lower 0 ≤ x ∧ x < T.upper 0 := by
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    have hx := ((piece a T q y k).mem_finsetCells_iff _).mp hk 0
    have hh := ((piece a T q y k).mem_finsetCells_iff _).mp hk 1
    fin_cases k
    · change T.lower 0 ≤ x ∧ x < T.upper 0 at hx
      change min (T.lower 1) y ≤ B.lower 1 ∧ _ at hh
      have hn := (hT 1).1
      have he : T.lower 1 = B.lower 1 := by
        rcases le_total (T.lower 1) y with h | h
        · rw [min_eq_left h] at hh
          omega
        · rw [min_eq_right h] at hh
          omega
      exact ⟨he, hx⟩
    · change y ≤ B.lower 1 ∧ _ at hh
      omega
    · change min (q 1) y ≤ B.lower 1 ∧ _ at hh
      rcases le_total (q 1) y with h | h
      · rw [min_eq_left h] at hh
        omega
      · rw [min_eq_right h] at hh
        omega
  · rintro ⟨he, hx⟩
    refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ?_⟩
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact hx
    · change min (T.lower 1) y ≤ B.lower 1 ∧ B.lower 1 < max (T.upper 1) (y + a)
      have hm := le_max_left (T.upper 1) (y + a)
      exact ⟨by rw [he, min_eq_left hy.le], by omega⟩

theorem top_row_mem (a : ℕ) (ha : 0 < a) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y x : ℤ)
    (hT : T.IsNestedIn B) (hFat : (a : ℤ) ≤ T.upper 1 - T.lower 1)
    (hq : q 1 + (a : ℤ) < B.upper 1) (hy : y + (a : ℤ) < B.upper 1) :
    ![x, B.upper 1 - 1] ∈ cells a T q y ↔
      T.upper 1 = B.upper 1 ∧ T.lower 0 ≤ x ∧ x < T.upper 0 := by
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    have hx := ((piece a T q y k).mem_finsetCells_iff _).mp hk 0
    have hh := ((piece a T q y k).mem_finsetCells_iff _).mp hk 1
    fin_cases k
    · change T.lower 0 ≤ x ∧ x < T.upper 0 at hx
      change _ ∧ B.upper 1 - 1 < max (T.upper 1) (y + a) at hh
      have hn := (hT 1).2.2
      have he : T.upper 1 = B.upper 1 := by
        rcases le_total (T.upper 1) (y + a) with h | h
        · rw [max_eq_right h] at hh
          omega
        · rw [max_eq_left h] at hh
          omega
      exact ⟨he, hx⟩
    · change _ ∧ B.upper 1 - 1 < y + a at hh
      omega
    · change _ ∧ B.upper 1 - 1 < max (q 1) y + a at hh
      rcases le_total (q 1) y with h | h
      · rw [max_eq_right h] at hh
        omega
      · rw [max_eq_left h] at hh
        omega
  · rintro ⟨he, hx⟩
    refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ?_⟩
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact hx
    · change min (T.lower 1) y ≤ B.upper 1 - 1 ∧ B.upper 1 - 1 < max (T.upper 1) (y + a)
      have hm := min_le_left (T.lower 1) y
      have hM := le_max_left (T.upper 1) (y + a)
      constructor <;> omega

theorem horizontal_row_path (a : ℕ) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y row x z : ℤ)
    (hRow : B.lower 1 ≤ row ∧ row < B.upper 1)
    (hx : B.lower 0 ≤ x ∧ x < B.upper 0) (hz : B.lower 0 ≤ z ∧ z < B.upper 0)
    (hSafe : ∀ w, min x z ≤ w → w ≤ max x z → ![w, row] ∉ cells a T q y) :
    Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) ![x, row] ![z, row] := by
  apply line_path
  intro u hu
  have hu' := ((lineBox ![x, row] ![z, row]).mem_finsetCells_iff u).mp hu
  have h0 := hu' 0
  have h1 := hu' 1
  change min x z ≤ u 0 ∧ u 0 < max x z + 1 at h0
  change min row row ≤ u 1 ∧ u 1 < max row row + 1 at h1
  rw [min_self, max_self] at h1
  have he : u = ![u 0, row] := by
    funext j
    fin_cases j
    · rfl
    · change u 1 = row
      omega
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · change B.lower 0 ≤ u 0 ∧ u 0 < B.upper 0
      have hl := le_min hx.1 hz.1
      have hh := max_lt hx.2 hz.2
      omega
    · change B.lower 1 ≤ u 1 ∧ u 1 < B.upper 1
      omega
  · rw [he]
    exact hSafe (u 0) h0.1 (by omega)

private theorem horizontal_row_exit (a : ℕ) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y row x : ℤ)
    (active : Prop) (hRow : B.lower 1 ≤ row ∧ row < B.upper 1)
    (hQ : B.lower 0 < q 0 ∧ q 0 + (a : ℤ) < B.upper 0)
    (hGap : B.lower 0 < (hull a T q y).lower 0 ∨ (hull a T q y).upper 0 < B.upper 0)
    (hShape : ∀ w, ![w, row] ∈ cells a T q y ↔ active ∧ T.lower 0 ≤ w ∧ w < T.upper 0)
    (hp : ![x, row] ∈ exterior a T B q y) :
    ∃ v ∈ B.finsetCells \ (hull a T q y).finsetCells,
      Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) ![x, row] v := by
  classical
  obtain ⟨hpB, hpFree⟩ := Finset.mem_sdiff.mp hp
  have hx := ((B.mem_finsetCells_iff _).mp hpB) 0
  change B.lower 0 ≤ x ∧ x < B.upper 0 at hx
  have finish (z : ℤ) (hz : B.lower 0 ≤ z ∧ z < B.upper 0)
      (hOutside : z < (hull a T q y).lower 0 ∨ (hull a T q y).upper 0 ≤ z)
      (hSafe : ∀ w, min x z ≤ w → w ≤ max x z → ![w, row] ∉ cells a T q y) :
      ∃ v ∈ B.finsetCells \ (hull a T q y).finsetCells,
        Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) ![x, row] v := by
    refine ⟨![z, row], Finset.mem_sdiff.mpr ⟨?_, ?_⟩,
      horizontal_row_path a T B q y row x z hRow hx hz hSafe⟩
    · rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      fin_cases j
      · exact hz
      · exact hRow
    · intro hv
      have hh := (((hull a T q y).mem_finsetCells_iff _).mp hv) 0
      change (hull a T q y).lower 0 ≤ z ∧ z < (hull a T q y).upper 0 at hh
      rcases hOutside with h | h <;> omega
  by_cases hA : active
  · have hNot : ¬(T.lower 0 ≤ x ∧ x < T.upper 0) := fun h => hpFree ((hShape x).mpr ⟨hA, h⟩)
    by_cases hL : x < T.lower 0
    · apply finish (B.lower 0) ⟨le_rfl, hx.1.trans_lt hx.2⟩
        (Or.inl (by change B.lower 0 < min (T.lower 0) (q 0); exact lt_min (by omega) hQ.1))
      intro w hwL hwU hw
      have hh := (hShape w).mp hw
      rw [max_eq_left hx.1] at hwU
      omega
    · have hR : T.upper 0 ≤ x := by omega
      apply finish (B.upper 0 - 1) ⟨by omega, by omega⟩
        (Or.inr (by change max (T.upper 0) (q 0 + a) ≤ B.upper 0 - 1; exact max_le (by omega) (by omega)))
      intro w hwL hwU hw
      have hh := (hShape w).mp hw
      rw [min_eq_left (by omega : x ≤ B.upper 0 - 1)] at hwL
      omega
  · have hSafe : ∀ w, ![w, row] ∉ cells a T q y := fun w hw => hA ((hShape w).mp hw).1
    rcases hGap with h | h
    · exact finish (B.lower 0) ⟨le_rfl, hx.1.trans_lt hx.2⟩ (Or.inl h) (fun w _ _ => hSafe w)
    · exact finish (B.upper 0 - 1) ⟨by omega, by omega⟩ (Or.inr (by omega)) (fun w _ _ => hSafe w)

theorem path_end_mem {d : ℕ} (U : Finset (Site d)) {p q : Site d} (hp : p ∈ U)
    (h : Relation.ReflTransGen (RegionUnitAdjacent U) p q) : q ∈ U := by
  cases h with
  | refl => exact hp
  | tail _ hEdge => exact hEdge.2.1

theorem bottom_row_exit (a : ℕ) (ha : 0 < a) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y x : ℤ)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, B.lower j < q j ∧ q j + (a : ℤ) < B.upper j)
    (hy : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1)
    (hGap : B.lower 0 < (hull a T q y).lower 0 ∨ (hull a T q y).upper 0 < B.upper 0)
    (hp : ![x, B.lower 1] ∈ exterior a T B q y) :
    ∃ v ∈ B.finsetCells \ (hull a T q y).finsetCells,
      Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) ![x, B.lower 1] v := by
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  by_cases he : y = B.lower 1
  · refine ⟨![x, B.lower 1], Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1, ?_⟩, .refl⟩
    intro hh
    have hx := (((hull a T q y).mem_finsetCells_iff _).mp hh) 0
    apply (Finset.mem_sdiff.mp hp).2
    refine Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, ?_⟩
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact hx
    · change y ≤ B.lower 1 ∧ B.lower 1 < y + a
      omega
  · have hY : B.lower 1 < y := by omega
    have hHeight : B.lower 1 < B.upper 1 := by have hn := hT 1; have hf := hFat 1; omega
    exact horizontal_row_exit a T B q y (B.lower 1) x (T.lower 1 = B.lower 1)
      ⟨le_rfl, hHeight⟩ (hQ 0) hGap
      (fun w => bottom_row_mem a ha T B q y w hT (hFat 1) (hQ 1).1 hY) hp

theorem top_row_exit (a : ℕ) (ha : 0 < a) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y x : ℤ)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, B.lower j < q j ∧ q j + (a : ℤ) < B.upper j)
    (hy : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1)
    (hGap : B.lower 0 < (hull a T q y).lower 0 ∨ (hull a T q y).upper 0 < B.upper 0)
    (hp : ![x, B.upper 1 - 1] ∈ exterior a T B q y) :
    ∃ v ∈ B.finsetCells \ (hull a T q y).finsetCells,
      Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) ![x, B.upper 1 - 1] v := by
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  by_cases he : y + (a : ℤ) = B.upper 1
  · refine ⟨![x, B.upper 1 - 1], Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1, ?_⟩, .refl⟩
    intro hh
    have hx := (((hull a T q y).mem_finsetCells_iff _).mp hh) 0
    apply (Finset.mem_sdiff.mp hp).2
    refine Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, ?_⟩
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact hx
    · change y ≤ B.upper 1 - 1 ∧ B.upper 1 - 1 < y + a
      omega
  · have hY : y + (a : ℤ) < B.upper 1 := by omega
    have hHeight : B.lower 1 < B.upper 1 := by have hn := hT 1; have hf := hFat 1; omega
    exact horizontal_row_exit a T B q y (B.upper 1 - 1) x (T.upper 1 = B.upper 1)
      ⟨by omega, by omega⟩ (hQ 0) hGap
      (fun w => top_row_mem a ha T B q y w hT (hFat 1) (hQ 1).2 hY) hp

theorem exterior_exit (a : ℕ) (ha : 0 < a) (T B : HalfOpenLatticeBox 2) (q p : Site 2) (y : ℤ)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, B.lower j < q j ∧ q j + (a : ℤ) < B.upper j)
    (hy : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1)
    (hGap : B.lower 0 < (hull a T q y).lower 0 ∨ (hull a T q y).upper 0 < B.upper 0)
    (hp : p ∈ exterior a T B q y) :
    ∃ v ∈ B.finsetCells \ (hull a T q y).finsetCells,
      Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) p v := by
  by_cases hLow : p 1 < y + a
  · have hPath := lower_boundary_path a T B q p y hp hLow
    obtain ⟨v, hv, hExit⟩ := bottom_row_exit a ha T B q y (p 0) hT hFat hQ hy hGap
      (path_end_mem _ hp hPath)
    exact ⟨v, hv, hPath.trans hExit⟩
  · have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
    have hPath := upper_boundary_path a T B q p y hp (by omega)
    obtain ⟨v, hv, hExit⟩ := top_row_exit a ha T B q y (p 0) hT hFat hQ hy hGap
      (path_end_mem _ hp hPath)
    exact ⟨v, hv, hPath.trans hExit⟩

/-- The complete exterior of one actual boundary-attached terminal escape
is lattice-connected. The source room may touch any outer faces; its
bounded hull must leave a gap in each transverse coordinate, and the
private column is strictly interior. No topological forest assertion is
assumed: paths are constructed by free rays, boundary rows and the shell. -/
theorem exterior_unit_connected (a : ℕ) (ha : 0 < a) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, B.lower j < q j ∧ q j + (a : ℤ) < B.upper j)
    (hy : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1)
    (hGap : ∀ j, B.lower j < (hull a T q y).lower j ∨ (hull a T q y).upper j < B.upper j)
    (p r : Site 2) (hp : p ∈ exterior a T B q y) (hr : r ∈ exterior a T B q y) :
    Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) p r := by
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  have hNested := hull_nested a T B q y ha hT (fun j => ⟨(hQ j).1.le, (hQ j).2.le⟩) hy
  have hInner : ∀ j, (hull a T q y).lower j < (hull a T q y).upper j := by
    have hTL : T.lower ∈ T.finsetCells := by
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      have hf := hFat j
      exact ⟨le_rfl, by omega⟩
    have hHL := hull_contains a T q y (source_mem a T y hTL |> piece_subset_cells a T q y 0)
    intro j
    have hh := (((hull a T q y).mem_finsetCells_iff _).mp hHL) j
    exact hh.1.trans_lt hh.2
  obtain ⟨v, hv, hPV⟩ := exterior_exit a ha T B q p y hT hFat hQ hy (hGap 0) hp
  obtain ⟨w, hw, hRW⟩ := exterior_exit a ha T B q r y hT hFat hQ hy (hGap 0) hr
  have hSide (j : Fin 2) : ∃ side : Bool,
      (annularGridInterval B (hull a T q y) j (some side)).1 <
        (annularGridInterval B (hull a T q y) j (some side)).2 := by
    rcases hGap j with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨s0, hs0⟩ := hSide 0
  obtain ⟨s1, hs1⟩ := hSide 1
  have hShell := shell_unit_connected B (hull a T q y) hNested hInner 0 1 (by decide) s0 s1 hs0 hs1 v w hv hw
  have hSub : B.finsetCells \ (hull a T q y).finsetCells ⊆ exterior a T B q y := by
    intro z hz
    obtain ⟨hzB, hzH⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨hzB, fun hc => hzH (hull_contains a T q y hc)⟩
  have hMid : Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) v w :=
    Relation.ReflTransGen.mono (fun _ _ h => ⟨hSub h.1, hSub h.2.1, h.2.2⟩) hShell
  exact (hPV.trans hMid).trans (Relation.ReflTransGen.symmetric (RegionUnitAdjacent.symm _) hRW)

theorem hull_local_bound (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R) :
    ∀ j, T.lower j - (D + R) ≤ (hull a T q y).lower j ∧
      (hull a T q y).upper j ≤ T.upper j + (D + R) := by
  have hq0 := abs_le.mp (hQ 0)
  have hq1 := abs_le.mp (hQ 1)
  have hy' := abs_le.mp hy
  have hf0 := hFat 0
  have hf1 := hFat 1
  intro j
  fin_cases j
  · change T.lower 0 - (D + R) ≤ min (T.lower 0) (q 0) ∧
      max (T.upper 0) (q 0 + a) ≤ T.upper 0 + (D + R)
    exact ⟨le_min (by omega) (by omega), max_le (by omega) (by omega)⟩
  · change T.lower 1 - (D + R) ≤ min (min (T.lower 1) (q 1)) y ∧
      max (max (T.upper 1) (q 1 + a)) (y + a) ≤ T.upper 1 + (D + R)
    exact ⟨le_min (le_min (by omega) (by omega)) (by omega),
      max_le (max_le (by omega) (by omega)) (by omega)⟩

/-- The boundary-contact stump theorem with only numerical workspace
widths in place of any assumed hull topology. -/
theorem exterior_unit_connected_of_local_bound (a : ℕ) (ha : 0 < a)
    (T B : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQInside : ∀ j, B.lower j < q j ∧ q j + (a : ℤ) < B.upper j)
    (hyInside : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R)
    (hRoom : ∀ j, T.upper j - T.lower j + 2 * (D + R) < B.upper j - B.lower j)
    (p r : Site 2) (hp : p ∈ exterior a T B q y) (hr : r ∈ exterior a T B q y) :
    Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) p r := by
  apply exterior_unit_connected a ha T B q y hT hFat hQInside hyInside ?_ p r hp hr
  intro j
  have hb := hull_local_bound a T q y D R hD hR hFat hQ hy j
  have hw := hRoom j
  by_contra! hn
  omega

end ContinuousRectangleTilings.TerminalEscapes
