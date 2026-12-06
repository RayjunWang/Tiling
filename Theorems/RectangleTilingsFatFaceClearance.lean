import Theorems.RectangleTilingsFaceFragmentBoxes
import Theorems.RectangleTilingsPuncturedBackground

/-! Positive clearances between literal face windows and their carrier boxes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint {d : ℕ}
    {A B : HalfOpenLatticeBox d} (hA : ∀ i, A.lower i < A.upper i)
    (hB : ∀ i, B.lower i < B.upper i) (hD : Disjoint A.cells B.cells) :
    A.SeparatedBy B 0 := by
  by_contra h
  let u (i : Fin d) := max (A.lower i) (B.lower i)
  have hc (i : Fin d) : A.lower i < B.upper i ∧ B.lower i < A.upper i := by
    constructor
    · by_contra! hle
      exact h ⟨i, Or.inr (by simpa using hle)⟩
    · by_contra! hle
      exact h ⟨i, Or.inl (by simpa using hle)⟩
  have ha : u ∈ A.cells := fun i => ⟨le_max_left _ _, max_lt (hA i) (hc i).2⟩
  have hb : u ∈ B.cells := fun i => ⟨le_max_right _ _, max_lt (hc i).1 (hB i)⟩
  exact Set.disjoint_left.mp hD ha hb

theorem HalfOpenLatticeBox.endpoint_bounds_of_finset_subset {d : ℕ}
    {A B : HalfOpenLatticeBox d} (hA : ∀ j, A.lower j < A.upper j)
    (h : A.finsetCells ⊆ B.finsetCells) :
    ∀ j, B.lower j ≤ A.lower j ∧ A.upper j ≤ B.upper j := by
  intro j
  have hlo : A.lower ∈ A.finsetCells := (A.mem_finsetCells_iff _).mpr fun k => ⟨le_rfl, hA k⟩
  let u (k : Fin d) := A.upper k - 1
  have hu : u ∈ A.finsetCells := by
    apply (A.mem_finsetCells_iff _).mpr
    intro k
    have hw := hA k
    change A.lower k ≤ A.upper k - 1 ∧ A.upper k - 1 < A.upper k
    omega
  have hhi := ((B.mem_finsetCells_iff u).mp (h hu) j).2
  change A.upper j - 1 < B.upper j at hhi
  exact ⟨((B.mem_finsetCells_iff _).mp (h hlo) j).1, by omega⟩

namespace FatFaceFrame

variable {V : Type*} {cell : V → HalfOpenLatticeBox 3} {D : ℕ}

/-- Retain the same actual face and trim the tangential coordinates.
The smaller normal strip leaves the requested margin inside the outer one. -/
def trim (F : FatFaceFrame cell D) (d gap : ℕ) (hgap : d + gap ≤ D) : FatFaceFrame cell d where
  lowerCell := F.lowerCell
  upperCell := F.upperCell
  axis := F.axis
  level := F.level
  box :=
    ⟨fun k => if k = F.axis then F.level - (d : ℤ) else F.box.lower k + (gap : ℤ),
      fun k => if k = F.axis then F.level + (d : ℤ) else F.box.upper k - (gap : ℤ)⟩
  lowerFace := F.lowerFace
  upperFace := F.upperFace
  boxLower := if_pos rfl
  boxUpper := if_pos rfl
  lowerDepth := by
    simp
    have h := F.lowerDepth
    rw [F.boxLower] at h
    omega
  upperDepth := by
    simp
    have h := F.upperDepth
    rw [F.boxUpper] at h
    omega
  inset k hk := by
    simp only [if_neg hk]
    have h := F.inset k hk
    omega

theorem trim_clearance (F : FatFaceFrame cell D) (d gap : ℕ) (hg : d + gap ≤ D) (j : Fin 3) :
    F.box.lower j + (gap : ℤ) ≤ (F.trim d gap hg).box.lower j ∧
      (F.trim d gap hg).box.upper j + (gap : ℤ) ≤ F.box.upper j := by
  by_cases hj : j = F.axis
  · subst j
    have hl : (F.trim d gap hg).box.lower F.axis = F.level - (d : ℤ) :=
      (F.trim d gap hg).boxLower
    have hu : (F.trim d gap hg).box.upper F.axis = F.level + (d : ℤ) :=
      (F.trim d gap hg).boxUpper
    rw [hl, hu, F.boxLower, F.boxUpper]
    omega
  · simp only [trim, if_neg hj]
    omega

theorem trim_tangent_width (F : FatFaceFrame cell D) (d gap : ℕ) (hg : d + gap ≤ D)
    {j : Fin 3} (hj : j ≠ F.axis) :
    (F.trim d gap hg).box.upper j - (F.trim d gap hg).box.lower j =
      F.box.upper j - F.box.lower j - 2 * (gap : ℤ) := by
  simp only [trim, if_neg hj]
  ring

end FatFaceFrame

def OrientedFatFaceFrame.trim {V : Type*} {cell : V → HalfOpenLatticeBox 3} {D : ℕ} {u v : V}
    (W : OrientedFatFaceFrame cell D u v) (d gap : ℕ) (h : d + gap ≤ D) :
    OrientedFatFaceFrame cell d u v :=
  ⟨W.frame.trim d gap h, W.incident⟩

/-- Fat face requests may be placed with a genuine positive frame margin.
The lane count is chosen before the frame clearance or placement. -/
theorem TwoAxisCondition.exists_uniform_directedFacePackets_with_margin {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a)
    (haM : Nat.ModEq M a 1) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (Q : Finset (RectangleChargeRing P)) :
    ∃ K : ℕ, ∀ {V : Type} (cell : V → HalfOpenLatticeBox 3) {u v : V}
      (gap : ℕ) (W : OrientedFatFaceFrame cell (a * M + gap) u v)
      (q : RectangleChargeRing P), q ∈ Q →
      (∀ j, j ≠ W.frame.axis → 2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
        W.frame.box.upper j - W.frame.box.lower j) →
      ∃ T : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) q gap,
        ∀ k j, W.frame.box.lower j + (gap : ℤ) ≤ (T.boxes k).lower j ∧
          (T.boxes k).upper j + (gap : ℤ) ≤ W.frame.box.upper j := by
  obtain ⟨K, hK⟩ := hP.exists_uniform_directedFacePackets M a hMpos ha haM hM Q
  refine ⟨K, fun {V} cell {u v} gap W q hq hwide => ?_⟩
  let I := W.trim (a * M) gap le_rfl
  have hslots (j : Fin 3) (hj : j ≠ I.frame.axis) :
      ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ I.frame.box.upper j - I.frame.box.lower j := by
    change _ ≤ (W.frame.trim (a * M) gap le_rfl).box.upper j -
      (W.frame.trim (a * M) gap le_rfl).box.lower j
    rw [W.frame.trim_tangent_width (a * M) gap le_rfl hj]
    have hp := hwide j hj
    omega
  obtain ⟨T⟩ := hK cell I q hq gap hslots
  refine ⟨T, fun k j => ?_⟩
  have hsub : (T.boxes k).finsetCells ⊆ I.frame.box.finsetCells := fun _ hu =>
    T.inside (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hu⟩)
  have hpos (j : Fin 3) : (T.boxes k).lower j < (T.boxes k).upper j := by
    have h := (T.thickness k j).1
    omega
  have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hpos hsub j
  have hc := W.frame.trim_clearance (a * M) gap le_rfl j
  change _ ≤ I.frame.box.lower j ∧ I.frame.box.upper j + (gap : ℤ) ≤ _ at hc
  omega

/-- Two disjoint outer frames give twice the internal margin between
any enclosed carriers. -/
theorem separatedBy_of_disjoint_margin_boxes {d : ℕ} {A B F G : HalfOpenLatticeBox d}
    (g : ℕ) (hA : ∀ j, A.lower j < A.upper j) (hB : ∀ j, B.lower j < B.upper j)
    (hFA : ∀ j, F.lower j + (g : ℤ) ≤ A.lower j ∧ A.upper j + (g : ℤ) ≤ F.upper j)
    (hGB : ∀ j, G.lower j + (g : ℤ) ≤ B.lower j ∧ B.upper j + (g : ℤ) ≤ G.upper j)
    (hd : Disjoint F.cells G.cells) :
    A.SeparatedBy B (2 * (g : ℤ)) := by
  have hF (j : Fin d) : F.lower j < F.upper j := by have := hA j; have := hFA j; omega
  have hG (j : Fin d) : G.lower j < G.upper j := by have := hB j; have := hGB j; omega
  obtain ⟨i, hl | hr⟩ := HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint hF hG hd
  · exact ⟨i, Or.inl (by have := hFA i; have := hGB i; omega)⟩
  · exact ⟨i, Or.inr (by have := hFA i; have := hGB i; omega)⟩

end ContinuousRectangleTilings
