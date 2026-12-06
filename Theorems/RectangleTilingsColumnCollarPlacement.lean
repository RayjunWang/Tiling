import Theorems.RectangleTilingsStationaryColumnCollar
import Theorems.RectangleTilingsFatFaceClearance

/-! Choose each stationary collar inside the actual ambient box. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.HalfOpenLatticeBox

theorem isNestedIn_of_nonempty_box_subset {d : ℕ} {B A : HalfOpenLatticeBox d}
    (hB : ∀ j, B.lower j < B.upper j) (hSub : B.finsetCells ⊆ A.finsetCells) :
    B.IsNestedIn A := by
  have hl : B.lower ∈ B.finsetCells := (B.mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hB j⟩)
  let last : Site d := fun j => B.upper j - 1
  have hu : last ∈ B.finsetCells := (B.mem_finsetCells_iff _).mpr (fun j => by
    have h := hB j
    change B.lower j ≤ B.upper j - 1 ∧ B.upper j - 1 < B.upper j
    omega)
  intro j
  have h := (A.mem_finsetCells_iff _).mp (hSub hu) j |>.2
  change B.upper j - 1 < A.upper j at h
  exact ⟨((A.mem_finsetCells_iff _).mp (hSub hl) j).1, (hB j).le, by omega⟩

end ContinuousRectangleTilings.HalfOpenLatticeBox

namespace ContinuousRectangleTilings.StationaryColumnCollar

def ambientColumnCollar (ambient physical : HalfOpenLatticeBox 3) (W : ℕ) : HalfOpenLatticeBox 3 :=
  ⟨fun j => if physical.lower j = ambient.lower j then physical.lower j else physical.lower j - (W : ℤ),
    fun j => if physical.upper j = ambient.upper j then physical.upper j else physical.upper j + (W : ℤ)⟩

/-- A collar grows by exactly `W` at every free endpoint and zero at each
actual contact. A bounded footprint with larger ambient widths has at least
one free side on each axis. -/
theorem ambientColumnCollar_spec (ambient physical : HalfOpenLatticeBox 3) (W : ℕ) (hW : 0 < W)
    (hP : physical.IsNestedIn ambient)
    (hFree : ∀ j, physical.upper j - physical.lower j < ambient.upper j - ambient.lower j)
    (hGap : ∀ j,
      (physical.lower j = ambient.lower j ∨ (W : ℤ) ≤ physical.lower j - ambient.lower j) ∧
      (physical.upper j = ambient.upper j ∨ (W : ℤ) ≤ ambient.upper j - physical.upper j)) :
    let E := ambientColumnCollar ambient physical W
    physical.IsNestedIn E ∧ E.IsNestedIn ambient ∧
    (∀ j, 0 ≤ physical.lower j - E.lower j ∧ physical.lower j - E.lower j ≤ (W : ℤ) ∧
      0 ≤ E.upper j - physical.upper j ∧ E.upper j - physical.upper j ≤ (W : ℤ)) ∧
    (∀ j b, let w := annularGridInterval E physical j (some b)
      w.2 - w.1 = 0 ∨ w.2 - w.1 = (W : ℤ)) ∧
    (∀ j, ∃ b : Bool, (j, b) ∈ availableFaces E physical) := by
  intro E
  have hEnds (j : Fin 3) :
      (E.lower j = physical.lower j ∧ physical.lower j = ambient.lower j ∨
        E.lower j = physical.lower j - (W : ℤ) ∧ physical.lower j ≠ ambient.lower j) ∧
      (E.upper j = physical.upper j ∧ physical.upper j = ambient.upper j ∨
        E.upper j = physical.upper j + (W : ℤ) ∧ physical.upper j ≠ ambient.upper j) := by
    constructor
    · by_cases h : physical.lower j = ambient.lower j
      · exact Or.inl ⟨by simp [E, ambientColumnCollar, h], h⟩
      · exact Or.inr ⟨by simp [E, ambientColumnCollar, h], h⟩
    · by_cases h : physical.upper j = ambient.upper j
      · exact Or.inl ⟨by simp [E, ambientColumnCollar, h], h⟩
      · exact Or.inr ⟨by simp [E, ambientColumnCollar, h], h⟩
  have hGrow (j : Fin 3) : 0 ≤ physical.lower j - E.lower j ∧ physical.lower j - E.lower j ≤ (W : ℤ) ∧
      0 ≤ E.upper j - physical.upper j ∧ E.upper j - physical.upper j ≤ (W : ℤ) := by
    obtain ⟨hl, hu⟩ := hEnds j
    rcases hl with ⟨hl, _⟩ | ⟨hl, _⟩ <;> rcases hu with ⟨hu, _⟩ | ⟨hu, _⟩ <;> omega
  refine ⟨?_, ?_, hGrow, ?_, ?_⟩
  · intro j
    obtain ⟨hl, _, hu, _⟩ := hGrow j
    exact ⟨by omega, (hP j).2.1, by omega⟩
  · intro j
    obtain ⟨hl, hu⟩ := hEnds j
    have hp := hP j
    have hg := hGap j
    have hr := hGrow j
    constructor
    · rcases hl with ⟨he, hc⟩ | ⟨he, hn⟩
      · omega
      · have hh := hg.1.resolve_left hn
        omega
    · constructor
      · omega
      · rcases hu with ⟨he, hc⟩ | ⟨he, hn⟩
        · omega
        · have hh := hg.2.resolve_left hn
          omega
  · intro j b
    cases b
    · rcases (hEnds j).1 with ⟨hl, _⟩ | ⟨hl, _⟩ <;> simp [annularGridInterval, hl]
    · rcases (hEnds j).2 with ⟨hu, _⟩ | ⟨hu, _⟩ <;> simp [annularGridInterval, hu]
  · intro j
    have hW' : (0 : ℤ) < W := by exact_mod_cast hW
    rcases (hEnds j).1 with ⟨hl, hc⟩ | ⟨hl, _⟩
    · rcases (hEnds j).2 with ⟨hu, hc'⟩ | ⟨hu, _⟩
      · have h := hFree j; omega
      · refine ⟨true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        change physical.upper j < E.upper j
        omega
    · refine ⟨false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      change E.lower j < physical.lower j
      omega

/-- The enclosure outside a stationary column reserves the full requested
physical clearance in at least one coordinate, including contacts. -/
theorem outsideColumnCollar_far {ambient physical : HalfOpenLatticeBox 3} {W : ℕ}
    {u : Site 3}
    (hu : u ∈ ambient.finsetCells) (hOut : u ∉ (ambientColumnCollar ambient physical W).finsetCells) :
    ∃ j, u j < physical.lower j - (W : ℤ) ∨ physical.upper j + (W : ℤ) ≤ u j := by
  classical
  have hs := (ambientColumnCollar ambient physical W).mem_finsetCells_iff u
  by_contra! hNear
  apply hOut
  apply hs.mpr
  intro j
  have hj := (ambient.mem_finsetCells_iff u).mp hu j
  obtain ⟨hl, hh⟩ := hNear j
  by_cases hL : physical.lower j = ambient.lower j <;> by_cases hU : physical.upper j = ambient.upper j
  all_goals simp only [ambientColumnCollar, hL, hU, if_true, if_false]
  all_goals omega

/-- A literal box contained in the ambient complement of a collar is
separated from the physical footprint by the full collar width. -/
theorem outsideColumnCollar_box_separated {ambient physical candidate : HalfOpenLatticeBox 3} {W : ℕ}
    (hCandidate : candidate.IsNestedIn ambient)
    (hC : ∀ j, candidate.lower j < candidate.upper j) (hP : ∀ j, physical.lower j < physical.upper j)
    (hSep : Disjoint candidate.cells (ambientColumnCollar ambient physical W).cells) :
    candidate.SeparatedBy physical (W : ℤ) := by
  let E := ambientColumnCollar ambient physical W
  have hE (j : Fin 3) : E.lower j < E.upper j := by
    have hp := hP j
    by_cases hlo : physical.lower j = ambient.lower j <;> by_cases hup : physical.upper j = ambient.upper j
    all_goals simp only [E, ambientColumnCollar, hlo, hup, if_true, if_false]
    all_goals omega
  obtain ⟨j, hj⟩ := HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint hC hE hSep
  refine ⟨j, ?_⟩
  have hp := hCandidate j
  have hc := hC j
  rcases hj with hj | hj
  · left
    by_cases he : physical.lower j = ambient.lower j
    · have h := show E.lower j = ambient.lower j by simp [E, ambientColumnCollar, he]
      omega
    · have h := show E.lower j = physical.lower j - (W : ℤ) by simp [E, ambientColumnCollar, he]
      omega
  · right
    by_cases he : physical.upper j = ambient.upper j
    · have h := show E.upper j = ambient.upper j by simp [E, ambientColumnCollar, he]
      omega
    · have h := show E.upper j = physical.upper j + (W : ℤ) by simp [E, ambientColumnCollar, he]
      omega

end ContinuousRectangleTilings.StationaryColumnCollar
