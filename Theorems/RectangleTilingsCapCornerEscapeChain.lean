import Theorems.RectangleTilingsCapCornerEscapePlacement

/-! The corner escape is a literal four-cell chain. The narrow initial
column ends before the band, and the turn omits both its wall-strip overlap
and its final wide room. -/

set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

private theorem cons3_one (x : ℤ) (v : Site 2) : Fin.cons (α := fun _ : Fin 3 => ℤ) x v (1 : Fin 3) = v 0 := rfl
private theorem cons3_two (x : ℤ) (v : Site 2) : Fin.cons (α := fun _ : Fin 3 => ℤ) x v (2 : Fin 3) = v 1 := rfl
attribute [local simp] cons3_one cons3_two

def capEscapeInitialColumn (C : HalfOpenLatticeBox 2) (cut z : ℤ) (height : ℕ)
    (reflected : Bool) : HalfOpenLatticeBox 3 :=
  ⟨Fin.cons (if reflected then z + height else cut) C.lower,
    Fin.cons (if reflected then cut else z) C.upper⟩

def capEscapeTrimmedTurn (C : HalfOpenLatticeBox 2) (q : Site 2) (wide : ℕ)
    (lowerWall : Bool) : HalfOpenLatticeBox 2 :=
  ⟨![q 0, if lowerWall then C.upper 1 else q 1 + wide],
    ![q 0 + wide, if lowerWall then q 1 else C.lower 1]⟩

def capEscapeChainCell (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide : ℕ) (reflected lowerWall : Bool) : Fin 4 → HalfOpenLatticeBox 3 :=
  ![capEscapeInitialColumn C cut z height reflected,
    tailPrismBox z height (capEscapeWallStrip C (q 0) wide),
    tailPrismBox z height (capEscapeTrimmedTurn C q wide lowerWall),
    tailPrismBox z height (square wide q)]

theorem capEscapeChainCell_fat (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide fat : ℕ) (reflected lowerWall : Bool)
    (hHeight : fat ≤ height) (hWide : fat ≤ wide)
    (hC : ∀ j, (fat : ℤ) ≤ C.upper j - C.lower j)
    (hColumn : if reflected then z + (height : ℤ) + fat ≤ cut else cut + (fat : ℤ) ≤ z)
    (hTurn : if lowerWall then C.upper 1 + (fat : ℤ) ≤ q 1 else q 1 + (wide : ℤ) + fat ≤ C.lower 1) :
    ∀ i j, (fat : ℤ) ≤ (capEscapeChainCell C q cut z height wide reflected lowerWall i).upper j -
      (capEscapeChainCell C q cut z height wide reflected lowerWall i).lower j := by
  have hH : (fat : ℤ) ≤ height := Int.ofNat_le.mpr hHeight
  have hW : (fat : ℤ) ≤ wide := Int.ofNat_le.mpr hWide
  intro i j
  fin_cases i
  · refine Fin.cases ?_ (fun k => ?_) j
    · cases reflected <;>
        simp [capEscapeChainCell, capEscapeInitialColumn] at hColumn ⊢ <;> omega
    · exact hC k
  · refine Fin.cases ?_ (fun k => ?_) j
    · simpa [capEscapeChainCell, tailPrismBox] using hH
    · fin_cases k
      · change (fat : ℤ) ≤ max (C.upper 0) (q 0 + wide) - min (C.lower 0) (q 0)
        have hmax := le_max_right (C.upper 0) (q 0 + (wide : ℤ))
        have hmin := min_le_right (C.lower 0) (q 0)
        omega
      · exact hC 1
  · refine Fin.cases ?_ (fun k => ?_) j
    · simpa [capEscapeChainCell, tailPrismBox] using hH
    · fin_cases k
      · simpa [capEscapeChainCell, capEscapeTrimmedTurn, tailPrismBox] using hW
      · cases lowerWall <;>
          simp [capEscapeChainCell, capEscapeTrimmedTurn, tailPrismBox] at hTurn ⊢ <;> omega
  · refine Fin.cases ?_ (fun _ => ?_) j
    · simpa [capEscapeChainCell, tailPrismBox] using hH
    · simpa [capEscapeChainCell, tailPrismBox, square] using hW

theorem capEscapeChainCell_pairwise (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide : ℕ) (reflected lowerWall : Bool)
    (hColumn : if reflected then z + (height : ℤ) ≤ cut else cut ≤ z)
    (hTurn : if lowerWall then C.upper 1 ≤ q 1 else q 1 + (wide : ℤ) ≤ C.lower 1) :
    Pairwise fun i j => Disjoint
      (capEscapeChainCell C q cut z height wide reflected lowerWall i).finsetCells
      (capEscapeChainCell C q cut z height wide reflected lowerWall j).finsetCells := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hp0 := ((capEscapeChainCell C q cut z height wide reflected lowerWall i).mem_finsetCells_iff p).mp hp 0
  have hp2 := ((capEscapeChainCell C q cut z height wide reflected lowerWall i).mem_finsetCells_iff p).mp hp 2
  have hq0 := ((capEscapeChainCell C q cut z height wide reflected lowerWall j).mem_finsetCells_iff p).mp hq 0
  have hq2 := ((capEscapeChainCell C q cut z height wide reflected lowerWall j).mem_finsetCells_iff p).mp hq 2
  fin_cases i <;> fin_cases j
  all_goals first | exact (hij rfl).elim | skip
  all_goals cases reflected <;> cases lowerWall <;>
    simp [capEscapeChainCell, capEscapeInitialColumn, capEscapeWallStrip,
      capEscapeTrimmedTurn, tailPrismBox, square] at hp0 hp2 hq0 hq2 hColumn hTurn <;> omega
theorem capEscapeChainCell_contacts (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
    (height wide fat : ℕ) (reflected lowerWall : Bool)
    (hHeight : fat ≤ height) (hWide : fat ≤ wide)
    (hC : ∀ j, (fat : ℤ) ≤ C.upper j - C.lower j) :
    FatRectangularFaceAdjacent fat
      (capEscapeChainCell C q cut z height wide reflected lowerWall 0)
      (capEscapeChainCell C q cut z height wide reflected lowerWall 1) ∧
    FatRectangularFaceAdjacent fat
      (capEscapeChainCell C q cut z height wide reflected lowerWall 1)
      (capEscapeChainCell C q cut z height wide reflected lowerWall 2) ∧
    FatRectangularFaceAdjacent fat
      (capEscapeChainCell C q cut z height wide reflected lowerWall 2)
      (capEscapeChainCell C q cut z height wide reflected lowerWall 3) := by
  let F := capEscapeChainCell C q cut z height wide reflected lowerWall
  have hH : (fat : ℤ) ≤ height := Int.ofNat_le.mpr hHeight
  have hW : (fat : ℤ) ≤ wide := Int.ofNat_le.mpr hWide
  have hC0 := hC 0
  have hC1 := hC 1
  have hmax := le_max_right (C.upper 0) (q 0 + (wide : ℤ))
  have hmaxC := le_max_left (C.upper 0) (q 0 + (wide : ℤ))
  have hmin := min_le_right (C.lower 0) (q 0)
  have hminC := min_le_left (C.lower 0) (q 0)
  refine ⟨⟨0, ?_, ?_⟩, ⟨2, ?_, ?_⟩, ⟨2, ?_, ?_⟩⟩
  · cases reflected <;> simp [capEscapeChainCell, capEscapeInitialColumn, tailPrismBox]
  · intro j hj
    fin_cases j
    · exact (hj rfl).elim
    all_goals simp [capEscapeChainCell, capEscapeInitialColumn, capEscapeWallStrip, tailPrismBox]
    all_goals omega
  · cases lowerWall <;> simp [capEscapeChainCell, capEscapeTrimmedTurn, capEscapeWallStrip, tailPrismBox]
  · intro j hj
    fin_cases j
    · simpa [capEscapeChainCell, capEscapeTrimmedTurn, capEscapeWallStrip, tailPrismBox] using hH
    · simp [capEscapeChainCell, capEscapeTrimmedTurn, capEscapeWallStrip, tailPrismBox]
      omega
    · exact (hj rfl).elim
  · cases lowerWall <;> simp [capEscapeChainCell, capEscapeTrimmedTurn, tailPrismBox, square]
  · intro j hj
    fin_cases j
    · simpa [capEscapeChainCell, capEscapeTrimmedTurn, tailPrismBox, square] using hH
    · simpa [capEscapeChainCell, capEscapeTrimmedTurn, tailPrismBox, square] using hW
    · exact (hj rfl).elim

end ContinuousRectangleTilings
