import Theorems.RectangleTilingsCohortCommonExterior
import Theorems.RectangleTilingsNetworkOpenCornerExterior

/-! Local fat exterior chart at an exceptional open-corner physical node. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

private theorem cells_openCorner (anchor : Site 3) (reverse : Fin 3 → Bool) (lo hi u : Site 3) :
    u ∈ (openCornerBox anchor reverse lo hi).cells ↔
      ∀ j, lo j ≤ openCornerCoordinate anchor reverse u j ∧ openCornerCoordinate anchor reverse u j < hi j :=
  ((openCornerBox anchor reverse lo hi).mem_finsetCells_iff u).symm.trans (mem_openCornerBox anchor reverse lo hi u)

private def openCornerFar (anchor : Site 3) (reverse : Fin 3 → Bool) (hi : Site 3) : Site 3 :=
  fun j => if reverse j then anchor j - hi j else anchor j + (hi j - 1)

private theorem openCornerFar_coord (anchor : Site 3) (reverse : Fin 3 → Bool) (hi : Site 3) (j : Fin 3) :
    openCornerCoordinate anchor reverse (openCornerFar anchor reverse hi) j = hi j - 1 := by
  cases h : reverse j <;> simp [openCornerFar, openCornerCoordinate, h]

/-- Negative extensions remain available for detours. This covers an
interior neighborhood and a neighborhood clipped at any subset of its
three entry faces, for any independent orientations. -/
theorem OpenCornerDownSet.complement_connected_with_entry_margins
    (anchor : Site 3) (reverse : Fin 3 → Bool) (lo hi : Site 3)
    {obstacle : Set (Site 3)}
    (hDown : OpenCornerDownSet anchor reverse obstacle)
    (hLo : ∀ j, lo j ≤ 0) (hHi : ∀ j, 0 < hi j)
    (hBound : ∀ u ∈ obstacle, ∀ j, 0 ≤ openCornerCoordinate anchor reverse u j ∧
      openCornerCoordinate anchor reverse u j < hi j - 1) :
    RegionPathConnected WireGridAdjacent ((openCornerBox anchor reverse lo hi).cells \ obstacle) := by
  classical
  let f := openCornerFar anchor reverse hi
  let exterior := (openCornerBox anchor reverse lo hi).cells \ obstacle
  have hFar (j : Fin 3) : openCornerCoordinate anchor reverse f j = hi j - 1 := openCornerFar_coord _ _ _ _
  have hF : f ∈ exterior := by
    refine ⟨(cells_openCorner _ _ _ _ _).mpr (fun j => ?_), fun h => ?_⟩
    · rw [hFar]
      have hl := hLo j
      have hh := hHi j
      omega
    · have hb := (hBound f h 0).2
      rw [hFar] at hb
      exact (lt_irrefl _ hb)
  have path (u : Site 3) (hu : u ∈ exterior) : RegionPath WireGridAdjacent exterior u f := by
    have huv := (cells_openCorner _ _ _ _ _).mp hu.1
    by_cases hPos : ∀ j, 0 ≤ openCornerCoordinate anchor reverse u j
    · have hSub : (openCornerBox anchor reverse 0 hi).cells \ obstacle ⊆ exterior := by
        intro v hv
        have h := (cells_openCorner _ _ _ _ _).mp hv.1
        exact ⟨(cells_openCorner _ _ _ _ _).mpr (fun j => ⟨(hLo j).trans (h j).1, (h j).2⟩), hv.2⟩
      have hU : u ∈ (openCornerBox anchor reverse 0 hi).cells \ obstacle :=
        ⟨(cells_openCorner _ _ _ _ _).mpr (fun j => ⟨hPos j, (huv j).2⟩), hu.2⟩
      have hFarPos : f ∈ (openCornerBox anchor reverse 0 hi).cells \ obstacle := by
        refine ⟨(cells_openCorner _ _ _ _ _).mpr (fun j => ?_), hF.2⟩
        rw [hFar]
        have hh := hHi j
        exact ⟨by change (0 : ℤ) ≤ hi j - 1; omega, by omega⟩
      exact regionPath_mono ((hDown.complement_connected anchor reverse hi) hU hFarPos) hSub
    · push_neg at hPos
      obtain ⟨j, hj⟩ := hPos
      let k : Fin 3 := if j = 0 then 1 else 0
      have hkj : k ≠ j := by dsimp [k]; split <;> grind
      let v : Site 3 := Function.update u k (f k)
      have hVeq (t : Fin 3) (h : t ≠ k) :
          openCornerCoordinate anchor reverse v t = openCornerCoordinate anchor reverse u t := by
        simp [openCornerCoordinate, v, Function.update_of_ne h]
      have hVk : openCornerCoordinate anchor reverse v k = hi k - 1 := by
        have h : v k = f k := Function.update_self k (f k) u
        simpa only [openCornerCoordinate, h] using hFar k
      let old := openCornerBox anchor reverse lo (Function.update hi j 0)
      let new := openCornerBox anchor reverse (Function.update lo k (hi k - 1)) hi
      have hOld (p : Site 3) (hp : p ∈ old.cells) : p ∈ exterior := by
        have hr := (cells_openCorner _ _ _ _ _).mp hp
        refine ⟨(cells_openCorner _ _ _ _ _).mpr (fun t => ⟨(hr t).1, ?_⟩), fun h => ?_⟩
        · by_cases ht : t = j
          · subst t
            have h := (hr j).2
            rw [Function.update_self] at h
            exact h.trans (hHi j)
          · simpa only [Function.update_of_ne ht] using (hr t).2
        · have hneg := (hr j).2
          rw [Function.update_self] at hneg
          exact (not_lt_of_ge (hBound p h j).1) hneg
      have hNew (p : Site 3) (hp : p ∈ new.cells) : p ∈ exterior := by
        have hr := (cells_openCorner _ _ _ _ _).mp hp
        refine ⟨(cells_openCorner _ _ _ _ _).mpr (fun t => ⟨?_, (hr t).2⟩), fun h => ?_⟩
        · by_cases ht : t = k
          · subst t
            have h := (hr k).1
            rw [Function.update_self] at h
            have hh := hHi k
            have hl := hLo k
            omega
          · simpa only [Function.update_of_ne ht] using (hr t).1
        · have hlow := (hr k).1
          rw [Function.update_self] at hlow
          exact (not_lt_of_ge hlow) (hBound p h k).2
      have hOldU : u ∈ old.cells := (cells_openCorner _ _ _ _ _).mpr (fun t => by
        refine ⟨(huv t).1, ?_⟩
        by_cases h : t = j
        · subst t
          simpa only [Function.update_self] using hj
        · simpa only [Function.update_of_ne h] using (huv t).2)
      have hV (t : Fin 3) : lo t ≤ openCornerCoordinate anchor reverse v t ∧
          openCornerCoordinate anchor reverse v t < hi t := by
        by_cases h : t = k
        · subst t
          rw [hVk]
          have hh := hHi k
          have hl := hLo k
          omega
        · rw [hVeq t h]
          exact huv t
      have hOldV : v ∈ old.cells := (cells_openCorner _ _ _ _ _).mpr (fun t => by
        refine ⟨(hV t).1, ?_⟩
        by_cases h : t = j
        · subst t
          rw [Function.update_self, hVeq j (Ne.symm hkj)]
          exact hj
        · rw [Function.update_of_ne h]
          exact (hV t).2)
      have hNewV : v ∈ new.cells := (cells_openCorner _ _ _ _ _).mpr (fun t => by
        refine ⟨?_, (hV t).2⟩
        by_cases h : t = k
        · subst t
          rw [Function.update_self, hVk]
        · rw [Function.update_of_ne h]
          exact (hV t).1)
      have hNewF : f ∈ new.cells := (cells_openCorner _ _ _ _ _).mpr (fun t => by
        refine ⟨?_, ((cells_openCorner _ _ _ _ _).mp hF.1 t).2⟩
        by_cases h : t = k
        · subst t
          rw [Function.update_self, hFar]
        · rw [Function.update_of_ne h]
          exact ((cells_openCorner _ _ _ _ _).mp hF.1 t).1)
      exact (regionPath_mono (old.facePathConnected hOldU hOldV) hOld).trans
        (regionPath_mono (new.facePathConnected hNewV hNewF) hNew)
  intro u v hu hv
  exact (path u hu).trans
    (Relation.ReflTransGen.symmetric (fun _ _ he => ⟨he.2.1, he.1, he.2.2.symm⟩) (path v hv))

private def localOpenCornerCuts (lo hi : Site 3) (f L : Fin 3 → ℕ) (j : Fin 3) : Finset ℤ :=
  {lo j, 0, (f j : ℤ), (L j : ℤ), hi j} ∪
    if j = 1 then {(L j : ℤ) + (f j : ℤ)} else ∅

private def openCornerCutPosition (anchor : Site 3) (reverse : Fin 3 → Bool) (j : Fin 3) (v : ℤ) : ℤ :=
  if reverse j then anchor j - v else anchor j + v

private theorem localOpenCornerCuts_gap (lo hi : Site 3) (f L : Fin 3 → ℕ) (fat : ℕ)
    (j : Fin 3) (hLo : lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : (fat : ℤ) ≤ (f j : ℤ)) (hL : (f j : ℤ) + (fat : ℤ) ≤ (L j : ℤ))
    (hHi : (L j : ℤ) + (if j = 1 then (f j : ℤ) else 0) + (fat : ℤ) ≤ hi j)
    (x y : ℤ) (hx : x ∈ localOpenCornerCuts lo hi f L j) (hy : y ∈ localOpenCornerCuts lo hi f L j)
    (hxy : x < y) : (fat : ℤ) ≤ y - x := by
  by_cases hj : j = 1
  · subst j
    simp only [localOpenCornerCuts, if_pos rfl, if_true, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy
    simp only [if_pos rfl, if_true] at hHi
    rcases hx with ((((rfl | rfl | rfl | rfl | rfl))) | rfl) <;>
      rcases hy with ((((rfl | rfl | rfl | rfl | rfl))) | rfl) <;> omega
  · simp only [localOpenCornerCuts, hj, if_false, Finset.union_empty, Finset.mem_insert, Finset.mem_singleton] at hx hy
    simp only [hj, if_false, add_zero] at hHi
    rcases hx with (rfl | rfl | rfl | rfl | rfl) <;>
      rcases hy with (rfl | rfl | rfl | rfl | rfl) <;> omega

/-- An exceptional neighborhood has a bounded exact fat chart using only
its own endpoint cuts. Its non-grid faces need not extend into any
other part of the ambient box. -/
theorem exists_openCornerNode_fatExterior
    (anchor : Site 3) (reverse : Fin 3 → Bool) (lo hi : Site 3) (f L : Fin 3 → ℕ)
    (fat : ℕ) (hFat : 0 < fat)
    (hLo : ∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : ∀ j, (fat : ℤ) ≤ (f j : ℤ)) (hL : ∀ j, (f j : ℤ) + (fat : ℤ) ≤ (L j : ℤ))
    (hHi : ∀ j, (L j : ℤ) + (if j = 1 then (f j : ℤ) else 0) + (fat : ℤ) ≤ hi j) :
    ∃ (m : ℕ) (cell : Fin m → HalfOpenLatticeBox 3) (root : Fin m),
      m ≤ (6 * 6) ^ 3 ∧
      ((Finset.univ.biUnion fun v => (cell v).finsetCells : Finset (Site 3)) : Set (Site 3)) =
        (openCornerBox anchor reverse lo hi).cells \ openCornerNode anchor reverse f L ∧
      (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) ∧
      (∀ v j, (fat : ℤ) ≤ (cell v).upper j - (cell v).lower j) ∧
      (∀ v, Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent fat (cell u) (cell v)) root v) := by
  classical
  let A := openCornerArenas anchor reverse f L
  let outer := openCornerBox anchor reverse lo hi
  let obstacle : Fin 3 → HalfOpenLatticeBox 3 := ![A.fArena, A.gCell 0, A.gCell 1]
  let cuts (j : Fin 3) := (localOpenCornerCuts lo hi f L j).image (openCornerCutPosition anchor reverse j)
  have hNonpos (j : Fin 3) : lo j ≤ 0 := by have h := hLo j; omega
  have hPositive (j : Fin 3) : 0 < hi j := by
    have h := hHi j
    have hn : (0 : ℤ) ≤ if j = 1 then (f j : ℤ) else 0 := by split <;> positivity
    omega
  have hFj (j : Fin 3) : f j ≤ L j := by have h := hL j; omega
  have hCount (j : Fin 3) : (cuts j).card ≤ 6 := by
    apply Finset.card_image_le.trans
    have hRest : (if j = 1 then {((L j : ℤ) + (f j : ℤ))} else (∅ : Finset ℤ)).card ≤ 1 := by
      split <;> simp
    let five := ([lo j, 0, (f j : ℤ), (L j : ℤ), hi j] : List ℤ)
    have hfive : ({lo j, 0, (f j : ℤ), (L j : ℤ), hi j} : Finset ℤ).card ≤ 5 := by
      have h := List.toFinset_card_le five
      simpa [five, List.toFinset_cons] using h
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hfive hRest)
  have hBoxCuts (u v : Site 3) (j : Fin 3) (hu : u j ∈ localOpenCornerCuts lo hi f L j)
      (hv : v j ∈ localOpenCornerCuts lo hi f L j) :
      (openCornerBox anchor reverse u v).lower j ∈ cuts j ∧ (openCornerBox anchor reverse u v).upper j ∈ cuts j := by
    have hA : openCornerCutPosition anchor reverse j (u j) ∈ cuts j := Finset.mem_image_of_mem _ hu
    have hB : openCornerCutPosition anchor reverse j (v j) ∈ cuts j := Finset.mem_image_of_mem _ hv
    cases hr : reverse j
    · simpa only [openCornerBox, openCornerCutPosition, hr, Bool.false_eq_true, if_false] using And.intro hA hB
    · simpa only [openCornerBox, openCornerCutPosition, hr, if_true] using And.intro hB hA
  have hOuter (j : Fin 3) : outer.lower j ∈ cuts j ∧ outer.upper j ∈ cuts j :=
    hBoxCuts lo hi j (by simp [localOpenCornerCuts]) (by simp [localOpenCornerCuts])
  have hObs (t : Fin 3) (_ht : t ∈ (Finset.univ : Finset (Fin 3))) (j : Fin 3) :
      (obstacle t).lower j ∈ cuts j ∧ (obstacle t).upper j ∈ cuts j := by
    fin_cases t <;>
      simp only [obstacle, A, openCornerArenas, openCornerRect, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] <;>
      (apply hBoxCuts <;> fin_cases j <;> simp [localOpenCornerCuts])
  have hGap (j : Fin 3) (x y : ℤ) (hx : x ∈ cuts j) (hy : y ∈ cuts j) (hxy : x < y) :
      (fat : ℤ) ≤ y - x := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have hSep := localOpenCornerCuts_gap lo hi f L fat j (hLo j) (hf j) (hL j) (hHi j)
    cases hr : reverse j
    · simp only [openCornerCutPosition, hr, Bool.false_eq_true, if_false] at hxy ⊢
      have h := hSep u v hu hv (by omega)
      omega
    · simp only [openCornerCutPosition, hr, if_true] at hxy ⊢
      have h := hSep v u hv hu (by omega)
      omega
  have hRead : (cohortCommonExterior outer Finset.univ obstacle : Set (Site 3)) =
      outer.cells \ openCornerNode anchor reverse f L := by
    have hUnion : Finset.univ.biUnion (fun t => (obstacle t).finsetCells) = A.fArena.finsetCells ∪ A.gArena := by
      apply Finset.ext
      intro v
      rw [OpenCornerArenas.gArena, Finset.mem_union, Finset.mem_union]
      constructor
      · intro hv
        obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hv
        fin_cases t
        · exact Or.inl ht
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr ht)
      · rintro (h | h | h)
        · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, h⟩
        · exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, h⟩
        · exact Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ _, h⟩
    apply Set.ext
    intro v
    change v ∈ outer.finsetCells \ _ ↔ v ∈ outer.cells \ _
    rw [hUnion, Finset.mem_sdiff]
    exact and_congr ((outer.mem_finsetCells_iff v)) Iff.rfl
  have hBound (v : Site 3) (hv : v ∈ openCornerNode anchor reverse f L) (j : Fin 3) :
      0 ≤ openCornerCoordinate anchor reverse v j ∧ openCornerCoordinate anchor reverse v j < hi j - 1 := by
    obtain ⟨hLow, hV⟩ := (mem_openCornerNode anchor reverse f L hFj v).mp hv
    refine ⟨hLow j, ?_⟩
    fin_cases j
    · change openCornerCoordinate anchor reverse v 0 < hi 0 - 1
      have hh := hHi 0
      have hl := hL 0
      simp at hh
      omega
    · change openCornerCoordinate anchor reverse v 1 < hi 1 - 1
      have hh := hHi 1
      have hl := hL 1
      simp at hh
      omega
    · change openCornerCoordinate anchor reverse v 2 < hi 2 - 1
      have hh := hHi 2
      have hl := hL 2
      simp at hh
      omega
  have hConnected : RegionPathConnected WireGridAdjacent (cohortCommonExterior outer Finset.univ obstacle : Set (Site 3)) := by
    rw [hRead]
    exact (openCornerNode_downSet anchor reverse f L hFj).complement_connected_with_entry_margins
      anchor reverse lo hi hNonpos hPositive hBound
  have hNE : (cohortCommonExterior outer Finset.univ obstacle).Nonempty := by
    let v := openCornerFar anchor reverse hi
    refine ⟨v, ?_⟩
    change v ∈ (cohortCommonExterior outer Finset.univ obstacle : Set (Site 3))
    rw [hRead]
    refine ⟨(cells_openCorner _ _ _ _ _).mpr (fun j => ?_), fun h => ?_⟩
    · rw [openCornerFar_coord]
      have h₁ := hNonpos j
      have h₂ := hPositive j
      omega
    · have hp := (hBound v h 0).2
      rw [openCornerFar_coord] at hp
      exact lt_irrefl _ hp
  obtain ⟨m, cell, root, hm, hCover, hPair, hWidth, hPath⟩ :=
    exists_fatCohortCommonExterior_grid cuts outer Finset.univ obstacle 6 fat hCount hOuter hObs hGap hConnected hNE
  exact ⟨m, cell, root, hm, (congrArg (fun S : Finset (Site 3) => (S : Set (Site 3))) hCover).trans hRead,
    hPair, hWidth, hPath⟩

end ContinuousRectangleTilings
