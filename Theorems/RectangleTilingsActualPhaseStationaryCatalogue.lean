import Theorems.RectangleTilingsPhaseMovieFirstProjection
import Theorems.RectangleTilingsLiteralGroupedPhaseSolver

/-! The stationary catalogue used by the phase solver has two real caps,
the actual middle wrapper primitives, and the aligned continuing plates. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def phaseStationaryCatalogue {ι ρ : Type} (A : HalfOpenLatticeBox 3) (axis : Fin 3) (lo hi : ℤ)
    (middle : ι → HalfOpenLatticeBox 3) (foreign : ρ → HalfOpenLatticeBox 3) :
    (Bool ⊕ ι) ⊕ ρ → HalfOpenLatticeBox 3 :=
  Sum.elim (Sum.elim (fun upper : Bool =>
    if upper then A.axisSlab axis hi (A.upper axis) else A.axisSlab axis (A.lower axis) lo) middle) foreign

theorem phaseStationaryCatalogue_union {ι ρ : Type} (A : HalfOpenLatticeBox 3) (axis : Fin 3)
    (lo hi : ℤ) (I : Finset ι) (middle : ι → HalfOpenLatticeBox 3) (J : Finset ρ)
    (foreign : ρ → HalfOpenLatticeBox 3) :
    let all := (Finset.univ.disjSum I).disjSum J
    let C := phaseStationaryCatalogue A axis lo hi middle foreign
    (all.biUnion fun p => (C p).finsetCells) =
      (phaseCapCells A axis lo hi ∪ I.biUnion (fun p => (middle p).finsetCells)) ∪
        J.biUnion (fun p => (foreign p).finsetCells) := by
  intro all C
  ext u
  dsimp only [all, C]
  simp only [Finset.mem_biUnion, Finset.mem_disjSum, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨v, (⟨p, (⟨side, hs⟩ | ⟨i, hi', hs⟩), rfl⟩ | ⟨r, hr, rfl⟩), hu⟩
    · subst p
      left
      left
      cases side
      · exact Finset.mem_union_left _ hu
      · exact Finset.mem_union_right _ hu
    · subst p
      exact Or.inl (Or.inr ⟨i, hi', hu⟩)
    · exact Or.inr ⟨r, hr, hu⟩
  · rintro ((hcap | ⟨i, hi', hu⟩) | ⟨r, hr, hu⟩)
    · rcases Finset.mem_union.mp hcap with hl | hr
      · exact ⟨.inl (.inl false), Or.inl ⟨.inl false, Or.inl ⟨false, rfl⟩, rfl⟩, hl⟩
      · exact ⟨.inl (.inl true), Or.inl ⟨.inl true, Or.inl ⟨true, rfl⟩, rfl⟩, hr⟩
    · exact ⟨.inl (.inr i), Or.inl ⟨.inr i, Or.inr ⟨i, hi', rfl⟩, rfl⟩, hu⟩
    · exact ⟨.inr r, Or.inr ⟨r, hr, rfl⟩, hu⟩

theorem phaseStationaryCatalogue_aligned {ι ρ : Type} (A : HalfOpenLatticeBox 3) (axis : Fin 3)
    (lo hi : ℤ) (M : ℕ+) (I : Finset ι) (middle : ι → HalfOpenLatticeBox 3) (J : Finset ρ)
    (foreign : ρ → HalfOpenLatticeBox 3)
    (hLo : A.lower axis ≤ lo) (hHi : hi ≤ A.upper axis) (hOrder : lo ≤ hi)
    (hPer : hi ≡ lo [ZMOD (M : ℤ)])
    (hMiddle : ∀ p ∈ I,
      lo ≤ (middle p).lower axis ∧ (middle p).upper axis ≤ hi ∧
      (middle p).lower axis ≡ lo [ZMOD (M : ℤ)] ∧
      (middle p).upper axis ≡ lo [ZMOD (M : ℤ)])
    (hForeign : ∀ p ∈ J, max lo ((foreign p).lower axis) ≡ lo [ZMOD (M : ℤ)] ∧
      min hi ((foreign p).upper axis) ≡ lo [ZMOD (M : ℤ)]) :
    let all := (Finset.univ.disjSum I).disjSum J
    let C := phaseStationaryCatalogue A axis lo hi middle foreign
    ∀ p ∈ all, max lo ((C p).lower axis) ≡ lo [ZMOD (M : ℤ)] ∧
      min hi ((C p).upper axis) ≡ lo [ZMOD (M : ℤ)] := by
  intro all C p hp
  dsimp only [all] at hp
  rcases Finset.mem_disjSum.mp hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · rcases Finset.mem_disjSum.mp hq with ⟨side, _, rfl⟩ | ⟨i, hi', rfl⟩
    · cases side
      · change max lo ((A.axisSlab axis (A.lower axis) lo).lower axis) ≡ lo [ZMOD (M : ℤ)] ∧
          min hi ((A.axisSlab axis (A.lower axis) lo).upper axis) ≡ lo [ZMOD (M : ℤ)]
        simp only [HalfOpenLatticeBox.axisSlab, Function.update_self, max_eq_left hLo, min_eq_right hOrder]
        exact ⟨Int.ModEq.refl _, Int.ModEq.refl _⟩
      · change max lo ((A.axisSlab axis hi (A.upper axis)).lower axis) ≡ lo [ZMOD (M : ℤ)] ∧
          min hi ((A.axisSlab axis hi (A.upper axis)).upper axis) ≡ lo [ZMOD (M : ℤ)]
        simp only [HalfOpenLatticeBox.axisSlab, Function.update_self, max_eq_right hOrder, min_eq_left hHi]
        exact ⟨hPer, hPer⟩
    · obtain ⟨hl, hu, hp, hq⟩ := hMiddle i hi'
      change max lo ((middle i).lower axis) ≡ lo [ZMOD (M : ℤ)] ∧
        min hi ((middle i).upper axis) ≡ lo [ZMOD (M : ℤ)]
      rw [max_eq_right hl, min_eq_right hu]
      exact ⟨hp, hq⟩
  · exact hForeign q hq

theorem phaseStationaryCatalogue_aligned_lifted {ι ρ : Type} (A : HalfOpenLatticeBox 3)
    (movie : Fin 4) (axis : Fin 3) (time : ℤ) (height : ℕ)
    (lo hi : ℤ) (M : ℕ+) (I : Finset ι) (middle : ι → HalfOpenLatticeBox 3) (J : Finset ρ)
    (foreign : ρ → HalfOpenLatticeBox 3)
    (hLo : A.lower axis ≤ lo) (hHi : hi ≤ A.upper axis) (hOrder : lo ≤ hi)
    (hPer : hi ≡ lo [ZMOD (M : ℤ)])
    (hMiddle : ∀ p ∈ I,
      lo ≤ (middle p).lower axis ∧ (middle p).upper axis ≤ hi ∧
      (middle p).lower axis ≡ lo [ZMOD (M : ℤ)] ∧
      (middle p).upper axis ≡ lo [ZMOD (M : ℤ)])
    (hForeign : ∀ p ∈ J, max lo ((foreign p).lower axis) ≡ lo [ZMOD (M : ℤ)] ∧
      min hi ((foreign p).upper axis) ≡ lo [ZMOD (M : ℤ)]) :
    let all := (Finset.univ.disjSum I).disjSum J
    let C := phaseStationaryCatalogue A axis lo hi middle foreign
    let lift := fun p => extrudedBox movie time height (C p)
    ∀ p ∈ all, max lo ((lift p).lower (movie.succAbove axis)) ≡ lo [ZMOD (M : ℤ)] ∧
      min hi ((lift p).upper (movie.succAbove axis)) ≡ lo [ZMOD (M : ℤ)] := by
  intro all C lift p hp
  simpa only [lift, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using
    phaseStationaryCatalogue_aligned A axis lo hi M I middle J foreign hLo hHi hOrder hPer hMiddle hForeign p hp

end ContinuousRectangleTilings

