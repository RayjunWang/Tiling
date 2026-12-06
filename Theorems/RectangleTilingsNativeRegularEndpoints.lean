import Theorems.RectangleTilingsSelectedCutReadback
import Theorems.RectangleTilingsTerminalEscapePartition

/-! Every actual native primitive has endpoints in the common regular grid. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

def RegularCutAt {d : ℕ} (ambient : HalfOpenLatticeBox d) (C : ℕ) (j : Fin d) (x : ℤ) : Prop :=
  ∃ k ≤ regularBoxWidth ambient j / C, x = regularIntervalCut (ambient.lower j) (regularBoxWidth ambient j) C k

theorem regularCutAt_min {d C : ℕ} {ambient : HalfOpenLatticeBox d} {j : Fin d} {x y : ℤ}
    (hx : RegularCutAt ambient C j x) (hy : RegularCutAt ambient C j y) : RegularCutAt ambient C j (min x y) := by
  rcases le_total x y with hh | hh
  · simpa only [min_eq_left hh] using hx
  · simpa only [min_eq_right hh] using hy

theorem regularCutAt_max {d C : ℕ} {ambient : HalfOpenLatticeBox d} {j : Fin d} {x y : ℤ}
    (hx : RegularCutAt ambient C j x) (hy : RegularCutAt ambient C j y) : RegularCutAt ambient C j (max x y) := by
  rcases le_total x y with hh | hh
  · simpa only [max_eq_right hh] using hy
  · simpa only [max_eq_left hh] using hx

theorem HasRegularEndpoints.of_cutAt {d C : ℕ} {ambient box : HalfOpenLatticeBox d}
    (hLower : ∀ j, RegularCutAt ambient C j (box.lower j))
    (hUpper : ∀ j, RegularCutAt ambient C j (box.upper j)) : HasRegularEndpoints ambient C box := by
  intro j
  obtain ⟨l, hl, hL⟩ := hLower j
  obtain ⟨r, hr, hU⟩ := hUpper j
  exact ⟨l, hl, r, hr, hL, hU⟩

theorem TerminalEscapePartition.primitive_regularEndpoints
    {ambient T : HalfOpenLatticeBox 2} {C a : ℕ} {q : Site 2} {y : ℤ}
    (hT : HasRegularEndpoints ambient C T)
    (hQ : ∀ j, RegularCutAt ambient C j (q j) ∧ RegularCutAt ambient C j (q j + (a : ℤ)))
    (hY : RegularCutAt ambient C 1 y ∧ RegularCutAt ambient C 1 (y + (a : ℤ)))
    (index : TerminalEscapePartition.Index) :
    HasRegularEndpoints ambient C (TerminalEscapePartition.primitive a T q y index) := by
  have hTL (j) : RegularCutAt ambient C j (T.lower j) := by obtain ⟨l, hl, _, _, hL, _⟩ := hT j; exact ⟨l, hl, hL⟩
  have hTU (j) : RegularCutAt ambient C j (T.upper j) := by obtain ⟨_, _, r, hr, _, hU⟩ := hT j; exact ⟨r, hr, hU⟩
  have hQL (j) := (hQ j).1
  have hQU (j) := (hQ j).2
  obtain ⟨hYL, hYU⟩ := hY
  have hMaxQA : RegularCutAt ambient C 1 (max (q 1) y + (a : ℤ)) := by
    rw [← max_add_add_right]
    exact regularCutAt_max (hQU 1) hYU
  apply HasRegularEndpoints.of_cutAt
  all_goals
    intro j
    cases index with
    | inl k =>
      fin_cases k <;> fin_cases j <;>
        dsimp only [TerminalEscapePartition.primitive, TerminalEscapePartition.sourcePart,
          TerminalEscapePartition.verticalPart, TerminalEscapePartition.rectangle] <;>
        aesop (add safe apply [regularCutAt_min, regularCutAt_max])
    | inr rest =>
      cases rest with
      | inl k =>
        fin_cases k <;> fin_cases j <;>
          dsimp only [TerminalEscapePartition.primitive, TerminalEscapePartition.targetPart,
            TerminalEscapePartition.verticalPart, TerminalEscapePartition.rectangle] <;>
          aesop (add safe apply [regularCutAt_min, regularCutAt_max])
      | inr z =>
        fin_cases j <;>
          simp only [TerminalEscapePartition.primitive, Sum.elim_inr, TerminalEscapePartition.corridor]
        all_goals
          split_ifs <;> dsimp only [TerminalEscapePartition.rectangle] <;>
            aesop (add safe apply [regularCutAt_min, regularCutAt_max])

theorem PrivateWrapper.SelectedPlacement.native_primitives_regularEndpoints {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K mesh width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase N K mesh width mesh gap margin length q y level spineY)
    (hRegular : ∀ i, HasRegularEndpoints B mesh (T i)) (hMargin : mesh ≤ margin)
    (hUpper : ∀ i, y i + 2 * (mesh : ℤ) ≤ B.upper 1)
    (i : κ) (index : TerminalEscapePartition.Index) :
    HasRegularEndpoints B mesh (TerminalEscapePartition.primitive mesh (T i) (q i) (y i) index) := by
  exact TerminalEscapePartition.primitive_regularEndpoints (hRegular i)
    (fun j => S.q_regular_cut_labels hRegular hMargin i j)
    (S.y_regular_cut_labels hRegular hUpper i) index

end ContinuousRectangleTilings
