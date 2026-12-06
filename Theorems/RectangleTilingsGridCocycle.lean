import Mathlib.Data.Int.Init
import Mathlib.Tactic.Group

set_option autoImplicit false

namespace ContinuousRectangleTilings

variable {G : Type*} [Group G]

private def lineProduct (edge : ℤ → G) (n : ℤ) : G :=
  n.inductionOn' 0 1
    (fun k _ acc => acc * edge k)
    (fun k _ acc => acc * (edge (k - 1))⁻¹)

@[simp] private theorem lineProduct_zero (edge : ℤ → G) : lineProduct edge 0 = 1 :=
  Int.inductionOn'_self

private theorem lineProduct_step (edge : ℤ → G) (n : ℤ) :
    lineProduct edge (n + 1) = lineProduct edge n * edge n := by
  by_cases hn : 0 ≤ n
  · exact Int.inductionOn'_add_one hn
  · have h : n + 1 ≤ 0 := by omega
    have hb : lineProduct edge (n + 1 - 1) =
        lineProduct edge (n + 1) * (edge (n + 1 - 1))⁻¹ :=
      Int.inductionOn'_sub_one h
    rw [show n + 1 - 1 = n by omega] at hb
    rw [hb]
    group

private theorem lineRecurrence_unique {edge F F' : ℤ → G}
    (h0 : F 0 = F' 0)
    (hF : ∀ n, F (n + 1) = F n * edge n)
    (hF' : ∀ n, F' (n + 1) = F' n * edge n) :
    ∀ n, F n = F' n := by
  intro n
  induction n using Int.induction_on with
  | zero => exact h0
  | succ n ih => rw [hF, hF', ih]
  | pred n ih =>
    apply mul_right_cancel (b := edge (-(n : ℤ) - 1))
    rw [← hF, ← hF', show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega]
    exact ih

/-- A group-valued connection on the oriented unit edges of the square lattice.
    The two increasing paths around every unit square have equal products. -/
@[ext] structure FlatGridEdges (G : Type*) [Group G] where
  horizontal : ℤ → ℤ → G
  vertical : ℤ → ℤ → G
  square (i j : ℤ) :
    horizontal i j * vertical (i + 1) j = vertical i j * horizontal i (j + 1)

namespace FlatGridEdges

variable (E : FlatGridEdges G)

private theorem rowProduct_vertical (i j : ℤ) :
    lineProduct (fun k => E.horizontal k j) i * E.vertical i j =
      E.vertical 0 j * lineProduct (fun k => E.horizontal k (j + 1)) i := by
  apply lineRecurrence_unique (edge := fun k => E.horizontal k (j + 1)) _ _ _ i
  · simp
  · intro n
    rw [lineProduct_step, mul_assoc, E.square, ← mul_assoc]
  · intro n
    rw [lineProduct_step, mul_assoc]

/-- Integrate the connection along the vertical axis and then horizontally. -/
def potential (i j : ℤ) : G :=
  lineProduct (E.vertical 0) j * lineProduct (fun k => E.horizontal k j) i

@[simp] theorem potential_zero : E.potential 0 0 = 1 := by
  simp [potential]

theorem potential_step_horizontal (i j : ℤ) :
    E.potential (i + 1) j = E.potential i j * E.horizontal i j := by
  simp only [potential, lineProduct_step, mul_assoc]

theorem potential_step_vertical (i j : ℤ) :
    E.potential i (j + 1) = E.potential i j * E.vertical i j := by
  rw [potential, lineProduct_step, mul_assoc, ← E.rowProduct_vertical, ← mul_assoc]
  rfl

private theorem gridRecurrence_unique {F F' : ℤ → ℤ → G}
    (h0 : F 0 0 = F' 0 0)
    (hFH : ∀ i j, F (i + 1) j = F i j * E.horizontal i j)
    (hFV : ∀ i j, F i (j + 1) = F i j * E.vertical i j)
    (hFH' : ∀ i j, F' (i + 1) j = F' i j * E.horizontal i j)
    (hFV' : ∀ i j, F' i (j + 1) = F' i j * E.vertical i j)
    (i j : ℤ) : F i j = F' i j := by
  have hcol := lineRecurrence_unique h0 (hFV 0) (hFV' 0) j
  exact lineRecurrence_unique (edge := fun k => E.horizontal k j)
    (F := fun k => F k j) (F' := fun k => F' k j)
    hcol (fun k => hFH k j) (fun k => hFH' k j) i

/-- View the same connection from a translated origin. -/
def translated (a b : ℤ) : FlatGridEdges G where
  horizontal i j := E.horizontal (a + i) (b + j)
  vertical i j := E.vertical (a + i) (b + j)
  square i j := by simpa [add_assoc] using E.square (a + i) (b + j)

/-- Integration adds along translated paths. This is the group cocycle identity. -/
theorem potential_add (a b i j : ℤ) :
    E.potential (a + i) (b + j) =
      E.potential a b * (E.translated a b).potential i j := by
  apply (E.translated a b).gridRecurrence_unique
    (F := fun i j => E.potential (a + i) (b + j))
    (F' := fun i j => E.potential a b * (E.translated a b).potential i j) _ _ _ _ _ i j
  · simp
  · intro i j
    simpa [translated, add_assoc] using E.potential_step_horizontal (a + i) (b + j)
  · intro i j
    simpa [translated, add_assoc] using E.potential_step_vertical (a + i) (b + j)
  · intro i j
    change E.potential a b * (E.translated a b).potential (i + 1) j =
      E.potential a b * (E.translated a b).potential i j * (E.translated a b).horizontal i j
    rw [potential_step_horizontal, mul_assoc]
  · intro i j
    change E.potential a b * (E.translated a b).potential i (j + 1) =
      E.potential a b * (E.translated a b).potential i j * (E.translated a b).vertical i j
    rw [potential_step_vertical, mul_assoc]

/-- Apply a group homomorphism to all edge labels. -/
def map {H : Type*} [Group H] (f : G →* H) : FlatGridEdges H where
  horizontal i j := f (E.horizontal i j)
  vertical i j := f (E.vertical i j)
  square i j := by simpa only [map_mul] using congrArg f (E.square i j)

theorem potential_map {H : Type*} [Group H] (f : G →* H) (i j : ℤ) :
    (E.map f).potential i j = f (E.potential i j) := by
  apply (E.map f).gridRecurrence_unique
    (F := (E.map f).potential)
    (F' := fun i j => f (E.potential i j)) _ _ _ _ _ i j
  · simp
  · exact (E.map f).potential_step_horizontal
  · exact (E.map f).potential_step_vertical
  · intro i j
    dsimp [map]
    rw [potential_step_horizontal, map_mul]
  · intro i j
    dsimp [map]
    rw [potential_step_vertical, map_mul]

/-- For constant horizontal and vertical labels, integration gives the
    corresponding powers along the two coordinate axes. -/
theorem potential_of_constant (a b : G)
    (hH : ∀ i j, E.horizontal i j = a) (hV : ∀ i j, E.vertical i j = b)
    (i j : ℤ) : E.potential i j = b ^ j * a ^ i := by
  have hcomm : Commute a b := by
    simpa [hH, hV] using E.square 0 0
  apply E.gridRecurrence_unique
    (F := E.potential) (F' := fun i j => b ^ j * a ^ i) _ _ _ _ _ i j
  · simp
  · exact E.potential_step_horizontal
  · exact E.potential_step_vertical
  · intro i j
    change b ^ j * a ^ (i + 1) = b ^ j * a ^ i * E.horizontal i j
    rw [hH, zpow_add_one, mul_assoc]
  · intro i j
    change b ^ (j + 1) * a ^ i = b ^ j * a ^ i * E.vertical i j
    rw [hV, zpow_add_one, mul_assoc, ← (hcomm.zpow_left i).eq, ← mul_assoc]

end FlatGridEdges

end ContinuousRectangleTilings
