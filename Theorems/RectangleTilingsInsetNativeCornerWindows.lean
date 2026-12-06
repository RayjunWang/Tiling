import Theorems.RectangleTilingsNativeCapCornerOutlets

/-! Emit through a fixed-size window strictly inside the lateral walls.
The marked corner cell stays literal; only its selected subwindow is inset. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

def nativeCapInsetCornerAnchor (E : HalfOpenLatticeBox 2) (side pad : ℕ)
    (corner : Fin 2 → Bool) : Site 2 :=
  fun j => if corner j then E.lower j + pad else E.upper j - pad - side

def nativeCapInsetCornerBase (E : HalfOpenLatticeBox 2) (side pad : ℕ)
    (corner : Fin 2 → Bool) : HalfOpenLatticeBox 2 :=
  square side (nativeCapInsetCornerAnchor E side pad corner)

def nativeCapInsetCornerWindow (start : ℤ) (capHeight normalDepth side pad : ℕ)
    (reflected : Bool) (corner : Fin 2 → Bool) (E : HalfOpenLatticeBox 2) : HalfOpenLatticeBox 3 :=
  tailPrismBox (if reflected then start else start + capHeight - normalDepth) normalDepth
    (nativeCapInsetCornerBase E side pad corner)

theorem nativeCapInsetCornerWindow_width (start : ℤ) (capHeight normalDepth side pad : ℕ)
    (reflected : Bool) (corner : Fin 2 → Bool) (E : HalfOpenLatticeBox 2) :
    (nativeCapInsetCornerWindow start capHeight normalDepth side pad reflected corner E).upper 0 -
      (nativeCapInsetCornerWindow start capHeight normalDepth side pad reflected corner E).lower 0 = normalDepth ∧
    ∀ j : Fin 2, (nativeCapInsetCornerWindow start capHeight normalDepth side pad reflected corner E).lower j.succ =
        nativeCapInsetCornerAnchor E side pad corner j ∧
      (nativeCapInsetCornerWindow start capHeight normalDepth side pad reflected corner E).upper j.succ =
        nativeCapInsetCornerAnchor E side pad corner j + side := by
  constructor
  · simp [nativeCapInsetCornerWindow, tailPrismBox]
  · exact fun _ => ⟨rfl, rfl⟩

theorem nativeCapInsetCornerWindow_nested (start : ℤ) (capHeight normalDepth side pad : ℕ)
    (reflected : Bool) (corner : Fin 2 → Bool) (E : HalfOpenLatticeBox 2) (C : HalfOpenLatticeBox 3)
    (hFace : if reflected then C.lower 0 = start else C.upper 0 = start + capHeight)
    (hNormal : (normalDepth : ℤ) ≤ C.upper 0 - C.lower 0)
    (hLateral : ∀ j : Fin 2, (if corner j then C.lower j.succ = E.lower j else C.upper j.succ = E.upper j) ∧
      ((side + 2 * pad : ℕ) : ℤ) ≤ C.upper j.succ - C.lower j.succ) :
    (nativeCapInsetCornerWindow start capHeight normalDepth side pad reflected corner E).IsNestedIn C := by
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · cases reflected <;>
      simp only [Bool.false_eq_true, if_false, if_true] at hFace <;>
      simp only [nativeCapInsetCornerWindow, tailPrismBox, Bool.false_eq_true, if_false, if_true, Fin.cons_zero] <;>
      have hn : (0 : ℤ) ≤ normalDepth := Int.natCast_nonneg _ <;> omega
  · have hk := hLateral k
    change C.lower k.succ ≤ nativeCapInsetCornerAnchor E side pad corner k ∧
      nativeCapInsetCornerAnchor E side pad corner k ≤ nativeCapInsetCornerAnchor E side pad corner k + side ∧
      nativeCapInsetCornerAnchor E side pad corner k + side ≤ C.upper k.succ
    have hs : (0 : ℤ) ≤ side := Int.natCast_nonneg _
    have hp : (0 : ℤ) ≤ pad := Int.natCast_nonneg _
    cases hc : corner k <;>
      simp only [nativeCapInsetCornerAnchor, hc, Bool.false_eq_true, if_false, if_true] at hk ⊢ <;>
      push_cast at hk <;> omega

theorem nativeCapInsetCornerBase_margins (E : HalfOpenLatticeBox 2) (side pad : ℕ)
    (corner : Fin 2 → Bool) (hWidth : ∀ j, ((side + 2 * pad : ℕ) : ℤ) ≤ E.upper j - E.lower j) :
    ∀ j, E.lower j + (pad : ℤ) ≤ (nativeCapInsetCornerBase E side pad corner).lower j ∧
      (nativeCapInsetCornerBase E side pad corner).upper j + (pad : ℤ) ≤ E.upper j := by
  intro j
  have hw := hWidth j
  cases hc : corner j <;>
    simp only [nativeCapInsetCornerBase, nativeCapInsetCornerAnchor, square, hc,
      Bool.false_eq_true, if_false, if_true] <;> push_cast at hw <;> omega

theorem nativeCapInsetCornerBase_nested_core (A B E : HalfOpenLatticeBox 2) (side pad : ℕ)
    (corner : Fin 2 → Bool) (hE : E.IsNestedIn A)
    (hCore : ∀ j, B.lower j - A.lower j ≤ (pad : ℤ) ∧ A.upper j - B.upper j ≤ (pad : ℤ))
    (hWidth : ∀ j, ((side + 2 * pad : ℕ) : ℤ) ≤ E.upper j - E.lower j) :
    (nativeCapInsetCornerBase E side pad corner).IsNestedIn B := by
  intro j
  have hm := nativeCapInsetCornerBase_margins E side pad corner hWidth j
  have hc := hCore j
  have he := hE j
  have hs : (0 : ℤ) ≤ side := Int.natCast_nonneg _
  change B.lower j ≤ nativeCapInsetCornerAnchor E side pad corner j ∧
    nativeCapInsetCornerAnchor E side pad corner j ≤ nativeCapInsetCornerAnchor E side pad corner j + side ∧
    nativeCapInsetCornerAnchor E side pad corner j + side ≤ B.upper j
  change E.lower j + (pad : ℤ) ≤ nativeCapInsetCornerAnchor E side pad corner j ∧
    nativeCapInsetCornerAnchor E side pad corner j + side + (pad : ℤ) ≤ E.upper j at hm
  omega

end ContinuousRectangleTilings
