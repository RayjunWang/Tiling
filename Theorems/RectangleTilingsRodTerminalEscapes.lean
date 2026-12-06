import Theorems.RectangleTilingsRodPrivateColumns

/-!
# Physical terminal escapes among long rods

One construction chooses all actual columns and local three-box escapes.
Their bounded physical neighborhoods inherit channel avoidance and mutual
separation from the original three-dimensional room clearance.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.RodTerminalEscapes

open SparseDetours PrivateColumnPlacement TerminalEscapes

structure EscapeSpec {κ : Type} (I : Finset κ) (T : κ → HalfOpenLatticeBox 2)
    (B : HalfOpenLatticeBox 2) (q : κ → Site 2) (level : κ → ℤ) (N M a gap : ℕ) : Prop where
  near : ∀ t ∈ I, |level t - (T t).lower 1| ≤ reach N M a a gap
  phase : ∀ t ∈ I, Int.ModEq (M : ℤ) (level t) ((T t).lower 1)
  inside : ∀ t ∈ I, ∀ k j, B.lower j ≤ (piece a (T t) (q t) (level t) k).lower j ∧
    (piece a (T t) (q t) (level t) k).upper j ≤ B.upper j
  fat : ∀ t ∈ I, ∀ k j, (a : ℤ) ≤ (piece a (T t) (q t) (level t) k).upper j -
    (piece a (T t) (q t) (level t) k).lower j
  foreign : ∀ t ∈ I, ∀ k s, s ∈ I → s ≠ t →
    (piece a (T t) (q t) (level t) k).SeparatedBy (square a (q s)) gap
  source : ∀ t ∈ I, (T t).finsetCells ⊆ (piece a (T t) (q t) (level t) 0).finsetCells
  target : ∀ t ∈ I, (square a (q t)).finsetCells ⊆ (piece a (T t) (q t) (level t) 2).finsetCells
  band : ∀ t ∈ I, ∀ k, (piece a (T t) (q t) (level t) k).lower 1 ≤ level t ∧
    level t + a ≤ (piece a (T t) (q t) (level t) k).upper 1

theorem exists_escapes_of_columns {κ : Type} (I : Finset κ)
    (T : κ → HalfOpenLatticeBox 2) (B : HalfOpenLatticeBox 2) (q : κ → Site 2)
    (N M a gap : ℕ) (hM : 0 < M) (hCount : I.card ≤ N)
    (hT : ∀ t ∈ I, (T t).IsNestedIn B)
    (hFat : ∀ t ∈ I, ∀ j, (a : ℤ) ≤ (T t).upper j - (T t).lower j)
    (hQ : ∀ t ∈ I, ∀ j, B.lower j ≤ q t j ∧ q t j + (a : ℤ) ≤ B.upper j)
    (hClear : ∀ t ∈ I, ∀ s ∈ I, ∀ j, corridorClear a gap (T s) j (q t j))
    (hPair : ∀ s ∈ I, ∀ t ∈ I, s ≠ t → ∀ j,
      q s j + (a : ℤ) + gap ≤ q t j ∨ q t j + (a : ℤ) + gap ≤ q s j)
    (hRoom : 2 * reach N M a a gap + a ≤ B.upper 1 - B.lower 1) :
    ∃ level : κ → ℤ, EscapeSpec I T B q level N M a gap := by
  classical
  have hEsc (t : κ) (ht : t ∈ I) : ∃ y : ℤ,
      |y - (T t).lower 1| ≤ reach N M a a gap ∧
      Int.ModEq (M : ℤ) y ((T t).lower 1) ∧
      (∀ k j, B.lower j ≤ (piece a (T t) (q t) y k).lower j ∧
        (piece a (T t) (q t) y k).upper j ≤ B.upper j) ∧
      (∀ k j, (a : ℤ) ≤ (piece a (T t) (q t) y k).upper j - (piece a (T t) (q t) y k).lower j) ∧
      (∀ k s, s ∈ I.erase t → (piece a (T t) (q t) y k).SeparatedBy (square a (q s)) gap) ∧
      (T t).finsetCells ⊆ (piece a (T t) (q t) y 0).finsetCells ∧
      (square a (q t)).finsetCells ⊆ (piece a (T t) (q t) y 2).finsetCells ∧
      ∀ k, (piece a (T t) (q t) y k).lower 1 ≤ y ∧ y + a ≤ (piece a (T t) (q t) y k).upper 1 := by
    apply exists_escape (I.erase t) (fun s => square a (q s)) N M a a gap hM
      (Finset.card_erase_le.trans hCount) ?_ (T t) B (q t) (hT t ht) (hFat t ht) (hQ t ht) hRoom ?_ ?_
    · intro s hs
      change q s 1 + (a : ℤ) - q s 1 ≤ (a : ℤ)
      omega
    · intro s hs
      have hc := hClear s (Finset.mem_erase.mp hs).2 t ht 0
      exact hc.symm
    · intro s hs
      exact hPair t ht s (Finset.mem_erase.mp hs).2 (Finset.mem_erase.mp hs).1.symm 0
  choose y hy using hEsc
  let level (t : κ) := if ht : t ∈ I then y t ht else 0
  have hLevel (t : κ) (ht : t ∈ I) : level t = y t ht := dif_pos ht
  refine ⟨level, ?_⟩
  constructor
  · intro t ht
    rw [hLevel t ht]
    exact (hy t ht).1
  · intro t ht
    rw [hLevel t ht]
    exact (hy t ht).2.1
  · intro t ht
    rw [hLevel t ht]
    exact (hy t ht).2.2.1
  · intro t ht
    rw [hLevel t ht]
    exact (hy t ht).2.2.2.1
  · intro t ht k s hs hst
    rw [hLevel t ht]
    exact (hy t ht).2.2.2.2.1 k s (Finset.mem_erase.mpr ⟨hst, hs⟩)
  · intro t ht
    rw [hLevel t ht]
    exact (hy t ht).2.2.2.2.2.1
  · intro t ht
    rw [hLevel t ht]
    exact (hy t ht).2.2.2.2.2.2.1
  · intro t ht
    rw [hLevel t ht]
    exact (hy t ht).2.2.2.2.2.2.2

def radius (N K M width a gap margin : ℕ) : ℤ :=
  (lookupWidth N (N + K) M width a gap : ℤ) + margin + reach N M a a gap

/-- Actual local wrapper construction around finite physical terminals
and long rods. The normal lengths of rods are unrestricted. All required
clearance is measured on the original literal source rooms, at one stated
radius fixed before the ambient size and separation hypotheses. -/
theorem exists_rod_terminal_escapes {κ ι : Type} (I : Finset κ) (J : Finset ι)
    (T : κ → HalfOpenLatticeBox 2) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3)
    (start : κ → ℤ) (height : κ → ℕ) (B : HalfOpenLatticeBox 2)
    (N K M width a gap margin : ℕ) (hM : 0 < M) (hN : I.card ≤ N) (hK : J.card ≤ K)
    (hT : ∀ t ∈ I, (T t).IsNestedIn B)
    (hFat : ∀ t ∈ I, ∀ j, (a : ℤ) ≤ (T t).upper j - (T t).lower j)
    (hWidth : ∀ t ∈ I, ∀ j, (T t).upper j - (T t).lower j ≤ (width : ℤ))
    (hRodWidth : ∀ r ∈ J, ∀ j, j ≠ normal r → (R r).upper j - (R r).lower j ≤ (width : ℤ))
    (hRoom : ∀ j, 2 * (lookupWidth N (N + K) M width a gap : ℤ) + a + 2 * margin ≤ B.upper j - B.lower j)
    (hEscapeRoom : 2 * reach N M a a gap + a ≤ B.upper 1 - B.lower 1)
    (hCarrierSep : ∀ t ∈ I, ∀ r ∈ J,
      (tailPrismBox (start t) (height t) (T t)).SeparatedBy (R r) (radius N K M width a gap margin + gap))
    (hTerminalSep : (I : Set κ).Pairwise fun s t =>
      (tailPrismBox (start s) (height s) (T s)).SeparatedBy
        (tailPrismBox (start t) (height t) (T t)) (2 * radius N K M width a gap margin + gap)) :
    ∃ (q : κ → Site 2) (level : κ → ℤ),
      EscapeSpec I T B q level N M a gap ∧
      (∀ t ∈ I, ∀ j, B.lower j + (margin : ℤ) ≤ q t j ∧ q t j + (a : ℤ) + margin ≤ B.upper j ∧
        |q t j - (T t).lower j| ≤ (lookupWidth N (N + K) M width a gap : ℤ) + margin ∧
        Int.ModEq (M : ℤ) (q t j) ((T t).lower j)) ∧
      (∀ t ∈ I, ∀ r ∈ J, ∀ z H, (tailPrismBox z H (square a (q t))).SeparatedBy (R r) gap) ∧
      (∀ t ∈ I, ∀ k r, r ∈ J →
        (tailPrismBox (start t) (height t) (piece a (T t) (q t) (level t) k)).SeparatedBy (R r) gap) ∧
      (∀ s ∈ I, ∀ t ∈ I, s ≠ t → ∀ k l,
        (tailPrismBox (start s) (height s) (piece a (T s) (q s) (level s) k)).SeparatedBy
          (tailPrismBox (start t) (height t) (piece a (T t) (q t) (level t) l)) gap) ∧
      ∀ t ∈ I, ∀ k j,
        (tailPrismBox (start t) (height t) (T t)).lower j - radius N K M width a gap margin ≤
          (tailPrismBox (start t) (height t) (piece a (T t) (q t) (level t) k)).lower j ∧
        (tailPrismBox (start t) (height t) (piece a (T t) (q t) (level t) k)).upper j ≤
          (tailPrismBox (start t) (height t) (T t)).upper j + radius N K M width a gap margin := by
  classical
  obtain ⟨q, hQ, hClear, hPair, hRod⟩ := RodPrivateColumns.exists_columns I J T R normal B
    N K M width a gap margin hM hN hK hT hFat hWidth hRodWidth hRoom
  have hQInside (t : κ) (ht : t ∈ I) (j : Fin 2) : B.lower j ≤ q t j ∧ q t j + (a : ℤ) ≤ B.upper j := by
    have hh := hQ t ht j
    omega
  obtain ⟨level, hEsc⟩ := exists_escapes_of_columns I T B q N M a gap hM hN hT hFat hQInside hClear hPair hEscapeRoom
  have hBounds (t : κ) (ht : t ∈ I) (k : Fin 3) (j : Fin 3) :
      (tailPrismBox (start t) (height t) (T t)).lower j - radius N K M width a gap margin ≤
        (tailPrismBox (start t) (height t) (piece a (T t) (q t) (level t) k)).lower j ∧
      (tailPrismBox (start t) (height t) (piece a (T t) (q t) (level t) k)).upper j ≤
        (tailPrismBox (start t) (height t) (T t)).upper j + radius N K M width a gap margin :=
    tail_pieces_local_bound a (T t) (q t) (level t)
      ((lookupWidth N (N + K) M width a gap : ℤ) + margin) (reach N M a a gap)
      (start t) (height t) (by positivity) (reach_nonneg N M a a gap hM) (hFat t ht)
      (fun j => (hQ t ht j).2.2.1) (hEsc.near t ht) k j
  refine ⟨q, level, hEsc, hQ, hRod, ?_, ?_, hBounds⟩
  · intro t ht k r hr
    exact separated_of_local_bound _ _ _ _ _ (hBounds t ht k) (hCarrierSep t ht r hr)
  · intro s hs t ht hst k l
    exact local_pieces_pair_separated _ _ _ _ _ _ (hBounds s hs k) (hBounds t ht l)
      (hTerminalSep hs ht hst)

end ContinuousRectangleTilings.RodTerminalEscapes
