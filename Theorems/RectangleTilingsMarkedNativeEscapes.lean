import Theorems.RectangleTilingsRodColumnClearance
import Theorems.RectangleTilingsRodTerminalEscapes

/-!
# Native exits with a marked own target

All target and foreign rods constrain the private columns. A native room
and its local exit may meet the room's own marked target; every other
target and every foreign carrier remains protected.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.RodTerminalEscapes

open SparseDetours PrivateColumnPlacement TerminalEscapes

structure MarkedEscapeSpec {κ ι : Type} (I : Finset κ) (J : Finset ι)
    (T : κ → HalfOpenLatticeBox 2) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3)
    (own : κ → ι) (start : κ → ℤ) (height : κ → ℕ) (B : HalfOpenLatticeBox 2)
    (N K M width a gap margin : ℕ) (q : κ → Site 2) (level : κ → ℤ) : Prop where
  escape : EscapeSpec I T B q level N M a gap
  columns : ∀ t ∈ I, ∀ j, B.lower j + (margin : ℤ) ≤ q t j ∧
    q t j + (a : ℤ) + margin ≤ B.upper j ∧
    |q t j - (T t).lower j| ≤ (lookupWidth N (N + K) M width a gap : ℤ) + margin ∧
    Int.ModEq (M : ℤ) (q t j) ((T t).lower j)
  terminalClear : ∀ t ∈ I, ∀ s ∈ I, ∀ j, corridorClear a gap (T s) j (q t j)
  columnPair : ∀ s ∈ I, ∀ t ∈ I, s ≠ t → ∀ j,
    q s j + (a : ℤ) + gap ≤ q t j ∨ q t j + (a : ℤ) + gap ≤ q s j
  shortClear : ∀ t ∈ I, ∀ r ∈ J, ∀ j : Fin 2, normal r ≠ j.succ →
    corridorClear a gap (RodPrivateColumns.transverse (R r)) j (q t j)
  columnRod : ∀ t ∈ I, ∀ r ∈ J, ∀ z H,
    (tailPrismBox z H (square a (q t))).SeparatedBy (R r) gap
  localProtected : ∀ t ∈ I, ∀ r ∈ J, r ≠ own t → ∀ k,
    (tailPrismBox (start t) (height t) (piece a (T t) (q t) (level t) k)).SeparatedBy (R r) gap
  localPair : ∀ s ∈ I, ∀ t ∈ I, s ≠ t → ∀ k l,
    (tailPrismBox (start s) (height s) (piece a (T s) (q s) (level s) k)).SeparatedBy
      (tailPrismBox (start t) (height t) (piece a (T t) (q t) (level t) l)) gap
  localBound : ∀ t ∈ I, ∀ k j,
    (tailPrismBox (start t) (height t) (T t)).lower j - radius N K M width a gap margin ≤
      (tailPrismBox (start t) (height t) (piece a (T t) (q t) (level t) k)).lower j ∧
    (tailPrismBox (start t) (height t) (piece a (T t) (q t) (level t) k)).upper j ≤
      (tailPrismBox (start t) (height t) (T t)).upper j + radius N K M width a gap margin

theorem exists_marked_rod_terminal_escapes {κ ι : Type} (I : Finset κ) (J : Finset ι)
    (T : κ → HalfOpenLatticeBox 2) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3)
    (own : κ → ι) (start : κ → ℤ) (height : κ → ℕ) (B : HalfOpenLatticeBox 2)
    (N K M width a gap margin : ℕ) (hM : 0 < M) (hN : I.card ≤ N) (hK : J.card ≤ K)
    (hT : ∀ t ∈ I, (T t).IsNestedIn B)
    (hFat : ∀ t ∈ I, ∀ j, (a : ℤ) ≤ (T t).upper j - (T t).lower j)
    (hWidth : ∀ t ∈ I, ∀ j, (T t).upper j - (T t).lower j ≤ (width : ℤ))
    (hRodWidth : ∀ r ∈ J, ∀ j, j ≠ normal r → (R r).upper j - (R r).lower j ≤ (width : ℤ))
    (hRoom : ∀ j, 2 * (lookupWidth N (N + K) M width a gap : ℤ) + a + 2 * margin ≤ B.upper j - B.lower j)
    (hEscapeRoom : 2 * reach N M a a gap + a ≤ B.upper 1 - B.lower 1)
    (hCarrierSep : ∀ t ∈ I, ∀ r ∈ J, r ≠ own t →
      (tailPrismBox (start t) (height t) (T t)).SeparatedBy (R r) (radius N K M width a gap margin + gap))
    (hTerminalSep : (I : Set κ).Pairwise fun s t =>
      (tailPrismBox (start s) (height s) (T s)).SeparatedBy
        (tailPrismBox (start t) (height t) (T t)) (2 * radius N K M width a gap margin + gap)) :
    ∃ q level, MarkedEscapeSpec I J T R normal own start height B N K M width a gap margin q level := by
  classical
  obtain ⟨q, hQ, hClear, hPair, hShort, hRod⟩ :=
    RodPrivateColumns.exists_columns_with_short_clearance I J T R normal B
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
  refine ⟨q, level, ⟨hEsc, hQ, hClear, hPair, hShort, hRod, ?_, ?_, hBounds⟩⟩
  · intro t ht r hr hrt k
    exact separated_of_local_bound _ _ _ _ _ (hBounds t ht k) (hCarrierSep t ht r hr hrt)
  · intro s hs t ht hst k l
    exact local_pieces_pair_separated _ _ _ _ _ _ (hBounds s hs k) (hBounds t ht l) (hTerminalSep hs ht hst)

end ContinuousRectangleTilings.RodTerminalEscapes
