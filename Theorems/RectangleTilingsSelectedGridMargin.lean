import Theorems.RectangleTilingsTerminalEscapeGridMargin
import Theorems.RectangleTilingsPrivateWrapperPlacement

/-! Actual selected private wrappers keep native escape bands away from the final partial grid cell. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings.RodTerminalEscapes

open SparseDetours PrivateColumnPlacement TerminalEscapes

theorem exists_escapes_of_columns_gridMargin {κ : Type} (I : Finset κ)
    (T : κ → HalfOpenLatticeBox 2) (B : HalfOpenLatticeBox 2) (q : κ → Site 2)
    (N M a gap : ℕ) (hM : 0 < M) (hCount : I.card ≤ N)
    (hT : ∀ t ∈ I, (T t).IsNestedIn B)
    (hFat : ∀ t ∈ I, ∀ j, (a : ℤ) ≤ (T t).upper j - (T t).lower j)
    (hQ : ∀ t ∈ I, ∀ j, B.lower j ≤ q t j ∧ q t j + (a : ℤ) ≤ B.upper j)
    (hClear : ∀ t ∈ I, ∀ s ∈ I, ∀ j, corridorClear a gap (T s) j (q t j))
    (hPair : ∀ s ∈ I, ∀ t ∈ I, s ≠ t → ∀ j,
      q s j + (a : ℤ) + gap ≤ q t j ∨ q t j + (a : ℤ) + gap ≤ q s j)
    (hRoom : 2 * reach N M a a gap + a ≤ B.upper 1 - B.lower 1) :
    ∃ level : κ → ℤ, EscapeSpec I T B q level N M a gap ∧
      ∀ t ∈ I, level t + (a : ℤ) + M ≤ B.upper 1 := by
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
      (∀ k, (piece a (T t) (q t) y k).lower 1 ≤ y ∧ y + a ≤ (piece a (T t) (q t) y k).upper 1) ∧
      y + (a : ℤ) + M ≤ B.upper 1 := by
    have hN : 0 < N := (Finset.card_pos.mpr ⟨t, ht⟩).trans_le hCount
    have hErase : (I.erase t).card ≤ N - 1 := by rw [Finset.card_erase_of_mem ht]; omega
    apply exists_escape_with_upper_period_margin (I.erase t) (fun s => square a (q s)) N M a a gap hM hN hErase ?_
      (T t) B (q t) (hT t ht) (hFat t ht) (hQ t ht) hRoom ?_ ?_
    · intro s hs
      change q s 1 + (a : ℤ) - q s 1 ≤ (a : ℤ)
      omega
    · intro s hs
      exact (hClear s (Finset.mem_erase.mp hs).2 t ht 0).symm
    · intro s hs
      exact hPair t ht s (Finset.mem_erase.mp hs).2 (Finset.mem_erase.mp hs).1.symm 0
  choose y hy using hEsc
  let level (t : κ) := if ht : t ∈ I then y t ht else 0
  have hLevel (t : κ) (ht : t ∈ I) : level t = y t ht := dif_pos ht
  refine ⟨level, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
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
    exact (hy t ht).2.2.2.2.2.2.2.1
  · intro t ht
    rw [hLevel t ht]
    exact (hy t ht).2.2.2.2.2.2.2.2

theorem exists_marked_rod_terminal_escapes_gridMargin {κ ι : Type} (I : Finset κ) (J : Finset ι)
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
    ∃ q level, MarkedEscapeSpec I J T R normal own start height B N K M width a gap margin q level ∧
      ∀ t ∈ I, level t + (a : ℤ) + M ≤ B.upper 1 := by
  classical
  obtain ⟨q, hQ, hClear, hPair, hShort, hRod⟩ :=
    RodPrivateColumns.exists_columns_with_short_clearance I J T R normal B
      N K M width a gap margin hM hN hK hT hFat hWidth hRodWidth hRoom
  have hQInside (t : κ) (ht : t ∈ I) (j : Fin 2) : B.lower j ≤ q t j ∧ q t j + (a : ℤ) ≤ B.upper j := by
    have hh := hQ t ht j
    omega
  obtain ⟨level, hEsc, hUpper⟩ := exists_escapes_of_columns_gridMargin I T B q N M a gap hM hN hT hFat
    hQInside hClear hPair hEscapeRoom
  have hBounds (t : κ) (ht : t ∈ I) (k : Fin 3) (j : Fin 3) :=
    tail_pieces_local_bound a (T t) (q t) (level t)
      ((lookupWidth N (N + K) M width a gap : ℤ) + margin) (reach N M a a gap)
      (start t) (height t) (by positivity) (reach_nonneg N M a a gap hM) (hFat t ht)
      (fun j => (hQ t ht j).2.2.1) (hEsc.near t ht) k j
  refine ⟨q, level, ⟨hEsc, hQ, hClear, hPair, hShort, hRod, ?_, ?_, hBounds⟩, hUpper⟩
  · intro t ht r hr hrt k
    exact separated_of_local_bound _ _ _ _ _ (hBounds t ht k) (hCarrierSep t ht r hr hrt)
  · intro s hs t ht hst k l
    exact local_pieces_pair_separated _ _ _ _ _ _ (hBounds s hs k) (hBounds t ht l) (hTerminalSep hs ht hst)

end ContinuousRectangleTilings.RodTerminalEscapes

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours PrivateColumnPlacement RodTerminalEscapes

theorem exists_selectedPlacement_gridMargin {κ ι : Type} [Fintype κ]
    (J : Finset ι) (T : κ → HalfOpenLatticeBox 2) (R : ι → HalfOpenLatticeBox 3)
    (normal : ι → Fin 3) (own : κ → ι) (start : κ → ℤ) (height : κ → ℕ)
    (B : HalfOpenLatticeBox 2) (lower upper phase : ℤ)
    (N K : ℕ) (M : ℕ+) (width a gap margin length bound : ℕ)
    (hN : Fintype.card κ ≤ N) (hK : J.card ≤ K) (hLength : (M : ℕ) ∣ length)
    (hT : ∀ i, (T i).IsNestedIn B)
    (hFat : ∀ i j, (a : ℤ) ≤ (T i).upper j - (T i).lower j)
    (hWidth : ∀ i j, (T i).upper j - (T i).lower j ≤ (width : ℤ))
    (hRodWidth : ∀ r ∈ J, ∀ j, j ≠ normal r → (R r).upper j - (R r).lower j ≤ (width : ℤ))
    (hColumnRoom : ∀ j, 2 * (lookupWidth N (N + K) M width a gap : ℤ) + a + 2 * margin ≤ B.upper j - B.lower j)
    (hEscapeRoom : 2 * reach N M a a gap + a ≤ B.upper 1 - B.lower 1)
    (hSpineRoom : 2 * PrivateSpinePlacement.searchRadius N K M width a gap + a + 2 * margin ≤ B.upper 1 - B.lower 1)
    (hCarrierSep : ∀ i r, r ∈ J → r ≠ own i →
      (tailPrismBox (start i) (height i) (T i)).SeparatedBy (R r) (radius N K M width a gap margin + gap))
    (hTerminalSep : Pairwise fun i k =>
      (tailPrismBox (start i) (height i) (T i)).SeparatedBy
        (tailPrismBox (start k) (height k) (T k)) (2 * radius N K M width a gap margin + gap))
    (hNativeHeight : ∀ i, height i ≤ bound)
    (hRodMovie : ∀ r ∈ J, normal r ≠ 0 → (R r).upper 0 - (R r).lower 0 ≤ (bound : ℤ))
    (hMovieRoom : (PrivateCommonInterval.budget N K M length bound gap : ℤ) + M + 2 * margin ≤ upper - lower) :
    ∃ q y level spineY,
      SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY ∧
        ∀ i, y i + (a : ℤ) + M ≤ B.upper 1 := by
  classical
  have hCount : (Finset.univ : Finset κ).card ≤ N := by simpa only [Finset.card_univ] using hN
  obtain ⟨q, y, hNative, hYUpper⟩ := exists_marked_rod_terminal_escapes_gridMargin Finset.univ J T R normal own start height B
    N K M width a gap margin M.pos hCount hK (fun i _ => hT i) (fun i _ => hFat i) (fun i _ => hWidth i)
    hRodWidth hColumnRoom hEscapeRoom (fun i _ r hr hri => hCarrierSep i r hr hri)
    (fun i _ k _ hik => hTerminalSep hik)
  obtain ⟨level, hLo, hHi, hPhase, hEndPhase, hOutsideNative, hOutsideRod, hEndpoints⟩ :=
    PrivateCommonInterval.exists_common_interval Finset.univ J start height R normal N K M length bound gap margin
      hCount hK hLength (fun i _ => hNativeHeight i) hRodMovie lower upper phase hMovieRoom
  obtain ⟨spineY, hsLo, hsHi, hsNear, hsPhase, hsColumns, _, hsStems, hsSpine⟩ :=
    PrivateSpinePlacement.exists_spine_avoiding_complete_rods Finset.univ J q R normal B N K M width a gap margin
      M.pos hCount hK
      (fun r hr hn => hRodWidth r hr 2 (by rw [hn]; decide)) hSpineRoom
      (fun i hi r hr hn => hNative.shortClear i hi r hr 0 (by rw [hn]; decide))
      level length (leftEdge B margin) (rightEdge B margin) hOutsideRod
  refine ⟨q, y, level, spineY, ⟨hNative, hLo, hHi, hPhase, hEndPhase, ?_, hOutsideRod, hEndpoints,
    hsLo, hsHi, hsNear, hsPhase, ?_, ?_, hsSpine, M.pos, hN, hT, hFat, hWidth, hTerminalSep, hColumnRoom⟩, (fun i => hYUpper i (Finset.mem_univ _))⟩
  · intro i
    exact hOutsideNative i (Finset.mem_univ _)
  · intro i
    exact hsColumns i (Finset.mem_univ _)
  · intro i r hr
    exact hsStems i (Finset.mem_univ _) r hr

end ContinuousRectangleTilings.PrivateWrapper
