import Theorems.RectangleTilingsProducerBoundaryWindows
import Theorems.RectangleTilingsSelectedGridMargin
import Theorems.RectangleTilingsPrivateCollectorCharge

/-! Simultaneous private collector placement retains outlet windows near
ambient walls. Its regular source boxes are constructed by clipping cells;
no late margin hypothesis is imposed on the original small windows. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition PrivateColumnPlacement RodTerminalEscapes

theorem exists_selectedHeterogeneousBoundaryProducerWindows
    {P : Finset (Box 3)} {M a : ℕ}
    {κ ι : Type} [Fintype κ] {producerK producerGap : κ → ℕ}
    (J : Finset ι) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3) (own : κ → ι)
    (X : ∀ i, ExteriorReceiver P M a (producerK i) (producerGap i) (R (own i)))
    (window : κ → HalfOpenLatticeBox 2)
    (mesh : ℕ+) (frameBound rodBound height N K gap margin length : ℕ)
    (B : HalfOpenLatticeBox 2) (lower upper phase : ℤ)
    (_hAxis : ∀ i, (X i).axis = 0)
    (hWindowPositive : ∀ (i : κ) (j : Fin 2), (window i).lower j < (window i).upper j)
    (hFrameBound : ∀ (i : κ) (j : Fin 2),
      (window i).upper j - (window i).lower j ≤ (frameBound : ℤ))
    (hN : Fintype.card κ ≤ N) (hK : J.card ≤ K)
    (hLength : (mesh : ℕ) ∣ length) (hMargin : (mesh : ℕ) ≤ margin)
    (hSourceNormal : ∀ i, lower ≤ (X i).sourceCollarStart height ∧
      (X i).sourceCollarStart height + (height : ℤ) ≤ upper)
    (hWindowInside : ∀ i, (window i).IsNestedIn B)
    (hRodWidth : ∀ r ∈ J, ∀ j, j ≠ normal r → (R r).upper j - (R r).lower j ≤ (rodBound : ℤ))
    (hColumnRoom : ∀ j, 2 * (lookupWidth N (N + K) mesh
      (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap : ℤ) + mesh + 2 * margin ≤ B.upper j - B.lower j)
    (hEscapeRoom : 2 * reach N mesh mesh mesh gap + mesh ≤ B.upper 1 - B.lower 1)
    (hSpineRoom : 2 * PrivateSpinePlacement.searchRadius N K mesh
      (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap + mesh + 2 * margin ≤ B.upper 1 - B.lower 1)
    (hFrameCarrier : ∀ i r, r ∈ J → r ≠ own i →
      (producerWindowSeed (X i) (window i)).SeparatedBy (R r)
        (RodTerminalEscapes.radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin +
          gap + ((height + 2 * (mesh : ℕ) : ℕ) : ℤ)))
    (hFramePair : Pairwise fun i k => (producerWindowSeed (X i) (window i)).SeparatedBy (producerWindowSeed (X k) (window k))
      (2 * RodTerminalEscapes.radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin +
        gap + 2 * ((height + 2 * (mesh : ℕ) : ℕ) : ℤ)))
    (hMovieRoom : (PrivateCommonInterval.budget N K mesh length (height + rodBound) gap : ℤ) + mesh + 2 * margin ≤ upper - lower) :
    ∃ T : κ → HalfOpenLatticeBox 2,
      (∀ i, HasRegularEndpoints B mesh (T i)) ∧
      (∀ i, (window i).IsNestedIn (T i)) ∧
      let start := fun i => (X i).sourceCollarStart height
    ∃ q y level spineY,
      PrivateWrapper.SelectedPlacement J T R normal own start (fun _ => height) B lower upper phase
        N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin length q y level spineY ∧
      (∀ i v, v ∈ live mesh (T i) (q i) (y i) → ∀ j,
        (mesh : ℤ) ≤ (primitive mesh (T i) (q i) (y i) v).upper j -
          (primitive mesh (T i) (q i) (y i) v).lower j) ∧
      (∀ i j, (T i).lower j ≤ (window i).lower j ∧
        (window i).upper j ≤ (T i).upper j) ∧
      (∀ u ∈ PrivateWrapper.arena mesh T q y start (fun _ => height) level length
        (PrivateWrapper.leftEdge B margin) (PrivateWrapper.rightEdge B margin) spineY,
        lower ≤ u 0 ∧ u 0 < upper) ∧
      Disjoint (PrivateWrapper.arena mesh T q y start (fun _ => height) level length
        (PrivateWrapper.leftEdge B margin) (PrivateWrapper.rightEdge B margin) spineY)
        (J.biUnion fun r => (R r).finsetCells) ∧
      (∀ i, y i + 2 * (mesh : ℤ) ≤ B.upper 1) := by
  classical
  let start := fun i => (X i).sourceCollarStart height
  let width := frameBound + 4 * (mesh : ℕ) + rodBound
  let expansion := ((height + 2 * (mesh : ℕ) : ℕ) : ℤ)
  let radius := RodTerminalEscapes.radius N K mesh width mesh gap margin
  have hB (j : Fin 2) : (mesh : ℤ) ≤ B.upper j - B.lower j := by
    have hh := hColumnRoom j
    have hLookup : (0 : ℤ) ≤ (lookupWidth N (N + K) mesh width mesh gap : ℤ) := Int.natCast_nonneg _
    omega
  have hWindow (i : κ) := exists_boundaryProducerWindow mesh B (window i) hB
    (hWindowInside i) (hWindowPositive i)
  choose T hT hRegular hCovered hBounds using hWindow
  have hExpansion (i : κ) := producerBoundarySource_expansion (X i) (window i) (T i) mesh height
    (fun j => ⟨(hBounds i j).2.2.1, (hBounds i j).2.2.2⟩)
  have hCarrier (i : κ) (r : ι) (hr : r ∈ J) (hne : r ≠ own i) :
      (tailPrismBox (start i) height (T i)).SeparatedBy (R r) (radius + gap) := by
    obtain ⟨j, hj⟩ := hFrameCarrier i r hr hne
    have he := hExpansion i j
    change (tailPrismBox (start i) height (T i)).upper j ≤ (producerWindowSeed (X i) (window i)).upper j + expansion ∧
      (producerWindowSeed (X i) (window i)).lower j - expansion ≤ (tailPrismBox (start i) height (T i)).lower j at he
    rcases hj with hh | hh
    · exact ⟨j, Or.inl (by dsimp only [expansion, radius, width] at *; omega)⟩
    · exact ⟨j, Or.inr (by dsimp only [expansion, radius, width] at *; omega)⟩
  have hPair : Pairwise fun i k => (tailPrismBox (start i) height (T i)).SeparatedBy
      (tailPrismBox (start k) height (T k)) (2 * radius + gap) := by
    intro i k hik
    obtain ⟨j, hj⟩ := hFramePair hik
    have he := hExpansion i j
    have hf := hExpansion k j
    change (tailPrismBox (start i) height (T i)).upper j ≤ (producerWindowSeed (X i) (window i)).upper j + expansion ∧
      (producerWindowSeed (X i) (window i)).lower j - expansion ≤ (tailPrismBox (start i) height (T i)).lower j at he
    change (tailPrismBox (start k) height (T k)).upper j ≤ (producerWindowSeed (X k) (window k)).upper j + expansion ∧
      (producerWindowSeed (X k) (window k)).lower j - expansion ≤ (tailPrismBox (start k) height (T k)).lower j at hf
    rcases hj with hh | hh
    · exact ⟨j, Or.inl (by dsimp only [expansion, radius, width] at *; omega)⟩
    · exact ⟨j, Or.inr (by dsimp only [expansion, radius, width] at *; omega)⟩
  obtain ⟨q, y, level, spineY, S, hYUpper⟩ := PrivateWrapper.exists_selectedPlacement_gridMargin J T R normal own start
    (fun _ => height) B lower upper phase N K mesh width mesh gap margin length (height + rodBound)
    hN hK hLength hT
    (fun i j => (hBounds i j).1)
    (fun i j => ((hBounds i j).2.1.trans (by have hw := hFrameBound i j; dsimp [width]; omega)))
    (fun r hr j hj => (hRodWidth r hr j hj).trans (by dsimp [width]; omega))
    hColumnRoom hEscapeRoom hSpineRoom hCarrier hPair (fun _ => Nat.le_add_right _ _)
    (fun r hr hn => (hRodWidth r hr 0 (Ne.symm hn)).trans (by push_cast; omega)) hMovieRoom
  refine ⟨T, hRegular, hCovered, q, y, level, spineY, S, ?_, ?_, S.arena_normal_range hSourceNormal, ?_, ?_⟩
  · exact S.live_fat_of_regular_windows mesh.pos rfl hMargin hRegular
      (fun i => by simpa only [two_mul, add_assoc] using hYUpper i)
  · intro i j
    exact ⟨(hCovered i j).1, (hCovered i j).2.2⟩
  · exact S.arena_disjoint_registeredProducers (fun i => ((X i).sourceCollar_normal_geometry height).1)
  · intro i
    simpa only [two_mul, add_assoc] using hYUpper i


end ContinuousRectangleTilings

