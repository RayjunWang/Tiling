import Theorems.RectangleTilingsPrivateCommonInterval
import Theorems.RectangleTilingsPrivateSpinePlacement
import Theorems.RectangleTilingsMarkedPortReadback

/-!
# Actual quantitative placement of the central marked wrapper

Columns are selected against the complete rod inventory. The common
movie interval is selected against native rooms and non-target rods;
only endpoints of long target-normal rods enter that search. The true
short-coordinate exclusions then certify every common stem and spine.
-/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours PrivateColumnPlacement RodTerminalEscapes

def leftEdge (B : HalfOpenLatticeBox 2) (margin : ℕ) : ℤ := B.lower 0 + margin
def rightEdge (B : HalfOpenLatticeBox 2) (margin : ℕ) : ℤ := B.upper 0 - margin

structure SelectedPlacement {κ ι : Type} [Fintype κ]
    (J : Finset ι) (T : κ → HalfOpenLatticeBox 2) (R : ι → HalfOpenLatticeBox 3)
    (normal : ι → Fin 3) (own : κ → ι) (start : κ → ℤ) (height : κ → ℕ)
    (B : HalfOpenLatticeBox 2) (lower upper phase : ℤ)
    (N K M width a gap margin length : ℕ)
    (q : κ → Site 2) (y : κ → ℤ) (level spineY : ℤ) : Prop where
  native : MarkedEscapeSpec Finset.univ J T R normal own start height B N K M width a gap margin q y
  commonLower : lower + (margin : ℤ) ≤ level
  commonUpper : level + (length : ℤ) + margin ≤ upper
  commonPhase : Int.ModEq (M : ℤ) level phase
  commonEndPhase : Int.ModEq (M : ℤ) (level + length) phase
  commonNative : ∀ i, level + (length : ℤ) + gap ≤ start i ∨ start i + height i + (gap : ℤ) ≤ level
  commonForeign : ∀ r ∈ J, normal r ≠ 0 → level + (length : ℤ) + gap ≤ (R r).lower 0 ∨
    (R r).upper 0 + (gap : ℤ) ≤ level
  commonEndpoints : ∀ r ∈ J, ∀ endpoint : Bool,
    level + (length : ℤ) + gap ≤ (if endpoint then (R r).upper 0 else (R r).lower 0) ∨
      (if endpoint then (R r).upper 0 else (R r).lower 0) + (gap : ℤ) ≤ level
  spineLower : B.lower 1 + (margin : ℤ) ≤ spineY
  spineUpper : spineY + (a : ℤ) + margin ≤ B.upper 1
  spineNear : |spineY - (B.lower 1 + (margin : ℤ))| ≤ PrivateSpinePlacement.searchRadius N K M width a gap
  spinePhase : Int.ModEq (M : ℤ) spineY (B.lower 1 + (margin : ℤ))
  spineColumns : ∀ i, q i 1 + (a : ℤ) + gap ≤ spineY ∨ spineY + (a : ℤ) + gap ≤ q i 1
  stemsProtected : ∀ i r, r ∈ J →
    (tailPrismBox level length (PrivateColumnComb.stem a (q i) spineY)).SeparatedBy (R r) gap
  spineProtected : ∀ r ∈ J,
    (tailPrismBox level length (PrivateColumnComb.spine a (leftEdge B margin) (rightEdge B margin) spineY)).SeparatedBy (R r) gap
  periodPositive : 0 < M
  nativeCount : Fintype.card κ ≤ N
  sourceInside : ∀ i, (T i).IsNestedIn B
  sourceFat : ∀ i j, (a : ℤ) ≤ (T i).upper j - (T i).lower j
  sourceWidth : ∀ i j, (T i).upper j - (T i).lower j ≤ (width : ℤ)
  sourceSeparation : Pairwise fun i k => (tailPrismBox (start i) (height i) (T i)).SeparatedBy
    (tailPrismBox (start k) (height k) (T k)) (2 * radius N K M width a gap margin + gap)
  columnRoom : ∀ j, 2 * (lookupWidth N (N + K) M width a gap : ℤ) + a + 2 * margin ≤ B.upper j - B.lower j

theorem exists_selectedPlacement {κ ι : Type} [Fintype κ]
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
      SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY := by
  classical
  have hCount : (Finset.univ : Finset κ).card ≤ N := by simpa only [Finset.card_univ] using hN
  obtain ⟨q, y, hNative⟩ := exists_marked_rod_terminal_escapes Finset.univ J T R normal own start height B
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
    hsLo, hsHi, hsNear, hsPhase, ?_, ?_, hsSpine, M.pos, hN, hT, hFat, hWidth, hTerminalSep, hColumnRoom⟩⟩
  · intro i
    exact hOutsideNative i (Finset.mem_univ _)
  · intro i
    exact hsColumns i (Finset.mem_univ _)
  · intro i r hr
    exact hsStems i (Finset.mem_univ _) r hr

theorem SelectedPlacement.sourceX {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY) :
    ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0 := by
  intro i
  have hc := h.native.terminalClear i (Finset.mem_univ _) i (Finset.mem_univ _) 0
  change q i 0 + (a : ℤ) + gap ≤ (T i).lower 0 ∨ (T i).upper 0 + (gap : ℤ) ≤ q i 0 at hc
  rcases hc with hc | hc
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

theorem SelectedPlacement.core_protected {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY)
    (r : ι) (hr : r ∈ J) :
    Disjoint (coreArena a q start height level length (leftEdge B margin) (rightEdge B margin) spineY) (R r).finsetCells := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨v, _, hu⟩ := Finset.mem_biUnion.mp hu
  have hSep : (coreCell a q start height level length (leftEdge B margin) (rightEdge B margin) spineY v).SeparatedBy (R r) gap := by
    cases v with
    | inl i => exact h.native.columnRod i (Finset.mem_univ _) r hr _ _
    | inr v =>
      cases v with
      | inl i => exact h.stemsProtected i r hr
      | inr v => exact h.spineProtected r hr
  exact Finset.disjoint_left.mp (hSep.disjoint_finsetCells (Int.natCast_nonneg gap)) hu hv

end ContinuousRectangleTilings.PrivateWrapper
