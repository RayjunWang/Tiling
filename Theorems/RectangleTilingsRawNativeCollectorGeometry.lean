import Theorems.RectangleTilingsCoarseRawWholeFingerRooms
import Theorems.RectangleTilingsRawWholeFingerGridPlacement
import Theorems.RectangleTilingsNativeReceivingCubes
import Theorems.RectangleTilingsActualSparsePacketFragments

/-! Uniform late geometric guards discover the actual whole source rooms,
regular normal cuts, private columns, escapes, and common spine. No guard
depends on a long rod's length in its own normal direction. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_rawNativeCollectorGeometry
    (mesh normalPeriod : ℕ+) (hPeriod : (normalPeriod : ℕ) ∣ (mesh : ℕ))
    (bound capDepth N K length : ℕ) (hLength : (mesh : ℕ) ∣ length) :
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    ∀ {κ ι : Type} [Fintype κ] (ambient : HalfOpenLatticeBox 3)
      (physical : κ → HalfOpenLatticeBox 3) (J : Finset ι)
      (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3) (own : κ → ι),
    Fintype.card κ ≤ N → J.card ≤ K →
    (∀ j, width ≤ ambient.upper j - ambient.lower j) →
    (∀ i, (physical i).IsNestedIn ambient) →
    (∀ i j, (physical i).lower j < (physical i).upper j) →
    (∀ i j, (physical i).upper j - (physical i).lower j ≤ (bound : ℤ)) →
    (∀ i j, (physical i).lower j = ambient.lower j ∨ guard ≤ (physical i).lower j - ambient.lower j) →
    (∀ i j, (physical i).upper j = ambient.upper j ∨ guard ≤ ambient.upper j - (physical i).upper j) →
    (∀ r ∈ J, ∀ j, j ≠ normal r → (R r).upper j - (R r).lower j ≤ (wholeFingerWidth bound mesh capDepth : ℤ)) →
    (∀ i r, r ∈ J → r ≠ own i → (physical i).SeparatedBy (R r) guard) →
    (Pairwise fun i k => (physical i).SeparatedBy (physical k) guard) →
    ∀ lo hi phase : ℤ, ambient.lower 0 ≤ lo → hi ≤ ambient.upper 0 →
    lo ≡ phase [ZMOD (normalPeriod : ℤ)] → hi ≡ phase [ZMOD (normalPeriod : ℤ)] →
    lo - ambient.lower 0 ≤ (capDepth : ℤ) → ambient.upper 0 - hi ≤ (capDepth : ℤ) →
    height ≤ hi - lo →
    ∃ (room : κ → HalfOpenLatticeBox 3) (lower upper : κ → ℕ)
      (q : κ → Site 2) (y : κ → ℤ) (level spineY : ℤ),
      RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod ∧
      PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
        (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
        N K mesh (wholeFingerWidth bound mesh capDepth) mesh (3 * (mesh : ℕ) + 1) mesh length q y level spineY ∧
      (∀ i, y i + 2 * (mesh : ℤ) ≤ ambient.upper 2) ∧
      (∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < (room i).lower 0) ∧
      (∀ i, (physical i).upper 0 ≠ ambient.upper 0 → (room i).upper 0 < hi) ∧
      (∀ i, lower i ≤ (hi - lo).toNat / (mesh : ℕ) ∧ upper i ≤ (hi - lo).toNat / (mesh : ℕ) ∧
        max lo ((room i).lower 0) = regularIntervalCut lo (hi - lo).toNat mesh (lower i) ∧
        min hi ((room i).upper 0) = regularIntervalCut lo (hi - lo).toNat mesh (upper i)) ∧
      (∀ j, (wholeFingerWidth bound mesh capDepth : ℤ) +
        2 * RodTerminalEscapes.radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh (3 * (mesh : ℕ) + 1) mesh <
          (RodPrivateColumns.transverse ambient).upper j - (RodPrivateColumns.transverse ambient).lower j) ∧
      (∀ j, 2 * SparseDetours.reach (N + 1) 1
        (PrivateWrapper.selectedHullBound N K mesh (wholeFingerWidth bound mesh capDepth) mesh (3 * (mesh : ℕ) + 1) mesh) 1 0 + 1 ≤
          (RodPrivateColumns.transverse ambient).upper j - (RodPrivateColumns.transverse ambient).lower j) := by
  classical
  let gap := 3 * (mesh : ℕ) + 1
  let w := wholeFingerWidth bound mesh capDepth
  let expansion := wholeFingerExpansion mesh capDepth
  let radius := RodTerminalEscapes.radius N K mesh w mesh gap mesh
  let wall := ((2 * capDepth + 10 * (mesh : ℕ) : ℕ) : ℤ)
  let carrier := radius + (gap : ℤ) + 3 * (expansion : ℤ)
  let pair := 2 * radius + (gap : ℤ) + 6 * (expansion : ℤ)
  let guard := max 0 (max wall (max carrier pair)) + 1
  let column := 2 * (PrivateColumnPlacement.lookupWidth N (N + K) mesh w mesh gap : ℤ) + mesh + 2 * (mesh : ℤ)
  let escape := 2 * SparseDetours.reach N mesh mesh mesh gap + mesh
  let spine := 2 * PrivateSpinePlacement.searchRadius N K mesh w mesh gap + mesh + 2 * (mesh : ℤ)
  let lateral := (w : ℤ) + 2 * radius
  let backbone := 2 * SparseDetours.reach (N + 1) 1
    (PrivateWrapper.selectedHullBound N K mesh w mesh gap mesh) 1 0 + 1
  let width := max 0 (max ((bound + (mesh : ℕ) : ℕ) : ℤ)
    (max column (max escape (max spine (max lateral backbone))))) + 1
  let movie := (PrivateCommonInterval.budget N K mesh length w gap : ℤ) + mesh + 2 * (mesh : ℤ)
  let height := max 0 (max (6 * (mesh : ℤ)) movie) + 1
  have hGuard : 0 < guard ∧ wall ≤ guard ∧ carrier ≤ guard ∧ pair ≤ guard := by dsimp [guard]; omega
  have hWidth : 0 < width ∧ ((bound + (mesh : ℕ) : ℕ) : ℤ) ≤ width ∧ column ≤ width ∧
      escape ≤ width ∧ spine ≤ width ∧ lateral < width ∧ backbone ≤ width := by dsimp [width]; omega
  have hHeight : 0 < height ∧ 6 * (mesh : ℤ) ≤ height ∧ movie ≤ height := by dsimp [height]; omega
  refine ⟨guard, width, height, hGuard.1, hWidth.1, hHeight.1, ?_⟩
  intro κ ι _ ambient physical J R normal own hN hK hAmbient hInside hPositive hBound hLower hUpper
    hRodWidth hCarrier hPair lo hi phase hLo hHi hLoPhase hHiPhase hCapLo hCapHi hSpan
  obtain ⟨room, lower, upper, G, hStrictLo, hStrictHi, hCuts⟩ :=
    exists_coarseRawWholeFingerRooms_period ambient physical mesh normalPeriod hPeriod bound capDepth lo hi phase
      (fun j => hWidth.2.1.trans (hAmbient j)) hInside hPositive hBound
      (fun i j => (hLower i j).imp id (hGuard.2.1.trans))
      (fun i j => (hUpper i j).imp id (hGuard.2.1.trans))
      hLo hHi hLoPhase hHiPhase hCapLo hCapHi (hHeight.2.1.trans hSpan)
  obtain ⟨q, y, level, spineY, S, hYUpper⟩ := G.exists_selectedPlacement_gridMargin J R normal own N K gap mesh length
    hN hK hLength hRodWidth
    (fun j => hWidth.2.2.1.trans (hAmbient j.succ))
    (hWidth.2.2.2.1.trans (hAmbient 2))
    (hWidth.2.2.2.2.1.trans (hAmbient 2))
    (fun i r hr hri => (hCarrier i r hr hri).weaken_gap hGuard.2.2.1)
    (fun i k hik => (hPair hik).weaken_gap hGuard.2.2.2)
    (hHeight.2.2.trans hSpan)
  exact ⟨room, lower, upper, q, y, level, spineY, G, S, hYUpper, hStrictLo, hStrictHi, hCuts,
    (fun j => hWidth.2.2.2.2.2.1.trans_le (hAmbient j.succ)),
    (fun j => hWidth.2.2.2.2.2.2.trans (hAmbient j.succ))⟩

end ContinuousRectangleTilings
