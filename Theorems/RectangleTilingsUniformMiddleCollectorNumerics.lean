import Theorems.RectangleTilingsMiddleCollectorScaleSelection
import Theorems.RectangleTilingsActiveConstructedTwoEndedCollector

/-! The scalar middle-collector budget is chosen from the actual finite target
budgets before source clearances and ambient size. The raw normal cutoff and
phase pad remain early; only transverse room and the one far normal endpoint
use the late source guard. Native spine solvers are constructed uniformly. -/

set_option autoImplicit false
set_option maxHeartbeats 15000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

def middleCollectorNativeCount (physicalCount : ℕ) : ℕ :=
  8 * (physicalCount + 8) + 1 + physicalCount + 32

def middleCollectorLoss (cutoff M fine pad : ℕ) : ℕ :=
  cutoff + 3 * fine + 2 * (pad + M) + (cutoff + M) + M * (cutoff + 1)

structure MiddleCollectorNumerics (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (cutoff oldBound pad physicalBound rawBound physicalCount sourceCount spineMinimum capMinimum : ℕ)
    (cellSize meshSize oldClear : Fin 3 → ℕ) where
  fine : ℕ+
  loss : ℕ
  earlyGap : ℕ
  registeredGap : ℕ
  sourceGuard : ℕ
  movieMinimum : ℕ
  ambientMinimum : ℕ
  guard : ℤ
  width : ℤ
  normalSize : ℤ
  guard_positive : 0 < guard
  width_positive : 0 < width
  normal_positive : 0 < normalSize
  loss_eq : loss = middleCollectorLoss cutoff M fine pad
  fine_period : (M : ℕ) ∣ (fine : ℕ)
  fine_cell : ∀ axis, cellSize axis ∣ (fine : ℕ) ∧ 4 * cellSize axis ≤ (fine : ℕ)
  gap : ∀ axis, 3 * meshSize axis + 3 * cellSize axis + 1 + oldClear axis ≤ earlyGap
  registered_guard : guard ≤ (registeredGap : ℤ)
  registered_clip : ∀ axis,
    3 * meshSize axis + 6 * cellSize axis + 1 + oldClear axis ≤ registeredGap
  source_positive : 0 < sourceGuard
  source_pair : ∀ axis, 6 * cellSize axis + 1 + loss + loss ≤ sourceGuard
  source_same_face : ∀ axis,
    6 * meshSize axis + 6 * cellSize axis + 1 + oldClear axis + oldClear axis ≤ sourceGuard
  source_registry : registeredGap + loss ≤ sourceGuard
  source_short_wall : 3 * (fine : ℕ) + earlyGap + loss ≤ sourceGuard
  source_far : cutoff + 3 * (fine : ℕ) ≤ sourceGuard
  source_physical : guard ≤ (sourceGuard : ℤ)
  movie_positive : 0 < movieMinimum
  movie_height : ∀ axis, 2 * meshSize axis + 6 * cellSize axis + 1 ≤ movieMinimum
  lateral : ∀ axis, 5 * meshSize axis + 8 * cellSize axis ≤ ambientMinimum
  fine_room : (fine : ℕ) ≤ ambientMinimum
  transverse_room : width ≤ (ambientMinimum : ℤ)
  normal_room : 2 * ((pad : ℤ) + (M : ℤ)) + normalSize ≤ (ambientMinimum : ℤ)
  entering_room : 2 * ((pad : ℤ) + (M : ℤ)) +
    2 * (((M : ℕ) * (cutoff + 1) : ℕ) : ℤ) ≤ (ambientMinimum : ℤ)
  cap_room : 2 * ((pad : ℤ) + (M : ℤ)) < (ambientMinimum : ℤ)
  solve : ∀ axis, ProjectedPhaseSpineAt (phaseNativePalette P movie axis) M fine spineMinimum capMinimum
    physicalBound (max (rawBound + loss + loss) oldBound) (pad + (M : ℕ)) physicalCount (2 * sourceCount)
    earlyGap guard width normalSize

theorem TwoAxisCondition.exists_uniformMiddleCollectorNumerics_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum fineMinimum : ℕ, 0 < capMinimum ∧ 0 < fineMinimum ∧
    ∀ (cutoff oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ)
      (cellSize meshSize oldClear : Fin 3 → ℕ),
    (∀ axis, 0 < cellSize axis) → capMinimum ≤ pad →
    Nonempty (MiddleCollectorNumerics P M movie cutoff oldBound pad physicalBound rawBound physicalCount
      sourceCount minimum capMinimum cellSize meshSize oldClear) := by
  obtain ⟨D, hD, start⟩ := hP.exists_uniformPhaseSpines_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨minimum, hMinimum, baseline⟩ := start M hM hDM
  refine ⟨minimum, hMinimum, ?_⟩
  intro a ha haM
  obtain ⟨capMinimum, fineMinimum, hCap, hFineMin, select⟩ := baseline a ha haM
  refine ⟨capMinimum, fineMinimum, hCap, hFineMin, ?_⟩
  intro cutoff oldBound pad physicalBound rawBound physicalCount sourceCount cellSize meshSize oldClear hCell _hPad
  obtain ⟨fine, hFine, hFineM, hFineC⟩ := exists_commonCollectorFine M fineMinimum cellSize hCell
  let loss := middleCollectorLoss cutoff M fine pad
  let earlyGap := (Finset.univ.sup fun axis => 3 * meshSize axis + 3 * cellSize axis + 1 + oldClear axis) + 1
  have hGap (axis : Fin 3) : 3 * meshSize axis + 3 * cellSize axis + 1 + oldClear axis ≤ earlyGap :=
    (Finset.le_sup (f := fun axis => 3 * meshSize axis + 3 * cellSize axis + 1 + oldClear axis)
      (Finset.mem_univ axis)).trans (Nat.le_succ _)
  obtain ⟨guard, width, normalSize, hGuard, hWidth, hNormal, solve⟩ :=
    select fine physicalBound (max (rawBound + loss + loss) oldBound) (pad + (M : ℕ)) physicalCount
      (2 * sourceCount) earlyGap hFine hFineM
  let registeredClip := Finset.univ.sup fun axis => 3 * meshSize axis + 6 * cellSize axis + 1 + oldClear axis
  let registeredGap := guard.toNat + registeredClip + 1
  have hReg (axis : Fin 3) : 3 * meshSize axis + 6 * cellSize axis + 1 + oldClear axis ≤ registeredClip :=
    Finset.le_sup (f := fun axis => 3 * meshSize axis + 6 * cellSize axis + 1 + oldClear axis) (Finset.mem_univ axis)
  let pair := Finset.univ.sup fun axis => 6 * cellSize axis + 1 + loss + loss
  let sameFace := Finset.univ.sup fun axis =>
    6 * meshSize axis + 6 * cellSize axis + 1 + oldClear axis + oldClear axis
  let sourceGuard := pair + sameFace + (registeredGap + loss) + (3 * (fine : ℕ) + earlyGap + loss) +
    (cutoff + 3 * (fine : ℕ)) + guard.toNat + 1
  have hPair (axis : Fin 3) : 6 * cellSize axis + 1 + loss + loss ≤ pair :=
    Finset.le_sup (f := fun axis => 6 * cellSize axis + 1 + loss + loss) (Finset.mem_univ axis)
  have hFace (axis : Fin 3) :
      6 * meshSize axis + 6 * cellSize axis + 1 + oldClear axis + oldClear axis ≤ sameFace :=
    Finset.le_sup (f := fun axis => 6 * meshSize axis + 6 * cellSize axis + 1 + oldClear axis + oldClear axis)
      (Finset.mem_univ axis)
  let movieMinimum := (Finset.univ.sup fun axis => 2 * meshSize axis + 6 * cellSize axis + 1) + 1
  have hMovie (axis : Fin 3) : 2 * meshSize axis + 6 * cellSize axis + 1 ≤ movieMinimum :=
    (Finset.le_sup (f := fun axis => 2 * meshSize axis + 6 * cellSize axis + 1)
      (Finset.mem_univ axis)).trans (Nat.le_succ _)
  let lateral := Finset.univ.sup fun axis => 5 * meshSize axis + 8 * cellSize axis
  have hLat (axis : Fin 3) : 5 * meshSize axis + 8 * cellSize axis ≤ lateral :=
    Finset.le_sup (f := fun axis => 5 * meshSize axis + 8 * cellSize axis) (Finset.mem_univ axis)
  let ambientMinimum := (fine : ℕ) + lateral + width.toNat + 2 * (pad + (M : ℕ)) +
    normalSize.toNat + 2 * ((M : ℕ) * (cutoff + 1)) + 1
  have hGuardCast : guard ≤ (guard.toNat : ℤ) := by omega
  have hWidthCast : width ≤ (width.toNat : ℤ) := by omega
  have hNormalCast : normalSize ≤ (normalSize.toNat : ℤ) := by omega
  refine ⟨{
    fine := fine
    loss := loss
    earlyGap := earlyGap
    registeredGap := registeredGap
    sourceGuard := sourceGuard
    movieMinimum := movieMinimum
    ambientMinimum := ambientMinimum
    guard := guard
    width := width
    normalSize := normalSize
    guard_positive := hGuard
    width_positive := hWidth
    normal_positive := hNormal
    loss_eq := rfl
    fine_period := hFineM
    fine_cell := hFineC
    gap := hGap
    registered_guard := ?_
    registered_clip := ?_
    source_positive := by dsimp only [sourceGuard]; omega
    source_pair := fun axis => by have h := hPair axis; dsimp only [sourceGuard]; omega
    source_same_face := fun axis => by have h := hFace axis; dsimp only [sourceGuard]; omega
    source_registry := by dsimp only [sourceGuard]; omega
    source_short_wall := by dsimp only [sourceGuard]; omega
    source_far := by dsimp only [sourceGuard]; omega
    source_physical := ?_
    movie_positive := by dsimp only [movieMinimum]; omega
    movie_height := hMovie
    lateral := fun axis => by have h := hLat axis; dsimp only [ambientMinimum]; omega
    fine_room := by dsimp only [ambientMinimum]; omega
    transverse_room := ?_
    normal_room := ?_
    entering_room := ?_
    cap_room := ?_
    solve := solve }⟩
  · dsimp only [registeredGap]
    push_cast only [Nat.cast_add]
    omega
  · intro axis
    have h := hReg axis
    dsimp only [registeredGap]
    omega
  · dsimp only [sourceGuard]
    push_cast only [Nat.cast_add]
    omega
  · dsimp only [ambientMinimum]
    push_cast only [Nat.cast_add]
    omega
  · dsimp only [ambientMinimum]
    have hn : 2 * (pad + (M : ℕ)) + normalSize.toNat ≤ ambientMinimum := by
      dsimp only [ambientMinimum]
      omega
    have hz : 2 * ((pad : ℤ) + (M : ℤ)) + (normalSize.toNat : ℤ) ≤ (ambientMinimum : ℤ) := by
      exact_mod_cast hn
    dsimp only [ambientMinimum] at hz
    omega
  · have hn : 2 * (pad + (M : ℕ)) + 2 * ((M : ℕ) * (cutoff + 1)) ≤ ambientMinimum := by
      dsimp only [ambientMinimum]
      omega
    exact_mod_cast hn
  · have hn : 2 * (pad + (M : ℕ)) < ambientMinimum := by
      dsimp only [ambientMinimum]
      omega
    exact_mod_cast hn

end ContinuousRectangleTilings
