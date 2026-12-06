import Theorems.RectangleTilingsUnifiedOutsideStock
import Theorems.RectangleTilingsActualDirectionalPrepared

/-! Raw outlets carry one inventory certificate. Each consumer reads its
own lower thresholds while retaining the selected original footprint. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan

open ProjectedArray

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  (L : ActualDirectionalMoviePlan U R K B0)

def stockRodMinimum (U : ActualDirectionalMovieStartup P M movie) (bankMinimum : ℕ) : ℕ :=
  max bankMinimum (max U.cap.rodMinimum U.machine.rodMinimum)

def stockRodClearance (U : ActualDirectionalMovieStartup P M movie) (bankMinimum : ℕ) : ℕ :=
  max bankMinimum (max U.cap.clearance U.machine.clearance)

def sourceStock (bankMinimum : ℕ) (A : HalfOpenLatticeBox 3) (clip : PeriodicMovieClip M movie) : Prop :=
  OutsidePortGeometry A clip U.cutoff U.machine.terminalWidth U.cap.phasePad U.machine.rawBound
    L.machine.budget.numerics.sourceGuard (stockRodMinimum U bankMinimum)
    (stockRodClearance U bankMinimum) U.machine.exteriorMinimum

theorem sourceStock_for_machine {bankMinimum : ℕ} {A : HalfOpenLatticeBox 3} {clip : PeriodicMovieClip M movie}
    (G : L.sourceStock bankMinimum A clip) :
    OutsidePortGeometry A clip U.cutoff U.machine.terminalWidth U.machine.phasePad U.machine.rawBound
      L.machine.budget.numerics.sourceGuard U.machine.rodMinimum U.machine.clearance U.machine.exteriorMinimum :=
  G.weaken_thresholds le_rfl U.cap_pad le_rfl le_rfl
    ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) le_rfl

theorem sourceStock_for_collar {bankMinimum : ℕ} {A : HalfOpenLatticeBox 3} {clip : PeriodicMovieClip M movie}
    (hRaw : U.machine.rawBound ≤ U.cap.rawBound) (G : L.sourceStock bankMinimum A clip) :
    StationaryUnaryRod A clip U.cap.rodMinimum U.cap.rawBound U.cap.clearance :=
  G.rod.weaken_thresholds ((le_max_left _ _).trans (le_max_right _ _)) hRaw
    ((le_max_left _ _).trans (le_max_right _ _))

theorem sourceStock_for_collar_contact {bankMinimum : ℕ}
    {A : HalfOpenLatticeBox 3} {clip : PeriodicMovieClip M movie}
    (G : L.sourceStock bankMinimum A clip) :
    clip.footprint.NormalContactWidth A clip.normal (U.cap.phasePad + (M : ℕ)) :=
  G.normal_contact

theorem sourceStock_of_unaryBatch {bankMinimum : ℕ} {A : HalfOpenLatticeBox 3} {ν : Type}
    {clips : ν → PeriodicMovieClip M movie} {minPort sep : ℕ}
    (G : StationaryUnaryBatchGeometry A clips (stockRodMinimum U bankMinimum) U.machine.rawBound
      (stockRodClearance U bankMinimum) U.cap.phasePad minPort sep L.machine.budget.numerics.sourceGuard)
    (hPort : max U.cutoff U.machine.terminalWidth ≤ minPort)
    (hWall : max U.cutoff (U.cap.phasePad + (M : ℕ)) ≤ stockRodClearance U bankMinimum)
    (hNormal : ∀ p, (U.machine.exteriorMinimum : ℤ) ≤
      (clips p).footprint.upper (clips p).normal - (clips p).footprint.lower (clips p).normal) (p : ν) :
    L.sourceStock bankMinimum A (clips p) :=
  G.outsidePortGeometry (U.cap_rod_pos.trans_le ((le_max_left _ _).trans (le_max_right _ _)))
    hPort hWall hNormal p

end ContinuousRectangleTilings.ActualDirectionalMoviePlan
