import Theorems.RectangleTilingsRecodingFaceFamily
import Theorems.RectangleTilingsLiteralMoviePortPhaseData

/-! Read the exact normal intervals of movie clips into the phase processor. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section

namespace ContinuousRectangleTilings

/-- A straight clip with a literal period-divisible interval in a
non-movie direction. Movie height and position can vary freely. -/
structure PeriodicMovieClip (M : ℕ+) (movie : Fin 4) where
  footprint : HalfOpenLatticeBox 3
  normal : Fin 3
  ordered : ∀ j, footprint.lower j ≤ footprint.upper j
  periodic : (M : ℤ) ∣ footprint.upper normal - footprint.lower normal
  start : ℤ
  width : ℕ

namespace PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

def box (C : PeriodicMovieClip M movie) : HalfOpenLatticeBox 4 :=
  extrudedBox movie C.start C.width C.footprint

def axis (C : PeriodicMovieClip M movie) : Fin 4 := movie.succAbove C.normal

def normalStart (C : PeriodicMovieClip M movie) : ℤ := C.footprint.lower C.normal

def normalLength (C : PeriodicMovieClip M movie) : ℕ :=
  (C.footprint.upper C.normal - C.normalStart).toNat

def crossSection (C : PeriodicMovieClip M movie) : Finset (Site 3) :=
  (projectedLatticeBox C.box C.axis).finsetCells

theorem normalLength_cast (C : PeriodicMovieClip M movie) :
    (C.normalLength : ℤ) = C.footprint.upper C.normal - C.normalStart :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (C.ordered C.normal))

theorem normalLength_dvd (C : PeriodicMovieClip M movie) : (M : ℕ) ∣ C.normalLength := by
  apply Int.natCast_dvd_natCast.mp
  rw [C.normalLength_cast]
  exact C.periodic

theorem normalReadback (C : PeriodicMovieClip M movie) :
    extrudedRegion C.axis C.normalStart C.normalLength C.crossSection =
      extrudedRegion movie C.start C.width C.footprint.finsetCells := by
  rw [crossSection, extrudedRegion_box, extrudedRegion_box]
  apply congrArg HalfOpenLatticeBox.finsetCells
  change extrudedBox C.axis C.normalStart C.normalLength (projectedLatticeBox C.box C.axis) = C.box
  apply extrudedBox_projected_eq_of_normal_endpoints
  · simp only [box, axis, normalStart, extrudedBox_transverse_lower]
  · rw [C.normalLength_cast]
    simp only [box, axis, normalStart, extrudedBox_transverse_upper, add_sub_cancel]

/-- A family of clips can be read in the actual normal direction at each
level and phase, while retaining its original movie cell sets exactly. -/
theorem phaseSlice_neutral {P : Finset (Box 4)} {ι : Type*} (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (I : Finset ι)
    (C : ι → PeriodicMovieClip M movie)
    (hApart : (I : Set ι).PairwiseDisjoint fun p =>
      extrudedRegion movie (C p).start (C p).width (C p).footprint.finsetCells)
    (hZero : finiteRegionCharge P (I.biUnion fun p =>
      extrudedRegion movie (C p).start (C p).width (C p).footprint.finsetCells) = 0)
    (axis : Fin 4) (phase level : ℤ) :
    let group := I.filter (fun p => (C p).axis = axis ∧ (C p).normalStart ≡ phase [ZMOD (M : ℤ)])
    let active := group.filter (fun p => (C p).normalStart ≤ level ∧ level < (C p).normalStart + ((C p).normalLength : ℤ))
    finiteRegionCharge (deleteAxisPalette P axis) (active.biUnion fun p => (C p).crossSection) = 0 := by
  apply hP.disjoint_streams_phase_union_charge_zero M hM I (fun p => (C p).axis)
    (fun p => (C p).normalStart) (fun p => (C p).normalLength) (fun p => (C p).crossSection)
    (fun p _ => (C p).normalLength_dvd) _ _ axis phase level
  · simpa only [normalReadback] using hApart
  · simpa only [normalReadback] using hZero

end PeriodicMovieClip
end ContinuousRectangleTilings
