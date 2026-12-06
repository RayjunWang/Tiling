import Theorems.RectangleTilingsLiteralMoviePortFootprints
import Theorems.RectangleTilingsStreamPhaseBalance

/-! Phase-resolved charge of the actual outgoing rectangles. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {face : ℤ}
variable {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}

def normalStart (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) : ℤ :=
  (S.box p).lower (S.normal p)

def normalLength (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) : ℕ :=
  ((S.box p).upper (S.normal p) - S.normalStart p).toNat

def sectionInNormal (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    Finset (Site 3) := (projectedLatticeBox (S.box p) (S.normal p)).finsetCells

theorem normalLength_cast (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    (S.normalLength p : ℤ) = (S.box p).upper (S.normal p) - S.normalStart p :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (S.normal_pos p).le)

theorem normalLength_dvd (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    (M : ℕ) ∣ S.normalLength p := by
  apply Int.natCast_dvd_natCast.mp
  rw [S.normalLength_cast]
  exact S.periodic p

theorem normalExtrusion_readback (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    extrudedRegion (S.normal p) (S.normalStart p) (S.normalLength p) (S.sectionInNormal p) =
      (S.box p).finsetCells := by
  rw [sectionInNormal, extrudedRegion_box]
  apply congrArg HalfOpenLatticeBox.finsetCells
  apply extrudedBox_projected_eq_of_normal_endpoints
  · rfl
  · rw [S.normalLength_cast]
    ring

/-- Split the actual neutral port union by direction and absolute normal
residue. Only ports covering the given literal slice enter its charge. -/
theorem phaseSlice_neutral (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (S : LiteralMoviePorts M movie face upper bound forward U)
    (hZero : finiteRegionCharge P U = 0) (j : Fin 4) (phase level : ℤ) :
    let group := (Finset.univ : Finset (Fin S.count)).filter (fun p =>
      S.normal p = j ∧ S.normalStart p ≡ phase [ZMOD (M : ℤ)])
    let active := group.filter (fun p => S.normalStart p ≤ level ∧ level < S.normalStart p + (S.normalLength p : ℤ))
    finiteRegionCharge (deleteAxisPalette P j) (active.biUnion S.sectionInNormal) = 0 := by
  classical
  let I : Finset (Fin S.count) := Finset.univ
  have hApart : (I : Set (Fin S.count)).PairwiseDisjoint (fun p =>
      extrudedRegion (S.normal p) (S.normalStart p) (S.normalLength p) (S.sectionInNormal p)) := by
    intro p _ q _ h
    change Disjoint (extrudedRegion (S.normal p) (S.normalStart p) (S.normalLength p) (S.sectionInNormal p))
      (extrudedRegion (S.normal q) (S.normalStart q) (S.normalLength q) (S.sectionInNormal q))
    rw [S.normalExtrusion_readback, S.normalExtrusion_readback]
    exact S.disjoint h
  have hCover : (I.biUnion fun p =>
      extrudedRegion (S.normal p) (S.normalStart p) (S.normalLength p) (S.sectionInNormal p)) = U := by
    simp only [S.normalExtrusion_readback]
    exact S.cover
  exact hP.disjoint_streams_phase_union_charge_zero M hM I S.normal S.normalStart S.normalLength S.sectionInNormal
    (fun p _ => S.normalLength_dvd p) hApart (hCover.symm ▸ hZero) j phase level

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

