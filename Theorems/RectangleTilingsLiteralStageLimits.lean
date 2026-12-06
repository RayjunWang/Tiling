import Theorems.RectangleTilingsLiteralCohortArrayStage

/-! Common stream bounds for independently compiled pieces of a movie band. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- Increase only the numerical limits. Literal boxes and stream
indices remain identical, so a common cutoff can be used in one stage. -/
def ProjectedArray.LiteralMoviePorts.widenLimits {M : ℕ+} {movie : Fin 4} {face : ℤ}
    {upper bound upper' bound' : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (S : LiteralMoviePorts M movie face upper bound forward U)
    (hUpper : upper ≤ upper') (hCount : bound ≤ bound') :
    LiteralMoviePorts M movie face upper' bound' forward U where
  count := S.count
  count_le := S.count_le.trans hCount
  box := S.box
  normal := S.normal
  normal_ne := S.normal_ne
  normal_pos := S.normal_pos
  periodic := S.periodic
  transverse := fun t j h => ⟨(S.transverse t j h).1,
    (S.transverse t j h).2.trans (Int.ofNat_le.mpr hUpper)⟩
  on_face := S.on_face
  disjoint := S.disjoint
  cover := S.cover

/-- The positive stage certificate retains its literal readback under
a common structural stream limit. -/
def LiteralCohortStageCertificate.widenLimits {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound upper' bound' height : ℕ} {start cut : ℤ}
    {arena input : Finset (Site 3)} {n : ℕ} {a : Fin n → Atom P}
    (C : LiteralCohortStageCertificate P M movie scale upper bound start cut height arena input a)
    (hUpper : upper ≤ upper') (hCount : bound ≤ bound') :
    LiteralCohortStageCertificate P M movie scale upper' bound' start cut height arena input a where
  cutFits := C.cutFits
  inputFits := C.inputFits
  arrayFits := C.arrayFits
  arrayHeight := C.arrayHeight
  arrayDisjoint := C.arrayDisjoint
  ports := C.ports
  streams := C.streams.widenLimits hUpper hCount
  portsContained := C.portsContained
  positive := C.positive

end ContinuousRectangleTilings
