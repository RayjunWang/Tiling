import Theorems.RectangleTilingsUpperCapParkingReadback
import Theorems.RectangleTilingsCausalOutsideParkedGeometry
import Theorems.RectangleTilingsUnaryParkingAssembly
import Theorems.RectangleTilingsAuxiliaryNormalWallSplit

/-! The literal cap outlets carry the collector geometry to the actual
retimed clips in their fixed parking addresses. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization.UpperCapMachineOutput

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {T : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X T regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)

theorem actualCapOutletGeometry
    {cutoff minimum phasePad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
    (hPos : 0 < pad) (hRod : rodMinimum ≤ aperture) (hShort : max cutoff minimum ≤ aperture)
    (hRaw : aperture + (M : ℕ) ≤ rawBound)
    (hPad : max (max rodMinimum rodClearance) (max cutoff (phasePad + (M : ℕ))) ≤ pad)
    (hGuard : (rodClearance : ℤ) ≤ guard) (hWidth : exteriorMinimum ≤ pad)
    (hFar : ∀ p, let c := Z.ports.orientedParkingClip p
      (sourceGuard : ℤ) ≤ c.footprint.lower c.normal - (projectedLatticeBox A movie).lower c.normal ∨
      (sourceGuard : ℤ) ≤ (projectedLatticeBox A movie).upper c.normal - c.footprint.upper c.normal) :
    ∀ p, OutsidePortGeometry (projectedLatticeBox A movie) (Z.ports.orientedParkingClip p)
      cutoff minimum phasePad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum := by
  have hRodPad := ((le_max_left _ _).trans (le_max_left _ _)).trans hPad
  have hRodWall := ((le_max_right _ _).trans (le_max_left _ _)).trans hPad
  have hContactPad := ((le_max_right _ _).trans (le_max_right _ _)).trans hPad
  have hGuard0 : (0 : ℤ) ≤ guard := (Int.natCast_nonneg rodClearance).trans hGuard
  obtain ⟨hNest, hMin, hTouch, hShorts, hTrans, hWalls, hSpan, _⟩ :=
    Z.oriented_parking_geometry rodMinimum (max cutoff minimum) rawBound rodClearance phasePad 0
      hRod hShort hRaw hRodPad hContactPad hRodWall hGuard hGuard0 hPos
  intro p
  let clip := Z.ports.orientedParkingClip p
  have hN := Z.ports.clipNormal_eq p
  have hNormal := (Z.normal_far p clip.normal hN).1
  have hW := Z.normal_wall p clip.normal hN
  have hPos' : clip.footprint.lower clip.normal < clip.footprint.upper clip.normal :=
    lt_of_sub_pos ((Int.ofNat_lt.mpr hPos).trans_le hNormal)
  have hWall := Int.ofNat_le.mpr ((le_max_right _ _).trans hPad)
  exact ⟨⟨hPos', fun j hj => by simpa only [min_self] using hShorts p j hj,
    ⟨hW.1.imp_right (hWall.trans ·), hW.2.imp_right (hWall.trans ·)⟩, hFar p⟩,
    ⟨hNest p, hMin p, fun j hj => (hShorts p j hj).2, hTrans p, hWalls p, hSpan p⟩,
    (Int.ofNat_le.mpr hWidth).trans hNormal, hTouch p⟩

end ScheduledMovieRealization.UpperCapMachineOutput

namespace FixedRunParking.UnaryParkingConnectors

theorem reflectedRetimed_outsideGeometry {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
    {R : FixedRunParking M movie ambient I source J obstacle gap margin}
    {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {arrival : ℤ} {minWidth : ℕ}
    (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth)
    {cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
    (stock : ∀ p : ↥I, OutsidePortGeometry ambient (source p.val)
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (hMargin : rodClearance ≤ margin) (Y : ↥I → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (D.Y p).outgoing) (p : ↥I) :
    OutsidePortGeometry ambient ((Y p).reflect 0).outgoing
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum := by
  have hFoot : ((Y p).reflect 0).outgoing.footprint = (R.parked p.val).footprint := by
    change (Y p).outgoing.footprint = _
    rw [hOut p, D.Yfoot p]
  have hAxis : ((Y p).reflect 0).outgoing.normal = (source p.val).normal := by
    change (Y p).outgoing.normal = _
    rw [hOut p, D.departingExact p]
    rfl
  refine (stock p).transport (R.shift p.val) (R.normal_fixed p.val p.property) hAxis hFoot ?_ ?_
  · rw [hFoot]
    exact R.nested p.val p.property
  · intro j hj
    have hj' : j ≠ (source p.val).normal := hAxis ▸ hj
    obtain ⟨hl, hu⟩ := R.transverse_margin p.val p.property j hj'
    rw [hFoot]
    have hm := Int.ofNat_le.mpr hMargin
    change ambient.lower j + (margin : ℤ) ≤ (R.parked p.val).footprint.lower j at hl
    change (R.parked p.val).footprint.upper j + (margin : ℤ) ≤ ambient.upper j at hu
    exact ⟨by omega, by omega⟩

end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings
