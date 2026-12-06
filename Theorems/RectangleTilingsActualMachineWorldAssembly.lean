import Theorems.RectangleTilingsStationaryMachineColumns
import Theorems.RectangleTilingsUnaryCollectorMiddle

/-! Both outer machine pieces retain the original stationary columns
and the genuinely parked lanes already joined to the outside stages. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

theorem positive_splitMachine_from_literal_residuals
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (hM : ∀ V ∈ P, (V movie : ℕ) ∣ (M : ℕ))
    (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middle) (hLen : 0 < H + middle + H)
    (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (streams : Finset (Site 4)) (parkedL parkedR : Finset (Site 3)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let phys := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let U := X.parts.middleInput
    let free := base \ U.footprintSupport
    let world := W.wrappedPhysical ∪ streams
    let bootTime := S.time.lo
    let closeTime := S.time.lo + ((H + middle : ℕ) : ℤ)
    let first := extrudedRegion movie bootTime H base
    let last := extrudedRegion movie closeTime H base
    room.finsetCells ⊆ base →
    U.footprintSupport ⊆ base →
    Disjoint world (extrudedRegion movie (S.time.lo + (H : ℤ)) middle U.footprintSupport) →
    (∀ p ∈ U.carriers, U.height p + ArrayBoundary.incrementSelected (movie := movie) X.parts.updated p ≤ middle) →
    phys ∪ parkedL ⊆ base \ room.finsetCells → phys ∪ parkedR ⊆ base \ room.finsetCells →
    streams ∩ first = X.forward ∪ extrudedRegion movie bootTime H parkedL →
    streams ∩ last = X.backward ∪ extrudedRegion movie closeTime H parkedR →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ parkedL) ∪ room.finsetCells)) →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ parkedR) ∪ room.finsetCells)) →
    FiniteRegionTiling P (extrudedRegion movie T.left.lower T.left.width free \ world) →
    FiniteRegionTiling P (extrudedRegion movie T.left.upper center free \ world) →
    FiniteRegionTiling P (extrudedRegion movie T.right.lower T.right.width free \ world) →
    PositiveArrayStage base X.input X.output
      (world ∩ extrudedRegion movie S.time.lo (H + middle + H) base) S.time.lo (H + middle + H) := by
  intro base phys U free world bootTime closeTime first last hRoom hTracks hAway hFit hSafeL hSafeR
    hReadL hReadR hExtL hExtR hT₁ hT₂ hT₃
  let exteriorL := extrudedRegion movie bootTime H (phys ∪ parkedL)
  let exteriorR := extrudedRegion movie closeTime H (phys ∪ parkedR)
  have hMid := X.compose_unaryCollector_middle T base world hM hMiddle hTracks hAway hFit hT₁ hT₂ hT₃
  have hDurationL : bootTime + (H : ℤ) ≤ S.time.lo + ((H + middle + H : ℕ) : ℤ) := by
    dsimp only [bootTime]
    push_cast
    omega
  have hDurationR : closeTime + (H : ℤ) ≤ S.time.lo + ((H + middle + H : ℕ) : ℤ) := by
    dsimp only [closeTime]
    push_cast
    omega
  have hStartR : S.time.lo ≤ closeTime := le_add_of_nonneg_right (Int.natCast_nonneg _)
  obtain ⟨_, hStationary⟩ := W.stationary_machine_columns hLen hRaw hZero
  have hFirst : W.wrappedPhysical ∩ first = extrudedRegion movie bootTime H phys :=
    hStationary bootTime H le_rfl hDurationL
  have hLast : W.wrappedPhysical ∩ last = extrudedRegion movie closeTime H phys :=
    hStationary closeTime H hStartR hDurationR
  have hSubset (t : ℤ) (lanes : Finset (Site 3)) (hSub : phys ∪ lanes ⊆ base \ room.finsetCells) :
      extrudedRegion movie t H (phys ∪ lanes) ⊆ extrudedRegion movie t H (base \ room.finsetCells) := by
    intro u hu
    obtain ⟨hl, hh, hb⟩ := (mem_extrudedRegion _ _ _ _ u).mp hu
    exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨hl, hh, hSub hb⟩
  have hFill (t : ℤ) (lanes : Finset (Site 3))
      (hExt : FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ lanes) ∪ room.finsetCells))) :
      FiniteRegionTiling P (extrudedRegion movie t H (base \ room.finsetCells) \
        extrudedRegion movie t H (phys ∪ lanes)) := by
    have hEq : extrudedRegion movie t H (base \ ((phys ∪ lanes) ∪ room.finsetCells)) =
        extrudedRegion movie t H (base \ room.finsetCells) \ extrudedRegion movie t H (phys ∪ lanes) := by
      ext u
      simp only [mem_extrudedRegion, Finset.mem_sdiff, Finset.mem_union]
      tauto
    exact hEq ▸ hExt.extruded movie t H (fun V hV => (hM V hV).trans hH)
  have hRead (t : ℤ) (lanes : Finset (Site 3)) (ports : Finset (Site 4))
      (hp : W.wrappedPhysical ∩ extrudedRegion movie t H base = extrudedRegion movie t H phys)
      (hs : streams ∩ extrudedRegion movie t H base = ports ∪ extrudedRegion movie t H lanes) :
      ports ∪ extrudedRegion movie t H (phys ∪ lanes) = world ∩ extrudedRegion movie t H base := by
    rw [show world = W.wrappedPhysical ∪ streams from rfl, Finset.union_inter_distrib_right, hp, hs]
    ext u
    simp only [mem_extrudedRegion, Finset.mem_union]
    tauto
  exact X.compose_literal_middle base world exteriorL exteriorR hRoom hM hH hMiddle
    (hSubset bootTime parkedL hSafeL) (hSubset closeTime parkedR hSafeR)
    (hFill bootTime parkedL hExtL) (hFill closeTime parkedR hExtR)
    (hRead bootTime parkedL X.forward hFirst hReadL) (hRead closeTime parkedR X.backward hLast hReadR) hMid

end ContinuousRectangleTilings.ScheduledMovieRealization
