import Theorems.RectangleTilingsMachineStationaryExterior
import Theorems.RectangleTilingsCanonicalWholeInventoryFinish

/-! Compose the three actual central time pieces and retain the original
machine array keys and the literal whole-channel reserve at every seam. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.FixedOutsideSplitArrayMachine

open scoped Classical

theorem compose_literal_middle {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
    {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale} {start : ℤ} {H mid : ℕ}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R start H mid)
    (base : Finset (Site 3)) (world birthExterior deathExterior : Finset (Site 4))
    (hRoom : room.finsetCells ⊆ base)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ)) (hH : (M : ℕ) ∣ H) (hMid : (M : ℕ) ∣ mid) :
    let birth := extrudedRegion movie start H base
    let middle := extrudedRegion movie (start + (H : ℤ)) mid base
    let final := extrudedRegion movie (start + ((H + mid : ℕ) : ℤ)) H base
    birthExterior ⊆ extrudedRegion movie start H (base \ room.finsetCells) →
    deathExterior ⊆ extrudedRegion movie (start + ((H + mid : ℕ) : ℤ)) H (base \ room.finsetCells) →
    FiniteRegionTiling P (extrudedRegion movie start H (base \ room.finsetCells) \ birthExterior) →
    FiniteRegionTiling P (extrudedRegion movie (start + ((H + mid : ℕ) : ℤ)) H
      (base \ room.finsetCells) \ deathExterior) →
    X.forward ∪ birthExterior = world ∩ birth → X.backward ∪ deathExterior = world ∩ final →
    PositiveArrayStage base X.parts.middleInput
      (X.parts.middleInput.upwardBy (ArrayBoundary.incrementSelected (movie := movie) X.parts.updated))
      (world ∩ middle) (start + (H : ℤ)) mid →
    PositiveArrayStage base X.input X.output (world ∩ extrudedRegion movie start (H + mid + H) base)
      start (H + mid + H) := by
  intro birth middle final hSubL hSubR hFillL hFillR hReadL hReadR hMiddle
  have first := X.parts.birthStage.extend_to_exterior hRoom hSubL hFillL
  have last := X.parts.deathStage.extend_to_exterior hRoom hSubR hFillR
  rw [hReadL] at first
  rw [hReadR] at last
  have hJoin := first.append_parallelMovie hMiddle last hM hH hMid X.parts.birthJoin X.parts.deathJoin
  rw [X.parts.output_eq] at hJoin
  have hSlabs : (birth ∪ middle) ∪ final = extrudedRegion movie start (H + mid + H) base := by
    change (extrudedRegion movie start H base ∪ extrudedRegion movie (start + (H : ℤ)) mid base) ∪
      extrudedRegion movie (start + ((H + mid : ℕ) : ℤ)) H base = _
    rw [(extrudedRegion_append movie base start H mid).2, (extrudedRegion_append movie base start (H + mid) H).2]
  have hWorld : ((world ∩ birth) ∪ (world ∩ middle)) ∪ (world ∩ final) =
      world ∩ extrudedRegion movie start (H + mid + H) base := by
    rw [← hSlabs]
    ext u
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  exact hWorld ▸ hJoin

end ContinuousRectangleTilings.ProjectedArray.FixedOutsideSplitArrayMachine
namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top H mid gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + mid + H) gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem finish_wholeSplitMachine {scale : ℕ}
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ)) (hBottom : (M : ℕ) ∣ bottom)
    (hH : (M : ℕ) ∣ H) (hMid : (M : ℕ) ∣ mid)
    (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    {L R : ArrayBoundary P movie scale} {room : HalfOpenLatticeBox 3}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H mid)
    {τ : Type} (J : Finset τ) (channel owned : τ → Finset (Site 4))
    (hInside : ∀ p ∈ J, channel p ⊆ A.finsetCells)
    (hOwner : ∀ p ∈ J, channel p ∩ W.wrappedPhysical = owned p)
    (hCover : J.biUnion owned = W.runChannels)
    (hPair : (J : Set τ).PairwiseDisjoint channel)
    (hPositive : ∀ p ∈ J, FiniteRegionTiling P (channel p)) :
    let streams := J.biUnion channel
    let base := (projectedLatticeBox A movie).finsetCells
    let world := W.wrappedPhysical ∪ streams
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      (world ∩ extrudedRegion movie (A.lower movie) S.leftHeight base) (A.lower movie) S.leftHeight →
    PositiveArrayStage base X.input X.output (world ∩ extrudedRegion movie S.time.lo (H + mid + H) base)
      S.time.lo (H + mid + H) →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      (world ∩ extrudedRegion movie S.outsideStart S.rightHeight base) S.outsideStart S.rightHeight →
    FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by
  intro streams base world hL hCenter hR
  exact W.finish_closedMovie_of_whole_channel_inventory hM hBottom (dvd_add (dvd_add hH hMid) hH) hRaw
    X.input L R X.output streams (Finset.biUnion_subset.mpr hInside)
    (W.wholeChannel_ownership_of_original_keys J channel owned hOwner hCover)
    hL hCenter hR X.input_join X.output_join (FiniteRegionTiling.biUnion J channel hPair hPositive)

end ContinuousRectangleTilings.ScheduledMovieRealization

