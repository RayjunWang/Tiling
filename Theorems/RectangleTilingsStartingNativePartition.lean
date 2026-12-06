import Theorems.RectangleTilingsStartingCollarStage
import Theorems.RectangleTilingsNativeRestoredPartition

/-! Exact projected partition for a native starting receiver. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Adding the two complete periodic cores to the original G terminal
recovers the full direct collar together with the two ordinary G pieces. -/
theorem StartingColumnCollar.gTerminal_union_directCore (C : StartingColumnCollar)
    (hY : C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1)
    (hZ : C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    C.original.gTerminal ∪ C.directCore = C.directBase ∪ C.remainingG := by
  rw [← C.directInput_union_remainingG hY hZ]
  calc
    (C.directInput ∪ C.remainingG) ∪ C.directCore =
        (C.directInput ∪ C.directCore) ∪ C.remainingG := by ac_rfl
    _ = C.directBase ∪ C.remainingG := by
      rw [directInput, Finset.sdiff_union_of_subset C.directCore_subset]

/-- The starting projected receiver omits the literal F terminal, complete
direct collar, and two remaining G pieces, as well as the ordinary periodic
native path core. -/
theorem FixedApertureBentExit.startingNativeExterior_eq_sdiff
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (lo hi : Site 3) (wing : ℕ) (z : ℤ) (fat : ℕ) (w u : Fin 2 → ℕ)
    (hT : 0 < T) (hFT : fat ≤ T) (hPad : fat ≤ pad) (hF : fat ≤ f 1)
    (hFL : f 0 + fat ≤ L 0) (hL : ∀ j, f j ≤ L j)
    (hLo : ∀ j, lo j ≤ 0) (hHi : ∀ j, (openCornerReach f L j : ℤ) ≤ hi j)
    (hZ : (f 2 : ℤ) ≤ z) (hY : f 1 + w 0 ≤ L 1) (hZ' : f 2 + w 1 ≤ L 2) :
    let anchor := openCornerAnchor F s
    let R := openCornerBox anchor s lo hi
    let level := physicalChartCut anchor s 2 z
    let before := nativeBeforeLanding R (s 2) level
    let plain := nativeLandingChartBoxes .startingParked F R f L s (fun _ : Unit => (1 : Fin 3))
      (fun _ => X.native) (fun _ => X.far) wing level
    let domain := cohortCommonExterior R Finset.univ plain
    let sleeve := (nativeExitArm anchor s f L 1).finsetCells \ X.native.literalArmCore.finsetCells
    let C : StartingColumnCollar := ⟨anchor, s, f, L, w, u⟩
    Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells
      (OpenCornerExteriorMode.startingParked.nativeObstacle anchor s f L : Set (Site 3)) →
    (domain ∪ sleeve) \ C.directCore =
      R.finsetCells \ ((C.original.footprint.finsetCells ∪ C.directBase ∪ C.remainingG) ∪
        X.nativePathCore R wing level) := by
  intro anchor R level before plain domain sleeve C hSafe
  have hMode (j : Fin 3) :
      OpenCornerExteriorMode.startingParked.hasExit j ↔ ∃ _ : Unit, (1 : Fin 3) = j := by
    fin_cases j <;> simp [OpenCornerExteriorMode.hasExit, eq_comm]
  have hExact := nativeLanding_restored_eq_sdiff banned
    OpenCornerExteriorMode.startingParked F f L s (fun _ : Unit => (1 : Fin 3)) (fun _ => cut)
    (fun _ => X) lo hi wing z fat hT hFT hPad hF hFL hL hLo hHi hZ
    (fun _ _ _ => Subsingleton.elim _ _) hMode (fun _ => hSafe)
  change domain ∪ Finset.univ.biUnion (fun _ : Unit => sleeve) =
    R.finsetCells \ (OpenCornerExteriorMode.startingParked.nativeTerminals anchor s f L ∪
      Finset.univ.biUnion (fun _ : Unit => X.nativePathCore R wing level)) at hExact
  have hPlain : domain ∪ sleeve = R.finsetCells \ ((C.original.footprint.finsetCells ∪
      C.original.gTerminal) ∪ X.nativePathCore R wing level) := by
    change domain ∪ sleeve = R.finsetCells \ (OpenCornerExteriorMode.startingParked.nativeTerminals anchor s f L ∪
      X.nativePathCore R wing level)
    simpa only [Finset.univ_unique, Finset.singleton_biUnion] using hExact
  rw [hPlain, sdiff_sdiff]
  have hUnion : ((C.original.footprint.finsetCells ∪ C.original.gTerminal) ∪
        X.nativePathCore R wing level) ∪ C.directCore =
      ((C.original.footprint.finsetCells ∪ C.directBase) ∪ C.remainingG) ∪ X.nativePathCore R wing level := calc
    _ = (C.original.footprint.finsetCells ∪ (C.original.gTerminal ∪ C.directCore)) ∪
        X.nativePathCore R wing level := by ac_rfl
    _ = _ := by rw [C.gTerminal_union_directCore hY hZ', ← Finset.union_assoc]
  exact congrArg (fun S : Finset (Site 3) => R.finsetCells \ S) hUnion

end ContinuousRectangleTilings
