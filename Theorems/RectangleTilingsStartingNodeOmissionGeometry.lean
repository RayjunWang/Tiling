import Theorems.RectangleTilingsStartingNativeOwnerNode
import Theorems.RectangleTilingsNativeEventCarrierReadback
import Theorems.RectangleTilingsStartingStreamEnclosure
import Theorems.RectangleTilingsStartingCollarNativeClearance

/-! Every actual omitted starting-collar component fits its selected native enclosure. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The direct collar, parked footprint, trimmed G and protected path
are contained in precisely the same rounded native node and the
protected path avoids all three physical pieces. -/
theorem FixedApertureBentExit.startingNode_omissions_fit
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (lo hi : Site 3) (wing fat : ℕ) (plane : ℤ) (w u : Fin 2 → ℕ)
    (hT : 0 < T) (hTurn : 0 < turnMargin) (hPad : fat ≤ pad) (hFT : fat ≤ T)
    (hFoot : fat ≤ f 1) (hX : f 0 + fat ≤ L 0) (hFL : ∀ j, f j ≤ L j)
    (hSpan : 0 < X.native.span) (hWing : wing ≤ X.native.span) (hCut : 0 ≤ cut)
    (hTurnFit : cut + X.turn + 3 * (T : ℤ) ≤ (openCornerReach f L 0 : ℤ) + extra)
    (hLo : ∀ j, lo j ≤ 0) (hHi : ∀ j, (openCornerPaddedReach f L extra j : ℤ) ≤ hi j)
    (hY : f 1 + w 0 ≤ L 1) (hZ : f 2 + w 1 ≤ L 2)
    (hU : f 0 + u 0 ≤ L 0) (hSame : u 0 = u 1) :
    let a := openCornerAnchor F s
    let R := openCornerBox a s lo hi
    let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
    let path := X.nativePathCore R wing plane
    let land := nativeLandingRoom R T wing X.far (s 2) plane
    let before := nativeBeforeLanding R (s 2) plane
    R.lower 2 ≤ plane → plane ≤ R.upper 2 →
    (placedGridRoom T X.far).IsNestedIn before →
    (∀ j ≠ (2 : Fin 3), R.lower j ≤ land.lower j ∧ land.upper j ≤ R.upper j) →
    ((C.original.footprint.finsetCells ∪ C.directBase ∪ C.remainingG) ∪ path) ⊆ R.finsetCells ∧
    Disjoint (C.original.footprint.finsetCells ∪ C.directBase ∪ C.remainingG) path := by
  intro a R C path land before hPlaneLo hPlaneHi hRoom hLand
  let mode := OpenCornerExteriorMode.startingParked
  let axis : Unit → Fin 3 := fun _ => 1
  let Y : ∀ i : Unit, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis i) cut := fun _ => X
  have hAxis (i : Unit) : axis i ≠ 2 := by decide
  have hMode (j : Fin 3) : mode.hasExit j ↔ ∃ t : Unit, axis t = j := by
    fin_cases j <;> simp [mode, axis, OpenCornerExteriorMode.hasExit]
  have hReach (j : Fin 3) : (openCornerReach f L j : ℤ) ≤ hi j := by
    apply le_trans _ (hHi j)
    have h := Int.natCast_nonneg extra
    by_cases hj : j = 2
    · simp [openCornerPaddedReach, hj]
    · simp [openCornerPaddedReach, hj]
  have hBefore : before.IsNestedIn R := nativeBeforeLanding_nested R (s 2) plane (fun j => by
    have hw := openCornerBox_width a s lo hi j
    have ha := hReach j
    have hl := hLo j
    have hn := Int.natCast_nonneg (openCornerReach f L j)
    change R.upper j - R.lower j = hi j - lo j at hw
    omega) hPlaneLo hPlaneHi
  have hPath : path ⊆ R.finsetCells := by
    apply X.nativePathCore_subset_enclosure R wing plane _ hBefore hRoom
      (nativeLandingRoom_nested R T wing X.far (s 2) plane hPlaneLo hPlaneHi hLand)
    intro x hx
    have hOld := nativePath_enter_subset_old banned mode F f L s axis (fun _ => cut) Y fat hFT hPad hFoot hX hFL hMode () hx
    have hHull := nativeOldBand_subset_paddedHull banned mode F f L s axis (fun _ => cut) Y
      hT hTurn hAxis hFL (fun _ => hSpan) (fun _ => hCut) (fun _ => hTurnFit) hOld
    apply (R.mem_finsetCells_iff _).mpr
    intro j
    have hh := hHull j
    have hp := hHi j
    have hl := hLo j
    change (openCornerHull a s (openCornerPaddedReach f L extra)).lower j ≤ x j ∧
      x j < (openCornerHull a s (openCornerPaddedReach f L extra)).upper j at hh
    cases hs : s j <;> simp [R, openCornerHull, openCornerBox, hs] at hh ⊢ <;> omega
  have hCar := openCornerCarrier_nested_nativeNode a s f L lo hi hFL hLo hReach
  have hPartition := openCornerArenas_partitions a s f L hFL
  have hTerm (p : Site 3) (hp : p ∈ C.remainingG) : p ∈ R.finsetCells := by
    have h := Finset.mem_union_right C.directInput hp
    rw [C.directInput_union_remainingG hY hZ] at h
    change p ∈ (openCornerArenas a s f L).gTerminal at h
    rw [hPartition.gTerminal_eq] at h
    exact hCar.finsetCells_subset (Finset.mem_sdiff.mp h).1
  have hD : C.directBase ⊆ R.finsetCells := by
    intro x hx
    have hs := C.directBase_subset_extent hSame hx
    rw [mem_openCornerBox] at hs ⊢
    intro j
    have hw : (C.directExtent j : ℤ) ≤ (openCornerReach f L j : ℤ) := by
      fin_cases j <;> simp [C, StartingColumnCollar.directExtent, openCornerReach, Nat.cast_add] <;> omega
    exact ⟨(hLo j).trans (hs j).1, (hs j).2.trans_le (hw.trans (hReach j))⟩
  have hF : C.original.footprint.finsetCells ⊆ R.finsetCells :=
    hPartition.footprint_inCarrier.trans hCar.finsetCells_subset
  have hClear := X.startingCollar_disjoint_and_clear R wing plane hWing w u 0 hY (by
    have h := Int.ofNat_le.mpr (hFL 1)
    omega)
  have hFootPath : Disjoint C.original.footprint.finsetCells path := by
    change Disjoint C.original.footprint.finsetCells (X.nativePathCore R wing plane)
    rw [← X.nativePathBox_cover R wing plane]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp ((hClear.2 k).disjoint_finsetCells le_rfl) hk hx
  refine ⟨Finset.union_subset (Finset.union_subset (Finset.union_subset hF hD) hTerm) hPath, ?_⟩
  exact Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hFootPath, Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hClear.1 0, hClear.1 1⟩, hClear.1 2⟩⟩,
      Finset.disjoint_union_left.mpr ⟨hClear.1 3, hClear.1 4⟩⟩

end ContinuousRectangleTilings
