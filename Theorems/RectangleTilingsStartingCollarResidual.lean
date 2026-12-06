import Theorems.RectangleTilingsStartingCollarLandingChart

/-! Exact removal and reinsertion of the periodic starting wrapper. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

theorem FixedApertureBentExit.startingLandingExterior_eq_sdiff
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (A : HalfOpenLatticeBox 3) (wing : ℕ) (level : ℤ) :
    let C : StartingColumnCollar := ⟨openCornerAnchor F s, s, f, L, w, u⟩
    let plain := nativeLandingChartBoxes .startingParked F A f L s (fun _ : Unit => (1 : Fin 3))
      (fun _ => X.native) (fun _ => X.far) wing level
    cohortCommonExterior A Finset.univ (X.startingLandingBoxes w u A wing level) =
      (cohortCommonExterior A Finset.univ plain) \ C.freeWrapper.finsetCells := by
  classical
  intro C plain
  ext x
  simp only [cohortCommonExterior, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha, hn⟩
    exact ⟨⟨ha, fun ⟨t, ht⟩ => hn ⟨Sum.inr t, ht⟩⟩, fun hw => hn ⟨Sum.inl (), hw⟩⟩
  · rintro ⟨⟨ha, hn⟩, hw⟩
    refine ⟨ha, ?_⟩
    rintro ⟨t | t, ht⟩
    · exact hw ht
    · exact hn ⟨t, ht⟩

/-- The protected wrapper's x interval is disjoint from the whole
original starting obstacle, including the actual G exit arm. -/
theorem StartingColumnCollar.freeWrapper_disjoint_nativeObstacle
    (C : StartingColumnCollar) (hL : ∀ j, C.footprintWidth j ≤ C.carrierWidth j) :
    Disjoint C.freeWrapper.finsetCells
      (OpenCornerExteriorMode.startingParked.nativeObstacle C.anchor C.reflected C.footprintWidth C.carrierWidth) := by
  rw [OpenCornerExteriorMode.nativeObstacle_startingParked _ _ _ _ hL]
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases Finset.mem_union.mp hy with hy | hy
  · simp [StartingColumnCollar.freeWrapper, openCornerArenas, mem_openCornerRect] at hx hy
    omega
  · simp [StartingColumnCollar.freeWrapper, openCornerArenas,
      OpenCornerArenas.gArena, mem_openCornerRect] at hx hy
    omega

/-- Restore the periodic remainder as a genuine disjoint positive
piece after the connected chart has reserved the whole free wrapper. -/
theorem StartingColumnCollar.restoreFreeWrapperRemainder {P : Finset (Box 3)}
    (C : StartingColumnCollar) (D U : Finset (Site 3)) (hDU : Disjoint D U)
    (hW : C.freeWrapper.finsetCells ⊆ D)
    (hCore : (C.extension 0).finsetCells ∪ (C.extension 1).finsetCells ⊆ C.freeWrapper.finsetCells)
    (hChart : FiniteRegionTiling P ((D \ C.freeWrapper.finsetCells) ∪ U))
    (hFill : FiniteRegionTiling P
      (C.freeWrapper.finsetCells \ ((C.extension 0).finsetCells ∪ (C.extension 1).finsetCells))) :
    FiniteRegionTiling P
      ((D ∪ U) \ ((C.extension 0).finsetCells ∪ (C.extension 1).finsetCells)) := by
  let W := C.freeWrapper.finsetCells
  let K := (C.extension 0).finsetCells ∪ (C.extension 1).finsetCells
  have hApart : Disjoint ((D \ W) ∪ U) (W \ K) := by
    apply Finset.disjoint_union_left.mpr
    exact ⟨Finset.sdiff_disjoint.mono_right Finset.sdiff_subset,
      hDU.symm.mono_right (Finset.sdiff_subset.trans hW)⟩
  have hExact : ((D \ W) ∪ U) ∪ (W \ K) = (D ∪ U) \ K := by
    ext x
    have hk : x ∈ K → x ∈ W := fun h => hCore h
    have hw : x ∈ W → x ∈ D := fun h => hW h
    have hu : x ∈ U → x ∉ W := fun hu hw => Finset.disjoint_left.mp hDU (hW hw) hu
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  exact hExact ▸ hChart.union hFill hApart

end ContinuousRectangleTilings
