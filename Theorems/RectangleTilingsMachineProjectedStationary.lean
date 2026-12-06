import Theorems.RectangleTilingsMachineSourceSeams
import Theorems.RectangleTilingsDenseOutwardWorkspace

/-! The actual projected stationary carriers of a machine window are the
original stationary holes and the immutable live track footprints. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000

namespace ContinuousRectangleTilings.ProjectedArray.FixedOutsideSplitArrayMachine

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
  {room A : HalfOpenLatticeBox 3} {input output : ArrayBoundary P movie scale}
  {start : ℤ} {H mid : ℕ}

theorem protected_machineRecodingResidual
    (X : FixedOutsideSplitArrayMachine P M movie scale room input output start H mid)
    {cBound : ℕ} (hLive : ∀ p ∈ X.parts.middleInput.carriers,
      X.parts.middleInput.height p < (M : ℕ))
    {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (S : LiteralMoviePorts M movie face upper bound forward U)
    {sourceStart : ℤ} {height : ℕ}
    (hSource : U ⊆ extrudedRegion movie sourceStart height room.finsetCells)
    (hTracks : ∀ p q, q ∈ X.parts.middleInput.carriers →
      (S.footprint p).SeparatedBy (arrayFootprint movie (X.parts.middleInput.atom q) scale) (cBound : ℤ))
    (hRoom : room.IsNestedIn A)
    {κ : Type} (I : Finset κ) (physical : κ → HalfOpenLatticeBox 3)
    (hClear : ∀ q ∈ I, room.SeparatedBy (physical q) (cBound : ℤ))
    (hNeutral : finiteRegionCharge (deleteAxisPalette P movie)
      (A.finsetCells \ I.biUnion (fun q => (physical q).finsetCells)) = 0)
    {W : EventInterval} (hTime : (M : ℕ) ≤ W.width) (hPeriod : (M : ℕ) ∣ W.width)
    {ι : Type} {J : Finset ι} {obstacle : ι → HalfOpenLatticeBox 3}
    {minimum central gap margin : ℕ} (L : S.RecodingLayout W A J obstacle minimum central gap margin)
    (hPhysOb : ∀ q ∈ I, ∃ t ∈ J, physical q = obstacle t)
    (hTrackOb : ∀ q ∈ X.parts.middleInput.carriers, ∃ t ∈ J,
      arrayFootprint movie (X.parts.middleInput.atom q) scale = obstacle t)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    let raw := I.biUnion (fun q => (physical q).finsetCells)
    let foreign := raw ∪ X.parts.middleInput.footprintSupport
    (L.inputRegion ∪ L.outputRegion) ⊆ extrudedRegion movie W.lower W.width (A.finsetCells \ foreign) ∧
    Disjoint raw X.parts.middleInput.footprintSupport ∧
    Disjoint (L.inputRegion ∪ L.outputRegion) (extrudedRegion movie W.lower W.width foreign) ∧
    finiteRegionCharge P (L.literalResidual foreign) = 0 := by
  intro raw foreign
  classical
  let held := X.parts.middleInput
  let boxes := I.disjSum held.carriers
  let foot (p : ArrayCarrier P) := arrayFootprint movie (held.atom p) scale
  let combined := Sum.elim physical foot
  have hBoxEq : (boxes.biUnion fun p => (combined p).finsetCells) = foreign := by
    ext u
    simp only [foreign, raw, ArrayBoundary.footprintSupport, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, hu⟩
      cases p with
      | inl p => exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩
      | inr p => exact Or.inr ⟨p, Finset.inr_mem_disjSum.mp hp, hu⟩
    · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
      · exact ⟨Sum.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
      · exact ⟨Sum.inr p, Finset.inr_mem_disjSum.mpr hp, hu⟩
  have hFootIn (p : Fin S.count) := S.footprint_nested_of_subset_slab room sourceStart height hSource p
  have hAway : ∀ p q, q ∈ boxes → (S.footprint p).SeparatedBy (combined q) 0 := by
    intro p q hq
    cases q with
    | inl q =>
      exact ((hClear q (Finset.inl_mem_disjSum.mp hq)).subbox_left (hFootIn p)).lower_gap (Int.natCast_nonneg _)
    | inr q =>
      exact (hTracks p q (Finset.inr_mem_disjSum.mp hq)).lower_gap (Int.natCast_nonneg _)
  have hIncluded (q : κ ⊕ ArrayCarrier P) (hq : q ∈ boxes) : ∃ t ∈ J, combined q = obstacle t := by
    cases q with
    | inl q => exact hPhysOb q (Finset.inl_mem_disjSum.mp hq)
    | inr q => exact hTrackOb q (Finset.inr_mem_disjSum.mp hq)
  have hDis := L.clips_avoid_stationary_columns boxes combined hIncluded hAway
  rw [hBoxEq] at hDis
  have hRawRoom : Disjoint raw room.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.disjoint_left.mp ((hClear p hp).disjoint_finsetCells (Int.natCast_nonneg _)) hv hu
  have hFits : held.Fits (A.finsetCells \ raw) W.width := by
    intro p hp
    refine ⟨(hLive p hp).le.trans hTime, ?_⟩
    intro u hu
    have hin : u ∈ room.finsetCells := (X.parts.ordinaryMiddle.inputFits p hp).2 hu
    exact Finset.mem_sdiff.mpr ⟨hRoom.finsetCells_subset hin, fun hr => Finset.disjoint_left.mp hRawRoom hr hin⟩
  have hApart : Disjoint raw held.footprintSupport := by
    apply hRawRoom.mono_right
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (X.parts.ordinaryMiddle.inputFits p hp).2 hu
  have hQ := LiteralMoviePorts.RecodingLayout.projected_residual_with_arrays_zero
    (base := A) (W := W) held raw hFits hNeutral
  have hZ := L.literalResidual_charge_zero hP hM hPeriod foreign hQ hDis
  refine ⟨?_, hApart, hDis, hZ⟩
  intro u hu
  obtain ⟨hl, hr, hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp (L.regions_subset_slab hu)
  exact (mem_extrudedRegion _ _ _ _ _).mpr
    ⟨hl, hr, Finset.mem_sdiff.mpr ⟨hb, fun hv => Finset.disjoint_left.mp hDis hu
      ((mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hr, hv⟩)⟩⟩

end ContinuousRectangleTilings.ProjectedArray.FixedOutsideSplitArrayMachine

