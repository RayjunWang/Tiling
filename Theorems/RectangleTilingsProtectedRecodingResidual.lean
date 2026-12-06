import Theorems.RectangleTilingsPositiveMachineRecodingHandoff

/-! When the original source clears every real stationary box, the
allocated input and output are disjoint from the exact stationary slab. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.RecodingLayout

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper countBound : ℕ}
  {forward : Bool} {U : Finset (Site 4)} {S : LiteralMoviePorts M movie face upper countBound forward U}
  {W : EventInterval} {base : HalfOpenLatticeBox 3} {ι : Type}
  {I : Finset ι} {obstacle : ι → HalfOpenLatticeBox 3} {minimum central gap margin : ℕ}

theorem clips_avoid_stationary_columns
    (L : RecodingLayout S W base I obstacle minimum central gap margin)
    {κ : Type} (K : Finset κ) (physical : κ → HalfOpenLatticeBox 3)
    (hOb : ∀ q ∈ K, ∃ t ∈ I, physical q = obstacle t)
    (hClear : ∀ p q, q ∈ K → (S.footprint p).SeparatedBy (physical q) 0) :
    Disjoint (L.inputRegion ∪ L.outputRegion)
      (extrudedRegion movie W.lower W.width (K.biUnion fun q => (physical q).finsetCells)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hBlocked
  obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp ((mem_extrudedRegion _ _ _ _ _).mp hBlocked).2.2
  rcases Finset.mem_union.mp hx with hIn | hOut
  · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hIn
    have hm : movie.removeNth x ∈ (S.footprint p).finsetCells :=
      ((mem_extrudedRegion _ _ _ _ _).mp hp).2.2
    exact Finset.disjoint_left.mp ((hClear p q hq).disjoint_finsetCells le_rfl) hm hxq
  · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hOut
    obtain ⟨t, ht, hEq⟩ := hOb q hq
    have hSep : (L.outputClip p).footprint.SeparatedBy (physical q) (gap : ℤ) := by
      rw [hEq]
      exact L.output_clear_obstacles p t ht
    have hm : movie.removeNth x ∈ (L.outputClip p).footprint.finsetCells :=
      ((mem_extrudedRegion _ _ _ _ _).mp hp).2.2
    exact Finset.disjoint_left.mp (hSep.disjoint_finsetCells (Int.natCast_nonneg _)) hm hxq

theorem literalResidual_with_stationary_columns_charge_zero
    (L : RecodingLayout S W base I obstacle minimum central gap margin)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hPeriod : (M : ℕ) ∣ W.width)
    {κ : Type} (K : Finset κ) (physical : κ → HalfOpenLatticeBox 3)
    (hOb : ∀ q ∈ K, ∃ t ∈ I, physical q = obstacle t)
    (hClear : ∀ p q, q ∈ K → (S.footprint p).SeparatedBy (physical q) 0)
    (hNeutral : finiteRegionCharge (deleteAxisPalette P movie)
      (base.finsetCells \ K.biUnion (fun q => (physical q).finsetCells)) = 0) :
    finiteRegionCharge P (L.literalResidual (K.biUnion fun q => (physical q).finsetCells)) = 0 :=
  L.literalResidual_charge_zero hP hM hPeriod _ hNeutral (L.clips_avoid_stationary_columns K physical hOb hClear)

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.RecodingLayout

