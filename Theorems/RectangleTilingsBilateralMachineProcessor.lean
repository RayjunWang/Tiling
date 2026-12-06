import Theorems.RectangleTilingsWholeMachineProcessor
import Theorems.RectangleTilingsProtectedRecodingResidual
import Theorems.RectangleTilingsLongHoleExport

/-! Join the two positive recoding windows and the actual central collector
before restoring their literal machine input and arrival tiles. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000

namespace ContinuousRectangleTilings

open ProjectedArray

theorem FiniteRegionTiling.append_movieSlabs {P : Finset (Box 4)}
    (movie : Fin 4) (base : Finset (Site 3)) (start : ℤ) (H K : ℕ)
    (L R : Finset (Site 4))
    (hL : L ⊆ extrudedRegion movie start H base)
    (hR : R ⊆ extrudedRegion movie (start + (H : ℤ)) K base)
    (left : FiniteRegionTiling P (extrudedRegion movie start H base \ L))
    (right : FiniteRegionTiling P (extrudedRegion movie (start + (H : ℤ)) K base \ R)) :
    FiniteRegionTiling P (extrudedRegion movie start (H + K) base \ (L ∪ R)) := by
  obtain ⟨hDis, hCov⟩ := extrudedRegion_append movie base start H K
  have both := left.union right (hDis.mono Finset.sdiff_subset Finset.sdiff_subset)
  rw [← hCov]
  have hRead :
      (extrudedRegion movie start H base \ L) ∪ (extrudedRegion movie (start + (H : ℤ)) K base \ R) =
        (extrudedRegion movie start H base ∪ extrudedRegion movie (start + (H : ℤ)) K base) \ (L ∪ R) := by
    ext x
    have h : ¬ (x ∈ extrudedRegion movie start H base ∧
        x ∈ extrudedRegion movie (start + (H : ℤ)) K base) :=
      fun hx => Finset.disjoint_left.mp hDis hx.1 hx.2
    have hl := fun hh : x ∈ L => hL hh
    have hr := fun hh : x ∈ R => hR hh
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hRead] at both
  exact both

namespace ProjectedArray.FixedOutsideSplitArrayMachine

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
  {room A : HalfOpenLatticeBox 3} {input output : ArrayBoundary P movie scale}
  {start : ℤ} {H mid : ℕ}

theorem positive_with_bilateral_recoding_exterior
    (X : FixedOutsideSplitArrayMachine P M movie scale room input output start H mid)
    (physical : Finset (Site 3))
    (left middle right : Finset (Site 4))
    (Wx Wy : EventInterval) (centerHeight : ℕ)
    (hf : Wx.lower = start + (H : ℤ))
    (hj : Wy.lower = Wx.upper + (centerHeight : ℤ))
    (hm : Wx.width + centerHeight + Wy.width = mid)
    {LW LN RW RN : ℕ}
    (S : LiteralMoviePorts M movie (start + (H : ℤ)) LW LN true X.forward)
    (T : LiteralMoviePorts M movie (start + ((H + mid : ℕ) : ℤ)) RW RN false X.backward)
    {ι κ : Type} {J : Finset ι} {K : Finset κ}
    {obsL : ι → HalfOpenLatticeBox 3} {obsR : κ → HalfOpenLatticeBox 3}
    {minimum central gap margin : ℕ}
    (L : S.RecodingLayout Wx A J obsL minimum central gap margin)
    (R : T.RecodingLayout Wy A K obsR minimum central gap margin)
    (hM : ∀ Q ∈ P, (Q movie : ℕ) ∣ (M : ℕ))
    (hH : (M : ℕ) ∣ H) (hMid : (M : ℕ) ∣ mid) (hRoom : room.finsetCells ⊆ A.finsetCells)
    (hPhysical : physical ⊆ A.finsetCells)
    (hPhysicalTracks : Disjoint physical X.parts.middleInput.footprintSupport)
    (hLeft : left ⊆ extrudedRegion movie start H (A.finsetCells \ room.finsetCells))
    (hBirth : FiniteRegionTiling P (extrudedRegion movie start H (A.finsetCells \ room.finsetCells) \ left))
    (hRight : right ⊆ extrudedRegion movie (start + ((H + mid : ℕ) : ℤ)) H (A.finsetCells \ room.finsetCells))
    (hDeath : FiniteRegionTiling P
      (extrudedRegion movie (start + ((H + mid : ℕ) : ℤ)) H (A.finsetCells \ room.finsetCells) \ right)) :
    let foreign := physical ∪ X.parts.middleInput.footprintSupport
    let reserve :=
      extrudedRegion movie (start + (H : ℤ)) mid physical ∪
      ((L.inputRegion ∪ L.outputRegion) ∪ middle ∪ (R.inputRegion ∪ R.outputRegion))
    (L.inputRegion ∪ L.outputRegion) ⊆ extrudedRegion movie Wx.lower Wx.width (A.finsetCells \ foreign) →
    (R.inputRegion ∪ R.outputRegion) ⊆ extrudedRegion movie Wy.lower Wy.width (A.finsetCells \ foreign) →
    middle ⊆ extrudedRegion movie Wx.upper centerHeight (A.finsetCells \ foreign) →
    FiniteRegionTiling P (L.literalResidual foreign) →
    FiniteRegionTiling P (R.literalResidual foreign) →
    FiniteRegionTiling P (extrudedRegion movie Wx.upper centerHeight (A.finsetCells \ foreign) \ middle) →
    PositiveArrayStage A.finsetCells X.input X.output (((X.forward ∪ left) ∪ reserve) ∪ (X.backward ∪ right))
      start (H + mid + H) := by
  intro foreign reserve hL hR hC fillL fillR fillC
  let free := A.finsetCells \ foreign
  have hToCenter : Wx.lower + (Wx.width : ℤ) = Wx.upper := by
    rw [Wx.width_cast]
    ring
  have hToRight : Wx.lower + ((Wx.width + centerHeight : ℕ) : ℤ) = Wy.lower := by
    rw [Nat.cast_add, ← add_assoc, hToCenter, hj]
  have finishL : FiniteRegionTiling P (extrudedRegion movie Wx.lower Wx.width free \
      (L.inputRegion ∪ L.outputRegion)) := fillL
  have finishR : FiniteRegionTiling P (extrudedRegion movie Wy.lower Wy.width free \
      (R.inputRegion ∪ R.outputRegion)) := fillR
  have hCenterSub : middle ⊆ extrudedRegion movie (Wx.lower + (Wx.width : ℤ)) centerHeight free := by
    rw [hToCenter]
    exact hC
  have hCenterFill : FiniteRegionTiling P
      (extrudedRegion movie (Wx.lower + (Wx.width : ℤ)) centerHeight free \ middle) := by
    rw [hToCenter]
    exact fillC
  have hLC := FiniteRegionTiling.append_movieSlabs movie free Wx.lower Wx.width centerHeight
    (L.inputRegion ∪ L.outputRegion) middle hL hCenterSub finishL hCenterFill
  have hLCSub : (L.inputRegion ∪ L.outputRegion) ∪ middle ⊆
      extrudedRegion movie Wx.lower (Wx.width + centerHeight) free := by
    rw [← (extrudedRegion_append movie free Wx.lower Wx.width centerHeight).2]
    exact Finset.union_subset (hL.trans Finset.subset_union_left) (hCenterSub.trans Finset.subset_union_right)
  have hRightSub : (R.inputRegion ∪ R.outputRegion) ⊆
      extrudedRegion movie (Wx.lower + ((Wx.width + centerHeight : ℕ) : ℤ)) Wy.width free := by
    rw [hToRight]
    exact hR
  have hRightFill : FiniteRegionTiling P
      (extrudedRegion movie (Wx.lower + ((Wx.width + centerHeight : ℕ) : ℤ)) Wy.width free \
        (R.inputRegion ∪ R.outputRegion)) := by
    rw [hToRight]
    exact finishR
  have hAll := FiniteRegionTiling.append_movieSlabs movie free Wx.lower (Wx.width + centerHeight) Wy.width
    ((L.inputRegion ∪ L.outputRegion) ∪ middle) (R.inputRegion ∪ R.outputRegion)
    hLCSub hRightSub hLC hRightFill
  have hExactSlab : extrudedRegion movie Wx.lower (Wx.width + centerHeight + Wy.width) free =
      extrudedRegion movie (start + (H : ℤ)) mid free := by rw [hf, hm]
  have hChannels : ((L.inputRegion ∪ L.outputRegion) ∪ middle) ∪ (R.inputRegion ∪ R.outputRegion) ⊆
      extrudedRegion movie (start + (H : ℤ)) mid free := by
    rw [← hExactSlab, ← (extrudedRegion_append movie free Wx.lower _ Wy.width).2]
    exact Finset.union_subset (hLCSub.trans Finset.subset_union_left) (hRightSub.trans Finset.subset_union_right)
  rw [hExactSlab] at hAll
  have hSub : reserve ⊆ extrudedRegion movie (start + (H : ℤ)) mid A.finsetCells := by
    apply Finset.union_subset
    · intro x hx
      obtain ⟨hl, hh, hq⟩ := (mem_extrudedRegion _ _ _ _ _).mp hx
      exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hPhysical hq⟩
    · intro x hx
      obtain ⟨hl, hh, hq⟩ := (mem_extrudedRegion _ _ _ _ _).mp (hChannels hx)
      exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, Finset.sdiff_subset hq⟩
  have hApart : Disjoint reserve
      (extrudedRegion movie (start + (H : ℤ)) mid X.parts.middleInput.footprintSupport) := by
    apply Finset.disjoint_union_left.mpr
    refine ⟨extrudedRegion_disjoint _ _ _ hPhysicalTracks, ?_⟩
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hh := ((mem_extrudedRegion _ _ _ _ _).mp (hChannels hx)).2.2
    have ht := ((mem_extrudedRegion _ _ _ _ _).mp hy).2.2
    exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_union_right physical ht)
  have hRead : extrudedRegion movie (start + (H : ℤ)) mid free \
      (((L.inputRegion ∪ L.outputRegion) ∪ middle) ∪ (R.inputRegion ∪ R.outputRegion)) =
      extrudedRegion movie (start + (H : ℤ)) mid A.finsetCells \
        (reserve ∪ extrudedRegion movie (start + (H : ℤ)) mid X.parts.middleInput.footprintSupport) := by
    ext x
    simp only [free, foreign, reserve, Finset.mem_sdiff, Finset.mem_union, mem_extrudedRegion]
    tauto
  exact X.positive_with_whole_processor A.finsetCells left reserve right hM hH hMid hRoom
    hLeft hBirth hRight hDeath hSub hApart (hRead ▸ hAll)

end ProjectedArray.FixedOutsideSplitArrayMachine
end ContinuousRectangleTilings

