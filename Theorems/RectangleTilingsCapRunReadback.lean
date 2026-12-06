import Theorems.RectangleTilingsRunReserveNeutrality
import Theorems.RectangleTilingsDirectionalCapSlices

/-! A wrapper that meets an outer cap is stationary through the entire cap.
Its positive restoration takes place across the cap and event cut together. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

private theorem mem_box_movie_and_base (W : HalfOpenLatticeBox 4) (movie : Fin 4)
    (u : Site 4) :
    u ∈ W.finsetCells ↔
      (W.lower movie ≤ u movie ∧ u movie < W.upper movie) ∧
        movie.removeNth u ∈ (projectedLatticeBox W movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · exact fun h => ⟨h movie, fun j => h (movie.succAbove j)⟩
  · rintro ⟨h, hBase⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact h
    · exact hBase k

/-- The same cap criterion applies to the selected scheduled wrapper
as to its original physical run. This holds at every cap time. -/
theorem ScheduledRunPacket.cap_active_iff {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K g0 B0 G : ℕ} {band : EventInterval}
    (R : ScheduledRunPacket P A B movie normal M bottom top expansion a K band)
    {kind : DirectionalHoleKind movie}
    (hB : DirectionalHoleAdmissible A B movie M g0 B0 G kind)
    (hBand : A.lower movie + (bottom : ℤ) ≤ band.lower ∧ band.upper ≤ A.upper movie - (top : ℤ))
    (upper : Bool) (height : ℕ) (hHeight : height < g0)
    (hCap : if upper then height ≤ top else height ≤ bottom) (z : ℤ)
    (hz : if upper then A.upper movie - (height : ℤ) ≤ z ∧ z < A.upper movie
      else A.lower movie ≤ z ∧ z < A.lower movie + (height : ℤ)) :
    (R.reserve.lower movie ≤ z ∧ z < R.reserve.upper movie) ↔
      (if upper then B.upper movie = A.upper movie else B.lower movie = A.lower movie) := by
  have hPhysical := hB.cap_active_iff upper height hHeight z hz
  refine ⟨?_, fun h => ?_⟩
  · intro h
    cases upper
    · by_contra hn
      change B.lower movie ≠ A.lower movie at hn
      have he := R.geometry.movie_window.1
      rw [directionalRunWindowLower, if_neg hn] at he
      simp only [Bool.false_eq_true, ↓reduceIte] at hCap hz
      have hCap' : (height : ℤ) ≤ bottom := Int.ofNat_le.mpr hCap
      omega
    · by_contra hn
      change B.upper movie ≠ A.upper movie at hn
      have he := R.geometry.movie_window.2
      rw [directionalRunWindowUpper, if_neg hn] at he
      simp only [↓reduceIte] at hCap hz
      have hCap' : (height : ℤ) ≤ top := Int.ofNat_le.mpr hCap
      omega
  · obtain ⟨hl, hh⟩ := hPhysical.mpr h
    have hN := R.geometry.contains_hole movie
    exact ⟨hN.1.trans hl, hh.trans_le hN.2.2⟩

/-- Replacing arbitrary active boxes by their literal wrapper footprints
commutes with making the cap cut. The eventual positive restoration can
use the entire wrapper instead of tiling its clipped part separately. -/
theorem stationaryCap_wrap_readback {ι : Type*} (movie : Fin 4) (start : ℤ) (height : ℕ)
    (J : Finset ι) (B W : ι → HalfOpenLatticeBox 4) (base : Finset (Site 3))
    (hFixed : ∀ p ∈ J, ∀ z : ℤ, start ≤ z → z < start + (height : ℤ) →
      (W p).lower movie ≤ z ∧ z < (W p).upper movie)
    (hPrior : ∀ p ∈ J, (projectedLatticeBox (B p) movie).finsetCells ⊆
      (projectedLatticeBox (W p) movie).finsetCells)
    (hInside : ∀ p ∈ J, (projectedLatticeBox (W p) movie).finsetCells ⊆ base) :
    let before := J.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let after := J.biUnion fun p => (projectedLatticeBox (W p) movie).finsetCells
    extrudedRegion movie start height (base \ after) =
      extrudedRegion movie start height (base \ before) \
        J.biUnion (fun p => (W p).finsetCells) ∧
      extrudedRegion movie start height after =
        extrudedRegion movie start height base ∩ J.biUnion (fun p => (W p).finsetCells) := by
  intro before after
  have hSub : before ⊆ after := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨p, hp, hPrior p hp hu⟩
  have hIn : after ⊆ base := Finset.biUnion_subset.mpr hInside
  have hRead (u : Site 4) (hl : start ≤ u movie) (hh : u movie < start + (height : ℤ)) :
      u ∈ J.biUnion (fun p => (W p).finsetCells) ↔ movie.removeNth u ∈ after := by
    simp only [after, Finset.mem_biUnion, mem_box_movie_and_base _ movie u]
    exact exists_congr fun p => and_congr_right fun hp => and_iff_right (hFixed p hp _ hl hh)
  constructor
  · ext u
    simp only [mem_extrudedRegion, Finset.mem_sdiff]
    constructor
    · rintro ⟨hl, hh, hb, ha⟩
      exact ⟨⟨hl, hh, hb, fun h => ha (hSub h)⟩, fun h => ha ((hRead u hl hh).mp h)⟩
    · rintro ⟨⟨hl, hh, hb, _⟩, ha⟩
      exact ⟨hl, hh, hb, fun h => ha ((hRead u hl hh).mpr h)⟩
  · ext u
    simp only [mem_extrudedRegion, Finset.mem_inter]
    constructor
    · rintro ⟨hl, hh, ha⟩
      exact ⟨⟨hl, hh, hIn ha⟩, (hRead u hl hh).mpr ha⟩
    · rintro ⟨⟨hl, hh, _⟩, ha⟩
      exact ⟨hl, hh, (hRead u hl hh).mp ha⟩


/-- At a common interior time, disjoint complete regions induce
disjoint projected footprints. -/
theorem pairwise_projected_disjoint_at_time {ι : Type*} (movie : Fin 4)
    (I : Finset ι) (W : ι → HalfOpenLatticeBox 4) (z : ℤ)
    (hTime : ∀ p ∈ I, (W p).lower movie ≤ z ∧ z < (W p).upper movie)
    (hPair : (I : Set ι).PairwiseDisjoint fun p => (W p).finsetCells) :
    (I : Set ι).PairwiseDisjoint fun p => (projectedLatticeBox (W p) movie).finsetCells := by
  intro p hp q hq hpq
  apply Finset.disjoint_left.mpr
  intro v hvp hvq
  let u : Site 4 := Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie z v
  have hRead (r : ι) (hr : r ∈ I) (hv : v ∈ (projectedLatticeBox (W r) movie).finsetCells) :
      u ∈ (W r).finsetCells := by
    apply (mem_box_movie_and_base _ movie u).mpr
    simpa only [u, Fin.insertNth_apply_same, Fin.removeNth_insertNth] using And.intro (hTime r hr) hv
  exact Finset.disjoint_left.mp (hPair hp hq hpq) (hRead p hp hvp) (hRead q hq hvq)

/-- The projected charge of the cap is invariant under replacing any
physical run by its periodic wrapper. The other footprints can be
carried with identical before and after entries. -/
theorem charge_sdiff_projected_wrapperFamily {P : Finset (Box 3)} {ι : Type*}
    (base : Finset (Site 3)) (I : Finset ι) (F W : ι → Finset (Site 3))
    (hF : ∀ p ∈ I, F p ⊆ base) (hW : ∀ p ∈ I, W p ⊆ base)
    (hDisF : (I : Set ι).PairwiseDisjoint F) (hDisW : (I : Set ι).PairwiseDisjoint W)
    (hEach : ∀ p ∈ I, finiteRegionCharge P (W p) = finiteRegionCharge P (F p)) :
    finiteRegionCharge P (base \ I.biUnion W) = finiteRegionCharge P (base \ I.biUnion F) := by
  have hEqual : finiteRegionCharge P (I.biUnion W) = finiteRegionCharge P (I.biUnion F) := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hDisF, Finset.sum_biUnion hDisW]
    exact Finset.sum_congr rfl hEach
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.biUnion_subset.mpr hW),
    finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.biUnion_subset.mpr hF), hEqual]

end ContinuousRectangleTilings

