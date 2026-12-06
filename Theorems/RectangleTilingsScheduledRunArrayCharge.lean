import Theorems.RectangleTilingsScheduledMovieRestore
import Theorems.RectangleTilingsRunReserveNeutrality

/-! The temporary complete-run reservations do not change the mapped
physical charge of any movie interval, including both outside pieces. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace ContinuousRectangleTilings

open ProjectedArray

theorem projectedLatticeBox_clip_as_extruded (movie : Fin 4) (W : HalfOpenLatticeBox 4)
    (base : Finset (Site 3)) (start : ℤ) (height : ℕ)
    (hBase : (projectedLatticeBox W movie).finsetCells ⊆ base) :
    let lo := max start (W.lower movie)
    let hi := min (start + (height : ℤ)) (W.upper movie)
    W.finsetCells ∩ extrudedRegion movie start height base =
      extrudedRegion movie lo (hi - lo).toNat (projectedLatticeBox W movie).finsetCells := by
  intro lo hi
  ext u
  rw [Finset.mem_inter, mem_extrudedRegion, mem_extrudedRegion, HalfOpenLatticeBox.mem_finsetCells_iff]
  have hProj : movie.removeNth u ∈ (projectedLatticeBox W movie).finsetCells ↔
      ∀ j : Fin 3, W.lower (movie.succAbove j) ≤ u (movie.succAbove j) ∧
        u (movie.succAbove j) < W.upper (movie.succAbove j) := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    rfl
  by_cases hOrder : lo ≤ hi
  · rw [Int.toNat_of_nonneg (sub_nonneg.mpr hOrder)]
    constructor
    · rintro ⟨hW, hL, hU, _⟩
      refine ⟨max_le hL (hW movie).1, ?_, hProj.mpr (fun j => hW (movie.succAbove j))⟩
      change u movie < lo + (hi - lo)
      rw [add_sub_cancel]
      exact lt_min hU (hW movie).2
    · rintro ⟨hl, hh, hb⟩
      have hu : u movie < hi := by omega
      have hLo := max_le_iff.mp hl
      have hUp := lt_min_iff.mp hu
      refine ⟨?_, hLo.1, hUp.1, hBase hb⟩
      intro j
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · exact ⟨hLo.2, hUp.2⟩
      · exact hProj.mp hb k
  · have hz : (hi - lo).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    rw [hz]
    constructor
    · rintro ⟨hW, hl, hu, _⟩
      have hL : lo ≤ u movie := max_le hl (hW movie).1
      have hU : u movie < hi := lt_min hu (hW movie).2
      omega
    · rintro ⟨hl, hh, _⟩
      omega

namespace ScheduledRunPacket

variable {P : Finset (Box 4)} {M : ℕ+} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
  {bottom top expansion a K : ℕ} {band : EventInterval}

theorem mapped_clippedReserve_charge_zero
    (R : ScheduledRunPacket P A B movie normal M bottom top expansion a K band)
    (start : ℤ) (height : ℕ) :
    regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (R.reserve.finsetCells ∩
        extrudedRegion movie start height (projectedLatticeBox A movie).finsetCells)) = 0 := by
  rw [projectedLatticeBox_clip_as_extruded movie R.reserve _ start height R.geometry.projected_nested.finsetCells_subset]
  exact R.array_charge_zero M rfl _ _

theorem mapped_clippedHole_charge_zero
    (R : ScheduledRunPacket P A B movie normal M bottom top expansion a K band) (hAxis : normal ≠ movie)
    (start : ℤ) (height : ℕ) :
    regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (B.finsetCells ∩
        extrudedRegion movie start height (projectedLatticeBox A movie).finsetCells)) = 0 := by
  have hB : (projectedLatticeBox B movie).IsNestedIn (projectedLatticeBox A movie) := by
    intro j
    have h := R.geometry.contains_hole (movie.succAbove j)
    have hg := R.geometry.in_ambient (movie.succAbove j)
    exact ⟨hg.1.trans h.1, h.2.1, h.2.2.trans hg.2.2⟩
  rw [projectedLatticeBox_clip_as_extruded movie B _ start height hB.finsetCells_subset]
  exact R.original_array_charge_zero M rfl hAxis _ _

end ScheduledRunPacket

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem wrappedPhysical_pairwise
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells) :
    (I : Set ι).PairwiseDisjoint fun p => (scheduledMoviePhysicalBox S.packet p).finsetCells := by
  classical
  intro p hp q hq hn
  change Disjoint (scheduledMoviePhysicalBox S.packet p).finsetCells
    (scheduledMoviePhysicalBox S.packet q).finsetCells
  have regular (v : ι) (h : (kind v).isBaseRun = false) :
      scheduledMoviePhysicalBox S.packet v = B v := by
    unfold scheduledMoviePhysicalBox
    have hne : ¬(v ∈ I ∧ (kind v).isBaseRun = true) := by
      rw [h]
      simp
    exact dif_neg hne
  have run (v : ι) (hv : v ∈ I) (h : (kind v).isBaseRun = true) :
      scheduledMoviePhysicalBox S.packet v = (S.packet ⟨v, hv, h⟩).reserve :=
    dif_pos ⟨hv, h⟩
  cases ep : (kind p).isBaseRun <;> cases eq : (kind q).isBaseRun
  · rw [regular p ep, regular q eq]
    exact hRaw hp hq hn
  · rw [regular p ep, run q hq eq]
    exact (S.run_avoids_physical ⟨q, hq, eq⟩ p hp hn.symm).symm
  · rw [run p hp ep, regular q eq]
    exact S.run_avoids_physical ⟨p, hp, ep⟩ q hq hn
  · rw [run p hp ep, run q hq eq]
    exact S.run_disjoint (fun he => hn (congrArg (fun v : PhysicalRunIndex I kind => v.val) he))

theorem mapped_clippedPhysical_charge_eq
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells) (start : ℤ) (height : ℕ) :
    let slab := extrudedRegion movie start height (projectedLatticeBox A movie).finsetCells
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (S.wrappedPhysical ∩ slab)) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (S.rawPhysical ∩ slab)) := by
  classical
  intro slab
  let W := scheduledMoviePhysicalBox S.packet
  have hSplit (F : ι → HalfOpenLatticeBox 4) :
      (I.biUnion fun p => (F p).finsetCells) ∩ slab = I.biUnion fun p => (F p).finsetCells ∩ slab := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    aesop
  have hCharge (F : ι → HalfOpenLatticeBox 4)
      (hF : (I : Set ι).PairwiseDisjoint (fun p => (F p).finsetCells)) :
      finiteRegionCharge P (I.biUnion fun p => (F p).finsetCells ∩ slab) =
        ∑ p ∈ I, finiteRegionCharge P ((F p).finsetCells ∩ slab) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion (fun _ hp _ hq hn =>
      (hF hp hq hn).mono Finset.inter_subset_left Finset.inter_subset_left)
  change regionChargeToArrayLaurent P M movie (finiteRegionCharge P ((I.biUnion fun p => (W p).finsetCells) ∩ slab)) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P ((I.biUnion fun p => (B p).finsetCells) ∩ slab))
  rw [hSplit W, hSplit B, hCharge W (S.wrappedPhysical_pairwise hRaw), hCharge B hRaw, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  cases hr : (kind p).isBaseRun
  · simp [W, scheduledMoviePhysicalBox, hr]
  · let q : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
    have he : W p = (S.packet q).reserve := dif_pos ⟨hp, hr⟩
    rw [he, (S.packet q).mapped_clippedReserve_charge_zero start height]
    exact ((S.packet q).mapped_clippedHole_charge_zero (physicalRunAxis q).property start height).symm

theorem mapped_puncturedWrapped_charge_eq
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells) (start : ℤ) (height : ℕ) :
    let slab := extrudedRegion movie start height (projectedLatticeBox A movie).finsetCells
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (slab \ (S.wrappedPhysical ∩ slab))) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (slab \ (S.rawPhysical ∩ slab))) := by
  intro slab
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ Finset.inter_subset_right,
    finiteRegionCharge_sdiff_of_subset _ _ _ Finset.inter_subset_right, map_sub, map_sub,
    S.mapped_clippedPhysical_charge_eq hRaw start height]

end ScheduledDirectionalMovie

end ContinuousRectangleTilings
