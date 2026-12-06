import Theorems.RectangleTilingsRealizedEventFinalSlice
import Theorems.RectangleTilingsScheduledRunBandReadback
import Theorems.RectangleTilingsActualEventTagModes

/-! The actual oriented event band has exactly its regular clips and complete assigned run reserves. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open LiteralCohortTags

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}

def eventRunStationary (R : ScheduledMovieRealization S) (C : Finset (PhysicalMovieEvent ι)) : Finset (Site 3) :=
  ((physicalRunInventory I kind).filter fun r => S.assign r = C).biUnion fun r =>
    (projectedLatticeBox (R.runFootprint r).reserve movie).finsetCells

theorem wrappedPhysical_eq_native_union_run (R : ScheduledMovieRealization S) :
    R.wrappedPhysical = ((I.filter fun p => (kind p).isBaseRun = false).biUnion fun p => (B p).finsetCells) ∪
      (physicalRunInventory I kind).biUnion fun r => (R.runFootprint r).reserve.finsetCells := by
  classical
  ext u
  change u ∈ I.biUnion (fun p => (R.physicalBox p).finsetCells) ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter, mem_physicalRunInventory, true_and]
  constructor
  · rintro ⟨p, hp, hu⟩
    cases he : (kind p).isBaseRun
    · exact Or.inl ⟨p, ⟨hp, he⟩, R.physicalBox_eq_native p he ▸ hu⟩
    · let r : PhysicalRunIndex I kind := ⟨p, hp, he⟩
      exact Or.inr ⟨r, R.physicalBox_eq_run r ▸ hu⟩
  · rintro (⟨p, ⟨hp, he⟩, hu⟩ | ⟨r, hu⟩)
    · exact ⟨p, hp, (R.physicalBox_eq_native p he).symm ▸ hu⟩
    · exact ⟨r.val, r.property.1, (R.physicalBox_eq_run r).symm ▸ hu⟩

/-- Restrict the actual wrapped domain to one scheduled event band as a
set of sites. Every run reserve in this identity is the real selected
oriented reserve, including its whole projected support. -/
theorem eventWrapped_readback (R : ScheduledMovieRealization S)
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.ordered)
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A) :
    let band := S.band C
    let J := regularPhysicalMovieBandInventory I B movie kind band
    let level (p : ι) := (B p).lower movie
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let F (p : ι) := (projectedLatticeBox (B p) movie).finsetCells
    let base := (projectedLatticeBox A movie).finsetCells
    R.wrappedPhysical ∩ extrudedRegion movie band.lower band.width base =
      physicalBandPunctures J movie band.lower band.width level len F ∪
        extrudedRegion movie band.lower band.width (R.eventRunStationary C) := by
  classical
  intro band J level len F base
  let native := (I.filter fun p => (kind p).isBaseRun = false).biUnion fun p => (B p).finsetCells
  let region := extrudedRegion movie band.lower band.width base
  have hEnd : band.lower + (band.width : ℤ) = band.upper := by
    rw [band.width_cast]
    ring
  have nativeBox (p : ι) (hp : p ∈ I) (u : Site 4) :
      u ∈ (B p).finsetCells ↔ u ∈ extrudedRegion movie (level p) (len p) (F p) := by
    have hLen : (len p : ℤ) = (B p).upper movie - (B p).lower movie :=
      Int.toNat_of_nonneg (sub_nonneg.mpr ((hNest p hp movie).2.1))
    rw [mem_extrudedRegion, HalfOpenLatticeBox.mem_finsetCells_iff,
      HalfOpenLatticeBox.mem_finsetCells_iff, hLen]
    have hTop : level p + ((B p).upper movie - (B p).lower movie) = (B p).upper movie := by
      dsimp [level]
      ring
    rw [hTop]
    constructor
    · intro h
      exact ⟨(h movie).1, (h movie).2, fun j => h (movie.succAbove j)⟩
    · rintro ⟨hl, hu, hf⟩ j
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · exact ⟨hl, hu⟩
      · exact hf k
  have hNative : native ∩ region = physicalBandPunctures J movie band.lower band.width level len F := by
    ext u
    simp only [native, region, physicalBandPunctures, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
      mem_extrudedRegion, hEnd]
    constructor
    · rintro ⟨⟨p, ⟨hp, hk⟩, hu⟩, hl, hh, _⟩
      have hP := ((B p).mem_finsetCells_iff _).mp hu movie
      have hJ : p ∈ J := (mem_regularPhysicalMovieBandInventory I B movie kind band p).mpr
        ⟨⟨hp, u movie, ⟨hl, hh⟩, hP⟩, hk⟩
      have h := (mem_extrudedRegion _ _ _ _ u).mp ((nativeBox p hp u).mp hu)
      exact ⟨p, hJ, h, hl, hh, h.2.2⟩
    · rintro ⟨p, hp, he, hl, hh, hFoot⟩
      obtain ⟨⟨hp', _⟩, hk⟩ := (mem_regularPhysicalMovieBandInventory I B movie kind band p).mp hp
      have ht := (nativeBox p hp' u).mpr ((mem_extrudedRegion _ _ _ _ u).mpr he)
      have hBase : (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox A movie) :=
        fun j => hNest p hp' (movie.succAbove j)
      exact ⟨⟨p, ⟨hp', hk⟩, ht⟩, hl, hh, hBase.finsetCells_subset hFoot⟩
  have interior (D : Finset (PhysicalMovieEvent ι)) (hD : D ∈ S.ordered) :
      A.lower movie + (bottom : ℤ) ≤ (S.band D).lower ∧
        (S.band D).upper ≤ A.upper movie - (top : ℤ) := by
    have hmem : D ∈ S.clusters := S.order_cover ▸ List.mem_toFinset.mpr hD
    have h := S.band_bounds D hmem
    exact ⟨h.1, h.2.2.1⟩
  have hRun := scheduledRunFamily_eventBand_readback (physicalRunInventory I kind)
    (fun r => B r.val) (fun r => (R.runFootprint r).reserve) (fun r => (physicalRunAxis r).val)
    S.ordered S.band S.assign C (fun r _ => (R.runFootprint r).geometry) (fun r _ => S.assigned r)
    hC S.order_separated interior
  change R.wrappedPhysical ∩ region = _
  rw [R.wrappedPhysical_eq_native_union_run]
  change (native ∪ (physicalRunInventory I kind).biUnion (fun r => (R.runFootprint r).reserve.finsetCells)) ∩ region = _
  rw [Finset.union_inter_distrib_right, hNative]
  change _ ∪ (_ ∩ extrudedRegion movie (S.band C).lower (S.band C).width base) = _
  rw [hRun]
  rfl

/-- The projected base available to a genuinely scheduled event is
neutral after removing its actual last-slice native holes and all
assigned oriented run reserves. -/
theorem eventAvailable_projectedCharge_zero (R : ScheduledMovieRealization S)
    (hP : TwoAxisCondition P) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells)
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ R.rawPhysical) = 0)
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.ordered) :
    let band := S.band C
    let J := regularPhysicalMovieBandInventory I B movie kind band
    let level (p : ι) := (B p).lower movie
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let F (p : ι) := (projectedLatticeBox (B p) movie).finsetCells
    let base := (projectedLatticeBox A movie).finsetCells
    finiteRegionCharge (deleteAxisPalette P movie)
      (base \ ((parkedBandPorts J band.lower band.width level len).biUnion F ∪ R.eventRunStationary C)) = 0 := by
  intro band J level len F base
  have hJ : C ∈ S.clusters := S.order_cover ▸ List.mem_toFinset.mpr hC
  have h := S.band_bounds C hJ
  change A.lower movie + (bottom : ℤ) ≤ band.lower ∧ band.lower < band.upper ∧
    band.upper ≤ A.upper movie - (top : ℤ) ∧ band.width ≤ maxWidth at h
  have hWidth := band.width_cast
  have hPos : 0 < band.width := by omega
  exact R.finalBandAvailable_projectedCharge_zero hP hM hRaw hNest hZero J
    band.lower band.width hPos level len F (R.eventRunStationary C)
    ⟨by omega, by omega⟩ (R.eventWrapped_readback C hC hNest)

end ContinuousRectangleTilings.ScheduledMovieRealization
