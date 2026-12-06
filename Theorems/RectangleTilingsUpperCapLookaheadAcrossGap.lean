import Theorems.RectangleTilingsUpperCapRecodingChoice
import Theorems.RectangleTilingsScheduledRecodingInventory
import Theorems.RectangleTilingsActualCapLookaheadGeometry

/-! Extending the final event's cap lookahead across a short stationary
gap does not add any absent physical owner. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

private theorem mem_capLookahead {α : Type} (J : Finset α) (A : HalfOpenLatticeBox 4)
    (B : α → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval) (p : α) :
    p ∈ capLookaheadInventory J A B movie band true ↔
      p ∈ physicalMovieBandInventory J B movie band ∧ p ∉ physicalCapInventory J A B movie true := by
  classical
  exact Finset.mem_sdiff

def upperCapReachBand (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters) : EventInterval :=
  ⟨(S.band C).lower, A.upper movie - (top : ℤ),
    (S.band C).ordered.trans (S.band_bounds C hC).2.2.1⟩

theorem upperCapReachBand_width (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters)
    (hNear : A.upper movie - (top : ℤ) - (S.recodingHeight : ℤ) < (S.band C).upper) :
    (S.upperCapReachBand C hC).width ≤ maxWidth + S.recodingHeight := by
  have hb := (S.band C).width_cast
  have hMax : ((S.band C).width : ℤ) ≤ maxWidth := Int.ofNat_le.mpr (S.band_bounds C hC).2.2.2
  apply Int.ofNat_le.mp
  rw [(S.upperCapReachBand C hC).width_cast]
  change A.upper movie - (top : ℤ) - (S.band C).lower ≤ (((maxWidth + S.recodingHeight : ℕ) : ℤ))
  push_cast
  omega

theorem upperCapReachBand_lookahead_readback (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters)
    (hLast : ∀ D ∈ S.clusters, D ≠ C → (S.band D).upper ≤ (S.band C).lower)
    (minimum bound clearance : ℕ) (hCap : top + 1 < minimum)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0) :
    capLookaheadInventory I A B movie (S.upperCapReachBand C hC) true =
      capLookaheadInventory I A B movie (S.band C) true := by
  let finish := A.upper movie - (top : ℤ)
  let old := S.band C
  let extend := S.upperCapReachBand C hC
  have hOld := S.band_bounds C hC
  have hExtLo : extend.lower = old.lower := rfl
  have hExtHi : extend.upper = finish := rfl
  have hOldEnd : old.upper ≤ finish := hOld.2.2.1
  ext p
  change (p ∈ capLookaheadInventory I A B movie extend true) ↔
    p ∈ capLookaheadInventory I A B movie old true
  constructor
  · intro hp
    obtain ⟨hp, hAbsent⟩ := (mem_capLookahead I A B movie extend p).mp hp
    obtain ⟨hpI, z, hz, hPhysical⟩ := (mem_physicalMovieBandInventory I B movie extend p).mp hp
    have hzLo : old.lower ≤ z := hExtLo ▸ hz.1
    have hzUp : z < finish := hExtHi ▸ hz.2
    by_cases hTime : z < old.upper
    · exact (mem_capLookahead I A B movie old p).mpr ⟨(mem_physicalMovieBandInventory I B movie old p).mpr
        ⟨hpI, z, ⟨hzLo, hTime⟩, hPhysical⟩, hAbsent⟩
    · have hGap : old.upper < finish := lt_of_le_of_lt (le_of_not_gt hTime) hzUp
      let height := (finish - old.upper).toNat
      have hHeight : (height : ℤ) = finish - old.upper := Int.toNat_of_nonneg (sub_nonneg.mpr hGap.le)
      have hPos : 0 < height := by
        have hh : (0 : ℤ) < height := by rw [hHeight]; omega
        exact_mod_cast hh
      have hEnd : old.upper + (height : ℤ) = finish := by omega
      have hInside : A.lower movie + (bottom : ℤ) ≤ old.upper ∧
          old.upper + (height : ℤ) ≤ A.upper movie - (top : ℤ) :=
        ⟨hOld.1.trans old.ordered, hEnd.le⟩
      obtain ⟨data⟩ := S.stationaryInventory_of_clearInterval old.upper height hPos hInside
        (by
          intro D hD
          by_cases he : D = C
          · subst D
            exact Or.inl le_rfl
          · exact Or.inl ((hLast D hD he).trans old.ordered))
        minimum bound clearance hGeom hSep hZero
      have hpActive := (data.active_iff p hpI z (le_of_not_gt hTime) (by omega)).mp hPhysical
      let w := finish - 1
      have hw : old.upper ≤ w ∧ w < old.upper + (height : ℤ) := by dsimp only [w]; omega
      have hW := (data.active_iff p hpI w hw.1 hw.2).mpr hpActive
      have hCapTime : A.upper movie - ((top + 1 : ℕ) : ℤ) ≤ w ∧ w < A.upper movie := by
        dsimp only [w, finish]
        push_cast
        omega
      have hTouch := ((hGeom p hpI).cap_active_iff true (top + 1) hCap w hCapTime).mp hW
      exact (hAbsent ((mem_physicalCapInventory I A B movie true p).mpr ⟨hpI, hTouch⟩)).elim
  · intro hp
    obtain ⟨hp, hAbsent⟩ := (mem_capLookahead I A B movie old p).mp hp
    obtain ⟨hpI, z, hz, hPhysical⟩ := (mem_physicalMovieBandInventory I B movie old p).mp hp
    exact (mem_capLookahead I A B movie extend p).mpr ⟨(mem_physicalMovieBandInventory I B movie extend p).mpr
      ⟨hpI, z, ⟨hz.1, hz.2.trans_le hOldEnd⟩, hPhysical⟩, hAbsent⟩

end ContinuousRectangleTilings.ScheduledDirectionalMovie
