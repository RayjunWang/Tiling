import Theorems.RectangleTilingsActualSourceUnionCharge
import Theorems.RectangleTilingsSplitMachineSourceCharge

/-! Run ports already reserved inside a wrapped physical hole contribute
their charge exactly once when the actual parked exterior is balanced. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top H middle gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H) gap countBound
    maxWidth oldExpansion oldA oldK}
  (W : ScheduledMovieRealization S)

theorem splitMachine_ownedOutside_clips_charge_zero {scale : ℕ} (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (hBottom : (M : ℕ) ∣ bottom)
    (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middle) (hPos : 0 < H)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (L R : ArrayBoundary P movie scale) (room : HalfOpenLatticeBox 3)
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (hOrder : ∀ j, room.lower j ≤ room.upper j)
    (hRoom : ∀ j, (M : ℤ) ∣ room.upper j - room.lower j)
    (streams : Finset (Site 4)) (hOwner : streams ∩ W.wrappedPhysical = W.runChannels) :
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∪ streams) ∩ slabL) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ streams) ∩ slabR) S.outsideStart S.rightHeight →
    finiteRegionCharge P (streams ∩ slabL) + finiteRegionCharge P (streams ∩ slabR) +
      finiteRegionCharge P (X.forward ∪ X.backward) = 0 := by
  intro base slabL slabR hLeft hRight
  let Q := finiteRegionCharge P
  let U := W.wrappedPhysical
  let portsL := (streams ∩ slabL) \ U
  let portsR := (streams ∩ slabR) \ U
  have hReserve (slab : Finset (Site 4)) :
      (U ∪ streams) ∩ slab = (U ∩ slab) ∪ ((streams ∩ slab) \ U) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hDis (slab : Finset (Site 4)) : Disjoint (U ∩ slab) ((streams ∩ slab) \ U) := by
    apply Finset.disjoint_left.mpr
    intro u hU hSource
    exact (Finset.mem_sdiff.mp hSource).2 (Finset.mem_inter.mp hU).1
  rw [hReserve slabL] at hLeft
  rw [hReserve slabR] at hRight
  have hBalance := W.splitMachine_all_source_charge_zero hP hM hBottom hH hMiddle hPos hZero
    L R portsL portsR room X hOrder hRoom hLeft hRight (hDis slabL) (hDis slabR)
  have hRunOutside : W.runChannels ⊆ slabL ∪ slabR := by
    intro u hu
    exact W.reserveDifference_subset_outside (Finset.mem_sdiff.mpr
      ⟨W.runChannels_subset_wrapped hu,
        fun hv => Finset.disjoint_left.mp W.runChannels_disjoint_rawPhysical hv hu⟩)
  have hSlabs : Disjoint slabL slabR := by
    apply Finset.disjoint_left.mpr
    intro u hL hR
    have hBefore := ((mem_extrudedRegion movie (A.lower movie) S.leftHeight base u).mp hL).2.1
    have hAfter := ((mem_extrudedRegion movie S.outsideStart S.rightHeight base u).mp hR).1
    rw [S.leftHeight_end] at hBefore
    unfold ScheduledDirectionalMovie.outsideStart at hAfter
    omega
  have hRunSplit : (streams ∩ slabL ∩ U) ∪ (streams ∩ slabR ∩ U) = W.runChannels := by
    ext u
    constructor
    · rintro h
      rw [← hOwner]
      rcases Finset.mem_union.mp h with hL | hR
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hL).1).1,
          (Finset.mem_inter.mp hL).2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hR).1).1,
          (Finset.mem_inter.mp hR).2⟩
    · intro hu
      have hBoth := hOwner.symm ▸ hu
      obtain ⟨hStream, hWrap⟩ := Finset.mem_inter.mp hBoth
      rcases Finset.mem_union.mp (hRunOutside hu) with hl | hr
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hStream, hl⟩, hWrap⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hStream, hr⟩, hWrap⟩)
  have hSplit (Z : Finset (Site 4)) : Q Z = Q (Z \ U) + Q (Z ∩ U) := by
    have hd : Disjoint (Z \ U) (Z ∩ U) := by
      apply Finset.disjoint_left.mpr
      intro u h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have he : (Z \ U) ∪ (Z ∩ U) = Z := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      tauto
    rw [← finiteRegionCharge_union _ _ _ hd, he]
  have hSum := finiteRegionCharge_union P (streams ∩ slabL ∩ U) (streams ∩ slabR ∩ U)
    (hSlabs.mono (Finset.inter_subset_left.trans Finset.inter_subset_right)
      (Finset.inter_subset_left.trans Finset.inter_subset_right))
  rw [hRunSplit] at hSum
  change Q portsL + Q portsR + Q W.runChannels + Q (X.forward ∪ X.backward) = 0 at hBalance
  change Q W.runChannels = Q (streams ∩ slabL ∩ U) + Q (streams ∩ slabR ∩ U) at hSum
  change Q (streams ∩ slabL) + Q (streams ∩ slabR) + Q (X.forward ∪ X.backward) = 0
  rw [hSum] at hBalance
  rw [hSplit (streams ∩ slabL), hSplit (streams ∩ slabR)]
  linear_combination (norm := abel) hBalance

end ContinuousRectangleTilings.ScheduledMovieRealization
