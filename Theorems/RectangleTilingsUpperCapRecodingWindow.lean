import Theorems.RectangleTilingsUpperCapLookaheadAcrossGap

/-! The actual upper cap uses either a standalone inward collar or
the collector-facing collar of the unique last event core. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

structure UpperCapRecodingWindow {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K) where
  window : EventInterval
  width : window.width = S.recodingHeight
  inside : A.lower movie + (bottom : ℤ) ≤ window.lower ∧ window.upper ≤ A.upper movie - (top : ℤ)
  after_collector : S.time.lo + (length : ℤ) ≤ window.lower
  phase : window.upper ≡ A.upper movie - (top : ℤ) [ZMOD (M : ℤ)]
  location :
    (window.upper = A.upper movie - (top : ℤ) ∧ ∀ D ∈ S.clusters, (S.band D).upper ≤ window.lower) ∨
      ∃ C ∈ S.clusters, A.upper movie - (top : ℤ) - (S.recodingHeight : ℤ) < (S.band C).upper ∧
        S.towardCollector C = false ∧ window = S.recodingInterval C ∧
        ∀ D ∈ S.clusters, D ≠ C → (S.band D).upper + 2 * (S.recodingHeight : ℤ) < (S.band C).lower

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem exists_upperCapRecodingWindow : Nonempty (UpperCapRecodingWindow S) := by
  rcases S.upperCap_recoding_alternatives with hClear | ⟨C, hC, hNear, hDir, hLast⟩
  · obtain ⟨W, _, hUpper, hWidth, hLower, hCollector, hCores, _, _⟩ := S.upperCap_standalone_recoding hClear
    exact ⟨⟨W, hWidth, ⟨hLower, hUpper.le⟩, hCollector, hUpper ▸ Int.ModEq.refl _,
      Or.inl ⟨hUpper, hCores⟩⟩⟩
  · have hBefore : S.time.lo + (length : ℤ) ≤ (S.recodingInterval C).lower := by
      have h := S.towardCollector_readback C hC
      simp only [hDir, Bool.false_eq_true, if_false] at h
      have hLow : runBandLower A movie bottom (S.band C) ≤ (S.band C).lower := by
        unfold runBandLower
        split <;> omega
      have hGap : (S.recodingHeight : ℤ) ≤ gap := Int.ofNat_le.mpr S.recoding_fits_collector_gap
      simp only [recodingInterval, hDir, EventInterval.recodingWindow, Bool.false_eq_true, if_false]
      omega
    have hFinish : A.upper movie - (top : ℤ) ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] := by
      have h := S.time.chronology.phase S.time.chronology.count le_rfl
      rw [S.time.chronology.final] at h
      exact h
    exact ⟨⟨S.recodingInterval C, S.recodingInterval_width C, S.recodingInterval_inside C hC,
      hBefore, (S.recodingInterval_phases C hC).2.trans hFinish.symm,
      Or.inr ⟨C, hC, hNear, hDir, rfl, hLast⟩⟩⟩

end ScheduledDirectionalMovie

namespace UpperCapRecodingWindow

private theorem mem_upperCapLookahead {α : Type} (J : Finset α) (A : HalfOpenLatticeBox 4)
    (B : α → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval) (p : α) :
    p ∈ capLookaheadInventory J A B movie band true ↔
      p ∈ physicalMovieBandInventory J B movie band ∧ p ∉ physicalCapInventory J A B movie true := by
  classical
  exact Finset.mem_sdiff

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

def crossing (R : UpperCapRecodingWindow S) : EventInterval :=
  ⟨R.window.upper, A.upper movie - (top : ℤ), R.inside.2⟩

theorem crossing_eq_reachBand (R : UpperCapRecodingWindow S)
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters)
    (hDir : S.towardCollector C = false) (hWindow : R.window = S.recodingInterval C) :
    R.crossing = S.upperCapReachBand C hC := by
  apply EventInterval.ext
  · change R.window.upper = (S.band C).lower
    rw [hWindow]
    simp only [ScheduledDirectionalMovie.recodingInterval, hDir, EventInterval.recodingWindow,
      Bool.false_eq_true, if_false]
  · rfl

theorem crossing_width_le (R : UpperCapRecodingWindow S) : R.crossing.width ≤ maxWidth + S.recodingHeight := by
  rcases R.location with ⟨hFinish, _⟩ | ⟨C, hC, hNear, hDir, hWindow, _⟩
  · have hZero : R.crossing.width = 0 := by
      apply Int.ofNat_inj.mp
      rw [R.crossing.width_cast]
      change A.upper movie - (top : ℤ) - R.window.upper = (0 : ℤ)
      rw [hFinish, sub_self]
    rw [hZero]
    exact Nat.zero_le _
  · rw [R.crossing_eq_reachBand C hC hDir hWindow]
    exact S.upperCapReachBand_width C hC hNear

theorem crossing_lookahead_readback (R : UpperCapRecodingWindow S)
    (minimum bound clearance : ℕ) (hCap : top + 1 < minimum)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0) :
    (R.crossing.width = 0 ∧ capLookaheadInventory I A B movie R.crossing true = ∅) ∨
      ∃ (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters),
        R.window = S.recodingInterval C ∧ S.towardCollector C = false ∧
        R.crossing = S.upperCapReachBand C hC ∧
        capLookaheadInventory I A B movie R.crossing true = capLookaheadInventory I A B movie (S.band C) true := by
  rcases R.location with ⟨hFinish, _⟩ | ⟨C, hC, _, hDir, hWindow, hLast⟩
  · have hWidth : R.crossing.width = 0 := by
      apply Int.ofNat_inj.mp
      rw [R.crossing.width_cast]
      change A.upper movie - (top : ℤ) - R.window.upper = (0 : ℤ)
      rw [hFinish, sub_self]
    refine Or.inl ⟨hWidth, ?_⟩
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hpBand, _⟩ := (mem_upperCapLookahead I A B movie R.crossing p).mp hp
    obtain ⟨_, z, hz, _⟩ := (mem_physicalMovieBandInventory I B movie R.crossing p).mp hpBand
    change R.window.upper ≤ z ∧ z < A.upper movie - (top : ℤ) at hz
    omega
  · have hRead := S.upperCapReachBand_lookahead_readback C hC
      (fun D hD hne => by have h := hLast D hD hne; omega)
      minimum bound clearance hCap hGeom hSep hZero
    have hCross := R.crossing_eq_reachBand C hC hDir hWindow
    exact Or.inr ⟨C, hC, hWindow, hDir, hCross, hCross.symm ▸ hRead⟩

end UpperCapRecodingWindow
end ContinuousRectangleTilings
