import Theorems.RectangleTilingsRealizedUpperCapLookahead
import Theorems.RectangleTilingsSharedMovieEndpointGrid
import Theorems.RectangleTilingsForeignPaddingSeparation

/-! The preselected machine clears actual upper-cap collars by their proved raw growth. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

open ProjectedArray

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  (Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach)

/-- Registering only the bounded transverse original projections is
enough at layout time. Later cap enclosures and lookahead guards stay
away by the source growth budget already provided by their constructors. -/
theorem sharedMachine_avoids_actual_outer
    {obs : κ → HalfOpenLatticeBox 3} {J : Finset κ}
    {events side width depth margin outerMargin reserveGap : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obs side width depth margin outerMargin reserveGap)
    (hOriginal : ∀ p ∈ I, ∃ q ∈ J, obs q = projectedLatticeBox (B p) movie)
    (hGuard : 6 * coarse + 1 + max (capWidth + 4 * coarse + W.expansion) lookReach ≤ reserveGap) :
    ∀ p ∈ Y.owners, G.machine.SeparatedBy (Y.chart.outer p) (6 * (coarse : ℤ) + 1) := by
  let grow := max (capWidth + 4 * coarse + W.expansion) lookReach
  have hG : 6 * (coarse : ℤ) + 1 + (grow : ℤ) ≤ reserveGap := by exact_mod_cast hGuard
  have hNone (j : Fin 3) : G.machine.lower j - G.machine.lower j ≤ (0 : ℤ) ∧
      G.machine.upper j - G.machine.upper j ≤ (0 : ℤ) := by simp
  intro p hp
  have hActual (r : ι) (hr : r ∈ I)
      (hGrow : ∀ j, (projectedLatticeBox (B r) movie).lower j - (Y.chart.outer p).lower j ≤ (grow : ℤ) ∧
        (Y.chart.outer p).upper j - (projectedLatticeBox (B r) movie).upper j ≤ (grow : ℤ)) :
      G.machine.SeparatedBy (Y.chart.outer p) (6 * (coarse : ℤ) + 1) := by
    obtain ⟨q, hq, he⟩ := hOriginal r hr
    have h := (G.originalAvoid q hq).lower_gap hG
    rw [he] at h
    exact HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (by simpa only [add_zero] using h) hNone hGrow
  cases p with
  | inl p =>
    have hq : p ∈ W.upperCapOwners := Finset.inl_mem_disjSum.mp hp
    have hr := (mem_physicalCapInventory I A B movie true _).mp (W.upperCapOwners_mem p hq)
    apply hActual (Sum.elim id id p) hr.1
    intro j
    rw [Y.active_outer p]
    have h := X.growth p hq j
    have hb : ((capWidth + 4 * coarse + W.expansion : ℕ) : ℤ) ≤ grow :=
      Int.ofNat_le.mpr (le_max_left _ _)
    exact ⟨h.1.trans hb, h.2.trans hb⟩
  | inr p =>
    have hq : p ∈ capLookaheadInventory I A B movie Rcap.crossing true := Finset.inr_mem_disjSum.mp hp
    have hm : p ∈ physicalMovieBandInventory I B movie Rcap.crossing := by
      unfold capLookaheadInventory at hq
      exact ((@Finset.mem_sdiff ι (Classical.decEq ι) _ _ _).mp hq).1
    have hr : p ∈ I := ((mem_physicalMovieBandInventory I B movie Rcap.crossing p).mp hm).1
    apply hActual p hr
    intro j
    rw [Y.lookahead_outer p]
    have h := (Y.extent p hq).growth j
    have hb : (lookReach : ℤ) ≤ grow := Int.ofNat_le.mpr (le_max_right _ _)
    exact ⟨h.1.trans hb, h.2.trans hb⟩

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead
