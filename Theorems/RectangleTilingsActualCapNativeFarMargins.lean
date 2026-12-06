import Theorems.RectangleTilingsActualGuardedCapBank
import Theorems.RectangleTilingsAnnularGrid

/-! An emitting physical collar belongs to a bounded native owner.
The actual complete-run, lookahead, and bank enclosures are blank. -/

set_option autoImplicit false
set_option maxHeartbeats 12500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  (Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach)

theorem chart_actual_native_far {ζ : Type} (bank : Finset ζ) (blank : ζ → HalfOpenLatticeBox 3)
    (C : MixedCapCollars P M movie (projectedLatticeBox A movie) (Y.owners.disjSum bank)
      (Sum.elim Y.footprint blank) (A.upper movie - (top : ℤ)) top pad coarse radius space)
    {g0 B0 G far : ℕ}
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hRoom : ∀ j : Fin 3,
      (2 * (far : ℤ) + (B0 : ℤ) + 2 * ((capWidth + 4 * coarse + W.expansion : ℕ) : ℤ)) ≤
        (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (hOuter : ∀ p, C.outer (.inl p) = Y.chart.outer p)
    (hOld : ∀ q : ↥Y.owners,
      (C.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = (Y.chart.collars q).count)
    (hBlank : ∀ q : ↥bank, (C.collars ⟨.inr q.val, Finset.inr_mem_disjSum.mpr q.property⟩).count = 0) :
    ∀ (q : ↥(Y.owners.disjSum bank)) (p : Fin (C.collars q).count),
    let base := projectedLatticeBox A movie
    let j := (C.collars q).normal p
    (far : ℤ) ≤ ((C.collars q).box p).lower j - base.lower j ∨
      (far : ℤ) ≤ base.upper j - ((C.collars q).box p).upper j := by
  intro q p base j
  have hSmall : ∃ r ∈ I, (kind r).isBaseRun = false ∧
      C.outer q.val = X.chart.outer (.inl r) ∧ Sum.inl r ∈ W.upperCapOwners := by
    obtain ⟨q, hq⟩ := q
    rcases q with q | q
    · let old : ↥Y.owners := ⟨q, Finset.inl_mem_disjSum.mp hq⟩
      have hC : (C.collars ⟨.inl q, hq⟩).count = (Y.chart.collars old).count := hOld old
      rcases q with q | q
      · have hq' : q ∈ W.upperCapOwners := Finset.inl_mem_disjSum.mp old.property
        have hY := Y.active_count ⟨q, hq'⟩
        rcases q with r | r
        · obtain ⟨hCap, hNative⟩ := Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hq')
          have hi := ((mem_physicalCapInventory I A B movie true r).mp hCap).1
          exact ⟨r, hi, hNative, (hOuter (.inl (.inl r))).trans (Y.active_outer (.inl r)), hq'⟩
        · have hZero := hC.trans (hY.trans (X.run_blank r hq'))
          exact ((Nat.not_lt_zero p.val) (hZero ▸ p.isLt)).elim
      · have hp' := Finset.inr_mem_disjSum.mp old.property
        have hZero := hC.trans (Y.no_outlets q hp')
        exact ((Nat.not_lt_zero p.val) (hZero ▸ p.isLt)).elim
    · have hZero := hBlank ⟨q, Finset.inr_mem_disjSum.mp hq⟩
      exact ((Nat.not_lt_zero p.val) (hZero ▸ p.isLt)).elim
  obtain ⟨r, hr, hNative, hOuterEq, hrCap⟩ := hSmall
  have hw := (hGeom r hr).projected_width_bound hNative j
  have hg := X.growth (.inl r) hrCap j
  change (projectedLatticeBox (B r) movie).lower j - (X.chart.outer (Sum.inl r)).lower j ≤ _ ∧
    (X.chart.outer (Sum.inl r)).upper j - (projectedLatticeBox (B r) movie).upper j ≤ _ at hg
  have ho : (C.outer q.val).upper j - (C.outer q.val).lower j ≤
      (B0 : ℤ) + 2 * ((capWidth + 4 * coarse + W.expansion : ℕ) : ℤ) := by
    rw [hOuterEq]
    omega
  have hb := (C.collars q).normal_bounds p
  change ((C.collars q).box p).lower j =
      (annularGridInterval (C.outer q.val) ((Sum.elim Y.footprint blank) q.val) j (some ((C.collars q).side p))).1 ∧
    ((C.collars q).box p).upper j =
      (annularGridInterval (C.outer q.val) ((Sum.elim Y.footprint blank) q.val) j (some ((C.collars q).side p))).2 at hb
  have hInside := C.inner q.val q.property j
  have hSub : (C.outer q.val).lower j ≤ ((C.collars q).box p).lower j ∧
      ((C.collars q).box p).upper j ≤ (C.outer q.val).upper j := by
    cases h : (C.collars q).side p <;> simp only [h, annularGridInterval] at hb <;> omega
  have hRoom' := hRoom j
  change 2 * (far : ℤ) + (B0 : ℤ) + 2 * ((capWidth + 4 * coarse + W.expansion : ℕ) : ℤ) ≤
    base.upper j - base.lower j at hRoom'
  omega

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead
