import Theorems.RectangleTilingsRealizedMixedUpperCap

/-! Choose the actual upper-cap collar reach after the early physical
minimum and local aperture have been fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)}
  {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
  {movie : Fin 4} {M : ℕ+} {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

def upperCapOwners (_W : ScheduledMovieRealization S) : Finset (ι ⊕ ι) :=
  let J := physicalCapInventory I A B movie true
  (J.filter fun p => (kind p).isBaseRun = false).disjSum
    (J.filter fun p => (kind p).isBaseRun = true)

theorem upperCapOwners_mem (W : ScheduledMovieRealization S) (p : ι ⊕ ι) (hp : p ∈ W.upperCapOwners) :
    (Sum.elim id id p) ∈ physicalCapInventory I A B movie true := by
  cases p with
  | inl q => exact (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)).1
  | inr q => exact (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hp)).1

structure UpperCapCollars (W : ScheduledMovieRealization S) (pad coarse width : ℕ) (radius space : ℤ) where
  footprint : (ι ⊕ ι) → HalfOpenLatticeBox 3
  card_le : W.upperCapOwners.card ≤ I.card
  owner_exact : ∀ p ∈ W.upperCapOwners,
    footprint p = projectedLatticeBox (W.physicalBox (Sum.elim id id p)) movie
  neutral : finiteRegionCharge (deleteAxisPalette P movie) ((projectedLatticeBox A movie).finsetCells \
    W.upperCapOwners.biUnion (fun p => (footprint p).finsetCells)) = 0
  exact_clip : let start := A.upper movie - (top : ℤ)
    let base := (projectedLatticeBox A movie).finsetCells
    extrudedRegion movie start top (W.upperCapOwners.biUnion (fun p => (footprint p).finsetCells)) =
      W.wrappedPhysical ∩ extrudedRegion movie start top base
  chart : MixedCapCollars P M movie (projectedLatticeBox A movie) W.upperCapOwners footprint
    (A.upper movie - (top : ℤ)) top pad coarse radius space
  growth : ∀ p ∈ W.upperCapOwners, ∀ j,
    (projectedLatticeBox (B (Sum.elim id id p)) movie).lower j - (chart.outer p).lower j ≤
      ((width + 4 * coarse + W.expansion : ℕ) : ℤ) ∧
    (chart.outer p).upper j - (projectedLatticeBox (B (Sum.elim id id p)) movie).upper j ≤
      ((width + 4 * coarse + W.expansion : ℕ) : ℤ)
  run_blank : ∀ p (hp : Sum.inr p ∈ W.upperCapOwners), (chart.collars ⟨.inr p, hp⟩).count = 0

end ContinuousRectangleTilings.ScheduledMovieRealization

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_uniform_realizedUpperCapCollars_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (pad : ℕ) (radius : ℤ) (hRad : 0 ≤ radius) :
    ∃ topFloor : ℕ, 0 < topFloor ∧
    ∀ g0 B0 reserveWidth coarse : ℕ, ∀ space : ℤ, 0 ≤ space →
    ∃ width G L : ℕ, (M : ℕ) ∣ width ∧ g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S),
      topFloor ≤ top → top < g0 → W.expansion = reserveWidth →
      (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
      (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
      ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
      finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
      Nonempty (ScheduledMovieRealization.UpperCapCollars W pad coarse width radius space) := by
  obtain ⟨topFloor, hTop, build⟩ := hP.exists_realizedMixedUpperCapCollars_four M hM movie radius hRad pad
  refine ⟨topFloor, hTop, ?_⟩
  intro g0 B0 reserveWidth coarse space hSpace
  let demand := (space + 2 * radius + (M : ℤ)).toNat
  let width := (demand + topFloor + pad + coarse + 1) * (M : ℕ)
  let G := max g0 ((6 * coarse + 1) + 2 * (width + 4 * coarse) + 2 * reserveWidth + pad)
  let L := max (g0 + 1) (max B0 reserveWidth + 2 * (width + 4 * coarse) + 1)
  have hWidth : demand + topFloor + pad + coarse + 1 ≤ width :=
    Nat.le_mul_of_pos_right _ M.pos
  have hWidthD : (M : ℕ) ∣ width := dvd_mul_left _ _
  refine ⟨width, G, L, hWidthD, le_max_left _ _, Nat.zero_lt_succ _ |>.trans_le (le_max_left _ _), ?_⟩
  intro ι inst A I B kind bottom top length gap countBound maxWidth expansion a K S W hFloor hG0 hExp hLarge hGeom hSep hZero
  have hGap : (6 * coarse + 1) + 2 * (width + 4 * coarse) + 2 * reserveWidth + pad ≤ G := le_max_right _ _
  have hSpace' : 0 ≤ space + 2 * radius + (M : ℤ) := by positivity
  have hDemand : (demand : ℤ) = space + 2 * radius + (M : ℤ) :=
    Int.toNat_of_nonneg hSpace'
  have hWide : space + 2 * radius + (M : ℤ) < (width : ℤ) := by
    rw [← hDemand]
    exact Int.ofNat_lt.mpr (by omega)
  have hCap : (top : ℤ) ≤ A.upper movie - A.lower movie := by
    have hN : g0 + 1 ≤ L := le_max_left _ _
    exact (Int.ofNat_le.mpr (show top ≤ L by omega)).trans (hLarge movie)
  have hRoom : ∀ j ≠ movie, ((max B0 W.expansion + 2 * (width + 4 * coarse) + 1 : ℕ) : ℤ) ≤ A.upper j - A.lower j := by
    rw [hExp]
    exact fun j _ => (Int.ofNat_le.mpr (le_max_right _ _)).trans (hLarge j)
  obtain ⟨Q, hN, hNeutral, hRead, hOwner, X, hGrow, hBlank⟩ := build W g0 B0 G width coarse space
    hGeom hSep hZero hFloor hG0 hCap (by omega) hWidthD hSpace hWide
    (by rw [hExp]; omega) (by rw [hExp]; omega) (by omega) hRoom
  exact ⟨⟨Sum.elim Q Q, hN, hOwner, hNeutral, hRead, X, hGrow,
    fun p hp => hBlank p (Finset.inr_mem_disjSum.mp hp)⟩⟩

end ContinuousRectangleTilings
