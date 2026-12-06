import Theorems.RectangleTilingsRealizedUpperCapMachine
import Theorems.RectangleTilingsTerminalStreamCharge

/-! The actual upper-cap ports keep their own source face. Their
straight prefix to the chosen recoder cut is period-divisible and has
zero true charge; it avoids every complete lookahead guard without
shortening the original source clip or changing its normal interval.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

theorem UpperCapRecodingWindow.crossing_width_dvd {ι : Type} [DecidableEq ι]
    {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
    {movie : Fin 4} {M : ℕ+} {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (R : UpperCapRecodingWindow S) : (M : ℕ) ∣ R.crossing.width := by
  apply Int.natCast_dvd_natCast.mp
  rw [R.crossing.width_cast]
  exact Int.modEq_iff_dvd.mp R.phase

namespace ScheduledMovieRealization.UpperCapMachineOutput

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {R : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X R regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)

def crossingPrefix (p : Fin Z.ports.count) : Finset (Site 4) :=
  extrudedRegion movie R.crossing.lower R.crossing.width (Z.ports.footprint p).finsetCells

theorem active_completeGuard (complete : (ι ⊕ ι) → HalfOpenLatticeBox 3) (clearance reach : ℤ)
    (hSpace : clearance + reach ≤ space)
    (hGrowth : ∀ q ∈ W.upperCapOwners, ∀ j,
      (projectedLatticeBox (W.physicalBox (Sum.elim id id q)) movie).lower j - (complete q).lower j ≤ reach ∧
      (complete q).upper j - (projectedLatticeBox (W.physicalBox (Sum.elim id id q)) movie).upper j ≤ reach) :
    ∀ p q, q ∈ W.upperCapOwners → (Z.ports.footprint p).SeparatedBy (complete q) clearance := by
  intro p q hq
  apply Z.ports.clear_activeNativeGuard clearance reach
    (fun t => (Z.active_clear t q hq).lower_gap hSpace) (hGrowth q hq)

theorem neighbor_inventory_readback (g0 B0 G : ℕ) (hCap : top + 1 < g0)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0) :
    (R.crossing.width = 0 ∧ capLookaheadInventory I A B movie R.crossing true = ∅) ∨
      ∃ (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters),
        R.window = S.recodingInterval C ∧ S.towardCollector C = false ∧
        R.crossing = S.upperCapReachBand C hC ∧
        ∀ p q, q ∈ capLookaheadInventory I A B movie (S.band C) true →
          (Z.ports.footprint p).SeparatedBy (Y.guard q) (lookWidth : ℤ) := by
  rcases R.crossing_lookahead_readback g0 B0 G hCap hGeom hSep hZero with hEmpty |
    ⟨C, hC, hWindow, hDirection, hCrossing, hInventory⟩
  · exact Or.inl hEmpty
  · refine Or.inr ⟨C, hC, hWindow, hDirection, hCrossing, ?_⟩
    intro p q hq
    exact Z.neighbor_clear p q (hInventory.symm ▸ hq)

theorem crossingPrefix_and_original (p : Fin Z.ports.count) :
    Disjoint (Z.crossingPrefix p) (Z.ports.box p).finsetCells ∧
    Z.crossingPrefix p ∪ (Z.ports.box p).finsetCells =
      extrudedRegion movie R.window.upper (R.crossing.width + Z.ports.movieWidth p) (Z.ports.footprint p).finsetCells := by
  have hEnd : R.crossing.lower + (R.crossing.width : ℤ) = A.upper movie - (top : ℤ) := by
    have h := R.crossing.width_cast
    change R.window.upper + (R.crossing.width : ℤ) = A.upper movie - (top : ℤ)
    change (R.crossing.width : ℤ) = A.upper movie - (top : ℤ) - R.window.upper at h
    omega
  have hBox : (Z.ports.box p).finsetCells = extrudedRegion movie (A.upper movie - (top : ℤ))
      (Z.ports.movieWidth p) (Z.ports.footprint p).finsetCells := by
    rw [← Z.ports.asPeriodicMovieClip_cells p, PeriodicMovieClip.movieCells, Z.ports.asPeriodicMovieClip_endpoints p]
    rfl
  have h := extrudedRegion_append movie (Z.ports.footprint p).finsetCells R.crossing.lower R.crossing.width (Z.ports.movieWidth p)
  rw [hEnd, ← hBox] at h
  exact ⟨h.1, h.2⟩

theorem crossingPrefix_charge_zero (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)) (p : Fin Z.ports.count) :
    finiteRegionCharge P (Z.crossingPrefix p) = 0 :=
  (Z.ports.asPeriodicMovieClip p).periodic_extrusion_charge_zero hP hM R.crossing.lower R.crossing.width R.crossing_width_dvd

theorem crossingPrefix_avoids_lookahead (p : Fin Z.ports.count)
    (q : ι) (hq : q ∈ capLookaheadInventory I A B movie R.crossing true) :
    Disjoint (Z.crossingPrefix p) (W.physicalBox q).finsetCells := by
  have hSep := (Z.neighbor_clear p q hq).disjoint_finsetCells (Int.natCast_nonneg lookWidth)
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hFoot := ((mem_extrudedRegion _ _ _ _ u).mp hu).2.2
  have hProjected : movie.removeNth u ∈ (projectedLatticeBox (W.physicalBox q) movie).finsetCells := by
    apply ((projectedLatticeBox (W.physicalBox q) movie).mem_finsetCells_iff _).mpr
    intro j
    exact ((W.physicalBox q).mem_finsetCells_iff u).mp hv (movie.succAbove j)
  exact Finset.disjoint_left.mp hSep hFoot ((Y.contains_physical q hq).finsetCells_subset hProjected)

theorem crossingPrefix_family_charge_zero (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)) :
    finiteRegionCharge P (Finset.univ.biUnion fun p => Z.crossingPrefix p) = 0 := by
  have hPair : ((Finset.univ : Finset (Fin Z.ports.count)) : Set (Fin Z.ports.count)).PairwiseDisjoint Z.crossingPrefix := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (Z.ports.footprints_pairwiseDisjoint hpq)
      ((mem_extrudedRegion _ _ _ _ u).mp hu).2.2 ((mem_extrudedRegion _ _ _ _ u).mp hv).2.2
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion hPair]
  exact Finset.sum_eq_zero fun p _ => Z.crossingPrefix_charge_zero hP hM p

end ScheduledMovieRealization.UpperCapMachineOutput
end ContinuousRectangleTilings
