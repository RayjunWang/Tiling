import Theorems.RectangleTilingsActualCapStartupScalars

/-! Select the actual upper lookahead width before the final top residue,
using the original regular footprints and the same native cap chart. -/

set_option autoImplicit false
set_option maxHeartbeats 13000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

def ActualCapRawLookaheadAt
    (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (cutoff : ℕ)
    (E : ActualCapStartupScalars M) (C : ActualCapLateScalars M)
    (g0 B0 reserveWidth coarse capWidth maxWidth recodingHeight bottom topBound lookWidth clearance ambient : ℕ) : Prop :=
  ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
    {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
    {top length gap countBound expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    (X : ScheduledMovieRealization.UpperCapCollars W E.capPad coarse capWidth E.radius (C.space : ℤ))
    (T : UpperCapRecodingWindow S),
    W.expansion = reserveWidth → S.recodingHeight = recodingHeight →
    0 < bottom → 0 < top → 0 < g0 → cutoff ≤ top → top ≤ topBound →
    (∀ j, (ambient : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 clearance (kind p)) →
    (I : Set ι).Pairwise (fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) →
    Nonempty (ScheduledMovieRealization.UpperCapLookahead X T (fun p => projectedLatticeBox (B p) movie) lookWidth
      (max (B0 + 2 * lookWidth + (M : ℕ)) (W.expansion + lookWidth + 4 * coarse)))

def ActualCapRawLookaheadCompiler (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (cutoff : ℕ) : Prop :=
  ∀ (E : ActualCapStartupScalars M) (C : ActualCapLateScalars M)
    (g0 B0 reserveWidth coarse capWidth maxWidth recodingHeight bottom topBound : ℕ),
    ∃ lookWidth G L : ℕ,
      (M : ℕ) ∣ lookWidth ∧ 2 * (C.space : ℤ) ≤ (lookWidth : ℤ) ∧ g0 ≤ G ∧ 0 < L ∧
      ActualCapRawLookaheadAt P M movie cutoff E C g0 B0 reserveWidth coarse capWidth maxWidth recodingHeight
        bottom topBound lookWidth G L

theorem TwoAxisCondition.exists_actualCapRawLookaheadCompiler
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)) (movie : Fin 4) :
    ∃ cutoff, ActualCapRawLookaheadCompiler P M movie cutoff := by
  obtain ⟨cutoff, look⟩ := hP.exists_uniformRealizedUpperCapLookahead_beforeTop_four M hM
  refine ⟨cutoff, ?_⟩
  intro E C g0 B0 reserveWidth coarse capWidth maxWidth recodingHeight bottom topBound
  obtain ⟨lookWidth, G, L, hPer, hSpace, hG, hL, solve⟩ :=
    look g0 B0 E.capPad coarse capWidth 0 reserveWidth maxWidth recodingHeight bottom topBound
      E.radius C.space (Int.natCast_nonneg _)
  refine ⟨lookWidth, G, L, hPer, hSpace, hG, hL, ?_⟩
  intro ι _ A I B kind top length gap countBound expansion a K S W X T hExp hRec hBottom hTop
    hG0 hCut hTopBound hAmbient hGeom hSep
  let raw (p : ι) := projectedLatticeBox (B p) movie
  have hReg (p : ι) (hp : p ∈ capLookaheadInventory I A B movie T.crossing true)
      (_ : (kind p).isBaseRun = false) :
      (raw p).IsNestedIn (projectedLatticeBox A movie) ∧ (raw p).IsNestedIn (raw p) ∧
        ∀ j, (raw p).lower j - (raw p).lower j ≤ (0 : ℕ) ∧ (raw p).upper j - (raw p).upper j ≤ (0 : ℕ) := by
    have hp' := ((@Finset.mem_sdiff ι (Classical.decEq ι) _ _ _).mp hp).1
    have hn := (hGeom p (((mem_physicalMovieBandInventory I B movie T.crossing p).mp hp').1)).nested
    exact ⟨fun j => hn (movie.succAbove j), fun j => ⟨le_rfl, (hn (movie.succAbove j)).2.1, le_rfl⟩, by simp⟩
  obtain ⟨Y⟩ := solve W X T raw hExp hRec hBottom hTop hG0 hCut hTopBound hAmbient hGeom hSep hReg
  simpa only [Nat.zero_add] using (show Nonempty _ from ⟨Y⟩)

end ContinuousRectangleTilings