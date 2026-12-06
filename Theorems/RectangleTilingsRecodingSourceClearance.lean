import Theorems.RectangleTilingsScheduledRunRecodingHandoff
import Theorems.RectangleTilingsScheduledRecodingInventory

/-! The actual stationary inventory is disjoint from the complementary
input lanes. Positive early endpoint padding suffices; no count-dependent
physical endpoint clearance is introduced. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

def recodingEmitFace (C : Finset (PhysicalMovieEvent ι)) : ℤ :=
  if S.towardCollector C then (S.band C).upper else (S.band C).lower

theorem recodingEmitFace_inside (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters)
    (hHeight : 0 < S.recodingHeight) :
    A.lower movie < S.recodingEmitFace C ∧ S.recodingEmitFace C < A.upper movie := by
  have hb := S.band_bounds C hC
  have hw := S.recodingInterval_inside C hC
  have hH : (0 : ℤ) < S.recodingHeight := Int.natCast_pos.mpr hHeight
  by_cases hd : S.towardCollector C = true
  · simp only [recodingEmitFace, if_pos hd]
    simp only [recodingInterval, EventInterval.recodingWindow, if_pos hd] at hw
    omega
  · simp only [recodingEmitFace, if_neg hd]
    simp only [recodingInterval, EventInterval.recodingWindow, if_neg hd] at hw
    omega

theorem regular_endpoint_ne_recodingEmitFace (C : Finset (PhysicalMovieEvent ι))
    (hC : C ∈ S.clusters) (hHeight : 0 < S.recodingHeight)
    (q : ι) (hq : q ∈ I) (hNonrun : (kind q).isBaseRun = false) (upper : Bool) :
    (if upper then (B q).upper movie else (B q).lower movie) ≠ S.recodingEmitFace C := by
  intro he
  have hInside := S.recodingEmitFace_inside C hC hHeight
  have hPadding : (0 : ℤ) < S.padding := Int.natCast_pos.mpr S.padding_positive
  have hFaceWindow : (S.recodingInterval C).lower ≤ S.recodingEmitFace C ∧
      S.recodingEmitFace C ≤ (S.recodingInterval C).upper := by
    by_cases hd : S.towardCollector C = true
    · simp only [recodingEmitFace, recodingInterval, EventInterval.recodingWindow, if_pos hd]
      have h := Int.natCast_nonneg S.recodingHeight
      omega
    · simp only [recodingEmitFace, recodingInterval, EventInterval.recodingWindow, if_neg hd]
      have h := Int.natCast_nonneg S.recodingHeight
      omega
  cases upper
  · change (B q).lower movie = S.recodingEmitFace C at he
    have hBoundary : (B q).lower movie ≠ A.lower movie := by omega
    obtain ⟨D, hD, _, hlo, hhi⟩ := (S.regular_events q hq hNonrun).1 hBoundary
    rcases S.recodingInterval_clear C hC D hD with h | h <;> omega
  · change (B q).upper movie = S.recodingEmitFace C at he
    have hBoundary : (B q).upper movie ≠ A.upper movie := by omega
    obtain ⟨D, hD, _, hlo, hhi⟩ := (S.regular_events q hq hNonrun).2 hBoundary
    rcases S.recodingInterval_clear C hC D hD with h | h <;> omega

private theorem recoding_mem_insertNth_box (W : HalfOpenLatticeBox 4) (movie : Fin 4)
    (z : ℤ) (x : Site 3) :
    Fin.insertNth movie z x ∈ W.finsetCells ↔
      (W.lower movie ≤ z ∧ z < W.upper movie) ∧ x ∈ (projectedLatticeBox W movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h
    refine ⟨by simpa only [Fin.insertNth_apply_same] using h movie, ?_⟩
    intro j
    simpa only [Fin.insertNth_apply_succAbove] using h (movie.succAbove j)
  · rintro ⟨hz, hx⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · simpa only [Fin.insertNth_apply_same] using hz
    · simpa only [Fin.insertNth_apply_succAbove] using hx k

theorem recoding_sourceFootprints_disjoint_stationary (C : Finset (PhysicalMovieEvent ι))
    (hC : C ∈ S.clusters) (hHeight : 0 < S.recodingHeight)
    {g0 B0 G upper bound : ℕ} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie (S.recodingEmitFace C) upper bound (S.towardCollector C) U)
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind
      (S.recodingInterval C).lower S.recodingHeight)
    (hSource : Disjoint U (I.biUnion fun q => (B q).finsetCells)) :
    ∀ p q, q ∈ V.active → Disjoint (T.footprint p).finsetCells
      (projectedLatticeBox (B q) movie).finsetCells := by
  intro p q hq
  have hqI := V.subset hq
  have hqKind := V.nonrun q hq
  have hW := (S.recodingInterval C).width_cast
  rw [S.recodingInterval_width C] at hW
  have hH : (0 : ℤ) < S.recodingHeight := Int.natCast_pos.mpr hHeight
  let face := S.recodingEmitFace C
  let probe := if S.towardCollector C then face - 1 else face
  have hRaw : (B q).lower movie ≤ probe ∧ probe < (B q).upper movie := by
    by_cases hd : S.towardCollector C = true
    · have hLow : (S.recodingInterval C).lower = face := by
        simp only [face, recodingEmitFace, recodingInterval, EventInterval.recodingWindow, if_pos hd]
      have hActive := (V.active_iff q hqI (S.recodingInterval C).lower le_rfl (by omega)).mpr hq
      have hNe := S.regular_endpoint_ne_recodingEmitFace C hC hHeight q hqI hqKind false
      change (B q).lower movie ≠ face at hNe
      dsimp only [probe]
      rw [if_pos hd]
      rw [hLow] at hActive
      omega
    · have hHigh : (S.recodingInterval C).upper = face := by
        simp only [face, recodingEmitFace, recodingInterval, EventInterval.recodingWindow, if_neg hd]
      have hActive := (V.active_iff q hqI ((S.recodingInterval C).upper - 1) (by omega) (by omega)).mpr hq
      have hNe := S.regular_endpoint_ne_recodingEmitFace C hC hHeight q hqI hqKind true
      change (B q).upper movie ≠ face at hNe
      dsimp only [probe]
      rw [if_neg hd]
      rw [hHigh] at hActive
      omega
  have hPort : (T.box p).lower movie ≤ probe ∧ probe < (T.box p).upper movie := by
    have hPositive := (T.transverse p movie (T.normal_ne p).symm).1
    have hFace := T.on_face p
    by_cases hd : S.towardCollector C = true
    · simp only [if_pos hd] at hFace
      change (T.box p).upper movie = face at hFace
      dsimp only [probe]
      rw [if_pos hd]
      omega
    · simp only [if_neg hd] at hFace
      change (T.box p).lower movie = face at hFace
      dsimp only [probe]
      rw [if_neg hd]
      omega
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hPortCell : Fin.insertNth movie probe x ∈ (T.box p).finsetCells :=
    (recoding_mem_insertNth_box (T.box p) movie probe x).mpr ⟨hPort, hx⟩
  have hSourceCell : Fin.insertNth movie probe x ∈ U := by
    have hMem : Fin.insertNth movie probe x ∈ Finset.univ.biUnion (fun p => (T.box p).finsetCells) :=
      Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hPortCell⟩
    exact T.cover ▸ hMem
  have hRawCell : Fin.insertNth movie probe x ∈ I.biUnion (fun q => (B q).finsetCells) :=
    Finset.mem_biUnion.mpr ⟨q, hqI, (recoding_mem_insertNth_box (B q) movie probe x).mpr ⟨hRaw, hy⟩⟩
  exact Finset.disjoint_left.mp hSource hSourceCell hRawCell

theorem recoding_inputRegion_disjoint_stationary (C : Finset (PhysicalMovieEvent ι))
    (hC : C ∈ S.clusters) (hHeight : 0 < S.recodingHeight)
    {g0 B0 G upper bound : ℕ} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie (S.recodingEmitFace C) upper bound (S.towardCollector C) U)
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind
      (S.recodingInterval C).lower S.recodingHeight)
    (hSource : Disjoint U (I.biUnion fun q => (B q).finsetCells))
    {base : HalfOpenLatticeBox 3} {κ : Type} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {minimum central laneGap margin : ℕ}
    (L : T.RecodingLayout (S.recodingInterval C) base J obstacle minimum central laneGap margin) :
    Disjoint L.inputRegion
      (extrudedRegion movie (S.recodingInterval C).lower S.recodingHeight
        (V.active.biUnion fun q => (projectedLatticeBox (B q) movie).finsetCells)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
  have hx' : movie.removeNth x ∈ (T.footprint p).finsetCells :=
    ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2
  obtain ⟨q, hq, hy'⟩ := Finset.mem_biUnion.mp ((mem_extrudedRegion _ _ _ _ _).mp hy).2.2
  exact Finset.disjoint_left.mp
    (S.recoding_sourceFootprints_disjoint_stationary C hC hHeight T V hSource p q hq) hx' hy'

end ContinuousRectangleTilings.ScheduledDirectionalMovie
