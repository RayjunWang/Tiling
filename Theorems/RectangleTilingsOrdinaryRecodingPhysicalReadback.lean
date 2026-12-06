import Theorems.RectangleTilingsRecodingSourceClearance
import Theorems.RectangleTilingsCohortPhysicalOverlay
import Theorems.RectangleTilingsActualEventTagModes

/-! The ordinary event's top-active physical columns persist into its recoding window. -/

set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open LiteralCohortTags

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

/-- The actual active physical set of the following recoding interval is
contained in the exit-facing set of the ordinary event compiler. -/
theorem recodingActive_subset_eventExitColumns (C : Finset (PhysicalMovieEvent ι))
    (hC : C ∈ S.clusters) (hHeight : 0 < S.recodingHeight)
    {g0 B0 G : ℕ}
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind
      (S.recodingInterval C).lower S.recodingHeight)
    (sub : EventInterval) (hPos : sub.lower < sub.upper)
    (hFace : if S.towardCollector C then sub.upper = S.recodingEmitFace C
      else sub.lower = S.recodingEmitFace C) :
    let inv := regularPhysicalMovieBandInventory I B movie kind sub
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let level (p : ι) := if S.towardCollector C then (B p).lower movie
      else sub.lower + sub.upper - ((B p).lower movie + (len p : ℤ))
    V.active ⊆ parkedBandPorts inv sub.lower sub.width level len := by
  classical
  intro inv len level p hp
  have hpI := V.subset hp
  have hk := V.nonrun p hp
  have hWindow := (S.recodingInterval C).width_cast
  rw [S.recodingInterval_width C] at hWindow
  have hTime := Int.natCast_pos.mpr hHeight
  have hSubWidth := sub.width_cast
  let face := S.recodingEmitFace C
  let probe := if S.towardCollector C then face - 1 else face
  have hProbe : sub.lower ≤ probe ∧ probe < sub.upper := by
    by_cases hd : S.towardCollector C = true
    · simp only [probe, face, if_pos hd] at hFace ⊢
      omega
    · simp only [probe, face, if_neg hd] at hFace ⊢
      omega
  have hRaw : (B p).lower movie ≤ probe ∧ probe < (B p).upper movie := by
    by_cases hd : S.towardCollector C = true
    · have he : (S.recodingInterval C).lower = face := by
        simp only [face, recodingEmitFace, recodingInterval, EventInterval.recodingWindow, if_pos hd]
      have hActive := (V.active_iff p hpI (S.recodingInterval C).lower le_rfl (by omega)).mpr hp
      have hNe := S.regular_endpoint_ne_recodingEmitFace C hC hHeight p hpI hk false
      change (B p).lower movie ≠ face at hNe
      rw [he] at hActive
      simp only [probe, if_pos hd]
      omega
    · have he : (S.recodingInterval C).upper = face := by
        simp only [face, recodingEmitFace, recodingInterval, EventInterval.recodingWindow, if_neg hd]
      have hActive := (V.active_iff p hpI ((S.recodingInterval C).upper - 1) (by omega) (by omega)).mpr hp
      have hNe := S.regular_endpoint_ne_recodingEmitFace C hC hHeight p hpI hk true
      change (B p).upper movie ≠ face at hNe
      rw [he] at hActive
      simp only [probe, if_neg hd]
      omega
  have hMem : p ∈ inv := (mem_regularPhysicalMovieBandInventory I B movie kind sub p).mpr
    ⟨⟨hpI, ⟨probe, hProbe, hRaw⟩⟩, hk⟩
  have hLen : (len p : ℤ) = (B p).upper movie - (B p).lower movie :=
    Int.toNat_of_nonneg (by omega)
  refine Finset.mem_filter.mpr ⟨hMem, ?_, ?_, ?_⟩
  · exact Int.natCast_pos.mp (by omega)
  all_goals
    by_cases hd : S.towardCollector C = true
    · simp only [level, probe, face, if_pos hd] at hFace hRaw ⊢
      omega
    · simp only [level, probe, face, if_neg hd] at hFace hRaw ⊢
      omega

end ContinuousRectangleTilings.ScheduledDirectionalMovie
