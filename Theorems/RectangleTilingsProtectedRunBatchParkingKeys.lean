import Theorems.RectangleTilingsGlobalProtectedRunClips

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace ContinuousRectangleTilings

theorem PeriodicMovieClip.eq_of_box_axis {M : ℕ+} {movie : Fin 4}
    {C D : PeriodicMovieClip M movie} (hBox : C.box = D.box) (hAxis : C.axis = D.axis) : C = D := by
  have hNormal : C.normal = D.normal := Fin.succAbove_right_injective hAxis
  have hStart : C.start = D.start := by
    simpa only [PeriodicMovieClip.box, extrudedBox_normal_lower] using congrArg (fun b => b.lower movie) hBox
  have hWidth : C.width = D.width := by
    have h := congrArg (fun b => b.upper movie) hBox
    simp only [PeriodicMovieClip.box, extrudedBox_normal_upper] at h
    omega
  have hFoot : C.footprint = D.footprint := by
    apply HalfOpenLatticeBox.ext
    · funext j
      simpa only [PeriodicMovieClip.box, extrudedBox_transverse_lower] using
        congrArg (fun b => b.lower (movie.succAbove j)) hBox
    · funext j
      simpa only [PeriodicMovieClip.box, extrudedBox_transverse_upper] using
        congrArg (fun b => b.upper (movie.succAbove j)) hBox
  rcases C with ⟨cf, cn, co, cp, cs, cw⟩
  rcases D with ⟨df, dn, dord, dp, ds, dw⟩
  change cf = df at hFoot
  change cn = dn at hNormal
  change cs = ds at hStart
  change cw = dw at hWidth
  subst df
  subst dn
  subst ds
  subst dw
  rfl

namespace ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
  (direction : Finset (PhysicalMovieEvent ι) → Bool)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
      (S.band (S.assign r)) (direction (S.assign r)))

def protectedBatchRunKeyEmbedding (b : Finset (PhysicalMovieEvent ι)) :
    (Σ r : ↥(S.orientedSourceGroup b), Fin (Q r.val).packet.count) ↪ S.ProtectedRunPortKey direction Q where
  toFun p := ⟨⟨p.1.val, mem_physicalRunInventory p.1.val⟩, p.2⟩
  inj' := by
    rintro ⟨r, p⟩ ⟨s, q⟩ h
    have hrs : r = s := Subtype.ext (congrArg (fun k : S.ProtectedRunPortKey direction Q => k.1.val) h)
    subst s
    have hpq : p = q := by cases h; rfl
    cases hpq
    rfl

variable (ha : 0 < a) (upper : ℕ)
    (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
      ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
    (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
    (b : Finset (PhysicalMovieEvent ι))

def protectedRunBatchGlobalKey :
    Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count ↪
      S.ProtectedRunPortKey direction Q :=
  ⟨fun p => S.protectedBatchRunKeyEmbedding direction Q b
      ((S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b).choose p),
    (S.protectedBatchRunKeyEmbedding direction Q b).injective.comp
      (S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b).choose.injective⟩

theorem protectedRunBatchGlobalKey_box (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    (S.protectedRunPortClip direction Q ha upper hWidth (S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p)).box =
      (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).box p := by
  let k := S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p
  have hBox : (S.protectedRunPortClip direction Q ha upper hWidth k).box = (Q k.1.val).packet.port k.2 :=
    ((Q k.1.val).literalPorts_withBound ha (physicalRunAxis k.1.val).property upper (hWidth k.1.val)).asPeriodicMovieClip_box k.2
  exact hBox.trans ((S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b).choose_spec p).1.symm

theorem protectedRunBatchGlobalKey_axis (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    (S.protectedRunPortClip direction Q ha upper hWidth (S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p)).axis =
      (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).normal p :=
  (S.protectedRunPortClip_axis direction Q ha upper hWidth _).trans
    ((S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b).choose_spec p).2.1.symm

theorem protectedRunBatchGlobalKey_clip (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    S.protectedRunPortClip direction Q ha upper hWidth (S.protectedRunBatchGlobalKey direction Q ha upper hWidth hDis b p) =
      (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).asPeriodicMovieClip p := by
  apply PeriodicMovieClip.eq_of_box_axis
  · exact (S.protectedRunBatchGlobalKey_box direction Q ha upper hWidth hDis b p).trans
      ((S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).asPeriodicMovieClip_box p).symm
  · exact (S.protectedRunBatchGlobalKey_axis direction Q ha upper hWidth hDis b p).trans
      ((S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).clipNormal_eq p).symm

end ScheduledDirectionalMovie
end ContinuousRectangleTilings
