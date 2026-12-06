import Theorems.RectangleTilingsActualProtectedRunAllocation
import Theorems.RectangleTilingsRealizedRunSourceBatches

/-! Use the chosen split-aware sources at their actual event owners. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
    (direction : Finset (PhysicalMovieEvent ι) → Bool)
    (Q : ∀ r : PhysicalRunIndex I kind,
      ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
        (S.band (S.assign r)) (direction (S.assign r)))

def protectedRunRealization
    (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
    (hAvoid : ∀ p q, q ∈ I → p.val ≠ q → Disjoint (Q p).packet.reserve.finsetCells (B q).finsetCells) :
    ScheduledMovieRealization S where
  expansion := expansion
  minSide := a
  portBound := K
  packet := fun r => (Q r).packet
  run_disjoint := hDis
  run_avoids_physical := hAvoid

def protectedRunSourceRegion (b : Finset (PhysicalMovieEvent ι)) : Finset (Site 4) :=
  (S.orientedSourceGroup b).biUnion fun r => (Q r).packet.ports

theorem protectedRunSourceRegions_cover
    (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
    (hAvoid : ∀ p q, q ∈ I → p.val ≠ q → Disjoint (Q p).packet.reserve.finsetCells (B q).finsetCells) :
    S.clusters.biUnion (fun b => S.protectedRunSourceRegion direction Q b) =
      (S.protectedRunRealization direction Q hDis hAvoid).runChannels := by
  ext x
  change x ∈ S.clusters.biUnion (fun b => S.protectedRunSourceRegion direction Q b) ↔
    x ∈ (physicalRunInventory I kind).biUnion (fun r => (Q r).packet.ports)
  constructor
  · intro hx
    obtain ⟨b, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨r, (Finset.mem_filter.mp hr).1, hx⟩
  · intro hx
    obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
    have ho : S.assign r ∈ S.clusters := by
      rw [← S.order_cover]
      exact List.mem_toFinset.mpr (S.assigned r)
    exact Finset.mem_biUnion.mpr ⟨S.assign r, ho, Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_filter.mpr ⟨hr, rfl⟩, hx⟩⟩

def protectedRunSourceBatch_withBound (ha : 0 < a) (upper : ℕ)
    (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
      ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
    (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
    (b : Finset (PhysicalMovieEvent ι)) :
    LiteralMoviePorts M movie (if direction b then (S.band b).upper else (S.band b).lower)
      upper (I.card * K) (direction b) (S.protectedRunSourceRegion direction Q b) := by
  let runs := S.orientedSourceGroup b
  let ξ := Σ r : ↥runs, Fin (Q r.val).packet.count
  let e : Fin (Fintype.card ξ) ≃ ξ := (Fintype.equivFin ξ).symm
  let box (p : Fin (Fintype.card ξ)) := (Q (e p).1.val).packet.port (e p).2
  let normal (p : Fin (Fintype.card ξ)) := (physicalRunAxis (e p).1.val).val
  have hCount : Fintype.card ξ ≤ I.card * K := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∑ _r : ↥runs, K := Finset.sum_le_sum (fun r _ => (Q r.val).packet.count_le)
      _ = runs.card * K := by simp
      _ ≤ _ := Nat.mul_le_mul_right K (S.orientedSourceGroup_card_le b)
  have hOwner (p : Fin (Fintype.card ξ)) : S.assign (e p).1.val = b :=
    (Finset.mem_filter.mp (e p).1.property).2
  refine ⟨Fintype.card ξ, hCount, box, normal, (fun p => (physicalRunAxis (e p).1.val).property),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact ((Q (e p).1.val).normal_periodic (e p).2).1
  · intro p
    exact ((Q (e p).1.val).normal_periodic (e p).2).2
  · intro p j hj
    exact ⟨(Int.natCast_pos.mpr ha).trans_le ((Q (e p).1.val).packet.port_minimum (e p).2 j hj),
      hWidth (e p).1.val (e p).2 j hj⟩
  · intro p
    have h := (Q (e p).1.val).on_face (e p).2
    change (if direction (S.assign (e p).1.val) then (box p).upper movie else (box p).lower movie) =
      (if direction (S.assign (e p).1.val) then (S.band (S.assign (e p).1.val)).upper
        else (S.band (S.assign (e p).1.val)).lower) at h
    simpa only [hOwner p] using h
  · intro p q hpq
    have hs : Pairwise fun s t : ξ => Disjoint ((Q s.1.val).packet.port s.2).finsetCells
        ((Q t.1.val).packet.port t.2).finsetCells := by
      rintro ⟨r, j⟩ ⟨s, k⟩ hne
      by_cases hr : r = s
      · subst s
        exact (Q r.val).packet.port_disjoint (fun h => hne (by cases h; rfl))
      · exact (hDis (fun he => hr (Subtype.ext he))).mono
          ((Q r.val).packet.port_in_reserve j) ((Q s.val).packet.port_in_reserve k)
    exact hs (e.injective.ne hpq)
  · ext x
    constructor
    · intro hx
      obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨(e p).1.val, (e p).1.property,
        Finset.mem_biUnion.mpr ⟨(e p).2, Finset.mem_univ _, hx⟩⟩
    · intro hx
      obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
      refine Finset.mem_biUnion.mpr ⟨e.symm ⟨⟨r, hr⟩, p⟩, Finset.mem_univ _, ?_⟩
      dsimp only [box]
      exact (congrArg (fun s : ξ => x ∈ ((Q s.1.val).packet.port s.2).finsetCells)
        (e.apply_symm_apply ⟨⟨r, hr⟩, p⟩)).mpr hx

def protectedRunSourceBatch (ha : 0 < a)
    (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
    (b : Finset (PhysicalMovieEvent ι)) :
    LiteralMoviePorts M movie (if direction b then (S.band b).upper else (S.band b).lower)
      (S.orientedSourceUpper expansion) (I.card * K) (direction b) (S.protectedRunSourceRegion direction Q b) := by
  apply S.protectedRunSourceBatch_withBound direction Q ha (S.orientedSourceUpper expansion) _ hDis b
  intro r p j hj
  let q := Q r
  have hWidth : max expansion ((S.band (S.assign r)).width + bottom + top) ≤ S.orientedSourceUpper expansion := by
    apply max_le_max le_rfl
    have hIn : S.assign r ∈ S.clusters := by
      rw [← S.order_cover]
      exact List.mem_toFinset.mpr (S.assigned r)
    have hr := S.band_bounds _ hIn
    omega
  exact (q.packet.width_le ha p (q.normal_periodic p).1 j hj).trans (Int.ofNat_le.mpr hWidth)


end ScheduledDirectionalMovie

end ContinuousRectangleTilings