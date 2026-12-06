import Theorems.RectangleTilingsScheduledMovieRealization
import Theorems.RectangleTilingsOrientedRunExports

/-! Actual oriented run exports, grouped by their real assigned event
band. The complete realized channels are retained before any recoding. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open scoped Classical
open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
    (direction : Finset (PhysicalMovieEvent ι) → Bool)
    (Q : ∀ r : PhysicalRunIndex I kind,
      OrientedScheduledRunPacket P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K
        (S.band (S.assign r)) (direction (S.assign r)))

def orientedSourceGroup (b : Finset (PhysicalMovieEvent ι)) : Finset (PhysicalRunIndex I kind) :=
  (physicalRunInventory I kind).filter fun r => S.assign r = b

def orientedSourceRegion (b : Finset (PhysicalMovieEvent ι)) : Finset (Site 4) :=
  (S.orientedSourceGroup b).biUnion fun r => (Q r).ports

def orientedSourceUpper
    (_S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
    (expansion : ℕ) : ℕ := max expansion (maxWidth + bottom + top)

theorem orientedSourceGroup_card_le (b : Finset (PhysicalMovieEvent ι)) :
    (S.orientedSourceGroup b).card ≤ I.card := by
  have hCard : (physicalRunInventory I kind).card ≤ I.card := by
    calc
      _ = ((physicalRunInventory I kind).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ _ := Finset.card_le_card (by
        intro p hp
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp
        exact r.property.1)
  exact (Finset.card_filter_le _ _).trans hCard

theorem orientedSourceRegions_cover :
    S.clusters.biUnion (fun b => S.orientedSourceRegion direction Q b) =
      (physicalRunInventory I kind).biUnion (fun r => (Q r).ports) := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨r, (Finset.mem_filter.mp hr).1, hx⟩
  · intro hx
    obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
    have hOwner : S.assign r ∈ S.clusters := by
      rw [← S.order_cover]
      exact List.mem_toFinset.mpr (S.assigned r)
    exact Finset.mem_biUnion.mpr ⟨S.assign r, hOwner,
      Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, rfl⟩, hx⟩⟩

theorem orientedSourceRegions_cover_realization
    (hDis : Pairwise fun p q => Disjoint (Q p).reserve.finsetCells (Q q).reserve.finsetCells)
    (hAvoid : ∀ p q, q ∈ I → p.val ≠ q → Disjoint (Q p).reserve.finsetCells (B q).finsetCells) :
    S.clusters.biUnion (fun b => S.orientedSourceRegion direction Q b) =
      (ScheduledMovieRealization.ofOrientedFamily expansion a K
        (fun r => direction (S.assign r)) Q hDis hAvoid).runChannels :=
  S.orientedSourceRegions_cover direction Q

theorem orientedSourceUpper_packet (r : PhysicalRunIndex I kind) :
    (Q r).exportWidth ≤ S.orientedSourceUpper expansion := by
  have hOwner : S.assign r ∈ S.clusters := by
    rw [← S.order_cover]
    exact List.mem_toFinset.mpr (S.assigned r)
  exact max_le_max le_rfl
    (Nat.add_le_add_right (Nat.add_le_add_right (S.band_bounds _ hOwner).2.2.2 _) _)

def orientedSourceBatch (ha : 0 < a)
    (hNormal : ∀ r : PhysicalRunIndex I kind,
      (B r.val).lower (physicalRunAxis r).val < (B r.val).upper (physicalRunAxis r).val)
    (hAllowed : ∀ r : PhysicalRunIndex I kind,
      if direction (S.assign r) then (B r.val).upper movie ≠ A.upper movie
      else (B r.val).lower movie ≠ A.lower movie)
    (hDis : Pairwise fun p q => Disjoint (Q p).reserve.finsetCells (Q q).reserve.finsetCells)
    (b : Finset (PhysicalMovieEvent ι)) :
    LiteralMoviePorts M movie (if direction b then (S.band b).upper else (S.band b).lower)
      (S.orientedSourceUpper expansion) (I.card * K) (direction b) (S.orientedSourceRegion direction Q b) := by
  let runs := S.orientedSourceGroup b
  let ξ := Σ r : ↥runs, Fin (Q r.val).count
  let e : Fin (Fintype.card ξ) ≃ ξ := (Fintype.equivFin ξ).symm
  let box (p : Fin (Fintype.card ξ)) := (Q (e p).1.val).port (e p).2
  let normal (p : Fin (Fintype.card ξ)) := (physicalRunAxis (e p).1.val).val
  have hCount : Fintype.card ξ ≤ I.card * K := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∑ _r : ↥runs, K := Finset.sum_le_sum (fun r _ => (Q r.val).count_le)
      _ = runs.card * K := by simp
      _ ≤ _ := Nat.mul_le_mul_right K (S.orientedSourceGroup_card_le b)
  have hOwner (p : Fin (Fintype.card ξ)) : S.assign (e p).1.val = b :=
    (Finset.mem_filter.mp (e p).1.property).2
  refine ⟨Fintype.card ξ, hCount, box, normal, (fun p => (physicalRunAxis (e p).1.val).property),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact ((Q (e p).1.val).sourcePorts ha (hNormal _) (physicalRunAxis (e p).1.val).property (hAllowed _)).normal_pos (e p).2
  · intro p
    exact ((Q (e p).1.val).sourcePorts ha (hNormal _) (physicalRunAxis (e p).1.val).property (hAllowed _)).periodic (e p).2
  · intro p j hj
    exact ⟨sub_pos.mpr ((Q (e p).1.val).port_positive ha (hNormal _) (e p).2 j),
      ((Q (e p).1.val).port_upper_bound ha (hNormal _) (e p).2 j hj).trans
        (Int.ofNat_le.mpr (S.orientedSourceUpper_packet direction Q _))⟩
  · intro p
    have h := ((Q (e p).1.val).sourcePorts ha (hNormal _) (physicalRunAxis (e p).1.val).property (hAllowed _)).on_face (e p).2
    change (if direction (S.assign (e p).1.val) then (box p).upper movie else (box p).lower movie) =
      (if direction (S.assign (e p).1.val) then (S.band (S.assign (e p).1.val)).upper
        else (S.band (S.assign (e p).1.val)).lower) at h
    simpa only [hOwner p] using h
  · intro p q hpq
    have hIn (s : ξ) : ((Q s.1.val).port s.2).finsetCells ⊆ (Q s.1.val).reserve.finsetCells := by
      intro x hx
      exact (Q s.1.val).footprint (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨s.2, Finset.mem_univ _, hx⟩))
    have hs : Pairwise fun s t : ξ => Disjoint ((Q s.1.val).port s.2).finsetCells
        ((Q t.1.val).port t.2).finsetCells := by
      rintro ⟨r, j⟩ ⟨s, k⟩ hne
      by_cases hr : r = s
      · subst s
        exact (Q r.val).port_disjoint (fun h => hne (by cases h; rfl))
      · exact (hDis (fun he => hr (Subtype.ext he))).mono (hIn ⟨r, j⟩) (hIn ⟨s, k⟩)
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
      exact (congrArg (fun s : ξ => x ∈ ((Q s.1.val).port s.2).finsetCells)
        (e.apply_symm_apply ⟨⟨r, hr⟩, p⟩)).mpr hx

theorem orientedSourceBatch_original_port (ha : 0 < a)
    (hNormal : ∀ r : PhysicalRunIndex I kind,
      (B r.val).lower (physicalRunAxis r).val < (B r.val).upper (physicalRunAxis r).val)
    (hAllowed : ∀ r : PhysicalRunIndex I kind,
      if direction (S.assign r) then (B r.val).upper movie ≠ A.upper movie
      else (B r.val).lower movie ≠ A.lower movie)
    (hDis : Pairwise fun p q => Disjoint (Q p).reserve.finsetCells (Q q).reserve.finsetCells)
    (b : Finset (PhysicalMovieEvent ι)) (r : PhysicalRunIndex I kind)
    (hr : r ∈ S.orientedSourceGroup b) (j : Fin (Q r).count) :
    ∃ p : Fin (S.orientedSourceBatch direction Q ha hNormal hAllowed hDis b).count,
      (S.orientedSourceBatch direction Q ha hNormal hAllowed hDis b).box p = (Q r).port j ∧
      (S.orientedSourceBatch direction Q ha hNormal hAllowed hDis b).normal p = (physicalRunAxis r).val := by
  let ξ := Σ r : ↥(S.orientedSourceGroup b), Fin (Q r.val).count
  let e : Fin (Fintype.card ξ) ≃ ξ := (Fintype.equivFin ξ).symm
  refine ⟨e.symm ⟨⟨r, hr⟩, j⟩, ?_, ?_⟩
  · change (Q (e (e.symm ⟨⟨r, hr⟩, j⟩)).1.val).port
      (e (e.symm ⟨⟨r, hr⟩, j⟩)).2 = _
    rw [e.apply_symm_apply]
  · change (physicalRunAxis (e (e.symm ⟨⟨r, hr⟩, j⟩)).1.val).val = _
    rw [e.apply_symm_apply]

/-- The concrete transverse floor survives the common literal-port
interface and its finite reindexing. -/
theorem orientedSourceBatch_minimum (ha : 0 < a)
    (hNormal : ∀ r : PhysicalRunIndex I kind,
      (B r.val).lower (physicalRunAxis r).val < (B r.val).upper (physicalRunAxis r).val)
    (hAllowed : ∀ r : PhysicalRunIndex I kind,
      if direction (S.assign r) then (B r.val).upper movie ≠ A.upper movie
      else (B r.val).lower movie ≠ A.lower movie)
    (hDis : Pairwise fun p q => Disjoint (Q p).reserve.finsetCells (Q q).reserve.finsetCells)
    (b : Finset (PhysicalMovieEvent ι))
    (p : Fin (S.orientedSourceBatch direction Q ha hNormal hAllowed hDis b).count)
    (j : Fin 4)
    (hj : j ≠ (S.orientedSourceBatch direction Q ha hNormal hAllowed hDis b).normal p) :
    (a : ℤ) ≤ ((S.orientedSourceBatch direction Q ha hNormal hAllowed hDis b).box p).upper j -
      ((S.orientedSourceBatch direction Q ha hNormal hAllowed hDis b).box p).lower j := by
  let ξ := Σ r : ↥(S.orientedSourceGroup b), Fin (Q r.val).count
  let e : Fin (Fintype.card ξ) ≃ ξ := (Fintype.equivFin ξ).symm
  change j ≠ (physicalRunAxis (e p).1.val).val at hj
  change (a : ℤ) ≤ ((Q (e p).1.val).port (e p).2).upper j - ((Q (e p).1.val).port (e p).2).lower j
  exact (Q (e p).1.val).port_geometry (e p).2 |>.2.2.2 j hj

end ContinuousRectangleTilings.ScheduledDirectionalMovie
