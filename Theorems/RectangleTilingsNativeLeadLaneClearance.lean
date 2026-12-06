import Theorems.RectangleTilingsReindexNativeLead

/-! Literal transverse-coordinate exclusion for native leads and regular risers. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- A finite forbidden label blocks the entire physical interval,
including negative lattice coordinates and the full outer room width. -/
theorem disjoint_of_meshCoordinate_not_blocked {ι : Type*} {S : Finset ι}
    (R : ι → HalfOpenLatticeBox 3) (T : ℕ) (j : Fin 3) (label : ℤ)
    {U : Set (Site 3)} (hLane : ∀ x ∈ U, x j / gridPitch T = label)
    (hLabel : label ∉ blockedCohortMeshLabels S R T j) (i : ι) (hi : i ∈ S) :
    Disjoint U (R i).cells := by
  apply Set.disjoint_left.mpr
  intro x hx hxR
  exact hLabel ((hLane x hx) ▸ mem_blockedCohortMeshLabels_of_interval hi (hxR j))

theorem nativeWideLeadTube_tangent_label (R : HalfOpenLatticeBox 3) (T : ℕ) (hT : 0 < T)
    (coarse : Site 3) (reflected : Bool) (j : Fin 3) (hj : j ≠ 2)
    (x : Site 3) (hx : x ∈ (nativeWideLeadTube R T coarse reflected false).cells) :
    x j / gridPitch T = coarse j := by
  apply gridRoom_interval_ediv T hT coarse j (x j)
  simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hx j

theorem placedGridRoom_reindexed_label (T : ℕ) (hT : 0 < T) (p : Site 3) (e : Fin 3 ≃ Fin 3)
    (j : Fin 3) (x : Site 3) (hx : x ∈ ((placedGridRoom T p).reindex e).cells) :
    x j / gridPitch T = p (e j) :=
  gridRoom_interval_ediv T hT p (e j) (x j) (hx j)

theorem RectilinearNetworkSkeleton.placedLink_reindexed_label {V E : Type}
    (K : RectilinearNetworkSkeleton V E) (T : ℕ) (hT : 0 < T) (edge : E)
    (e : Fin 3 ≃ Fin 3) (j : Fin 3) (hj : e j ≠ K.axis edge)
    (x : Site 3) (hx : x ∈ ((K.placedLink T edge).reindex e).cells) :
    x j / gridPitch T = K.site (K.left edge) (e j) := by
  apply gridRoom_interval_ediv T hT (K.site (K.left edge)) (e j) (x j)
  have h := hx j
  change (K.placedLink T edge).lower (e j) ≤ x j ∧ x j < (K.placedLink T edge).upper (e j) at h
  simpa [placedLink, placedRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using h

/-- The actual room and the entire first riser of the rotated comb
avoid every box registered in one of their two fixed physical
coordinates. A long rod may be registered only on its short side. -/
theorem PrivateCohortComb.transverseRiser_avoids_blocked {n : ℕ} (W : PrivateCohortComb n)
    (e : Fin 3 ≃ Fin 3) (T : ℕ) (hT : 0 < T) (terminal : Fin (n + 1))
    (coarse : Site 3) (hSite : W.roomSite (PrivateCohortComb.terminal terminal) = reindexSite e coarse)
    {ι : Type} (I : Finset ι) (R : ι → HalfOpenLatticeBox 3)
    (j : Fin 3) (hj : e.symm j ≠ 2)
    (hLabel : coarse j ∉ blockedCohortMeshLabels I R T j) :
    let room := W.skeleton.placedRoom T (PrivateCohortComb.terminal terminal)
    let link := W.skeleton.placedLink T (Sum.inl terminal)
    ∀ i ∈ I, Disjoint ((room.reindex e.symm).cells ∪ (link.reindex e.symm).cells) (R i).cells := by
  intro room link i hi
  apply disjoint_of_meshCoordinate_not_blocked R T j (coarse j) _ hLabel i hi
  intro x hx
  rcases hx with hx | hx
  · have h := placedGridRoom_reindexed_label T hT (W.roomSite (PrivateCohortComb.terminal terminal))
      e.symm j x hx
    simpa [hSite] using h
  · have h := W.skeleton.placedLink_reindexed_label T hT (Sum.inl terminal) e.symm j hj x hx
    change x j / gridPitch T = W.roomSite (PrivateCohortComb.terminal terminal) (e.symm j) at h
    simpa [hSite] using h

/-- The finite fine-label exclusions can be computed before the
native apertures are chosen. They exclude the corresponding coarse
room labels after the literal widening. -/
theorem wideNativeCoarseLabel_not_blocked {enlargement : ℕ} {fine coarse : ℤ} {used : Finset ℤ}
    (hPhase : fine = wideNativeFineLabel enlargement coarse)
    (hFine : fine ∉ used.image (wideNativeFineLabel enlargement)) : coarse ∉ used := by
  intro hc
  exact hFine (Finset.mem_image.mpr ⟨coarse, hc, hPhase.symm⟩)

/-- Every full native lead and its regular room keep the same
prescribed lateral coordinate. Distinct late labels therefore protect
the whole pair, rather than just the room anchors. -/
theorem nativeWideLeadRoom_tangent_label (R : HalfOpenLatticeBox 3) (T : ℕ) (hT : 0 < T)
    (coarse : Site 3) (reflected : Bool) (j : Fin 3) (hj : j ≠ 2)
    (x : Site 3) (hx : x ∈ (placedGridRoom T coarse).cells ∪
      (nativeWideLeadTube R T coarse reflected false).cells) :
    x j / gridPitch T = coarse j :=
  hx.elim (fun h => gridRoom_interval_ediv T hT coarse j (x j) (h j))
    (nativeWideLeadTube_tangent_label R T hT coarse reflected j hj x)

theorem disjoint_of_distinct_meshCoordinate (T : ℕ) (j : Fin 3) {p q : ℤ} {U V : Set (Site 3)}
    (hU : ∀ x ∈ U, x j / gridPitch T = p) (hV : ∀ x ∈ V, x j / gridPitch T = q)
    (hneq : p ≠ q) : Disjoint U V :=
  Set.disjoint_left.mpr fun x hx hy => hneq ((hU x hx).symm.trans (hV x hy))

theorem nativeWideLeadRoom_disjoint_of_distinct_label (R S : HalfOpenLatticeBox 3)
    (T : ℕ) (hT : 0 < T) (p q : Site 3) (side side' : Bool)
    (j : Fin 3) (hj : j ≠ 2) (hneq : p j ≠ q j) :
    Disjoint ((placedGridRoom T p).cells ∪ (nativeWideLeadTube R T p side false).cells)
      ((placedGridRoom T q).cells ∪ (nativeWideLeadTube S T q side' false).cells) :=
  disjoint_of_distinct_meshCoordinate T j
    (nativeWideLeadRoom_tangent_label R T hT p side j hj)
    (nativeWideLeadRoom_tangent_label S T hT q side' j hj) hneq

end ContinuousRectangleTilings
