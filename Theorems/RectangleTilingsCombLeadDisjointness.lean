import Theorems.RectangleTilingsProtectedCombFamily

/-! Exact disjointness of a full native lead and a rotated regular comb. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- A lead reaches a room through its transverse wall. Other risers use
different labels, and the deck is above or below the lead's excluded
height bands. All statements are about the full physical boxes. -/
theorem PrivateCohortComb.physical_disjoint_transverseLead {n : ℕ}
    (W : PrivateCohortComb n) (T : ℕ) (hT : 0 < T) (lead : HalfOpenLatticeBox 3) (label : ℤ)
    (hLabel : ∀ x ∈ lead.cells, x 0 / gridPitch T = label)
    (hDeck : W.level ∉ blockedCohortMeshLabels ({()} : Finset Unit) (fun _ => lead) T 2)
    (hMouth : ∀ j, W.label j = label →
      let room := W.skeleton.placedRoom T (PrivateCohortComb.terminal j)
      lead.upper 1 ≤ room.lower 1 ∨ room.upper 1 ≤ lead.lower 1) :
    Disjoint ((W.physical T hT).arena) lead.finsetCells := by
  classical
  let L := W.physical T hT
  have hVertical (j : Fin (n + 1)) (x : Site 3)
      (hx : x ∈ (L.room (PrivateCohortComb.terminal j)).cells ∪ (L.corridor (.inl j)).cells) :
      x 0 / gridPitch T = W.label j ∧
        (L.room (PrivateCohortComb.terminal j)).lower 1 ≤ x 1 ∧
          x 1 < (L.room (PrivateCohortComb.terminal j)).upper 1 := by
    have hTwin (k : Fin 3) (hk : k ≠ 2) :
        (L.corridor (.inl j)).lower k = (L.room (PrivateCohortComb.terminal j)).lower k ∧
        (L.corridor (.inl j)).upper k = (L.room (PrivateCohortComb.terminal j)).upper k := by
      change Function.update _ (2 : Fin 3) _ k = _ ∧ Function.update _ (2 : Fin 3) _ k = _
      exact ⟨Function.update_of_ne hk _ _, Function.update_of_ne hk _ _⟩
    rcases hx with hx | hx
    · exact ⟨gridRoom_interval_ediv T hT (W.roomSite (PrivateCohortComb.terminal j)) 0 (x 0) (hx 0), hx 1⟩
    · have he (k : Fin 3) (hk : k ≠ 2) : (L.room (PrivateCohortComb.terminal j)).lower k ≤ x k ∧
          x k < (L.room (PrivateCohortComb.terminal j)).upper k := by
        rw [← (hTwin k hk).1, ← (hTwin k hk).2]
        exact hx k
      exact ⟨gridRoom_interval_ediv T hT (W.roomSite (PrivateCohortComb.terminal j)) 0 (x 0) (he 0 (by decide)),
        he 1 (by decide)⟩
  have hVNo (j : Fin (n + 1)) (x : Site 3) (hx : x ∈ lead.cells)
      (hv : x ∈ (L.room (PrivateCohortComb.terminal j)).cells ∪ (L.corridor (.inl j)).cells) : False := by
    obtain ⟨he, hlo, hhi⟩ := hVertical j x hv
    have hsame : W.label j = label := he.symm.trans (hLabel x hx)
    have hm := hMouth j hsame
    change lead.upper 1 ≤ (L.room (PrivateCohortComb.terminal j)).lower 1 ∨
      (L.room (PrivateCohortComb.terminal j)).upper 1 ≤ lead.lower 1 at hm
    have hy := hx 1
    rcases hm with hm | hm <;> omega
  have hHighRoom (v : PrivateCohortComb.Room n) (hv : W.roomSite v 2 = W.level)
      (x : Site 3) (hx : x ∈ (L.room v).cells) :
      x 2 / gridPitch T = W.level :=
    (gridRoom_interval_ediv T hT (W.roomSite v) 2 (x 2) (hx 2)).trans hv
  have hHighLink (e : PrivateCohortComb.Link n) (he : (2 : Fin 3) ≠ L.axis e)
      (hv : W.roomSite (PrivateCohortComb.linkLow e) 2 = W.level)
      (x : Site 3) (hx : x ∈ (L.corridor e).cells) :
      x 2 / gridPitch T = W.level := by
    have h := hx 2
    change (W.skeleton.placedLink T e).lower 2 ≤ x 2 ∧ x 2 < (W.skeleton.placedLink T e).upper 2 at h
    change (2 : Fin 3) ≠ W.skeleton.axis e at he
    simp only [placedLink, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] at h
    exact (gridRoom_interval_ediv T hT (W.roomSite (PrivateCohortComb.linkLow e)) 2 (x 2) h).trans hv
  have hHighNo (x : Site 3) (hx : x ∈ lead.cells) (he : x 2 / gridPitch T = W.level) : False :=
    hDeck (he ▸ mem_blockedCohortMeshLabels_of_interval (Finset.mem_singleton_self ()) (hx 2))
  apply Finset.disjoint_left.mpr
  intro x hx hLead
  have hLead' := (lead.mem_finsetCells_iff x).mp hLead
  change x ∈ Finset.univ.biUnion (fun c => (L.outerBox c).finsetCells) at hx
  obtain ⟨place | place, _, h⟩ := Finset.mem_biUnion.mp hx
  · rcases place with j | j | j
    · exact hVNo j x hLead' (Or.inl (((L.room (PrivateCohortComb.terminal j)).mem_finsetCells_iff x).mp h))
    · exact hHighNo x hLead' (hHighRoom (.inr (.inl j)) rfl x (((L.room _).mem_finsetCells_iff x).mp h))
    · exact hHighNo x hLead' (hHighRoom (.inr (.inr j)) rfl x (((L.room _).mem_finsetCells_iff x).mp h))
  · rcases place with j | j | j
    · exact hVNo j x hLead' (Or.inr (((L.corridor (.inl j)).mem_finsetCells_iff x).mp h))
    · exact hHighNo x hLead' (hHighLink (.inr (.inl j)) (by change (2 : Fin 3) ≠ 1; decide)
        rfl x (((L.corridor _).mem_finsetCells_iff x).mp h))
    · exact hHighNo x hLead' (hHighLink (.inr (.inr j)) (by change (2 : Fin 3) ≠ 0; decide)
        rfl x (((L.corridor _).mem_finsetCells_iff x).mp h))

end ContinuousRectangleTilings
