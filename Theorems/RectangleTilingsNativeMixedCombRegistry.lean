import Theorems.RectangleTilingsNativeLeadBulkReadback

/-! The regular comb registers both frozen native rooms and stationary rods. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

variable {V ρ : Type} [Fintype V]

/-- The auxiliary long-axis designation for a bounded native room is
the same one used by the protected lead allocator: the comb must avoid
its old-two interval but can use the inherited old-one tangent label. -/
def nativeMixedObstacleAxis (long : ρ → Fin 3) : V ⊕ ρ → Fin 3 :=
  Sum.elim (fun _ => 1) long

private theorem mem_nativeMixed_label_left (S : Finset ρ) (raw : V → HalfOpenLatticeBox 3)
    (obstacle : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3) (mesh : ℕ) (p : ℤ) :
    let e := cohortRoutingAxes
    let reg := (Finset.univ : Finset V).disjSum S
    let box := fun r => (Sum.elim raw obstacle r).reindex e
    let axis := fun r => e.symm (nativeMixedObstacleAxis long r)
    p ∈ blockedCohortMeshLabels (reg.filter fun r => axis r ≠ 0) box mesh 0 ↔
      p ∈ blockedCohortMeshLabels (S.filter fun r => long r ≠ 1) obstacle mesh 1 := by
  classical
  intro e reg box axis
  have hel (v : V) : axis (.inl v) = 0 := by
    change e.symm 1 = 0
    rw [Equiv.symm_apply_eq]
    simp [e]
  have her (r : ρ) : axis (.inr r) = 0 ↔ long r = 1 := by
    change e.symm (long r) = 0 ↔ _
    rw [Equiv.symm_apply_eq]
    simp [e]
  simp only [blockedCohortMeshLabels, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨v | r, ⟨hr, haxis⟩, hp⟩
    · exact (haxis (hel v)).elim
    · refine ⟨r, ⟨Finset.inr_mem_disjSum.mp hr, fun h => haxis ((her r).mpr h)⟩, ?_⟩
      simpa only [box, HalfOpenLatticeBox.reindex, Sum.elim_inr, e, cohortRoutingAxes_zero] using hp
  · rintro ⟨r, ⟨hr, haxis⟩, hp⟩
    refine ⟨.inr r, ⟨Finset.inr_mem_disjSum.mpr hr, fun h => haxis ((her r).mp h)⟩, ?_⟩
    simpa only [box, HalfOpenLatticeBox.reindex, Sum.elim_inr, e, cohortRoutingAxes_zero] using hp

private theorem mem_nativeMixed_label_right (S : Finset ρ) (raw : V → HalfOpenLatticeBox 3)
    (obstacle : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3) (mesh : ℕ) (p : ℤ) :
    let e := cohortRoutingAxes
    let reg := (Finset.univ : Finset V).disjSum S
    let box := fun r => (Sum.elim raw obstacle r).reindex e
    let axis := fun r => e.symm (nativeMixedObstacleAxis long r)
    p ∈ blockedCohortMeshLabels (reg.filter fun r => axis r = 0) box mesh 1 ↔
      p ∈ blockedCohortMeshLabels Finset.univ raw mesh 2 ∨
        p ∈ blockedCohortMeshLabels (S.filter fun r => long r = 1) obstacle mesh 2 := by
  classical
  intro e reg box axis
  have hel (v : V) : axis (.inl v) = 0 := by
    change e.symm 1 = 0
    rw [Equiv.symm_apply_eq]
    simp [e]
  have her (r : ρ) : axis (.inr r) = 0 ↔ long r = 1 := by
    change e.symm (long r) = 0 ↔ _
    rw [Equiv.symm_apply_eq]
    simp [e]
  simp only [blockedCohortMeshLabels, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨v | r, ⟨hr, haxis⟩, hp⟩
    · exact Or.inl ⟨v, Finset.mem_univ _, by
        simpa only [box, HalfOpenLatticeBox.reindex, Sum.elim_inl, e, cohortRoutingAxes_one] using hp⟩
    · exact Or.inr ⟨r, ⟨Finset.inr_mem_disjSum.mp hr, (her r).mp haxis⟩, by
        simpa only [box, HalfOpenLatticeBox.reindex, Sum.elim_inr, e, cohortRoutingAxes_one] using hp⟩
  · rintro (⟨v, hv, hp⟩ | ⟨r, ⟨hr, haxis⟩, hp⟩)
    · exact ⟨.inl v, ⟨Finset.inl_mem_disjSum.mpr hv, hel v⟩, by
        simpa only [box, HalfOpenLatticeBox.reindex, Sum.elim_inl, e, cohortRoutingAxes_one] using hp⟩
    · exact ⟨.inr r, ⟨Finset.inr_mem_disjSum.mpr hr, (her r).mpr haxis⟩, by
        simpa only [box, HalfOpenLatticeBox.reindex, Sum.elim_inr, e, cohortRoutingAxes_one] using hp⟩

/-- The two actual late labels satisfy the exclusions of the complete
comb registry, including every native room and every stationary rod. -/
theorem nativeLead_labels_avoid_mixed_registry
    (S : Finset ρ) (raw : V → HalfOpenLatticeBox 3) (obstacle : ρ → HalfOpenLatticeBox 3)
    (long : ρ → Fin 3) (mesh : ℕ) (old q : Site 3)
    (hKeep : q 1 = old 1)
    (hOld : old 1 ∉ stationaryLeadBans S obstacle long mesh 1)
    (hRaw : q 2 ∉ blockedCohortMeshLabels Finset.univ raw mesh 2)
    (hRay : q 2 ∉ blockedCohortMeshLabels (S.filter fun r => long r = 1) obstacle mesh 2) :
    let e := cohortRoutingAxes
    let reg := (Finset.univ : Finset V).disjSum S
    let box := fun r => (Sum.elim raw obstacle r).reindex e
    let axis := fun r => e.symm (nativeMixedObstacleAxis long r)
    q 1 ∉ blockedCohortMeshLabels (reg.filter fun r => axis r ≠ 0) box mesh 0 ∧
      q 2 ∉ blockedCohortMeshLabels (reg.filter fun r => axis r = 0) box mesh 1 := by
  intro e reg box axis
  constructor
  · intro h
    have hEquiv :
        q 1 ∈ blockedCohortMeshLabels (reg.filter fun r => axis r ≠ 0) box mesh 0 ↔
          q 1 ∈ blockedCohortMeshLabels (S.filter fun r => long r ≠ 1) obstacle mesh 1 :=
      mem_nativeMixed_label_left S raw obstacle long mesh (q 1)
    apply hOld
    simpa only [stationaryLeadBans, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true, hKeep] using hEquiv.mp h
  · intro h
    have hEquiv :
        q 2 ∈ blockedCohortMeshLabels (reg.filter fun r => axis r = 0) box mesh 1 ↔
          q 2 ∈ blockedCohortMeshLabels Finset.univ raw mesh 2 ∨
            q 2 ∈ blockedCohortMeshLabels (S.filter fun r => long r = 1) obstacle mesh 2 :=
      mem_nativeMixed_label_right S raw obstacle long mesh (q 2)
    exact (hEquiv.mp h).elim hRaw hRay

theorem nativeMixedRegistry_short_widths
    (S : Finset ρ) (raw : V → HalfOpenLatticeBox 3) (obstacle : ρ → HalfOpenLatticeBox 3)
    (long : ρ → Fin 3) (rawWidth stationaryWidth : ℕ)
    (hRaw : ∀ v j, (raw v).upper j - (raw v).lower j ≤ (rawWidth : ℤ))
    (hShort : ∀ r ∈ S, ∀ j ≠ long r, (obstacle r).upper j - (obstacle r).lower j ≤ (stationaryWidth : ℤ)) :
    let e := cohortRoutingAxes
    let reg := (Finset.univ : Finset V).disjSum S
    let box := fun r => (Sum.elim raw obstacle r).reindex e
    let axis := fun r => e.symm (nativeMixedObstacleAxis long r)
    ∀ r ∈ reg, ∀ j ≠ axis r, (box r).upper j - (box r).lower j ≤ ((max rawWidth stationaryWidth : ℕ) : ℤ) := by
  intro e reg box axis r hr j hj
  cases r with
  | inl v =>
    exact (hRaw v (e j)).trans (Int.ofNat_le.mpr (le_max_left _ _))
  | inr r =>
    have hj' : e j ≠ long r := by
      intro he
      apply hj
      change j = e.symm (long r)
      rw [← he, Equiv.symm_apply_apply]
    exact (hShort r (Finset.inr_mem_disjSum.mp hr) (e j) hj').trans
      (Int.ofNat_le.mpr (le_max_right _ _))

end ContinuousRectangleTilings.LiteralCohortTags
