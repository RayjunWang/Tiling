import Theorems.RectangleTilingsActualEventNativePieces

/-! Original terminal charges use the entire unchanged physical input before any starting split. -/
set_option autoImplicit false
set_option maxHeartbeats 3450000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

theorem actualEvent_rawCore_disjoint {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (R : ↥S → HalfOpenLatticeBox 3)
    (path : Slot S level len start top → Finset (Site 3))
    (late : Cut S level len start top → Finset (Site 3)) :
    let own := eventOwner S level len start top
    let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (A p).footprint.finsetCells
    let carrier (p : ι) := (A p).carrier.finsetCells
    let terminals (v : ↥S) := (eventMode S level len start top v.val).nativeTerminals
      (anchor v.val) (side v.val) (f v.val) (L v.val)
    let raw := slotRawInput S level len start top F carrier
    (∀ p ∈ S, ∀ j, f p j ≤ L p j) →
    (∀ v, terminals v ⊆ (R v).finsetCells) →
    (∀ t, path t ⊆ (R (own t)).finsetCells ∧ Disjoint (terminals (own t)) (path t)) →
    (Pairwise fun v w => (R v).SeparatedBy (R w) 1) →
    (∀ z v, Disjoint (late z) (R v).finsetCells) →
    ∀ z : Cut S level len start top,
      Disjoint ((groups S level len start top z).biUnion raw)
        ((Finset.univ.biUnion fun t : CohortNative z => path t.val) ∪ late z) := by
  classical
  intro own A F carrier terminals raw hSize hTerminal hPath hSep hLate z
  have hRaw (t : Slot S level len start top) : raw t ⊆ terminals (own t) :=
    slotRawInput_subset_nativeTerminals S level len start top F carrier anchor side f L
      (fun _ => rfl) (fun _ => rfl) hSize t
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
  rcases Finset.mem_union.mp hy with hy | hy
  · obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hy
    by_cases he : own t = own u.val
    · exact Finset.disjoint_left.mp (hPath u.val).2 (he ▸ hRaw t ht) hu
    · exact Finset.disjoint_left.mp ((hSep he).disjoint_finsetCells (by norm_num))
        (hTerminal (own t) (hRaw t ht)) ((hPath u.val).1 hu)
  · exact Finset.disjoint_left.mp (hLate z (own t)) hy (hTerminal _ (hRaw t ht))

end ContinuousRectangleTilings.LiteralCohortTags

