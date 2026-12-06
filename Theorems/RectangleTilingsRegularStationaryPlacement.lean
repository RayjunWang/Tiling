import Theorems.RectangleTilingsRegularAtlasCuts
import Theorems.RectangleTilingsForeignEnclosureGeometry

/-! Place the actual raw stationary rod enclosures on the common coarse atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

/-- Each literal long rod gets a coarse enclosure with controlled
expansion, real wall contacts, and a free face with positive space on
both sides of the enclosure's cut. The estimate is independent of the
rod lengths and protects every specified part of the active network. -/
theorem exists_regularStationaryPlacement {ι κ : Type}
    (I : Finset ι) (K : Finset κ) (B : HalfOpenLatticeBox 3)
    (raw : ι → HalfOpenLatticeBox 3) (guarded : κ → HalfOpenLatticeBox 3)
    (C fat : ℕ) (separation : ℤ) (hC : 0 < C) (hFat : fat ≤ C)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hRaw : ∀ r ∈ I, (raw r).IsNestedIn B)
    (hPos : ∀ r ∈ I, ∀ j, (raw r).lower j < (raw r).upper j)
    (hNonspan : ∀ r ∈ I, ProjectedRodExterior.NonspanningTwo B (raw r))
    (hLower : ∀ r ∈ I, ∀ j, (raw r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (raw r).lower j - B.lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (raw r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (raw r).upper j)
    (hPair : (I : Set ι).Pairwise fun r t => (raw r).SeparatedBy (raw t) (6 * (C : ℤ) + separation))
    (hProtect : ∀ r ∈ I, ∀ k ∈ K, (raw r).SeparatedBy (guarded k) (3 * (C : ℤ) + separation)) :
    ∃ E : ι → HalfOpenLatticeBox 3,
      (∀ r ∈ I, (raw r).IsNestedIn (E r) ∧ (E r).IsNestedIn B) ∧
      (∀ r ∈ I, HasRegularEndpoints B C (E r)) ∧
      (∀ r ∈ I, ∀ j, IsCoarseAtlasCut B B.lower C fat j ((E r).lower j) ∧
        IsCoarseAtlasCut B B.lower C fat j ((E r).upper j)) ∧
      (∀ r ∈ I, ProjectedRodExterior.NonspanningTwo B (E r) ∧ ProjectedRodExterior.NonspanningTwo (E r) (raw r)) ∧
      (∀ r ∈ I, ∀ j,
        ((raw r).lower j - (E r).lower j = 0 ∨ (C : ℤ) ≤ (raw r).lower j - (E r).lower j) ∧
        ((E r).upper j - (raw r).upper j = 0 ∨ (C : ℤ) ≤ (E r).upper j - (raw r).upper j) ∧
        (E r).upper j - (raw r).upper j ≤ 3 * (C : ℤ) ∧ (raw r).lower j - (E r).lower j ≤ 3 * (C : ℤ)) ∧
      (∀ r ∈ I, ∃ i : Fin 3, ∃ side : Bool, if side then
        (C : ℤ) ≤ (E r).lower i - B.lower i ∧ (C : ℤ) ≤ (raw r).lower i - (E r).lower i
        else (C : ℤ) ≤ B.upper i - (E r).upper i ∧ (C : ℤ) ≤ (E r).upper i - (raw r).upper i) ∧
      ((I : Set ι).Pairwise fun r t => (E r).SeparatedBy (E t) separation) ∧
      ∀ r ∈ I, ∀ k ∈ K, (E r).SeparatedBy (guarded k) separation := by
  have hp := Int.natCast_pos.mpr hC
  have hLow (r : ι) (hr : r ∈ I) (j : Fin 3) :
      (raw r).lower j = B.lower j ∨ (C : ℤ) ≤ (raw r).lower j - B.lower j :=
    (hLower r hr j).imp_right (fun h => by omega)
  have hHigh (r : ι) (hr : r ∈ I) (j : Fin 3) :
      (raw r).upper j = B.upper j ∨ (C : ℤ) ≤ B.upper j - (raw r).upper j :=
    (hUpper r hr j).imp_right (fun h => by omega)
  obtain ⟨lo, hi, hlo, hhi, hNest, hL, hU, hIL, hIU⟩ :=
    exists_boundaryControlledRegularEnclosures hC B I raw hB hRaw hLow hHigh
  let E (r : ι) := regularBoxEnclosure B C (lo r) (hi r)
  have hE (r : ι) (hr : r ∈ I) : (E r).IsNestedIn B :=
    regularBoxEnclosure_nested_of_ordered hC B (lo r) (hi r) hB (hlo r) (hhi r)
      (fun j => (hNest r hr j).1.trans ((hPos r hr j).le.trans (hNest r hr j).2.2))
  have hEndpoints (r : ι) : HasRegularEndpoints B C (E r) :=
    regularBoxEnclosure_hasRegularEndpoints B C (lo r) (hi r) (hlo r) (hhi r)
  have hBound (r : ι) (hr : r ∈ I) (j : Fin 3) :
      (E r).upper j - (raw r).upper j ≤ 3 * (C : ℤ) ∧ (raw r).lower j - (E r).lower j ≤ 3 * (C : ℤ) :=
    ⟨(hU r hr j).2, (hL r hr j).2⟩
  refine ⟨E, fun r hr => ⟨hNest r hr, hE r hr⟩, fun r _ => hEndpoints r,
    fun r _ j => (hEndpoints r).isCoarseAtlasCut fat hC hFat hB j, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun r hr => controlled_enclosure_nonspanning_two B (raw r) (E r) C hp (hBound r hr)
      (hLower r hr) (hUpper r hr) (hIL r hr) (hIU r hr) (hNonspan r hr)
  · exact fun r hr j => ⟨(hL r hr j).1, (hU r hr j).1, hBound r hr j⟩
  · intro r hr
    obtain ⟨j, _, _, hFree | hFree, _⟩ := hNonspan r hr
    · refine ⟨j, true, ?_, ?_⟩
      have h := (hLower r hr j).resolve_left (by omega)
      have h' := (hBound r hr j).2
      · omega
      · exact (hIL r hr j).resolve_left (by omega)
    · refine ⟨j, false, ?_, ?_⟩
      have h := (hUpper r hr j).resolve_left (by omega)
      have h' := (hBound r hr j).1
      · omega
      · exact (hIU r hr j).resolve_left (by omega)
  · exact fun r hr t ht hne => controlled_enclosures_separated (raw r) (raw t) (E r) (E t) C separation
      (hBound r hr) (hBound t ht) (hPair hr ht hne)
  · exact fun r hr k hk => controlled_enclosure_avoids (raw r) (E r) (guarded k) C separation
      (hBound r hr) (hProtect r hr k hk)

end ContinuousRectangleTilings
