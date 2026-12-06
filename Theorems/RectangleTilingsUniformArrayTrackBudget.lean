import Theorems.RectangleTilingsBoundedParallelArrayUpdates

/-! Uniform track budgets with the original endpoint anchors. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

private theorem residueInventory_normalizedCharge (M : ℕ+) (movie : Fin 4) (s : Multiset (Atom P)) :
    inventoryCharge M movie ((s.map (Atom.phaseAnchor M)).map (Atom.heightResidue M)) =
      inventoryCharge M movie (s.map (Atom.heightResidue M)) := by
  have commute : (s.map (Atom.phaseAnchor M)).map (Atom.heightResidue M) =
      (s.map (Atom.heightResidue M)).map (Atom.phaseAnchor M) := by
    rw [Multiset.map_map, Multiset.map_map]
    apply congrArg (fun f : Atom P → Atom P => s.map f)
    funext p
    cases p
    rfl
  rw [commute, inventoryCharge_map_phaseAnchor]

/-- Enumerate the bounded phase data before choosing rooms. The final
track catalogue retains the literal original endpoint anchors. -/
theorem exists_uniform_parallelArrayTrackBound
    (M : ℕ+) (movie : Fin 4) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (N endpointHeight : ℕ) :
    ∃ K : ℕ, ∀ s t : Multiset (Atom P), s.card ≤ N → t.card ≤ N →
      (∀ a ∈ s, a.height ≤ endpointHeight) → (∀ a ∈ t, a.height ≤ endpointHeight) →
      HeightGroupedArrayPath M movie s t →
      ∃ T : Multiset (ArrayTrack P), T.card ≤ K ∧
        ArrayTrack.inputInventory T = s.map (Atom.heightResidue M) ∧
        ArrayTrack.outputInventory T M movie = t.map (Atom.heightResidue M) ∧
        (∀ p ∈ T, p.source.height < (M : ℕ) ∧ (p.after movie).height < 2 * (M : ℕ)) ∧
        (∀ k : Fin (M : ℕ),
          inventoryCharge M movie (phaseHeightRow M (ArrayTrack.birthInventory T) k) = 0 ∧
          inventoryCharge M movie (phaseHeightRow M (ArrayTrack.deathInventory T M movie) k) = 0) := by
  obtain ⟨len, count, height, bounded⟩ := exists_uniform_heightGroupedArrayTrace_bounds (P := P) M movie N endpointHeight
  refine ⟨N + len + (M : ℕ) * len + N + (M : ℕ) * N, ?_⟩
  intro s t hS hT hs ht reachable
  obtain ⟨l, hl, c, hc, a, ha, trace⟩ := bounded s t hS hT hs ht reachable
  obtain ⟨U, hUCount, hU, hBalance⟩ := trace.exists_bounded_parallel_updates
  rw [residueInventory_normalizedCharge, residueInventory_normalizedCharge] at hBalance
  obtain ⟨T, hCard, hRead⟩ := ArrayTrack.exists_of_parallelBalance U hU hBalance hM
  refine ⟨T, ?_, hRead⟩
  have hUL := hUCount.trans hl
  have hIU := (inverseInventory_card_le M movie U).trans (Nat.mul_le_mul_left _ hUL)
  have hTC : (t.map (Atom.heightResidue M)).card ≤ N := by simpa only [Multiset.card_map] using hT
  have hIT := (inverseInventory_card_le M movie (t.map (Atom.heightResidue M))).trans (Nat.mul_le_mul_left _ hTC)
  rw [hCard]
  omega

end ContinuousRectangleTilings.ProjectedArray

