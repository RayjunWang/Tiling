import Theorems.RectangleTilingsOutsideArrayEndpoints
import Theorems.RectangleTilingsArrayResidueReachability
import Theorems.RectangleTilingsArrayPhaseCharges

/-! Choose the finite machine track inventory from the exact outside
array carriers and their mapped physical charges. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem below_pairwiseDisjoint (A : ArrayBoundary P movie scale) (start : ℤ) :
    (A.carriers : Set (ArrayCarrier P)).PairwiseDisjoint fun p =>
      fatAtomRegion movie (A.atom p) scale start := by
  intro p hp q hq hne
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact Finset.disjoint_left.mp (A.disjoint hp hq hne)
    ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2

theorem heightGrouped_path_of_exact_below_charge
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (A B : ArrayBoundary P movie scale) (hScale : Nat.ModEq (M : ℕ) scale 1)
    (left right : ℤ) (hStart : right ≡ left [ZMOD (M : ℤ)])
    (hBalance : regionChargeToArrayLaurent P M movie (finiteRegionCharge P (A.below left)) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (B.below right))) :
    HeightGroupedArrayPath M movie (placedArrayInventory A.carriers A.atom)
      (placedArrayInventory B.carriers B.atom) := by
  have h := heightGrouped_path_of_mapped_fatArray_charge_eq M movie hM A.carriers A.atom B.carriers B.atom
    scale scale hScale hScale (fun _ => left) (fun _ => right) left A.height B.height
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => hStart) (fun _ _ => Nat.ModEq.refl _)
    (fun _ _ => Nat.ModEq.refl _) (A.below_pairwiseDisjoint left) (B.below_pairwiseDisjoint right) hBalance
  exact h

/-- The track count bound depends only on the palette, period and number
of outside atoms. The actual start levels and array anchors stay fixed. -/
theorem exists_bounded_indexed_tracks_of_exact_below_charge
    (M : ℕ+) (movie : Fin 4) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (N : ℕ) :
    ∃ maxCount : ℕ, ∀ {scale : ℕ} (A B : ArrayBoundary P movie scale),
      Nat.ModEq (M : ℕ) scale 1 → A.carriers.card ≤ N → B.carriers.card ≤ N →
      ∀ (left right : ℤ), right ≡ left [ZMOD (M : ℤ)] →
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (A.below left)) =
        regionChargeToArrayLaurent P M movie (finiteRegionCharge P (B.below right)) →
      ∃ (n : ℕ) (track : Fin n → ArrayTrack P), n ≤ maxCount ∧
        let T := (Finset.univ : Finset (Fin n)).val.map track
        ArrayTrack.inputInventory T = A.residueInventory M ∧
        ArrayTrack.outputInventory T M movie = B.residueInventory M ∧
        (∀ j, (track j).source.height < (M : ℕ)) ∧
        (∀ r : Fin (M : ℕ),
          inventoryCharge M movie (phaseHeightRow M (ArrayTrack.birthInventory T) r) = 0 ∧
          inventoryCharge M movie (phaseHeightRow M (ArrayTrack.deathInventory T M movie) r) = 0) := by
  obtain ⟨maxCount, select⟩ := exists_uniform_parallelArrayTrackBound_of_endpoint_counts M movie hM N
  refine ⟨maxCount, ?_⟩
  intro scale A B hScale hA hB left right hStart hBalance
  have hPath := heightGrouped_path_of_exact_below_charge M hM A B hScale left right hStart hBalance
  have hACard : (placedArrayInventory A.carriers A.atom).card ≤ N := by
    simpa only [placedArrayInventory, Multiset.card_map] using hA
  have hBCard : (placedArrayInventory B.carriers B.atom).card ≤ N := by
    simpa only [placedArrayInventory, Multiset.card_map] using hB
  obtain ⟨T, hT, hIn, hOut, hWidth, hCharge⟩ := select _ _ hACard hBCard hPath
  obtain ⟨track, hTrack⟩ := ArrayTrack.exists_indexed_catalogue T
  have hRead (A : ArrayBoundary P movie scale) :
      (placedArrayInventory A.carriers A.atom).map (Atom.heightResidue M) = A.residueInventory M := by
    simp only [placedArrayInventory, residueInventory, Multiset.map_map, Function.comp_def]
  refine ⟨T.card, track, hT, ?_⟩
  rw [hTrack, ← hRead A, ← hRead B]
  refine ⟨hIn, hOut, ?_, hCharge⟩
  intro j
  have hj : track j ∈ T := by
    rw [← hTrack]
    exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  exact (hWidth (track j) hj).1

end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary
