import Theorems.RectangleTilingsActualArrayBalance
import Theorems.RectangleTilingsArrayStreamCharge
import Theorems.RectangleTilingsArrayWordCatalogue

/-! Read the bounded positive array word from the actual open movie and cap. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

theorem ArrayBoundary.fatAtoms_pairwiseDisjoint (A : ArrayBoundary P movie scale) (start : ℤ) :
    (A.carriers : Set (ArrayCarrier P)).PairwiseDisjoint (fun j => fatAtomRegion movie (A.atom j) scale start) := by
  intro p hp q hq hne
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact Finset.disjoint_left.mp (A.disjoint hp hq hne)
    ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2

/-- With the actual exterior and cap tiled, the uniform array word
applies directly to the literal placed carriers and outgoing streams. -/
theorem exists_heightGroupedTrace_of_actualStages {ι κ : Type*} (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (N endpointHeight : ℕ) :
    ∃ steps count heightBound : ℕ,
      ∀ (A B : ArrayBoundary P movie scale) (start capStart : ℤ) (H capH : ℕ)
        (physical capPhysical : Finset (Site 4))
        (S : Finset ι) (stream : ι → HalfOpenLatticeBox 4) (normal : ι → Fin 4)
        (T : Finset κ) (capStream : κ → HalfOpenLatticeBox 4) (capNormal : κ → Fin 4)
        (typeA typeB : ArrayCarrier P → ℕ),
      let openPorts := S.biUnion fun p => (stream p).finsetCells
      let capPorts := T.biUnion fun p => (capStream p).finsetCells
      PositiveArrayStage base (ArrayBoundary.empty P movie scale) A (physical ∪ openPorts) start H →
      PositiveArrayStage base B (ArrayBoundary.empty P movie scale) (capPhysical ∪ capPorts) capStart capH →
      (M : ℕ) ∣ H → capStart ≡ start [ZMOD (M : ℤ)] → Nat.ModEq (M : ℕ) scale 1 →
      A.carriers.card ≤ N → B.carriers.card ≤ N →
      (∀ p ∈ A.carriers, Nat.ModEq (M : ℕ) (A.height p) (typeA p) ∧ typeA p ≤ endpointHeight) →
      (∀ p ∈ B.carriers, Nat.ModEq (M : ℕ) (B.height p) (typeB p) ∧ typeB p ≤ endpointHeight) →
      Disjoint physical openPorts → Disjoint capPhysical capPorts →
      (∀ p ∈ S, normal p ≠ movie ∧ (∀ j, (stream p).lower j ≤ (stream p).upper j) ∧
        ((M : ℤ) ∣ (stream p).upper (normal p) - (stream p).lower (normal p))) →
      (∀ p ∈ T, capNormal p ≠ movie ∧ (∀ j, (capStream p).lower j ≤ (capStream p).upper j) ∧
        ((M : ℤ) ∣ (capStream p).upper (capNormal p) - (capStream p).lower (capNormal p))) →
      ((S : Set ι).PairwiseDisjoint fun p => (stream p).finsetCells) →
      ((T : Set κ).PairwiseDisjoint fun p => (capStream p).finsetCells) →
      (finiteRegionCharge P (extrudedRegion movie start H base \ physical) +
        finiteRegionCharge P (extrudedRegion movie capStart capH base \ capPhysical) = 0) →
      ∃ s ≤ steps, ∃ k ≤ count, ∃ h ≤ heightBound,
        HeightGroupedArrayTrace M movie s k h
          ((placedArrayInventory A.carriers fun p => { A.atom p with height := typeA p }).map (Atom.phaseAnchor M))
          ((placedArrayInventory B.carriers fun p => { B.atom p with height := typeB p }).map (Atom.phaseAnchor M)) := by
  obtain ⟨steps, count, heightBound, chooseTrace⟩ :=
    exists_uniform_heightGroupedArrayTrace_bounds (P := P) M movie N endpointHeight
  refine ⟨steps, count, heightBound, ?_⟩
  intro A B start capStart H capH physical capPhysical S stream normal T capStream capNormal typeA typeB
    openPorts capPorts hA hB hH hPhase hScale hAC hBC hTypeA hTypeB hAD hBD hGeomA hGeomB hSepA hSepB hZero
  have hPort := mappedCharge_biUnion_nonmovie_streams (P := P) M movie S stream normal
    (fun p hp => (hGeomA p hp).1) (fun p hp => (hGeomA p hp).2.1) (fun p hp => (hGeomA p hp).2.2) hSepA
  have hCap := mappedCharge_biUnion_nonmovie_streams (P := P) M movie T capStream capNormal
    (fun p hp => (hGeomB p hp).1) (fun p hp => (hGeomB p hp).2.1) (fun p hp => (hGeomB p hp).2.2) hSepB
  have hCharge := PositiveArrayStage.cap_balance_from_stages M start capStart H capH physical capPhysical
    openPorts capPorts hA hB (fun R hR => hM R hR movie) hH hAD hBD hPort hCap hZero
  have hPath := heightGrouped_path_of_mapped_fatArray_charge_eq M movie hM A.carriers A.atom B.carriers B.atom
    scale scale hScale hScale (fun _ => start) (fun _ => capStart) start typeA typeB
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => hPhase) (fun p hp => (hTypeA p hp).1) (fun p hp => (hTypeB p hp).1)
    (A.fatAtoms_pairwiseDisjoint start) (B.fatAtoms_pairwiseDisjoint capStart) hCharge
  apply chooseTrace _ _ (by simpa [placedArrayInventory] using hAC) (by simpa [placedArrayInventory] using hBC) _ _ hPath
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
    exact (hTypeA p hp).2
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
    exact (hTypeB p hp).2

end ContinuousRectangleTilings.ProjectedArray

