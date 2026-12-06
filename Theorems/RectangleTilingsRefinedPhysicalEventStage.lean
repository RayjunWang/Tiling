import Theorems.RectangleTilingsCertifiedPhysicalBand
import Theorems.RectangleTilingsEventExteriorLedger

/-! Close a physical event band with independently compiled literal cut pieces. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray

/-- Ordinary cohorts and each starting-column collar can keep separate
certificates at the same physical cut. Restoring the carrier prefill
gives one literal positive stage with the original physical holes, the
untouched stationary columns and the actual exported array atoms. -/
theorem exists_close_refinedPhysicalEventStage_four_with_provenance {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ {ι κ : Type} [Fintype κ] (S : Finset ι) (start : ℤ) (height : ℕ) (level : ι → ℤ) (len : ι → ℕ)
      (anchor : ι → Site 3) (s : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
      (base stationary : Finset (Site 3)) (scale upper bound : ℕ),
      let top := start + (height : ℤ)
      let T := Cut S level len start top
      let A (p : ι) := openCornerArenas (anchor p) (s p) (f p) (L p)
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let parked := (parkedBandPorts S start height level len).biUnion F ∪ stationary
      let input (t : T) := cohortPrefixBase S level len start top F carrier t
      let physical := physicalBandPunctures S movie start height level len F ∪ extrudedRegion movie start height stationary
      (S : Set ι).PairwiseDisjoint carrier →
      (∀ p ∈ S, carrier p ⊆ base) →
      stationary ⊆ base → (∀ p ∈ S, Disjoint (carrier p) stationary) →
      (∀ p ∈ S, ∀ j, f p j ≤ L p j ∧ (M : ℕ) ∣ L p j) →
      (∀ p ∈ S, 0 < len p → start < level p → level p < top → minimum ≤ f p 0 ∧ start + (minimum : ℤ) ≤ level p) →
      0 < scale → (M : ℕ) ∣ height →
      ∀ (owner : κ → T) (arena piece : κ → Finset (Site 3)) (size : κ → ℕ) (atoms : ∀ t, Fin (size t) → Atom P)
        (X : ∀ p, LiteralCohortStageCertificate P M movie scale upper bound start (owner p).val height (arena p) (piece p) (atoms p))
        (width guard : ℤ),
      (∀ t, (Finset.univ.filter fun p => owner p = t).biUnion piece = input t) →
      (∀ t, arena t ⊆ base \ parked) → Pairwise (fun t u => Disjoint (arena t) (arena u)) →
      FiniteRegionTiling (deleteAxisPalette P movie) ((base \ parked) \ Finset.univ.biUnion arena) →
      (∀ t p j, j ≠ (X t).streams.normal p →
        width ≤ ((X t).streams.box p).upper j - ((X t).streams.box p).lower j) →
      (Pairwise fun p q : Σ t, Fin (X t).streams.count =>
        ((X p.1).streams.footprint p.2).SeparatedBy ((X q.1).streams.footprint q.2) guard) →
      let ports := Finset.univ.biUnion fun t => (X t).ports
      ∃ (inventory : ArrayBoundary P movie scale)
        (streams : LiteralMoviePorts M movie top upper (Fintype.card κ * bound) true ports),
        (∀ t j, j ≠ streams.normal t → width ≤ (streams.box t).upper j - (streams.box t).lower j) ∧
        (Pairwise fun t u => (streams.footprint t).SeparatedBy (streams.footprint u) guard) ∧
        (∀ t j, ((atoms t j).tile, (atoms t j).anchor) ∈ inventory.carriers ∧
          inventory.atom ((atoms t j).tile, (atoms t j).anchor) = atoms t j) ∧
        (∀ p ∈ inventory.carriers, ∃ t j, inventory.atom p = atoms t j) ∧
        (∀ t, ∃ (c : κ) (j : Fin (X c).streams.count),
          streams.box t = (X c).streams.box j ∧ streams.normal t = (X c).streams.normal j ∧
          (owner c).val ≤ (streams.box t).lower movie ∧
          (streams.footprint t).finsetCells ⊆ arena c \ arrayRowBase movie scale (atoms c)) ∧
        PositiveArrayStage base (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start height := by
  classical
  obtain ⟨minimum, hMinimum, fill⟩ := exists_positivePhysicalBandPrefill_four hP M movie hM
  refine ⟨minimum, hMinimum, ?_⟩
  intro ι κ _ S start height level len anchor s f L base stationary scale upper bound top T A F carrier parked input physical
    hDisj hCar hSta hStaSep hL hMargins hScale hHeight owner arena piece size atoms X width guard hRead hSub hPair
    hExterior hWidth hGuard ports
  have hF (p : ι) (hp : p ∈ S) : F p ⊆ carrier p :=
    (openCornerArenas_partitions (anchor p) (s p) (f p) (L p) (fun j => (hL p hp j).1)).footprint_inCarrier
  have hPark : parked ⊆ base := by
    apply Finset.union_subset _ hSta
    intro x hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    have hp' := (Finset.mem_filter.mp hp).1
    exact hCar p hp' (hF p hp' hx)
  let prefill := physicalBandPrefill S movie start height level len carrier
  obtain ⟨hTile, _, hClear⟩ := fill S start height level len anchor s f L base hDisj hCar hL hMargins
  have hStation : Disjoint prefill (extrudedRegion movie start height stationary) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.disjoint_left.mp (hStaSep p (Finset.mem_filter.mp hp).1)
      ((mem_extrudedRegion _ _ _ _ x).mp hx).2.2 ((mem_extrudedRegion _ _ _ _ x).mp hy).2.2
  have hLedger := refinedPhysicalPunctureLedger_withStationary S movie start height level len F carrier stationary hF
    owner piece hRead
  exact LiteralCohortStageCertificate.assemble_protectedArrayStage_with_provenance
    (fun p => (owner p).val) arena piece size atoms X base parked physical prefill width guard
    hScale hPark hSub hPair (fun R hR => (hM R hR movie).trans hHeight)
    hExterior hLedger (Finset.disjoint_union_right.mpr ⟨hClear, hStation⟩) hTile hWidth hGuard

theorem exists_close_refinedPhysicalEventStage_four_with_readback {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ {ι κ : Type} [Fintype κ] (S : Finset ι) (start : ℤ) (height : ℕ) (level : ι → ℤ) (len : ι → ℕ)
      (anchor : ι → Site 3) (s : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
      (base stationary : Finset (Site 3)) (scale upper bound : ℕ),
      let top := start + (height : ℤ)
      let T := Cut S level len start top
      let A (p : ι) := openCornerArenas (anchor p) (s p) (f p) (L p)
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let parked := (parkedBandPorts S start height level len).biUnion F ∪ stationary
      let input (t : T) := cohortPrefixBase S level len start top F carrier t
      let physical := physicalBandPunctures S movie start height level len F ∪ extrudedRegion movie start height stationary
      (S : Set ι).PairwiseDisjoint carrier →
      (∀ p ∈ S, carrier p ⊆ base) →
      stationary ⊆ base → (∀ p ∈ S, Disjoint (carrier p) stationary) →
      (∀ p ∈ S, ∀ j, f p j ≤ L p j ∧ (M : ℕ) ∣ L p j) →
      (∀ p ∈ S, 0 < len p → start < level p → level p < top → minimum ≤ f p 0 ∧ start + (minimum : ℤ) ≤ level p) →
      0 < scale → (M : ℕ) ∣ height →
      ∀ (owner : κ → T) (arena piece : κ → Finset (Site 3)) (size : κ → ℕ) (atoms : ∀ t, Fin (size t) → Atom P)
        (X : ∀ p, LiteralCohortStageCertificate P M movie scale upper bound start (owner p).val height (arena p) (piece p) (atoms p))
        (width guard : ℤ),
      (∀ t, (Finset.univ.filter fun p => owner p = t).biUnion piece = input t) →
      (∀ t, arena t ⊆ base \ parked) → Pairwise (fun t u => Disjoint (arena t) (arena u)) →
      FiniteRegionTiling (deleteAxisPalette P movie) ((base \ parked) \ Finset.univ.biUnion arena) →
      (∀ t p j, j ≠ (X t).streams.normal p →
        width ≤ ((X t).streams.box p).upper j - ((X t).streams.box p).lower j) →
      (Pairwise fun p q : Σ t, Fin (X t).streams.count =>
        ((X p.1).streams.footprint p.2).SeparatedBy ((X q.1).streams.footprint q.2) guard) →
      let ports := Finset.univ.biUnion fun t => (X t).ports
      ∃ (inventory : ArrayBoundary P movie scale)
        (streams : LiteralMoviePorts M movie top upper (Fintype.card κ * bound) true ports),
        (∀ t j, j ≠ streams.normal t → width ≤ (streams.box t).upper j - (streams.box t).lower j) ∧
        (Pairwise fun t u => (streams.footprint t).SeparatedBy (streams.footprint u) guard) ∧
        (∀ t j, ((atoms t j).tile, (atoms t j).anchor) ∈ inventory.carriers ∧
          inventory.atom ((atoms t j).tile, (atoms t j).anchor) = atoms t j) ∧
        (∀ p ∈ inventory.carriers, ∃ t j, inventory.atom p = atoms t j) ∧
        PositiveArrayStage base (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start height := by
  obtain ⟨minimum, hMin, close⟩ := exists_close_refinedPhysicalEventStage_four_with_provenance hP M movie hM
  refine ⟨minimum, hMin, ?_⟩
  intro ι κ _ S start height level len anchor s f L base stationary scale upper bound top T A F carrier parked input physical
    hDisj hCar hSta hStaSep hL hMargins hScale hHeight owner arena piece size atoms X width guard hRead hSub hPair
    hExterior hWidth hGuard ports
  obtain ⟨A, S, hW, hG, hAtoms, hEvery, _, hPositive⟩ := close S start height level len anchor s f L base stationary scale upper bound
    hDisj hCar hSta hStaSep hL hMargins hScale hHeight owner arena piece size atoms X width guard hRead hSub hPair
    hExterior hWidth hGuard
  exact ⟨A, S, hW, hG, hAtoms, hEvery, hPositive⟩

theorem exists_close_refinedPhysicalEventStage_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ {ι κ : Type} [Fintype κ] (S : Finset ι) (start : ℤ) (height : ℕ) (level : ι → ℤ) (len : ι → ℕ)
      (anchor : ι → Site 3) (s : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
      (base stationary : Finset (Site 3)) (scale upper bound : ℕ),
      let top := start + (height : ℤ)
      let T := Cut S level len start top
      let A (p : ι) := openCornerArenas (anchor p) (s p) (f p) (L p)
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let parked := (parkedBandPorts S start height level len).biUnion F ∪ stationary
      let input (t : T) := cohortPrefixBase S level len start top F carrier t
      let physical := physicalBandPunctures S movie start height level len F ∪ extrudedRegion movie start height stationary
      (S : Set ι).PairwiseDisjoint carrier →
      (∀ p ∈ S, carrier p ⊆ base) →
      stationary ⊆ base → (∀ p ∈ S, Disjoint (carrier p) stationary) →
      (∀ p ∈ S, ∀ j, f p j ≤ L p j ∧ (M : ℕ) ∣ L p j) →
      (∀ p ∈ S, 0 < len p → start < level p → level p < top → minimum ≤ f p 0 ∧ start + (minimum : ℤ) ≤ level p) →
      0 < scale → (M : ℕ) ∣ height →
      ∀ (owner : κ → T) (arena piece : κ → Finset (Site 3)) (size : κ → ℕ) (atoms : ∀ t, Fin (size t) → Atom P)
        (X : ∀ p, LiteralCohortStageCertificate P M movie scale upper bound start (owner p).val height (arena p) (piece p) (atoms p))
        (width guard : ℤ),
      (∀ t, (Finset.univ.filter fun p => owner p = t).biUnion piece = input t) →
      (∀ t, arena t ⊆ base \ parked) → Pairwise (fun t u => Disjoint (arena t) (arena u)) →
      FiniteRegionTiling (deleteAxisPalette P movie) ((base \ parked) \ Finset.univ.biUnion arena) →
      (∀ t p j, j ≠ (X t).streams.normal p →
        width ≤ ((X t).streams.box p).upper j - ((X t).streams.box p).lower j) →
      (Pairwise fun p q : Σ t, Fin (X t).streams.count =>
        ((X p.1).streams.footprint p.2).SeparatedBy ((X q.1).streams.footprint q.2) guard) →
      let ports := Finset.univ.biUnion fun t => (X t).ports
      ∃ (inventory : ArrayBoundary P movie scale)
        (streams : LiteralMoviePorts M movie top upper (Fintype.card κ * bound) true ports),
        (∀ t j, j ≠ streams.normal t → width ≤ (streams.box t).upper j - (streams.box t).lower j) ∧
        (Pairwise fun t u => (streams.footprint t).SeparatedBy (streams.footprint u) guard) ∧
        (∀ t j, ((atoms t j).tile, (atoms t j).anchor) ∈ inventory.carriers ∧
          inventory.atom ((atoms t j).tile, (atoms t j).anchor) = atoms t j) ∧
        PositiveArrayStage base (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start height := by
  obtain ⟨minimum, hMin, close⟩ := exists_close_refinedPhysicalEventStage_four_with_readback hP M movie hM
  refine ⟨minimum, hMin, ?_⟩
  intro ι κ _ S start height level len anchor s f L base stationary scale upper bound top T A F carrier parked input physical
    hDisj hCar hSta hStaSep hL hMargins hScale hHeight owner arena piece size atoms X width guard hRead hSub hPair
    hExterior hWidth hGuard ports
  obtain ⟨A, S, hW, hG, hAtoms, _, hPositive⟩ := close S start height level len anchor s f L base stationary scale upper bound
    hDisj hCar hSta hStaSep hL hMargins hScale hHeight owner arena piece size atoms X width guard hRead hSub hPair
    hExterior hWidth hGuard
  exact ⟨A, S, hW, hG, hAtoms, hPositive⟩

end ContinuousRectangleTilings.LiteralCohortTags
