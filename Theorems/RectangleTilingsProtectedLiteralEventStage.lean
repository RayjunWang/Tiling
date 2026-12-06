import Theorems.RectangleTilingsJointCompiledLiteralCohorts
import Theorems.RectangleTilingsLiteralMoviePortsProtection
import Theorems.RectangleTilingsLiteralCohortPortOrigins

/-! The physical cohort band with the protected stream widths required by the recoder. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem LiteralCohortStageCertificate.assemble_protectedArrayStage_with_provenance {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound height : ℕ} {start : ℤ} {κ : Type} [Fintype κ]
    (cut : κ → ℤ) (arena input : κ → Finset (Site 3)) (count : κ → ℕ)
    (a : ∀ c, Fin (count c) → Atom P)
    (C : ∀ c, LiteralCohortStageCertificate P M movie scale upper bound start (cut c) height (arena c) (input c) (a c))
    (base parked : Finset (Site 3)) (physical prefill : Finset (Site 4)) (width guard : ℤ)
    (hScale : 0 < scale) (hPark : parked ⊆ base)
    (hIn : ∀ c, arena c ⊆ base \ parked) (hPair : Pairwise fun c d => Disjoint (arena c) (arena d))
    (hRepeat : ∀ R ∈ P, (R movie : ℕ) ∣ height)
    (hExterior : FiniteRegionTiling (deleteAxisPalette P movie) ((base \ parked) \ Finset.univ.biUnion arena))
    (hLedger : physical ∪ prefill = extrudedRegion movie start height parked ∪
      Finset.univ.biUnion (fun c => literalPrefixRegion movie start (cut c) (input c)))
    (hPrefillClear : Disjoint prefill physical) (hPrefill : FiniteRegionTiling P prefill)
    (hWidth : ∀ c t j, j ≠ (C c).streams.normal t →
      width ≤ ((C c).streams.box t).upper j - ((C c).streams.box t).lower j)
    (hGuard : Pairwise fun p q : Σ c, Fin (C c).streams.count =>
      (projectedLatticeBox ((C p.1).streams.box p.2) movie).SeparatedBy
        (projectedLatticeBox ((C q.1).streams.box q.2) movie) guard) :
    let ports := Finset.univ.biUnion fun c => (C c).ports
    ∃ (A : ArrayBoundary P movie scale)
      (S : LiteralMoviePorts M movie (start + (height : ℤ)) upper (Fintype.card κ * bound) true ports),
      (∀ t j, j ≠ S.normal t → width ≤ (S.box t).upper j - (S.box t).lower j) ∧
      (Pairwise fun t u => (projectedLatticeBox (S.box t) movie).SeparatedBy
        (projectedLatticeBox (S.box u) movie) guard) ∧
      (∀ c j, ((a c j).tile, (a c j).anchor) ∈ A.carriers ∧ A.atom ((a c j).tile, (a c j).anchor) = a c j) ∧
      (∀ p ∈ A.carriers, ∃ c j, A.atom p = a c j) ∧
      (∀ t, ∃ (c : κ) (j : Fin (C c).streams.count),
        S.box t = (C c).streams.box j ∧ S.normal t = (C c).streams.normal j ∧
        cut c ≤ (S.box t).lower movie ∧
        (S.footprint t).finsetCells ⊆ arena c \ arrayRowBase movie scale (a c)) ∧
      PositiveArrayStage base (ArrayBoundary.empty P movie scale) A (physical ∪ ports) start height := by
  intro ports
  obtain ⟨A, _, hArray, hReadback, hStage⟩ := LiteralCohortStageCertificate.assemble_arrayStage_with_readback cut arena input count a C
    base parked physical prefill hScale hPark hIn hPair hRepeat hExterior hLedger hPrefillClear hPrefill
  let U (c : κ) := (C c).ports
  let S (c : κ) := (C c).streams
  have hBase (c : κ) {u : Site 4} (hu : u ∈ U c) : movie.removeNth u ∈ arena c :=
    (Finset.mem_sdiff.mp ((mem_extrudedRegion _ _ _ _ u).mp ((C c).portsContained hu)).2.2).1
  have hApart : Pairwise fun c d => Disjoint (U c) (U d) := by
    intro c d hne
    exact Finset.disjoint_left.mpr fun _ hu hv => Finset.disjoint_left.mp (hPair hne) (hBase c hu) (hBase d hv)
  obtain ⟨hW, hG⟩ := LiteralMoviePorts.biUnion_protection U S hApart width guard hWidth hGuard
  let R := LiteralMoviePorts.biUnion U S hApart
  have hSource : ∀ t, ∃ (c : κ) (j : Fin (S c).count),
      R.box t = (S c).box j ∧ R.normal t = (S c).normal j :=
    LiteralMoviePorts.biUnion_exact_source U S hApart
  refine ⟨A, R, hW, hG, hArray, hReadback, ?_, hStage⟩
  intro t
  obtain ⟨c, j, hBox, hNormal⟩ := hSource t
  have h := (C c).port_origin j
  refine ⟨c, j, hBox, hNormal, ?_, ?_⟩
  · rw [hBox]
    exact h.1
  · change (projectedLatticeBox (R.box t) movie).finsetCells ⊆ _
    rw [hBox]
    exact h.2

theorem LiteralCohortStageCertificate.assemble_protectedArrayStage_with_readback {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound height : ℕ} {start : ℤ} {κ : Type} [Fintype κ]
    (cut : κ → ℤ) (arena input : κ → Finset (Site 3)) (count : κ → ℕ)
    (a : ∀ c, Fin (count c) → Atom P)
    (C : ∀ c, LiteralCohortStageCertificate P M movie scale upper bound start (cut c) height (arena c) (input c) (a c))
    (base parked : Finset (Site 3)) (physical prefill : Finset (Site 4)) (width guard : ℤ)
    (hScale : 0 < scale) (hPark : parked ⊆ base)
    (hIn : ∀ c, arena c ⊆ base \ parked) (hPair : Pairwise fun c d => Disjoint (arena c) (arena d))
    (hRepeat : ∀ R ∈ P, (R movie : ℕ) ∣ height)
    (hExterior : FiniteRegionTiling (deleteAxisPalette P movie) ((base \ parked) \ Finset.univ.biUnion arena))
    (hLedger : physical ∪ prefill = extrudedRegion movie start height parked ∪
      Finset.univ.biUnion (fun c => literalPrefixRegion movie start (cut c) (input c)))
    (hPrefillClear : Disjoint prefill physical) (hPrefill : FiniteRegionTiling P prefill)
    (hWidth : ∀ c t j, j ≠ (C c).streams.normal t →
      width ≤ ((C c).streams.box t).upper j - ((C c).streams.box t).lower j)
    (hGuard : Pairwise fun p q : Σ c, Fin (C c).streams.count =>
      (projectedLatticeBox ((C p.1).streams.box p.2) movie).SeparatedBy
        (projectedLatticeBox ((C q.1).streams.box q.2) movie) guard) :
    let ports := Finset.univ.biUnion fun c => (C c).ports
    ∃ (A : ArrayBoundary P movie scale)
      (S : LiteralMoviePorts M movie (start + (height : ℤ)) upper (Fintype.card κ * bound) true ports),
      (∀ t j, j ≠ S.normal t → width ≤ (S.box t).upper j - (S.box t).lower j) ∧
      (Pairwise fun t u => (projectedLatticeBox (S.box t) movie).SeparatedBy
        (projectedLatticeBox (S.box u) movie) guard) ∧
      (∀ c j, ((a c j).tile, (a c j).anchor) ∈ A.carriers ∧ A.atom ((a c j).tile, (a c j).anchor) = a c j) ∧
      (∀ p ∈ A.carriers, ∃ c j, A.atom p = a c j) ∧
      PositiveArrayStage base (ArrayBoundary.empty P movie scale) A (physical ∪ ports) start height := by
  intro ports
  obtain ⟨A, S, hW, hG, hRead, hEvery, _, hPositive⟩ :=
    LiteralCohortStageCertificate.assemble_protectedArrayStage_with_provenance cut arena input count a C
      base parked physical prefill width guard hScale hPark hIn hPair hRepeat hExterior hLedger hPrefillClear
      hPrefill hWidth hGuard
  exact ⟨A, S, hW, hG, hRead, hEvery, hPositive⟩

theorem LiteralCohortStageCertificate.assemble_protectedArrayStage {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound height : ℕ} {start : ℤ} {κ : Type} [Fintype κ]
    (cut : κ → ℤ) (arena input : κ → Finset (Site 3)) (count : κ → ℕ)
    (a : ∀ c, Fin (count c) → Atom P)
    (C : ∀ c, LiteralCohortStageCertificate P M movie scale upper bound start (cut c) height (arena c) (input c) (a c))
    (base parked : Finset (Site 3)) (physical prefill : Finset (Site 4)) (width guard : ℤ)
    (hScale : 0 < scale) (hPark : parked ⊆ base)
    (hIn : ∀ c, arena c ⊆ base \ parked) (hPair : Pairwise fun c d => Disjoint (arena c) (arena d))
    (hRepeat : ∀ R ∈ P, (R movie : ℕ) ∣ height)
    (hExterior : FiniteRegionTiling (deleteAxisPalette P movie) ((base \ parked) \ Finset.univ.biUnion arena))
    (hLedger : physical ∪ prefill = extrudedRegion movie start height parked ∪
      Finset.univ.biUnion (fun c => literalPrefixRegion movie start (cut c) (input c)))
    (hPrefillClear : Disjoint prefill physical) (hPrefill : FiniteRegionTiling P prefill)
    (hWidth : ∀ c t j, j ≠ (C c).streams.normal t →
      width ≤ ((C c).streams.box t).upper j - ((C c).streams.box t).lower j)
    (hGuard : Pairwise fun p q : Σ c, Fin (C c).streams.count =>
      (projectedLatticeBox ((C p.1).streams.box p.2) movie).SeparatedBy
        (projectedLatticeBox ((C q.1).streams.box q.2) movie) guard) :
    let ports := Finset.univ.biUnion fun c => (C c).ports
    ∃ (A : ArrayBoundary P movie scale)
      (S : LiteralMoviePorts M movie (start + (height : ℤ)) upper (Fintype.card κ * bound) true ports),
      (∀ t j, j ≠ S.normal t → width ≤ (S.box t).upper j - (S.box t).lower j) ∧
      (Pairwise fun t u => (projectedLatticeBox (S.box t) movie).SeparatedBy
        (projectedLatticeBox (S.box u) movie) guard) ∧
      (∀ c j, ((a c j).tile, (a c j).anchor) ∈ A.carriers ∧ A.atom ((a c j).tile, (a c j).anchor) = a c j) ∧
      PositiveArrayStage base (ArrayBoundary.empty P movie scale) A (physical ∪ ports) start height := by
  obtain ⟨A, S, hW, hG, hRead, _, hPositive⟩ :=
    LiteralCohortStageCertificate.assemble_protectedArrayStage_with_readback cut arena input count a C
      base parked physical prefill width guard hScale hPark hIn hPair hRepeat hExterior hLedger hPrefillClear
      hPrefill hWidth hGuard
  exact ⟨A, S, hW, hG, hRead, hPositive⟩

theorem CompiledLiteralCohort.assemble_protectedArrayStage {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound height : ℕ} {start : ℤ} {κ : Type} [Fintype κ]
    (cut : κ → ℤ) (arena input : κ → Finset (Site 3)) (count : κ → ℕ)
    (a : ∀ c, Fin (count c) → Atom P)
    (C : ∀ c, CompiledLiteralCohort P M movie scale upper bound start (cut c) height (arena c) (input c) (a c))
    (base parked : Finset (Site 3)) (physical prefill : Finset (Site 4)) (width guard : ℤ)
    (hScale : 0 < scale) (hPark : parked ⊆ base)
    (hIn : ∀ c, arena c ⊆ base \ parked) (hPair : Pairwise fun c d => Disjoint (arena c) (arena d))
    (hRepeat : ∀ R ∈ P, (R movie : ℕ) ∣ height)
    (hExterior : FiniteRegionTiling (deleteAxisPalette P movie) ((base \ parked) \ Finset.univ.biUnion arena))
    (hLedger : physical ∪ prefill = extrudedRegion movie start height parked ∪
      Finset.univ.biUnion (fun c => literalPrefixRegion movie start (cut c) (input c)))
    (hPrefillClear : Disjoint prefill physical) (hPrefill : FiniteRegionTiling P prefill)
    (hWidth : ∀ c t j, j ≠ (C c).exports.normal t →
      width ≤ ((C c).exports.box t).upper j - ((C c).exports.box t).lower j)
    (hGuard : Pairwise fun p q : Σ c, Fin (C c).exports.cover.count =>
      (projectedLatticeBox ((C p.1).exports.box p.2) movie).SeparatedBy
        (projectedLatticeBox ((C q.1).exports.box q.2) movie) guard) :
    let ports := Finset.univ.biUnion fun c => (C c).exports.region
    ∃ (A : ArrayBoundary P movie scale)
      (S : LiteralMoviePorts M movie (start + (height : ℤ)) upper (Fintype.card κ * bound) true ports),
      (∀ t j, j ≠ S.normal t → width ≤ (S.box t).upper j - (S.box t).lower j) ∧
      (Pairwise fun t u => (projectedLatticeBox (S.box t) movie).SeparatedBy
        (projectedLatticeBox (S.box u) movie) guard) ∧
      (∀ c j, ((a c j).tile, (a c j).anchor) ∈ A.carriers ∧ A.atom ((a c j).tile, (a c j).anchor) = a c j) ∧
      PositiveArrayStage base (ArrayBoundary.empty P movie scale) A (physical ∪ ports) start height := by
  exact LiteralCohortStageCertificate.assemble_protectedArrayStage cut arena input count a
    (fun c => (C c).toStageCertificate) base parked physical prefill width guard
    hScale hPark hIn hPair hRepeat hExterior hLedger hPrefillClear hPrefill hWidth hGuard

/-- Compile one complete periodic event band from the actual lower
core and upper auxiliary covers. Every generated stream is protected
for the later recoding module, including across different event cuts. -/
theorem TwoAxisCondition.exists_protectedLiteralEventStage_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor : ℕ) (G : ℤ) (hG : 0 ≤ G) :
    ∃ lower upper exportWidth : ℕ, 0 < lower ∧ 0 < upper ∧ 0 < exportWidth ∧ floor ≤ exportWidth ∧
    ∀ {κ : Type} [Fintype κ] (start : ℤ) (height scale bound : ℕ)
      (cut : κ → ℤ) (input core : κ → Finset (Site 3))
      (count : κ → ℕ) (a : ∀ c, Fin (count c) → Atom P)
      (base parked : Finset (Site 3)) (physical prefill : Finset (Site 4)),
      let arena (c : κ) := input c ∪ core c
      let arrays (c : κ) := arrayRowBase movie scale (a c)
      (∀ c, start + (lower : ℤ) ≤ cut c ∧ cut c + (upper : ℤ) ≤ start + (height : ℤ)) →
      (Pairwise fun c d => Disjoint (arena c) (arena d)) → (∀ c, Disjoint (input c) (core c)) →
      (∀ c, arrays c ⊆ arena c) → (∀ c j, (a c j).height = (cut c - start).toNat) →
      (∀ c, Pairwise fun j k => Disjoint (arrayFootprint movie (a c j) scale).finsetCells
        (arrayFootprint movie (a c k) scale).finsetCells) →
      (∀ c, CohortCoreCover M lower (core c)) →
      (∀ c, AuxiliaryBasePrimitiveCover M upper bound (arena c \ arrays c)) →
      0 < scale → parked ⊆ base → (∀ c, arena c ⊆ base \ parked) → (M : ℕ) ∣ height →
      FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
        ((base \ parked) \ Finset.univ.biUnion arena) →
      physical ∪ prefill = extrudedRegion movie start height parked ∪
        Finset.univ.biUnion (fun c => literalPrefixRegion movie start (cut c) (input c)) →
      Disjoint prefill physical → FiniteRegionTiling P prefill →
      ∃ (ports : Finset (Site 4)) (A : ArrayBoundary P movie scale)
        (S : LiteralMoviePorts M movie (start + (height : ℤ)) upper (Fintype.card κ * bound) true ports),
        (∀ t j, j ≠ S.normal t → (exportWidth : ℤ) ≤ (S.box t).upper j - (S.box t).lower j) ∧
        (Pairwise fun t u => (projectedLatticeBox (S.box t) movie).SeparatedBy
          (projectedLatticeBox (S.box u) movie) G) ∧
        (∀ c j, ((a c j).tile, (a c j).anchor) ∈ A.carriers ∧ A.atom ((a c j).tile, (a c j).anchor) = a c j) ∧
        PositiveArrayStage base (ArrayBoundary.empty P movie scale) A (physical ∪ ports) start height := by
  obtain ⟨lower, upper, exportWidth, hL, hU, hE, hF, compile⟩ :=
    hP.exists_jointCompiledLiteralCohorts_four M hM movie floor G hG
  refine ⟨lower, upper, exportWidth, hL, hU, hE, hF, ?_⟩
  intro κ _ start height scale bound cut input core count a base parked physical prefill arena arrays hCut
    hPair hInput hArrays hHeights hDisj lowerCover upperCover hScale hPark hIn hPeriod hExterior hLedger
    hPrefillClear hPrefill
  obtain ⟨C, hWidth, hGuard⟩ := compile start height scale bound cut input core count a hCut hPair hInput
    hArrays hHeights hDisj lowerCover upperCover
  obtain ⟨A, S, hW, hG, hRead, hStage⟩ := CompiledLiteralCohort.assemble_protectedArrayStage cut arena input count a C
    base parked physical prefill exportWidth G hScale hPark hIn hPair
    (fun R hR => (hM R hR movie).trans hPeriod) hExterior hLedger hPrefillClear hPrefill hWidth hGuard
  exact ⟨_, A, S, hW, hG, hRead, hStage⟩

end ContinuousRectangleTilings
