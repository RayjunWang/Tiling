import Theorems.RectangleTilingsCompiledLiteralCohort
import Theorems.RectangleTilingsSpatialArrayStages
import Theorems.RectangleTilingsLongHoleExport
import Theorems.RectangleTilingsDisjointCohortConversion

/-! Close a physical event band around its actual array inventory and top ports. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- A local literal-cut band with its positive remainder and open streams.
The independently tiled pieces may export through zero streams. -/
structure LiteralCohortStageCertificate (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (scale upper bound : ℕ) (start cut : ℤ) (height : ℕ) (arena input : Finset (Site 3))
    {n : ℕ} (a : Fin n → Atom P) where
  cutFits : start ≤ cut ∧ cut ≤ start + (height : ℤ)
  inputFits : input ⊆ arena
  arrayFits : arrayRowBase movie scale a ⊆ arena
  arrayHeight : ∀ j, (a j).height = (cut - start).toNat
  arrayDisjoint : Pairwise fun j k => Disjoint (arrayFootprint movie (a j) scale).finsetCells
    (arrayFootprint movie (a k) scale).finsetCells
  ports : Finset (Site 4)
  streams : LiteralMoviePorts M movie (start + (height : ℤ)) upper bound true ports
  portsContained : ports ⊆ literalTailRegion movie cut (start + (height : ℤ))
    (arena \ arrayRowBase movie scale a)
  positive : FiniteRegionTiling P (extrudedRegion movie start height arena \
    ((literalPrefixRegion movie start cut input ∪
      literalTailRegion movie cut (start + (height : ℤ)) (arrayRowBase movie scale a)) ∪ ports))

def CompiledLiteralCohort.toStageCertificate {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound height : ℕ} {start cut : ℤ} {arena input : Finset (Site 3)}
    {n : ℕ} {a : Fin n → Atom P}
    (C : CompiledLiteralCohort P M movie scale upper bound start cut height arena input a) :
    LiteralCohortStageCertificate P M movie scale upper bound start cut height arena input a :=
  ⟨C.cutFits, C.inputFits, C.arrayFits, C.arrayHeight, C.arrayDisjoint, C.exports.region,
    LiteralMoviePorts.ofTopExports C.exports, C.exports.contained, C.positive⟩

/-- Assemble different literal cohort cuts on one periodic transport
band. The genuine carrier prefill is restored. The physical holes
and every open port remain literal reserves, and the array boundary
retains the given atoms at their individual original heights. -/
theorem LiteralCohortStageCertificate.assemble_arrayStage_with_readback {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound height : ℕ} {start : ℤ} {κ : Type} [Fintype κ]
    (cut : κ → ℤ) (arena input : κ → Finset (Site 3)) (count : κ → ℕ)
    (a : ∀ c, Fin (count c) → Atom P)
    (C : ∀ c, LiteralCohortStageCertificate P M movie scale upper bound start (cut c) height (arena c) (input c) (a c))
    (base parked : Finset (Site 3)) (physical prefill : Finset (Site 4))
    (hScale : 0 < scale) (hPark : parked ⊆ base)
    (hIn : ∀ c, arena c ⊆ base \ parked) (hPair : Pairwise fun c d => Disjoint (arena c) (arena d))
    (hRepeat : ∀ R ∈ P, (R movie : ℕ) ∣ height)
    (hExterior : FiniteRegionTiling (deleteAxisPalette P movie) ((base \ parked) \ Finset.univ.biUnion arena))
    (hLedger : physical ∪ prefill = extrudedRegion movie start height parked ∪
      Finset.univ.biUnion (fun c => literalPrefixRegion movie start (cut c) (input c)))
    (hPrefillClear : Disjoint prefill physical) (hPrefill : FiniteRegionTiling P prefill) :
    let ports := Finset.univ.biUnion fun c => (C c).ports
    ∃ A : ArrayBoundary P movie scale,
      Nonempty (LiteralMoviePorts M movie (start + (height : ℤ)) upper (Fintype.card κ * bound) true ports) ∧
      (∀ c j, ((a c j).tile, (a c j).anchor) ∈ A.carriers ∧
        A.atom ((a c j).tile, (a c j).anchor) = a c j) ∧
      (∀ p ∈ A.carriers, ∃ c j, A.atom p = a c j) ∧
      PositiveArrayStage base (ArrayBoundary.empty P movie scale) A (physical ∪ ports) start height := by
  classical
  intro ports
  let row (c : κ) := arrayRowBase movie scale (a c)
  let before (c : κ) := literalPrefixRegion movie start (cut c) (input c)
  let after (c : κ) := literalTailRegion movie (cut c) (start + (height : ℤ)) (row c)
  let exit (c : κ) := (C c).ports
  let prefixes := Finset.univ.biUnion before
  let tails := Finset.univ.biUnion after
  let full := extrudedRegion movie start height base
  let zone (c : κ) := extrudedRegion movie start height (arena c)
  let stopped := extrudedRegion movie start height parked
  have hLedger' : physical ∪ prefill = stopped ∪ prefixes := hLedger
  have hFront (c : κ) : ((cut c - start).toNat : ℤ) = cut c - start :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (C c).cutFits.1)
  have hRear (c : κ) : ((start + (height : ℤ) - cut c).toNat : ℤ) = start + (height : ℤ) - cut c :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (C c).cutFits.2)
  have hFrontFit (c : κ) : (cut c - start).toNat ≤ height := by
    apply Int.ofNat_le.mp
    rw [hFront c]
    have h := (C c).cutFits.2
    omega
  have hBefore (c : κ) {u : Site 4} (hu : u ∈ before c) :
      u ∈ zone c ∧ u movie < cut c := by
    have h := (mem_extrudedRegion _ _ _ _ u).mp hu
    rw [hFront c] at h
    have hc := (C c).cutFits.2
    exact ⟨(mem_extrudedRegion _ _ _ _ u).mpr ⟨h.1, by omega, (C c).inputFits h.2.2⟩, by omega⟩
  have hAfter (c : κ) {u : Site 4} (hu : u ∈ after c) : u ∈ zone c ∧ cut c ≤ u movie := by
    have h := (mem_extrudedRegion _ _ _ _ u).mp hu
    rw [hRear c] at h
    exact ⟨(mem_extrudedRegion _ _ _ _ u).mpr
      ⟨(C c).cutFits.1.trans h.1, by omega, (C c).arrayFits h.2.2⟩, h.1⟩
  have hExit (c : κ) {u : Site 4} (hu : u ∈ exit c) : u ∈ zone c ∧ cut c ≤ u movie := by
    have h := (mem_extrudedRegion _ _ _ _ u).mp ((C c).portsContained hu)
    rw [hRear c] at h
    exact ⟨(mem_extrudedRegion _ _ _ _ u).mpr
      ⟨(C c).cutFits.1.trans h.1, by omega, (Finset.mem_sdiff.mp h.2.2).1⟩, h.1⟩
  have hZone (c : κ) : zone c ⊆ full := by
    intro u hu
    obtain ⟨hlo, hhi, hu⟩ := (mem_extrudedRegion _ _ _ _ u).mp hu
    exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨hlo, hhi, (Finset.mem_sdiff.mp (hIn c hu)).1⟩
  have hZonePair : Pairwise fun c d => Disjoint (zone c) (zone d) :=
    fun c d he => extrudedRegion_disjoint movie start height (hPair he)
  have hZonePark (c : κ) : Disjoint (zone c) stopped :=
    extrudedRegion_disjoint movie start height (Finset.sdiff_disjoint.mono_left (hIn c))
  have hExitPair : Pairwise fun c d => Disjoint (exit c) (exit d) :=
    fun c d he => (hZonePair he).mono (fun _ h => (hExit c h).1) (fun _ h => (hExit d h).1)
  have hClear : Disjoint (stopped ∪ prefixes) (tails ∪ ports) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨c, hc, hSide⟩ : ∃ c, u ∈ zone c ∧ cut c ≤ u movie := by
      rcases Finset.mem_union.mp hv with ht | he
      · obtain ⟨c, _, ht⟩ := Finset.mem_biUnion.mp ht
        exact ⟨c, hAfter c ht⟩
      · obtain ⟨c, _, he⟩ := Finset.mem_biUnion.mp he
        exact ⟨c, hExit c he⟩
    rcases Finset.mem_union.mp hu with h | h
    · exact Finset.disjoint_left.mp (hZonePark c) hc h
    · obtain ⟨d, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hd, hBeforeCut⟩ := hBefore d h
      by_cases he : c = d
      · subst d
        omega
      · exact Finset.disjoint_left.mp (hZonePair he) hc hd
  have hExitTails : Disjoint ports tails := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨c, _, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨d, _, hv⟩ := Finset.mem_biUnion.mp hv
    by_cases he : c = d
    · subst d
      have hp := (mem_extrudedRegion _ _ _ _ u).mp ((C c).portsContained hu)
      exact (Finset.mem_sdiff.mp hp.2.2).2 ((mem_extrudedRegion _ _ _ _ u).mp hv).2.2
    · exact Finset.disjoint_left.mp (hZonePair he) (hExit c hu).1 (hAfter d hv).1
  let J := Σ c : κ, Fin (count c)
  let atoms (j : J) := a j.1 j.2
  have hAtomBase (c : κ) (j : Fin (count c)) :
      (arrayFootprint movie (a c j) scale).finsetCells ⊆ arena c := by
    intro u hu
    exact (C c).arrayFits (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩)
  have hAtoms : Pairwise fun j k : J =>
      Disjoint (arrayFootprint movie (atoms j) scale).finsetCells (arrayFootprint movie (atoms k) scale).finsetCells := by
    rintro ⟨c, j⟩ ⟨d, k⟩ hn
    by_cases he : c = d
    · subst d
      exact (C c).arrayDisjoint (fun eq => hn (congrArg (Sigma.mk c) eq))
    · exact (hPair he).mono (hAtomBase c j) (hAtomBase d k)
  obtain ⟨A, _, hAtom, _, hAbove, hRead⟩ :=
    ArrayBoundary.exists_of_placed (movie := movie) (Finset.univ : Finset J) atoms hScale
      (fun {_} _ {_} _ he => hAtoms he)
  have hFits : A.Fits base height := by
    intro p hp
    obtain ⟨⟨c, j⟩, _, hEq⟩ := hRead p hp
    have ht := (C c).arrayHeight j
    exact ⟨(congrArg Atom.height hEq).trans_le (ht.trans_le (hFrontFit c)), by
      rw [hEq]
      exact (hAtomBase c j).trans ((hIn c).trans Finset.sdiff_subset)⟩
  have hEachTail (c : κ) : after c = arrayOutputTail Finset.univ movie scale start height (a c) := by
    have h := row_literalTail_eq movie scale height start (a c) (C c).arrayHeight (hFrontFit c)
    have he : start + ((cut c - start).toNat : ℤ) = cut c := by rw [hFront c]; omega
    rwa [he] at h
  have hTailRead : A.above start height = tails := by
    rw [hAbove start height]
    change _ = Finset.univ.biUnion after
    have h : (Finset.univ : Finset κ).biUnion after =
        Finset.univ.biUnion (fun c => arrayOutputTail Finset.univ movie scale start height (a c)) :=
      Finset.biUnion_congr rfl (fun c _ => hEachTail c)
    rw [h]
    ext u
    simp only [arrayOutputTail, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => ⟨j.1, j.2, hj⟩, fun ⟨c, j, hj⟩ => ⟨⟨c, j⟩, hj⟩⟩
  have hPiece := literalCohortConverters_assemble movie start height Finset.univ (base \ parked)
    arena input row cut exit (fun c _ => hIn c) (fun _ _ _ _ h => hPair h)
    (fun c _ => (C c).inputFits) (fun c _ => (C c).arrayFits) (fun c _ => (C c).cutFits)
    (fun c _ _ h => (hExit c h).1) hRepeat hExterior (fun c _ => (C c).positive)
  have hCombine : (Finset.univ.biUnion fun c => (before c ∪ after c) ∪ exit c) = prefixes ∪ (tails ∪ ports) := by
    ext u
    simp only [prefixes, tails, ports, exit, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      exists_or, or_assoc]
  change FiniteRegionTiling P (extrudedRegion movie start height (base \ parked) \
    Finset.univ.biUnion fun c => (before c ∪ after c) ∪ exit c) at hPiece
  rw [extrudedRegion_sdiff_set, sdiff_sdiff, hCombine] at hPiece
  change FiniteRegionTiling P (full \ (stopped ∪ (prefixes ∪ (tails ∪ ports)))) at hPiece
  rw [← Finset.union_assoc, ← hLedger'] at hPiece
  have hRemoved : physical ∪ prefill ⊆ full := by
    rw [hLedger']
    apply Finset.union_subset
    · intro u hu
      obtain ⟨hlo, hhi, h⟩ := (mem_extrudedRegion _ _ _ _ u).mp hu
      exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨hlo, hhi, hPark h⟩
    · intro u hu
      obtain ⟨c, _, hu⟩ := Finset.mem_biUnion.mp hu
      exact hZone c (hBefore c hu).1
  have hOldOut : Disjoint (physical ∪ prefill) (tails ∪ ports) := by rwa [hLedger']
  have hTiled := literalCohortConverter_assemble_absorption
    (Finset.subset_union_right.trans hRemoved)
    (Finset.disjoint_union_right.mpr ⟨hPrefillClear, hOldOut.mono_left Finset.subset_union_right⟩)
    hPrefill hPiece
  have hPortSub : ports ⊆ full := by
    intro u hu
    obtain ⟨c, _, hu⟩ := Finset.mem_biUnion.mp hu
    exact hZone c (hExit c hu).1
  have hEmpty : (ArrayBoundary.empty P movie scale).below start = ∅ := by
    simp [ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]
  refine ⟨A, ⟨LiteralMoviePorts.biUnion exit (fun c => (C c).streams) hExitPair⟩,
    fun c j => hAtom ⟨c, j⟩ (Finset.mem_univ _), ?_, by simp [ArrayBoundary.Fits, ArrayBoundary.empty],
    hFits, Finset.union_subset (Finset.subset_union_left.trans hRemoved) hPortSub, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨c, j⟩, _, h⟩ := hRead p hp
    exact ⟨c, j, h⟩
  · rw [hEmpty]
    simp
  · rw [hEmpty, hTailRead, Finset.empty_union]
    exact Finset.disjoint_union_left.mpr
      ⟨hOldOut.mono Finset.subset_union_left Finset.subset_union_left, hExitTails⟩
  · rw [hEmpty, hTailRead, Finset.empty_union]
    simpa only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using hTiled

theorem LiteralCohortStageCertificate.assemble_arrayStage {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound height : ℕ} {start : ℤ} {κ : Type} [Fintype κ]
    (cut : κ → ℤ) (arena input : κ → Finset (Site 3)) (count : κ → ℕ)
    (a : ∀ c, Fin (count c) → Atom P)
    (C : ∀ c, LiteralCohortStageCertificate P M movie scale upper bound start (cut c) height (arena c) (input c) (a c))
    (base parked : Finset (Site 3)) (physical prefill : Finset (Site 4))
    (hScale : 0 < scale) (hPark : parked ⊆ base)
    (hIn : ∀ c, arena c ⊆ base \ parked) (hPair : Pairwise fun c d => Disjoint (arena c) (arena d))
    (hRepeat : ∀ R ∈ P, (R movie : ℕ) ∣ height)
    (hExterior : FiniteRegionTiling (deleteAxisPalette P movie) ((base \ parked) \ Finset.univ.biUnion arena))
    (hLedger : physical ∪ prefill = extrudedRegion movie start height parked ∪
      Finset.univ.biUnion (fun c => literalPrefixRegion movie start (cut c) (input c)))
    (hPrefillClear : Disjoint prefill physical) (hPrefill : FiniteRegionTiling P prefill) :
    let ports := Finset.univ.biUnion fun c => (C c).ports
    ∃ A : ArrayBoundary P movie scale,
      Nonempty (LiteralMoviePorts M movie (start + (height : ℤ)) upper (Fintype.card κ * bound) true ports) ∧
      (∀ c j, ((a c j).tile, (a c j).anchor) ∈ A.carriers ∧
        A.atom ((a c j).tile, (a c j).anchor) = a c j) ∧
      PositiveArrayStage base (ArrayBoundary.empty P movie scale) A (physical ∪ ports) start height := by
  obtain ⟨A, hPorts, hRead, _, hPositive⟩ :=
    LiteralCohortStageCertificate.assemble_arrayStage_with_readback cut arena input count a C
      base parked physical prefill hScale hPark hIn hPair hRepeat hExterior hLedger hPrefillClear hPrefill
  exact ⟨A, hPorts, hRead, hPositive⟩

/-- Assemble cohorts emitted by the grouped auxiliary converter. -/
theorem CompiledLiteralCohort.assemble_arrayStage {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound height : ℕ} {start : ℤ} {κ : Type} [Fintype κ]
    (cut : κ → ℤ) (arena input : κ → Finset (Site 3)) (count : κ → ℕ)
    (a : ∀ c, Fin (count c) → Atom P)
    (C : ∀ c, CompiledLiteralCohort P M movie scale upper bound start (cut c) height (arena c) (input c) (a c))
    (base parked : Finset (Site 3)) (physical prefill : Finset (Site 4))
    (hScale : 0 < scale) (hPark : parked ⊆ base)
    (hIn : ∀ c, arena c ⊆ base \ parked) (hPair : Pairwise fun c d => Disjoint (arena c) (arena d))
    (hRepeat : ∀ R ∈ P, (R movie : ℕ) ∣ height)
    (hExterior : FiniteRegionTiling (deleteAxisPalette P movie) ((base \ parked) \ Finset.univ.biUnion arena))
    (hLedger : physical ∪ prefill = extrudedRegion movie start height parked ∪
      Finset.univ.biUnion (fun c => literalPrefixRegion movie start (cut c) (input c)))
    (hPrefillClear : Disjoint prefill physical) (hPrefill : FiniteRegionTiling P prefill) :
    let ports := Finset.univ.biUnion fun c => (C c).exports.region
    ∃ A : ArrayBoundary P movie scale,
      Nonempty (LiteralMoviePorts M movie (start + (height : ℤ)) upper (Fintype.card κ * bound) true ports) ∧
      (∀ c j, ((a c j).tile, (a c j).anchor) ∈ A.carriers ∧
        A.atom ((a c j).tile, (a c j).anchor) = a c j) ∧
      PositiveArrayStage base (ArrayBoundary.empty P movie scale) A (physical ∪ ports) start height := by
  exact LiteralCohortStageCertificate.assemble_arrayStage cut arena input count a
    (fun c => (C c).toStageCertificate) base parked physical prefill
    hScale hPark hIn hPair hRepeat hExterior hLedger hPrefillClear hPrefill

end ContinuousRectangleTilings
