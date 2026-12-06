import Theorems.RectangleTilingsWidthFirstPrescribedWindows
import Theorems.RectangleTilingsCapCollarPrimitives
import Theorems.RectangleTilingsCapCollarAssembly

/-! Select all cap-core and stationary-collar outlets at once. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_jointCollaredCapExports_widthFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum : ℕ, ∃ radius : ℤ, 0 < radius ∧
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (E F : ι → HalfOpenLatticeBox 3)
      (movie : Fin 4) (start : ℤ) (height width bound : ℕ) (space : ℤ)
      (arrays : Finset (Site 3)) (hHeight : minimum ≤ height),
    (∀ p ∈ I, (F p).finsetCells ⊆ (E p).finsetCells) →
    (∀ p ∈ I, (E p).finsetCells ⊆ B.finsetCells) →
    ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
    let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
    arrays ⊆ core →
    ∀ (cover : AuxiliaryBasePrimitiveCover M width bound (core \ arrays))
      (base : Fin cover.count → Site 3)
      (S : ∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)),
    (∀ p j, j ≠ cover.normal p → (cover.box p).lower j + radius ≤ base p j ∧
      base p j + radius < (cover.box p).upper j ∧ (M : ℤ) ∣ base p j - (cover.box p).lower j) →
    let slots := Σ p : ↥I, Fin (S p).count
    let keys := Fin cover.count ⊕ slots
    let normal : keys → Fin 3 := Sum.elim cover.normal (fun p => (S p.1).normal p.2)
    let primitive : keys → HalfOpenLatticeBox 3 := Sum.elim cover.box (fun p => (S p.1).box p.2)
    ∃ Q : keys → HalfOpenLatticeBox 4,
      let removed := (Finset.univ : Finset keys).biUnion fun p => (Q p).finsetCells
      let incoming := extrudedRegion movie start height arrays
      let body := extrudedRegion movie start height (B.finsetCells \ I.biUnion fun p => (F p).finsetCells)
      (∀ p : keys, let i := movie.succAbove (normal p)
        (Q p).lower i = (primitive p).lower (normal p) ∧
        (Q p).upper i = (primitive p).upper (normal p) ∧
        (Q p).lower i < (Q p).upper i ∧ (M : ℤ) ∣ (Q p).upper i - (Q p).lower i ∧
        (Q p).upper movie = start + (height : ℤ) ∧
        (∀ j ≠ i, (C : ℤ) ≤ (Q p).upper j - (Q p).lower j ∧
          (Q p).upper j - (Q p).lower j < (C : ℤ) + (M : ℤ))) ∧
      (∀ p, (Q p).finsetCells ⊆ extrudedRegion movie start height (primitive p).finsetCells) ∧
      Pairwise (fun p q : keys => (projectedLatticeBox (Q p) movie).SeparatedBy
        (projectedLatticeBox (Q q) movie) guard) ∧
      (∀ p : slots, (projectedLatticeBox (Q (.inr p)) movie).SeparatedBy (F p.1.val) space) ∧
      Disjoint incoming removed ∧ incoming ∪ removed ⊆ body ∧
      FiniteRegionTiling P (body \ (incoming ∪ removed)) ∧
      (∀ p j, j ≠ normal p → (primitive p).lower j + guard ≤ (Q p).lower (movie.succAbove j) ∧
        (Q p).upper (movie.succAbove j) + guard ≤ (primitive p).upper j) := by
  classical
  obtain ⟨C, hC, hFloor, build⟩ :=
    hP.exists_protectedPrimitiveExports_at_baselines_widthFirst_four M hM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨radius, hRadius, build⟩ := build guard hGuard
  refine ⟨2 * C + (M : ℕ), radius, hRadius, ?_⟩
  intro ι I B E F movie start height width bound space arrays hHeight hInner hOuter hApart core
    hArrays cover base S hBase slots keys normal primitive
  let J : Finset keys := Finset.univ
  let location : keys → Site 3 := Sum.elim base (fun p => (S p.1).baseline p.2)
  let shell (p : ↥I) := (E p.val).finsetCells \ (F p.val).finsetCells
  have hCore (k : Fin cover.count) : (cover.box k).finsetCells ⊆ core \ arrays := by
    calc
      _ ⊆ Finset.univ.biUnion (fun q => (cover.box q).finsetCells) :=
        Finset.subset_biUnion_of_mem _ (Finset.mem_univ k)
      _ = _ := cover.cover
  have hCol (p : slots) : ((S p.1).box p.2).finsetCells ⊆ shell p.1 := by
    change _ ⊆ (E p.1.val).finsetCells \ (F p.1.val).finsetCells
    rw [← (S p.1).cover]
    exact (Finset.subset_biUnion_of_mem (fun q => ((S p.1).box q).finsetCells)
      (Finset.mem_univ p.2)).trans Finset.subset_union_left
  have hCoreCol (k : Fin cover.count) (p : slots) :
      Disjoint (cover.box k).finsetCells ((S p.1).box p.2).finsetCells := by
    have h : Disjoint core (I.biUnion fun p => (E p).finsetCells) := Finset.sdiff_disjoint
    exact h.mono ((hCore k).trans Finset.sdiff_subset)
      ((hCol p).trans (Finset.sdiff_subset.trans (Finset.subset_biUnion_of_mem (fun q => (E q).finsetCells) p.1.property)))
  have hDis (p q : keys) (hne : p ≠ q) : Disjoint (primitive p).finsetCells (primitive q).finsetCells := by
    cases p with
    | inl p =>
      cases q with
      | inl q => exact cover.disjoint (fun h => hne (congrArg Sum.inl h))
      | inr q => exact hCoreCol p q
    | inr p =>
      cases q with
      | inl q => exact (hCoreCol q p).symm
      | inr q =>
        obtain hEq | hNe := eq_or_ne p.1 q.1
        · rcases p with ⟨x, a⟩
          rcases q with ⟨y, b⟩
          change x = y at hEq
          subst y
          exact (S x).disjoint (fun h => hne (congrArg (fun k : Fin (S x).count => (Sum.inr (⟨x, k⟩ : slots) : keys)) h))
        · exact (hApart p.1.property q.1.property (fun h => hNe (Subtype.ext h))).mono
            ((hCol p).trans Finset.sdiff_subset) ((hCol q).trans Finset.sdiff_subset)
  have hSets : (J : Set keys).PairwiseDisjoint (fun p => (primitive p).cells) := by
    intro p _ q _ hne
    apply Set.disjoint_left.mpr
    intro u hp hq
    exact Finset.disjoint_left.mp (hDis p q hne)
      (((primitive p).mem_finsetCells_iff u).mpr hp) (((primitive q).mem_finsetCells_iff u).mpr hq)
  have hPos (p : keys) : (primitive p).lower (normal p) < (primitive p).upper (normal p) := by
    cases p with
    | inl p => exact (cover.geometry p).supportPositive
    | inr p => exact (S p.1).normal_pos p.2
  have hPeriod (p : keys) : (M : ℤ) ∣ (primitive p).upper (normal p) - (primitive p).lower (normal p) := by
    cases p with
    | inl p => exact (cover.geometry p).supportPeriod
    | inr p => exact (S p.1).periodic p.2
  have hLocations (p : keys) (j : Fin 3) (hj : j ≠ normal p) :
      (primitive p).lower j + radius ≤ location p j ∧
      location p j + radius < (primitive p).upper j ∧ (M : ℤ) ∣ location p j - (primitive p).lower j := by
    cases p with
    | inl p => exact hBase p j hj
    | inr p => exact (S p.1).baselines p.2 j hj
  obtain ⟨Q, hAll, hSep, hWalls⟩ := build J primitive normal location movie (fun _ => start) (fun _ => height)
    hSets (fun p _ => hLocations p) (fun p _ => hPos p) (fun p _ => hPeriod p) (fun _ _ => hHeight)
  have hOut (p : keys) := hAll p (Finset.mem_univ p)
  have fillFamily {α : Type} [Fintype α] (slot : α → keys) (hSlot : Function.Injective slot)
      (U : Finset (Site 3)) (hCover : (Finset.univ : Finset α).biUnion
        (fun p => (primitive (slot p)).finsetCells) = U) :
      let ports := (Finset.univ : Finset α).biUnion (fun p => (Q (slot p)).finsetCells)
      ports ⊆ extrudedRegion movie start height U ∧
        FiniteRegionTiling P (extrudedRegion movie start height U \ ports) := by
    let K : Finset α := Finset.univ
    let rooms (p : α) := extrudedRegion movie start height (primitive (slot p)).finsetCells
    let chosen (p : α) := (Q (slot p)).finsetCells
    have hRooms : (K : Set α).PairwiseDisjoint rooms := by
      intro p _ q _ hn
      exact extrudedRegion_disjoint _ _ _ (hDis _ _ (fun h => hn (hSlot h)))
    have hRoomsUnion : K.biUnion rooms = extrudedRegion movie start height U := by
      change K.biUnion (fun p => extrudedRegion movie start height (primitive (slot p)).finsetCells) = _
      rw [← extrudedRegion_biUnion, hCover]
    obtain ⟨hSub, _, hTile, _⟩ := networkPrefix_disjointExportUnion K rooms chosen hRooms
      (fun p _ => (hOut (slot p)).2.2.2.2.1) (fun p _ => (hOut (slot p)).2.2.2.2.2.1)
    rw [hRoomsUnion] at hSub hTile
    exact ⟨hSub, hTile⟩
  let incoming := extrudedRegion movie start height arrays
  let corePorts := (Finset.univ : Finset (Fin cover.count)).biUnion fun p => (Q (.inl p)).finsetCells
  let byCollar (p : ↥I) := (Finset.univ : Finset (Fin (S p).count)).biUnion
    fun f => (Q (.inr ⟨p, f⟩)).finsetCells
  let collarPorts (p : ι) := if hp : p ∈ I then byCollar ⟨p, hp⟩ else ∅
  have hCoreTile := fillFamily Sum.inl Sum.inl_injective (core \ arrays) cover.cover
  rw [extrudedRegion_sdiff_set] at hCoreTile
  have hCoreSub : incoming ∪ corePorts ⊆ extrudedRegion movie start height core := by
    refine Finset.union_subset ?_ (hCoreTile.1.trans Finset.sdiff_subset)
    intro u hu
    obtain ⟨hLo, hHi, hu⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hLo, hHi, hArrays hu⟩
  have hCoreDone : FiniteRegionTiling P (extrudedRegion movie start height core \ (incoming ∪ corePorts)) := by
    have he : (extrudedRegion movie start height core \ incoming) \ corePorts =
        extrudedRegion movie start height core \ (incoming ∪ corePorts) := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [← he]
    exact hCoreTile.2
  have collars (p : ↥I) :
      byCollar p ⊆ extrudedRegion movie start height (shell p) ∧
      FiniteRegionTiling P (extrudedRegion movie start height (shell p) \ byCollar p) := by
    let face := (Finset.univ : Finset (Fin (S p).count)).biUnion fun q => ((S p).box q).finsetCells
    let edge := extrudedRegion movie start height (S p).direct
    let layer := extrudedRegion movie start height face
    have expand (q : Fin (S p).count) : primitive (.inr ⟨p, q⟩) = (S p).box q := rfl
    have hF := fillFamily (fun q => Sum.inr ⟨p, q⟩)
      (fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2) face (by simp only [expand, face])
    have hCover : layer ∪ edge = extrudedRegion movie start height (shell p) := by
      change layer ∪ edge = extrudedRegion movie start height ((E p.val).finsetCells \ (F p.val).finsetCells)
      rw [← (S p).cover]
      ext u
      simp only [layer, edge, face, mem_extrudedRegion, Finset.mem_union]
      tauto
    have hD : Disjoint layer edge := extrudedRegion_disjoint _ _ _ (S p).directDisjoint
    refine ⟨?_, ?_⟩
    · change byCollar p ⊆ _
      rw [← hCover]
      exact hF.1.trans Finset.subset_union_left
    · rw [← hCover]
      have hSplit : (layer ∪ edge) \ byCollar p = (layer \ byCollar p) ∪ edge := by
        ext u
        have hd : u ∈ edge → u ∉ byCollar p := fun he hp => Finset.disjoint_left.mp hD (hF.1 hp) he
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      rw [hSplit]
      exact hF.2.union (S p).positive (hD.mono_left Finset.sdiff_subset)
  obtain ⟨hAllDisj, _, hSub, hTile⟩ := extruded_capCollars_assemble I B.finsetCells
    (fun p => (E p).finsetCells) (fun p => (F p).finsetCells) hInner hOuter hApart
    movie start height (incoming ∪ corePorts) collarPorts hCoreSub hCoreDone
    (fun p hp => by simpa only [collarPorts, dif_pos hp] using (collars ⟨p, hp⟩).1)
    (fun p hp => by simpa only [collarPorts, dif_pos hp] using (collars ⟨p, hp⟩).2)
  have hRead : (J.biUnion fun p => (Q p).finsetCells) = corePorts ∪ I.biUnion collarPorts := by
    ext u
    simp only [J, corePorts, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp⟩
      cases p with
      | inl p => exact Or.inl ⟨p, hp⟩
      | inr p =>
        right
        refine ⟨p.1.val, p.1.property, ?_⟩
        rw [show collarPorts p.1.val = byCollar p.1 from dif_pos p.1.property]
        exact Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _, hp⟩
    · rintro (⟨p, hp⟩ | ⟨p, hp, hu⟩)
      · exact ⟨.inl p, hp⟩
      · rw [show collarPorts p = byCollar ⟨p, hp⟩ from dif_pos hp] at hu
        obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hu
        exact ⟨.inr ⟨⟨p, hp⟩, q⟩, hq⟩
  refine ⟨Q, ?_, (fun p => (hOut p).2.2.2.2.1), ?_, ?_, ?_, ?_, ?_,
    fun p j hj => hWalls p (Finset.mem_univ p) j hj⟩
  · intro p
    have h := hOut p
    have hlo := h.1
    have hhi := h.2.1
    refine ⟨hlo, hhi, ?_, ?_, h.2.2.1, h.2.2.2.1⟩
    · rw [hlo, hhi]
      exact hPos p
    · rw [hlo, hhi]
      exact hPeriod p
  · exact fun _ _ h => hSep (Finset.mem_univ _) (Finset.mem_univ _) h
  · intro p
    exact (S p.1).clear p.2 _ (hOut (.inr p)).2.2.2.2.2.2.2
  · change Disjoint incoming (J.biUnion fun p => (Q p).finsetCells)
    rw [hRead]
    exact Finset.disjoint_union_right.mpr
      ⟨Finset.sdiff_disjoint.symm.mono_right hCoreTile.1,
        hAllDisj.mono_left Finset.subset_union_left⟩
  · change incoming ∪ (J.biUnion fun p => (Q p).finsetCells) ⊆ _
    rw [hRead, ← Finset.union_assoc]
    exact hSub
  · change FiniteRegionTiling P (_ \ (incoming ∪ (J.biUnion fun p => (Q p).finsetCells)))
    rw [hRead, ← Finset.union_assoc]
    exact hTile

theorem TwoAxisCondition.exists_jointCollaredCapExports_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (floor : ℕ) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ C minimum : ℕ, ∃ radius : ℤ,
    0 < C ∧ floor ≤ C ∧ 0 < radius ∧
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (E F : ι → HalfOpenLatticeBox 3)
      (movie : Fin 4) (start : ℤ) (height width bound : ℕ) (space : ℤ)
      (arrays : Finset (Site 3)) (hHeight : minimum ≤ height),
    (∀ p ∈ I, (F p).finsetCells ⊆ (E p).finsetCells) →
    (∀ p ∈ I, (E p).finsetCells ⊆ B.finsetCells) →
    ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
    let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
    arrays ⊆ core →
    ∀ (cover : AuxiliaryBasePrimitiveCover M width bound (core \ arrays))
      (base : Fin cover.count → Site 3)
      (S : ∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)),
    (∀ p j, j ≠ cover.normal p → (cover.box p).lower j + radius ≤ base p j ∧
      base p j + radius < (cover.box p).upper j ∧ (M : ℤ) ∣ base p j - (cover.box p).lower j) →
    let slots := Σ p : ↥I, Fin (S p).count
    let keys := Fin cover.count ⊕ slots
    let normal : keys → Fin 3 := Sum.elim cover.normal (fun p => (S p.1).normal p.2)
    let primitive : keys → HalfOpenLatticeBox 3 := Sum.elim cover.box (fun p => (S p.1).box p.2)
    ∃ Q : keys → HalfOpenLatticeBox 4,
      let removed := (Finset.univ : Finset keys).biUnion fun p => (Q p).finsetCells
      let incoming := extrudedRegion movie start height arrays
      let body := extrudedRegion movie start height (B.finsetCells \ I.biUnion fun p => (F p).finsetCells)
      (∀ p : keys, let i := movie.succAbove (normal p)
        (Q p).lower i = (primitive p).lower (normal p) ∧
        (Q p).upper i = (primitive p).upper (normal p) ∧
        (Q p).lower i < (Q p).upper i ∧ (M : ℤ) ∣ (Q p).upper i - (Q p).lower i ∧
        (Q p).upper movie = start + (height : ℤ) ∧
        (∀ j ≠ i, (C : ℤ) ≤ (Q p).upper j - (Q p).lower j ∧
          (Q p).upper j - (Q p).lower j < (C : ℤ) + (M : ℤ))) ∧
      (∀ p, (Q p).finsetCells ⊆ extrudedRegion movie start height (primitive p).finsetCells) ∧
      Pairwise (fun p q : keys => (projectedLatticeBox (Q p) movie).SeparatedBy
        (projectedLatticeBox (Q q) movie) guard) ∧
      (∀ p : slots, (projectedLatticeBox (Q (.inr p)) movie).SeparatedBy (F p.1.val) space) ∧
      Disjoint incoming removed ∧ incoming ∪ removed ⊆ body ∧
      FiniteRegionTiling P (body \ (incoming ∪ removed)) ∧
      (∀ p j, j ≠ normal p → (primitive p).lower j + guard ≤ (Q p).lower (movie.succAbove j) ∧
        (Q p).upper (movie.succAbove j) + guard ≤ (primitive p).upper j) := by
  obtain ⟨C, hC, hFloor, build⟩ := hP.exists_jointCollaredCapExports_widthFirst_four M hM floor
  obtain ⟨minimum, radius, hRadius, build⟩ := build guard hGuard
  exact ⟨C, minimum, radius, hC, hFloor, hRadius, build⟩

end ContinuousRectangleTilings
