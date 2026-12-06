import Theorems.RectangleTilingsCohortTerminalMatching
import Theorems.RectangleTilingsNetworkPeriodNeutral

/-! Periodic base pieces of the actual lower part of a cohort converter. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton ProjectedArray

/-- A literal disjoint cover by fat rectangles, each periodic in two base axes. -/
structure CohortCoreCover (M width : ℕ) (U : Finset (Site 3)) where
  count : ℕ
  box : Fin count → HalfOpenLatticeBox 3
  fat : ∀ t j, (width : ℤ) ≤ (box t).upper j - (box t).lower j
  periodic : ∀ t, ∃ free : Fin 3, ∀ j ≠ free, (M : ℤ) ∣ (box t).upper j - (box t).lower j
  disjoint : Pairwise (fun t s => Disjoint (box t).finsetCells (box s).finsetCells)
  cover : (Finset.univ.biUnion fun t => (box t).finsetCells) = U

namespace CohortCoreCover

variable {M width : ℕ} {U : Finset (Site 3)}

def weakenWidth (C : CohortCoreCover M width U) {width' : ℕ} (h : width' ≤ width) :
    CohortCoreCover M width' U :=
  { count := C.count
    box := C.box
    fat := fun t j => (Int.ofNat_le.mpr h).trans (C.fat t j)
    periodic := C.periodic
    disjoint := C.disjoint
    cover := C.cover }

def ofIndexed {ι : Type*} [Fintype ι] (B : ι → HalfOpenLatticeBox 3)
    (hFat : ∀ t j, (width : ℤ) ≤ (B t).upper j - (B t).lower j)
    (hPeriod : ∀ t, ∃ free : Fin 3, ∀ j ≠ free, (M : ℤ) ∣ (B t).upper j - (B t).lower j)
    (hDisj : Pairwise (fun t s => Disjoint (B t).finsetCells (B s).finsetCells))
    (hCover : (Finset.univ.biUnion fun t => (B t).finsetCells) = U) : CohortCoreCover M width U := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, B ∘ e, fun t => hFat (e t), fun t => hPeriod (e t), ?_, ?_⟩
  · intro a b h
    exact hDisj (fun h' => h (e.injective h'))
  · rw [← hCover]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨t, ht⟩ => ⟨e t, ht⟩, fun ⟨t, ht⟩ => ⟨e.symm t, by simpa using ht⟩⟩

theorem box_subset (C : CohortCoreCover M width U) (t : Fin C.count) : (C.box t).finsetCells ⊆ U := by
  intro u hu
  have hm : u ∈ Finset.univ.biUnion (fun t => (C.box t).finsetCells) :=
    Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hu⟩
  exact C.cover ▸ hm

def union {V : Finset (Site 3)} (C : CohortCoreCover M width U) (D : CohortCoreCover M width V)
    (hUV : Disjoint U V) : CohortCoreCover M width (U ∪ V) := by
  let B : Fin C.count ⊕ Fin D.count → HalfOpenLatticeBox 3 := Sum.elim C.box D.box
  apply ofIndexed B
  · intro t
    rcases t with a | b
    · exact C.fat a
    · exact D.fat b
  · intro t
    rcases t with a | b
    · exact C.periodic a
    · exact D.periodic b
  · intro t s h
    rcases t with a | b <;> rcases s with c | d
    · exact C.disjoint (fun e => h (congrArg Sum.inl e))
    · exact hUV.mono (C.box_subset a) (D.box_subset d)
    · exact hUV.symm.mono (D.box_subset b) (C.box_subset c)
    · exact D.disjoint (fun e => h (congrArg Sum.inr e))
  · apply Eq.trans _ (congrArg₂ (· ∪ ·) C.cover D.cover)
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨t, ht⟩
      rcases t with a | b
      · exact Or.inl ⟨a, ht⟩
      · exact Or.inr ⟨b, ht⟩
    · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
      · exact ⟨.inl a, ha⟩
      · exact ⟨.inr b, hb⟩

theorem periodTiling (M : ℕ+) (C : CohortCoreCover M width U) : FiniteRegionTiling (periodPalette M) U := by
  rw [← C.cover]
  apply FiniteRegionTiling.biUnion
  · exact fun _ _ _ _ he => C.disjoint he
  · intro t _
    obtain ⟨i, hi⟩ := C.periodic t
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := by
      by_cases h : i = 0
      · exact ⟨1, by rw [h]; decide⟩
      · exact ⟨0, Ne.symm h⟩
    exact (C.box t).exists_periodBarTiling M j
      (fun k => sub_nonneg.mp ((Int.natCast_nonneg width).trans (C.fat t k))) (hi j hj)

theorem exists_originalPrefix_threshold {P : Finset (Box 4)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
      (U : Finset (Site 3)) (_cert : CohortCoreCover M C U) (i : Fin 4) (start : ℤ) (front : ℕ),
      C ≤ front → FiniteRegionTiling P (extrudedRegion i start front U) := by
  obtain ⟨C, hC, fill⟩ := hP.exists_networkPrefixCells_threshold_four
  refine ⟨C, hC, ?_⟩
  intro M hM U cert i start front hf
  rw [← cert.cover]
  exact fill M hM i Finset.univ cert.box start front hf
    (fun _ _ _ _ h => cert.disjoint h) (fun t _ => cert.fat t) (fun t _ => cert.periodic t)

end CohortCoreCover

def ProtectedNetworkLayout.innerCohortCoreCover
    {V E : Type} [Fintype V] [Fintype E] {g : ℤ} (L : ProtectedNetworkLayout V E g)
    (hg : 0 < g) {M width : ℕ} (hWidth : (width : ℤ) ≤ g)
    (hRoom : ∀ v j, (M : ℤ) ∣ (L.roomCore v).upper j - (L.roomCore v).lower j)
    (hLink : ∀ e j, j ≠ L.axis e → (M : ℤ) ∣ (L.corridorCore e).upper j - (L.corridorCore e).lower j) :
    CohortCoreCover M width L.innerNetwork :=
  CohortCoreCover.ofIndexed L.innerBox (fun t j => hWidth.trans (L.innerCell_width t j))
    (L.innerCell_two_periodicSides M hRoom hLink) (L.innerBox_pairwiseDisjoint hg) L.innerNetwork_eq_biUnion.symm

def PrivateCohortComb.entranceCoreCover {n : ℕ} (W : PrivateCohortComb n)
    (T : ℕ) (hT : 0 < T) (axis : Fin (n + 1) → Fin 3) (side : Fin (n + 1) → Bool)
    {M width : ℕ} (hWidth : width ≤ T) (hPeriod : M ∣ T) :
    CohortCoreCover M width (W.physicalWithEntrances T hT axis side).innerNetwork :=
  (W.physicalWithEntrances T hT axis side).innerCohortCoreCover (by exact_mod_cast hT) (by exact_mod_cast hWidth)
    (W.skeleton.placed_roomCore_period M T hPeriod)
    (fun e _ hj => W.skeleton.placed_linkCore_period M T hPeriod e hj)

def StraightCorridorShell.coreCohortCover {outer core : HalfOpenLatticeBox 3} {axis : Fin 3} {g : ℤ}
    (G : StraightCorridorShell outer core axis g) {M width : ℕ} (hWidth : (width : ℤ) ≤ g)
    (hM : ∀ j ≠ axis, (M : ℤ) ∣ core.upper j - core.lower j) :
    CohortCoreCover M width core.finsetCells :=
  CohortCoreCover.ofIndexed (fun _ : Unit => core)
    (fun _ j => hWidth.trans (by
      by_cases hj : j = axis
      · subst j
        rw [G.lower_end, G.upper_end]
        exact G.length
      · exact G.transverse j hj none))
    (fun _ => ⟨axis, hM⟩) (fun a b h => (h (Subsingleton.elim a b)).elim)
    (by simp)

theorem ProtectedNetworkLayout.roomCore_subset_innerNetwork {V E : Type} [Fintype V] [Fintype E]
    {g : ℤ} (L : ProtectedNetworkLayout V E g) (v : V) :
    (L.roomCore v).finsetCells ⊆ L.innerNetwork := by
  rw [L.innerNetwork_eq_biUnion]
  exact fun _ h => Finset.mem_biUnion.mpr ⟨L.roomCoreSlot v, Finset.mem_univ _, h⟩

/-- Both original open-arm windows and their literal continuations have
two periodic base sides. Each event can use its own disjoint pair. -/
theorem openCorner_lowerCoreCovers
    (a : Site 3) (s : Fin 3 → Bool) (f L qF qG : Fin 3 → ℕ)
    (M width margin spanF spanG : ℕ) (hPos : 0 < margin) (hW : margin ≤ width)
    (hL : ∀ j, f j ≤ L j) (hNormF : f 0 + margin ≤ L 0) (hNormG : margin ≤ f 1)
    (hSpanF : margin ≤ spanF) (hSpanG : margin ≤ spanG)
    (hF : ∀ j ≠ 0, qF j + (width + 2 * margin) ≤ f j)
    (hG : ∀ j ≠ 1, qG j + (width + 2 * margin) ≤ f j)
    (hPeriodicWidth : M ∣ width) (hPeriodicMargin : M ∣ margin) :
    let WF := openCornerFWindow a s f L (openCornerExitOffset qF margin) width
    let WG := openCornerGWindow a s f L (openCornerExitOffset qG margin) width
    let CF := openCornerFExitLink a s L (openCornerExitOffset qF margin) width spanF
    let CG := openCornerGExitLink a s f L (openCornerExitOffset qG margin) width spanG
    Nonempty (CohortCoreCover M margin (WF.finsetCells ∪ CF.finsetCells)) ∧
      Nonempty (CohortCoreCover M margin (WG.finsetCells ∪ CG.finsetCells)) := by
  dsimp only
  let A := openCornerArenas a s f L
  obtain ⟨aF, aG⟩ := openCorner_windowArmShells a s f L qF qG width margin hW hNormF hNormG hF hG
  have hFitF (j : Fin 3) (hj : j ≠ 0) : openCornerExitOffset qF margin j + width ≤ f j := by
    have h := hF j hj
    dsimp only [openCornerExitOffset]
    omega
  have hFitG (j : Fin 3) (hj : j ≠ 1) : openCornerExitOffset qG margin j + width ≤ f j := by
    have h := hG j hj
    dsimp only [openCornerExitOffset]
    omega
  obtain ⟨hWF, hWG, _, _, _, _, _, hWperF, hWperG⟩ := openCornerArenas_exitWindows a s f L
    (openCornerExitOffset qF margin) (openCornerExitOffset qG margin) width hL hFitF hFitG
  obtain ⟨lF, lG, hEF, hEG, _, _, _, _, _, hCperF, hCperG⟩ :=
    openCorner_exitLinks a s f L qF qG M width margin spanF spanG
      hW hSpanF hSpanG hF hG hPeriodicWidth hPeriodicMargin
  have hWidth : (M : ℤ) ∣ (width : ℤ) := by exact_mod_cast hPeriodicWidth
  have hNonneg : (0 : ℤ) ≤ margin := Int.ofNat_le.mpr hPos.le
  have hPart : A.Partitions := openCornerArenas_partitions a s f L hL
  have hArmF : A.fArm.finsetCells ⊆ A.fArena.finsetCells ∪ A.gArena := by
    have h : A.fArm.finsetCells ⊆ A.fArena.finsetCells :=
      hPart.fArena_split ▸ Finset.subset_union_right
    exact h.trans Finset.subset_union_left
  have hArmG : A.gArm.finsetCells ⊆ A.fArena.finsetCells ∪ A.gArena := by
    have h : A.gArm.finsetCells ⊆ A.gArena := hPart.gArena_split ▸ Finset.subset_union_right
    exact h.trans Finset.subset_union_right
  refine ⟨⟨(aF.coreCohortCover le_rfl (fun j hj => hWperF j hj ▸ hWidth)).union
    (lF.coreCohortCover le_rfl hCperF) (?_)⟩, ⟨(aG.coreCohortCover le_rfl (fun j hj => hWperG j hj ▸ hWidth)).union
    (lG.coreCohortCover le_rfl hCperG) (?_)⟩⟩
  · exact hEF.symm.mono (hWF.trans hArmF) (lF.nested hNonneg).finsetCells_subset
  · exact hEG.symm.mono (hWG.trans hArmG) (lG.nested hNonneg).finsetCells_subset

end ContinuousRectangleTilings

