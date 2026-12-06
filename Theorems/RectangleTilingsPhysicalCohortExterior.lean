import Theorems.RectangleTilingsProtectedCohortExterior
import Theorems.RectangleTilingsPhysicalCohortConverter

/-! Actual F/G terminal branches of the mixed exterior chart. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- The F and G exits of a physical node can be assigned to different
cohorts. Each branch uses the actual window, link, and target room. -/
def openCornerTerminalBranch {V E : Type} {T : ℕ} (Lyt : ProtectedNetworkLayout V E (T : ℤ))
    (a : Site 3) (s : Fin 3 → Bool) (f L qF qG : Fin 3 → ℕ) (spanF spanG : ℕ)
    (hT : 0 < T) (hL : ∀ j, f j ≤ L j) (hNormF : f 0 + T ≤ L 0) (hNormG : T ≤ f 1)
    (hSpanF : T ≤ spanF) (hSpanG : T ≤ spanG)
    (hF : ∀ j ≠ 0, qF j + (T + 2 * T) ≤ f j) (hG : ∀ j ≠ 1, qG j + (T + 2 * T) ≤ f j)
    (kind : Bool) (v : V)
    (hRoom : if kind then
      CorridorRoomProfile (openCornerGExitLink a s f L qG (T + 2 * T) spanG)
        (openCornerGExitLink a s f L (openCornerExitOffset qG T) T spanG)
        (Lyt.room v) (Lyt.roomCore v) 1 (s 1)
      else CorridorRoomProfile (openCornerFExitLink a s L qF (T + 2 * T) spanF)
        (openCornerFExitLink a s L (openCornerExitOffset qF T) T spanF)
        (Lyt.room v) (Lyt.roomCore v) 0 (s 0))
    (hEntrance : annularArmIndex (if kind then 1 else 0) (s (if kind then 1 else 0)) ∈ Lyt.arms v) :
    CohortTerminalBranch Lyt := by
  let A := openCornerArenas a s f L
  let hArm := openCorner_windowArmShells a s f L qF qG T T le_rfl hNormF hNormG hF hG
  let hLink := openCorner_exitLinks a s f L qF qG T T T spanF spanG
    le_rfl hSpanF hSpanG hF hG (dvd_refl T) (dvd_refl T)
  let hAttach := openCorner_exitShellAttaches a s f L qF qG T T T spanF spanG
    hT le_rfl hNormF hNormG hSpanF hSpanG hF hG (dvd_refl T) (dvd_refl T)
  have hPart : A.Partitions := openCornerArenas_partitions a s f L hL
  cases kind
  · exact ⟨A.footprint.finsetCells, A.fArm, openCornerFWindow a s f L (openCornerExitOffset qF T) T,
      openCornerFExitLink a s L qF (T + 2 * T) spanF,
      openCornerFExitLink a s L (openCornerExitOffset qF T) T spanF, 0, s 0, v,
      hPart.fSplit_disjoint, hArm.1, hLink.1, hAttach.1, hLink.2.2.2.2.2.1, hRoom, hEntrance⟩
  · exact ⟨A.gTerminal, A.gArm, openCornerGWindow a s f L (openCornerExitOffset qG T) T,
      openCornerGExitLink a s f L qG (T + 2 * T) spanG,
      openCornerGExitLink a s f L (openCornerExitOffset qG T) T spanG, 1, s 1, v,
      hPart.gSplit_disjoint, hArm.2, hLink.2.1, hAttach.2, hLink.2.2.2.2.2.2.1, hRoom, hEntrance⟩

namespace ProtectedCohortExterior

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {g : ℤ}
  {L : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch L}
  (X : ProtectedCohortExterior L branch)

def physicalInput (_X : ProtectedCohortExterior L branch) : Finset (Site 3) :=
  Finset.univ.biUnion fun j => (branch j).input

def lowerCore (_X : ProtectedCohortExterior L branch) : Finset (Site 3) :=
  L.innerNetwork ∪ ((Finset.univ.biUnion fun j => (branch j).window.finsetCells) ∪
    (Finset.univ.biUnion fun j => (branch j).linkCore.finsetCells))

theorem inner_eq_physicalInput_union_lowerCore :
    X.inner = X.physicalInput ∪ X.lowerCore := by
  ext u
  simp only [inner, physicalInput, lowerCore, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht⟩
    rcases t with _ | ⟨t | t⟩
    · exact Or.inr (Or.inl ht)
    · rcases Finset.mem_union.mp ht with hi | hw
      · exact Or.inl ⟨t, hi⟩
      · exact Or.inr (Or.inr (Or.inl ⟨t, hw⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t, ht⟩))
  · rintro (⟨t, ht⟩ | h | ⟨t, ht⟩ | ⟨t, ht⟩)
    · exact ⟨some (.inl t), Finset.mem_union_left _ ht⟩
    · exact ⟨none, h⟩
    · exact ⟨some (.inl t), Finset.mem_union_right _ ht⟩
    · exact ⟨some (.inr t), ht⟩

theorem physicalInput_disjoint_lowerCore (hg : 0 < g) : Disjoint X.physicalInput X.lowerCore := by
  apply Finset.disjoint_left.mpr
  intro u hInput hCore
  obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hInput
  have hNode : u ∈ cohortExteriorOuter L branch (some (.inl t)) := Finset.mem_union_left _ ht
  rcases Finset.mem_union.mp hCore with hreg | hext
  · exact Finset.disjoint_left.mp (X.outerDisjoint (by simp : (some (.inl t) : CohortExteriorPiece I) ≠ none))
      hNode (X.innerPiece_subset_outer hg none hreg)
  · rcases Finset.mem_union.mp hext with hwindow | hlink
    · obtain ⟨s, _, hw⟩ := Finset.mem_biUnion.mp hwindow
      have hArm := ((branch s).armShell.nested hg.le).finsetCells_subset hw
      by_cases he : t = s
      · subst s
        exact Finset.disjoint_left.mp (branch t).inputDisjointArm ht hArm
      · have hne : (some (.inl t) : CohortExteriorPiece I) ≠ some (.inl s) := by
          intro h
          exact he (Sum.inl.inj (Option.some.inj h))
        exact Finset.disjoint_left.mp (X.outerDisjoint hne) hNode (Finset.mem_union_right _ hArm)
    · obtain ⟨s, _, hw⟩ := Finset.mem_biUnion.mp hlink
      have hne : (some (.inl t) : CohortExteriorPiece I) ≠ some (.inr s) := by simp
      exact Finset.disjoint_left.mp (X.outerDisjoint hne) hNode (X.innerPiece_subset_outer hg (some (.inr s)) hw)

theorem arena_periodCharge_zero (M : ℕ+)
    (hL : finiteRegionCharge (periodPalette M) L.arena = 0)
    (hNode : ∀ t, finiteRegionCharge (periodPalette M) (branch t).outerNode = 0)
    (hLink : ∀ t, finiteRegionCharge (periodPalette M) (branch t).outerLink.finsetCells = 0) :
    finiteRegionCharge (periodPalette M) X.arena = 0 := by
  have hq (p : CohortExteriorPiece I) :
      finiteRegionCharge (periodPalette M) (cohortExteriorOuter L branch p) = 0 := by
    rcases p with _ | ⟨t | t⟩
    · exact hL
    · exact hNode t
    · exact hLink t
  unfold arena finiteRegionCharge
  rw [Finset.sum_biUnion]
  · exact Finset.sum_eq_zero (fun p _ => hq p)
  · exact fun _ _ _ _ he => X.outerDisjoint he

theorem shell_projectedCharge_zero {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (i : Fin 4) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {width : ℕ} (core : CohortCoreCover M width X.lowerCore) (hg : 0 < g)
    (hInput : finiteRegionCharge (deleteAxisPalette P i) X.physicalInput = 0)
    (hArena : finiteRegionCharge (periodPalette M) X.arena = 0) :
    finiteRegionCharge (deleteAxisPalette P i) X.cells = 0 := by
  have hSub : X.physicalInput ∪ X.lowerCore ⊆ X.arena := by
    rw [← X.inner_eq_physicalInput_union_lowerCore, ← (X.partition hg).2]
    exact Finset.subset_union_right
  rw [X.cells_eq_sdiff hg, X.inner_eq_physicalInput_union_lowerCore]
  exact physicalCohort_exterior_projectedCharge_zero hP M i hM _ _ _
    core hSub (X.physicalInput_disjoint_lowerCore hg) hInput hArena

end ProtectedCohortExterior

end ContinuousRectangleTilings

