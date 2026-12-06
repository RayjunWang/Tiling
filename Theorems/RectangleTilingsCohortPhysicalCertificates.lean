import Theorems.RectangleTilingsActualCohortConverter

/-! The lower-core cover and ambient neutrality from actual branches. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

def CohortCoreCover.ofIndexedFamily {I : Type} [Fintype I] {M width : ℕ}
    (region : I → Finset (Site 3)) (C : ∀ t, CohortCoreCover M width (region t))
    (hd : Pairwise (fun t s => Disjoint (region t) (region s))) :
    CohortCoreCover M width (Finset.univ.biUnion region) := by
  let B (t : Σ i, Fin (C i).count) := (C t.1).box t.2
  apply CohortCoreCover.ofIndexed B (fun t => (C t.1).fat t.2) (fun t => (C t.1).periodic t.2)
  · rintro ⟨t, a⟩ ⟨s, b⟩ hne
    by_cases h : t = s
    · subst s
      exact (C t).disjoint (fun e => hne (congrArg (fun k => (⟨t, k⟩ : Σ i, Fin (C i).count)) e))
    · exact (hd h).mono ((C t).box_subset a) ((C s).box_subset b)
  · ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨t, j⟩, h⟩
      exact ⟨t, (C t).box_subset j h⟩
    · rintro ⟨t, ht⟩
      have hm : u ∈ Finset.univ.biUnion (fun j => ((C t).box j).finsetCells) := (C t).cover.symm ▸ ht
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hm
      exact ⟨⟨t, j⟩, hj⟩

namespace ProtectedCohortExterior

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {g : ℤ}
  {Lyt : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch Lyt}
  (X : ProtectedCohortExterior Lyt branch)

def lowerCoreCover_of_periodicBranches (hg : 0 < g) {M lower : ℕ} (hWidth : (lower : ℤ) ≤ g)
    (hRoom : ∀ v j, (M : ℤ) ∣ (Lyt.roomCore v).upper j - (Lyt.roomCore v).lower j)
    (hCorridor : ∀ e j, j ≠ Lyt.axis e →
      (M : ℤ) ∣ (Lyt.corridorCore e).upper j - (Lyt.corridorCore e).lower j)
    (hWin : ∀ t j, j ≠ (branch t).axis → (M : ℤ) ∣ (branch t).window.upper j - (branch t).window.lower j)
    (hLink : ∀ t j, j ≠ (branch t).axis → (M : ℤ) ∣ (branch t).linkCore.upper j - (branch t).linkCore.lower j) :
    CohortCoreCover M lower X.lowerCore := by
  let win (t : I) := (branch t).window.finsetCells
  let link (t : I) := (branch t).linkCore.finsetCells
  have hW (t : I) : win t ⊆ cohortExteriorOuter Lyt branch (some (.inl t)) := by
    intro u hu
    exact Finset.mem_union_right _
      (((branch t).armShell.nested hg.le).finsetCells_subset hu)
  have hL (t : I) : link t ⊆ cohortExteriorOuter Lyt branch (some (.inr t)) :=
    ((branch t).linkShell.nested hg.le).finsetCells_subset
  have hWPair : Pairwise (fun t s => Disjoint (win t) (win s)) :=
    fun _ _ h => (X.outerDisjoint (fun he => h (Sum.inl.inj (Option.some.inj he)))).mono (hW _) (hW _)
  have hLPair : Pairwise (fun t s => Disjoint (link t) (link s)) :=
    fun _ _ h => (X.outerDisjoint (fun he => h (Sum.inr.inj (Option.some.inj he)))).mono (hL _) (hL _)
  let W := CohortCoreCover.ofIndexedFamily win (fun t => (branch t).armShell.coreCohortCover hWidth (hWin t)) hWPair
  let C := CohortCoreCover.ofIndexedFamily link (fun t => (branch t).linkShell.coreCohortCover hWidth (hLink t)) hLPair
  have hWinLink : Disjoint (Finset.univ.biUnion win) (Finset.univ.biUnion link) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨t, _, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨s, _, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (X.outerDisjoint (by simp :
      (some (.inl t) : CohortExteriorPiece I) ≠ some (.inr s))) (hW t hu) (hL s hv)
  have hRegular : Disjoint Lyt.innerNetwork (Finset.univ.biUnion win ∪ Finset.univ.biUnion link) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hz := X.innerPiece_subset_outer hg none hu
    rcases Finset.mem_union.mp hv with hw | hc
    · obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp hw
      exact Finset.disjoint_left.mp (X.outerDisjoint (by simp :
        (none : CohortExteriorPiece I) ≠ some (.inl t))) hz (hW t h)
    · obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp hc
      exact Finset.disjoint_left.mp (X.outerDisjoint (by simp :
        (none : CohortExteriorPiece I) ≠ some (.inr t))) hz (hL t h)
  exact (Lyt.innerCohortCoreCover hg hWidth hRoom hCorridor).union (W.union C hWinLink) hRegular

end ProtectedCohortExterior

/-- Actual F/G branches are neutral in the original-period quotient.
Only their outer arenas and full exit links enter the assertion. -/
theorem openCornerTerminalBranch_outerPeriod_zero {V E : Type} {T : ℕ}
    (Lyt : ProtectedNetworkLayout V E (T : ℤ)) (M : ℕ+)
    (a : Site 3) (s : Fin 3 → Bool) (f L qF qG : Fin 3 → ℕ) (spanF spanG : ℕ)
    (hT : 0 < T) (hL : ∀ j, f j ≤ L j) (hPer : ∀ j, (M : ℕ) ∣ L j) (hMT : (M : ℕ) ∣ T)
    (hNormF : f 0 + T ≤ L 0) (hNormG : T ≤ f 1) (hSpanF : T ≤ spanF) (hSpanG : T ≤ spanG)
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
    let B := openCornerTerminalBranch Lyt a s f L qF qG spanF spanG hT hL hNormF hNormG
      hSpanF hSpanG hF hG kind v hRoom hEntrance
    finiteRegionCharge (periodPalette M) B.outerNode = 0 ∧
      finiteRegionCharge (periodPalette M) B.outerLink.finsetCells = 0 := by
  obtain ⟨_, hNodeF, hNodeG, _⟩ := openCornerArenas_neutral M (geometricFactor_period_eq_zero M) a s f L hL hPer
  have hPart := openCornerArenas_partitions a s f L hL
  obtain ⟨lF, lG, _, _, _, _, _, hPerF, hPerG, _⟩ :=
    openCorner_exitLinks a s f L qF qG M T T spanF spanG le_rfl hSpanF hSpanG hF hG hMT hMT
  have hTz : (0 : ℤ) ≤ T := Int.ofNat_le.mpr hT.le
  cases kind
  · constructor
    · change finiteRegionCharge (periodPalette M)
        ((openCornerArenas a s f L).footprint.finsetCells ∪ (openCornerArenas a s f L).fArm.finsetCells) = 0
      rw [hPart.fArena_split]
      exact hNodeF
    · change finiteRegionCharge (periodPalette M) (openCornerFExitLink a s L qF (T + 2 * T) spanF).finsetCells = 0
      refine (HalfOpenLatticeBox.exists_periodBarTiling _ M 1 (fun j => ?_) (hPerF 1 (by decide))).charge_eq_zero
      obtain ⟨hl, hc, hu⟩ := lF.nested hTz j
      exact hl.trans (hc.trans hu)
  · constructor
    · change finiteRegionCharge (periodPalette M)
        ((openCornerArenas a s f L).gTerminal ∪ (openCornerArenas a s f L).gArm.finsetCells) = 0
      rw [hPart.gArena_split]
      exact hNodeG
    · change finiteRegionCharge (periodPalette M) (openCornerGExitLink a s f L qG (T + 2 * T) spanG).finsetCells = 0
      refine (HalfOpenLatticeBox.exists_periodBarTiling _ M 0 (fun j => ?_) (hPerG 0 (by decide))).charge_eq_zero
      obtain ⟨hl, hc, hu⟩ := lG.nested hTz j
      exact hl.trans (hc.trans hu)

end ContinuousRectangleTilings

