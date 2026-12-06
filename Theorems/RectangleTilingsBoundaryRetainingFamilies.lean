import Theorems.RectangleTilingsBoundaryRetainingBridges

/-! Finite mixed-direction boundary-retaining bridges. Whole virtual
bridges are proof witnesses; all positive restoration is inside the real window. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

structure BoundaryRetainingLane {M : ℕ+} {movie : Fin 4} (P : Finset (Box 4))
    (C : PeriodicMovieClip M movie) (W : EventInterval) (forward : Bool)
    (height terminalMin : ℕ) where
  auxiliaryWidth : ℕ
  terminalWidth : ℕ
  bridge : StraightMovieBridge M movie
  auxiliary_bounds : terminalMin ≤ auxiliaryWidth ∧ auxiliaryWidth < terminalMin + (M : ℕ)
  terminal_bounds : terminalMin ≤ terminalWidth ∧ terminalWidth < terminalMin + (M : ℕ)
  auxiliary_complement : (M : ℕ) ∣ C.width + auxiliaryWidth
  terminal_complement : (M : ℕ) ∣ auxiliaryWidth + terminalWidth
  width_phase : Nat.ModEq (M : ℕ) C.width terminalWidth
  cut_exact : if forward then bridge.cut = W.lower ∧ bridge.arrival = W.lower + (height : ℤ)
    else bridge.cut = W.upper - (height : ℤ) ∧ bridge.arrival = W.upper
  auxiliary_width : (StraightMovieBridge.orientedSource forward bridge).width = auxiliaryWidth
  terminal_exact : (StraightMovieBridge.orientedCollector forward bridge) =
    C.atFace (if forward then W.lower + (height : ℤ)
      else W.upper - (height : ℤ) - (terminalWidth : ℤ)) terminalWidth
  inside_readback : bridge.cells.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper) =
    C.movieCells ∪ C.boundaryRetainingGap W forward height terminalWidth
  gap_disjoint : Disjoint C.movieCells (C.boundaryRetainingGap W forward height terminalWidth)
  gap_positive : FiniteRegionTiling P (C.boundaryRetainingGap W forward height terminalWidth)
  terminal_charge : finiteRegionCharge P (StraightMovieBridge.orientedCollector forward bridge).movieCells =
    finiteRegionCharge P C.movieCells

namespace BoundaryRetainingLane

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {C : PeriodicMovieClip M movie}
    {W : EventInterval} {forward : Bool} {height terminalMin : ℕ}

def terminal (L : BoundaryRetainingLane P C W forward height terminalMin) : PeriodicMovieClip M movie :=
  StraightMovieBridge.orientedCollector forward L.bridge

def gapRegion (L : BoundaryRetainingLane P C W forward height terminalMin) : Finset (Site 4) :=
  C.boundaryRetainingGap W forward height L.terminalWidth

theorem terminal_normalSupport (L : BoundaryRetainingLane P C W forward height terminalMin) :
    L.terminal.footprint = C.footprint ∧ L.terminal.normal = C.normal ∧
      L.terminal.axis = C.axis ∧ L.terminal.normalStart = C.normalStart ∧
      L.terminal.normalLength = C.normalLength ∧ L.terminal.phaseGroup = C.phaseGroup := by
  unfold terminal
  rw [L.terminal_exact]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem bridge_footprint (L : BoundaryRetainingLane P C W forward height terminalMin) :
    L.bridge.outgoing.footprint = C.footprint := by
  have he := congrArg PeriodicMovieClip.footprint L.terminal_exact
  by_cases hf : forward = true
  · simpa only [StraightMovieBridge.orientedCollector, hf, if_true, StraightMovieBridge.incoming,
      PeriodicMovieClip.atFace] using he
  · simpa [StraightMovieBridge.orientedCollector, hf, PeriodicMovieClip.atFace] using he

theorem terminal_on_targetFace (L : BoundaryRetainingLane P C W forward height terminalMin) :
    if forward then L.terminal.start = W.lower + (height : ℤ)
    else L.terminal.start + (L.terminal.width : ℤ) = W.upper - (height : ℤ) := by
  unfold terminal
  rw [L.terminal_exact]
  cases forward
  · change W.upper - (height : ℤ) - (L.terminalWidth : ℤ) + (L.terminalWidth : ℤ) = _
    ring
  · rfl

theorem virtual_boundaryFace (L : BoundaryRetainingLane P C W forward height terminalMin) :
    if forward then L.bridge.cut = W.lower else L.bridge.arrival = W.upper := by
  by_cases hf : forward = true
  · have h := L.cut_exact
    simp only [hf, if_true] at h ⊢
    exact h.1
  · have h := L.cut_exact
    simp [hf] at h ⊢
    exact h.2

theorem inside_minus_boundary (L : BoundaryRetainingLane P C W forward height terminalMin) :
    L.bridge.cells.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper) \ C.movieCells = L.gapRegion := by
  rw [L.inside_readback]
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_union, gapRegion]
  constructor
  · rintro ⟨h | h, hn⟩
    · exact (hn h).elim
    · exact h
  · intro h
    exact ⟨Or.inr h, fun hc => Finset.disjoint_left.mp L.gap_disjoint hc h⟩

end BoundaryRetainingLane

theorem TwoAxisCondition.exists_uniform_boundaryRetainingLanes {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
        {n : ℕ} (C : Fin n → PeriodicMovieClip M movie) (W : EventInterval)
        (forward : Fin n → Bool) (height : Fin n → ℕ) (terminalMin : ℕ),
      (∀ p, if forward p then (C p).start = W.lower else (C p).start + ((C p).width : ℤ) = W.upper) →
      (∀ p, (C p).width ≤ height p) → (∀ p, (M : ℕ) ∣ height p) →
      (∀ p, height p + (terminalMin + (M : ℕ)) ≤ W.width) →
      (∀ p j, j ≠ (C p).normal → (minimum : ℤ) ≤ (C p).footprint.upper j - (C p).footprint.lower j) →
      Nonempty (∀ p, BoundaryRetainingLane P (C p) W (forward p) (height p) terminalMin) := by
  obtain ⟨minimum, hMin, build⟩ := hP.exists_uniform_boundaryRetainingBridge movie
  refine ⟨minimum, hMin, ?_⟩
  intro M hM n C W forward height terminalMin hFace hFit hPeriod hRoom hWidths
  have hEach (p : Fin n) : Nonempty (BoundaryRetainingLane P (C p) W (forward p) (height p) terminalMin) := by
    obtain ⟨a, t, X, hal, hau, htl, htu, ha, ht, hp, hc, hw, he, hr, hd, hf, hq⟩ :=
      build M hM (C p) W (forward p) (height p) terminalMin
        (hFace p) (hFit p) (hPeriod p) (hRoom p) (hWidths p)
    exact ⟨⟨a, t, X, ⟨hal, hau⟩, ⟨htl, htu⟩, ha, ht, hp, hc, hw, he, hr, hd, hf, hq⟩⟩
  exact ⟨fun p => Classical.choice (hEach p)⟩

namespace BoundaryRetainingLane

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {n : ℕ}
    {C : Fin n → PeriodicMovieClip M movie} {W : EventInterval}
    {forward : Fin n → Bool} {height : Fin n → ℕ} {terminalMin : ℕ}

def familyBoundary (C : Fin n → PeriodicMovieClip M movie) : Finset (Site 4) :=
  Finset.univ.biUnion fun p => (C p).movieCells

def familyGap (L : ∀ p, BoundaryRetainingLane P (C p) W (forward p) (height p) terminalMin) : Finset (Site 4) :=
  Finset.univ.biUnion fun p => (L p).gapRegion

def familyTerminal (L : ∀ p, BoundaryRetainingLane P (C p) W (forward p) (height p) terminalMin) : Finset (Site 4) :=
  Finset.univ.biUnion fun p => (L p).terminal.movieCells

theorem family_inside_readback
    (L : ∀ p, BoundaryRetainingLane P (C p) W (forward p) (height p) terminalMin) :
    (Finset.univ.biUnion fun p => (L p).bridge.cells).filter
        (fun u => W.lower ≤ u movie ∧ u movie < W.upper) = familyBoundary C ∪ familyGap L := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    familyBoundary, familyGap, Finset.mem_union]
  constructor
  · rintro ⟨⟨p, hp⟩, hl, hu⟩
    have he : u ∈ (L p).bridge.cells.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper) :=
      Finset.mem_filter.mpr ⟨hp, hl, hu⟩
    rw [(L p).inside_readback] at he
    rcases Finset.mem_union.mp he with h | h
    · exact Or.inl ⟨p, h⟩
    · exact Or.inr ⟨p, h⟩
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
    · have he : u ∈ (L p).bridge.cells.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper) := by
        rw [(L p).inside_readback]
        exact Finset.mem_union_left _ hp
      obtain ⟨hb, hl, hu⟩ := Finset.mem_filter.mp he
      exact ⟨⟨p, hb⟩, hl, hu⟩
    · have he : u ∈ (L p).bridge.cells.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper) := by
        rw [(L p).inside_readback]
        exact Finset.mem_union_right _ hp
      obtain ⟨hb, hl, hu⟩ := Finset.mem_filter.mp he
      exact ⟨⟨p, hb⟩, hl, hu⟩

theorem family_boundary_disjoint_gap
    (L : ∀ p, BoundaryRetainingLane P (C p) W (forward p) (height p) terminalMin)
    (hApart : Pairwise fun p q => Disjoint (C p).footprint.finsetCells (C q).footprint.finsetCells) :
    Disjoint (familyBoundary C) (familyGap L) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨q, _, hv⟩ := Finset.mem_biUnion.mp hv
  by_cases he : p = q
  · subst q
    exact Finset.disjoint_left.mp (L p).gap_disjoint hu hv
  · exact Finset.disjoint_left.mp (hApart he) ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2
      ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2

theorem family_positive_gap
    (L : ∀ p, BoundaryRetainingLane P (C p) W (forward p) (height p) terminalMin)
    (hApart : Pairwise fun p q => Disjoint (C p).footprint.finsetCells (C q).footprint.finsetCells) :
    FiniteRegionTiling P (familyGap L) := by
  apply FiniteRegionTiling.biUnion
  · intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hApart hpq) ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2
      ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2
  · exact fun p _ => (L p).gap_positive

theorem family_inside_minus_boundary
    (L : ∀ p, BoundaryRetainingLane P (C p) W (forward p) (height p) terminalMin)
    (hApart : Pairwise fun p q => Disjoint (C p).footprint.finsetCells (C q).footprint.finsetCells) :
    (Finset.univ.biUnion fun p => (L p).bridge.cells).filter
        (fun u => W.lower ≤ u movie ∧ u movie < W.upper) \ familyBoundary C = familyGap L := by
  rw [family_inside_readback L]
  have hd := family_boundary_disjoint_gap L hApart
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hn⟩
    · exact (hn h).elim
    · exact h
  · intro h
    exact ⟨Or.inr h, fun hc => Finset.disjoint_left.mp hd hc h⟩

theorem family_terminal_charge
    (L : ∀ p, BoundaryRetainingLane P (C p) W (forward p) (height p) terminalMin)
    (hApart : Pairwise fun p q => Disjoint (C p).footprint.finsetCells (C q).footprint.finsetCells) :
    finiteRegionCharge P (familyTerminal L) = finiteRegionCharge P (familyBoundary C) := by
  have hDis (A : Fin n → PeriodicMovieClip M movie)
      (hF : ∀ p, (A p).footprint = (C p).footprint) :
      ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (fun p => (A p).movieCells) := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hp := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2
    have hq := ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2
    rw [hF p] at hp
    rw [hF q] at hq
    exact Finset.disjoint_left.mp (hApart hpq) hp hq
  have hSum (A : Fin n → PeriodicMovieClip M movie)
      (hF : ∀ p, (A p).footprint = (C p).footprint) :
      finiteRegionCharge P (Finset.univ.biUnion fun p => (A p).movieCells) =
        ∑ p : Fin n, finiteRegionCharge P (A p).movieCells := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion (hDis A hF)
  rw [familyTerminal, familyBoundary, hSum (fun p => (L p).terminal)
    (fun p => (L p).terminal_normalSupport.1), hSum C (fun _ => rfl)]
  exact Finset.sum_congr rfl (fun p _ => (L p).terminal_charge)

end BoundaryRetainingLane

end ContinuousRectangleTilings
