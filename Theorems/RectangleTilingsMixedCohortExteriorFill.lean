import Theorems.RectangleTilingsCohortArrayCapGeometry
import Theorems.RectangleTilingsRoutedFragmentFiller

/-!
# Positive filling of the actual mixed projected exterior

The finite exterior chart supplies the cells and their face windows.
The checked routed macro-hole theorem builds the crossing packets and
the positive residual tiling in every cell.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule

theorem exists_cohortRoutingFrames {V : Type} [LinearOrder V] (B : V → HalfOpenLatticeBox 3)
    (g : ℤ) (hFat : ∀ t j, g ≤ (B t).upper j - (B t).lower j)
    (D W : ℕ) (hWide : (2 * D + W : ℕ) ≤ g) :
    ∃ frame : ∀ t s, t < s → FatRectangularFaceAdjacent g (B t) (B s) →
        OrientedFatFaceFrame B D t s,
      ∀ t s hOrder hAdj j, j ≠ (frame t s hOrder hAdj).frame.axis →
        (W : ℤ) ≤ (frame t s hOrder hAdj).frame.box.upper j - (frame t s hOrder hAdj).frame.box.lower j := by
  have hD : (D : ℤ) ≤ g := by
    have hd : (0 : ℤ) ≤ D := Int.natCast_nonneg _
    have hw : (0 : ℤ) ≤ W := Int.natCast_nonneg _
    push_cast at hWide
    omega
  have h (t s : V) (_hOrder : t < s) (hAdj : FatRectangularFaceAdjacent g (B t) (B s)) :
      ∃ f : OrientedFatFaceFrame B D t s, ∀ j ≠ f.frame.axis,
        (W : ℤ) ≤ f.frame.box.upper j - f.frame.box.lower j := by
    obtain ⟨f, hf⟩ := exists_orientedFatFaceFrame_of_contact B D g hAdj
      (fun j => ⟨hD.trans (hFat t j), hD.trans (hFat s j)⟩)
    refine ⟨f, fun j hj => ?_⟩
    have hg := hf j hj
    push_cast at hWide
    omega
  choose frame wide using h
  exact ⟨frame, wide⟩

/-- On an actual mixed F/G shell, the positive projected exterior
tiling now follows from the checked local macro-hole filler and the
literal connected chart. Its cells need only be fat at the resulting
threshold and have zero total projected charge. -/
theorem TwoAxisCondition.exists_positive_actualMixedCohortExterior {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ aMin : ℕ, 0 < aMin ∧
      ∀ a : ℕ, aMin ≤ a → Nat.ModEq (M : ℕ) a 1 → ∀ N : ℕ,
      ∃ G : ℕ, 0 < G ∧ ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
        {g : ℤ} {L : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch L}
        (X : ProtectedCohortExterior L branch),
        Fintype.card X.Slot ≤ N → (G : ℤ) ≤ g →
        ∀ root : V, (∀ v, Relation.ReflTransGen L.roomAdjacent root v) →
        finiteRegionCharge Q X.cells = 0 → FiniteRegionTiling Q X.cells := by
  obtain ⟨D, hD, hRoute⟩ := hQ.exists_routedFatComplex_macroHole_fill_three
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨aMin, ha, hRoute⟩ := hRoute M hM hDM
  refine ⟨aMin, ha, ?_⟩
  intro a hA haM N
  let C := boxChargeCatalogueThree Q M
  have hMacroPos : 0 < 2 * (M : ℕ) := by have h := M.pos; omega
  obtain ⟨K, gap, width, heightMin, hFill⟩ :=
    hRoute a hA haM (2 * (M : ℕ)) N 0 0 C hMacroPos (dvd_mul_left _ _) le_rfl
  let reach := a * (M : ℕ) + gap
  let span := 2 * gap + K * (a * (M : ℕ) + M + gap)
  let G := 2 * reach + span + width + heightMin + 1
  refine ⟨G, by dsimp [G]; omega, ?_⟩
  intro V E I _ _ _ g L branch X hN hG root hConn hZero
  have hg : 0 < g := by
    dsimp [G] at hG
    omega
  letI : LinearOrder X.Slot := LinearOrder.lift' (Fintype.equivFin X.Slot)
    (Fintype.equivFin X.Slot).injective
  let B := X.box
  let old (_ : X.Slot) : Finset Unit := ∅
  let H (t : X.Slot) (_ : Unit) := B t
  have hCells : Pairwise (fun t s : X.Slot => Disjoint (B t).cells (B s).cells) := by
    intro t s hne
    apply Set.disjoint_left.mpr
    intro u ht hs
    exact Finset.disjoint_left.mp (X.box_pairwiseDisjoint hg hne)
      (((B t).mem_finsetCells_iff u).mpr ht) (((B s).mem_finsetCells_iff u).mpr hs)
  have hMin (t : X.Slot) (j : Fin 3) : g ≤ (B t).upper j - (B t).lower j := X.box_width hg t j
  have hDepth (t : X.Slot) : heightMin ≤ depth (B t) := by
    change heightMin ≤ ((B t).upper 0 - (B t).lower 0).toNat
    have hl := hMin t 0
    dsimp [G] at hG
    omega
  have hFrame : ((2 * reach + span : ℕ) : ℤ) ≤ g := by
    dsimp [G] at hG
    omega
  obtain ⟨frame, frameWide⟩ := exists_cohortRoutingFrames B g hMin reach span hFrame
  have hFill := hFill B old H hN hCells
    (fun t j => by have h := hMin t j; dsimp [G] at hG; omega)
    (fun t j => by have h := hMin t j.succ; dsimp [G] at hG; omega) hDepth
    (by simp [old]) (by simp [old]) (by simp [old]) (by simp [old]) (by simp [old]) (by simp [old])
    X.adjacent ⟨none, L.roomShellSlot root (L.roomShellRoot hg root)⟩ X.adjacent_symm (X.connected hg root hConn)
    (fun t => by simpa [old, C] using hQ.latticeBoxCharge_mem_catalogue_three M M.pos hM (B t))
    (by simpa [old, ProtectedCohortExterior.cells, B] using hZero)
    frame (by simpa [span] using frameWide) (by simp [old])
  simpa [old, B, ProtectedCohortExterior.cells] using hFill

end ContinuousRectangleTilings

