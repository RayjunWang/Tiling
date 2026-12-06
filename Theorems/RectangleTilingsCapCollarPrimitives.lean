import Theorems.RectangleTilingsRawStationaryCapCollar

/-! Indexed cap collar primitives and their exact stationary remainder. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

structure CapCollarPrimitives (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (start : ℤ) (height : ℕ) (radius space : ℤ) (outer inner : HalfOpenLatticeBox 3) where
  count : ℕ
  count_le : count ≤ 6
  box : Fin count → HalfOpenLatticeBox 3
  normal : Fin count → Fin 3
  side : Fin count → Bool
  side_available : ∀ p, (normal p, side p) ∈ StationaryColumnCollar.availableFaces outer inner
  normal_bounds : ∀ p, let w := annularGridInterval outer inner (normal p) (some (side p))
    (box p).lower (normal p) = w.1 ∧ (box p).upper (normal p) = w.2
  baseline : Fin count → Site 3
  normal_pos : ∀ p, (box p).lower (normal p) < (box p).upper (normal p)
  periodic : ∀ p, (M : ℤ) ∣ (box p).upper (normal p) - (box p).lower (normal p)
  baselines : ∀ p j, j ≠ normal p → (box p).lower j + radius ≤ baseline p j ∧
    baseline p j + radius < (box p).upper j ∧ (M : ℤ) ∣ baseline p j - (box p).lower j
  clear : ∀ p (Q : HalfOpenLatticeBox 3),
    (∀ j ≠ normal p, baseline p j ≤ Q.lower j ∧ Q.upper j ≤ baseline p j + radius) →
    Q.SeparatedBy inner space
  disjoint : Pairwise fun p q => Disjoint (box p).finsetCells (box q).finsetCells
  direct : Finset (Site 3)
  directDisjoint : Disjoint (Finset.univ.biUnion fun p => (box p).finsetCells) direct
  cover : (Finset.univ.biUnion fun p => (box p).finsetCells) ∪ direct =
    outer.finsetCells \ inner.finsetCells
  positive : FiniteRegionTiling P (extrudedRegion movie start height direct)
  charge : finiteRegionCharge (ProjectedArray.periodPalette M) (outer.finsetCells \ inner.finsetCells) = 0

theorem TwoAxisCondition.exists_capCollarPrimitives_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (radius : ℤ) (hR : 0 ≤ radius) :
    ∃ cutoff : ℕ, ∀ (outer inner : HalfOpenLatticeBox 3) (W space : ℤ)
      (movie : Fin 4) (start : ℤ) (height : ℕ),
      inner.IsNestedIn outer →
      (∀ j, (cutoff : ℤ) ≤ inner.upper j - inner.lower j) →
      (∀ j, 2 * radius + (M : ℤ) < inner.upper j - inner.lower j) →
      (∀ j b, let a := annularGridInterval outer inner j (some b)
        a.2 - a.1 = 0 ∨ a.2 - a.1 = W) →
      (∀ j, ∃ b : Bool, (j, b) ∈ StationaryColumnCollar.availableFaces outer inner) →
      0 ≤ space → space + 2 * radius + (M : ℤ) < W → (cutoff : ℤ) ≤ W →
      (M : ℤ) ∣ W → cutoff ≤ height →
      Nonempty (CapCollarPrimitives P M movie start height radius space outer inner) := by
  classical
  obtain ⟨cutoff, build⟩ := StationaryColumnCollar.exists_rawStationaryCapCollar_four hP M hM radius hR
  refine ⟨cutoff, ?_⟩
  intro outer inner W space movie start height hNested hCut hInner hGap hAvail hSpace hW hWC hPeriod hHeight
  obtain ⟨selected, labels, direct, hCount, hRaw, hDis, hDirectDis, hCover, hTile, hZero⟩ :=
    build outer inner W space movie start height hNested hCut hInner hGap hAvail hSpace hW hWC hPeriod hHeight
  let faces := StationaryColumnCollar.availableFaces outer inner
  let index : Fin faces.card ≃ ↥faces := faces.equivFin.symm
  let patch (p : Fin faces.card) := StationaryColumnCollar.facePatch outer inner selected (index p).val
  let portBase := fun p => labels (index p)
  have hEq : (Finset.univ : Finset (Fin faces.card)).biUnion (fun p => (patch p).finsetCells) =
      (Finset.univ : Finset ↥faces).biUnion
        (fun f => (StationaryColumnCollar.facePatch outer inner selected f.val).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, hp⟩ => ⟨index p, hp⟩, fun ⟨f, hf⟩ => ⟨index.symm f, by simpa [patch] using hf⟩⟩
  exact ⟨{
    count := faces.card
    count_le := hCount
    box := patch
    normal := fun p => (index p).val.1
    side := fun p => (index p).val.2
    side_available := fun p => (index p).property
    normal_bounds := fun p => StationaryColumnCollar.facePatch_support outer inner selected (index p).val
    baseline := portBase
    normal_pos := fun p => (hRaw (index p)).1
    periodic := fun p => (hRaw (index p)).2.1
    baselines := fun p => (hRaw (index p)).2.2.1
    clear := fun p => (hRaw (index p)).2.2.2
    disjoint := fun _ _ h => hDis (fun he => h (index.injective he))
    direct := direct
    directDisjoint := hEq.symm ▸ hDirectDis
    cover := hEq.symm ▸ hCover
    positive := hTile
    charge := hZero }⟩

end ContinuousRectangleTilings
