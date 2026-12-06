import Theorems.RectangleTilingsOrdinaryEventHistoryGeometry
import Theorems.RectangleTilingsCommonAtlasCuts
import Theorems.RectangleTilingsEventRunWallAtlas

/-! Read the exact split of the stationary event history on a common atlas. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray
open scoped Classical

structure WallEventAtlas {σ : Type} (Q : Finset (Box 3)) {B : HalfOpenLatticeBox 3}
    {phase : Site 3} {mesh period fat reach : ℕ} (A : WallPhaseAtlas B phase mesh period fat reach)
    (width : ℕ) (support : σ → Finset (Site 3)) (long : σ → Fin 3) where
  box : σ → HalfOpenLatticeBox 3
  contains : ∀ p, support p ⊆ (box p).finsetCells
  nested : ∀ p, (box p).IsNestedIn B
  positive : ∀ p j, (box p).lower j < (box p).upper j
  nonspanning : ∀ p, ProjectedRodExterior.NonspanningTwo B (box p)
  cuts : ∀ p j, A.Cut j ((box p).lower j) ∧ A.Cut j ((box p).upper j)
  short : ∀ p j, j ≠ long p →
    (paletteHalo (box p) 1).upper j - (paletteHalo (box p) 1).lower j ≤ (width : ℤ)
  separated : Pairwise fun p q => (box p).SeparatedBy (box q) 1
  tiling : ∀ p, FiniteRegionTiling Q ((box p).finsetCells \ support p)

namespace WallEventAtlas

variable {σ τ : Type} {Q : Finset (Box 3)} {B : HalfOpenLatticeBox 3}
  {phase : Site 3} {mesh period fat reach width : ℕ} {A : WallPhaseAtlas B phase mesh period fat reach}
  {xs : σ → Finset (Site 3)} {ys : τ → Finset (Site 3)}
  {xLong : σ → Fin 3} {yLong : τ → Fin 3}

def of_regular (X : OrdinaryStationaryAtlas Q B phase mesh fat width xs xLong) :
    WallEventAtlas Q A width xs xLong where
  box := X.box
  contains := X.contains
  nested := X.nested
  positive := X.positive
  nonspanning := X.nonspanning
  cuts := fun p j => ⟨Or.inl (X.cuts p j).1, Or.inl (X.cuts p j).2⟩
  short := X.short
  separated := X.separated
  tiling := X.tiling

def with_width (X : WallEventAtlas Q A width xs xLong) (newWidth : ℕ) (h : width ≤ newWidth) :
    WallEventAtlas Q A newWidth xs xLong where
  box := X.box
  contains := X.contains
  nested := X.nested
  positive := X.positive
  nonspanning := X.nonspanning
  cuts := X.cuts
  short := fun p j hn => (X.short p j hn).trans (Int.ofNat_le.mpr h)
  separated := X.separated
  tiling := X.tiling

def of_enclosures (raw E : σ → HalfOpenLatticeBox 3) (long : σ → Fin 3)
    (hPos : ∀ p j, (raw p).lower j < (raw p).upper j)
    (hNest : ∀ p, (raw p).IsNestedIn (E p) ∧ (E p).IsNestedIn B ∧
      ProjectedRodExterior.NonspanningTwo B (E p))
    (hCut : ∀ p j, A.Cut j ((E p).lower j) ∧ A.Cut j ((E p).upper j))
    (hShort : ∀ p j, j ≠ long p →
      (paletteHalo (E p) 1).upper j - (paletteHalo (E p) 1).lower j ≤ (width : ℤ))
    (hSep : Pairwise fun p q => (E p).SeparatedBy (E q) 1)
    (hTile : ∀ p, FiniteRegionTiling Q ((E p).finsetCells \ (raw p).finsetCells)) :
    WallEventAtlas Q A width (fun p => (raw p).finsetCells) long where
  box := E
  contains := fun p => (hNest p).1.finsetCells_subset
  nested := fun p => (hNest p).2.1
  positive := fun p j => ((hNest p).1 j).1.trans_lt ((hPos p j).trans_le ((hNest p).1 j).2.2)
  nonspanning := fun p => (hNest p).2.2
  cuts := hCut
  short := hShort
  separated := hSep
  tiling := hTile

theorem stationCuts (X : WallEventAtlas Q A width xs xLong) (hFat : fat ≤ mesh) :
    StationaryAtlasCuts B phase mesh fat X.box :=
  StationaryAtlasCuts.of_wall_phases A hFat X.cuts

def append (X : WallEventAtlas Q A width xs xLong)
    (Y : WallEventAtlas Q A width ys yLong)
    (hCross : ∀ p q, (X.box p).SeparatedBy (Y.box q) 1) :
    WallEventAtlas Q A width (Sum.elim xs ys) (Sum.elim xLong yLong) where
  box := Sum.elim X.box Y.box
  contains := fun | .inl p => X.contains p | .inr p => Y.contains p
  nested := fun | .inl p => X.nested p | .inr p => Y.nested p
  positive := fun | .inl p => X.positive p | .inr p => Y.positive p
  nonspanning := fun | .inl p => X.nonspanning p | .inr p => Y.nonspanning p
  cuts := fun | .inl p => X.cuts p | .inr p => Y.cuts p
  short := fun | .inl p => X.short p | .inr p => Y.short p
  separated := by
    rintro (p | p) (q | q) hn
    · exact X.separated (fun h => hn (congrArg Sum.inl h))
    · exact hCross p q
    · obtain ⟨j, hj⟩ := hCross q p
      exact ⟨j, hj.symm⟩
    · exact Y.separated (fun h => hn (congrArg Sum.inr h))
  tiling := fun | .inl p => X.tiling p | .inr p => Y.tiling p

/-- This uses the literal interiors rather than the temporary boxes.
The parked-start filter can be any subset of the actual ordinary
inventory; all other held and parked cells remain present. -/
theorem event_history_geometry
    {ρ η κ ν : Type} [Fintype ρ] [Fintype η] [Fintype κ]
    (run : ρ → Finset (Site 3)) (held : η → Finset (Site 3)) (lanes : κ → Finset (Site 3))
    (normal : ρ ⊕ (η ⊕ κ) → Fin 3)
    (X : WallEventAtlas Q A width (Sum.elim run (Sum.elim held lanes)) normal)
    (I : Finset ν) (ordinary : ν → HalfOpenLatticeBox 3)
    (hApart : ∀ v ∈ I, ∀ p, (ordinary v).SeparatedBy (X.box p) 1) :
    let runMask := Finset.univ.biUnion run
    let heldMask := Finset.univ.biUnion held
    let laneMask := Finset.univ.biUnion lanes
    Finset.univ.biUnion (Sum.elim run (Sum.elim held lanes)) = runMask ∪ (heldMask ∪ laneMask) ∧
      Disjoint heldMask laneMask ∧
      heldMask ∪ laneMask ⊆ B.finsetCells \ ((I.biUnion fun v => (ordinary v).finsetCells) ∪ runMask) := by
  intro runMask heldMask laneMask
  have hCombined (x : Site 3) (hx : x ∈ heldMask ∪ laneMask) :
      ∃ p : η ⊕ κ, x ∈ (Sum.elim held lanes) p := by
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp h
      exact ⟨.inl p, hx⟩
    · obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp h
      exact ⟨.inr p, hx⟩
  refine ⟨by rw [OrdinaryStationaryAtlas.appendedMask, OrdinaryStationaryAtlas.appendedMask], ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, _, hy⟩ := Finset.mem_biUnion.mp hy
    have hp : x ∈ (X.box (.inr (.inl p))).finsetCells := X.contains (.inr (.inl p)) hx
    have hq : x ∈ (X.box (.inr (.inr q))).finsetCells := X.contains (.inr (.inr q)) hy
    have hne : (Sum.inr (Sum.inl p) : ρ ⊕ (η ⊕ κ)) ≠ .inr (.inr q) := by
      intro h
      cases Sum.inr.inj h
    exact Finset.disjoint_left.mp ((X.separated hne).disjoint_finsetCells (by norm_num)) hp hq
  · intro x hx
    obtain ⟨p, hpx⟩ := hCombined x hx
    have hp : x ∈ (X.box (.inr p)).finsetCells := X.contains (.inr p) hpx
    apply Finset.mem_sdiff.mpr
    refine ⟨(X.nested (.inr p)).finsetCells_subset hp, ?_⟩
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp h
      exact Finset.disjoint_left.mp ((hApart v hv (.inr p)).disjoint_finsetCells (by norm_num)) hxv hp
    · obtain ⟨q, _, hxq⟩ := Finset.mem_biUnion.mp h
      have hq : x ∈ (X.box (.inl q)).finsetCells := X.contains (.inl q) hxq
      have hne : (Sum.inl q : ρ ⊕ (η ⊕ κ)) ≠ Sum.inr p := by simp
      exact Finset.disjoint_left.mp ((X.separated hne).disjoint_finsetCells (by norm_num)) hq hp

end WallEventAtlas
end ContinuousRectangleTilings.LiteralCohortTags
