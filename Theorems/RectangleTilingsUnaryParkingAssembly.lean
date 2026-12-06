import Theorems.RectangleTilingsUnaryParkingConnectors

/-! The successive unary slots keep the exact old-or-parked footpoint
of every other channel. Their two positive connector families can then
be inserted as one literal union. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open StraightMovieBridge
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {arrival : ℤ} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth)

def index (p : ↥I) : Fin C.count :=
  ⟨unaryOrder I p.val, hCount.symm ▸ unaryOrder_lt p.property⟩

theorem Xfoot (p : ↥I) : (D.X p).outgoing.footprint = (source p.val).footprint :=
  congrArg PeriodicMovieClip.footprint (D.sourceExact p)

theorem Yfoot (p : ↥I) : (D.Y p).outgoing.footprint = (R.parked p.val).footprint := by
  rw [D.departingExact p]
  rfl

theorem continuing_readback (p : ↥I) :
    continuingCollectorLanes Finset.univ D.X (fun q => (index (C := C) (hCount := hCount) q).val)
      Finset.univ D.Y (fun q => (index (C := C) (hCount := hCount) q).val) (unaryOrder I p.val) =
      (I.erase p.val).biUnion (fun q => (R.state (unaryOrder I) (unaryOrder I p.val) q).footprint.finsetCells) := by
  let k := unaryOrder I p.val
  ext u
  simp only [continuingCollectorLanes, index, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, D.Xfoot, D.Yfoot]
  change (∃ q : ↥I, k < unaryOrder I q.val ∧ u ∈ (source q.val).footprint.finsetCells) ∨
    (∃ q : ↥I, unaryOrder I q.val < k ∧ u ∈ (R.parked q.val).footprint.finsetCells) ↔
      ∃ q, (q ≠ p.val ∧ q ∈ I) ∧ u ∈ (R.state (unaryOrder I) k q).footprint.finsetCells
  constructor
  · rintro (⟨q, hq, hu⟩ | ⟨q, hq, hu⟩)
    · have hne : q.val ≠ p.val := by
        intro he
        rw [he] at hq
        exact (lt_irrefl _ hq).elim
      exact ⟨q.val, ⟨hne, q.property⟩, by simpa only [state, if_neg (not_lt_of_gt hq)] using hu⟩
    · have hne : q.val ≠ p.val := by
        intro he
        rw [he] at hq
        exact (lt_irrefl _ hq).elim
      exact ⟨q.val, ⟨hne, q.property⟩, by simpa only [state, if_pos hq] using hu⟩
  · rintro ⟨q, ⟨hne, hq⟩, h⟩
    rcases lt_trichotomy (unaryOrder I q) k with hlt | he | hgt
    · exact Or.inr ⟨⟨q, hq⟩, hlt, by simpa only [state, if_pos hlt] using h⟩
    · exact (hne ((unaryOrder_eq_iff hq p.property).mp he)).elim
    · exact Or.inl ⟨⟨q, hq⟩, hgt, by simpa only [state, if_neg (not_lt_of_gt hgt)] using h⟩

theorem active_readback (p : ↥I) :
    activeCollectorClips Finset.univ D.X (fun q => (index (C := C) (hCount := hCount) q).val)
      Finset.univ D.Y (fun q => (index (C := C) (hCount := hCount) q).val) (unaryOrder I p.val) =
      (D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells := by
  have pick (q : ↥I) : unaryOrder I p.val = unaryOrder I q.val ↔ q = p := by
    rw [unaryOrder_eq_iff p.property q.property, eq_comm]
    exact ⟨Subtype.ext, congrArg Subtype.val⟩
  ext u
  simp only [activeCollectorClips, index, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, pick, exists_eq_left]

theorem tile_ordered_slots (physical : Finset (Site 3))
    (hStep : ∀ p : ↥I,
      let k := unaryOrder I p.val
      let raw := (I.erase p.val).biUnion (fun q => (R.state (unaryOrder I) k q).footprint.finsetCells)
      FiniteRegionTiling P (extrudedRegion movie (C.cell k).lower (C.cell k).width
        (ambient.finsetCells \ (physical ∪ raw)) \
          ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) :
    FiniteRegionTiling P (extrudedRegion movie start C.height (ambient.finsetCells \ physical) \
      ((Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells))) := by
  have hArrive (p : ↥I) : (D.X p).arrival = (C.cell (index (C := C) (hCount := hCount) p).val).lower :=
    congrArg PeriodicMovieClip.start (D.arrivalExact p)
  have hSizeX (p : ↥I) : (D.X p).arrivalWidth ≤ (C.cell (index (C := C) (hCount := hCount) p).val).width := by
    have he : (D.X p).arrivalWidth = D.before p := congrArg PeriodicMovieClip.width (D.arrivalExact p)
    rw [he]
    exact (Nat.le_add_right _ _).trans (D.slotWidth p)
  have hSizeY (p : ↥I) : (D.Y p).outgoing.width ≤ (C.cell (index (C := C) (hCount := hCount) p).val).width := by
    have he : (D.Y p).outgoing.width = D.after p := congrArg PeriodicMovieClip.width (D.departingExact p)
    rw [he]
    exact (Nat.le_add_left _ _).trans (D.slotWidth p)
  apply tile_twoEndedCollector_residual C ambient.finsetCells physical Finset.univ D.X index Finset.univ D.Y index
    (fun p _ => D.beforeCut p) (fun p _ => hArrive p) (fun p _ => hSizeX p)
    (fun p _ => D.afterCut p) (fun p _ => D.finalCut p) (fun p _ => hSizeY p)
  intro k hk
  obtain ⟨p, ⟨hp, he⟩, _⟩ := unaryOrder_pick (I := I) k (hCount ▸ hk)
  let q : ↥I := ⟨p, hp⟩
  have hq : unaryOrder I q.val = k := he
  rw [← hq, D.continuing_readback q, D.active_readback q]
  exact hStep q

theorem positive_connectors
    (hGap : 0 ≤ (gap : ℤ)) (localGap : ℤ) (hLocal : 0 ≤ localGap)
    (hOld : (I : Set ι).Pairwise fun p q => (source p).footprint.SeparatedBy (source q).footprint localGap) :
    FiniteRegionTiling P ((Finset.univ.biUnion fun p => (D.X p).cells) ∪
      (Finset.univ.biUnion fun p => (D.Y p).cells)) := by
  have oldPair : ((Finset.univ : Finset ↥I) : Set ↥I).PairwiseDisjoint fun p => (D.X p).cells := by
    intro p _ q _ hne
    apply (D.X p).disjoint_of_lane_disjoint (D.X q)
    rw [D.Xfoot p, D.Xfoot q]
    exact (hOld p.property q.property (fun h => hne (Subtype.ext h))).disjoint_finsetCells hLocal
  have newPair : ((Finset.univ : Finset ↥I) : Set ↥I).PairwiseDisjoint fun p => (D.Y p).cells := by
    intro p _ q _ hne
    apply (D.Y p).disjoint_of_lane_disjoint (D.Y q)
    rw [D.Yfoot p, D.Yfoot q]
    exact (R.separated p.property q.property (fun h => hne (Subtype.ext h))).disjoint_finsetCells hGap
  have dis : Disjoint (Finset.univ.biUnion fun p => (D.X p).cells) (Finset.univ.biUnion fun p => (D.Y p).cells) := by
    apply Finset.disjoint_left.mpr
    intro u h₁ h₂
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp h₁
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp h₂
    apply Finset.disjoint_left.mp ((D.Y q).disjoint_of_lane_disjoint (D.X p) ?_) hq hp
    rw [D.Yfoot q, D.Xfoot p]
    exact (R.clears_sources q.val q.property p.val p.property).disjoint_finsetCells hGap
  exact (FiniteRegionTiling.biUnion Finset.univ _ oldPair (fun p _ => D.Xpositive p)).union
    (FiniteRegionTiling.biUnion Finset.univ _ newPair (fun p _ => D.Ypositive p)) dis

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
