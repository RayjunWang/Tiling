import Theorems.RectangleTilingsMachineChannelOwnership
import Theorems.RectangleTilingsFinishRegisteredMachine

/-! The finite key family of the final movie consists of its actual
outside channels and the two real machine channel families. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray StraightMovieBridge
open scoped Classical

theorem registered_machine_channel_pairing
    {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {start : ℤ} {H middle collar center : ℕ}
    (T : MachineRecodingTiming M start H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {α β : Type} (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    {lw rw lb rb minimum : ℕ} { FL FR : Finset (Site 4)}
    (Sₗ : LiteralMoviePorts M movie (start + (H : ℤ)) lw lb true FL)
    (Sᵣ : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) rw rb false FR)
    {parkedL : Fin Sₗ.count → PeriodicMovieClip M movie} {parkedR : Fin Sᵣ.count → PeriodicMovieClip M movie}
    (F : MachineCollectorFace (P := P) (minWidth := minimum) Sₗ C parkedL)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) Sᵣ C parkedR)
    (room : Finset (Site 3))
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ start)
    (hLate : ∀ p ∈ E, start + ((H + middle + H : ℕ) : ℤ) ≤ (XR p).outgoing.start)
    (hOldL : ∀ u ∈ FL, movie.removeNth u ∈ room) (hOldR : ∀ u ∈ FR, movie.removeNth u ∈ room)
    (hRoomL : ∀ p ∈ J, Disjoint (YL p).outgoing.footprint.finsetCells room)
    (hRoomR : ∀ p ∈ E, Disjoint (YR p).outgoing.footprint.finsetCells room)
    (hParkBetween : ∀ p ∈ J, ∀ q ∈ E,
      Disjoint (YL p).outgoing.footprint.finsetCells (YR q).outgoing.footprint.finsetCells)
    (hParkMachine : ∀ p ∈ J.disjSum E, ∀ q,
      Disjoint (continuingLaneClip YL YR p).footprint.finsetCells
        (continuingLaneClip F.bridge D.bridge q).footprint.finsetCells)
    (hOutsideL : (J : Set α).PairwiseDisjoint (fun p => (XL p).cells ∪ (YL p).cells))
    (hOutsideR : (E : Set β).PairwiseDisjoint (fun p => (XR p).cells ∪ (YR p).cells))
    (hMachine : Pairwise fun p q => Disjoint
      (Sum.elim (fun i => (F.original i).cells ∪ (F.bridge i).cells) (fun i => (D.original i).cells ∪ (D.bridge i).cells) p)
      (Sum.elim (fun i => (F.original i).cells ∪ (F.bridge i).cells) (fun i => (D.original i).cells ∪ (D.bridge i).cells) q))
    (hMachineTime : ∀ p,
      (Sum.elim (fun i => (F.original i).cells ∪ (F.bridge i).cells) (fun i => (D.original i).cells ∪ (D.bridge i).cells) p) ⊆
        extrudedRegion movie start (H + middle + H) (projectedLatticeBox A movie).finsetCells) :
    let channelL := Sum.elim (fun p => (XL p).cells ∪ (YL p).cells) (fun p => (F.original p).cells ∪ (F.bridge p).cells)
    let channelR := Sum.elim (fun p => (XR p).cells ∪ (YR p).cells) (fun p => (D.original p).cells ∪ (D.bridge p).cells)
    let keys := (J.disjSum (Finset.univ : Finset (Fin Sₗ.count))).disjSum (E.disjSum (Finset.univ : Finset (Fin Sᵣ.count)))
    (keys : Set ((α ⊕ Fin Sₗ.count) ⊕ (β ⊕ Fin Sᵣ.count))).PairwiseDisjoint (Sum.elim channelL channelR) := by
  intro channelL channelR keys
  let outsideL (p : α) := (XL p).cells ∪ (YL p).cells
  let outsideR (p : β) := (XR p).cells ∪ (YR p).cells
  let outside := Sum.elim outsideL outsideR
  let original := Sum.elim F.original D.original
  let parked := Sum.elim F.bridge D.bridge
  let machine (p : Fin Sₗ.count ⊕ Fin Sᵣ.count) := (original p).cells ∪ (parked p).cells
  let finish := start + ((H + middle + H : ℕ) : ℤ)
  have hMachineEq (p : Fin Sₗ.count ⊕ Fin Sᵣ.count) : machine p =
      Sum.elim (fun i => (F.original i).cells ∪ (F.bridge i).cells)
        (fun i => (D.original i).cells ∪ (D.bridge i).cells) p := by cases p <;> rfl
  have hMachineTime' (p : Fin Sₗ.count ⊕ Fin Sᵣ.count) :
      machine p ⊆ extrudedRegion movie start (H + middle + H) (projectedLatticeBox A movie).finsetCells :=
    (hMachineEq p).symm ▸ hMachineTime p
  have hStart : start ≤ T.left.upper := by
    have ht := T.left.ordered
    rw [T.left_lower] at ht
    exact (le_add_of_nonneg_right (Int.natCast_nonneg H)).trans ht
  have hFinish : T.right.lower ≤ finish := by
    have h := T.right_upper
    have hh : T.right.upper ≤ finish := by rw [h]; dsimp only [finish]; push_cast; omega
    exact T.right.ordered.trans hh
  have hParkRightAfter (p : β) (hp : p ∈ E) : start ≤ (YR p).outgoing.start :=
    hStart.trans (backward_bridge_bounds C hCount YR p (hRight p hp).1 (hRight p hp).2).1
  have hParkLeftBefore (p : α) (hp : p ∈ J) : (YL p).arrival + ((YL p).arrivalWidth : ℤ) ≤ finish :=
    (forward_bridge_bounds C hCount YL p (hLeft p hp).1 (hLeft p hp).2).2.trans hFinish
  have hOutsideCross (p : α) (hp : p ∈ J) (q : β) (hq : q ∈ E) : Disjoint (outsideL p) (outsideR q) := by
    change Disjoint ((XL p).cells ∪ (YL p).cells) ((XR q).cells ∪ (YR q).cells)
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ?_, (YL p).disjoint_of_lane_disjoint (YR q) (hParkBetween p hp q hq)⟩
    · apply Finset.disjoint_left.mpr
      intro u hu hv
      have hx := (((XL p).mem_cells_iff_interval u).mp hu).2.1.trans_le (hEarly p hp)
      have hy := (hLate q hq).trans (((XR q).mem_cells_iff_interval u).mp hv).1
      dsimp [finish] at hy
      omega
    · apply Finset.disjoint_left.mpr
      intro u hu hv
      exact (not_lt_of_ge ((hParkRightAfter q hq).trans (((YR q).mem_cells_iff_interval u).mp hv).1))
        ((((XL p).mem_cells_iff_interval u).mp hu).2.1.trans_le (hEarly p hp))
    · apply Finset.disjoint_left.mpr
      intro u hu hv
      exact (not_lt_of_ge ((hLate q hq).trans (((XR q).mem_cells_iff_interval u).mp hv).1))
        ((((YL p).mem_cells_iff_interval u).mp hu).2.1.trans_le (hParkLeftBefore p hp))
  have hSourceRoom (p : Fin Sₗ.count ⊕ Fin Sᵣ.count) : (original p).outgoing.footprint.finsetCells ⊆ room := by
    cases p with
    | inl p => exact F.original_footprint_subset room hOldL p
    | inr p => exact D.original_footprint_subset room hOldR p
  have hOutsideMachine (p : α ⊕ β) (hp : p ∈ J.disjSum E) (q : Fin Sₗ.count ⊕ Fin Sᵣ.count) :
      Disjoint (outside p) (machine q) := by
    have hPark (Z : StraightMovieBridge M movie) (hZ : Disjoint Z.outgoing.footprint.finsetCells room)
        (hPark : Disjoint Z.outgoing.footprint.finsetCells (parked q).outgoing.footprint.finsetCells) :
        Disjoint Z.cells (machine q) :=
      Finset.disjoint_union_right.mpr ⟨Z.disjoint_of_lane_disjoint (original q) (hZ.mono_right (hSourceRoom q)),
        Z.disjoint_of_lane_disjoint (parked q) hPark⟩
    cases p with
    | inl p =>
      have hP := Finset.inl_mem_disjSum.mp hp
      change Disjoint ((XL p).cells ∪ (YL p).cells) (machine q)
      apply Finset.disjoint_union_left.mpr
      refine ⟨Finset.disjoint_left.mpr ?_, hPark (YL p) (hRoomL p hP) ?_⟩
      · intro u hu hx
        have ht := (mem_extrudedRegion _ _ _ _ u).mp (hMachineTime' q hx)
        exact (not_lt_of_ge ht.1) ((((XL p).mem_cells_iff_interval u).mp hu).2.1.trans_le (hEarly p hP))
      · rcases q with q | q
        · exact hParkMachine (.inl p) hp (.inl q)
        · exact hParkMachine (.inl p) hp (.inr q)
    | inr p =>
      have hP := Finset.inr_mem_disjSum.mp hp
      change Disjoint ((XR p).cells ∪ (YR p).cells) (machine q)
      apply Finset.disjoint_union_left.mpr
      refine ⟨Finset.disjoint_left.mpr ?_, hPark (YR p) (hRoomR p hP) ?_⟩
      · intro u hu hx
        have ht := (mem_extrudedRegion _ _ _ _ u).mp (hMachineTime' q hx)
        exact (not_lt_of_ge ((hLate p hP).trans (((XR p).mem_cells_iff_interval u).mp hu).1)) ht.2.1
      · rcases q with q | q
        · exact hParkMachine (.inr p) hp (.inl q)
        · exact hParkMachine (.inr p) hp (.inr q)
  let arranged := Sum.elim outside machine
  have hPair : ((J.disjSum E).disjSum ((Finset.univ : Finset (Fin Sₗ.count)).disjSum (Finset.univ : Finset (Fin Sᵣ.count))) :
      Set ((α ⊕ β) ⊕ (Fin Sₗ.count ⊕ Fin Sᵣ.count))).PairwiseDisjoint arranged := by
    rintro (p | p) hp (q | q) hq hn
    · have hp' := Finset.inl_mem_disjSum.mp hp
      have hq' := Finset.inl_mem_disjSum.mp hq
      cases p <;> cases q
      · exact hOutsideL (Finset.inl_mem_disjSum.mp hp') (Finset.inl_mem_disjSum.mp hq')
          (fun h => hn (congrArg (Sum.inl ∘ Sum.inl) h))
      · exact hOutsideCross _ (Finset.inl_mem_disjSum.mp hp') _ (Finset.inr_mem_disjSum.mp hq')
      · exact (hOutsideCross _ (Finset.inl_mem_disjSum.mp hq') _ (Finset.inr_mem_disjSum.mp hp')).symm
      · exact hOutsideR (Finset.inr_mem_disjSum.mp hp') (Finset.inr_mem_disjSum.mp hq')
          (fun h => hn (congrArg (Sum.inl ∘ Sum.inr) h))
    · exact hOutsideMachine p (Finset.inl_mem_disjSum.mp hp) q
    · exact (hOutsideMachine q (Finset.inl_mem_disjSum.mp hq) p).symm
    · change Disjoint (machine p) (machine q)
      rw [hMachineEq, hMachineEq]
      exact hMachine (fun h => hn (congrArg Sum.inr h))
  have hOrder (p : (α ⊕ Fin Sₗ.count) ⊕ (β ⊕ Fin Sᵣ.count)) :
      Sum.elim channelL channelR p = arranged (collectorMachineShuffle p) := by
    rcases p with ((p | p) | (p | p)) <;> rfl
  intro p hp q hq hn
  change Disjoint (Sum.elim channelL channelR p) (Sum.elim channelL channelR q)
  rw [hOrder, hOrder]
  exact hPair (collectorMachineShuffle_mem J E Finset.univ Finset.univ p hp)
    (collectorMachineShuffle_mem J E Finset.univ Finset.univ q hq) (collectorMachineShuffle_injective.ne hn)

theorem registered_machine_channel_owners
    {ι α β μ ν : Type} [DecidableEq ι] [Fintype μ] [Fintype ν]
    {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    (J : Finset α) (E : Finset β) (outsideL : α → Finset (Site 4)) (outsideR : β → Finset (Site 4))
    (machineL : μ → Finset (Site 4)) (machineR : ν → Finset (Site 4))
    (hLeft : ∀ p ∈ J, outsideL p ⊆ A.finsetCells ∧ FiniteRegionTiling P (outsideL p))
    (hRight : ∀ p ∈ E, outsideR p ⊆ A.finsetCells ∧ FiniteRegionTiling P (outsideR p))
    (hMachine : ∀ p : μ ⊕ ν,
      (Sum.elim machineL machineR p) ⊆ A.finsetCells ∧
      Disjoint (Sum.elim machineL machineR p) W.wrappedPhysical ∧ FiniteRegionTiling P (Sum.elim machineL machineR p))
    (hOwner : (J.biUnion outsideL ∪ E.biUnion outsideR) ∩ W.wrappedPhysical = W.runChannels) :
    let keys := (J.disjSum (Finset.univ : Finset μ)).disjSum (E.disjSum (Finset.univ : Finset ν))
    let channel := Sum.elim (Sum.elim outsideL machineL) (Sum.elim outsideR machineR)
    let owned := fun p => channel p ∩ W.wrappedPhysical
    (∀ p ∈ keys, channel p ⊆ A.finsetCells ∧ FiniteRegionTiling P (channel p)) ∧ keys.biUnion owned = W.runChannels := by
  intro keys channel owned
  constructor
  · rintro ((p | p) | (p | p)) hp
    · exact hLeft p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp))
    · exact ⟨(hMachine (.inl p)).1, (hMachine (.inl p)).2.2⟩
    · exact hRight p (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hp))
    · exact ⟨(hMachine (.inr p)).1, (hMachine (.inr p)).2.2⟩
  · rw [← hOwner]
    ext u
    simp only [owned, Finset.mem_biUnion, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨((p | p) | (p | p)), hp, hCell, hW⟩
      · exact ⟨Or.inl ⟨p, Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp), hCell⟩, hW⟩
      · exact (Finset.disjoint_left.mp (hMachine (.inl p)).2.1 hCell hW).elim
      · exact ⟨Or.inr ⟨p, Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hp), hCell⟩, hW⟩
      · exact (Finset.disjoint_left.mp (hMachine (.inr p)).2.1 hCell hW).elim
    · rintro ⟨(⟨p, hp, hCell⟩ | ⟨p, hp, hCell⟩), hW⟩
      · exact ⟨.inl (.inl p), Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hp), hCell, hW⟩
      · exact ⟨.inr (.inl p), Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hp), hCell, hW⟩

end ContinuousRectangleTilings.ScheduledMovieRealization
