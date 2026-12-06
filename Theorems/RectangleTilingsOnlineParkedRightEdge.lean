import Theorems.RectangleTilingsOnlineParkedChainReadback

/-! At the actual final lattice level of a completed birth block, all
source-side bridges have ended and exactly the already born parked
lanes remain.  The keys are the original global source indices.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical

theorem online_parkedChain_rightEdge_readback_until
    {ι : Type} {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    (C : LiteralMovieChronology start finish M) (I : Finset ι) (born : ι → Fin C.count)
    (X Y : ι → StraightMovieBridge M movie) (through : ℤ)
    (hInput : ∀ p ∈ I, (C.cell (born p).val).lower ≤ (X p).outgoing.start ∧
      (X p).arrival + ((X p).arrivalWidth : ℤ) < (C.cell (born p).val).upper)
    (hPark : ∀ p ∈ I, (C.cell (born p).val).lower ≤ (Y p).outgoing.start ∧
      (Y p).outgoing.start < (C.cell (born p).val).upper ∧ through ≤ (Y p).arrival)
    (k : ℕ) (hk : k < C.count) (hThrough : (C.cell k).upper ≤ through) :
    projectedRegionSlice movie ((C.cell k).upper - 1)
      (I.biUnion fun p => (X p).cells ∪ (Y p).cells) =
        (I.filter fun p => (born p).val ≤ k).biUnion fun p => (Y p).outgoing.footprint.finsetCells := by
  let z := (C.cell k).upper - 1
  have hUpper (p : ι) (hp : (born p).val ≤ k) : (C.cell (born p).val).upper ≤ (C.cell k).upper := by
    rw [C.cell_upper (born p).isLt, C.cell_upper hk]
    exact C.cut_mono (Nat.add_le_add_right hp 1) (by omega)
  have hFuture (p : ι) (hp : k < (born p).val) : (C.cell k).upper ≤ (C.cell (born p).val).lower := by
    rw [C.cell_upper hk, C.cell_lower (born p).isLt]
    exact C.cut_mono hp (born p).isLt.le
  ext x
  constructor
  · intro hx
    have hx4 := (mem_projectedRegionSlice movie z _ x).mp hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx4
    rcases Finset.mem_union.mp hx with hx | hx
    · have ht := ((X p).mem_cells_iff_interval _).mp hx
      simp only [Fin.insertNth_apply_same] at ht
      by_cases hb : (born p).val ≤ k
      · have hu := hUpper p hb
        have he := (hInput p hp).2
        dsimp only [z] at ht
        omega
      · have hf := (hFuture p (by omega)).trans (hInput p hp).1
        dsimp only [z] at ht
        omega
    · have ht := ((Y p).mem_cells_iff_interval _).mp hx
      simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth] at ht
      have hb : (born p).val ≤ k := by
        by_contra h
        have hf := (hFuture p (by omega)).trans (hPark p hp).1
        dsimp only [z] at ht
        omega
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hb⟩, ht.2.2⟩
  · intro hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hp, hb⟩ := Finset.mem_filter.mp hp
    apply (mem_projectedRegionSlice movie z _ x).mpr
    apply Finset.mem_biUnion.mpr
    refine ⟨p, hp, Finset.mem_union_right _ (((Y p).mem_cells_iff_interval _).mpr ?_)⟩
    simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    have hlo := (hPark p hp).2.1
    have hu := hUpper p hb
    have hArrival := hThrough.trans (hPark p hp).2.2
    have hWidth := Int.natCast_nonneg (Y p).arrivalWidth
    exact ⟨by dsimp only [z]; omega, by dsimp only [z]; omega, hx⟩

theorem online_parkedChain_rightEdge_readback
    {ι : Type} {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    (C : LiteralMovieChronology start finish M) (I : Finset ι) (born : ι → Fin C.count)
    (X Y : ι → StraightMovieBridge M movie)
    (hInput : ∀ p ∈ I, (C.cell (born p).val).lower ≤ (X p).outgoing.start ∧
      (X p).arrival + ((X p).arrivalWidth : ℤ) < (C.cell (born p).val).upper)
    (hPark : ∀ p ∈ I, (C.cell (born p).val).lower ≤ (Y p).outgoing.start ∧
      (Y p).outgoing.start < (C.cell (born p).val).upper ∧ finish ≤ (Y p).arrival)
    (k : ℕ) (hk : k < C.count) :
    projectedRegionSlice movie ((C.cell k).upper - 1)
      (I.biUnion fun p => (X p).cells ∪ (Y p).cells) =
        (I.filter fun p => (born p).val ≤ k).biUnion fun p => (Y p).outgoing.footprint.finsetCells :=
  online_parkedChain_rightEdge_readback_until C I born X Y finish hInput hPark k hk (C.cell_bounds hk).2

end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth)

/-- These are the actual strict edge bounds required by the global
right-edge ledger; the positive after-width, rather than an assumed
extra gap in the original schedule, supplies them.
-/
theorem strict_final_temporal_bounds (hMin : 0 < minWidth) (p : ↥I) :
    (D.X p).arrival + ((D.X p).arrivalWidth : ℤ) < finish ∧ (D.Y p).outgoing.start < finish := by
  have hk : unaryOrder I p.val < C.count := hCount.symm ▸ unaryOrder_lt p.property
  have hBound := (C.cell_bounds hk).2
  have hWidth := (C.cell (unaryOrder I p.val)).width_cast
  have hAfter : (0 : ℤ) < D.after p := Int.ofNat_lt.mpr (hMin.trans_le (D.widths p).2.2.1)
  have hSum := Int.ofNat_le.mpr (D.slotWidth p)
  push_cast at hSum
  constructor
  · have ht := congrArg PeriodicMovieClip.start (D.arrivalExact p)
    have hw := congrArg PeriodicMovieClip.width (D.arrivalExact p)
    change (D.X p).arrival = (C.cell (unaryOrder I p.val)).lower at ht
    change (D.X p).arrivalWidth = D.before p at hw
    rw [ht, hw]
    omega
  · have ht := congrArg PeriodicMovieClip.start (D.departingExact p)
    change (D.Y p).outgoing.start = (C.cell (unaryOrder I p.val)).lower +
      ((C.cell (unaryOrder I p.val)).width : ℤ) - (D.after p : ℤ) at ht
    rw [ht]
    omega

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
