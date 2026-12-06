import Theorems.RectangleTilingsLiteralMachineCenter
import Theorems.RectangleTilingsOriginalUnaryCollarReadback

/-! The actual long bridges of earlier sources are stationary columns on
each machine's unary collar. The opposite collar's sources disappear on
that time window. These two readbacks also apply when a face has no keys. -/

set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray StraightMovieBridge
open scoped Classical

private theorem through_bridge_family_on_window {κ : Type} {M : ℕ+} {movie : Fin 4}
    (Q : EventInterval) (base : Finset (Site 3)) (J : Finset κ) (Y : κ → StraightMovieBridge M movie)
    (hFull : ∀ p ∈ J, (Y p).outgoing.start ≤ Q.lower ∧
      Q.upper ≤ (Y p).arrival + (Y p).arrivalWidth ∧
      (Y p).outgoing.footprint.finsetCells ⊆ base) :
    (J.biUnion fun p => (Y p).cells) ∩ extrudedRegion movie Q.lower Q.width base =
      extrudedRegion movie Q.lower Q.width (J.biUnion fun p => (Y p).outgoing.footprint.finsetCells) := by
  ext u
  rw [Finset.mem_inter]
  have hWidth : Q.lower + (Q.width : ℤ) = Q.upper := by rw [Q.width_cast]; ring
  simp only [mem_extrudedRegion, hWidth, Finset.mem_biUnion, mem_cells_iff_interval]
  constructor
  · rintro ⟨⟨p, hp, _, _, hFoot⟩, hLo, hHi, _⟩
    exact ⟨hLo, hHi, p, hp, hFoot⟩
  · rintro ⟨hLo, hHi, p, hp, hFoot⟩
    obtain ⟨hStart, hEnd, hBase⟩ := hFull p hp
    exact ⟨⟨p, hp, hStart.trans hLo, hHi.trans_le hEnd, hFoot⟩, hLo, hHi, hBase hFoot⟩

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
    gap countBound maxWidth expansion a K}
  {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}

/-- Replacing stationary and absent pieces by the actual full channels
does not change the positive collar region. -/
theorem literal_machine_collar_residual {κ : Type}
    (W : ScheduledMovieRealization S)
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center) (forward : Bool)
    (hLen : 0 < H + middle + H) (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (J : Finset κ) (Y : κ → StraightMovieBridge M movie)
    (localStreams absentStreams : Finset (Site 4)) :
    let Q := if forward then T.left else T.right
    let base := (projectedLatticeBox A movie).finsetCells
    let free := base \ X.parts.middleInput.footprintSupport
    let physical := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let parked := J.biUnion fun p => (Y p).outgoing.footprint.finsetCells
    let streams := (J.biUnion fun p => (Y p).cells) ∪ (localStreams ∪ absentStreams)
    (∀ p ∈ J, (Y p).outgoing.start ≤ Q.lower ∧ Q.upper ≤ (Y p).arrival + (Y p).arrivalWidth ∧
      (Y p).outgoing.footprint.finsetCells ⊆ base) →
    (∀ u ∈ absentStreams, u movie < Q.lower ∨ Q.upper ≤ u movie) →
    extrudedRegion movie Q.lower Q.width free \ (W.wrappedPhysical ∪ streams) =
      extrudedRegion movie Q.lower Q.width free \
        (extrudedRegion movie Q.lower Q.width (physical ∪ parked) ∪ localStreams) := by
  intro Q base free physical parked streams hFull hAway
  have hWidth : Q.lower + (Q.width : ℤ) = Q.upper := by rw [Q.width_cast]; ring
  have hStart : S.time.lo ≤ Q.lower := by
    cases forward
    · have hLeft := T.left.ordered
      have hLl := T.left_lower
      have hRl := T.right_lower
      change S.time.lo ≤ T.right.lower
      omega
    · change S.time.lo ≤ T.left.lower
      rw [T.left_lower]
      exact le_add_of_nonneg_right (Int.natCast_nonneg H)
  have hEnd : Q.lower + (Q.width : ℤ) ≤ S.time.lo + ((H + middle + H : ℕ) : ℤ) := by
    rw [hWidth]
    have hRu := T.right_upper
    cases forward
    · change T.right.upper ≤ _
      push_cast at hRu ⊢
      omega
    · have hRight := T.right.ordered
      have hRl := T.right_lower
      change T.left.upper ≤ _
      push_cast at hRu ⊢
      omega
  have hPhysical := (W.stationary_machine_columns hLen hRaw hZero).2 Q.lower Q.width hStart hEnd
  have hParked := through_bridge_family_on_window Q base J Y hFull
  ext u
  by_cases hu : u ∈ extrudedRegion movie Q.lower Q.width free
  · have ht := (mem_extrudedRegion _ _ _ _ u).mp hu
    have hb : u ∈ extrudedRegion movie Q.lower Q.width base :=
      (mem_extrudedRegion _ _ _ _ u).mpr ⟨ht.1, ht.2.1, (Finset.mem_sdiff.mp ht.2.2).1⟩
    have hNot : u ∉ absentStreams := by
      intro h
      obtain h | h := hAway u h
      · exact (not_lt_of_ge ht.1) h
      · exact (not_lt_of_ge h) (hWidth ▸ ht.2.1)
    have hp := Finset.ext_iff.mp hPhysical u
    have hy := Finset.ext_iff.mp hParked u
    change u ∈ W.wrappedPhysical ∩ extrudedRegion movie Q.lower Q.width base ↔
      u ∈ extrudedRegion movie Q.lower Q.width physical at hp
    simp only [Finset.mem_inter, hb, and_true, mem_extrudedRegion, ht.1, ht.2.1, true_and] at hp hy
    simp only [Finset.mem_sdiff, hu, true_and, streams, mem_extrudedRegion,
      ht.1, ht.2.1, Finset.mem_union, hNot, or_false, hp, hy]
    tauto
  · simp [hu]

end ScheduledMovieRealization
end ContinuousRectangleTilings
