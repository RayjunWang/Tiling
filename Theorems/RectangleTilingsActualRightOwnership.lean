import Theorems.RectangleTilingsCausalOrdinaryOwnership
import Theorems.RectangleTilingsOrdinaryBankPhysicalAvoidance

/-! Retiming within the fixed bank preserves the physical ownership of
the upper prefix and the ordinary backward cells. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch
open scoped Classical

theorem wholeRetimedRight_ownership
    {ι α τ : Type} [DecidableEq ι] [Fintype α] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {phase : Site 3} {keys : Finset τ} {room : HalfOpenLatticeBox 3} {side bankGap margin : ℕ}
    (bank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (bankObstacleKeys I) (W.bankObstacle room) side bankGap margin)
    {start finish : ℤ} (T : LiteralMovieChronology start finish M)
    (D : ∀ k : Fin T.count, OutsideCellBatch T movie (projectedLatticeBox A movie).finsetCells k)
    {ports : ℕ} {address : Fin T.count × Fin ports ↪ τ}
    (cert : ∀ k, FixedBankCertificate (P := P) bank address (D k))
    (capX capY : α → StraightMovieBridge M movie) (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (capRuns : Finset (Site 4)) (tailOwner : Fin T.count → Finset (Site 4))
    (hCap : (Finset.univ.biUnion fun p => ((capX p).reflect 0).cells ∪ ((capY p).reflect 0).cells) ∩ W.wrappedPhysical = capRuns)
    (hTail : ∀ k, (D k).channelCells ∩ reflectRegion movie 0 W.wrappedPhysical = reflectRegion movie 0 (tailOwner k)) :
    let XR := Sum.elim (fun p => (capX p).reflect 0) (fun p => (originalAt D p).reflect 0)
    let YR := Sum.elim (fun p => (capY p).reflect 0) (fun p => (Y p).reflect 0)
    (Finset.univ.biUnion fun p => (XR p).cells ∪ (YR p).cells) ∩ W.wrappedPhysical = capRuns ∪ Finset.univ.biUnion tailOwner := by
  intro XR YR
  have hOwner := whole_channels_reflected_ownership D W.wrappedPhysical tailOwner hTail
  have hOld (p : Key D) : Disjoint (((parkedAt D p).reflect 0).cells) W.wrappedPhysical :=
    W.bankBridge_avoids_actualPhysical bank (cert p.1 |>.key_mem p.2) ((parkedAt D p).reflect 0)
      (cert p.1 |>.parked_in_bank p.2) false
  have hNew (p : Key D) : Disjoint (((Y p).reflect 0).cells) W.wrappedPhysical := by
    refine W.bankBridge_avoids_actualPhysical bank (n := (parkedAt D p).outgoing.normal)
      (cert p.1 |>.key_mem p.2) ((Y p).reflect 0) ?_ false
    change (Y p).outgoing.footprint.IsNestedIn (bank.box (FixedBankCertificate.familyKey cert p, (parkedAt D p).outgoing.normal))
    rw [hOut p]
    exact (cert p.1).parked_in_bank p.2
  have hNewRead : (Finset.univ.biUnion fun p => ((originalAt D p).reflect 0).cells ∪ ((Y p).reflect 0).cells) ∩
      W.wrappedPhysical = Finset.univ.biUnion tailOwner := by
    rw [← hOwner]
    ext u
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨p, hx | hy⟩, hp⟩
      · exact ⟨⟨p, Or.inl hx⟩, hp⟩
      · exact (Finset.disjoint_left.mp (hNew p) hy hp).elim
    · rintro ⟨⟨p, hx | hy⟩, hp⟩
      · exact ⟨⟨p, Or.inl hx⟩, hp⟩
      · exact (Finset.disjoint_left.mp (hOld p) hy hp).elim
  have hSplit : (Finset.univ.biUnion fun p => (XR p).cells ∪ (YR p).cells) =
      (Finset.univ.biUnion fun p => ((capX p).reflect 0).cells ∪ ((capY p).reflect 0).cells) ∪
      (Finset.univ.biUnion fun p => ((originalAt D p).reflect 0).cells ∪ ((Y p).reflect 0).cells) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun ⟨p, hp⟩ => p.casesOn (fun q h => Or.inl ⟨q, h⟩) (fun q h => Or.inr ⟨q, h⟩) hp,
      fun h => h.elim (fun ⟨p, hp⟩ => ⟨Sum.inl p, hp⟩) (fun ⟨p, hp⟩ => ⟨Sum.inr p, hp⟩)⟩
  rw [hSplit, Finset.union_inter_distrib_right, hCap, hNewRead]

end ContinuousRectangleTilings.ScheduledMovieRealization
