import Theorems.RectangleTilingsCausalOutsideChannelGeometry
import Theorems.RectangleTilingsOutsideFamilyClipCharge
import Theorems.RectangleTilingsOutsideCellFromParkingPlan
import Theorems.RectangleTilingsUnaryParkingChargeLedger

/-! A local parking proof records its addresses, geometry and true
charges. The causal chronology preserves those certificates verbatim. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical BigOperators

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
  {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
  {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
  {side gap margin ports : ℕ} {P : Finset (Box 4)}

structure FixedBankCertificate
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    (address : Fin C.count × Fin ports ↪ τ) {k : Fin C.count}
    (B : OutsideCellBatch C movie A.finsetCells k) where
  count_le : B.count ≤ ports
  key_mem : ∀ p : Fin B.count, address (k, p.castLE count_le) ∈ I
  parked_in_bank : ∀ p : Fin B.count, (B.parked p).outgoing.footprint.IsNestedIn
    (L.box (address (k, p.castLE count_le), (B.parked p).outgoing.normal))
  parked_shape : ∀ p : Fin B.count, ∃ shift : Site 3,
    shift (B.original p).outgoing.normal = 0 ∧
      (B.parked p).outgoing.normal = (B.original p).outgoing.normal ∧
      (B.parked p).outgoing.footprint = ((B.original p).outgoing.translateFootprint shift).footprint
  original_inside : ∀ p : Fin B.count, (B.original p).outgoing.footprint.finsetCells ⊆ A.finsetCells
  original_avoids_bank : ∀ p : Fin B.count, ∀ q ∈ I, ∀ n,
    Disjoint (L.box (q, n)).finsetCells (B.original p).outgoing.footprint.finsetCells
  original_pairwise : Pairwise fun p q : Fin B.count =>
    Disjoint (B.original p).outgoing.footprint.finsetCells (B.original q).outgoing.footprint.finsetCells
  original_positive : ∀ p : Fin B.count, FiniteRegionTiling P (B.original p).cells
  parked_positive : ∀ p : Fin B.count, FiniteRegionTiling P (B.parked p).cells
  parked_phase : ∀ p : Fin B.count, (B.parked p).cut ≡ finish [ZMOD (M : ℤ)]
  true_charge : ∀ p : Fin B.count,
    finiteRegionCharge P (B.parked p).outgoing.movieCells = finiteRegionCharge P (B.original p).outgoing.movieCells

def FixedBankCertificate.empty
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count) :
    FixedBankCertificate (P := P) L address (OutsideCellBatch.empty (movie := movie) k) where
  count_le := Nat.zero_le _
  key_mem p := Fin.elim0 p
  parked_in_bank p := Fin.elim0 p
  parked_shape p := Fin.elim0 p
  original_inside p := Fin.elim0 p
  original_avoids_bank p := Fin.elim0 p
  original_pairwise p := Fin.elim0 p
  original_positive p := Fin.elim0 p
  parked_positive p := Fin.elim0 p
  parked_phase p := Fin.elim0 p
  true_charge p := Fin.elim0 p

open FixedRunParking in
def FixedBankCertificate.ofParkingPlan
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count)
    {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie face upper bound forward U) (hPorts : T.count ≤ ports)
    {W : EventInterval} {arrival : ℤ} {minWidth slotNeed : ℕ}
    (Q : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) T A J O W arrival gap margin minWidth slotNeed)
    (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
    (hStart : (C.cell k.val).lower ≤ W.lower) (hEnd : W.upper ≤ (C.cell k.val).upper)
    (hArrival : finish ≤ arrival) (hPhase : W.upper ≡ finish [ZMOD (M : ℤ)])
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hKey : ∀ p : Fin T.count, address (k, p.castLE hPorts) ∈ I)
    (hDest : ∀ p : Fin T.count, (Q.parking.parked p).footprint.IsNestedIn
      (L.box (address (k, p.castLE hPorts), (Q.steps.Y ⟨p, Finset.mem_univ _⟩).outgoing.normal)))
    (hInside : ∀ p, (T.orientedParkingClip p).footprint.finsetCells ⊆ A.finsetCells)
    (hAway : ∀ p q, q ∈ I → ∀ n,
      Disjoint (L.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells)
    (hPair : Pairwise fun p q => Disjoint (T.orientedParkingClip p).footprint.finsetCells
      (T.orientedParkingClip q).footprint.finsetCells) :
    FixedBankCertificate (P := P) L address (Q.toOutsideCellBatch k hSource hStart hEnd hArrival) where
  count_le := hPorts
  key_mem := hKey
  parked_in_bank p := by rw [Q.toOutsideCellBatch_parked]; exact hDest p
  parked_shape p := by
    rw [Q.toOutsideCellBatch_source, Q.toOutsideCellBatch_parked]
    refine ⟨Q.parking.shift p, Q.parking.normal_fixed p (Finset.mem_univ _), ?_, rfl⟩
    change (Q.steps.Y ⟨p, Finset.mem_univ _⟩).outgoing.normal = (T.orientedParkingClip p).normal
    rw [Q.steps.departingExact]
    rfl
  original_inside p := by rw [Q.toOutsideCellBatch_source]; exact hInside p
  original_avoids_bank p q hq n := by rw [Q.toOutsideCellBatch_source]; exact hAway p q hq n
  original_pairwise := by
    intro p q hne
    rw [Q.toOutsideCellBatch_source, Q.toOutsideCellBatch_source]
    exact hPair hne
  original_positive p := (Q.toOutsideCellBatch_positive k hSource hStart hEnd hArrival p).1
  parked_positive p := (Q.toOutsideCellBatch_positive k hSource hStart hEnd hArrival p).2
  parked_phase p := by
    change (Q.steps.Y ⟨p, Finset.mem_univ _⟩).cut ≡ finish [ZMOD (M : ℤ)]
    rw [Q.steps.afterCut]
    have hk : unaryOrder (Finset.univ : Finset (Fin T.count)) p < Q.chronology.count :=
      Q.count.symm ▸ unaryOrder_lt (Finset.mem_univ p)
    rw [Q.chronology.cell_upper hk]
    have hW := Q.chronology.phase Q.chronology.count le_rfl
    rw [Q.chronology.final] at hW
    exact (Q.chronology.phase _ (Nat.succ_le_of_lt hk)).trans (hW.symm.trans hPhase)
  true_charge p := by
    change finiteRegionCharge P (Q.steps.Y ⟨p, Finset.mem_univ _⟩).outgoing.movieCells = _
    rw [Q.toOutsideCellBatch_source]
    exact (Q.steps.exact_parked_charges hP hM ⟨p, Finset.mem_univ _⟩).1

variable {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
  {address : Fin C.count × Fin ports ↪ τ}
  {D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k}
  (certificate : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))

def FixedBankCertificate.familyKey : Key D ↪ τ :=
  (bankSlot D le_rfl (fun k => (certificate k).count_le)).trans address

include certificate in
theorem FixedBankCertificate.full_channel_geometry :
    (∀ p q : Key D, Disjoint (originalAt D p).cells (parkedAt D q).cells) ∧
    Pairwise fun p q : Key D =>
      Disjoint ((originalAt D p).cells ∪ (parkedAt D p).cells)
        ((originalAt D q).cells ∪ (parkedAt D q).cells) := by
  apply channels_disjoint_from_preselectedBank D L (FixedBankCertificate.familyKey certificate)
    (fun p => (certificate p.1).key_mem p.2) (fun p => (certificate p.1).parked_in_bank p.2)
    (fun p => (certificate p.1).original_avoids_bank p.2)
  rintro ⟨k, p⟩ ⟨j, q⟩ hne hEq
  change k = j at hEq
  subst j
  exact (certificate k).original_pairwise (fun h => hne (by cases h; rfl))

include certificate in
theorem FixedBankCertificate.outside_true_charge
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    finiteRegionCharge P ((Finset.univ.biUnion (fun p : Key D => (originalAt D p).cells ∪ (parkedAt D p).cells)) ∩
      extrudedRegion movie start C.height A.finsetCells) =
      ∑ p : Key D, finiteRegionCharge P (originalAt D p).outgoing.movieCells := by
  have hClock : start + (C.height : ℤ) = finish := by have h := C.height_cast; omega
  obtain ⟨hCross, hPair⟩ := FixedBankCertificate.full_channel_geometry certificate
  apply StraightMovieBridge.family_outside_clip_charge hP hM Finset.univ (originalAt D) (parkedAt D)
    (fun p => (originalAt D p).outgoing.movieCells) A.finsetCells start C.height finish hClock
  · intro p _
    exact ⟨((C.cell_bounds p.1.isLt).1.trans ((D p.1).original_start p.2)),
      ((D p.1).original_end p.2).trans (C.cell_bounds p.1.isLt).2⟩
  · intro p _
    exact ⟨((C.cell_bounds p.1.isLt).1.trans ((D p.1).parked_start p.2)),
      ((D p.1).parked_cut p.2).trans (C.cell_bounds p.1.isLt).2,
      (D p.1).parked_end p.2, (certificate p.1).parked_phase p.2⟩
  · exact fun p _ => ⟨(certificate p.1).original_inside p.2, (D p.1).parked_inside p.2⟩
  · exact fun _ _ _ _ hne => hPair hne
  · exact fun p _ => hCross p p
  · exact fun p _ => (certificate p.1).original_positive p.2
  · exact fun p _ => (certificate p.1).true_charge p.2

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch
