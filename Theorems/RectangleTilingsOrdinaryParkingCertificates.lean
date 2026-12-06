import Theorems.RectangleTilingsExactBankOccupancy
import Theorems.RectangleTilingsRealizedMovieRoomBank

/-! Read occupancy from the certified strict prefix only. The bank
certificate also survives a reduction of the processor gap parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
  {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
  {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
  {side gap margin ports : ℕ} {P : Finset (Box 4)}
  {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
  {address : Fin C.count × Fin ports ↪ τ}

def FixedBankCertificate.ofLowerGap {k : Fin C.count} {B : OutsideCellBatch C movie A.finsetCells k}
    {small : ℕ} {h : small ≤ gap}
    (cert : FixedBankCertificate (P := P) (L.withLowerGap small h) address B) :
    FixedBankCertificate (P := P) L address B where
  count_le := cert.count_le
  key_mem := cert.key_mem
  parked_in_bank := cert.parked_in_bank
  parked_shape := cert.parked_shape
  original_inside := cert.original_inside
  original_avoids_bank := cert.original_avoids_bank
  original_pairwise := cert.original_pairwise
  original_positive := cert.original_positive
  parked_positive := cert.parked_positive
  parked_phase := cert.parked_phase
  true_charge := cert.true_charge

variable (D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k) (index : ℕ)
  (cert : ∀ k : Fin C.count, k.val < index → FixedBankCertificate (P := P) L address (D k))

def FixedBankCertificate.prefixKey : {p : Key D // p.1.val < index} ↪ τ where
  toFun p := address (p.val.1, p.val.2.castLE ((cert p.val.1 p.property).count_le))
  inj' := by
    rintro ⟨⟨j, p⟩, hp⟩ ⟨⟨k, q⟩, hq⟩ h
    have e := address.injective h
    have eTime : j = k := congrArg Prod.fst e
    subst k
    have ePort : p = q := Fin.ext (congrArg (fun x : Fin C.count × Fin ports => x.2.val) e)
    subst q
    rfl

theorem FixedBankCertificate.prefixKey_mem (p : {p : Key D // p.1.val < index}) :
    FixedBankCertificate.prefixKey D index cert p ∈ I := (cert p.val.1 p.property).key_mem p.val.2

theorem FixedBankCertificate.prefixKey_nested (p : {p : Key D // p.1.val < index}) :
    (parkedAt D p.val).outgoing.footprint.IsNestedIn
      (L.box (FixedBankCertificate.prefixKey D index cert p, (parkedAt D p.val).outgoing.normal)) :=
  (cert p.val.1 p.property).parked_in_bank p.val.2

theorem FixedBankCertificate.prefixKey_before (k : Fin C.count) (hIndex : index = k.val)
    (p : {p : Key D // p.1.val < index}) (slot : Fin ports) :
    FixedBankCertificate.prefixKey D index cert p ≠ address (k, slot) := by
  intro h
  have e := address.injective h
  exact (ne_of_lt p.property) ((congrArg (fun x : Fin C.count × Fin ports => x.1.val) e).trans hIndex.symm)

theorem FixedBankCertificate.exists_occupied_prefix :
    let slot := ↥(I.product (Finset.univ : Finset (Fin 3)))
    let key := FixedBankCertificate.prefixKey D index cert
    ∃ X : slot → Option (PeriodicMovieClip M movie),
      (∀ s R, X s = some R → ∃ p : {p : Key D // p.1.val < index},
        s.val = (key p, (parkedAt D p.val).outgoing.normal) ∧ R = (parkedAt D p.val).outgoing) ∧
      Finset.univ.biUnion (fun s => PreselectedTransverseLanes.occupiedFootprint (X s)) = priorFootprint D index := by
  intro slot key
  obtain ⟨X, _, hRead, hUnion⟩ := PreselectedTransverseLanes.exists_exact_bankOccupancy key
    (FixedBankCertificate.prefixKey_mem D index cert) (fun p => (parkedAt D p.val).outgoing)
  exact ⟨X, fun s R h => by
    obtain ⟨p, hp, hr⟩ := hRead s R h
    exact ⟨p, congrArg Subtype.val hp, hr⟩, hUnion.trans (priorFootprint_eq_active_keys D index).symm⟩

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch
