import Theorems.RectangleTilingsCompleteInwardOrdinaryCell

/-! Keep a cell's true connector history unchanged when weakening the
processor gap or restricting its physical ownership to the wrapped holes. -/
set_option autoImplicit false
set_option maxHeartbeats 6600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.OwnedBankCell

open scoped Classical

variable {M mesh : ℕ+} {movie : Fin 4} {start finish : ℤ} {C : LiteralMovieChronology start finish M}
  {τ κ : Type} {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {O : κ → HalfOpenLatticeBox 3} {side gap margin ports : ℕ} {P : Finset (Box 4)}
  {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
  {address : Fin C.count × Fin ports ↪ τ} {stock : PeriodicMovieClip M movie → Prop} {terminal inset : ℕ}
  {physical owner : Finset (Site 4)} {k : Fin C.count} {batch : OutsideCellBatch C movie A.finsetCells k}

def ofLowerGap {small : ℕ} (hGap : small ≤ gap)
    (X : OwnedBankCell (P := P) (L.withLowerGap small hGap) address stock terminal inset physical owner batch) :
    OwnedBankCell (P := P) L address stock terminal inset physical owner batch where
  bank := X.bank.ofLowerGap
  ownership := X.ownership
  originalStock := X.originalStock
  parkedArrival := X.parkedArrival
  parkedInset := X.parkedInset
  parkedWidth := X.parkedWidth

def restrictPhysical (X : OwnedBankCell (P := P) L address stock terminal inset physical owner batch)
    (original : Finset (Site 4)) (hOriginal : original ⊆ physical) (hOwner : owner ⊆ original) :
    OwnedBankCell (P := P) L address stock terminal inset original owner batch where
  bank := X.bank
  ownership := calc
    batch.channelCells ∩ original = (batch.channelCells ∩ physical) ∩ original := by
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hOriginal]
    _ = owner := by rw [X.ownership, Finset.inter_eq_left.mpr hOwner]
  originalStock := X.originalStock
  parkedArrival := X.parkedArrival
  parkedInset := X.parkedInset
  parkedWidth := X.parkedWidth

theorem exact_earlier_bank_stock (D : ∀ j : Fin C.count, OutsideCellBatch C movie A.finsetCells j)
    (index : ℕ) (belongs : Fin C.count → Finset (Site 4))
    (history : ∀ j : Fin C.count, j.val < index →
      Nonempty (OwnedBankCell (P := P) L address stock terminal inset physical (belongs j) (D j))) :
    ∃ addr : {p : Key D // p.1.val < index} ↪ τ,
      (∀ p, addr p ∈ I ∧ (parkedAt D p.val).outgoing.footprint.IsNestedIn
        (L.box (addr p, (parkedAt D p.val).outgoing.normal)) ∧ stock (originalAt D p.val).outgoing ∧
        (parkedAt D p.val).outgoing.BankInset (L.box (addr p, (parkedAt D p.val).outgoing.normal)) inset) ∧
      (∀ j : Fin C.count, index ≤ j.val → ∀ p (u : Fin ports), addr p ≠ address (j, u)) ∧
      (let slots := ↥(I.product (Finset.univ : Finset (Fin 3)))
        ∃ occupied : slots → Option (PeriodicMovieClip M movie),
          (∀ s R, occupied s = some R ↔ ∃ p : {p : Key D // p.1.val < index},
            s.val = (addr p, (parkedAt D p.val).outgoing.normal) ∧ R = (parkedAt D p.val).outgoing) ∧
          Finset.univ.biUnion (fun s => PreselectedTransverseLanes.occupiedFootprint (occupied s)) = priorFootprint D index) := by
  let cert (j : Fin C.count) (hj : j.val < index) := (history j hj).some.bank
  let addr := FixedBankCertificate.prefixKey D index cert
  refine ⟨addr, fun p => ⟨FixedBankCertificate.prefixKey_mem D index cert p,
    FixedBankCertificate.prefixKey_nested D index cert p, (history p.val.1 p.property).some.originalStock p.val.2,
    (history p.val.1 p.property).some.parkedInset p.val.2⟩, ?_, ?_⟩
  · intro j hj p u he
    exact (not_lt_of_ge hj) (by
      have h : p.val.1.val = j.val := congrArg (fun x : Fin C.count × Fin ports => x.1.val) (address.injective he)
      exact h ▸ p.property)
  obtain ⟨occupied, hFill, hRead, hUnion⟩ := PreselectedTransverseLanes.exists_exact_bankOccupancy addr
    (FixedBankCertificate.prefixKey_mem D index cert) (fun p => (parkedAt D p.val).outgoing)
  exact ⟨occupied, fun s R => by
    constructor
    · intro h
      obtain ⟨p, hp, hR⟩ := hRead s R h
      exact ⟨p, congrArg Subtype.val hp, hR⟩
    · rintro ⟨p, hp, rfl⟩
      have he := hFill p
      have heq : s = ⟨(addr p, (parkedAt D p.val).outgoing.normal), Finset.mem_product.mpr ⟨FixedBankCertificate.prefixKey_mem D index cert p, Finset.mem_univ _⟩⟩ := Subtype.ext hp
      rw [heq]
      exact he,
    hUnion.trans (priorFootprint_eq_active_keys D index).symm⟩

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.OwnedBankCell
