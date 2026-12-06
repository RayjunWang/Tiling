import Theorems.RectangleTilingsOwnedOrdinaryHistoryStock
import Theorems.RectangleTilingsCausalOutsideParkedGeometry

/-! The literal previously parked inventory consists of cap rods and
strictly earlier ordinary rods in their distinct preselected addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 8800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open OutsideCellBatch
open scoped Classical

structure PriorBankStock {M : ℕ+} {movie : Fin 4} {τ κ : Type} {mesh : ℕ+}
    {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
    {obs : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase A I J obs side gap margin)
    (slack : ℕ) (stock : PeriodicMovieClip M movie → Prop) (physical : Finset (Site 3)) where
  Key : Type
  finiteKey : Fintype Key
  address : Key ↪ τ
  original : Key → PeriodicMovieClip M movie
  parked : Key → PeriodicMovieClip M movie
  source : ∀ p, stock (original p)
  key_mem : ∀ p, address p ∈ I
  nested : ∀ p, (parked p).footprint.IsNestedIn (L.box (address p, (parked p).normal))
  inset : ∀ p, (parked p).BankInset (L.box (address p, (parked p).normal)) slack
  literalShape : ∀ p, ∃ shift : Site 3, shift (original p).normal = 0 ∧
    (parked p).normal = (original p).normal ∧
    (parked p).footprint = ((original p).translateFootprint shift).footprint
  cover : (@Finset.univ Key finiteKey).biUnion (fun p => (parked p).footprint.finsetCells) = physical

namespace PriorBankStock

variable {M : ℕ+} {movie : Fin 4} {τ κ : Type} {mesh : ℕ+}
  {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {obs : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  {L : PreselectedTransverseLanes mesh phase A I J obs side gap margin}
  {slack : ℕ} {stock : PeriodicMovieClip M movie → Prop}

instance {B : Finset (Site 3)} (X : PriorBankStock L slack stock B) : Fintype X.Key := X.finiteKey

def empty : PriorBankStock L slack stock ∅ where
  Key := Empty
  finiteKey := inferInstance
  address := ⟨Empty.elim, by intro p; exact Empty.elim p⟩
  original := Empty.elim
  parked := Empty.elim
  source := fun p => Empty.elim p
  key_mem := fun p => Empty.elim p
  nested := fun p => Empty.elim p
  inset := fun p => Empty.elim p
  literalShape := fun p => Empty.elim p
  cover := by simp

def append {U V : Finset (Site 3)} (X : PriorBankStock L slack stock U) (Y : PriorBankStock L slack stock V)
    (hKeys : ∀ p q, X.address p ≠ Y.address q) : PriorBankStock L slack stock (U ∪ V) where
  Key := X.Key ⊕ Y.Key
  finiteKey := inferInstance
  address := {
    toFun := Sum.elim X.address Y.address
    inj' := by
      rintro (p | p) (q | q) h
      · exact congrArg Sum.inl (X.address.injective h)
      · exact (hKeys p q h).elim
      · exact (hKeys q p h.symm).elim
      · exact congrArg Sum.inr (Y.address.injective h) }
  original := Sum.elim X.original Y.original
  parked := Sum.elim X.parked Y.parked
  source := fun | .inl p => X.source p | .inr q => Y.source q
  key_mem := fun | .inl p => X.key_mem p | .inr q => Y.key_mem q
  nested := fun | .inl p => X.nested p | .inr q => Y.nested q
  inset := fun | .inl p => X.inset p | .inr q => Y.inset q
  literalShape := fun | .inl p => X.literalShape p | .inr q => Y.literalShape q
  cover := by
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, h⟩
      cases p with
      | inl p => exact Or.inl (X.cover ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, h⟩)
      | inr q => exact Or.inr (Y.cover ▸ Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, h⟩)
    · intro h
      rcases h with h | h
      · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (X.cover.symm ▸ h)
        exact ⟨.inl p, hp⟩
      · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (Y.cover.symm ▸ h)
        exact ⟨.inr p, hp⟩

def of_ordinaryPrefix {P : Finset (Box 4)} {start finish : ℤ} {C : LiteralMovieChronology start finish M}
    {ports terminal : ℕ} {address : Fin C.count × Fin ports ↪ τ}
    {union : Finset (Site 4)} (D : ∀ j : Fin C.count, OutsideCellBatch C movie A.finsetCells j)
    (index : ℕ) (owner : Fin C.count → Finset (Site 4))
    (history : ∀ j : Fin C.count, j.val < index →
      Nonempty (OwnedBankCell (P := P) L address stock terminal slack union (owner j) (D j))) :
    PriorBankStock L slack stock (priorFootprint D index) := by
  let cert (j : Fin C.count) (h : j.val < index) := (history j h).some
  let bankCert (j : Fin C.count) (h : j.val < index) := (cert j h).bank
  refine ⟨{p : OutsideCellBatch.Key D // p.1.val < index}, inferInstance,
    FixedBankCertificate.prefixKey D index bankCert, fun p => (originalAt D p.val).outgoing,
    fun p => (parkedAt D p.val).outgoing, ?_, ?_, ?_, ?_, ?_, (priorFootprint_eq_active_keys D index).symm⟩
  · intro p
    exact (cert p.val.1 p.property).originalStock p.val.2
  · exact FixedBankCertificate.prefixKey_mem D index bankCert
  · exact FixedBankCertificate.prefixKey_nested D index bankCert
  · intro p
    exact (cert p.val.1 p.property).parkedInset p.val.2
  · intro p
    exact (cert p.val.1 p.property).bank.parked_shape p.val.2

theorem avoids_machine {B : Finset (Site 3)} (X : PriorBankStock L slack stock B)
    (room : HalfOpenLatticeBox 3)
    (hApart : ∀ p : X.Key, (X.parked p).footprint.SeparatedBy room (gap : ℤ)) :
    Disjoint B room.finsetCells := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hr
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (X.cover.symm ▸ hx)
  exact Finset.disjoint_left.mp ((hApart p).disjoint_finsetCells (Int.natCast_nonneg gap)) hp hr

theorem subset_base {B : Finset (Site 3)} (X : PriorBankStock L slack stock B) : B ⊆ A.finsetCells := by
  intro x hx
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (X.cover.symm ▸ hx)
  exact (L.nested (X.address p, (X.parked p).normal) (X.key_mem p)).finsetCells_subset ((X.nested p).finsetCells_subset hp)

end PriorBankStock
end ContinuousRectangleTilings.ProjectedArray
