import Theorems.RectangleTilingsFixedParkingBankAtlas
import Theorems.RectangleTilingsCausalOutsideBankCertificate

/-! Read the actual rods by their fixed bank addresses. A later event
uses precisely the preceding addresses, plus any already attached cap. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000
noncomputable section

namespace ContinuousRectangleTilings.PreselectedTransverseLanes

open scoped Classical

theorem exists_exact_bankOccupancy {ν τ : Type} [Fintype ν] {M : ℕ+} {movie : Fin 4}
    {I : Finset τ} (key : ν ↪ τ) (hKey : ∀ p, key p ∈ I) (lane : ν → PeriodicMovieClip M movie) :
    let slot := ↥(I.product (Finset.univ : Finset (Fin 3)))
    let address (p : ν) : slot := ⟨(key p, (lane p).normal), Finset.mem_product.mpr ⟨hKey p, Finset.mem_univ _⟩⟩
    ∃ X : slot → Option (PeriodicMovieClip M movie),
      (∀ p, X (address p) = some (lane p)) ∧
      (∀ s R, X s = some R → ∃ p, s = address p ∧ R = lane p) ∧
      Finset.univ.biUnion (fun s => occupiedFootprint (X s)) =
        Finset.univ.biUnion (fun p => (lane p).footprint.finsetCells) := by
  intro slot address
  have hAddr : Function.Injective address := by
    intro p q he
    exact key.injective (congrArg (fun s : slot => s.val.1) he)
  let owner (s : slot) := ∃ p, address p = s
  let X (s : slot) : Option (PeriodicMovieClip M movie) :=
    if h : owner s then some (lane h.choose) else none
  have hRead (p : ν) : X (address p) = some (lane p) := by
    have h : owner (address p) := ⟨p, rfl⟩
    change (if h : owner (address p) then some (lane h.choose) else none) = some (lane p)
    rw [dif_pos h, hAddr h.choose_spec]
  have hOwn (s : slot) (R : PeriodicMovieClip M movie) (h : X s = some R) :
      ∃ p, s = address p ∧ R = lane p := by
    change (if he : owner s then some (lane he.choose) else none) = some R at h
    by_cases he : owner s
    · rw [dif_pos he] at h
      exact ⟨he.choose, he.choose_spec.symm, (Option.some.inj h).symm⟩
    · simp only [dif_neg he, reduceCtorEq] at h
  refine ⟨X, hRead, hOwn, ?_⟩
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs⟩
    cases he : X s with
    | none => simp only [he, occupiedFootprint, Option.elim_none, Finset.notMem_empty] at hs
    | some R =>
        obtain ⟨p, _, rfl⟩ := hOwn s R he
        exact ⟨p, by simpa only [he, occupiedFootprint, Option.elim_some] using hs⟩
  · rintro ⟨p, hp⟩
    exact ⟨address p, by simpa only [hRead, occupiedFootprint, Option.elim_some] using hp⟩

end ContinuousRectangleTilings.PreselectedTransverseLanes

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)

theorem priorFootprint_eq_active_keys (k : ℕ) :
    priorFootprint D k = Finset.univ.biUnion (fun p : {p : Key D // p.1.val < k} =>
      (parkedAt D p.val).outgoing.footprint.finsetCells) := by
  ext x
  simp only [priorFootprint_keys, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, hx⟩
    exact ⟨⟨p, hp⟩, hx⟩
  · rintro ⟨p, hx⟩
    exact ⟨p.val, p.property, hx⟩

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch
