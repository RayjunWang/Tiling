import Theorems.RectangleTilingsOrdinaryPriorBankStock
import Theorems.RectangleTilingsOrdinaryStationaryAtlasMesh

/-! Realize the occupied slots of the exact prior key family, and read
their physical geometry on the finer ordinary atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 7600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PriorBankStock

open LiteralCohortTags
open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {τ κ : Type} {mesh : ℕ+}
  {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {obs : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  {L : PreselectedTransverseLanes mesh phase A I J obs side gap margin}
  {slack : ℕ} {stock : PeriodicMovieClip M movie → Prop} {physical : Finset (Site 3)}
  (X : PriorBankStock L slack stock physical)

theorem key_card_plus_current {ν : Type} [Fintype ν] (new : ν ↪ τ)
    (hKey : ∀ p, new p ∈ I) (hFresh : ∀ p q, X.address p ≠ new q) :
    Fintype.card X.Key + Fintype.card ν ≤ I.card := by
  let combined : (X.Key ⊕ ν) ↪ ↥I :=
    ⟨fun p => p.elim (fun a => ⟨X.address a, X.key_mem a⟩) (fun a => ⟨new a, hKey a⟩), by
      rintro (p | p) (q | q) h
      · exact congrArg Sum.inl (X.address.injective (congrArg Subtype.val h))
      · exact (hFresh p q (congrArg Subtype.val h)).elim
      · exact (hFresh q p (congrArg Subtype.val h).symm).elim
      · exact congrArg Sum.inr (new.injective (congrArg Subtype.val h))⟩
  simpa only [Fintype.card_sum, Fintype.card_coe] using Fintype.card_le_of_injective combined combined.injective

theorem exists_uniform_ordinaryAtlas_from_prior_three {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {τ κ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
      {obs : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
      (L : PreselectedTransverseLanes mesh phase A I J obs side gap margin)
      (slack : ℕ) (stock : PeriodicMovieClip M movie → Prop) (physical : Finset (Site 3))
      (X : PriorBankStock L slack stock physical)
      (targetMesh fat rodMinimum rawBound rodClearance : ℕ),
    let slots := ↥(I.product (Finset.univ : Finset (Fin 3)))
    let addr (p : X.Key) : slots :=
      ⟨(X.address p, (X.parked p).normal), Finset.mem_product.mpr ⟨X.key_mem p, Finset.mem_univ _⟩⟩
    targetMesh ∣ (mesh : ℕ) → (∀ j, (0 : Site 3) j ≡ phase j [ZMOD (targetMesh : ℤ)]) →
    minimum ≤ side → minimum ≤ slack → fat ≤ margin → 0 < margin → 0 < gap → (M : ℕ) ∣ side →
    (∀ j, (minimum : ℤ) ≤ A.upper j - A.lower j) → minimum ≤ rodMinimum → minimum ≤ rodClearance →
    (∀ p : X.Key, StationaryUnaryRod A (X.original p) rodMinimum rawBound rodClearance) →
    ∃ occupied : slots → Option (PeriodicMovieClip M movie),
      (∀ p : X.Key, occupied (addr p) = some (X.parked p)) ∧
      (∀ s R, occupied s = some R ↔ ∃ p : X.Key, s = addr p ∧ R = X.parked p) ∧
      Finset.univ.biUnion (fun s => PreselectedTransverseLanes.occupiedFootprint (occupied s)) = physical ∧
      ∃ E : OrdinaryStationaryAtlas (deleteAxisPalette P movie) A 0 targetMesh fat (side + 2)
        (fun s => PreselectedTransverseLanes.occupiedFootprint (occupied s)) (fun s : slots => s.val.2),
        E.box = fun p => L.box p.val := by
  obtain ⟨minimum, hm, make⟩ := PreselectedTransverseLanes.exists_positiveFixedParkingBankAtlas_forExactKeys_three hP movie
  refine ⟨minimum, hm, ?_⟩
  intro M hM τ κ mesh phase A I J obs side gap margin L slack stock physical X targetMesh fat rodMinimum rawBound rodClearance
    slots addr hMesh hPhase hSide hSlack hFat hMargin hGap hSideP hWide hMin hClear hStock
  obtain ⟨occupied, hEach, hRead, hUnion, E, hBox⟩ :=
    make M hM L fat slack rodMinimum rawBound rodClearance X.address X.key_mem X.original X.parked
      hSide hSlack hFat hMargin hGap hSideP hWide hMin hClear hStock X.literalShape X.nested X.inset
  refine ⟨occupied, hEach, hRead, hUnion.trans X.cover, E.weakenGrid hMesh le_rfl ?_, hBox⟩
  exact fun j => (hPhase j).symm

end ContinuousRectangleTilings.ProjectedArray.PriorBankStock
