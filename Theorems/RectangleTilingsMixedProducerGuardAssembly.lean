import Theorems.RectangleTilingsCapTopologyRegistryEnvelope
import Theorems.RectangleTilingsNativeForeignClearance

/-! The complete mixed source/registry guard ledger. Native producers,
cap relays, and foreign carriers have distinct literal indices; the
excluded own entry is precisely the true native or final cap host. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes
open scoped Classical

def mixedProducerCarrier {ι κ τ : Type} (foreign : ι → HalfOpenLatticeBox 3)
    (native : κ → HalfOpenLatticeBox 3) (cap : τ → Fin 4 → HalfOpenLatticeBox 3) :
    ι ⊕ (κ ⊕ (τ × Fin 4)) → HalfOpenLatticeBox 3 :=
  Sum.elim foreign (Sum.elim native (fun p => cap p.1 p.2))

def mixedProducerOwn {ι κ τ : Type} : κ ⊕ τ → ι ⊕ (κ ⊕ (τ × Fin 4)) :=
  Sum.elim (fun i => .inr (.inl i)) (fun i => .inr (.inr (i, 3)))

def mixedProducerRegistrySet {ι κ τ : Type} [Fintype κ] [Fintype τ] (J : Finset ι) :
    Finset (ι ⊕ (κ ⊕ (τ × Fin 4))) := J.disjSum Finset.univ

def mixedProducerBoxRegistry {κ τ : Type} (native : κ → HalfOpenLatticeBox 3)
    (cap : τ → Fin 4 → HalfOpenLatticeBox 3) : κ ⊕ τ → Finset (HalfOpenLatticeBox 3) :=
  Sum.elim (fun i => {native i}) (fun i => Finset.univ.image (cap i))

theorem mixedProducerRegistrySet_card {ι κ τ : Type} [Fintype κ] [Fintype τ] (J : Finset ι) :
    (mixedProducerRegistrySet (κ := κ) (τ := τ) J).card = J.card + Fintype.card κ + 4 * Fintype.card τ := by
  simp [mixedProducerRegistrySet, Fintype.card_sum, Fintype.card_prod]
  omega

theorem capNative_lateral_guard_matrix {κ τ : Type}
    (native nativeSeed : κ → HalfOpenLatticeBox 3)
    (capSeed : τ → HalfOpenLatticeBox 3) (capCell : τ → Fin 4 → HalfOpenLatticeBox 3)
    (envelope : τ → HalfOpenLatticeBox 2) (guard : ℤ)
    (hNativeSeed : ∀ i, (RodPrivateColumns.transverse (nativeSeed i)).IsNestedIn (RodPrivateColumns.transverse (native i)))
    (hCapSeed : ∀ i, (RodPrivateColumns.transverse (capSeed i)).IsNestedIn (envelope i))
    (hCapCell : ∀ i v, (RodPrivateColumns.transverse (capCell i v)).IsNestedIn (envelope i))
    (hApart : ∀ i j, (envelope i).SeparatedBy (RodPrivateColumns.transverse (native j)) guard) :
    ∀ i j,
      (nativeSeed i).SeparatedBy (capSeed j) guard ∧
      (∀ v, (nativeSeed i).SeparatedBy (capCell j v) guard) ∧
      (capSeed j).SeparatedBy (native i) guard ∧
      (∀ v, (native i).SeparatedBy (capCell j v) guard) := by
  intro i j
  have hN : (RodPrivateColumns.transverse (native i)).IsNestedIn (RodPrivateColumns.transverse (native i)) := by
    intro k
    have hs := hNativeSeed i k
    exact ⟨le_rfl, hs.1.trans (hs.2.1.trans hs.2.2), le_rfl⟩
  exact ⟨separatedBy_of_transverse_envelopes _ _ _ _ guard (hNativeSeed i) (hCapSeed j) (hApart j i).symm,
    fun v => separatedBy_of_transverse_envelopes _ _ _ _ guard (hNativeSeed i) (hCapCell j v) (hApart j i).symm,
    separatedBy_of_transverse_envelopes _ _ _ _ guard (hCapSeed j) hN (hApart j i),
    fun v => separatedBy_of_transverse_envelopes _ _ _ _ guard hN (hCapCell j v) (hApart j i).symm⟩

theorem mixedProducer_complete_guards {ι κ τ : Type} [Fintype κ] [Fintype τ]
    (J : Finset ι) (foreign : ι → HalfOpenLatticeBox 3)
    (native nativeSeed : κ → HalfOpenLatticeBox 3)
    (capSeed : τ → HalfOpenLatticeBox 3) (capCell : τ → Fin 4 → HalfOpenLatticeBox 3) (guard : ℤ)
    (hNativeSeedPair : Pairwise fun i j => (nativeSeed i).SeparatedBy (nativeSeed j) guard)
    (hNativePair : Pairwise fun i j => (native i).SeparatedBy (native j) guard)
    (hNativeOwn : ∀ i j, j ≠ i → (nativeSeed i).SeparatedBy (native j) guard)
    (hNativeForeign : ∀ i r, r ∈ J → (nativeSeed i).SeparatedBy (foreign r) guard)
    (hCapSeedPair : Pairwise fun i j => (capSeed i).SeparatedBy (capSeed j) guard)
    (hCapPair : ∀ i j, i ≠ j → ∀ v w, (capCell i v).SeparatedBy (capCell j w) guard)
    (hCapOther : ∀ i j, i ≠ j → ∀ v, (capSeed i).SeparatedBy (capCell j v) guard)
    (hCapOwn : ∀ i v, v ≠ 3 → (capSeed i).SeparatedBy (capCell i v) guard)
    (hCapForeign : ∀ i r, r ∈ J → (capSeed i).SeparatedBy (foreign r) guard)
    (hMixed : ∀ i j,
      (nativeSeed i).SeparatedBy (capSeed j) guard ∧
      (∀ v, (nativeSeed i).SeparatedBy (capCell j v) guard) ∧
      (capSeed j).SeparatedBy (native i) guard ∧
      (∀ v, (native i).SeparatedBy (capCell j v) guard)) :
    let seed := Sum.elim nativeSeed capSeed
    let carrier := mixedProducerCarrier foreign native capCell
    let own := mixedProducerOwn (ι := ι) (κ := κ) (τ := τ)
    (Pairwise fun i j => (seed i).SeparatedBy (seed j) guard) ∧
    (∀ i r, r ∈ mixedProducerRegistrySet (κ := κ) (τ := τ) J → r ≠ own i →
      (seed i).SeparatedBy (carrier r) guard) ∧
    (∀ i j, i ≠ j → ∀ Q ∈ mixedProducerBoxRegistry native capCell i,
      ∀ U ∈ mixedProducerBoxRegistry native capCell j, Q.SeparatedBy U guard) := by
  intro seed carrier own
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hNativeSeedPair (fun h => hij (congrArg Sum.inl h))
      | inr j => exact (hMixed i j).1
    | inr i =>
      cases j with
      | inl j => exact (hMixed j i).1.symm
      | inr j => exact hCapSeedPair (fun h => hij (congrArg Sum.inr h))
  · intro i r hr hne
    cases i with
    | inl i =>
      cases r with
      | inl r => exact hNativeForeign i r (by simpa [mixedProducerRegistrySet] using hr)
      | inr r =>
        cases r with
        | inl j => exact hNativeOwn i j (fun h => hne (congrArg (fun x => Sum.inr (Sum.inl x)) h))
        | inr p => exact (hMixed i p.1).2.1 p.2
    | inr i =>
      cases r with
      | inl r => exact hCapForeign i r (by simpa [mixedProducerRegistrySet] using hr)
      | inr r =>
        cases r with
        | inl j => exact (hMixed j i).2.2.1
        | inr p =>
          by_cases he : p.1 = i
          · have hv : p.2 ≠ 3 := by
              intro hv
              apply hne
              exact congrArg (fun x => Sum.inr (Sum.inr x)) (Prod.ext he hv)
            change (capSeed i).SeparatedBy (capCell p.1 p.2) guard
            simpa only [he] using hCapOwn i p.2 hv
          · exact hCapOther i p.1 (Ne.symm he) p.2
  · intro i j hij Q hQ U hU
    cases i with
    | inl i =>
      have heQ : Q = native i := by simpa [mixedProducerBoxRegistry] using hQ
      subst Q
      cases j with
      | inl j =>
        have heU : U = native j := by simpa [mixedProducerBoxRegistry] using hU
        subst U
        exact hNativePair (fun h => hij (congrArg Sum.inl h))
      | inr j =>
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hU
        exact (hMixed i j).2.2.2 v
    | inr i =>
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hQ
      cases j with
      | inl j =>
        have heU : U = native j := by simpa [mixedProducerBoxRegistry] using hU
        subst U
        exact ((hMixed j i).2.2.2 v).symm
      | inr j =>
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hU
        exact hCapPair i j (fun h => hij (congrArg Sum.inr h)) v w

end ContinuousRectangleTilings
