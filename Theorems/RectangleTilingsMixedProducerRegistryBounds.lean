import Theorems.RectangleTilingsMixedProducerGuardAssembly
import Theorems.RectangleTilingsCapTopologyRegistryBounds

/-! Exact mixed registry membership and one-long-axis width bounds.
The cap lead affects neither its exceptional axis nor its short widths. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def mixedProducerNormal {ι κ τ : Type} (foreignNormal : ι → Fin 3) :
    ι ⊕ (κ ⊕ (τ × Fin 4)) → Fin 3 :=
  Sum.elim foreignNormal (Sum.elim (fun _ => 0) (fun p => capEscapeTopologyNormal p.2))

theorem mixedProducerBoxRegistry_registered {ι κ τ : Type} [Fintype κ] [Fintype τ]
    (J : Finset ι) (foreign : ι → HalfOpenLatticeBox 3)
    (native : κ → HalfOpenLatticeBox 3) (cap : τ → Fin 4 → HalfOpenLatticeBox 3) :
    ∀ i Q, Q ∈ mixedProducerBoxRegistry native cap i →
      ∃ r ∈ mixedProducerRegistrySet (κ := κ) (τ := τ) J, mixedProducerCarrier foreign native cap r = Q := by
  intro i Q hQ
  cases i with
  | inl i =>
    have h : Q = native i := by simpa [mixedProducerBoxRegistry] using hQ
    exact ⟨.inr (.inl i), by simp [mixedProducerRegistrySet], h.symm⟩
  | inr i =>
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨.inr (.inr (i, v)), by simp [mixedProducerRegistrySet], rfl⟩

theorem mixedProducerRegistry_rod_width {ι κ τ : Type} [Fintype κ] [Fintype τ]
    (J : Finset ι) (foreign : ι → HalfOpenLatticeBox 3) (foreignNormal : ι → Fin 3)
    (native : κ → HalfOpenLatticeBox 3) (cap : τ → Fin 4 → HalfOpenLatticeBox 3)
    (foreignBound nativeBound capBound : ℕ)
    (hForeign : ∀ r ∈ J, ∀ j, j ≠ foreignNormal r →
      (foreign r).upper j - (foreign r).lower j ≤ (foreignBound : ℤ))
    (hNative : ∀ i j, j ≠ (0 : Fin 3) → (native i).upper j - (native i).lower j ≤ (nativeBound : ℤ))
    (hCap : ∀ i v j, j ≠ capEscapeTopologyNormal v →
      (cap i v).upper j - (cap i v).lower j ≤ (capBound : ℤ)) :
    ∀ r ∈ mixedProducerRegistrySet (κ := κ) (τ := τ) J, ∀ j,
      j ≠ mixedProducerNormal (κ := κ) (τ := τ) foreignNormal r →
      (mixedProducerCarrier foreign native cap r).upper j - (mixedProducerCarrier foreign native cap r).lower j ≤
        ((foreignBound + nativeBound + capBound : ℕ) : ℤ) := by
  have hF : (0 : ℤ) ≤ foreignBound := Int.natCast_nonneg _
  have hN : (0 : ℤ) ≤ nativeBound := Int.natCast_nonneg _
  have hC : (0 : ℤ) ≤ capBound := Int.natCast_nonneg _
  intro r hr j hj
  cases r with
  | inl r =>
    have h := hForeign r (by simpa [mixedProducerRegistrySet] using hr) j hj
    change (foreign r).upper j - (foreign r).lower j ≤ _
    push_cast
    omega
  | inr r =>
    cases r with
    | inl i =>
      have h := hNative i j hj
      change (native i).upper j - (native i).lower j ≤ _
      push_cast
      omega
    | inr p =>
      have h := hCap p.1 p.2 j hj
      change (cap p.1 p.2).upper j - (cap p.1 p.2).lower j ≤ _
      push_cast
      omega

end ContinuousRectangleTilings
