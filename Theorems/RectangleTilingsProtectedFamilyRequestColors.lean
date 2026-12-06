import Theorems.RectangleTilingsChosenCompactRequests

/-!
# Actual request labels supply protected-family slots and counts

The joint request coloring already includes macro coefficient-copy tags,
phase, class, axis and directed slots. An injection of selected packets
into those actual labels gives both sparse private-index separation and
the before-scale per-source carrier bound.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem RelativeProtectedPacketFamily.carrierCount_le_of_request_labels
    {P : Finset (Box 4)} {movie : Fin 4} {window extent pitch clearance load K : ℕ}
    (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (requests : Finset ℕ)
    (label : RelativeProtectedPacket P movie window extent pitch clearance → ℕ)
    (hmem : ∀ U ∈ T.packets, label U ∈ requests)
    (hinj : Set.InjOn label (T.packets : Set (RelativeProtectedPacket P movie window extent pitch clearance)))
    (hload : requests.card ≤ load) (hcount : ∀ U ∈ T.packets, U.geometry.count ≤ K) :
    T.carrierCount ≤ load * K := by
  have hc : T.packets.card ≤ requests.card := Finset.card_le_card_of_injOn label hmem hinj
  calc
    T.carrierCount ≤ ∑ _U ∈ T.packets, K := Finset.sum_le_sum hcount
    _ = T.packets.card * K := by simp
    _ ≤ load * K := Nat.mul_le_mul_right K (hc.trans hload)

theorem protected_family_slots_of_actual_request_colors
    {nearFactor gap window extent colors pitch clearance radius : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (requests : FreeBinaryShift 4 → Site 4 → Finset ℕ)
    (color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ)
    (label : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacket P movie window extent pitch clearance → ℕ)
    (hmem : ∀ x p U, U ∈ (family x p).packets → label x p U ∈ requests x p)
    (hinj : ∀ x p, Set.InjOn (label x p)
      ((family x p).packets : Set (RelativeProtectedPacket P movie window extent pitch clearance)))
    (hslot : ∀ x p U, U ∈ (family x p).packets → U.slot = 3 * color x p (label x p U) + 1)
    (hbound : ∀ x p k, k ∈ requests x p → color x p k < colors)
    (hcolor : ∀ x p q k l, k ∈ requests x p → l ∈ requests x q →
      CoordinateDistLE (radius * F.scale) p q → (p, k) ≠ (q, l) → color x p k ≠ color x q l)
    (hcanonical : ∀ x p, (requests x p).Nonempty → (F.boxAt x p).lower = p) :
    (∀ x p, (family x p).packets.Nonempty → (F.boxAt x p).lower = p) ∧
    (∀ x p U, U ∈ (family x p).packets → ∃ c < colors, U.slot = 3 * c + 1) ∧
    (∀ x p q U V, U ∈ (family x p).packets → V ∈ (family x q).packets →
      (p, U) ≠ (q, V) → CoordinateDistLE (radius * F.scale) q p → U.slot ≠ V.slot) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x p hp
    obtain ⟨U, hU⟩ := hp
    exact hcanonical x p ⟨label x p U, hmem x p U hU⟩
  · intro x p U hU
    exact ⟨color x p (label x p U), hbound x p _ (hmem x p U hU), hslot x p U hU⟩
  · intro x p q U V hU hV hne hnear he
    have hcode : (p, label x p U) ≠ (q, label x q V) := by
      intro heq
      have hp : p = q := congrArg Prod.fst heq
      subst q
      have hUV : U = V := hinj x p hU hV (congrArg Prod.snd heq)
      exact hne (by cases hUV; rfl)
    have hn := hcolor x p q (label x p U) (label x q V) (hmem x p U hU) (hmem x q V hV)
      hnear.symm hcode
    rw [hslot x p U hU, hslot x q V hV] at he
    exact hn (by omega)

end ContinuousRectangleTilings
