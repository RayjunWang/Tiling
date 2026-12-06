import Theorems.RectangleTilingsCapReservedProducerGuards
import Theorems.RectangleTilingsCapTopologyRegistryGeometry
import Theorems.RectangleTilingsCapTopologyRegistryEnvelope
import Theorems.RectangleTilingsNativeForeignClearance

/-! Actual cap producers have complete simultaneous seed/registry
guards. Different corners use their literal transverse envelopes; the
same corner on opposite caps uses the entire ordered reserved bands. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem capProducer_family_guards {ι : Type} {P : Finset (Box 3)} {M a : ℕ}
    (C W E : ι → HalfOpenLatticeBox 2) (q : ι → Site 2) (cut z band : ι → ℤ)
    (height wide lead outputHeight K gap : ι → ℕ) (upper lowerWall : ι → Bool) (guard : ℕ)
    (X : ∀ i, ExteriorReceiver P M a (K i) (gap i)
      (capEscapeLeadTail (q i) (z i) (height i) (wide i) (lead i) (upper i)))
    (hRef : ∀ i, (X i).reflected = upper i)
    (hWindow : ∀ i, (W i).IsNestedIn (E i))
    (hEnvelope : ∀ i v, (RodPrivateColumns.transverse
      (capEscapeLeadCell (C i) (q i) (cut i) (z i) (height i) (wide i) (lead i) (upper i) (lowerWall i) v)).IsNestedIn (E i))
    (hStart : ∀ i, z i = if upper i then band i + (lead i : ℤ) + outputHeight i else band i)
    (hDirection : ∀ i, if upper i then z i + (height i : ℤ) ≤ cut i else cut i ≤ z i)
    (hLead : ∀ i, guard + (a * M + gap i) ≤ lead i)
    (hOutput : ∀ i, a * M + gap i ≤ outputHeight i)
    (hDifferent : ∀ i j, i ≠ j →
      (E i).SeparatedBy (E j) (guard : ℤ) ∨
      capReservedUpper (cut i) (band i) (height i) (lead i) (outputHeight i) (upper i) + (guard : ℤ) ≤
        capReservedLower (cut j) (band j) (upper j) ∨
      capReservedUpper (cut j) (band j) (height j) (lead j) (outputHeight j) (upper j) + (guard : ℤ) ≤
        capReservedLower (cut i) (band i) (upper i)) :
    let cell := fun i => capEscapeTopologyCell (C i) (q i) (cut i) (z i) (height i) (wide i) (lead i) (upper i) (lowerWall i)
    let seed := fun i => producerWindowSeed (X i) (W i)
    (Pairwise fun i j => (seed i).SeparatedBy (seed j) (guard : ℤ)) ∧
    (∀ i j, i ≠ j → ∀ v w, (cell i v).SeparatedBy (cell j w) (guard : ℤ)) ∧
    (∀ i j, i ≠ j → ∀ v, (seed i).SeparatedBy (cell j v) (guard : ℤ)) ∧
    (∀ i v, v ≠ 3 → (seed i).SeparatedBy (cell i v) (guard : ℤ)) := by
  intro cell seed
  have hCellEnvelope (i : ι) (v : Fin 4) : (RodPrivateColumns.transverse (cell i v)).IsNestedIn (E i) :=
    capEscapeTopologyCell_transverse_nested (C i) (E i) (q i) (cut i) (z i)
      (height i) (wide i) (lead i) (upper i) (lowerWall i) (hEnvelope i) v
  have hSeedEnvelope (i : ι) : (RodPrivateColumns.transverse (seed i)).IsNestedIn (E i) := hWindow i
  have hCellNormal (i : ι) (v : Fin 4) := capEscapeTopologyCell_reserved_normal (C i) (q i)
    (cut i) (z i) (band i) (height i) (wide i) (lead i) (outputHeight i) (upper i) (lowerWall i)
    (hStart i) (hDirection i) v
  have hSeedNormal (i : ι) := capEscapeLeadTail_seed_reserved_normal (q i) (W i) (cut i) (z i)
    (band i) (height i) (wide i) (lead i) (outputHeight i) (upper i) (hStart i) (hDirection i)
    (Nat.le_add_left _ _ |>.trans (hLead i)) (hOutput i) (X i) (hRef i)
  have hGuarded (i j : ι) (hij : i ≠ j) (U V : HalfOpenLatticeBox 3)
      (hU : (RodPrivateColumns.transverse U).IsNestedIn (E i))
      (hV : (RodPrivateColumns.transverse V).IsNestedIn (E j))
      (hUN : capReservedLower (cut i) (band i) (upper i) ≤ U.lower 0 ∧ U.upper 0 ≤
        capReservedUpper (cut i) (band i) (height i) (lead i) (outputHeight i) (upper i))
      (hVN : capReservedLower (cut j) (band j) (upper j) ≤ V.lower 0 ∧ V.upper 0 ≤
        capReservedUpper (cut j) (band j) (height j) (lead j) (outputHeight j) (upper j)) :
      U.SeparatedBy V (guard : ℤ) := by
    rcases hDifferent i j hij with hE | hN | hN
    · exact separatedBy_of_transverse_envelopes U V (E i) (E j) (guard : ℤ) hU hV hE
    · exact separatedBy_of_ordered_normal_bounds U V _ _ _ _ (guard : ℤ) hUN hVN hN
    · exact (separatedBy_of_ordered_normal_bounds V U _ _ _ _ (guard : ℤ) hVN hUN hN).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact hGuarded i j hij (seed i) (seed j) (hSeedEnvelope i) (hSeedEnvelope j) (hSeedNormal i) (hSeedNormal j)
  · intro i j hij v w
    exact hGuarded i j hij (cell i v) (cell j w) (hCellEnvelope i v) (hCellEnvelope j w) (hCellNormal i v) (hCellNormal j w)
  · intro i j hij v
    exact hGuarded i j hij (seed i) (cell j v) (hSeedEnvelope i) (hCellEnvelope j v) (hSeedNormal i) (hCellNormal j v)
  · intro i v hv
    exact capEscapeLeadTail_seed_separated_from_topology_earlier (C i) (W i) (q i) (cut i) (z i)
      (height i) (wide i) (lead i) guard (upper i) (lowerWall i) (hDirection i) (hLead i) (X i) (hRef i) v hv

end ContinuousRectangleTilings
