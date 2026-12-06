import Theorems.RectangleTilingsArrayHeightGroups
import Theorems.RectangleTilingsPositiveFootprintPlacement
import Mathlib.Data.Multiset.Powerset

/-! The array word budget depends on the endpoint counts and residues. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

def Atom.phaseAnchor (M : ℕ+) (a : Atom P) : Atom P :=
  { a with anchor := fun j => a.anchor j % ((M : ℕ) : ℤ) }

theorem atomCharge_phaseAnchor (M : ℕ+) (i : Fin 4) (a : Atom P) :
    atomCharge M i (a.phaseAnchor M) = atomCharge M i a := by
  have hF : footprintCharge M i (a.phaseAnchor M) = footprintCharge M i a :=
    footprintCharge_anchor_congr M i a (fun j => a.anchor j % ((M : ℕ) : ℤ)) (fun j => by
      show (a.anchor j % ((M : ℕ) : ℤ)) % ((M : ℕ) : ℤ) = a.anchor j % ((M : ℕ) : ℤ)
      exact Int.emod_emod _ _)
  rw [atomCharge, atomCharge, hF]
  rfl

theorem inventoryCharge_map_phaseAnchor (M : ℕ+) (i : Fin 4) (s : Multiset (Atom P)) :
    inventoryCharge M i (s.map (Atom.phaseAnchor M)) = inventoryCharge M i s := by
  change ((s.map (Atom.phaseAnchor M)).map (atomCharge M i)).sum = (s.map (atomCharge M i)).sum
  simp only [Multiset.map_map, Function.comp_def, atomCharge_phaseAnchor]

theorem HeightGroupedArrayStep.phaseAnchors {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)}
    (h : HeightGroupedArrayStep M i s t) :
    HeightGroupedArrayStep M i (s.map (Atom.phaseAnchor M)) (t.map (Atom.phaseAnchor M)) := by
  cases h with
  | birth context row k hh hzero =>
    rw [Multiset.map_add]
    apply HeightGroupedArrayStep.birth _ _ k
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
      exact hh a ha
    · rwa [inventoryCharge_map_phaseAnchor]
  | death context row k hh hzero =>
    rw [Multiset.map_add]
    apply HeightGroupedArrayStep.death _ _ k
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
      exact hh a ha
    · rwa [inventoryCharge_map_phaseAnchor]
  | upward context a =>
    simp only [Multiset.map_add, Multiset.map_singleton]
    exact HeightGroupedArrayStep.upward _ (a.phaseAnchor M)

theorem phaseAnchors_heightGrouped_path {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)}
    (h : HeightGroupedArrayPath M i s t) :
    HeightGroupedArrayPath M i (s.map (Atom.phaseAnchor M)) (t.map (Atom.phaseAnchor M)) :=
  Relation.ReflTransGen.lift (Multiset.map (Atom.phaseAnchor M)) (fun _ _ h => h.phaseAnchors) h

def inventoryHeight (s : Multiset (Atom P)) : ℕ := by
  classical
  exact s.toFinset.sup Atom.height

inductive HeightGroupedArrayTrace (M : ℕ+) (i : Fin 4) :
    ℕ → ℕ → ℕ → Multiset (Atom P) → Multiset (Atom P) → Prop
  | nil (s : Multiset (Atom P)) : HeightGroupedArrayTrace M i 0 s.card (inventoryHeight s) s s
  | append {s t u : Multiset (Atom P)} {n K H : ℕ} :
      HeightGroupedArrayTrace M i n K H s t → HeightGroupedArrayStep M i t u →
      HeightGroupedArrayTrace M i (n + 1) (max K u.card) (max H (inventoryHeight u)) s u

theorem exists_heightGroupedArrayTrace {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)}
    (h : HeightGroupedArrayPath M i s t) : ∃ n K H, HeightGroupedArrayTrace M i n K H s t := by
  induction h with
  | refl => exact ⟨0, s.card, inventoryHeight s, .nil s⟩
  | tail _ step ih =>
    obtain ⟨n, K, H, trace⟩ := ih
    exact ⟨_, _, _, trace.append step⟩

theorem HeightGroupedArrayTrace.endpoint_bounds {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)}
    {n K H : ℕ} (h : HeightGroupedArrayTrace M i n K H s t) :
    s.card ≤ K ∧ t.card ≤ K ∧ inventoryHeight s ≤ H ∧ inventoryHeight t ≤ H := by
  induction h with
  | nil => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | append hTrace _ ih => exact ⟨ih.1.trans (le_max_left _ _), le_max_right _ _,
      ih.2.2.1.trans (le_max_left _ _), le_max_right _ _⟩

def arrayEndpointAlphabet (P : Finset (Box 4)) (M : ℕ+) (height : ℕ) : Finset (Atom P) := by
  classical
  exact (Finset.univ : Finset (↥P × (Fin 3 → Fin (M : ℕ)) × Fin (height + 1))).image
    (fun p => ⟨p.1, fun j => ((p.2.1 j).val : ℤ), p.2.2.val⟩)

theorem atom_phaseAnchor_mem_endpointAlphabet (M : ℕ+) (height : ℕ) (a : Atom P) (hh : a.height ≤ height) :
    a.phaseAnchor M ∈ arrayEndpointAlphabet P M height := by
  classical
  let anchor (j : Fin 3) : Fin (M : ℕ) :=
    ⟨((a.phaseAnchor M).anchor j).toNat, by
      have h := Int.emod_lt_of_pos (a.anchor j) (show (0 : ℤ) < (M : ℤ) by exact_mod_cast M.pos)
      have hN := Int.emod_nonneg (a.anchor j) (show (M : ℤ) ≠ 0 by positivity)
      rw [← Int.toNat_of_nonneg hN] at h
      exact Int.ofNat_lt.mp h⟩
  apply Finset.mem_image.mpr
  refine ⟨(a.tile, anchor, ⟨a.height, Nat.lt_succ_of_le hh⟩), Finset.mem_univ _, ?_⟩
  apply Atom.ext
  · rfl
  · funext j
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (show (M : ℤ) ≠ 0 by positivity))
  · rfl

private def shortInventories (W : Finset (Atom P)) (N : ℕ) : Finset (Multiset (Atom P)) := by
  classical
  exact (N • W.val).powerset.toFinset

private theorem mem_shortInventories (W : Finset (Atom P)) (N : ℕ) (s : Multiset (Atom P))
    (hs : s.card ≤ N) (hW : ∀ a ∈ s, a ∈ W) : s ∈ shortInventories W N := by
  classical
  apply Multiset.mem_toFinset.mpr
  apply Multiset.mem_powerset.mpr
  apply Multiset.le_iff_count.mpr
  intro a
  by_cases ha : a ∈ s
  · have hOne : W.val.count a = 1 := Multiset.nodup_iff_count_eq_one.mp W.nodup a (hW a ha)
    have hCount (k : ℕ) : (k • W.val).count a = k := by
      induction k with
      | zero => simp
      | succ k ih => rw [succ_nsmul, Multiset.count_add, ih, hOne]
    rw [hCount N]
    exact (Multiset.count_le_card a s).trans hs
  · rw [Multiset.count_eq_zero_of_notMem ha]
    exact Nat.zero_le _

/-- A uniform word length, workspace count and literal height bound for
every reachable pair in the phase-normalized finite endpoint alphabet. -/
theorem exists_uniform_heightGroupedArrayTrace_bounds (M : ℕ+) (i : Fin 4) (N endpointHeight : ℕ) :
    ∃ L K H : ℕ, ∀ s t : Multiset (Atom P), s.card ≤ N → t.card ≤ N →
      (∀ a ∈ s, a.height ≤ endpointHeight) → (∀ a ∈ t, a.height ≤ endpointHeight) →
      HeightGroupedArrayPath M i s t →
      ∃ n ≤ L, ∃ count ≤ K, ∃ height ≤ H,
        HeightGroupedArrayTrace M i n count height (s.map (Atom.phaseAnchor M)) (t.map (Atom.phaseAnchor M)) := by
  classical
  let W := arrayEndpointAlphabet P M endpointHeight
  let family := shortInventories W N
  let pairs := (family ×ˢ family).filter (fun p => HeightGroupedArrayPath M i p.1 p.2)
  have hPath (p : ↥pairs) : ∃ n K H, HeightGroupedArrayTrace M i n K H p.val.1 p.val.2 :=
    exists_heightGroupedArrayTrace (Finset.mem_filter.mp p.property).2
  choose len count height trace using hPath
  refine ⟨pairs.attach.sup len, pairs.attach.sup count, pairs.attach.sup height, ?_⟩
  intro s t hs ht hS hT hReach
  let s' := s.map (Atom.phaseAnchor M)
  let t' := t.map (Atom.phaseAnchor M)
  have hs' : s' ∈ family := by
    apply mem_shortInventories W N
    · simpa only [s', Multiset.card_map] using hs
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
      exact atom_phaseAnchor_mem_endpointAlphabet M endpointHeight b (hS b hb)
  have ht' : t' ∈ family := by
    apply mem_shortInventories W N
    · simpa only [t', Multiset.card_map] using ht
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
      exact atom_phaseAnchor_mem_endpointAlphabet M endpointHeight b (hT b hb)
  let p : ↥pairs := ⟨(s', t'), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hs', ht'⟩, phaseAnchors_heightGrouped_path hReach⟩⟩
  have hMem := Finset.mem_attach pairs p
  exact ⟨len p, Finset.le_sup hMem, count p, Finset.le_sup hMem, height p, Finset.le_sup hMem, trace p⟩

end ContinuousRectangleTilings.ProjectedArray
