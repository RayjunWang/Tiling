import Theorems.RectangleTilingsParallelArrayPlan
import Theorems.RectangleTilingsArrayGridPlacement

/-! The parallel array word uses one index per persistent physical track. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

inductive ArrayTrackKind
  | input
  | update
  | auxiliary
  | output
  deriving DecidableEq

structure ArrayTrack (P : Finset (Box 4)) where
  kind : ArrayTrackKind
  source : Atom P

namespace ArrayTrack

def after (i : Fin 4) (t : ArrayTrack P) : Atom P :=
  if t.kind = .update then heightUpdate i t.source else t.source

def inputInventory (T : Multiset (ArrayTrack P)) : Multiset (Atom P) :=
  (T.filter fun t => t.kind = .input).map ArrayTrack.source

def outputInventory (T : Multiset (ArrayTrack P)) (M : ℕ+) (i : Fin 4) : Multiset (Atom P) :=
  (T.filter fun t => t.kind = .output).map (fun t => (t.after i).heightResidue M)

def birthInventory (T : Multiset (ArrayTrack P)) : Multiset (Atom P) :=
  (T.filter fun t => t.kind ≠ .input).map ArrayTrack.source

def deathInventory (T : Multiset (ArrayTrack P)) (M : ℕ+) (i : Fin 4) : Multiset (Atom P) :=
  (T.filter fun t => t.kind ≠ .output).map (fun t => (t.after i).heightResidue M)

theorem after_tile_anchor (i : Fin 4) (t : ArrayTrack P) :
    (t.after i).tile = t.source.tile ∧ (t.after i).anchor = t.source.anchor := by
  by_cases h : t.kind = .update <;> simp [after, h, heightUpdate]

theorem after_periodic_increment (i : Fin 4) (t : ArrayTrack P) :
    t.source.height ≤ (t.after i).height ∧
      (t.source.tile.val i : ℕ) ∣ (t.after i).height - t.source.height := by
  by_cases h : t.kind = .update <;> simp [after, h, heightUpdate]

private theorem rowHeightResidue_eq (M : ℕ+) (A : Multiset (Atom P))
    (hA : ∀ a ∈ A, a.height < (M : ℕ)) : A.map (Atom.heightResidue M) = A := by
  nth_rw 2 [← Multiset.map_id A]
  apply Multiset.map_congr rfl
  intro p hp
  apply Atom.ext
  · rfl
  · rfl
  · exact Nat.mod_eq_of_lt (hA p hp)

private theorem residuedHeight_lt (M : ℕ+) (A : Multiset (Atom P)) (a : Atom P)
    (ha : a ∈ A.map (Atom.heightResidue M)) : a.height < (M : ℕ) := by
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp ha
  exact Nat.mod_lt _ M.pos

/-- A track is indexed once and occupies its assigned birth row and
death column. A track changes height through one original-tile update. -/
theorem exists_of_parallelBalance {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)}
    (U : Multiset (Atom P)) (hU : ∀ a ∈ U, a.height < (M : ℕ))
    (hBalance : inventoryCharge M i (s.map (Atom.heightResidue M)) +
      inventoryCharge M i (U.map (fun a => (heightUpdate i a).heightResidue M)) =
      inventoryCharge M i (t.map (Atom.heightResidue M)) + inventoryCharge M i U)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ T : Multiset (ArrayTrack P),
      T.card = s.card + U.card + (inverseInventory M i U).card + t.card +
        (inverseInventory M i (t.map (Atom.heightResidue M))).card ∧
      (inputInventory T) = s.map (Atom.heightResidue M) ∧
      (outputInventory T M i) = t.map (Atom.heightResidue M) ∧
      (∀ p ∈ T, p.source.height < (M : ℕ) ∧ (p.after i).height < 2 * (M : ℕ)) ∧
      (∀ k : Fin (M : ℕ),
        inventoryCharge M i (phaseHeightRow M (birthInventory T) k) = 0 ∧
        inventoryCharge M i (phaseHeightRow M ((deathInventory T M i)) k) = 0) := by
  let S := s.map (Atom.heightResidue M)
  let E := t.map (Atom.heightResidue M)
  let V := U.map (fun a => (heightUpdate i a).heightResidue M)
  let A := inverseInventory M i U
  let B := inverseInventory M i E
  let T :=
    S.map (ArrayTrack.mk .input) + U.map (ArrayTrack.mk .update) + A.map (ArrayTrack.mk .auxiliary) +
    E.map (ArrayTrack.mk .output) + B.map (ArrayTrack.mk .auxiliary)
  have hS := residuedHeight_lt M s
  have hE := residuedHeight_lt M t
  have hA := inverseInventory_height_bound M i U hU
  have hB := inverseInventory_height_bound M i E hE
  have idS := rowHeightResidue_eq M S hS
  have idE := rowHeightResidue_eq M E hE
  have idA := rowHeightResidue_eq M A hA
  have idB := rowHeightResidue_eq M B hB
  have hStart : (inputInventory T) = S := by
    simp [inputInventory, T, Multiset.filter_add, Multiset.filter_map, Function.comp_def, Multiset.map_map]
  have hEnd : (outputInventory T M i) = E := by
    simp [outputInventory, T, Multiset.filter_add, Multiset.filter_map, Function.comp_def,
      Multiset.map_map, after, idE]
  have hBirth : (birthInventory T) = U + A + E + B := by
    simp [birthInventory, T, Multiset.filter_add, Multiset.filter_map, Function.comp_def, Multiset.map_map]
  have hDeath : (deathInventory T M i) = S + V + A + B := by
    simp [deathInventory, T, Multiset.filter_add, Multiset.filter_map, Function.comp_def,
      Multiset.map_map, after, V, idS, idA, idB]
  have hCA : inventoryCharge M i A = -inventoryCharge M i U := inverseInventory_charge M i U hM
  have hCB : inventoryCharge M i B = -inventoryCharge M i E := inverseInventory_charge M i E hM
  have hb : inventoryCharge M i (birthInventory T) = 0 := by
    rw [hBirth]
    simp only [map_add, hCA, hCB]
    abel
  have hd : inventoryCharge M i ((deathInventory T M i)) = 0 := by
    change inventoryCharge M i S + inventoryCharge M i V =
      inventoryCharge M i E + inventoryCharge M i U at hBalance
    simp only [hDeath, map_add, hBalance, hCA, hCB]
    abel
  have hCount : T.card = s.card + U.card + A.card + t.card + B.card := by
    simp [T, S, E, Multiset.card_add]
  refine ⟨T, hCount, hStart, hEnd, ?_, fun k => ⟨neutral_filter_height M i _ k.val hb, neutral_filter_height M i _ k.val hd⟩⟩
  intro p hp
  have hStay (kind : ArrayTrackKind) (hn : kind ≠ .update) (a : Atom P) (ha : a.height < (M : ℕ)) :
      ((ArrayTrack.mk kind a).source).height < (M : ℕ) ∧
        ((ArrayTrack.mk kind a).after i).height < 2 * (M : ℕ) := by
    simp only [after, if_neg hn]
    exact ⟨ha, by omega⟩
  simp only [T, Multiset.mem_add, Multiset.mem_map] at hp
  rcases hp with (((⟨a, haa, rfl⟩ | ⟨a, haa, rfl⟩) | ⟨a, haa, rfl⟩) | ⟨a, haa, rfl⟩) | ⟨a, haa, rfl⟩
  · exact hStay .input (by decide) a (hS a haa)
  · have h := hU a haa
    have hs := Nat.le_of_dvd M.pos (hM a.tile.val a.tile.property i)
    refine ⟨h, ?_⟩
    change a.height + (a.tile.val i : ℕ) < 2 * (M : ℕ)
    omega
  · exact hStay .auxiliary (by decide) a (hA a haa)
  · exact hStay .output (by decide) a (hE a haa)
  · exact hStay .auxiliary (by decide) a (hB a haa)

/-- The actual word determines a balanced set of persistent tracks. -/
theorem exists_of_heightGroupedPath {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)}
    (h : HeightGroupedArrayPath M i s t) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ T : Multiset (ArrayTrack P),
      (inputInventory T) = s.map (Atom.heightResidue M) ∧
      (outputInventory T M i) = t.map (Atom.heightResidue M) ∧
      (∀ p ∈ T, p.source.height < (M : ℕ) ∧ (p.after i).height < 2 * (M : ℕ)) ∧
      (∀ k : Fin (M : ℕ),
        inventoryCharge M i (phaseHeightRow M (birthInventory T) k) = 0 ∧
        inventoryCharge M i (phaseHeightRow M ((deathInventory T M i)) k) = 0) := by
  obtain ⟨U, hU, hBalance⟩ := h.exists_parallel_updates
  obtain ⟨T, _, hT⟩ := exists_of_parallelBalance U hU hBalance hM
  exact ⟨T, hT⟩

end ArrayTrack
end ContinuousRectangleTilings.ProjectedArray

