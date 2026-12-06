import Theorems.RectangleTilingsParallelArrayUpdates

/-! A bounded-depth positive word with two lists of neutral height rows. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

def inverseInventory (M : ℕ+) (i : Fin 4) (U : Multiset (Atom P)) : Multiset (Atom P) :=
  U.bind (fun a => inverseRow M i a 0)

theorem inverseInventory_charge (M : ℕ+) (i : Fin 4) (U : Multiset (Atom P))
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    inventoryCharge M i (inverseInventory M i U) = -inventoryCharge M i U := by
  induction U using Multiset.induction_on with
  | empty => simp [inverseInventory]
  | cons a U ih =>
    rw [inverseInventory, Multiset.cons_bind, map_add, ← inverseInventory, ih,
      inventoryCharge_inverseRow M i a 0 (hM a.tile.val a.tile.property (i.succAbove 0))]
    rw [← Multiset.singleton_add, map_add]
    rw [show inventoryCharge M i ({a} : Multiset (Atom P)) = atomCharge M i a from by simp [inventoryCharge]]
    abel

theorem inverseInventory_height_bound (M : ℕ+) (i : Fin 4) (U : Multiset (Atom P))
    (hU : ∀ a ∈ U, a.height < (M : ℕ)) :
    ∀ b ∈ inverseInventory M i U, b.height < (M : ℕ) := by
  intro b hb
  obtain ⟨a, ha, hb⟩ := Multiset.mem_bind.mp hb
  unfold inverseRow at hb
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hb
  exact hU a ha

def phaseHeightRow (M : ℕ+) (U : Multiset (Atom P)) (k : Fin (M : ℕ)) : Multiset (Atom P) :=
  U.filter (fun a => a.height = k.val)

theorem sum_phaseHeightRows (M : ℕ+) (U : Multiset (Atom P))
    (hU : ∀ a ∈ U, a.height < (M : ℕ)) : (∑ k, phaseHeightRow M U k) = U := by
  classical
  apply Multiset.ext.mpr
  intro a
  have hC :
      (∑ k : Fin (M : ℕ), phaseHeightRow M U k).count a =
        ∑ k : Fin (M : ℕ), (phaseHeightRow M U k).count a := by
    exact map_sum (Multiset.countAddMonoidHom a) _ _
  rw [hC]
  simp only [phaseHeightRow, Multiset.count_filter]
  by_cases ha : a ∈ U
  · let k : Fin (M : ℕ) := ⟨a.height, hU a ha⟩
    rw [Finset.sum_eq_single k]
    · simp [k]
    · intro j _ hj
      have hne : a.height ≠ j.val := fun he => hj (Fin.ext he.symm)
      simp [hne]
    · simp
  · simp [Multiset.count_eq_zero_of_notMem ha]

/-- Two batches of neutral rows, each indexed by the finitely many
residue heights, enclose a single simultaneous upward update. The
intermediate inventories can grow while this stage count stays fixed. -/
theorem HeightGroupedArrayPath.exists_parallel_plan {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)}
    (h : HeightGroupedArrayPath M i s t) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ U added removed : Multiset (Atom P),
      let start := s.map (Atom.heightResidue M)
      let finish := t.map (Atom.heightResidue M)
      let update := U.map (fun a => (heightUpdate i a).heightResidue M)
      (∀ a ∈ U, a.height < (M : ℕ) ∧ (heightUpdate i a).height < 2 * (M : ℕ)) ∧
      (∀ a ∈ added, a.height < (M : ℕ)) ∧ (∀ a ∈ removed, a.height < (M : ℕ)) ∧
      inventoryCharge M i added = 0 ∧ inventoryCharge M i removed = 0 ∧
      start + added + update = finish + removed + U ∧
      (∀ k, inventoryCharge M i (phaseHeightRow M added k) = 0 ∧
        inventoryCharge M i (phaseHeightRow M removed k) = 0) := by
  obtain ⟨U, hU, hEq⟩ := h.exists_parallel_updates
  let start := s.map (Atom.heightResidue M)
  let finish := t.map (Atom.heightResidue M)
  let V := U.map (fun a => (heightUpdate i a).heightResidue M)
  let A := inverseInventory M i U
  let B := inverseInventory M i finish
  let added := U + A + finish + B
  let removed := start + V + A + B
  have hA := inverseInventory_charge M i U hM
  have hB := inverseInventory_charge M i finish hM
  change inventoryCharge M i A = -inventoryCharge M i U at hA
  change inventoryCharge M i B = -inventoryCharge M i finish at hB
  have hApos := inverseInventory_height_bound M i U hU
  have hResidue (S : Multiset (Atom P)) (a : Atom P) (ha : a ∈ S.map (Atom.heightResidue M)) :
      a.height < (M : ℕ) := by
    obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
    exact Nat.mod_lt _ M.pos
  have hBpos := inverseInventory_height_bound M i finish (hResidue t)
  have hV (a : Atom P) (ha : a ∈ V) : a.height < (M : ℕ) := by
    obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
    exact Nat.mod_lt _ M.pos
  have ha : inventoryCharge M i added = 0 := by
    simp only [added, map_add, hA, hB]
    abel
  have hr : inventoryCharge M i removed = 0 := by
    change inventoryCharge M i start + inventoryCharge M i V =
      inventoryCharge M i finish + inventoryCharge M i U at hEq
    simp only [removed, map_add, hEq, hA, hB]
    abel
  refine ⟨U, added, removed, ?_, ?_, ?_, ha, hr, ?_, ?_⟩
  · intro a hm
    refine ⟨hU a hm, ?_⟩
    have hSide := Nat.le_of_dvd M.pos (hM a.tile.val a.tile.property i)
    change a.height + (a.tile.val i : ℕ) < 2 * (M : ℕ)
    have h := hU a hm
    omega
  · intro a ha'
    rcases Multiset.mem_add.mp ha' with ha' | ha'
    · rcases Multiset.mem_add.mp ha' with ha' | ha'
      · exact (Multiset.mem_add.mp ha').elim (hU a) (hApos a)
      · exact hResidue t a ha'
    · exact hBpos a ha'
  · intro a hr'
    rcases Multiset.mem_add.mp hr' with hr' | hr'
    · rcases Multiset.mem_add.mp hr' with hr' | hr'
      · exact (Multiset.mem_add.mp hr').elim (hResidue s a) (hV a)
      · exact hApos a hr'
    · exact hBpos a hr'
  · dsimp only [added, removed]
    change start + (U + A + finish + B) + V = finish + (start + V + A + B) + U
    ac_rfl
  · intro k
    exact ⟨neutral_filter_height M i added k.val ha, neutral_filter_height M i removed k.val hr⟩

end ContinuousRectangleTilings.ProjectedArray

