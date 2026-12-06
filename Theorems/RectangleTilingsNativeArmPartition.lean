import Theorems.RectangleTilingsNativeArmCore

/-! Literal terminals and returned sleeves in the native F/G arena. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

open OpenCornerExteriorMode

def OpenCornerExteriorMode.nativeTerminals (mode : OpenCornerExteriorMode)
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) : Finset (Site 3) :=
  let A := openCornerArenas a s f L
  match mode with
  | .parked | .ending => A.footprint.finsetCells
  | .startingParked | .startAndEnd => A.footprint.finsetCells ∪ A.gTerminal

theorem OpenCornerExteriorMode.nativeObstacle_eq_terminals_union_arms
    {I : Type} [Fintype I] (mode : OpenCornerExteriorMode)
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j)
    (axis : I → Fin 3) (hTag : ∀ j, mode.hasExit j ↔ ∃ t, axis t = j) :
    mode.nativeObstacle a s f L = mode.nativeTerminals a s f L ∪
      Finset.univ.biUnion (fun t => (nativeExitArm a s f L (axis t)).finsetCells) := by
  classical
  let A := openCornerArenas a s f L
  have part := openCornerArenas_partitions a s f L hL
  have hArms :
      Finset.univ.biUnion (fun t => (nativeExitArm a s f L (axis t)).finsetCells) =
        (if mode.hasExit 0 then A.fArm.finsetCells else ∅) ∪
        (if mode.hasExit 1 then A.gArm.finsetCells else ∅) := by
    ext x
    constructor
    · intro hx
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
      have he := (hTag (axis t)).mpr ⟨t, rfl⟩
      have hKind (j : Fin 3) (hj : j ≠ 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
      have hc := hKind (axis t) (OpenCornerExteriorMode.hasExit_ne_vertical he)
      rcases hc with h | h
      · rw [h, nativeExitArm_zero] at ht
        have hm : mode.hasExit 0 := h ▸ he
        exact Finset.mem_union_left _ (by simpa only [if_pos hm] using ht)
      · rw [h, nativeExitArm_one] at ht
        have hm : mode.hasExit 1 := h ▸ he
        exact Finset.mem_union_right _ (by simpa only [if_pos hm] using ht)
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · by_cases hm : mode.hasExit 0
        · obtain ⟨t, ht⟩ := (hTag 0).mp hm
          refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ?_⟩
          rw [ht, nativeExitArm_zero]
          simpa only [if_pos hm] using hx
        · simp [hm] at hx
      · by_cases hm : mode.hasExit 1
        · obtain ⟨t, ht⟩ := (hTag 1).mp hm
          refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ?_⟩
          rw [ht, nativeExitArm_one]
          simpa only [if_pos hm] using hx
        · simp [hm] at hx
  rw [hArms]
  cases mode
  · rw [nativeObstacle_parked]
    simp [nativeTerminals, hasExit]
  · rw [nativeObstacle_ending, ← part.fArena_split]
    simp [nativeTerminals, hasExit, A]
  · rw [nativeObstacle_startingParked a s f L hL, ← part.gArena_split]
    simp [nativeTerminals, hasExit, A, Finset.union_assoc]
  · ext x
    have he : x ∈ OpenCornerExteriorMode.startAndEnd.nativeObstacle a s f L ↔
        x ∈ A.fArena.finsetCells ∪ A.gArena := by
      change x ∈ ((OpenCornerExteriorMode.startAndEnd.nativeObstacle a s f L : Set (Site 3))) ↔ _
      rw [nativeObstacle_both]
      rfl
    rw [he, ← part.fArena_split, ← part.gArena_split]
    have hF : OpenCornerExteriorMode.startAndEnd.hasExit 0 := Or.inl rfl
    have hG : OpenCornerExteriorMode.startAndEnd.hasExit 1 := Or.inr rfl
    simp only [nativeTerminals, if_pos hF, if_pos hG, Finset.mem_union]
    change (x ∈ A.footprint.finsetCells ∨ x ∈ A.fArm.finsetCells) ∨ (x ∈ A.gTerminal ∨ x ∈ A.gArm.finsetCells) ↔
      (x ∈ A.footprint.finsetCells ∨ x ∈ A.gTerminal) ∨ (x ∈ A.fArm.finsetCells ∨ x ∈ A.gArm.finsetCells)
    constructor
    · rintro ((h | h) | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rintro ((h | h) | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

/-- Disjointness of the actual F and G arms is inherited from their
literal open-corner arenas. -/
theorem nativeExitArms_disjoint (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) {i j : Fin 3} (hi : i ≠ 2) (hj : j ≠ 2) (hne : i ≠ j) :
    Disjoint (nativeExitArm a s f L i).finsetCells (nativeExitArm a s f L j).finsetCells := by
  let A := openCornerArenas a s f L
  have p := openCornerArenas_partitions a s f L hL
  have hF : A.fArm.finsetCells ⊆ A.fArena.finsetCells := p.fArena_split ▸ Finset.subset_union_right
  have hG : A.gArm.finsetCells ⊆ A.gArena := p.gArena_split ▸ Finset.subset_union_right
  have h := p.arenas_disjoint.mono hF hG
  have hKind (k : Fin 3) (hk : k ≠ 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp_all
  rcases hKind i hi with rfl | rfl <;> rcases hKind j hj with rfl | rfl
  · exact (hne rfl).elim
  · rw [nativeExitArm_zero, nativeExitArm_one]
    exact h
  · rw [nativeExitArm_zero, nativeExitArm_one]
    exact h.symm
  · exact (hne rfl).elim

/-- Restoring the lateral sleeves leaves exactly the literal port
terminals and periodic arm cores, together with the other reserved
pieces of the native delivery. -/
theorem nativeArms_restoreExterior_exact {d : ℕ} {I : Type*}
    (ambient terminals extra : Finset (Site d)) (S : Finset I) (arm core : I → Finset (Site d))
    (hOwn : ∀ t ∈ S, arm t ⊆ ambient \ (terminals ∪ extra))
    (hCore : ∀ t ∈ S, core t ⊆ arm t)
    (hPair : (S : Set I).PairwiseDisjoint arm) :
    let exterior := ambient \ ((terminals ∪ extra) ∪ S.biUnion arm)
    let sleeves := S.biUnion fun t => arm t \ core t
    Disjoint exterior sleeves ∧
    exterior ∪ sleeves = ambient \ ((terminals ∪ extra) ∪ S.biUnion core) := by
  intro exterior sleeves
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨t, ht, (Finset.mem_sdiff.mp h).1⟩))
  · ext x
    simp only [exterior, sleeves, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro (⟨hx, hNo⟩ | ⟨t, ht, hArm, hNo⟩)
      · refine ⟨hx, ?_⟩
        rintro (h | ⟨t, ht, hc⟩)
        · exact hNo (Or.inl h)
        · exact hNo (Or.inr ⟨t, ht, hCore t ht hc⟩)
      · have hh := Finset.mem_sdiff.mp (hOwn t ht hArm)
        refine ⟨hh.1, ?_⟩
        rintro (h | ⟨u, hu, hc⟩)
        · exact hh.2 (Finset.mem_union.mpr h)
        · by_cases he : u = t
          · exact hNo (he ▸ hc)
          · exact Finset.disjoint_left.mp (hPair ht hu (Ne.symm he)) hArm (hCore u hu hc)
    · rintro ⟨hx, hNo⟩
      by_cases h : ∃ t ∈ S, x ∈ arm t
      · obtain ⟨t, ht, ha⟩ := h
        exact Or.inr ⟨t, ht, ha, fun hc => hNo (Or.inr ⟨t, ht, hc⟩)⟩
      · exact Or.inl ⟨hx, fun hh => hh.elim (fun h => hNo (Or.inl h)) h⟩

end ContinuousRectangleTilings
