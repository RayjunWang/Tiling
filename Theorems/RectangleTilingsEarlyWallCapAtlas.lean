import Theorems.RectangleTilingsNativeAtlasWallEligibility
import Theorems.RectangleTilingsCoarseLeadNetworkChart
import Theorems.RectangleTilingsCohortCutGeometry

/-! Extend the actual chart atlas by its two ambient walls and keep every eligible endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

theorem IsCoarseAtlasCut.eligible_for_reserve {B : HalfOpenLatticeBox 3} {phase : Site 3}
    {mesh fat : ℕ} {j : Fin 3} {x reserve : ℤ}
    (h : IsCoarseAtlasCut B phase mesh fat j x) (hReserve : reserve < (fat : ℤ)) :
    EarlyWallReserve.EligibleCut (B.lower j) (B.upper j) reserve x := by
  rcases h with h | h | ⟨_, hl, hu⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

theorem EarlyWallReserve.eligibleBox_of_inset {d : ℕ} {A R : HalfOpenLatticeBox d} {reserve : ℤ}
    (h : ∀ j, A.lower j + reserve < R.lower j ∧ R.lower j ≤ R.upper j ∧ R.upper j < A.upper j - reserve) :
    EligibleBox A R reserve := by
  intro j
  obtain ⟨hl, ho, hu⟩ := h j
  exact ⟨Or.inr (Or.inr ⟨hl, ho.trans_lt hu⟩), Or.inr (Or.inr ⟨hl.trans_le ho, hu⟩)⟩

namespace EarlyWallReserve

def capAtlas {d : ℕ} (levels : Fin d → Finset ℤ) (A : HalfOpenLatticeBox d) (reserve : ℤ)
    (j : Fin d) : Finset ℤ := by
  classical
  exact insert (A.lower j) (insert (A.upper j)
    ((levels j).filter (EligibleCut (A.lower j) (A.upper j) reserve)))

theorem capAtlas_eligible {d : ℕ} (levels : Fin d → Finset ℤ) (A : HalfOpenLatticeBox d) (reserve : ℤ)
    (j : Fin d) (x : ℤ) (hx : x ∈ capAtlas levels A reserve j) : EligibleCut (A.lower j) (A.upper j) reserve x := by
  classical
  rcases Finset.mem_insert.mp hx with e | hx
  · exact Or.inl e
  · rcases Finset.mem_insert.mp hx with e | hx
    · exact Or.inr (Or.inl e)
    · exact (Finset.mem_filter.mp hx).2

theorem capAtlas_card {d : ℕ} (levels : Fin d → Finset ℤ) (A : HalfOpenLatticeBox d) (reserve : ℤ)
    (j : Fin d) : (capAtlas levels A reserve j).card ≤ (levels j).card + 2 := by
  classical
  unfold capAtlas
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ (Finset.card_filter_le _ _))))

theorem capAtlas_keeps_box {d : ℕ} (levels : Fin d → Finset ℤ) (A R : HalfOpenLatticeBox d) (reserve : ℤ)
    (hCuts : UsesCuts levels R) (h : EligibleBox A R reserve) : UsesCuts (capAtlas levels A reserve) R := by
  classical
  intro j
  exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(hCuts j).1, (h j).1⟩)),
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(hCuts j).2, (h j).2⟩))⟩

/-- Use the exact eligible cut atlas, including its physical outer walls,
to shorten every chosen box and leave a common charge-preserving stretch. -/
theorem exists_wallReservedCapAtlas (levels : Fin 3 → Finset ℤ) (period : ℕ+) (keep : ℕ)
    (A : HalfOpenLatticeBox 3) (reserve : ℤ) (hKeep : 0 < keep) (hReserve : 0 ≤ reserve)
    (hPeriod : (period : ℤ) ∣ reserve) (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j) :
    let fixed := capAtlas levels A reserve
    let shortenAt (j : Fin 3) := shorten (A.lower j) (A.upper j) reserve
    let shortCuts (j : Fin 3) := (fixed j).image (shortenAt j)
    ∃ C : ∀ j, FiniteCutCompression (shortCuts j) period keep,
      let coord (j : Fin 3) (x : ℤ) := (C j).compressed (shortenAt j x)
      let φ (j : Fin 3) := restore (A.lower j) (A.upper j) reserve ∘ (C j).stretch
      let chart := (⟨fun j => coord j (A.lower j), fun j => coord j (A.upper j)⟩ : HalfOpenLatticeBox 3)
      (∀ j, StrictMono (φ j)) ∧ (∀ j u, φ j u ≡ u [ZMOD (period : ℤ)]) ∧
      (∀ j x, x ∈ fixed j → φ j (coord j x) = x) ∧
      (∀ j, φ j (chart.lower j) + reserve ≤ φ j (chart.lower j + 1)) ∧
      (∀ j, φ j (chart.upper j - 1) + reserve ≤ φ j (chart.upper j)) ∧
      stretchedLatticeBox φ chart = A := by
  classical
  intro fixed shortenAt shortCuts
  have hlo (j : Fin 3) : A.lower j ∈ fixed j := Finset.mem_insert_self _ _
  have hhi (j : Fin 3) : A.upper j ∈ fixed j := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hElig (j : Fin 3) (x : ℤ) (hx : x ∈ fixed j) := capAtlas_eligible levels A reserve j x hx
  choose C hMono hPhase hRestore hL hU using fun j : Fin 3 => exists_wallReservedCutEmbedding (fixed j) period keep
    (A.lower j) (A.upper j) reserve hKeep hReserve hPeriod (hRoom j) (hlo j) (hhi j) (hElig j)
  refine ⟨C, hMono, hPhase, hRestore, hL, hU, ?_⟩
  apply HalfOpenLatticeBox.ext
  · exact funext fun j => hRestore j (A.lower j) (hlo j)
  · exact funext fun j => hRestore j (A.upper j) (hhi j)

end EarlyWallReserve

end ContinuousRectangleTilings
