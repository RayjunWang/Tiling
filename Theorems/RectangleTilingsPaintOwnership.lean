import Theorems.RectangleTilingsGreedyMarkers
import Theorems.RectangleTilingsStrongIrreducibility

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem mem_greedyMarkerStage_congr {d R k : ℕ} {c c' : Site d → ℕ} (u : Site d)
    (h : ∀ v, CoordinateDistLE (k * R) v u → c v = c' v) :
    u ∈ greedyMarkerStage R c k ↔ u ∈ greedyMarkerStage R c' k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have hr : R ≤ (k + 1) * R := by rw [Nat.succ_mul]; omega
    have hprev : k * R ≤ (k + 1) * R := Nat.mul_le_mul_right R (Nat.le_succ k)
    have hself := h u ((CoordinateDistLE.refl R u).mono hr)
    have hu := ih u (fun v hv => h v (hv.mono hprev))
    have hnear (v : Site d) (hv : CoordinateDistLE R v u) :
        v ∈ greedyMarkerStage R c k ↔ v ∈ greedyMarkerStage R c' k :=
      ih v (fun t ht => h t (by simpa only [Nat.succ_mul] using ht.triangle hv))
    change (u ∈ greedyMarkerStage R c k ∨
        (c u = k ∧ ∀ v ∈ greedyMarkerStage R c k, ¬ CoordinateDistLE R v u)) ↔
      (u ∈ greedyMarkerStage R c' k ∨
        (c' u = k ∧ ∀ v ∈ greedyMarkerStage R c' k, ¬ CoordinateDistLE R v u))
    rw [hu, hself]
    constructor
    · rintro (he | ⟨hc, hno⟩)
      · exact Or.inl he
      · refine Or.inr ⟨hc, ?_⟩
        intro v hv hdist
        exact hno v ((hnear v hdist).mpr hv) hdist
    · rintro (he | ⟨hc, hno⟩)
      · exact Or.inl he
      · refine Or.inr ⟨hc, ?_⟩
        intro v hv hdist
        exact hno v ((hnear v hdist).mp hv) hdist

/-- Give a site to a covering marker of least color. -/
def PaintOwns {d : ℕ} (R n : ℕ) (c : Site d → ℕ) (u s : Site d) : Prop :=
  s ∈ greedyMarkerStage R c n ∧ CoordinateDistLE R s u ∧
    ∀ t ∈ greedyMarkerStage R c n, CoordinateDistLE R t u → c s ≤ c t

theorem existsUnique_paintOwner {d R n : ℕ} {c : Site d → ℕ}
    (hc : ProperLatticeColoring (2 * R) c) (hn : ∀ s, c s < n) (u : Site d) :
    ∃! s, PaintOwns R n c u s := by
  let chart := markerChart (greedyMarkerStage R c n) R u
  have hne : chart.Nonempty := by
    obtain ⟨s, hs, hsu⟩ := greedyMarkerStage_syndetic c hn u
    exact ⟨s, mem_markerChart.mpr ⟨hs, hsu⟩⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image chart c hne
  obtain ⟨hsm, hsu⟩ := mem_markerChart.mp hs
  refine ⟨s, ⟨hsm, hsu, fun t ht htu => hmin t (mem_markerChart.mpr ⟨ht, htu⟩)⟩, ?_⟩
  intro t ht
  by_contra hne
  have heq : c t = c s := Nat.le_antisymm (ht.2.2 s hsm hsu)
    (hmin t (mem_markerChart.mpr ⟨ht.1, ht.2.1⟩))
  have hnear : CoordinateDistLE (2 * R) t s :=
    (ht.2.1.triangle hsu.symm).mono (by omega)
  exact hc t s hne hnear heq

private noncomputable def chooseUniqueMarker {d : ℕ} (P : Site d → Prop) (u : Site d) :
    Site d := by
  classical
  exact if h : ∃! s, P s then h.exists.choose else u

/-- For arbitrary input the fallback is the site itself. For proper
bounded inputs the covering marker exists and is unique. -/
noncomputable def paintOwner {d : ℕ} (R n : ℕ) (c : Site d → ℕ) (u : Site d) : Site d :=
  chooseUniqueMarker (PaintOwns R n c u) u

theorem paintOwner_spec {d R n : ℕ} {c : Site d → ℕ}
    (hc : ProperLatticeColoring (2 * R) c) (hn : ∀ s, c s < n) (u : Site d) :
    PaintOwns R n c u (paintOwner R n c u) := by
  have h := existsUnique_paintOwner hc hn u
  simp only [paintOwner, chooseUniqueMarker, dif_pos h]
  exact h.exists.choose_spec

theorem paintOwns_congr {d R n : ℕ} {c c' : Site d → ℕ} (u s : Site d)
    (h : ∀ v, CoordinateDistLE ((n + 1) * R) v u → c v = c' v) :
    PaintOwns R n c u s ↔ PaintOwns R n c' u s := by
  have he (t : Site d) (ht : CoordinateDistLE R t u) :
      t ∈ greedyMarkerStage R c n ↔ t ∈ greedyMarkerStage R c' n :=
    mem_greedyMarkerStage_congr t (fun v hv => h v (by
      simpa only [Nat.succ_mul] using hv.triangle ht))
  have hr : R ≤ (n + 1) * R := by rw [Nat.succ_mul]; omega
  constructor
  · rintro ⟨hs, hsu, hmin⟩
    refine ⟨(he s hsu).mp hs, hsu, ?_⟩
    intro t ht htu
    rw [← h s (hsu.mono hr), ← h t (htu.mono hr)]
    exact hmin t ((he t htu).mpr ht) htu
  · rintro ⟨hs, hsu, hmin⟩
    refine ⟨(he s hsu).mpr hs, hsu, ?_⟩
    intro t ht htu
    rw [h s (hsu.mono hr), h t (htu.mono hr)]
    exact hmin t ((he t htu).mp ht) htu

theorem paintOwner_congr {d R n : ℕ} {c c' : Site d → ℕ} (u : Site d)
    (h : ∀ v, CoordinateDistLE ((n + 1) * R) v u → c v = c' v) :
    paintOwner R n c u = paintOwner R n c' u := by
  classical
  have he : PaintOwns R n c u = PaintOwns R n c' u :=
    funext fun s => propext (paintOwns_congr u s h)
  exact congrArg (fun P => chooseUniqueMarker P u) he

end ContinuousRectangleTilings
