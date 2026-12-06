import Theorems.RectangleTilingsLocallyFiniteCover

/-!
# Greedy lattice markers from finitely many proper colors

At stage k all color-k sites having no earlier marker within radius R are
added simultaneously. Properness prevents collisions within one stage.
After every color has been considered the markers are separated and
syndetic. The construction is defined on arbitrary lattice colorings.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

def ProperLatticeColoring {d : ℕ} (R : ℕ) (c : Site d → ℕ) : Prop :=
  ∀ a b : Site d, a ≠ b → CoordinateDistLE R a b → c a ≠ c b

def greedyMarkerStage {d : ℕ} (R : ℕ) (c : Site d → ℕ) : ℕ → Set (Site d)
  | 0 => ∅
  | k + 1 => greedyMarkerStage R c k ∪
      {u | c u = k ∧ ∀ v ∈ greedyMarkerStage R c k, ¬ CoordinateDistLE R v u}

theorem greedyMarkerStage_mono {d : ℕ} (R : ℕ) (c : Site d → ℕ) :
    Monotone (greedyMarkerStage R c) := by
  apply monotone_nat_of_le_succ
  intro k u hu
  exact Or.inl hu

theorem greedyMarkerStage_separated {d R : ℕ} {c : Site d → ℕ}
    (hc : ProperLatticeColoring R c) (k : ℕ) :
    LatticeSeparated R (greedyMarkerStage R c k) := by
  induction k with
  | zero => intro a ha; exact False.elim ha
  | succ k ih =>
      intro a ha b hb hab hclose
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact ih a ha b hb hab hclose
      · exact hb.2 a ha hclose
      · exact ha.2 b hb hclose.symm
      · exact hc a b hab hclose (ha.1.trans hb.1.symm)

theorem greedyMarkerStage_covers_colors {d R : ℕ} (c : Site d → ℕ) (k : ℕ) :
    ∀ u : Site d, c u < k →
      ∃ v ∈ greedyMarkerStage R c k, CoordinateDistLE R v u := by
  classical
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
      intro u hu
      by_cases hlt : c u < k
      · obtain ⟨v, hv, hd⟩ := ih u hlt
        exact ⟨v, Or.inl hv, hd⟩
      · have hcol : c u = k := by omega
        by_cases hblocked : ∃ v ∈ greedyMarkerStage R c k, CoordinateDistLE R v u
        · obtain ⟨v, hv, hd⟩ := hblocked
          exact ⟨v, Or.inl hv, hd⟩
        · refine ⟨u, Or.inr ⟨hcol, ?_⟩, CoordinateDistLE.refl R u⟩
          intro v hv hd
          exact hblocked ⟨v, hv, hd⟩

theorem greedyMarkerStage_syndetic {d R n : ℕ} (c : Site d → ℕ)
    (hbound : ∀ u, c u < n) : LatticeSyndetic R (greedyMarkerStage R c n) := by
  intro u
  exact greedyMarkerStage_covers_colors c n u (hbound u)

theorem greedyMarkerStage_separated_syndetic {d R n : ℕ} (c : Site d → ℕ)
    (hproper : ProperLatticeColoring R c) (hbound : ∀ u, c u < n) :
    LatticeSeparated R (greedyMarkerStage R c n) ∧
      LatticeSyndetic R (greedyMarkerStage R c n) :=
  ⟨greedyMarkerStage_separated hproper n, greedyMarkerStage_syndetic c hbound⟩

private theorem greedy_distance_translate {d R : ℕ} (g a b : Site d) :
    CoordinateDistLE R (a - g) (b - g) ↔ CoordinateDistLE R a b := by
  simp only [CoordinateDistLE, Pi.sub_apply, sub_sub_sub_cancel_right]

/-- Translation covariance holds for every coloring, before any properness
or finite-color hypotheses are imposed. -/
theorem mem_greedyMarkerStage_shift {d R : ℕ} (c : Site d → ℕ)
    (g : Site d) (k : ℕ) (u : Site d) :
    u ∈ greedyMarkerStage R (shift g c) k ↔ u - g ∈ greedyMarkerStage R c k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
      change (u ∈ greedyMarkerStage R (shift g c) k ∨
        (c (u - g) = k ∧ ∀ v ∈ greedyMarkerStage R (shift g c) k,
          ¬ CoordinateDistLE R v u)) ↔
        (u - g ∈ greedyMarkerStage R c k ∨
        (c (u - g) = k ∧ ∀ v ∈ greedyMarkerStage R c k,
          ¬ CoordinateDistLE R v (u - g)))
      rw [ih]
      constructor
      · rintro (hu | ⟨hcol, hnone⟩)
        · exact Or.inl hu
        · refine Or.inr ⟨hcol, ?_⟩
          intro v hv hd
          have hvg : v + g ∈ greedyMarkerStage R (shift g c) k :=
            (ih (v + g)).mpr (by simpa only [add_sub_cancel_right] using hv)
          apply hnone (v + g) hvg
          exact (greedy_distance_translate g (v + g) u).mp
            (by simpa only [add_sub_cancel_right] using hd)
      · rintro (hu | ⟨hcol, hnone⟩)
        · exact Or.inl hu
        · refine Or.inr ⟨hcol, ?_⟩
          intro v hv hd
          exact hnone (v - g) ((ih v).mp hv) ((greedy_distance_translate g v u).mpr hd)

end ContinuousRectangleTilings
