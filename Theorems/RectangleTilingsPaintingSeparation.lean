import Theorems.RectangleTilingsPainting

/-!
# Eventual shift witnesses for painted marker configurations

A bounded chart contains all markers that can cover an inner cube. By
avoiding their coordinate endpoints we find a cube with constant ownership,
where the painted configuration is a translate of the seed.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- When the marker scale is large, a cube of radius `L` with a bounded
center lies entirely in one ownership region. -/
theorem exists_paintOwner_constant_on_cube {d R n : ℕ} {c : Site d → ℕ}
    (hc : ProperLatticeColoring (2 * R) c) (hn : ∀ s, c s < n) (L : ℕ)
    (hR : 2 * 5 ^ d * (2 * L + 1) + L ≤ R) :
    ∃ t : Site d, CoordinateDistLE (2 * 5 ^ d * (2 * L + 1)) t 0 ∧
      ∀ u, CoordinateDistLE L u t → paintOwner R n c u = paintOwner R n c t := by
  classical
  let room := 2 * 5 ^ d * (2 * L + 1)
  let S := room + L
  let markers := greedyMarkerStage R c n
  let centers := markerChart markers (R + S) (0 : Site d)
  let levels (i : Fin d) : Finset ℤ :=
    centers.biUnion fun s => {s i - (R : ℤ), s i + (R : ℤ)}
  have hS : S ≤ R := hR
  have hmarkerSep : LatticeSeparated R markers :=
    greedyMarkerStage_separated (fun a b hab h => hc a b hab (h.mono (by omega))) n
  have hcenter (s : Site d) (hs : s ∈ centers) : s ∈ markers ∧ CoordinateDistLE (R + S) s 0 :=
    (mem_markerChart (markers := markers) (R := R + S) (center := 0) (s := s)).mp hs
  have hcenterCard : centers.card ≤ 5 ^ d := by
    apply card_le_of_separated_in_cube (R := R) (K := 2) centers (0 : Site d)
    · intro a ha b hb hab
      exact hmarkerSep a (hcenter a ha).1 b (hcenter b hb).1 hab
    · intro a ha
      exact (hcenter a ha).2.mono (by omega)
  have hlevelCard (i : Fin d) : (levels i).card ≤ 2 * 5 ^ d := by
    have h : (levels i).card ≤ centers.card * 2 := by
      unfold levels
      apply Finset.card_biUnion_le_card_mul
      intro s _
      exact (Finset.card_insert_le _ _).trans (by simp)
    exact h.trans (by omega)
  have hchoose (i : Fin d) : ∃ z ∈ Finset.Icc (0 : ℤ) (0 + room),
      ∀ a ∈ levels i, (L : ℤ) < |z - a| := by
    apply exists_face_level (levels i) 0 room L
    exact (Nat.mul_le_mul_right (2 * L + 1) (hlevelCard i)).trans_lt (Nat.lt_succ_self room)
  choose t htrange htavoid using hchoose
  have ht : CoordinateDistLE room t 0 := by
    intro i
    have hrange := Finset.mem_Icc.mp (htrange i)
    simp only [Pi.zero_apply, sub_zero, abs_le]
    omega
  have hchart {s u : Site d} (hs : s ∈ markers) (hu : CoordinateDistLE S u 0)
      (hcover : CoordinateDistLE R s u) : s ∈ centers :=
    (mem_markerChart (markers := markers) (R := R + S) (center := 0) (s := s)).mpr
      ⟨hs, hcover.triangle hu⟩
  have hstable {s u : Site d} (hs : s ∈ centers) (hu : CoordinateDistLE L u t) :
      CoordinateDistLE R s u ↔ CoordinateDistLE R s t := by
    have hcoord (i : Fin d) : |s i - u i| ≤ (R : ℤ) ↔ |s i - t i| ≤ (R : ℤ) := by
      have hlo : s i - (R : ℤ) ∈ levels i :=
        Finset.mem_biUnion.mpr ⟨s, hs, by simp⟩
      have hhi : s i + (R : ℤ) ∈ levels i :=
        Finset.mem_biUnion.mpr ⟨s, hs, by simp⟩
      have hlo' := not_le_of_gt (htavoid i _ hlo)
      have hhi' := not_le_of_gt (htavoid i _ hhi)
      rw [abs_le] at hlo' hhi'
      have hdist := abs_le.mp (hu i)
      rw [abs_le, abs_le]
      omega
    exact ⟨fun h i => (hcoord i).mp (h i), fun h i => (hcoord i).mpr (h i)⟩
  refine ⟨t, ht, ?_⟩
  intro u hu
  have huS : CoordinateDistLE S u 0 := (hu.triangle ht).mono (by dsimp [S]; omega)
  have htS : CoordinateDistLE S t 0 := ht.mono (by dsimp [S]; omega)
  let s := paintOwner R n c t
  have hs : PaintOwns R n c t s := paintOwner_spec hc hn t
  have hsChart : s ∈ centers := hchart hs.1 htS hs.2.1
  have hown : PaintOwns R n c u s := by
    refine ⟨hs.1, (hstable hsChart hu).mpr hs.2.1, ?_⟩
    intro v hv hvu
    exact hs.2.2 v hv ((hstable (hchart hv huS hvu) hu).mp hvu)
  exact (existsUnique_paintOwner hc hn u).unique (paintOwner_spec hc hn u) hown

private theorem exists_finite_window_radius {d : ℕ} (V : Finset (Site d)) :
    ∃ L : ℕ, ∀ w ∈ V, CoordinateDistLE L w 0 := by
  let radius (w : Site d) := (Finset.univ : Finset (Fin d)).sup (fun i => (w i).natAbs)
  refine ⟨V.sup radius, ?_⟩
  intro w hw i
  have hcoord : (w i).natAbs ≤ radius w :=
    Finset.le_sup (f := fun j : Fin d => (w j).natAbs) (Finset.mem_univ i)
  have hbound := hcoord.trans (Finset.le_sup hw : radius w ≤ V.sup radius)
  simpa only [Pi.zero_apply, sub_zero, ← Int.natCast_natAbs] using
    (show ((w i).natAbs : ℤ) ≤ ((V.sup radius : ℕ) : ℤ) by exact_mod_cast hbound)

/-- Finite shift witnesses for all translates of a seed become uniform
finite witnesses on all sufficiently late painted stages. -/
theorem paintingStage_eventual_finite_separation {d : ℕ} (h : Site d → Bool)
    (hsep : ∀ g : Site d, g ≠ 0 → ∃ W : Finset (Site d), ∀ a : Site d,
      ∃ w ∈ W, shift a h (w - g) ≠ shift a h w) :
    ∀ g : Site d, g ≠ 0 → ∃ (W : Finset (Site d)) (N : ℕ),
      ∀ R ≥ N, ∀ x ∈ paintingStage h R, ∃ w ∈ W, x (w - g) ≠ x w := by
  classical
  intro g hg
  obtain ⟨W, hW⟩ := hsep g hg
  let offsets := W ∪ W.image (fun w => w - g)
  obtain ⟨L, hL⟩ := exists_finite_window_radius offsets
  let room := 2 * 5 ^ d * (2 * L + 1)
  let S := room + L
  refine ⟨latticeCube d S, S, ?_⟩
  intro R hR x hx
  obtain ⟨c, hc, rfl⟩ := hx
  let owner := paintOwner R (paintColorCount d R) (fun v => (c v).val)
  obtain ⟨t, ht, hconst⟩ := exists_paintOwner_constant_on_cube (paintInputs_proper hc)
    (fun v => (c v).isLt) L hR
  change ∀ u, CoordinateDistLE L u t → owner u = owner t at hconst
  obtain ⟨w, hw, hwitness⟩ := hW (owner t - t)
  have hnear₁ : CoordinateDistLE L (t + w) t := by
    simpa only [add_zero] using
      (CoordinateDistLE.add_left_iff t w 0).mpr (hL w (Finset.mem_union_left _ hw))
  have hnear₂ : CoordinateDistLE L (t + w - g) t := by
    rw [show t + w - g = t + (w - g) by abel]
    simpa only [add_zero] using (CoordinateDistLE.add_left_iff t (w - g) 0).mpr
      (hL (w - g) (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun v => v - g) hw)))
  have hsite : CoordinateDistLE S (t + w) 0 := (hnear₁.triangle ht).mono (by dsimp [S, room]; omega)
  refine ⟨t + w, ?_, ?_⟩
  · simpa only [sub_zero] using (coordinateDistLE_iff_sub_mem_cube (t + w) 0).mp hsite
  · change h (t + w - g - owner (t + w - g)) ≠ h (t + w - owner (t + w))
    rw [hconst _ hnear₂, hconst _ hnear₁]
    rw [show t + w - g - owner t = (w - g) - (owner t - t) by abel,
      show t + w - owner t = w - (owner t - t) by abel]
    exact hwitness

theorem adicPaintingStage_eventual_finite_separation {d : ℕ} :
    ∀ g : Site d, g ≠ 0 → ∃ (W : Finset (Site d)) (N : ℕ),
      ∀ R ≥ N, ∀ x ∈ paintingStage (adicConfiguration 2 (by decide)) R,
        ∃ w ∈ W, x (w - g) ≠ x w :=
  paintingStage_eventual_finite_separation _ (adicConfiguration_finite_separation 2 (by decide))

end ContinuousRectangleTilings
