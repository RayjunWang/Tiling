import Theorems.RectangleTilingsPaintOwnership
import Theorems.RectangleTilingsAdic
import Theorems.RectangleTilingsFaceLevels

set_option autoImplicit false

namespace ContinuousRectangleTilings

private theorem paintDistance_sub_iff {d R : ℕ} (g a b : Site d) :
    CoordinateDistLE R (a - g) (b - g) ↔ CoordinateDistLE R a b := by
  simp only [CoordinateDistLE, Pi.sub_apply, sub_sub_sub_cancel_right]

private theorem paintOwns_shift_iff {d R n : ℕ} (c : Site d → ℕ) (g u s : Site d) :
    PaintOwns R n (shift g c) u s ↔ PaintOwns R n c (u - g) (s - g) := by
  rw [PaintOwns, PaintOwns, mem_greedyMarkerStage_shift, ← paintDistance_sub_iff g s u]
  constructor
  · rintro ⟨hs, hsu, hmin⟩
    refine ⟨hs, hsu, ?_⟩
    intro t ht htu
    have hm : t + g ∈ greedyMarkerStage R (shift g c) n :=
      (mem_greedyMarkerStage_shift c g n (t + g)).mpr (by simpa using ht)
    have hd : CoordinateDistLE R (t + g) u :=
      (paintDistance_sub_iff g (t + g) u).mp (by simpa using htu)
    simpa [shift] using hmin (t + g) hm hd
  · rintro ⟨hs, hsu, hmin⟩
    refine ⟨hs, hsu, ?_⟩
    intro t ht htu
    exact hmin (t - g) ((mem_greedyMarkerStage_shift c g n t).mp ht)
      ((paintDistance_sub_iff g t u).mpr htu)

theorem paintOwner_shift {d R n : ℕ} {c : Site d → ℕ}
    (hc : ProperLatticeColoring (2 * R) c) (hn : ∀ s, c s < n) (g u : Site d) :
    paintOwner R n (shift g c) u = paintOwner R n c (u - g) + g := by
  have hproper : ProperLatticeColoring (2 * R) (shift g c) := by
    intro s t hst hd
    apply hc (s - g) (t - g) _ ((paintDistance_sub_iff g s t).mpr hd)
    intro he
    apply hst
    simpa using congrArg (fun v : Site d => v + g) he
  have hleft := (paintOwns_shift_iff c g u _).mp
    (paintOwner_spec hproper (fun s => hn (s - g)) u)
  have hright := paintOwner_spec hc hn (u - g)
  have he := (existsUnique_paintOwner hc hn (u - g)).unique hleft hright
  rw [← he, sub_add_cancel]

noncomputable def paintNeighbors (d R : ℕ) : Finset (Site d) :=
  (latticeCube d (2 * R)).erase 0

noncomputable def paintColorCount (d R : ℕ) : ℕ := (paintNeighbors d R).card + 1

noncomputable def paintInputs (d R : ℕ) : Set (Site d → Fin (paintColorCount d R)) :=
  properDisplacementColorings (paintNeighbors d R) (paintColorCount d R)

private theorem paintNeighbors_symmetric {d R : ℕ} :
    ∀ g ∈ paintNeighbors d R, -g ∈ paintNeighbors d R := by
  intro g hg
  obtain ⟨h0, hc⟩ := Finset.mem_erase.mp hg
  exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr h0, neg_mem_latticeCube hc⟩

theorem paintInputs_nonempty (d R : ℕ) : (paintInputs d R).Nonempty :=
  properDisplacementColorings_nonempty (by simp [paintNeighbors])
    paintNeighbors_symmetric (Nat.lt_succ_self _)

theorem paintInputs_stronglyIrreducible (d R : ℕ) : StronglyIrreducible (paintInputs d R) :=
  properDisplacementColorings_stronglyIrreducible (by simp [paintNeighbors])
    paintNeighbors_symmetric (Nat.lt_succ_self _)

theorem paintInputs_proper {d R : ℕ} {c : Site d → Fin (paintColorCount d R)}
    (hc : c ∈ paintInputs d R) : ProperLatticeColoring (2 * R) (fun s => (c s).val) := by
  intro u v hne huv heq
  apply hc u (Set.mem_univ _) v (Set.mem_univ _) _
  · exact Fin.ext heq
  · exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne,
      (coordinateDistLE_iff_sub_mem_cube u v).mp huv⟩

/-- At a site owned by the marker s, use the translate of the seed by s. -/
noncomputable def paintedConfiguration {d : ℕ} (R : ℕ) (h : Site d → Bool)
    (c : Site d → Fin (paintColorCount d R)) (u : Site d) : Bool :=
  h (u - paintOwner R (paintColorCount d R) (fun v => (c v).val) u)

theorem paintedConfiguration_shift {d R : ℕ} (h : Site d → Bool)
    {c : Site d → Fin (paintColorCount d R)} (hc : c ∈ paintInputs d R) (g : Site d) :
    paintedConfiguration R h (shift g c) = shift g (paintedConfiguration R h c) := by
  funext u
  have he := paintOwner_shift (paintInputs_proper hc) (fun v => (c v).isLt) g u
  unfold paintedConfiguration
  change h (u - paintOwner R (paintColorCount d R) (shift g (fun v => (c v).val)) u) =
    h (u - g - paintOwner R (paintColorCount d R) (fun v => (c v).val) (u - g))
  rw [he]
  congr 1
  abel

theorem paintedConfiguration_hasBlockWindow {d : ℕ} (R : ℕ) (h : Site d → Bool) :
    HasBlockWindowOn (paintedConfiguration R h) Set.univ
      (latticeCube d ((paintColorCount d R + 1) * R)) := by
  intro u c _ c' _ hc
  unfold paintedConfiguration
  rw [paintOwner_congr u]
  intro v hv
  have hm := (coordinateDistLE_iff_sub_mem_cube v u).mp hv
  have he := hc (v - u) hm
  rw [show u + (v - u) = v by abel] at he
  exact congrArg Fin.val he

noncomputable def paintingStage {d : ℕ} (h : Site d → Bool) (R : ℕ) :
    Set (Site d → Bool) := paintedConfiguration R h '' paintInputs d R

theorem paintingStage_nonempty {d : ℕ} (h : Site d → Bool) (R : ℕ) :
    (paintingStage h R).Nonempty :=
  (paintInputs_nonempty d R).image _

theorem paintingStage_shift {d : ℕ} (h : Site d → Bool) (R : ℕ) (g : Site d) :
    Set.MapsTo (shift g) (paintingStage h R) (paintingStage h R) := by
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨shift g c, shift_mem_properDisplacementColorings hc g,
    paintedConfiguration_shift h hc g⟩

theorem paintingStage_stronglyIrreducible {d : ℕ} (h : Site d → Bool) (R : ℕ) :
    StronglyIrreducible (paintingStage h R) :=
  (paintInputs_stronglyIrreducible d R).image_of_hasBlockWindowOn (fun u x _ y _ =>
    paintedConfiguration_hasBlockWindow R h u x (Set.mem_univ _) y (Set.mem_univ _))

theorem continuous_paintedConfiguration {d : ℕ} (R : ℕ) (h : Site d → Bool) :
    Continuous (paintedConfiguration R h) := by
  classical
  let W := latticeCube d ((paintColorCount d R + 1) * R)
  apply continuous_pi
  intro u
  let C (x : Site d → Fin (paintColorCount d R)) :
      Set (Site d → Fin (paintColorCount d R)) :=
    ⋂ w ∈ W, {y | y (u + w) = x (u + w)}
  have hopen (x : Site d → Fin (paintColorCount d R)) : IsOpen (C x) := by
    apply isOpen_biInter_finset
    intro w _
    change IsOpen ((fun y : Site d → Fin (paintColorCount d R) => y (u + w)) ⁻¹'
      ({x (u + w)} : Set (Fin (paintColorCount d R))))
    exact (isOpen_discrete _).preimage (continuous_apply (u + w))
  have hself (x : Site d → Fin (paintColorCount d R)) : x ∈ C x :=
    Set.mem_iInter₂.mpr fun _ _ => rfl
  have hconst (x y : Site d → Fin (paintColorCount d R)) (hy : y ∈ C x) :
      paintedConfiguration R h x u = paintedConfiguration R h y u :=
    paintedConfiguration_hasBlockWindow R h u x (Set.mem_univ _) y (Set.mem_univ _)
      (fun w hw => (Set.mem_iInter₂.mp hy w hw).symm)
  apply continuous_def.mpr
  intro V _
  have hV : (fun x => paintedConfiguration R h x u) ⁻¹' V =
      ⋃ x ∈ (fun x => paintedConfiguration R h x u) ⁻¹' V, C x := by
    ext y
    constructor
    · intro hy
      exact Set.mem_iUnion₂.mpr ⟨y, hy, hself y⟩
    · intro hy
      obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hy
      change paintedConfiguration R h x u ∈ V at hx
      change paintedConfiguration R h y u ∈ V
      rwa [← hconst x y hxy]
  rw [hV]
  exact isOpen_biUnion fun x _ => hopen x

theorem paintingStage_isCompact {d : ℕ} (h : Site d → Bool) (R : ℕ) :
    IsCompact (paintingStage h R) :=
  (isClosed_properDisplacementColorings (paintNeighbors d R) (paintColorCount d R)).isCompact.image
    (continuous_paintedConfiguration R h)

end ContinuousRectangleTilings
