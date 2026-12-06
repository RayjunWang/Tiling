import Theorems.RectangleTilingsLatticeMarkers
import Mathlib.Topology.Piecewise

/-!
# Finite continuous coloring of marker graphs

The graph is given by finitely many lattice shifts on a clopen vertex set.
A clopen maximal independent set lowers the remaining degree by one, yielding
a continuous coloring with one more color than the specified degree bound.
The degree bound is explicit so that geometric packing bounds may be supplied
without replacing them by the generally larger number of available shifts.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open Set TopologicalSpace Topology

theorem markerSet_subset_of_coverSubset {d : ℕ} (F : Finset (Site d))
    (C : ℕ → Set (FreeBinaryShift d)) {A : Set (FreeBinaryShift d)}
    (hC : ∀ n, C n ⊆ A) : markerSet F C ⊆ A := by
  have hstage : ∀ n, markerStage F C n ⊆ A := by
    intro n
    induction n with
    | zero => exact empty_subset A
    | succ n ih =>
      intro x hx
      rcases hx with hx | hx
      · exact ih hx
      · exact hC n hx.1
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact hstage n hn

theorem markerSet_saturates_on {d : ℕ} (F : Finset (Site d)) (hFzero : 0 ∈ F)
    (C : ℕ → Set (FreeBinaryShift d)) {A : Set (FreeBinaryShift d)}
    (hcover : ∀ x ∈ A, ∃ n, x ∈ C n) :
    ∀ x ∈ A, ∃ g ∈ F, shiftFree g x ∈ markerSet F C := by
  intro x hxA
  obtain ⟨n, hn⟩ := hcover x hxA
  by_cases hx : x ∈ markerSaturation F (markerStage F C n)
  · obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp hx
    exact ⟨g, hg, mem_iUnion.mpr ⟨n, hxg⟩⟩
  · have hnew : x ∈ markerStage F C (n + 1) := Or.inr ⟨hn, hx⟩
    refine ⟨0, hFzero, ?_⟩
    simpa only [marker_shiftFree_zero] using
      (mem_iUnion.mpr ⟨n + 1, hnew⟩ : x ∈ markerSet F C)

/-- A clopen vertex set has a clopen maximal independent subset for a finite
symmetric family of free lattice shifts. -/
theorem exists_relative_clopen_marker {d : ℕ} (F : Finset (Site d)) (hFzero : 0 ∈ F)
    (hFsymm : ∀ g ∈ F, -g ∈ F) (A : Set (FreeBinaryShift d)) (hA : IsClopen A) :
    ∃ M : Set (FreeBinaryShift d), IsClopen M ∧ M ⊆ A ∧ ShiftIndependent F M ∧
      ∀ x ∈ A, ∃ g ∈ F, shiftFree g x ∈ M := by
  classical
  obtain ⟨C, hCclopen, hCind, hCcover⟩ := exists_countable_clopen_independent_cover F
  let D : ℕ → Set (FreeBinaryShift d) := fun n => C n ∩ A
  have hDclopen (n : ℕ) : IsClopen (D n) := (hCclopen n).inter hA
  have hDind (n : ℕ) : ShiftIndependent F (D n) := by
    intro g hg hgne x hx hshift
    exact hCind n g hg hgne x hx.1 hshift.1
  have hDcover : ∀ x ∈ A, ∃ n, x ∈ D n := by
    intro x hxA
    obtain ⟨n, hn⟩ := hCcover x
    exact ⟨n, hn, hxA⟩
  let M := markerSet F D
  have hMopen : IsOpen M := isOpen_markerSet F D hDclopen
  have hMsub : M ⊆ A := markerSet_subset_of_coverSubset F D (fun _ _ hx => hx.2)
  have hMind : ShiftIndependent F M := independent_markerSet F hFsymm D hDind
  have hMcover : ∀ x ∈ A, ∃ g ∈ F, shiftFree g x ∈ M :=
    markerSet_saturates_on F hFzero D hDcover
  have hcomp : Mᶜ = Aᶜ ∪ ⋃ g ∈ F.erase 0, shiftFree g ⁻¹' M := by
    ext x
    constructor
    · intro hxM
      by_cases hxA : x ∈ A
      · obtain ⟨g, hg, hxg⟩ := hMcover x hxA
        have hgne : g ≠ 0 := by
          rintro rfl
          exact hxM (by simpa only [marker_shiftFree_zero] using hxg)
        exact Or.inr (mem_iUnion₂.mpr ⟨g, Finset.mem_erase.mpr ⟨hgne, hg⟩, hxg⟩)
      · exact Or.inl hxA
    · intro hx hxM
      rcases hx with hxA | hx
      · exact hxA (hMsub hxM)
      · obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp hx
        exact hMind g (Finset.mem_erase.mp hg).2 (Finset.mem_erase.mp hg).1 x hxM hxg
  have hMcompopen : IsOpen Mᶜ := by
    rw [hcomp]
    exact hA.compl.isOpen.union
      (isOpen_biUnion (fun g _ => hMopen.preimage (continuous_marker_shiftFree g)))
  exact ⟨M, ⟨isOpen_compl_iff.mp hMcompopen, hMopen⟩, hMsub, hMind, hMcover⟩

/-- Nonzero shifts in `F` that take a vertex to another vertex of `A`. -/
def markerNeighbors {d : ℕ} (F : Finset (Site d)) (A : Set (FreeBinaryShift d))
    (x : FreeBinaryShift d) : Finset (Site d) := by
  classical
  exact F.filter (fun g => g ≠ 0 ∧ shiftFree g x ∈ A)

@[simp] theorem mem_markerNeighbors {d : ℕ} (F : Finset (Site d))
    (A : Set (FreeBinaryShift d)) (x : FreeBinaryShift d) (g : Site d) :
    g ∈ markerNeighbors F A x ↔ g ∈ F ∧ g ≠ 0 ∧ shiftFree g x ∈ A := by
  classical
  simp [markerNeighbors]

def MarkerDegreeBound {d : ℕ} (F : Finset (Site d)) (A : Set (FreeBinaryShift d))
    (K : ℕ) : Prop := ∀ x ∈ A, (markerNeighbors F A x).card ≤ K

theorem markerDegreeBound_card {d : ℕ} (F : Finset (Site d)) (A : Set (FreeBinaryShift d)) :
    MarkerDegreeBound F A F.card := by
  classical
  intro x _
  exact Finset.card_filter_le _ _

theorem markerDegreeBound_diff {d K : ℕ} {F : Finset (Site d)}
    {A M : Set (FreeBinaryShift d)} (hMsub : M ⊆ A)
    (hMcover : ∀ x ∈ A, ∃ g ∈ F, shiftFree g x ∈ M)
    (hdegree : MarkerDegreeBound F A (K + 1)) : MarkerDegreeBound F (A \ M) K := by
  classical
  intro x hx
  obtain ⟨g, hg, hxg⟩ := hMcover x hx.1
  have hgne : g ≠ 0 := by
    rintro rfl
    exact hx.2 (by simpa only [marker_shiftFree_zero] using hxg)
  have hgA : g ∈ markerNeighbors F A x :=
    (mem_markerNeighbors F A x g).mpr ⟨hg, hgne, hMsub hxg⟩
  have hgnot : g ∉ markerNeighbors F (A \ M) x := by
    intro h
    exact ((mem_markerNeighbors F (A \ M) x g).mp h).2.2.2 hxg
  have hsubset : markerNeighbors F (A \ M) x ⊆ markerNeighbors F A x := by
    intro h hh
    obtain ⟨hhF, hh0, hhA, _⟩ := (mem_markerNeighbors F (A \ M) x h).mp hh
    exact (mem_markerNeighbors F A x h).mpr ⟨hhF, hh0, hhA⟩
  have hstrict : markerNeighbors F (A \ M) x ⊂ markerNeighbors F A x :=
    ⟨hsubset, fun hback => hgnot (hback hgA)⟩
  have hlt := Finset.card_lt_card hstrict
  have hbound := hdegree x hx.1
  omega

def ProperMarkerColoring {d : ℕ} {N : ℕ} (F : Finset (Site d))
    (A : Set (FreeBinaryShift d)) (c : FreeBinaryShift d → Fin N) : Prop :=
  ∀ g ∈ F, g ≠ 0 → ∀ x ∈ A, shiftFree g x ∈ A → c (shiftFree g x) ≠ c x

/-- A degree-`K` finite-shift graph on a clopen vertex set has a continuous
proper coloring by `K+1` colors, extended continuously to the ambient space. -/
theorem exists_continuous_marker_coloring {d : ℕ} (F : Finset (Site d)) (hFzero : 0 ∈ F)
    (hFsymm : ∀ g ∈ F, -g ∈ F) (K : ℕ) :
    ∀ A : Set (FreeBinaryShift d), IsClopen A → MarkerDegreeBound F A K →
      ∃ c : FreeBinaryShift d → Fin (K + 1), Continuous c ∧ ProperMarkerColoring F A c := by
  classical
  induction K with
  | zero =>
    intro A _ hdegree
    refine ⟨fun _ => 0, continuous_const, ?_⟩
    intro g hg hgne x hxA hxgA
    have hmem : g ∈ markerNeighbors F A x :=
      (mem_markerNeighbors F A x g).mpr ⟨hg, hgne, hxgA⟩
    have hpos : 0 < (markerNeighbors F A x).card := Finset.card_pos.mpr ⟨g, hmem⟩
    have hbound := hdegree x hxA
    omega
  | succ K ih =>
    intro A hA hdegree
    obtain ⟨M, hM, hMsub, hMind, hMcover⟩ := exists_relative_clopen_marker F hFzero hFsymm A hA
    obtain ⟨c, hc, hproper⟩ := ih (A \ M) (hA.diff hM)
      (markerDegreeBound_diff hMsub hMcover hdegree)
    let cnew : FreeBinaryShift d → Fin (K + 1 + 1) :=
      fun x => if x ∈ M then 0 else (c x).succ
    have hsucc : Continuous (fun x => (c x).succ) :=
      (continuous_of_discreteTopology : Continuous (Fin.succ : Fin (K + 1) → Fin (K + 1 + 1))).comp hc
    have hcnew : Continuous cnew := by
      apply Continuous.if _ continuous_const hsucc
      intro x hx
      change x ∈ frontier M at hx
      rw [hM.frontier_eq] at hx
      exact False.elim hx
    refine ⟨cnew, hcnew, ?_⟩
    intro g hg hgne x hxA hxgA
    by_cases hxM : x ∈ M
    · have hxgM : shiftFree g x ∉ M := hMind g hg hgne x hxM
      simp only [cnew, if_pos hxM, if_neg hxgM, ne_eq, Fin.succ_ne_zero, not_false_eq_true]
    · by_cases hxgM : shiftFree g x ∈ M
      · simpa only [cnew, if_neg hxM, if_pos hxgM] using (Fin.succ_ne_zero (c x)).symm
      · have h := hproper g hg hgne x ⟨hxA, hxM⟩ ⟨hxgA, hxgM⟩
        simpa only [cnew, if_neg hxM, if_neg hxgM, ne_eq, Fin.succ_inj] using h

/-- The always-available bound by the number of shifts gives a finite
continuous coloring without any geometric packing premise. -/
theorem exists_finite_marker_coloring {d : ℕ} (F : Finset (Site d)) (hFzero : 0 ∈ F)
    (hFsymm : ∀ g ∈ F, -g ∈ F) (A : Set (FreeBinaryShift d)) (hA : IsClopen A) :
    ∃ c : FreeBinaryShift d → Fin (F.card + 1), Continuous c ∧ ProperMarkerColoring F A c :=
  exists_continuous_marker_coloring F hFzero hFsymm F.card A hA (markerDegreeBound_card F A)

/-- Transport a color at the orbit origin to every lattice position. -/
def markerColorConfiguration {d N : ℕ} (c : FreeBinaryShift d → Fin N)
    (x : FreeBinaryShift d) : Site d → Fin N := fun u => c (shiftFree (-u) x)

theorem continuous_markerColorConfiguration {d N : ℕ} {c : FreeBinaryShift d → Fin N}
    (hc : Continuous c) : Continuous (markerColorConfiguration c) := by
  exact continuous_pi (fun u => hc.comp (continuous_marker_shiftFree (-u)))

theorem markerColorConfiguration_equivariant {d N : ℕ} (c : FreeBinaryShift d → Fin N)
    (g : Site d) (x : FreeBinaryShift d) :
    markerColorConfiguration c (shiftFree g x) = shift g (markerColorConfiguration c x) := by
  funext u
  have heq : -u + g = -(u - g) := by abel
  simp only [markerColorConfiguration, shift, marker_shiftFree_add, heq]

theorem markerColorConfiguration_proper {d N : ℕ} {F : Finset (Site d)}
    {A : Set (FreeBinaryShift d)} {c : FreeBinaryShift d → Fin N}
    (hc : ProperMarkerColoring F A c) (x : FreeBinaryShift d) (a b : Site d)
    (ha : a ∈ markerPositions A x) (hb : b ∈ markerPositions A x)
    (hab : a ≠ b) (hnear : a - b ∈ F) :
    markerColorConfiguration c x a ≠ markerColorConfiguration c x b := by
  have heq : (a - b) + -a = -b := by abel
  have hy : shiftFree (a - b) (shiftFree (-a) x) ∈ A := by
    rw [marker_shiftFree_add, heq]
    exact hb
  have h := hc (a - b) hnear (sub_ne_zero.mpr hab) (shiftFree (-a) x) ha hy
  rw [marker_shiftFree_add, heq] at h
  exact h.symm

/-- The finite proper coloring is continuous and equivariant when read in
orbit coordinates, and separates every pair of adjacent marker positions. -/
theorem exists_equivariant_marker_coloring {d : ℕ} (F : Finset (Site d)) (hFzero : 0 ∈ F)
    (hFsymm : ∀ g ∈ F, -g ∈ F) (K : ℕ)
    (A : Set (FreeBinaryShift d)) (hA : IsClopen A) (hdegree : MarkerDegreeBound F A K) :
    ∃ c : FreeBinaryShift d → (Site d → Fin (K + 1)), Continuous c ∧
      (∀ g x, c (shiftFree g x) = shift g (c x)) ∧
      ∀ x a b, a ∈ markerPositions A x → b ∈ markerPositions A x →
        a ≠ b → a - b ∈ F → c x a ≠ c x b := by
  obtain ⟨c, hc, hproper⟩ := exists_continuous_marker_coloring F hFzero hFsymm K A hA hdegree
  exact ⟨markerColorConfiguration c, continuous_markerColorConfiguration hc,
    markerColorConfiguration_equivariant c, markerColorConfiguration_proper hproper⟩

/-- Coordinate-distance version used by the coarse rectangular construction.
Geometric packing may supply `K` independently of the scale `S`. -/
theorem exists_equivariant_lattice_marker_coloring {d : ℕ} (S K : ℕ)
    (A : Set (FreeBinaryShift d)) (hA : IsClopen A)
    (hdegree : MarkerDegreeBound (latticeCube d S) A K) :
    ∃ c : FreeBinaryShift d → (Site d → Fin (K + 1)), Continuous c ∧
      (∀ g x, c (shiftFree g x) = shift g (c x)) ∧
      ∀ x a b, a ∈ markerPositions A x → b ∈ markerPositions A x →
        a ≠ b → CoordinateDistLE S a b → c x a ≠ c x b := by
  obtain ⟨c, hc, heq, hproper⟩ := exists_equivariant_marker_coloring (latticeCube d S)
    (zero_mem_latticeCube d S) (fun _ hg => neg_mem_latticeCube hg) K A hA hdegree
  exact ⟨c, hc, heq, fun x a b ha hb hab hnear =>
    hproper x a b ha hb hab ((coordinateDistLE_iff_sub_mem_cube a b).mp hnear)⟩

end ContinuousRectangleTilings
