import Definitions.Def_ContinuousRectangleTilings20261201
import Mathlib.Topology.Compactness.Compact

/-!
# Compact limits of stages with finite shift witnesses

The intersection of closed tails is a compact invariant set. Eventual
finite witnesses against each shift put that intersection in the free part.
A root legality test open in the product space then holds on every
sufficiently late stage if it holds on the intersection.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- The closure of the union of the stages with index at least `N`. -/
def closedStageTail {A : Type*} [TopologicalSpace A] (U : ℕ → Set A) (N : ℕ) : Set A :=
  closure (⋃ m : ℕ, ⋃ _ : N ≤ m, U m)

/-- The configurations that belong to every closed tail. -/
def stageTailCluster {A : Type*} [TopologicalSpace A] (U : ℕ → Set A) : Set A :=
  ⋂ N, closedStageTail U N

theorem subset_closedStageTail {A : Type*} [TopologicalSpace A] (U : ℕ → Set A)
    {N m : ℕ} (hNm : N ≤ m) : U m ⊆ closedStageTail U N := by
  intro x hx
  exact subset_closure (Set.mem_iUnion₂.mpr ⟨m, hNm, hx⟩)

theorem closedStageTail_antitone {A : Type*} [TopologicalSpace A] (U : ℕ → Set A) :
    Antitone (closedStageTail U) := by
  intro N M hNM
  apply closure_mono
  intro x hx
  obtain ⟨m, hMm, hxm⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨m, hNM.trans hMm, hxm⟩

theorem isClosed_closedStageTail {A : Type*} [TopologicalSpace A] (U : ℕ → Set A) (N : ℕ) :
    IsClosed (closedStageTail U N) := isClosed_closure

theorem isCompact_stageTailCluster {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (U : ℕ → Set A) : IsCompact (stageTailCluster U) :=
  (isClosed_iInter fun N => isClosed_closedStageTail U N).isCompact

theorem stageTailCluster_nonempty {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (U : ℕ → Set A) (hU : ∀ m, (U m).Nonempty) : (stageTailCluster U).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (closedStageTail U)
  · intro N
    exact closedStageTail_antitone U (Nat.le_succ N)
  · intro N
    exact (hU N).mono (subset_closedStageTail U le_rfl)
  · exact (isClosed_closedStageTail U 0).isCompact
  · exact isClosed_closedStageTail U

theorem mapsTo_stageTailCluster {A : Type*} [TopologicalSpace A] (U : ℕ → Set A)
    {f : A → A} (hf : Continuous f) (hU : ∀ m, Set.MapsTo f (U m) (U m)) :
    Set.MapsTo f (stageTailCluster U) (stageTailCluster U) := by
  intro x hx
  apply Set.mem_iInter.mpr
  intro N
  have htail : Set.MapsTo f (⋃ m : ℕ, ⋃ _ : N ≤ m, U m) (⋃ m : ℕ, ⋃ _ : N ≤ m, U m) := by
    intro y hy
    obtain ⟨m, hm, hym⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_iUnion₂.mpr ⟨m, hm, hU m hym⟩
  exact htail.closure hf (Set.mem_iInter.mp hx N)

theorem mapsTo_shift_stageTailCluster {d : ℕ} (U : ℕ → Set (Site d → Bool))
    (hU : ∀ m g, Set.MapsTo (shift g) (U m) (U m)) (g : Site d) :
    Set.MapsTo (shift g) (stageTailCluster U) (stageTailCluster U) := by
  apply mapsTo_stageTailCluster U
  · exact continuous_pi (fun u => continuous_apply (u - g))
  · exact fun m => hU m g

/-- A finite disagreement test survives taking closures. If each nonzero
shift has such a test on an entire tail, the cluster consists of free points. -/
theorem stageTailCluster_subset_free_of_finite_separation {d : ℕ}
    (U : ℕ → Set (Site d → Bool))
    (hsep : ∀ g : Site d, g ≠ 0 → ∃ (W : Finset (Site d)) (N : ℕ),
      ∀ m ≥ N, ∀ x ∈ U m, ∃ w ∈ W, x (w - g) ≠ x w) :
    stageTailCluster U ⊆ {x | IsFree x} := by
  intro y hy g hg
  by_contra hne
  obtain ⟨W, N, hW⟩ := hsep g hne
  let test (w : Site d) : Set (Site d → Bool) := {z | z (w - g) ≠ z w}
  have hclosed (w : Site d) : IsClosed (test w) := by
    have hpair : Continuous (fun z : Site d → Bool => (z (w - g), z w)) :=
      (continuous_apply (w - g)).prodMk (continuous_apply w)
    exact (isClosed_discrete {uv : Bool × Bool | uv.1 ≠ uv.2}).preimage hpair
  have hsubset : (⋃ m : ℕ, ⋃ _ : N ≤ m, U m) ⊆ ⋃ w ∈ W, test w := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨w, hw, hdiff⟩ := hW m hm x hxm
    exact Set.mem_iUnion₂.mpr ⟨w, hw, hdiff⟩
  have htail : y ∈ closedStageTail U N := Set.mem_iInter.mp hy N
  have hyTest := closure_minimal hsubset (isClosed_biUnion_finset fun w _ => hclosed w) htail
  obtain ⟨w, _, hdiff⟩ := Set.mem_iUnion₂.mp hyTest
  exact hdiff (congrFun hg w)

/-- Every open neighborhood of the cluster contains a whole closed tail. -/
theorem exists_closedStageTail_subset_of_isOpen {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (U : ℕ → Set A) {V : Set A} (hV : IsOpen V) (hsub : stageTailCluster U ⊆ V) :
    ∃ N, closedStageTail U N ⊆ V := by
  classical
  by_contra h
  let bad (N : ℕ) := closedStageTail U N ∩ Vᶜ
  have hnonempty (N : ℕ) : (bad N).Nonempty := by
    by_contra hempty
    apply h
    refine ⟨N, ?_⟩
    intro x hx
    by_contra hxV
    exact hempty ⟨x, hx, hxV⟩
  have hclosed (N : ℕ) : IsClosed (bad N) :=
    (isClosed_closedStageTail U N).inter hV.isClosed_compl
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed bad
    (fun N y hy => ⟨closedStageTail_antitone U (Nat.le_succ N) hy.1, hy.2⟩)
    hnonempty (hclosed 0).isCompact hclosed
  have hxStages (N : ℕ) : x ∈ bad N := Set.mem_iInter.mp hx N
  exact (hxStages 0).2 (hsub (Set.mem_iInter.mpr fun N => (hxStages N).1))

theorem eventually_stage_subset_of_isOpen {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (U : ℕ → Set A) {V : Set A} (hV : IsOpen V) (hsub : stageTailCluster U ⊆ V) :
    ∃ N, ∀ m ≥ N, U m ⊆ V := by
  obtain ⟨N, hN⟩ := exists_closedStageTail_subset_of_isOpen U hV hsub
  exact ⟨N, fun _ hm => (subset_closedStageTail U hm).trans hN⟩

/-- A sequence of nonempty invariant stages with eventual finite separation
has a nonempty compact free invariant cluster that controls open root tests. -/
theorem exists_compact_free_stageTailCluster {d : ℕ} (U : ℕ → Set (Site d → Bool))
    (hne : ∀ m, (U m).Nonempty)
    (hshift : ∀ m g, Set.MapsTo (shift g) (U m) (U m))
    (hsep : ∀ g : Site d, g ≠ 0 → ∃ (W : Finset (Site d)) (N : ℕ),
      ∀ m ≥ N, ∀ x ∈ U m, ∃ w ∈ W, x (w - g) ≠ x w) :
    ∃ K : Set (Site d → Bool), K.Nonempty ∧ IsCompact K ∧
      (∀ g, Set.MapsTo (shift g) K K) ∧ K ⊆ {x | IsFree x} ∧
      ∀ V : Set (Site d → Bool), IsOpen V → K ⊆ V → ∃ N, ∀ m ≥ N, U m ⊆ V := by
  exact ⟨stageTailCluster U, stageTailCluster_nonempty U hne, isCompact_stageTailCluster U,
    mapsTo_shift_stageTailCluster U hshift, stageTailCluster_subset_free_of_finite_separation U hsep,
    fun _ hV hsub => eventually_stage_subset_of_isOpen U hV hsub⟩

end ContinuousRectangleTilings
