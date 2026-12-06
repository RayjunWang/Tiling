import Definitions.Def_ContinuousRectangleTilings20261201
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- On a compact space of configurations, a continuous map into a discrete space
    is determined by a single finite set of input coordinates. -/
theorem exists_finite_coordinates_of_compact
    {I A B : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B] {K : Set (I → A)}
    (hK : IsCompact K) (f : K → B) (hf : Continuous f) :
    ∃ W : Finset I, ∀ a b : K, (∀ i ∈ W, a.val i = b.val i) → f a = f b := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set (K × K) := {x | f x.1 ≠ f x.2}
  let U (i : I) : Set (K × K) := {x | x.1.val i ≠ x.2.val i}
  have hS : IsCompact S := by
    have hc : Continuous (fun x : K × K => (f x.1, f x.2)) :=
      (hf.comp continuous_fst).prodMk (hf.comp continuous_snd)
    exact ((isClosed_discrete {z : B × B | z.1 ≠ z.2}).preimage hc).isCompact
  have hU (i : I) : IsOpen (U i) := by
    have hcoord : Continuous (fun a : K => a.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    have hc : Continuous (fun x : K × K => (x.1.val i, x.2.val i)) :=
      (hcoord.comp continuous_fst).prodMk (hcoord.comp continuous_snd)
    exact (isOpen_discrete {z : A × A | z.1 ≠ z.2}).preimage hc
  have hcover : S ⊆ ⋃ i, U i := by
    intro x hx
    by_contra hx'
    have hxeq : x.1 = x.2 := by
      apply Subtype.ext
      funext i
      by_contra h
      exact hx' (Set.mem_iUnion.mpr ⟨i, h⟩)
    exact hx (congrArg f hxeq)
  obtain ⟨W, hW⟩ := hS.elim_finite_subcover U hU hcover
  refine ⟨W, ?_⟩
  intro a b hcoords
  by_contra hfne
  obtain ⟨i, hi, hab⟩ := Set.mem_iUnion₂.mp (hW (show (a, b) ∈ S from hfne))
  exact hab (hcoords i hi)

/-- The closure of all translates in the binary product space. -/
def binaryOrbitClosure {d : ℕ} (x : Site d → Bool) : Set (Site d → Bool) :=
  closure (Set.range (fun g : Site d => shift g x))

theorem isCompact_binaryOrbitClosure {d : ℕ} (x : Site d → Bool) :
    IsCompact (binaryOrbitClosure x) :=
  isClosed_closure.isCompact

/-- A neighborhood of coordinates that distinguishes every translate from its
    g-shift also distinguishes each member of the orbit closure. -/
theorem binaryOrbitClosure_subset_free_of_finite_separation {d : ℕ}
    (x : Site d → Bool)
    (hsep : ∀ g : Site d, g ≠ 0 → ∃ W : Finset (Site d),
      ∀ t : Site d, ∃ w ∈ W, shift t x (w - g) ≠ shift t x w) :
    binaryOrbitClosure x ⊆ {y | IsFree y} := by
  intro y hy g hg
  by_contra hne
  obtain ⟨W, hW⟩ := hsep g hne
  let U (w : Site d) : Set (Site d → Bool) := {z | z (w - g) ≠ z w}
  have hclosed (w : Site d) : IsClosed (U w) := by
    have hc : Continuous (fun z : Site d → Bool => (z (w - g), z w)) :=
      (continuous_apply (w - g)).prodMk (continuous_apply w)
    exact (isClosed_discrete {uv : Bool × Bool | uv.1 ≠ uv.2}).preimage hc
  have hsubset : Set.range (fun t : Site d => shift t x) ⊆ ⋃ w ∈ W, U w := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨w, hw, hne⟩ := hW t
    exact Set.mem_iUnion₂.mpr ⟨w, hw, hne⟩
  have hy' := closure_minimal hsubset (isClosed_biUnion_finset (fun w _ => hclosed w)) hy
  obtain ⟨w, _, hw⟩ := Set.mem_iUnion₂.mp hy'
  exact hw (congrFun hg w)

/-- The compact orbit-closure hypothesis gives a uniform finite local rule for the
    output at the origin, as required in the finite-torus construction. -/
theorem origin_label_finitely_determined_on_orbitClosure {d : ℕ}
    {P : Finset (Box d)} (x : Site d → Bool)
    (hfree : binaryOrbitClosure x ⊆ {y | IsFree y})
    (f : FreeBinaryShift d → TilingSpace P) (hf : Continuous f) :
    ∃ W : Finset (Site d), ∀ a b : binaryOrbitClosure x,
      (∀ w ∈ W, a.val w = b.val w) →
      (f ⟨a.val, hfree a.property⟩).val 0 = (f ⟨b.val, hfree b.property⟩).val 0 := by
  have incl : Continuous (fun a : binaryOrbitClosure x =>
      (⟨a.val, hfree a.property⟩ : FreeBinaryShift d)) :=
    continuous_subtype_val.subtype_mk _
  have hLabel : Continuous (fun y : FreeBinaryShift d => (f y).val 0) :=
    (continuous_apply 0).comp (continuous_subtype_val.comp hf)
  exact exists_finite_coordinates_of_compact (isCompact_binaryOrbitClosure x)
    (fun a => (f ⟨a.val, hfree a.property⟩).val 0) (hLabel.comp incl)

end ContinuousRectangleTilings
