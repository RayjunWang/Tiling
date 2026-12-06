import Theorems.RectangleTilingsCompactTail
import Theorems.RectangleTilingsLocalRules
import Theorems.RectangleTilingsStrongIrreducibility
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Topology.Clopen

/-!
# Finite-window tiling rules for sufficiently late stages

Extend the origin rule from the compact free cluster, then apply the
open legality test at the origin to all sufficiently late stages.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- Apply a single rule to the window translated to each site. -/
def latticeBlockCode {d : ℕ} {A B : Type*} (W : Finset (Site d))
    (rule : (↥W → A) → B) (x : Site d → A) (u : Site d) : B :=
  rule (fun w => x (u + w.val))

theorem latticeBlockCode_hasBlockWindowOn {d : ℕ} {A B : Type*} (W : Finset (Site d))
    (rule : (↥W → A) → B) (X : Set (Site d → A)) :
    HasBlockWindowOn (latticeBlockCode W rule) X W := by
  intro u x _ y _ h
  apply congrArg rule
  funext w
  exact h w.val w.property

theorem continuous_latticeBlockCode {d : ℕ} {A B : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B]
    (W : Finset (Site d)) (rule : (↥W → A) → B) : Continuous (latticeBlockCode W rule) := by
  apply continuous_pi
  intro u
  exact (continuous_of_discreteTopology (f := rule)).comp
    (continuous_pi fun w : ↥W => continuous_apply (u + w.val))

theorem latticeBlockCode_shift {d : ℕ} {A B : Type*} (W : Finset (Site d))
    (rule : (↥W → A) → B) (g : Site d) (x : Site d → A) :
    latticeBlockCode W rule (shift g x) = shift g (latticeBlockCode W rule x) := by
  funext u
  apply congrArg rule
  funext w
  change x (u + w.val - g) = x (u - g + w.val)
  exact congrArg x (by abel)

/-- The compatibility condition checked at the origin of a tile labeling. -/
def IsTilingAtOrigin {d : ℕ} {P : Finset (Box d)} (x : Site d → TileLabel P) : Prop :=
  ∀ v : Offset (x 0).tile.val,
    x (0 - offsetVector (x 0).offset + offsetVector v) = ⟨(x 0).tile, v⟩

theorem isClopen_isTilingAtOrigin {d : ℕ} (P : Finset (Box d)) :
    IsClopen {x : Site d → TileLabel P | IsTilingAtOrigin x} := by
  letI : Finite (TileLabel P) := Finite.of_injective
    (fun l : TileLabel P => (⟨l.tile, l.offset⟩ : Σ R : ↥P, Offset R.val))
    (fun _ _ h => congrArg (fun p : Σ R : ↥P, Offset R.val => (⟨p.1, p.2⟩ : TileLabel P)) h)
  let tests (l : TileLabel P) : Set (Site d → TileLabel P) :=
    {x | x 0 = l} ∩ ⋂ v : Offset l.tile.val,
      {x | x (0 - offsetVector l.offset + offsetVector v) = ⟨l.tile, v⟩}
  have hset : {x : Site d → TileLabel P | IsTilingAtOrigin x} = ⋃ l, tests l := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨x 0, rfl, Set.mem_iInter.mpr hx⟩
    · intro hx
      obtain ⟨l, hl, htest⟩ := Set.mem_iUnion.mp hx
      change IsTilingAtOrigin x
      unfold IsTilingAtOrigin
      change x 0 = l at hl
      rw [hl]
      exact Set.mem_iInter.mp htest
  rw [hset]
  apply isClopen_iUnion_of_finite
  intro l
  refine ((isClopen_discrete ({l} : Set (TileLabel P))).preimage (continuous_apply 0)).inter ?_
  apply isClopen_iInter_of_finite
  intro v
  exact (isClopen_discrete ({(⟨l.tile, v⟩ : TileLabel P)} : Set (TileLabel P))).preimage
    (continuous_apply (0 - offsetVector l.offset + offsetVector v))

theorem isTiling_iff_all_shifts_atOrigin {d : ℕ} {P : Finset (Box d)}
    (x : Site d → TileLabel P) : IsTiling x ↔ ∀ u : Site d, IsTilingAtOrigin (shift (-u) x) := by
  constructor
  · intro hx u
    exact (shiftTiling (-u) (⟨x, hx⟩ : TilingSpace P)).property 0
  · intro h u
    have hu := h u
    have hzero : shift (-u) x 0 = x u := by simp [shift]
    unfold IsTilingAtOrigin at hu
    rw [hzero] at hu
    intro v
    have hv := hu v
    change x (0 - offsetVector (x u).offset + offsetVector v - (-u)) = ⟨(x u).tile, v⟩ at hv
    rwa [show 0 - offsetVector (x u).offset + offsetVector v - (-u) =
      u - offsetVector (x u).offset + offsetVector v by abel] at hv

/-- An equivariant tiling restricted to a nonempty compact invariant free set
agrees there with a finite-window rule on the full binary shift. -/
theorem exists_latticeBlockCode_agrees_on_compact_free {d : ℕ} {P : Finset (Box d)}
    (K : Set (Site d → Bool)) (hne : K.Nonempty) (hcompact : IsCompact K)
    (hshift : ∀ g, Set.MapsTo (shift g) K K) (hfree : K ⊆ {x | IsFree x})
    (f : FreeBinaryShift d → TilingSpace P) (hf : Continuous f)
    (hequiv : ∀ (g : Site d) (x : FreeBinaryShift d), f (shiftFree g x) = shiftTiling g (f x)) :
    ∃ (W : Finset (Site d)) (rule : (↥W → Bool) → TileLabel P), ∀ x : K,
      latticeBlockCode W rule x.val = (f ⟨x.val, hfree x.property⟩).val := by
  classical
  let incl (x : K) : FreeBinaryShift d := ⟨x.val, hfree x.property⟩
  let root (x : K) : TileLabel P := (f (incl x)).val 0
  have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
  have hroot : Continuous root :=
    (continuous_apply 0).comp (continuous_subtype_val.comp (hf.comp hincl))
  obtain ⟨W, hW⟩ := exists_finite_coordinates_of_compact hcompact root hroot
  obtain ⟨x₀, hx₀⟩ := hne
  let rule (p : ↥W → Bool) : TileLabel P :=
    if h : ∃ z : K, (fun w : ↥W => z.val w.val) = p then root h.choose else root ⟨x₀, hx₀⟩
  have hrule (x : K) : rule (fun w => x.val w.val) = root x := by
    have h : ∃ z : K, (fun w : ↥W => z.val w.val) = fun w => x.val w.val := ⟨x, rfl⟩
    simp only [rule, dif_pos h]
    apply hW
    intro w hw
    exact congrFun h.choose_spec ⟨w, hw⟩
  refine ⟨W, rule, ?_⟩
  intro x
  funext u
  let atU : K := ⟨shift (-u) x.val, hshift (-u) x.property⟩
  have hmatch : (fun w : ↥W => x.val (u + w.val)) = fun w : ↥W => atU.val w.val := by
    funext w
    change x.val (u + w.val) = x.val (w.val - (-u))
    exact congrArg x.val (by abel)
  have hshiftIncl : incl atU = shiftFree (-u) (incl x) := Subtype.ext rfl
  change rule (fun w : ↥W => x.val (u + w.val)) = (f (incl x)).val u
  rw [hmatch, hrule]
  change (f (incl atU)).val 0 = (f (incl x)).val u
  rw [hshiftIncl, hequiv]
  change shift (-u) (f (incl x)).val 0 = (f (incl x)).val u
  simp [shift]

/-- One finite-window rule produces legal tilings on all sufficiently late
invariant stages with eventual finite shift witnesses. -/
theorem exists_latticeBlockCode_eventually_tiling {d : ℕ} {P : Finset (Box d)}
    (htiling : HasContinuousTiling P) (U : ℕ → Set (Site d → Bool))
    (hne : ∀ m, (U m).Nonempty)
    (hshift : ∀ m g, Set.MapsTo (shift g) (U m) (U m))
    (hsep : ∀ g : Site d, g ≠ 0 → ∃ (W : Finset (Site d)) (N : ℕ),
      ∀ m ≥ N, ∀ x ∈ U m, ∃ w ∈ W, x (w - g) ≠ x w) :
    ∃ (W : Finset (Site d)) (rule : (↥W → Bool) → TileLabel P) (N : ℕ),
      ∀ m ≥ N, ∀ x ∈ U m, IsTiling (latticeBlockCode W rule x) := by
  obtain ⟨f, hf, hequiv⟩ := htiling
  obtain ⟨K, hKne, hKcompact, hKshift, hKfree, hlate⟩ :=
    exists_compact_free_stageTailCluster U hne hshift hsep
  obtain ⟨W, rule, hagree⟩ :=
    exists_latticeBlockCode_agrees_on_compact_free K hKne hKcompact hKshift hKfree f hf hequiv
  let test : Set (Site d → Bool) := latticeBlockCode W rule ⁻¹' {y | IsTilingAtOrigin y}
  have hopen : IsOpen test :=
    (isClopen_isTilingAtOrigin P).isOpen.preimage (continuous_latticeBlockCode W rule)
  have hKtest : K ⊆ test := by
    intro x hx
    change IsTilingAtOrigin (latticeBlockCode W rule x)
    rw [hagree ⟨x, hx⟩]
    exact (f ⟨x, hKfree hx⟩).property 0
  obtain ⟨N, hN⟩ := hlate test hopen hKtest
  refine ⟨W, rule, N, ?_⟩
  intro m hm x hx
  apply (isTiling_iff_all_shifts_atOrigin _).mpr
  intro u
  rw [← latticeBlockCode_shift W rule (-u) x]
  exact hN m hm (hshift m (-u) hx)

/-- Cofinal compact strongly irreducible stages give a nonempty strongly
irreducible tiling subshift as an image of one late stage. -/
theorem exists_stronglyIrreducible_tiling_subshift_of_stages {d : ℕ} {P : Finset (Box d)}
    (htiling : HasContinuousTiling P) (U : ℕ → Set (Site d → Bool))
    (hne : ∀ m, (U m).Nonempty)
    (hshift : ∀ m g, Set.MapsTo (shift g) (U m) (U m))
    (hsep : ∀ g : Site d, g ≠ 0 → ∃ (W : Finset (Site d)) (N : ℕ),
      ∀ m ≥ N, ∀ x ∈ U m, ∃ w ∈ W, x (w - g) ≠ x w)
    (hcofinal : ∀ N, ∃ m ≥ N, IsCompact (U m) ∧ StronglyIrreducible (U m)) :
    ∃ Y : Set (Site d → TileLabel P), Y.Nonempty ∧ IsClosed Y ∧
      (∀ g, Set.MapsTo (shift g) Y Y) ∧ StronglyIrreducible Y ∧ Y ⊆ {x | IsTiling x} := by
  obtain ⟨W, rule, N, hlegal⟩ := exists_latticeBlockCode_eventually_tiling htiling U hne hshift hsep
  obtain ⟨m, hm, hcompact, hSI⟩ := hcofinal N
  let F := latticeBlockCode W rule
  have himage : IsCompact (F '' U m) := hcompact.image (continuous_latticeBlockCode W rule)
  have hSIimage := hSI.image_of_hasBlockWindowOn (latticeBlockCode_hasBlockWindowOn W rule (U m))
  refine ⟨F '' U m, (hne m).image F, himage.isClosed, ?_, hSIimage, ?_⟩
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨shift g x, hshift m g hx, latticeBlockCode_shift W rule g x⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hlegal m hm x hx

end ContinuousRectangleTilings
