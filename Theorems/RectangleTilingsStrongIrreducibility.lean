import Definitions.Def_ContinuousRectangleTilings20261201
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Encodable.Pi

/-!
# Strong irreducibility under finite-window maps

Two desired output patterns lift to input patterns on the corresponding
supports expanded by the window. Enlarging the forbidden displacement set
ensures that these expanded supports can still be amalgamated.

The proper-coloring example extends partial colorings by greedy recursion
and uses this extension to amalgamate two separated proper patterns.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- The supports are separated when their pairwise displacements avoid `gap`. -/
def DisplacementSeparated {d : ℕ} (gap U V : Finset (Site d)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, u - v ∉ gap

/-- Strong irreducibility means that any two patterns on separated finite
supports can be realized together by a point of `X`, for some fixed finite gap. -/
def StronglyIrreducible {d : ℕ} {A : Type*} (X : Set (Site d → A)) : Prop :=
  ∃ gap : Finset (Site d), ∀ (U V : Finset (Site d)), DisplacementSeparated gap U V →
    ∀ x ∈ X, ∀ y ∈ X, ∃ z ∈ X,
      Set.EqOn z x (U : Set (Site d)) ∧ Set.EqOn z y (V : Set (Site d))

/-- At site `u`, the output on `X` depends only on the input at `u + w`
for offsets `w` in the same fixed finite window. -/
def HasBlockWindowOn {d : ℕ} {A B : Type*} (f : (Site d → A) → (Site d → B))
    (X : Set (Site d → A)) (window : Finset (Site d)) : Prop :=
  ∀ (u : Site d), ∀ x ∈ X, ∀ y ∈ X,
    (∀ w ∈ window, x (u + w) = y (u + w)) → f x u = f y u

/-- Strong irreducibility passes to an image under a uniform finite-window map. -/
theorem StronglyIrreducible.image_of_hasBlockWindowOn {d : ℕ} {A B : Type*}
    {X : Set (Site d → A)} {f : (Site d → A) → (Site d → B)}
    {window : Finset (Site d)} (hX : StronglyIrreducible X)
    (hf : HasBlockWindowOn f X window) : StronglyIrreducible (f '' X) := by
  classical
  obtain ⟨gap, hgap⟩ := hX
  let expand (U : Finset (Site d)) := (U ×ˢ window).image (fun p => p.1 + p.2)
  let enlargedGap := (gap ×ˢ (window ×ˢ window)).image (fun p => p.1 - p.2.1 + p.2.2)
  have memExpand (U : Finset (Site d)) (u w : Site d) (hu : u ∈ U) (hw : w ∈ window) :
      u + w ∈ expand U :=
    Finset.mem_image.mpr ⟨(u, w), Finset.mk_mem_product hu hw, rfl⟩
  refine ⟨enlargedGap, ?_⟩
  rintro U V hsep _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hexpanded : DisplacementSeparated gap (expand U) (expand V) := by
    intro a ha b hb hab
    obtain ⟨⟨u, w⟩, huw, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨⟨v, w'⟩, hvw', rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp huw
    obtain ⟨hv, hw'⟩ := Finset.mem_product.mp hvw'
    apply hsep u hu v hv
    apply Finset.mem_image.mpr
    refine ⟨((u + w) - (v + w'), w, w'), ?_, ?_⟩
    · exact Finset.mk_mem_product hab (Finset.mk_mem_product hw hw')
    · change ((u + w) - (v + w')) - w + w' = u - v
      abel
  obtain ⟨z, hz, hzx, hzy⟩ := hgap (expand U) (expand V) hexpanded x hx y hy
  refine ⟨f z, ⟨z, hz, rfl⟩, ?_, ?_⟩
  · intro u hu
    apply hf u z hz x hx
    intro w hw
    exact hzx (memExpand U u w hu hw)
  · intro v hv
    apply hf v z hz y hy
    intro w hw
    exact hzy (memExpand V v w hv hw)

/-- A coloring is proper on `S` when adjacent sites of `S` have distinct colors. -/
def IsProperDisplacementColoringOn {V A : Type*} [Sub V] (neighbors : Finset V)
    (S : Set V) (x : V → A) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u - v ∈ neighbors → x u ≠ x v

/-- The proper colorings for a finite set of allowed neighbor displacements. -/
def properDisplacementColorings {V : Type*} [Sub V] (neighbors : Finset V) (m : ℕ) :
    Set (V → Fin m) :=
  {x | IsProperDisplacementColoringOn neighbors Set.univ x}

theorem shift_mem_properDisplacementColorings {d m : ℕ} {neighbors : Finset (Site d)}
    {x : Site d → Fin m} (hx : x ∈ properDisplacementColorings neighbors m) (g : Site d) :
    shift g x ∈ properDisplacementColorings neighbors m := by
  intro u _ v _ huv
  apply hx (u - g) (Set.mem_univ _) (v - g) (Set.mem_univ _)
  rwa [show (u - g) - (v - g) = u - v by abel]

theorem isClosed_properDisplacementColorings {d : ℕ} (neighbors : Finset (Site d)) (m : ℕ) :
    IsClosed (properDisplacementColorings neighbors m) := by
  have hset : properDisplacementColorings neighbors m =
      ⋂ u : Site d, ⋂ v : Site d, ⋂ _ : u - v ∈ neighbors,
        {x : Site d → Fin m | x u ≠ x v} := by
    ext x
    simp [properDisplacementColorings, IsProperDisplacementColoringOn]
  rw [hset]
  refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ => ?_
  have hpair : Continuous (fun x : Site d → Fin m => (x u, x v)) :=
    (continuous_apply u).prodMk (continuous_apply v)
  exact (isClosed_discrete {p : Fin m × Fin m | p.1 ≠ p.2}).preimage hpair

/-- A proper precoloring extends by greedy recursion when there are more
colors than neighbor displacements. The recursion respects all precolored
sites, including those later in the enumeration. -/
theorem exists_properDisplacementColoring_extension {V : Type*} [AddCommGroup V] [Encodable V]
    {m : ℕ} {neighbors : Finset V} (hzero : 0 ∉ neighbors)
    (hsymm : ∀ w ∈ neighbors, -w ∈ neighbors) (hm : neighbors.card < m)
    {S : Set V} {seed : V → Fin m}
    (hseed : IsProperDisplacementColoringOn neighbors S seed) :
    ∃ x ∈ properDisplacementColorings neighbors m, Set.EqOn x seed S := by
  classical
  have spare (g : V → Fin m) : ∃ c : Fin m, c ∉ neighbors.image g := by
    by_contra! hall
    have hle := Finset.card_le_card (s := Finset.univ) (t := neighbors.image g)
      (fun c _ => hall c)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    exact (not_le_of_gt hm) (hle.trans Finset.card_image_le)
  let code : V → ℕ := Encodable.encode
  let order : WellFounded (fun v u : V => code v < code u) := (measure code).wf
  let forbidden (u : V) (previous : ∀ v, code v < code u → Fin m) (w : V) : Fin m :=
    if u - w ∈ S then seed (u - w)
    else if h : code (u - w) < code u then previous (u - w) h
    else seed u
  let step (u : V) (previous : ∀ v, code v < code u → Fin m) : Fin m :=
    if u ∈ S then seed u else (spare (forbidden u previous)).choose
  let x := order.fix step
  have hstep (u : V) : x u = step u (fun v _ => x v) := order.fix_eq step u
  have hxSeed (u : V) (hu : u ∈ S) : x u = seed u := by
    rw [hstep]
    simp only [step, if_pos hu]
  have hxAvoid (u v : V) (hu : u ∉ S) (hv : v ∈ S ∨ code v < code u)
      (hadj : u - v ∈ neighbors) : x u ≠ x v := by
    intro heq
    apply (spare (forbidden u (fun v _ => x v))).choose_spec
    refine Finset.mem_image.mpr ⟨u - v, hadj, ?_⟩
    have hsub : u - (u - v) = v := by abel
    have hforbidden : forbidden u (fun v _ => x v) (u - v) = x v := by
      dsimp only [forbidden]
      by_cases hvS : v ∈ S
      · simp [hsub, hvS, hxSeed v hvS]
      · have hlt := hv.resolve_left hvS
        simp [hsub, hvS, hlt]
    rw [hforbidden, ← heq, hstep u]
    simp only [step, if_neg hu]
  refine ⟨x, ?_, fun u hu => hxSeed u hu⟩
  intro u _ v _ huv
  have hvu : v - u ∈ neighbors := by simpa only [neg_sub] using hsymm _ huv
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · rw [hxSeed u hu, hxSeed v hv]
      exact hseed u hu v hv huv
    · exact (hxAvoid v u hv (Or.inl hu) hvu).symm
  · by_cases hv : v ∈ S
    · exact hxAvoid u v hu (Or.inl hv) huv
    · have hne : u ≠ v := by
        intro h
        subst v
        exact hzero (by simpa using huv)
      have hcode : code u ≠ code v := fun h => hne (Encodable.encode_injective h)
      rcases lt_or_gt_of_ne hcode with hlt | hlt
      · exact (hxAvoid v u hv (Or.inr hlt) hvu).symm
      · exact hxAvoid u v hu (Or.inr hlt) huv

theorem properDisplacementColorings_nonempty {V : Type*} [AddCommGroup V] [Encodable V]
    {m : ℕ} {neighbors : Finset V}
    (hzero : 0 ∉ neighbors) (hsymm : ∀ w ∈ neighbors, -w ∈ neighbors)
    (hm : neighbors.card < m) : (properDisplacementColorings neighbors m).Nonempty := by
  have hpos : 0 < m := (Nat.zero_le _).trans_lt hm
  have hseed : IsProperDisplacementColoringOn neighbors ∅ (fun _ => (⟨0, hpos⟩ : Fin m)) :=
    fun _ hu => False.elim hu
  obtain ⟨x, hx, _⟩ := exists_properDisplacementColoring_extension hzero hsymm hm hseed
  exact ⟨x, hx⟩

theorem properDisplacementColorings_stronglyIrreducible {d m : ℕ}
    {neighbors : Finset (Site d)} (hzero : 0 ∉ neighbors)
    (hsymm : ∀ w ∈ neighbors, -w ∈ neighbors) (hm : neighbors.card < m) :
    StronglyIrreducible (properDisplacementColorings neighbors m) := by
  classical
  refine ⟨insert 0 neighbors, ?_⟩
  intro U V hsep x hx y hy
  let seed (u : Site d) : Fin m := if u ∈ U then x u else y u
  have hU (u : Site d) (hu : u ∈ U) : seed u = x u := by simp [seed, hu]
  have hV (v : Site d) (hv : v ∈ V) : seed v = y v := by
    have hnot : v ∉ U := fun hu => hsep v hu v hv (by simp)
    simp [seed, hnot]
  have hseed : IsProperDisplacementColoringOn neighbors (↑(U ∪ V) : Set (Site d)) seed := by
    intro u hu v hv huv
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
    · rw [hU u hu, hU v hv]
      exact hx u (Set.mem_univ _) v (Set.mem_univ _) huv
    · exact False.elim (hsep u hu v hv (Finset.mem_insert_of_mem huv))
    · have hvu : v - u ∈ neighbors := by simpa only [neg_sub] using hsymm _ huv
      exact False.elim (hsep v hv u hu (Finset.mem_insert_of_mem hvu))
    · rw [hV u hu, hV v hv]
      exact hy u (Set.mem_univ _) v (Set.mem_univ _) huv
  obtain ⟨z, hz, hmatch⟩ := exists_properDisplacementColoring_extension hzero hsymm hm hseed
  refine ⟨z, hz, ?_, ?_⟩
  · intro u hu
    exact (hmatch (Finset.mem_union_left V hu)).trans (hU u hu)
  · intro v hv
    exact (hmatch (Finset.mem_union_right U hv)).trans (hV v hv)

end ContinuousRectangleTilings
