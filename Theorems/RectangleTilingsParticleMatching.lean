import Theorems.RectangleTilingsParticleBoundaryRealization

/-!
# Match literal particles of equal inventory

Equal multisets give equal cardinalities in each type fibre. Their
finite fibre equivalences match actual anchors and literal heights
through the prescribed residues.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

private def filterFiberEquiv {α β : Type*} [DecidableEq β] (S : Finset α)
    (f : α → β) (t : β) : {a : ↥S // f a.val = t} ≃ ↥(S.filter fun a => f a = t) where
  toFun a := ⟨a.val.val, Finset.mem_filter.mpr ⟨a.val.property, a.property⟩⟩
  invFun a := ⟨⟨a.val, (Finset.mem_filter.mp a.property).1⟩, (Finset.mem_filter.mp a.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem fibre_card_eq_of_map_eq {α β τ : Type*} [DecidableEq τ]
    (S : Finset α) (T : Finset β) (f : α → τ) (g : β → τ)
    (h : S.val.map f = T.val.map g) (t : τ) :
    Fintype.card {a : ↥S // f a.val = t} = Fintype.card {b : ↥T // g b.val = t} := by
  rw [Fintype.card_congr (filterFiberEquiv S f t), Fintype.card_congr (filterFiberEquiv T g t),
    Fintype.card_coe, Fintype.card_coe]
  have h' := congrArg (Multiset.countP (fun v => v = t)) h
  rw [Multiset.countP_map, Multiset.countP_map] at h'
  exact h'

theorem exists_equiv_of_equal_mapped_inventories {α β τ : Type*}
    (S : Finset α) (T : Finset β) (f : α → τ) (g : β → τ)
    (h : S.val.map f = T.val.map g) :
    ∃ e : ↥S ≃ ↥T, ∀ p : ↥S, g (e p).val = f p.val := by
  classical
  let e (t : τ) : {p : ↥S // f p.val = t} ≃ {q : ↥T // g q.val = t} :=
    Fintype.equivOfCardEq (fibre_card_eq_of_map_eq S T f g h t)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

/-- Equal inventories match actual particles with the same transverse
anchor residues and congruent literal heights. -/
theorem Boundary.exists_particle_matching {a : ℕ} (M : ℕ+) (S T : Boundary a)
    (h : S.inventory M = T.inventory M) :
    ∃ e : ↥S.anchors ≃ ↥T.anchors,
      ∀ p : ↥S.anchors,
        (∀ i : Fin 2, (p.val i) ≡ (e p).val i [ZMOD (M : ℕ)]) ∧
        Nat.ModEq (M : ℕ) (S.height p.val) (T.height (e p).val) := by
  let f (p : Site 2) := (TypedParticle.PlacedParticle.mk p (S.height p)).kind M
  let g (q : Site 2) := (TypedParticle.PlacedParticle.mk q (T.height q)).kind M
  obtain ⟨e, he⟩ := exists_equiv_of_equal_mapped_inventories S.anchors T.anchors f g h
  refine ⟨e, fun p => ?_⟩
  have hf : ∀ i : Fin 3,
      (TypedParticle.anchorAtHeight p.val (S.height p.val : ℤ)) i ≡
        (TypedParticle.anchorAtHeight (e p).val (T.height (e p).val : ℤ)) i [ZMOD (M : ℕ)] := by
    intro i
    have hs := congrArg (fun k : TypedParticle.TypeAtPeriod M => ((k i).val : ℤ)) (he p).symm
    simp only [f, g, TypedParticle.PlacedParticle.kind, TypedParticle.atom, TypedParticle.phase_coe] at hs
    exact hs
  refine ⟨fun i => hf i.succ, ?_⟩
  exact Int.natCast_modEq_iff.mp (hf 0)

end ContinuousRectangleTilings.ParticleBoundaryStages
