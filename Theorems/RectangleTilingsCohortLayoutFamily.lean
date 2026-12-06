import Theorems.RectangleTilingsRegularTubeCoreContacts

/-! Combine the actual disjoint cohort layouts while retaining every literal room and link. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings.ProtectedNetworkLayout

variable {Z : Type} {V E : Z → Type} {g : ℤ}
  [∀ z, Fintype (V z)] [∀ z, Fintype (E z)]

private def familyOuterEquiv :
    ((Σ z, V z) ⊕ (Σ z, E z)) ≃ (Σ z, V z ⊕ E z) where
  toFun := fun
    | .inl ⟨z, v⟩ => ⟨z, .inl v⟩
    | .inr ⟨z, e⟩ => ⟨z, .inr e⟩
  invFun := fun
    | ⟨z, .inl v⟩ => .inl ⟨z, v⟩
    | ⟨z, .inr e⟩ => .inr ⟨z, e⟩
  left_inv := by rintro (⟨z, v⟩ | ⟨z, e⟩) <;> rfl
  right_inv := by rintro ⟨z, v | e⟩ <;> rfl

private theorem outerBox_subset_arena (L : ∀ z, ProtectedNetworkLayout (V z) (E z) g)
    (z : Z) (p : V z ⊕ E z) :
    ((L z).outerBox p).finsetCells ⊆ (L z).arena :=
  fun _ h => Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, h⟩

/-- All cohort rooms and literal links form a single geometric
layout. Connectivity is needed within each cohort when filling its
auxiliary cap, but exterior construction uses just this union. -/
def sigmaFamily (L : ∀ z, ProtectedNetworkLayout (V z) (E z) g)
    (hSep : Pairwise fun z u => Disjoint (L z).arena (L u).arena) :
    ProtectedNetworkLayout (Σ z, V z) (Σ z, E z) g where
  room := fun p => (L p.1).room p.2
  roomCore := fun p => (L p.1).roomCore p.2
  arms := fun p => (L p.1).arms p.2
  corridor := fun p => (L p.1).corridor p.2
  corridorCore := fun p => (L p.1).corridorCore p.2
  axis := fun p => (L p.1).axis p.2
  left := fun p => ⟨p.1, (L p.1).left p.2⟩
  right := fun p => ⟨p.1, (L p.1).right p.2⟩
  roomMargins := fun p => (L p.1).roomMargins p.2
  arms_valid := fun p => (L p.1).arms_valid p.2
  corridorShell := fun p => (L p.1).corridorShell p.2
  leftProfile := fun p => (L p.1).leftProfile p.2
  rightProfile := fun p => (L p.1).rightProfile p.2
  left_arm := fun p => (L p.1).left_arm p.2
  right_arm := fun p => (L p.1).right_arm p.2
  outer_disjoint := by
    intro p q hn
    let e : ((Σ z, V z) ⊕ (Σ z, E z)) ≃ (Σ z, V z ⊕ E z) := familyOuterEquiv
    have hDiff : e p ≠ e q := fun h => hn (e.injective h)
    have hOuter (r : (Σ z, V z) ⊕ (Σ z, E z)) :
        Sum.elim (fun v : Σ z, V z => (L v.1).room v.2) (fun t : Σ z, E z => (L t.1).corridor t.2) r =
          (L (e r).1).outerBox (e r).2 := by cases r <;> rfl
    rw [hOuter, hOuter]
    revert hDiff
    generalize e p = ep
    generalize e q = eq
    rintro h
    rcases ep with ⟨z, v⟩
    rcases eq with ⟨u, w⟩
    by_cases he : z = u
    · subst u
      exact (L z).outer_disjoint (fun eq => h (congrArg (fun x => (⟨z, x⟩ : Σ z, V z ⊕ E z)) eq))
    · exact (hSep he).mono (outerBox_subset_arena L z v) (outerBox_subset_arena L u w)

theorem sigmaFamily_arena [Fintype Z] (L : ∀ z, ProtectedNetworkLayout (V z) (E z) g)
    (hSep : Pairwise fun z u => Disjoint (L z).arena (L u).arena) :
    (sigmaFamily L hSep).arena = Finset.univ.biUnion (fun z => (L z).arena) := by
  classical
  ext x
  simp only [arena, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨z, v⟩ | ⟨z, e⟩, hx⟩
    · exact ⟨z, .inl v, hx⟩
    · exact ⟨z, .inr e, hx⟩
  · rintro ⟨z, v | e, hx⟩
    · exact ⟨.inl ⟨z, v⟩, hx⟩
    · exact ⟨.inr ⟨z, e⟩, hx⟩

theorem sigmaFamily_innerNetwork [Fintype Z] (L : ∀ z, ProtectedNetworkLayout (V z) (E z) g)
    (hSep : Pairwise fun z u => Disjoint (L z).arena (L u).arena) :
    (sigmaFamily L hSep).innerNetwork = Finset.univ.biUnion (fun z => (L z).innerNetwork) := by
  classical
  ext x
  simp only [innerNetwork, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨z, v⟩ | ⟨z, e⟩, hx⟩
    · exact ⟨z, .inl v, hx⟩
    · exact ⟨z, .inr e, hx⟩
  · rintro ⟨z, v | e, hx⟩
    · exact ⟨.inl ⟨z, v⟩, hx⟩
    · exact ⟨.inr ⟨z, e⟩, hx⟩

end ContinuousRectangleTilings.ProtectedNetworkLayout
