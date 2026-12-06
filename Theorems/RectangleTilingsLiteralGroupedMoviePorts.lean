import Theorems.RectangleTilingsLiteralMoviePortsUnion
import Theorems.RectangleTilingsArrayGridStreamFamilies

/-! Recover a literal directed port inventory from all placed array strips. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

theorem exists_literalMoviePorts_of_groupedArrayStrips {κ : Type*} [Fintype κ]
    (C : κ → Finset (Site 3)) (ports : κ → Finset (Site 4))
    (M : ℕ+) (movie : Fin 4) (upper bound : ℕ) (top : ℤ)
    (hDis : Pairwise fun q r => Disjoint (C q) (C r))
    (hData : ∀ q, ports q = ∅ ∨ ∃ (cut : ℤ) (U : Finset (Site 3)), U ⊆ C q ∧
      ∃ R : GroupedArrayTopExports P M movie upper bound cut top U, ports q = R.region) :
    Nonempty (LiteralMoviePorts M movie top upper (Fintype.card κ * bound) true (Finset.univ.biUnion ports)) := by
  have out (q : κ) :
      Nonempty (LiteralMoviePorts M movie top upper bound true (ports q)) ∧
      (∀ u ∈ ports q, movie.removeNth u ∈ C q) := by
    rcases hData q with he | ⟨_, _, hU, R, hR⟩
    · rw [he]
      exact ⟨⟨LiteralMoviePorts.empty M movie top upper bound true⟩, by simp⟩
    · rw [hR]
      exact ⟨⟨LiteralMoviePorts.ofTopExports R⟩,
        fun _ hu => hU ((mem_extrudedRegion _ _ _ _ _).mp (R.contained hu)).2.2⟩
  let family (q : κ) := Classical.choice (out q).1
  have hApart : Pairwise fun q r => Disjoint (ports q) (ports r) := by
    intro q r ne
    apply Finset.disjoint_left.mpr
    intro u hq hr
    exact Finset.disjoint_left.mp (hDis ne) ((out q).2 u hq) ((out r).2 u hr)
  exact ⟨LiteralMoviePorts.biUnion ports family hApart⟩

end ContinuousRectangleTilings.ProjectedArray

