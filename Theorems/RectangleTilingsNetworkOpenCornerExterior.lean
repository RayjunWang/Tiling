import Theorems.RectangleTilingsNetworkExteriorDetours
import Theorems.RectangleTilingsOpenCornerAbsorption

/-!
# The exterior at an open-corner physical node

The union of its actual F and G arenas is downward closed in the
oriented positive orthant. Every exterior point can move to the common
far corner within the upward orthant starting at that point.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

private theorem cells_openCornerBox (anchor : Site 3) (reverse : Fin 3 → Bool) (lo hi u : Site 3) :
    u ∈ (openCornerBox anchor reverse lo hi).cells ↔
      ∀ j, lo j ≤ openCornerCoordinate anchor reverse u j ∧ openCornerCoordinate anchor reverse u j < hi j :=
  ((openCornerBox anchor reverse lo hi).mem_finsetCells_iff u).symm.trans
    (mem_openCornerBox anchor reverse lo hi u)

def OpenCornerDownSet (anchor : Site 3) (reverse : Fin 3 → Bool) (obstacle : Set (Site 3)) : Prop :=
  ∀ ⦃p q⦄, p ∈ obstacle → (∀ j, 0 ≤ openCornerCoordinate anchor reverse q j) →
    (∀ j, openCornerCoordinate anchor reverse q j ≤ openCornerCoordinate anchor reverse p j) →
    q ∈ obstacle

theorem OpenCornerDownSet.complement_connected (anchor : Site 3) (reverse : Fin 3 → Bool)
    (hi : Site 3) {obstacle : Set (Site 3)} (h : OpenCornerDownSet anchor reverse obstacle) :
    RegionPathConnected WireGridAdjacent ((openCornerBox anchor reverse 0 hi).cells \ obstacle) := by
  let f : Site 3 := fun j => if reverse j then anchor j - hi j else anchor j + (hi j - 1)
  have hf (j : Fin 3) : openCornerCoordinate anchor reverse f j = hi j - 1 := by
    cases hr : reverse j <;> simp [openCornerCoordinate, f, hr]
  let exterior := (openCornerBox anchor reverse 0 hi).cells \ obstacle
  have hp (p : Site 3) (hp : p ∈ exterior) : RegionPath WireGridAdjacent exterior p f := by
    let lo := openCornerCoordinate anchor reverse p
    let upperOrthant := openCornerBox anchor reverse lo hi
    have hb := (cells_openCornerBox anchor reverse 0 hi p).mp hp.1
    have hsub : upperOrthant.cells ⊆ exterior := by
      intro u hu
      have hs := (cells_openCornerBox anchor reverse lo hi u).mp hu
      refine ⟨(cells_openCornerBox anchor reverse 0 hi u).mpr ?_, ?_⟩
      · intro j
        exact ⟨(hb j).1.trans (hs j).1, (hs j).2⟩
      · intro ho
        exact hp.2 (h ho (fun j => (hb j).1) (fun j => (hs j).1))
    have hpu : p ∈ upperOrthant.cells :=
      (cells_openCornerBox anchor reverse lo hi p).mpr (fun j => ⟨le_rfl, (hb j).2⟩)
    have hfu : f ∈ upperOrthant.cells := by
      apply (cells_openCornerBox anchor reverse lo hi f).mpr
      intro j
      rw [hf]
      exact ⟨by have hJ := (hb j).2; exact Int.le_sub_one_of_lt hJ, by omega⟩
    exact regionPath_mono (upperOrthant.facePathConnected hpu hfu) hsub
  intro p q h₁ h₂
  exact (hp p h₁).trans
    (Relation.ReflTransGen.symmetric (fun _ _ he => ⟨he.2.1, he.1, he.2.2.symm⟩) (hp q h₂))

def openCornerNode (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ) : Set (Site 3) :=
  let A := openCornerArenas anchor reverse f L
  (A.fArena.finsetCells ∪ A.gArena : Finset (Site 3))

theorem mem_openCornerNode (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) (u : Site 3) :
    u ∈ openCornerNode anchor reverse f L ↔
      let v := openCornerCoordinate anchor reverse u
      (∀ j, 0 ≤ v j) ∧
      ((v 0 < L 0 ∧ v 1 < f 1 ∧ v 2 < f 2) ∨
        (v 0 < f 0 ∧ v 1 < (L 1 : ℤ) + f 1 ∧ v 2 < f 2) ∨
        (v 0 < f 0 ∧ v 1 < L 1 ∧ v 2 < L 2)) := by
  have hx : (f 0 : ℤ) ≤ L 0 := Int.ofNat_le.mpr (hL 0)
  have hy : (f 1 : ℤ) ≤ L 1 := Int.ofNat_le.mpr (hL 1)
  have hz : (f 2 : ℤ) ≤ L 2 := Int.ofNat_le.mpr (hL 2)
  simp [openCornerNode, OpenCornerArenas.gArena, openCornerArenas, mem_openCornerRect,
    Fin.forall_fin_succ]
  omega

theorem openCornerNode_downSet (anchor : Site 3) (reverse : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j) :
    OpenCornerDownSet anchor reverse (openCornerNode anchor reverse f L) := by
  intro p q hp hq hmono
  rw [mem_openCornerNode anchor reverse f L hL] at hp ⊢
  exact ⟨hq, hp.2.imp
    (fun hp => ⟨lt_of_le_of_lt (hmono 0) hp.1, lt_of_le_of_lt (hmono 1) hp.2.1,
      lt_of_le_of_lt (hmono 2) hp.2.2⟩)
    (fun hp => hp.imp
      (fun hp => ⟨lt_of_le_of_lt (hmono 0) hp.1, lt_of_le_of_lt (hmono 1) hp.2.1,
        lt_of_le_of_lt (hmono 2) hp.2.2⟩)
      (fun hp => ⟨lt_of_le_of_lt (hmono 0) hp.1, lt_of_le_of_lt (hmono 1) hp.2.1,
        lt_of_le_of_lt (hmono 2) hp.2.2⟩))⟩

/-- This holds for all mixed independent orientations. The enclosing
positive-orthant box may extend an arbitrary distance past the node. -/
theorem openCornerNode_exterior_connected (anchor : Site 3) (reverse : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j) (hi : Site 3) :
    RegionPathConnected WireGridAdjacent
      ((openCornerBox anchor reverse 0 hi).cells \ openCornerNode anchor reverse f L) :=
  (openCornerNode_downSet anchor reverse f L hL).complement_connected anchor reverse hi

end ContinuousRectangleTilings

