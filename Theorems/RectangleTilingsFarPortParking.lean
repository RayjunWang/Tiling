import Theorems.RectangleTilingsBoundaryHeightNormalization
import Theorems.RectangleTilingsSparseContextTransport

/-! Park emitted particles away from all future physical work rectangles. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages ParticleParking SparseDetours

/-- A new far parking boundary retains the exact inventory and literal
types. It clears every bounded forbidden rectangle, even if different
future work rectangles overlap one another. -/
theorem exists_farPortParking {ι : Type*} {a : ℕ} (A : Boundary a) (M : ℕ+) (ha : 0 < a)
    (base : HalfOpenLatticeBox 2) (forbidden : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (Q N W gap : ℕ) (haW : a ≤ W) (hQ : forbidden.card ≤ Q) (hN : A.anchors.card ≤ N)
    (hO : ∀ i ∈ forbidden, ∀ j, (O i).upper j - (O i).lower j ≤ (W : ℤ))
    (hbase : ∀ j, (threshold Q N W (M : ℕ) gap : ℤ) ≤ base.upper j - base.lower j) :
    ∃ B : Boundary a, B.anchors.card = A.anchors.card ∧ B.inventory M = A.inventory M ∧
      (∀ x ∈ B.anchors, ∃ y ∈ A.anchors, B.height x = A.height y) ∧
      (∀ x ∈ B.anchors, BoundaryMargin a gap base x) ∧
      (∀ x ∈ B.anchors, ∀ i ∈ forbidden, (square a x).SeparatedBy (O i) (gap : ℤ)) ∧
      (∀ x ∈ B.anchors, ∀ y ∈ B.anchors, x ≠ y → (square a x).SeparatedBy (square a y) (gap : ℤ)) := by
  classical
  obtain ⟨anchor, hMod, hMargin, _, hAvoid, hSep⟩ :=
    exists_simultaneous_residue_parking base forbidden O A.anchors (fun _ _ => a) id
      Q N W M gap M.pos hQ hN hO (fun _ _ _ => haW) hbase
  let I : Finset ↥A.anchors := Finset.univ
  have hsquare (p : Site 2) : runGeometryBox p (fun _ : Fin 2 => a) = square a p := rfl
  simp only [hsquare] at hMargin hAvoid hSep
  have hInjective : Function.Injective (fun p : ↥A.anchors => anchor p.val) := by
    intro p q hpq
    change anchor p.val = anchor q.val at hpq
    by_contra hn
    have hd := (hSep p.val p.property q.val q.property (fun he => hn (Subtype.ext he))).disjoint_finsetCells
      (by positivity)
    rw [hpq] at hd
    have hl : anchor q.val ∈ (square a (anchor q.val)).finsetCells := by
      apply ((square a (anchor q.val)).mem_finsetCells_iff _).mpr
      intro j
      have hh : (0 : ℤ) < a := by exact_mod_cast ha
      change anchor q.val j ≤ anchor q.val j ∧ anchor q.val j < anchor q.val j + (a : ℤ)
      exact ⟨le_rfl, by omega⟩
    exact Finset.disjoint_left.mp hd hl hl
  let pos : ↥A.anchors ↪ Site 2 := ⟨_, hInjective⟩
  have hd : (I : Set ↥A.anchors).PairwiseDisjoint (fun p => (square a (pos p)).finsetCells) := by
    intro p _ q _ hpq
    exact (hSep p.val p.property q.val q.property (fun he => hpq (Subtype.ext he))).disjoint_finsetCells
      (by positivity)
  let B := Boundary.ofIndexed a I pos (fun p => A.height p.val) hd
  have hAt (x : Site 2) (hx : x ∈ B.anchors) : ∃ p : ↥A.anchors, pos p = x := by
    obtain ⟨p, _, hp⟩ := Finset.mem_map.mp hx
    exact ⟨p, hp⟩
  refine ⟨B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (I.map pos).card = A.anchors.card
    rw [Finset.card_map, Finset.card_univ, Fintype.card_coe]
  · dsimp only [B]
    rw [Boundary.ofIndexed_inventory, Boundary.inventory, placedInventory_eq_sum, placedInventory_eq_sum]
    have hI : I = A.anchors.attach := by
      ext p
      exact iff_of_true (Finset.mem_univ _) (Finset.mem_attach _ _)
    rw [hI]
    calc
      _ = ∑ p ∈ A.anchors.attach, inventoryAtom M (anchorAtHeight p.val (A.height p.val : ℤ)) := by
        apply Finset.sum_congr rfl
        intro p _
        change inventoryAtom M (anchorAtHeight (pos p) (A.height p.val : ℤ)) = _
        unfold inventoryAtom
        congr 1
        funext j
        refine Fin.cases rfl (fun i => ?_) j
        change phase M (anchor p.val i) = phase M (p.val i)
        exact phase_congr M (hMod p.val p.property i)
      _ = _ := Finset.sum_attach A.anchors (fun x => inventoryAtom M (anchorAtHeight x (A.height x : ℤ)))
  · intro x hx
    obtain ⟨p, rfl⟩ := hAt x hx
    exact ⟨p.val, p.property, Boundary.ofIndexed_height _ _ _ _ _ _⟩
  · intro x hx
    obtain ⟨p, rfl⟩ := hAt x hx
    exact hMargin p.val p.property
  · intro x hx i hi
    obtain ⟨p, rfl⟩ := hAt x hx
    exact hAvoid p.val p.property i hi
  · intro x hx y hy hne
    obtain ⟨p, rfl⟩ := hAt x hx
    obtain ⟨q, rfl⟩ := hAt y hy
    exact hSep p.val p.property q.val q.property (fun he => hne (congrArg pos (Subtype.ext he)))

end ContinuousRectangleTilings
