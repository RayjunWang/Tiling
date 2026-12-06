import Theorems.RectangleTilingsCenteredTubeEndpoints
import Theorems.RectangleTilingsNetworkTree

/-! Exact connected inner chart for the late cohort and its incoming lead cores. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

/-- Keep every literal room, arm and corridor as an identifiable
cell of the connected inner chart. -/
theorem ProtectedNetworkLayout.exists_innerExteriorChart
    {V E : Type} [Fintype V] [Fintype E] {g : ℤ}
    (L : ProtectedNetworkLayout V E g) (hg : 0 < g) (root : V)
    (hConn : ∀ v, Relation.ReflTransGen L.roomAdjacent root v) :
    ∃ A : ExteriorFatChart g L.innerNetwork,
      A.count = Fintype.card L.InnerSlot ∧ ∀ s : L.InnerSlot, ∃ v, A.cell v = L.innerBox s := by
  classical
  let e := (Fintype.equivFin L.InnerSlot).symm
  let box := L.innerBox ∘ e
  have hCover : (Finset.univ.biUnion fun v => (box v).finsetCells) = L.innerNetwork := by
    rw [L.innerNetwork_eq_biUnion]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, box, Function.comp_apply]
    exact ⟨fun ⟨v, hv⟩ => ⟨e v, hv⟩, fun ⟨s, hs⟩ => ⟨e.symm s, by simpa using hs⟩⟩
  have hDis : Pairwise fun u v => Disjoint (box u).cells (box v).cells := by
    intro u v hne
    apply Set.disjoint_left.mpr
    intro x hu hv
    exact Finset.disjoint_left.mp (L.innerBox_pairwiseDisjoint hg (fun he => hne (e.injective he)))
      (((box u).mem_finsetCells_iff x).mpr hu) (((box v).mem_finsetCells_iff x).mpr hv)
  have hPaths (v : Fin (Fintype.card L.InnerSlot)) :
      Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent g (box u) (box v))
        (e.symm (L.roomCoreSlot root)) v := by
    have h := L.inner_connected root hConn (e v)
    have h' : Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent g (box u) (box v))
        (e.symm (L.roomCoreSlot root)) (e.symm (e v)) :=
      Relation.ReflTransGen.lift e.symm (fun _ _ he => by
        simpa only [box, Function.comp_apply, Equiv.apply_symm_apply] using he) h
    simpa only [Equiv.symm_apply_apply] using h'
  let A : ExteriorFatChart g L.innerNetwork :=
    ⟨Fintype.card L.InnerSlot, box, e.symm (L.roomCoreSlot root), hCover, hDis,
      fun v => L.innerCell_width (e v), hPaths⟩
  exact ⟨A, rfl, fun s => ⟨e.symm s, by simp [A, box]⟩⟩

/-- Add the actual incoming lead cores through their occupied entrance
arms. All regular array rooms and every incoming receiver cell remain
literal identifiable cells of the same regular inner chart. -/
theorem ProtectedNetworkLayout.exists_innerLeadChart
    {V E κ : Type} [Fintype V] [Fintype E] [Fintype κ] {g : ℤ}
    (L : ProtectedNetworkLayout V E g) (hg : 0 < g) (root : V)
    (hConn : ∀ v, Relation.ReflTransGen L.roomAdjacent root v)
    (outer core : κ → HalfOpenLatticeBox 3) (normal : κ → Fin 3)
    (side : κ → Bool) (into : κ → V)
    (hShell : ∀ k, StraightCorridorShell (outer k) (core k) (normal k) g)
    (hProfile : ∀ k, CorridorRoomProfile (outer k) (core k) (L.room (into k))
      (L.roomCore (into k)) (normal k) (side k))
    (hOpen : ∀ k, annularArmIndex (normal k) (side k) ∈ L.arms (into k))
    (hOutside : ∀ k, Disjoint L.innerNetwork (core k).finsetCells)
    (hPair : Pairwise fun i j => Disjoint (core i).finsetCells (core j).finsetCells) :
    ∃ A : ExteriorFatChart g (L.innerNetwork ∪ Finset.univ.biUnion fun k => (core k).finsetCells),
      A.count ≤ 7 * Fintype.card V + Fintype.card E + Fintype.card κ ∧
      (∀ s : L.InnerSlot, ∃ v, A.cell v = L.innerBox s) ∧
      ∀ k, ∃ v, A.cell v = core k := by
  classical
  obtain ⟨A, hCount, hOld⟩ := L.exists_innerExteriorChart hg root hConn
  let B (k : κ) : ExteriorFatChart g (core k).finsetCells :=
    ⟨1, fun _ => core k, 0, by simp,
      (fun i j h => (h (Subsingleton.elim i j)).elim),
      (fun _ j => by
        by_cases hj : j = normal k
        · subst j
          rw [(hShell k).lower_end, (hShell k).upper_end]
          exact (hShell k).length
        · exact (hShell k).transverse j hj none),
      (fun j => by have he : j = 0 := Subsingleton.elim _ _; subst j; exact .refl)⟩
  have hAttach (k : κ) : ∃ v w, FatRectangularFaceAdjacent g (A.cell v) ((B k).cell w) := by
    let a : ↥(L.arms (into k)) := ⟨annularArmIndex (normal k) (side k), hOpen k⟩
    obtain ⟨v, hv⟩ := hOld (L.roomArmSlot (into k) a)
    refine ⟨v, 0, ?_⟩
    rw [hv]
    exact (hProfile k).attach_inner_arm (hShell k)
  obtain ⟨C, hC, hKeep, hLead⟩ := A.attach_preserving (fun k => (core k).finsetCells) B hOutside hPair hAttach
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [hC, hCount]
    simpa only [B, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
      (Nat.add_le_add_right L.innerSlot_card_le (Fintype.card κ))
  · intro s
    obtain ⟨v, hv⟩ := hOld s
    obtain ⟨w, hw⟩ := hKeep v
    exact ⟨w, hw.trans hv⟩
  · intro k
    exact hLead k 0

end ContinuousRectangleTilings
