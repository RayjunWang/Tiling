import Theorems.RectangleTilingsCohortUpperInputChart

/-! Connected exact upper chart of physical terminals and the cohort core. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings
namespace ProtectedCohortExterior

section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {g : ℤ}
  {L : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch L}
  (X : ProtectedCohortExterior L branch)
  (inputChart : ∀ t, CohortInputBoxChart g (branch t).input (branch t).window)

def UpperChoice (_X : ProtectedCohortExterior L branch)
    (A : ∀ t, CohortInputBoxChart g (branch t).input (branch t).window) :
    CohortExteriorPiece I → Type
  | none => L.InnerSlot
  | some (.inl t) => Option (Fin (A t).count)
  | some (.inr _) => Unit

instance (p : CohortExteriorPiece I) : Fintype (X.UpperChoice inputChart p) := by
  rcases p with _ | ⟨t | t⟩ <;> dsimp [UpperChoice] <;> infer_instance

abbrev UpperSlot := Σ p, X.UpperChoice inputChart p

def upperBoxAt (p : CohortExteriorPiece I) : X.UpperChoice inputChart p → HalfOpenLatticeBox 3 :=
  match p with
  | none => L.innerBox
  | some (.inl t) => Option.elim' (branch t).window (inputChart t).box
  | some (.inr t) => fun _ => (branch t).linkCore

def upperBox (c : X.UpperSlot inputChart) : HalfOpenLatticeBox 3 := X.upperBoxAt inputChart c.1 c.2

def upperAdjacent (c d : X.UpperSlot inputChart) : Prop :=
  FatRectangularFaceAdjacent g (X.upperBox inputChart c) (X.upperBox inputChart d)

omit [Fintype I] in
theorem upperAdjacent_symm : Symmetric (X.upperAdjacent inputChart) :=
  fun _ _ h => fatRectangularFaceAdjacent_symm g h

section

omit [Fintype I]

theorem upperPiece_eq (p : CohortExteriorPiece I) :
    (Finset.univ.biUnion fun c : X.UpperChoice inputChart p =>
      (X.upperBoxAt inputChart p c).finsetCells) = cohortExteriorInner L branch p := by
  rcases p with _ | ⟨t | t⟩
  · exact L.innerNetwork_eq_biUnion.symm
  · change (Finset.univ : Finset (Option (Fin (inputChart t).count))).biUnion
      (fun c => (Option.elim' (branch t).window (inputChart t).box c).finsetCells) =
        (branch t).input ∪ (branch t).window.finsetCells
    have hC := (inputChart t).union_eq
    ext u
    have he : u ∈ (branch t).input ↔ ∃ c : Fin (inputChart t).count,
        u ∈ ((inputChart t).box c).finsetCells := by
      have hm := congrArg (fun W : Finset (Site 3) => u ∈ W) hC
      exact (Iff.of_eq hm.symm).trans (by simp only [Finset.mem_biUnion, Finset.mem_univ, true_and])
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, he]
    constructor
    · rintro ⟨_ | c, h⟩
      · exact Or.inr h
      · exact Or.inl ⟨c, h⟩
    · rintro (⟨c, h⟩ | h)
      · exact ⟨some c, h⟩
      · exact ⟨none, h⟩
  · change (Finset.univ : Finset Unit).biUnion
      (fun _ => (branch t).linkCore.finsetCells) = (branch t).linkCore.finsetCells
    simp

theorem upperBox_width (c : X.UpperSlot inputChart) (j : Fin 3) :
    g ≤ (X.upperBox inputChart c).upper j - (X.upperBox inputChart c).lower j := by
  rcases c with ⟨_ | ⟨t | t⟩, c⟩
  · exact L.innerCell_width c j
  · change Option (Fin (inputChart t).count) at c
    cases c with
    | some b => exact (inputChart t).fat b j
    | none =>
      have G := (branch t).armShell
      change g ≤ (branch t).window.upper j - (branch t).window.lower j
      by_cases hj : j = (branch t).axis
      · subst j
        rw [G.lower_end, G.upper_end]
        exact G.length
      · exact G.transverse j hj none
  · have G := (branch t).linkShell
    change g ≤ (branch t).linkCore.upper j - (branch t).linkCore.lower j
    by_cases hj : j = (branch t).axis
    · subst j
      rw [G.lower_end, G.upper_end]
      exact G.length
    · exact G.transverse j hj none

theorem upperBoxAt_subset_piece (p : CohortExteriorPiece I) (c : X.UpperChoice inputChart p) :
    (X.upperBoxAt inputChart p c).finsetCells ⊆ cohortExteriorInner L branch p := by
  intro u hu
  have hm : u ∈ Finset.univ.biUnion (fun d => (X.upperBoxAt inputChart p d).finsetCells) :=
    Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hu⟩
  exact X.upperPiece_eq inputChart p ▸ hm

theorem upperBox_pairwiseDisjoint (hg : 0 < g) :
    Pairwise (fun t s : X.UpperSlot inputChart =>
      Disjoint (X.upperBox inputChart t).finsetCells (X.upperBox inputChart s).finsetCells) := by
  rintro ⟨p, t⟩ ⟨q, s⟩ hne
  by_cases hp : p = q
  · subst q
    have he : t ≠ s := fun he => hne (congrArg (fun c : X.UpperChoice inputChart p =>
      (⟨p, c⟩ : X.UpperSlot inputChart)) he)
    rcases p with _ | ⟨p | p⟩
    · exact L.innerBox_pairwiseDisjoint hg he
    · change Option (Fin (inputChart p).count) at t s
      have hwin : Disjoint (branch p).input (branch p).window.finsetCells :=
        (branch p).inputDisjointArm.mono_right (((branch p).armShell.nested hg.le).finsetCells_subset)
      have hIn (c : Fin (inputChart p).count) : ((inputChart p).box c).finsetCells ⊆ (branch p).input := by
        intro u hu
        have hm : u ∈ Finset.univ.biUnion (fun j => ((inputChart p).box j).finsetCells) :=
          Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hu⟩
        exact (inputChart p).union_eq ▸ hm
      cases t <;> cases s
      · exact (he rfl).elim
      · exact hwin.symm.mono_right (hIn _)
      · exact hwin.mono_left (hIn _)
      · exact (inputChart p).disjoint (fun h => he (congrArg some h))
    · change Unit at t s
      exact (he (Subsingleton.elim (α := Unit) t s)).elim
  · exact (X.outerDisjoint hp).mono
      ((X.upperBoxAt_subset_piece inputChart p t).trans (X.innerPiece_subset_outer hg p))
      ((X.upperBoxAt_subset_piece inputChart q s).trans (X.innerPiece_subset_outer hg q))

theorem upperConnected (root : V) (hRoot : ∀ v, Relation.ReflTransGen L.roomAdjacent root v) :
    ∀ c, Relation.ReflTransGen (X.upperAdjacent inputChart) ⟨none, L.roomCoreSlot root⟩ c := by
  let reg (c : L.InnerSlot) : X.UpperSlot inputChart := ⟨none, c⟩
  let rootSlot := reg (L.roomCoreSlot root)
  have hReg (c : L.InnerSlot) : Relation.ReflTransGen (X.upperAdjacent inputChart) rootSlot (reg c) :=
    (L.inner_connected root hRoot c).lift reg (fun _ _ h => h)
  have hLink (t : I) : Relation.ReflTransGen (X.upperAdjacent inputChart) rootSlot ⟨some (.inr t), ()⟩ := by
    let T := branch t
    let arm : ↥(L.arms T.room) := ⟨annularArmIndex T.axis T.side, T.entrance⟩
    exact (hReg (L.roomArmSlot T.room arm)).tail (T.roomAttach.attach_inner_arm T.linkShell)
  rintro ⟨_ | ⟨t | t⟩, c⟩
  · exact hReg c
  · let B := branch t
    let A := inputChart t
    let atInput (j : Fin A.count) : X.UpperSlot inputChart := ⟨some (.inl t), some j⟩
    have hWin : Relation.ReflTransGen (X.upperAdjacent inputChart) rootSlot ⟨some (.inl t), none⟩ :=
      (hLink t).tail (fatRectangularFaceAdjacent_symm g B.windowAttach)
    have hIn : Relation.ReflTransGen (X.upperAdjacent inputChart) rootSlot (atInput A.entrance) :=
      hWin.tail (fatRectangularFaceAdjacent_symm g A.attaches)
    change Option (Fin A.count) at c
    cases c with
    | none => exact hWin
    | some j => exact hIn.trans ((A.connected j).lift atInput (fun _ _ h => h))
  · change Unit at c
    cases c
    exact hLink t

theorem exists_upperFaceFrame (D : ℕ) (hD : (D : ℤ) ≤ g) {t s : X.UpperSlot inputChart}
    (h : X.upperAdjacent inputChart t s) :
    ∃ W : OrientedFatFaceFrame (X.upperBox inputChart) D t s, ∀ j ≠ W.frame.axis,
      g - 2 * (D : ℤ) ≤ W.frame.box.upper j - W.frame.box.lower j :=
  exists_orientedFatFaceFrame_of_contact (X.upperBox inputChart) D g h
    (fun j => ⟨hD.trans (X.upperBox_width inputChart t j), hD.trans (X.upperBox_width inputChart s j)⟩)

end

theorem upper_union_eq :
    (Finset.univ.biUnion fun t : X.UpperSlot inputChart => (X.upperBox inputChart t).finsetCells) = X.inner := by
  have he : (Finset.univ.biUnion fun t : X.UpperSlot inputChart => (X.upperBox inputChart t).finsetCells) =
      (Finset.univ.biUnion fun p => Finset.univ.biUnion fun t : X.UpperChoice inputChart p =>
        (X.upperBoxAt inputChart p t).finsetCells) := by
    ext u
    simp only [upperBox, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨p, c⟩, h⟩ => ⟨p, c, h⟩, fun ⟨p, c, h⟩ => ⟨⟨p, c⟩, h⟩⟩
  rw [he, inner]
  exact Finset.biUnion_congr rfl (fun p _ => X.upperPiece_eq inputChart p)

theorem upper_slot_card_le :
    Fintype.card (X.UpperSlot inputChart) ≤ 7 * Fintype.card V + Fintype.card E + 4 * Fintype.card I := by
  rw [Fintype.card_sigma, Fintype.sum_option, Fintype.sum_sum_type]
  have hL := L.innerSlot_card_le
  have hA (t : I) : Fintype.card (X.UpperChoice inputChart (some (.inl t))) ≤ 3 := by
    change Fintype.card (Option (Fin (inputChart t).count)) ≤ 3
    rw [Fintype.card_option, Fintype.card_fin]
    exact Nat.succ_le_succ (inputChart t).count_le
  have hE (t : I) : Fintype.card (X.UpperChoice inputChart (some (.inr t))) = 1 := by
    change Fintype.card Unit = 1
    simp
  have hOne : (∑ t : I, Fintype.card (X.UpperChoice inputChart (some (.inl t)))) ≤ Fintype.card I * 3 := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun t _ => hA t))
  simp only [hE, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  change Fintype.card L.InnerSlot + (_ + Fintype.card I) ≤ _
  calc
    _ ≤ (7 * Fintype.card V + Fintype.card E) + (Fintype.card I * 3 + Fintype.card I) :=
      Nat.add_le_add hL (Nat.add_le_add_right hOne _)
    _ = _ := by ring

end

end ProtectedCohortExterior
end ContinuousRectangleTilings

