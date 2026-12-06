import Theorems.RectangleTilingsActualSparsePacketFragments

/-!
# Finite labelled directional residual certificates

Real carrier labels are injected into a fixed `Fin K` without changing
any literal hole, designated kind or residual site. The checked sum of
owner-fragment charges gives exactly zero residual charge.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_directionalResidualCertificate_of_balanced_holes
    (P : Finset (Box 4)) (M : ℕ) (movie : Fin 4) (g0 K B0 G : ℕ)
    (ambient : HalfOpenLatticeBox 4) {ι : Type*} (S : Finset ι)
    (box : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie)
    (hcard : S.card ≤ K)
    (hadmissible : ∀ j ∈ S, DirectionalHoleAdmissible ambient (box j) movie M g0 B0 G (kind j))
    (hsep : (S : Set ι).Pairwise fun j k => (box j).SeparatedBy (box k) (G : ℤ))
    (hbalance : (∑ j ∈ S, finiteRegionCharge P (box j).finsetCells) = finiteRegionCharge P ambient.finsetCells) :
    Nonempty (DirectionalResidualCertificate P M movie g0 K B0 G ambient
      (ambient.finsetCells \ S.biUnion (fun j => (box j).finsetCells))) := by
  let index : ↥S → Fin K := finiteSupportIndex S K hcard
  have hinj : Function.Injective index := finiteSupportIndex_injective S K hcard
  let holes : Finset (Fin K) := Finset.univ.image index
  let box' (h : Fin K) := if hex : ∃ j : ↥S, index j = h then box hex.choose.val else ambient
  let kind' (h : Fin K) := if hex : ∃ j : ↥S, index j = h then kind hex.choose.val else DirectionalHoleKind.bounded
  have hbox (j : ↥S) : box' (index j) = box j.val := by
    have hj : ∃ k : ↥S, index k = index j := ⟨j, rfl⟩
    dsimp only [box']
    rw [dif_pos hj]
    exact congrArg (fun k : ↥S => box k.val) (hinj hj.choose_spec)
  have hkind (j : ↥S) : kind' (index j) = kind j.val := by
    have hj : ∃ k : ↥S, index k = index j := ⟨j, rfl⟩
    dsimp only [kind']
    rw [dif_pos hj]
    exact congrArg (fun k : ↥S => kind k.val) (hinj hj.choose_spec)
  have hunion : holes.biUnion (fun h => (box' h).finsetCells) = S.biUnion (fun j => (box j).finsetCells) := by
    ext z
    constructor
    · intro hz
      obtain ⟨h, hh, hz⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hh
      rw [hbox] at hz
      exact Finset.mem_biUnion.mpr ⟨j.val, j.property, hz⟩
    · intro hz
      obtain ⟨j, hj, hz⟩ := Finset.mem_biUnion.mp hz
      let j' : ↥S := ⟨j, hj⟩
      refine Finset.mem_biUnion.mpr ⟨index j', Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩, ?_⟩
      rw [hbox]
      exact hz
  have hsub : S.biUnion (fun j => (box j).finsetCells) ⊆ ambient.finsetCells := by
    intro z hz
    obtain ⟨j, hj, hz⟩ := Finset.mem_biUnion.mp hz
    exact (hadmissible j hj).nested.finsetCells_subset hz
  have hdisj : (S : Set ι).PairwiseDisjoint (fun j => (box j).finsetCells) := by
    intro j hj k hk hne
    exact (hsep hj hk hne).disjoint_finsetCells (Nat.cast_nonneg _)
  have hcharge : finiteRegionCharge P (S.biUnion (fun j => (box j).finsetCells)) = finiteRegionCharge P ambient.finsetCells := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hdisj]
    exact hbalance
  refine ⟨{
    holes := holes
    box := box'
    kind := kind'
    admissible := ?_
    separated := ?_
    literal_residual := by rw [hunion]
    charge_zero := ?_ }⟩
  · intro h hh
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hh
    rw [hbox, hkind]
    exact hadmissible j.val j.property
  · intro h hh k hk hne
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hk
    rw [hbox, hbox]
    apply hsep j.property l.property
    intro he
    apply hne
    exact congrArg index (Subtype.ext he)
  · rw [finiteRegionCharge_sdiff_of_subset P _ _ hsub, hcharge, sub_self]

end ContinuousRectangleTilings
