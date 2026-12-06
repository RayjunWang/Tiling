import Theorems.RectangleTilingsPatchChargeOutlet

/-! Read an incoming receiver packet as literal physical old holes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- A packet through its trimmed window leaves a bounded collection
of literal source-face holes. Their exact bounds apply in the source
cell's original coordinates, for either orientation of the frame. -/
theorem DirectedFacePacket.exists_sourceFragmentInventory
    {P : Finset (Box 3)} {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {M a K gap : ℕ} {src dst : V} (W : OrientedFatFaceFrame cell (a * M + gap) src dst)
    {q : RectangleChargeRing P}
    (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) q gap) (ha : 0 < a) :
    ∃ H : Fin packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = (cell src).finsetCells ∩ packet.region ∧
      (∀ p, (H p).IsNestedIn (cell src)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p j, ((H p).lower j = (cell src).lower j ∨ (gap : ℤ) ≤ (H p).lower j - (cell src).lower j) ∧
        ((H p).upper j = (cell src).upper j ∨ (gap : ℤ) ≤ (cell src).upper j - (H p).upper j)) ∧
      (Pairwise fun p r => (H p).SeparatedBy (H r) (gap : ℤ)) := by
  classical
  let F : RoutedFragmentHoles.Family (E := Unit) P cell M a K gap :=
    { source := fun _ => src
      target := fun _ => dst
      outer := fun _ => W
      charge := fun _ => q
      packet := fun _ => packet }
  let I (j : Fin packet.count) : F.Index := ⟨(), j⟩
  let H (j : Fin packet.count) := F.box src (I j)
  have hHere : src = W.frame.lowerCell ∨ src = W.frame.upperCell :=
    (W.key_pair src).mpr (Or.inl rfl)
  have hMem (j : Fin packet.count) : I j ∈ F.indices src := (F.mem_indices _ _).mpr hHere
  have hUnique : Pairwise (fun i j : Unit => Disjoint (F.outer i).frame.box.cells (F.outer j).frame.box.cells) := by
    intro i j hn
    exact (hn (Subsingleton.elim i j)).elim
  refine ⟨H, ?_, fun j => F.box_nested ha _ _ (hMem j),
    fun j k => ⟨(F.thickness _ _ k).1, (F.thickness src (I j) k).2.1⟩,
    fun j k => F.boundary_clearance ha _ _ (hMem j) k, ?_⟩
  · exact (F.literal src () hHere).symm
  · intro j k hjk
    have hn : I j ≠ I k := by
      intro he
      apply hjk
      cases he
      rfl
    exact F.separated ha hUnique src (hMem j) (hMem k) hn

end ContinuousRectangleTilings
