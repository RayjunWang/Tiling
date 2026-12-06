import Theorems.RectangleTilingsAlignedPrivateCollector
import Theorems.RectangleTilingsProducerCollarInventory

/-! Absorb actual cap and native producer packets on their selected common
collector. The early producer gaps and packet counts can vary by type. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition

theorem TwoAxisCondition.exists_alignedHeterogeneousProducerPacketFill_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldCount : ℕ, ∃ oldClear : ℕ, 0 < oldClear ∧
    ∀ N : ℕ, ∀ alignment : ℕ+, ∃ mesh : ℕ+, (M : ℕ) ∣ (mesh : ℕ) ∧ (alignment : ℕ) ∣ (mesh : ℕ) ∧
    ∀ {κ ι : Type} [Fintype κ] {J : Finset ι}
      {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
      {normal : ι → Fin 3} {own : κ → ι}
      {producerBox : κ → HalfOpenLatticeBox 3} {producerK producerGap : κ → ℕ}
      (X : ∀ i, ExteriorReceiver P M a (producerK i) (producerGap i) (producerBox i))
      {height : κ → ℕ}
      {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ}
      {rodCount width gap margin length : ℕ}
      {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
      (_S : PrivateWrapper.SelectedPlacement J T R normal own
        (fun i => (X i).sourceCollarStart (height i)) height B lower upper phase
        N rodCount mesh width mesh gap margin length q y level spineY),
    ∀ left right : ℤ, (mesh : ℤ) ≤ right - left →
    (∀ i, left ≤ q i 0 ∧ q i 0 + (mesh : ℤ) ≤ right) →
    (∀ i, (mesh : ℕ) ≤ height i) → (mesh : ℕ) ≤ length → (mesh : ℕ) ≤ gap →
    (∀ i v, v ∈ live mesh (T i) (q i) (y i) → ∀ j,
      (mesh : ℤ) ≤ (primitive mesh (T i) (q i) (y i) v).upper j - (primitive mesh (T i) (q i) (y i) v).lower j) →
    (∀ i, (X i).packet.count ≤ oldCount) →
    (∀ i, (X i).axis = 0) →
    (∀ i, a * (M : ℕ) + producerGap i ≤ (X i).height) →
    (∀ i, (X i).height ≤ height i) → (∀ i, oldClear ≤ producerGap i) →
    (∀ i j, (T i).lower j ≤ (X i).frame.frame.box.lower j.succ ∧
      (X i).frame.frame.box.upper j.succ ≤ (T i).upper j) →
    let start := fun i => (X i).sourceCollarStart (height i)
    let arena := PrivateWrapper.arena mesh T q y start height level length left right spineY
    let ports := Finset.univ.biUnion (fun i => (X i).output)
    (∀ i, (X i).output ⊆ arena) ∧
    (Pairwise fun i j => Disjoint (X i).output (X j).output) ∧
    (finiteRegionCharge P (arena \ ports) = 0 → FiniteRegionTiling P (arena \ ports)) := by
  classical
  obtain ⟨D, hD, init⟩ := hP.exists_alignedPrivateCollector_edges_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, init⟩ := init M hM hDM
  refine ⟨minimum, hMinimum, fun a ha haM oldCount => ?_⟩
  obtain ⟨_, _, oldClear, _, hClear, init⟩ := init a ha haM oldCount (2 * (a * (M : ℕ)))
  refine ⟨oldClear, hClear, fun N alignment => ?_⟩
  obtain ⟨mesh, hMesh, hAlignment, fill⟩ := init N alignment
  refine ⟨mesh, hMesh, hAlignment, ?_⟩
  intro κ ι _ J T R normal own producerBox producerK producerGap X height B lower upper phase
    rodCount width gap margin length q y level spineY S left right hSpineWidth hColumnRange hHeight hLength hGap hLive hCount
    hAxis hDepth hOutputHeight hOutputGap hFrame start arena ports
  choose H hH using fun i => (X i).exists_sourceCollarInventory (hMinimum.trans_le ha) (hAxis i) (hDepth i)
    (height i) oldClear (hOutputHeight i) (hOutputGap i) (T i) (hFrame i)
  have hPacket (i : κ) : (X i).output ⊆ (tailPrismBox (start i) (height i) (T i)).finsetCells := by
    intro u hu
    rw [← (hH i).1] at hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
    exact ((hH i).2.1 p).finsetCells_subset hp
  have hLocal (i : κ) : (tailPrismBox (start i) (height i) (T i)).finsetCells ⊆ arena := by
    exact (PrivateWrapper.nativeRoom_subset_localArena mesh T q y start height i).trans
      (PrivateWrapper.local_subset_arena mesh T q y start height level length left right spineY
        (fun it j => (S.sourceInside it j).2.1) S.sourceX i)
  refine ⟨fun i => (hPacket i).trans (hLocal i), S.port_families_pairwise_disjoint _ hPacket, ?_⟩
  have hHoleExact : (Finset.univ.biUnion fun i => Finset.univ.biUnion fun p => (H i p).finsetCells) = ports :=
    Finset.biUnion_congr rfl (fun i _ => (hH i).1)
  have result := fill S left right hSpineWidth hColumnRange hHeight hLength hGap hLive (fun i => (X i).packet.count) H hCount
    (fun i => (hH i).2.1)
    (fun i p j => ⟨(Int.ofNat_le.mpr ha).trans ((hH i).2.2.1 p j).1,
      by simpa only [Nat.cast_mul, Nat.cast_ofNat] using ((hH i).2.2.1 p j).2⟩)
    (fun i => (hH i).2.2.2.1)
    (fun i => (hH i).2.2.2.2.1)
    (fun i => (hH i).2.2.2.2.2.1)
    (fun i => (hH i).2.2.2.2.2.2)
  rw [hHoleExact] at result
  exact result

end ContinuousRectangleTilings

