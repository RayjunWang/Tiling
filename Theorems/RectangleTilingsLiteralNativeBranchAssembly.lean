import Theorems.RectangleTilingsNativeBranchBulk
import Theorems.RectangleTilingsNativePacketBulkJoin

/-! Join actual early auxiliary pieces to their late punctured bulk. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

/-- Two native branches may lie in the same raw enclosure. Their
literal occupied regions are disjoint, so the proof only uses those
regions when joining the auxiliary tilings. -/
theorem FiniteRegionTiling.join_nativeBranchPackets {H : Finset (Box 3)}
    {κ : Type} [Fintype κ] (bulk arrays : Finset (Site 3))
    (branch packet : κ → Finset (Site 3))
    (hBranchPair : Pairwise (fun i j => Disjoint (branch i) (branch j)))
    (hBranchBulk : ∀ i, Disjoint (branch i) bulk)
    (hPacket : ∀ i, packet i ⊆ bulk \ arrays)
    (hPacketPair : Pairwise fun i j => Disjoint (packet i) (packet j))
    (localPositive : ∀ i, FiniteRegionTiling H (branch i ∪ packet i))
    (hZero : finiteRegionCharge H ((bulk \ arrays) ∪ Finset.univ.biUnion branch) = 0)
    (bulkPositive : finiteRegionCharge H ((bulk \ arrays) \ Finset.univ.biUnion packet) = 0 →
      FiniteRegionTiling H ((bulk \ arrays) \ Finset.univ.biUnion packet)) :
    FiniteRegionTiling H ((bulk \ arrays) ∪ Finset.univ.biUnion branch) := by
  classical
  let raw := Finset.univ.biUnion branch
  let rest := bulk \ arrays
  let base := rest ∪ raw
  have hRaw (i : κ) : branch i ⊆ raw := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  have hRest : Disjoint rest raw := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp (hBranchBulk i) hi (Finset.mem_sdiff.mp hx).1
  have hExt : base \ ((∅ : Finset (Site 3)) ∪ raw) = rest := by
    simp only [base, Finset.empty_union]
    exact Finset.union_sdiff_cancel_right hRest
  have hOutput (i : κ) (_hi : i ∈ (Finset.univ : Finset κ)) :
      packet i ⊆ base \ (∅ ∪ Finset.univ.biUnion branch) := by
    rw [hExt]
    exact hPacket i
  have hEmpty : (Finset.univ.biUnion (fun _ : κ => (∅ : Finset (Site 3)))) = ∅ := by
    ext x
    simp
  have hWhole : finiteRegionCharge H (base \ ((∅ : Finset (Site 3)) ∪ Finset.univ.biUnion (fun _ : κ => ∅))) = 0 := by
    simpa [hEmpty, base, rest, raw] using hZero
  have hTiling := FiniteRegionTiling.close_nativePacketBulk (P := H) (Finset.univ : Finset κ)
    base ∅ branch (fun _ => ∅) packet (fun i _ => by simpa using (hRaw i).trans Finset.subset_union_right)
    (fun _ _ => Finset.empty_subset _) (fun _ _ _ _ h => hBranchPair h) hOutput
    (fun _ _ _ _ h => hPacketPair h) (fun i _ => by simpa using localPositive i) (by rw [hExt]; exact bulkPositive)
    hWhole
  simpa [hEmpty, base, rest, raw] using hTiling

end ContinuousRectangleTilings
