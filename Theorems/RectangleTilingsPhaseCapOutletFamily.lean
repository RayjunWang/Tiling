import Theorems.RectangleTilingsPhaseCapCellOutlet
import Theorems.RectangleTilingsIndependentPatchOutlets

/-! Simultaneous fixed-depth outlets for every reserved cap prism. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

/-- Each prism is independently tiled with a local outlet into its own
receiver. The bulk component alone has to accommodate the full number
of incoming fragments. The original cap thickness is fixed before it. -/
theorem TwoAxisCondition.exists_phaseCapOutletFamily_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ K : ℕ, ∀ gapFloor : ℕ, ∃ gap depth aperture : ℕ, gapFloor ≤ gap ∧ 0 < depth ∧
    ∀ {ι : Type} [Fintype ι] (cap room : ι → HalfOpenLatticeBox 3) (bulk : Finset (Site 3)),
      (∀ p j, (depth : ℤ) ≤ (cap p).upper j - (cap p).lower j) →
      (∀ p j, (depth : ℤ) ≤ (room p).upper j - (room p).lower j) →
      (∀ p, (room p).finsetCells ⊆ bulk) →
      (∀ p, Disjoint bulk (cap p).finsetCells) →
      (Pairwise fun p q => Disjoint (cap p).finsetCells (cap q).finsetCells) →
      (Pairwise fun p q => Disjoint (room p).finsetCells (room q).finsetCells) →
      (∀ p, FatRectangularFaceAdjacent (aperture : ℤ) (room p) (cap p)) →
      finiteRegionCharge P (bulk ∪ Finset.univ.biUnion (fun p => (cap p).finsetCells)) = 0 →
      ∃ count : ι → ℕ, ∃ hole : ∀ p, Fin (count p) → HalfOpenLatticeBox 3,
        let incoming := (Finset.univ : Finset ι).biUnion
          (fun p => (Finset.univ : Finset (Fin (count p))).biUnion fun j => (hole p j).finsetCells)
        (∀ p, count p ≤ K) ∧
        (∀ p j, (hole p j).IsNestedIn (room p)) ∧
        (∀ p j t, (a : ℤ) ≤ (hole p j).upper t - (hole p j).lower t ∧
          (hole p j).upper t - (hole p j).lower t ≤ 2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
        (∀ p j t,
          ((hole p j).lower t = (room p).lower t ∨ (gap : ℤ) ≤ (hole p j).lower t - (room p).lower t) ∧
          ((hole p j).upper t = (room p).upper t ∨ (gap : ℤ) ≤ (room p).upper t - (hole p j).upper t)) ∧
        (∀ p, Pairwise fun j k => (hole p j).SeparatedBy (hole p k) (gap : ℤ)) ∧
        ((finiteRegionCharge P (bulk \ incoming) = 0 → FiniteRegionTiling P (bulk \ incoming)) →
          FiniteRegionTiling P (bulk ∪ Finset.univ.biUnion (fun p => (cap p).finsetCells))) := by
  classical
  obtain ⟨D, hD, init⟩ := hP.exists_capCell_chargeOutlet_withFloors_three
  refine ⟨D, hD, ?_⟩
  intro M hM hCut
  obtain ⟨minimum, hMin, init⟩ := init M hM hCut
  refine ⟨minimum, hMin, ?_⟩
  intro a ha hPhase
  obtain ⟨K, init⟩ := init a ha hPhase
  refine ⟨K, ?_⟩
  intro floor
  obtain ⟨gap, depth, aperture, hg, hd, pull⟩ := init floor
  refine ⟨gap, depth, aperture, hg, hd, ?_⟩
  intro ι _ cap room bulk hCap hRoom hMem hNo hCapPair hRoomPair hFace hZero
  have hLocal (p : ι) := pull (cap p) (room p) (hCap p) (hRoom p)
    ((hNo p).mono_left (hMem p)).symm (hFace p)
  choose size hSize port hFits _ _ hFill hPacket hCharge H hRead hNested hWidth hGap hSep using hLocal
  let packet (p : ι) := (Finset.univ : Finset (Fin (size p))).biUnion fun j => (port p j).finsetCells
  let incoming := (Finset.univ : Finset ι).biUnion fun p =>
    (Finset.univ : Finset (Fin (size p))).biUnion fun j => (H p j).finsetCells
  have hPP : Pairwise fun p q => Disjoint (packet p) (packet q) := by
    intro p q hn
    apply Disjoint.mono (hFits p) (hFits q)
    apply Finset.disjoint_union_left.mpr
    exact ⟨Finset.disjoint_union_right.mpr ⟨hCapPair hn, ((hNo p).mono_left (hMem q)).symm⟩,
      Finset.disjoint_union_right.mpr ⟨(hNo q).mono_left (hMem p), hRoomPair hn⟩⟩
  have hInter (p : ι) : bulk ∩ packet p = (room p).finsetCells ∩ packet p := by
    ext u
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hBu, hP⟩
      rcases Finset.mem_union.mp (hFits p hP) with hC | hR
      · exact (Finset.disjoint_left.mp (hNo p) hBu hC).elim
      · exact ⟨hR, hP⟩
    · rintro ⟨hR, hP⟩
      exact ⟨hMem p hR, hP⟩
  have hRead' : incoming = (Finset.univ : Finset ι).biUnion fun p => bulk ∩ packet p := by
    unfold incoming
    apply Finset.biUnion_congr rfl
    intro p _
    exact (hRead p).trans (hInter p).symm
  refine ⟨size, H, hSize, hNested, hWidth, hGap, hSep, ?_⟩
  intro fill
  apply finiteRegionTiling_of_independentPatchOutlets (Finset.univ : Finset ι)
    (fun p => (cap p).finsetCells) packet bulk
    (fun {_} _ {_} _ h => hCapPair h) (fun p _ => hNo p) (fun {_} _ {_} _ h => hPP h)
    (fun p _ => (hFits p).trans (Finset.union_subset_union_right (hMem p)))
    (fun p _ => hFill p) (fun p _ => hPacket p)
    (fun p _ => (congrArg (finiteRegionCharge P) (hInter p)).trans (hCharge p)) hZero
  rw [← hRead']
  exact fill

end ContinuousRectangleTilings

