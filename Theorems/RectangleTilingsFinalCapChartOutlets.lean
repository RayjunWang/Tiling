import Theorems.RectangleTilingsProtectedFinalArrayCapStage
import Theorems.RectangleTilingsOuterCapGridEndpointArrays

/-! Read the reflected final stage on the literal endpoint-machine room. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000

noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

theorem exists_finalCapOf_chartOutlets {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale C portBound k : ℕ} (a : Fin k → Atom P) (hScale : 0 < scale)
    (base physical : Finset (Site 3)) (machine cell : HalfOpenLatticeBox 3)
    (gridWidth arrayGap height : ℕ) (start : ℤ) (U : Finset (Site 4))
    (S : LiteralMoviePorts M movie (start + (height : ℤ)) (C + (M : ℕ)) portBound true U)
    (hPhysical : physical ⊆ base)
    (hType : ∀ p, (a p).height = height)
    (hRow : cell.IsNestedIn (arrayGridStrip machine 0 gridWidth (height % (M : ℕ) + 1)))
    (hCol : cell.IsNestedIn (arrayGridStrip machine 1 gridWidth 0))
    (hRoom : ∀ p j, cell.lower j + (arrayGap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (arrayGap : ℤ) ≤ cell.upper j)
    (hApart : Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
      (arrayFootprint movie (a q) scale) (arrayGap : ℤ))
    (hWidths : ∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j)
    (guard : ℤ) (hGuard : Pairwise fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) :
    let F := Finset.univ.biUnion (fun p => (arrayFootprint movie (a p) scale).finsetCells)
    let occupied := extrudedRegion movie start height F
    let body := extrudedRegion movie start height (base \ physical)
    F ⊆ base → Disjoint occupied U → occupied ∪ U ⊆ body →
    FiniteRegionTiling P (body \ (occupied ∪ U)) →
    ∃ A : ArrayBoundary P movie scale, ∃ channels : Finset (Site 4),
    ∃ ports : LiteralMoviePorts M movie start (C + (M : ℕ)) portBound false channels,
      A.carriers.card = k ∧ (∀ p ∈ A.carriers, A.height p = height) ∧
      A.OutputRoomSlots M machine gridWidth arrayGap ∧
      (∀ p j, j ≠ ports.normal p → (C : ℤ) ≤ (ports.box p).upper j - (ports.box p).lower j) ∧
      Pairwise (fun p q => (ports.footprint p).SeparatedBy (ports.footprint q) guard) ∧
      (∃ e : Fin ports.count ≃ Fin S.count, ∀ p,
        ports.footprint p = S.footprint (e p) ∧ ports.normal p = S.normal (e p) ∧
        ∀ j, (ports.box p).upper j - (ports.box p).lower j = (S.box (e p)).upper j - (S.box (e p)).lower j) ∧
      PositiveArrayStage base A (ArrayBoundary.empty P movie scale)
        (extrudedRegion movie start height physical ∪ channels) start height := by
  classical
  intro F occupied body hBase hDis hSub hFill
  have hParts : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun p => (arrayFootprint movie (a p) scale).finsetCells) :=
    fun _ _ _ _ h => (hApart h).disjoint_finsetCells (Int.natCast_nonneg _)
  have hFn (p : Fin k) (_ : p ∈ (Finset.univ : Finset (Fin k))) :
      (arrayFootprint movie (a p) scale).finsetCells ⊆ base :=
    (Finset.subset_biUnion_of_mem _ (Finset.mem_univ p)).trans hBase
  have hRead : arrayInputPrefix Finset.univ movie scale start a = occupied := by
    change arrayInputPrefix Finset.univ movie scale start a =
      extrudedRegion movie start height (Finset.univ.biUnion fun p => (arrayFootprint movie (a p) scale).finsetCells)
    rw [arrayInputPrefix, extrudedRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    rw [hType p]
  obtain ⟨A, V, _, hFrom, hCard, ⟨e, hT⟩, hStage⟩ := exists_protectedFinalArrayCapStage
    Finset.univ a base physical start height (C + (M : ℕ)) portBound U S hScale hPhysical
    (fun p _ => hType p) hParts hFn (by rwa [hRead]) (by rwa [hRead]) (by rwa [hRead])
  have heightA (p : ArrayCarrier P) (hp : p ∈ A.carriers) : A.height p = height := by
    obtain ⟨r, _, hr⟩ := hFrom p hp
    exact (congrArg Atom.height hr).trans (hType r)
  refine ⟨A, _, V, by simpa only [Finset.card_univ, Fintype.card_fin] using hCard,
    heightA, ?_, ?_, ?_, ⟨e, hT⟩, hStage⟩
  · apply A.outputRoomSlots_of_room M machine cell gridWidth arrayGap (height % (M : ℕ))
      (fun p hp => congrArg (fun h => h % (M : ℕ)) (heightA p hp)) hRow hCol
    intro p hp
    obtain ⟨r, _, hr⟩ := hFrom p hp
    rw [hr]
    exact hRoom r
  · intro p j hj
    obtain ⟨_, hn, hw⟩ := hT p
    rw [hw j]
    exact hWidths (e p) j (by simpa only [hn] using hj)
  · intro p q hne
    rw [(hT p).1, (hT q).1]
    exact hGuard (fun he => hne (e.injective he))

end ContinuousRectangleTilings.ProjectedArray

