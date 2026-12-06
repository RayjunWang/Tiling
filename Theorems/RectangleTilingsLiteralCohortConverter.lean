import Theorems.RectangleTilingsCohortCoreCover
import Theorems.RectangleTilingsPhysicalCohortOutputs
import Theorems.RectangleTilingsAuxiliaryBaseCompiler

/-!
# A positive converter at an actual event height

The lower network has a literal two-periodic-side cover.
The upper auxiliary cover retains whole primitives, and the exterior
uses a genuine projected-original tiling. The positive converter
leaves only the stated input, output, and top export regions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def literalPrefixRegion (i : Fin 4) (start cut : ℤ) (U : Finset (Site 3)) : Finset (Site 4) :=
  extrudedRegion i start (cut - start).toNat U

def literalTailRegion (i : Fin 4) (cut top : ℤ) (U : Finset (Site 3)) : Finset (Site 4) :=
  extrudedRegion i cut (top - cut).toNat U

theorem TwoAxisCondition.exists_positiveLiteralCohortConverter_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ lower upper : ℕ, 0 < lower ∧ 0 < upper ∧
      ∀ (i : Fin 4) (start cut : ℤ) (height bound : ℕ)
        (D F N T : Finset (Site 3)) (_lowerCover : CohortCoreCover M lower N)
        (upperCover : AuxiliaryBasePrimitiveCover M upper bound ((F ∪ N) \ T)),
        start + (lower : ℤ) ≤ cut → cut + (upper : ℤ) ≤ start + (height : ℤ) →
        (M : ℕ) ∣ height → F ∪ N ⊆ D → Disjoint F N → T ⊆ F ∪ N →
        FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P i) (D \ (F ∪ N)) →
        ∃ exports : Fin upperCover.count → HalfOpenLatticeBox 4,
          let top := start + (height : ℤ)
          let ports := Finset.univ.biUnion fun t => (exports t).finsetCells
          (∀ t, let support := i.succAbove (upperCover.normal t)
            (exports t).lower support = (upperCover.box t).lower (upperCover.normal t) ∧
            (exports t).upper support = (upperCover.box t).upper (upperCover.normal t) ∧
            (exports t).upper i = top ∧
            ∀ j ≠ support, 0 < (exports t).upper j - (exports t).lower j ∧
              (exports t).upper j - (exports t).lower j ≤ (upper : ℤ)) ∧
          Pairwise (fun t s => Disjoint (exports t).finsetCells (exports s).finsetCells) ∧
          ports ⊆ literalTailRegion i cut top ((F ∪ N) \ T) ∧
          FiniteRegionTiling P (extrudedRegion i start height D \
            ((literalPrefixRegion i start cut F ∪ literalTailRegion i cut top T) ∪ ports)) ∧
          finiteRegionCharge P ports = finiteRegionCharge P (literalTailRegion i cut top ((F ∪ N) \ T)) := by
  obtain ⟨L, hL, fillLower⟩ := CohortCoreCover.exists_originalPrefix_threshold hP
  obtain ⟨U, hU, fillUpper⟩ := hP.exists_auxiliaryBaseBandRetiling_threshold_four M hM
  refine ⟨L, U, hL, hU, ?_⟩
  intro i start cut height bound D F N T lowerCover upperCover hBefore hAfter hDiv hFit hDisjoint hT hExterior
  dsimp only
  let front := (cut - start).toNat
  let rear := (start + (height : ℤ) - cut).toNat
  have hfront : (front : ℤ) = cut - start :=
    Int.toNat_of_nonneg (by have h := Int.natCast_nonneg L; omega)
  have hrear : (rear : ℤ) = start + (height : ℤ) - cut :=
    Int.toNat_of_nonneg (by have h := Int.natCast_nonneg U; omega)
  have hcut : start + (front : ℤ) = cut := by omega
  have htop : cut + (rear : ℤ) = start + (height : ℤ) := by omega
  have hHeight : front + rear = height := by omega
  have hminF : L ≤ front := by omega
  have hminR : U ≤ rear := by omega
  have hlower : FiniteRegionTiling P (extrudedRegion i start front ((F ∪ N) \ F)) := by
    rw [Finset.union_sdiff_cancel_left hDisjoint]
    exact fillLower M hM N lowerCover i start front hminF
  have houter : FiniteRegionTiling P (extrudedRegion i start (front + rear) (D \ (F ∪ N))) := by
    rw [hHeight]
    exact hExterior.extruded i start height (fun R hR => (hM R hR i).trans hDiv)
  obtain ⟨exports, hPorts, hDisj, hSub, hUpper, hCharge⟩ :=
    fillUpper bound ((F ∪ N) \ T) upperCover i cut rear hminR
  let ports := (Finset.univ : Finset (Fin upperCover.count)).biUnion (fun t => (exports t).finsetCells)
  have ht : FiniteRegionTiling P
      (extrudedRegion i (start + (front : ℤ)) rear ((F ∪ N) \ T) \ ports) := by
    rw [hcut]
    exact hUpper
  have hs : ports ⊆ extrudedRegion i (start + (front : ℤ)) rear ((F ∪ N) \ T) := by
    rw [hcut]
    exact hSub
  have hall := networkPrefix_assemble_with_exports i start front rear D (F ∪ N) F T ports
    hFit Finset.subset_union_left hT hs houter hlower ht
  refine ⟨exports, ?_, hDisj, hSub, ?_, hCharge⟩
  · intro t
    have ht := hPorts t
    dsimp only at ht ⊢
    rw [htop] at ht
    exact ht
  · change FiniteRegionTiling P (extrudedRegion i start height D \
      ((extrudedRegion i start front F ∪ extrudedRegion i cut rear T) ∪ ports))
    rw [hHeight, hcut] at hall
    exact hall

end ContinuousRectangleTilings

