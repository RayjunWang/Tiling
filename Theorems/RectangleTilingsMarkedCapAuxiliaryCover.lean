import Theorems.RectangleTilingsCapMarkedCutAtlas
import Theorems.RectangleTilingsMarkedChartHoleFamilies

/-! Compile the cap's auxiliary core around an actual family of enlarged
array collars in one retained chart cell. -/

set_option autoImplicit false
set_option maxHeartbeats 9600000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem exists_uniform_markedCapAuxiliaryCover (M : ℕ+) (primitiveWidth : ℕ) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ chartCount K bound : ℕ, ∃ fat clear limit : ℕ, 0 < fat ∧
    ∀ {core : Finset (Site 3)} (A : ExteriorFatChart fat core) (mark : Fin A.count)
      (n : ℕ) (E : Fin n → HalfOpenLatticeBox 3),
    let shell := core \ Finset.univ.biUnion (fun p => (E p).finsetCells)
    A.count ≤ chartCount → n ≤ K →
    (∀ p, (E p).IsNestedIn (A.cell mark)) →
    (∀ p j, (minimum : ℤ) ≤ (E p).upper j - (E p).lower j ∧
      (E p).upper j - (E p).lower j ≤ (bound : ℤ)) →
    (∀ p, A.HoleClear clear mark (E p)) →
    Pairwise (fun p q => (E p).SeparatedBy (E q) (clear : ℤ)) →
    finiteRegionCharge (periodPalette M) shell = 0 →
    ∃ C : AuxiliaryBasePrimitiveCover M primitiveWidth limit shell,
      ∀ p j, (primitiveWidth : ℤ) ≤ (C.box p).upper j - (C.box p).lower j := by
  obtain ⟨minimum, hMin, build⟩ := exists_uniform_chartAuxiliaryCover M primitiveWidth
  refine ⟨minimum, hMin, ?_⟩
  intro chartCount K bound
  let levelCount := 2 * (chartCount + chartCount * K)
  obtain ⟨fat, clear, limit, hFat, _, fill⟩ := build chartCount K bound levelCount
  refine ⟨fat, clear, limit, hFat, ?_⟩
  intro core A mark n E shell hCount hn hNested hSize hClear hApart hZero
  let room (_ : Unit) (p : Fin n) := E p
  obtain ⟨counts, D, hCountD, hND, hSizeD, hClearD, hApartD, hExact⟩ := A.install_markedHoleFamilies
    (fun _ : Unit => mark) (fun u v _ => Subsingleton.elim u v) (fun _ : Unit => n) room K minimum bound clear
    (fun _ => hn) (fun _ => hNested) (fun _ => hSize) (fun _ => hClear) (fun _ _ _ h => hApart h)
  obtain ⟨levels, hLevels, hCells, hHoles⟩ := A.exists_markedCutAtlas counts D chartCount K hCount hCountD
  have hRegion : core \ Finset.univ.biUnion (fun v => Finset.univ.biUnion fun p => (D v p).finsetCells) = shell := by
    rw [hExact]
    simp only [Finset.univ_unique, Finset.singleton_biUnion, room, shell]
  obtain ⟨C, hC⟩ := fill A counts D levels hCount hCountD hND hSizeD hClearD hApartD hLevels hCells hHoles
    (hRegion.symm ▸ hZero)
  exact ⟨C.castRegion hRegion, hC⟩

end ContinuousRectangleTilings
