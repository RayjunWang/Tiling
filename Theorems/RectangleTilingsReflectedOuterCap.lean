import Theorems.RectangleTilingsAuxiliaryBaseCompiler
import Theorems.RectangleTilingsArrayBoundaryJoins
import Theorems.RectangleTilingsReflections
import Theorems.RectangleTilingsLongHoleExport

/-! Compile an arbitrary-height top cap with its exports facing inward. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

theorem reflectRegion_movie_extruded (i : Fin 4) (c start : ℤ) (height : ℕ) (base : Finset (Site 3)) :
    reflectRegion i c (extrudedRegion i start height base) =
      extrudedRegion i (c - (start + (height : ℤ))) height base := by
  ext u
  rw [mem_reflectRegion, mem_extrudedRegion, mem_extrudedRegion]
  have hBase : i.removeNth (reflectSite i c u) = i.removeNth u := by
    funext j
    change Function.update u i (c - 1 - u i) (i.succAbove j) = u (i.succAbove j)
    exact Function.update_of_ne (Fin.succAbove_ne i j) _ _
  rw [hBase]
  simp only [reflectSite, Function.update_self]
  constructor
  · rintro ⟨hl, hh, hb⟩
    exact ⟨by omega, by omega, hb⟩
  · rintro ⟨hl, hh, hb⟩
    exact ⟨by omega, by omega, hb⟩

theorem reflectRegion_biUnion_boxes {d : ℕ} {ι : Type*} (i : Fin d) (c : ℤ)
    (I : Finset ι) (B : ι → HalfOpenLatticeBox d) :
    reflectRegion i c (I.biUnion (fun j => (B j).finsetCells)) =
      I.biUnion (fun j => ((B j).reflect i c).finsetCells) := by
  ext u
  simp only [mem_reflectRegion, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hu⟩
    refine ⟨j, hj, ?_⟩
    rw [← reflectRegion_box, mem_reflectRegion]
    exact hu
  · rintro ⟨j, hj, hu⟩
    rw [← reflectRegion_box] at hu
    exact ⟨j, hj, (mem_reflectRegion _ _ _ _).mp hu⟩

open ProjectedArray

/-- Compile a final cap with its literal incoming arrays and channels on
the inner face. No divisibility of the cap's movie height is required. -/
theorem TwoAxisCondition.exists_reflectedAuxiliaryFinalCap_four {P : Finset (Box 4)}
    (hP : ContinuousRectangleTilings.TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ {ι : Type*} (I : Finset ι) (atoms : ι → Atom P)
      (movie : Fin 4) (scale : ℕ) (V : Finset (Site 3)) (start : ℤ) (height bound : ℕ),
      minimum ≤ height → (∀ j ∈ I, (atoms j).height = height) →
      let T := I.biUnion (fun j => (arrayFootprint movie (atoms j) scale).finsetCells)
      T ⊆ V → ∀ cover : AuxiliaryBasePrimitiveCover M minimum bound (V \ T),
      ∃ Q : Fin cover.count → HalfOpenLatticeBox 4,
        let full := extrudedRegion movie start height V
        let incoming := arrayInputPrefix I movie scale start atoms
        let ports := Finset.univ.biUnion (fun k => (Q k).finsetCells)
        (∀ k, let support := movie.succAbove (cover.normal k)
          (Q k).lower support = (cover.box k).lower (cover.normal k) ∧
          (Q k).upper support = (cover.box k).upper (cover.normal k) ∧
          (Q k).lower movie = start ∧
          ((M : ℕ) : ℤ) ∣ (Q k).upper support - (Q k).lower support ∧
          ∀ j ≠ support, 0 < (Q k).upper j - (Q k).lower j ∧
            (Q k).upper j - (Q k).lower j ≤ (minimum : ℤ)) ∧
        Pairwise (fun k l => Disjoint (Q k).finsetCells (Q l).finsetCells) ∧
        incoming ∪ ports ⊆ full ∧ Disjoint incoming ports ∧
        FiniteRegionTiling P (full \ (incoming ∪ ports)) := by
  classical
  obtain ⟨minimum, hMin, compile⟩ := hP.exists_auxiliaryBaseBandRetiling_threshold_four M hM
  refine ⟨minimum, hMin, ?_⟩
  intro ι I atoms movie scale V start height bound hHeight hType T hT cover
  obtain ⟨raw, hRaw, hDisj, hInside, hTile, _⟩ := compile bound (V \ T) cover movie start height hHeight
  let c := start + start + (height : ℤ)
  let Q (k : Fin cover.count) := (raw k).reflect movie c
  have hRefl (B : Finset (Site 3)) : reflectRegion movie c (extrudedRegion movie start height B) =
      extrudedRegion movie start height B := by
    rw [reflectRegion_movie_extruded]
    have he : c - (start + (height : ℤ)) = start := by unfold c; omega
    rw [he]
  let rawPorts := Finset.univ.biUnion fun k => (raw k).finsetCells
  let ports := Finset.univ.biUnion fun k => (Q k).finsetCells
  have hPorts : reflectRegion movie c rawPorts = ports := reflectRegion_biUnion_boxes movie c Finset.univ raw
  have hRead : arrayInputPrefix I movie scale start atoms = extrudedRegion movie start height T := by
    rw [arrayInputPrefix, extrudedRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro k hk
    rw [hType k hk]
  have hPInside : ports ⊆ extrudedRegion movie start height (V \ T) := by
    rw [← hPorts, ← hRefl]
    intro u hu
    exact (mem_reflectRegion _ _ _ _).mpr (hInside ((mem_reflectRegion _ _ _ _).mp hu))
  have hPPos := hTile.reflect movie c
  change FiniteRegionTiling P
    (reflectRegion movie c (extrudedRegion movie start height (V \ T) \ rawPorts)) at hPPos
  rw [reflectRegion_sdiff, hRefl, hPorts, extrudedRegion_sdiff_set] at hPPos
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    let j := movie.succAbove (cover.normal k)
    have hJ : j ≠ movie := Fin.succAbove_ne _ _
    have hLo : (Q k).lower j = (raw k).lower j := by simp [Q, HalfOpenLatticeBox.reflect, Function.update_of_ne hJ]
    have hHi : (Q k).upper j = (raw k).upper j := by simp [Q, HalfOpenLatticeBox.reflect, Function.update_of_ne hJ]
    have hSupportLo := hLo.trans (hRaw k).1
    have hSupportHi := hHi.trans (hRaw k).2.1
    refine ⟨hSupportLo, hSupportHi, ?_, ?_, ?_⟩
    · have hi := (hRaw k).2.2.1
      simp only [Q, HalfOpenLatticeBox.reflect, Function.update_self, c]
      omega
    · rw [hSupportLo, hSupportHi]
      exact (cover.geometry k).supportPeriod
    · intro t ht
      have hf := (hRaw k).2.2.2 t ht
      by_cases ht' : t = movie
      · subst t
        simp only [Q, HalfOpenLatticeBox.reflect, Function.update_self]
        omega
      · simpa only [Q, HalfOpenLatticeBox.reflect, Function.update_of_ne ht'] using hf
  · intro k l hkl
    apply Finset.disjoint_left.mpr
    intro u hu hv
    rw [← reflectRegion_box, mem_reflectRegion] at hu hv
    exact Finset.disjoint_left.mp (hDisj hkl) hu hv
  · rw [hRead]
    refine Finset.union_subset ?_ ?_
    · intro u hu
      obtain ⟨hl, hh, hv⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hT hv⟩
    · refine hPInside.trans ?_
      rw [extrudedRegion_sdiff_set]
      exact Finset.sdiff_subset
  · rw [hRead]
    have hd : Disjoint (extrudedRegion movie start height T) (extrudedRegion movie start height (V \ T)) := by
      rw [extrudedRegion_sdiff_set]
      exact Finset.sdiff_disjoint.symm
    exact hd.mono_right hPInside
  · rw [hRead]
    have he : (extrudedRegion movie start height V \ extrudedRegion movie start height T) \ ports =
        extrudedRegion movie start height V \ (extrudedRegion movie start height T ∪ ports) := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [← he]
    exact hPPos

end ContinuousRectangleTilings
