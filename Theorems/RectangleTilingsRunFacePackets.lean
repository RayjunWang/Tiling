import Theorems.RectangleTilingsFiniteChargeCatalogue
import Theorems.RectangleTilingsProjectedPositiveLift

/-!
# Positive face packets on literal four-dimensional runs

The projected packet has a fixed count before the normal run length or
its lane positions are chosen. Its original-grid carriers lift through the
literal interval, preserving each face-half charge.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

private theorem faceSideCharge_biUnion {d : ℕ} {ι : Type*} (P : Finset (Box d)) (i : Fin d)
    (positive : Bool) (s : Finset ι) (U : ι → Finset (Site d))
    (h : (s : Set ι).PairwiseDisjoint U) :
    faceSideCharge P i positive (s.biUnion U) = ∑ k ∈ s, faceSideCharge P i positive (U k) := by
  classical
  let p (u : Site d) := if positive then 0 ≤ u i else u i < 0
  have he : (s.biUnion U).filter p = s.biUnion (fun k => (U k).filter p) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    aesop
  have hd : (s : Set ι).PairwiseDisjoint (fun k => (U k).filter p) := by
    intro a ha b hb hne
    exact (h ha hb hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold faceSideCharge finiteRegionCharge
  change (∑ u ∈ (s.biUnion U).filter p, _) = ∑ k ∈ s, ∑ u ∈ (U k).filter p, _
  rw [he, Finset.sum_biUnion hd]

/-- For any projected face weight, obtain disjoint four-dimensional
original-grid rods crossing the specified face. Their long interval
and their two face-half charges are exact. -/
theorem TwoAxisCondition.exists_positive_run_face_packet {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) (axes : Fin 3 ≃ Fin 3)
    (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (c : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P i)) :
    ∃ m : ℕ, ∀ (origin : Site 3) (gap : ℕ) (start : ℤ) (L : ℕ) (hML : M ∣ L),
      ∃ (tile : Fin m → ↥P) (B : Fin m → HalfOpenLatticeBox 4),
        let extent : ℤ := ((a * M : ℕ) : ℤ)
        let pitch : ℤ := extent + (M : ℤ) + (gap : ℤ)
        let U := (Finset.univ : Finset (Fin m)).biUnion (fun k => (B k).finsetCells)
        let Φ := projectedRunChargeMap P i M (fun R hR => hM R hR i) start L hML
        (Pairwise fun k l => Disjoint (B k).cells (B l).cells) ∧
        (∀ k, (B k).lower i = start ∧ (B k).upper i = start + (L : ℤ)) ∧
        (∀ k j, ((tile k).val j : ℤ) ∣ (B k).upper j - (B k).lower j) ∧
        (∀ k j, (a : ℤ) ≤ (B k).upper (i.succAbove j) - (B k).lower (i.succAbove j)) ∧
        (∀ k, -extent ≤ (B k).lower (i.succAbove (axes 0)) ∧
          (B k).lower (i.succAbove (axes 0)) ≤ -(a : ℤ) ∧
          (a : ℤ) ≤ (B k).upper (i.succAbove (axes 0)) ∧
          (B k).upper (i.succAbove (axes 0)) ≤ extent) ∧
        (∀ k j, j ≠ axes 0 →
          origin j + (k.val : ℤ) * pitch ≤ (B k).lower (i.succAbove j) ∧
          (B k).upper (i.succAbove j) + (gap : ℤ) ≤ origin j + ((k.val : ℤ) + 1) * pitch) ∧
        FiniteRegionTiling P U ∧
        faceSideCharge P (i.succAbove (axes 0)) false U = Φ c ∧
        faceSideCharge P (i.succAbove (axes 0)) true U = -(Φ c) := by
  classical
  let Q := ContinuousRectangleTilings.deleteAxisPalette P i
  have hQ : TwoAxisCondition Q := hP.deleteAxisPalette i
  have hMQ : ∀ R ∈ Q, ∀ j : Fin 3, (R j : ℕ) ∣ M := by
    intro R hR j
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
    exact hM S hS (i.succAbove j)
  obtain ⟨m, hpacket⟩ := hQ.exists_separated_positive_face_packet axes M a hMpos ha haM hMQ c
  refine ⟨m, fun origin gap start L hML => ?_⟩
  obtain ⟨R, C, hdisj, hgrid, hface, hlane, htile, hneg, hpos⟩ := hpacket origin gap
  let B (k : Fin m) := extrudedBox i start L (C k)
  let tile (k : Fin m) : ↥P := originalOfProjected P i (R k)
  let U := (Finset.univ : Finset (Fin m)).biUnion (fun k => (B k).finsetCells)
  have hL (S : Box 4) (hS : S ∈ P) : (S i : ℕ) ∣ L := (hM S hS i).trans hML
  have hBox (k : Fin m) : (B k).finsetCells = extrudedRegion i start L (C k).finsetCells :=
    (extrudedRegion_box i start L (C k)).symm
  have hdisjC : Pairwise fun k l => Disjoint (C k).finsetCells (C l).finsetCells := by
    intro k l hkl
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Set.disjoint_left.mp (hdisj hkl)
      (((C k).mem_finsetCells_iff u).mp hu) (((C l).mem_finsetCells_iff u).mp hv)
  have hdisjB : Pairwise fun k l => Disjoint (B k).finsetCells (B l).finsetCells := by
    intro k l hkl
    rw [hBox k, hBox l]
    exact extrudedRegion_disjoint i start L (hdisjC hkl)
  have hdisjU : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun k => (B k).finsetCells) := fun _ _ _ _ hne => hdisjB hne
  have hfinite : FiniteRegionTiling P U := by
    apply FiniteRegionTiling.biUnion _ _ hdisjU
    intro k hk
    rw [hBox]
    exact (htile k).extruded i start L hL
  have hhalf (positive : Bool) (k : Fin m) :
      faceSideCharge P (i.succAbove (axes 0)) positive (B k).finsetCells =
        projectedExtrusionChargeMap P i start L hL
          (faceSideCharge Q (axes 0) positive (C k).finsetCells) := by
    rw [hBox]
    exact (projectedExtrusionChargeMap_faceHalf P i start L hL (C k).finsetCells (axes 0) positive).symm
  refine ⟨tile, B, ?_, ?_, ?_, ?_, ?_, ?_, hfinite, ?_, ?_⟩
  · intro k l hkl
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hdisjB hkl)
      (((B k).mem_finsetCells_iff u).mpr hu) (((B l).mem_finsetCells_iff u).mpr hv)
  · intro k
    simp [B, extrudedBox]
  · intro k j
    obtain he | ⟨j', he⟩ := Fin.eq_self_or_eq_succAbove i j
    · subst j
      have hd : ((tile k).val i : ℤ) ∣ (L : ℤ) := by exact_mod_cast hL _ (tile k).property
      simpa [B, extrudedBox] using hd
    · subst j
      have hp := congrFun (originalOfProjected_projection P i (R k)) j'
      change (tile k).val (i.succAbove j') = (R k).val j' at hp
      simpa [B, extrudedBox, hp] using (hgrid k j').2
  · intro k j
    simpa [B, extrudedBox] using (hgrid k j).1
  · intro k
    simpa [B, extrudedBox] using hface k
  · intro k j hj
    simpa [B, extrudedBox] using hlane k j hj
  · rw [faceSideCharge_biUnion P _ false _ _ hdisjU]
    simp_rw [hhalf]
    rw [← map_sum, hneg]
    rfl
  · rw [faceSideCharge_biUnion P _ true _ _ hdisjU]
    simp_rw [hhalf]
    rw [← map_sum, hpos, map_neg]
    rfl

end ContinuousRectangleTilings

