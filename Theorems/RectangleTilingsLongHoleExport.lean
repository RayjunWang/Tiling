import Theorems.RectangleTilingsFatFaceClearance
import Theorems.RectangleTilingsCommonTransportBlocks

/-! Positively export a non-transport long hole on its literal support. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem extrudedRegion_sdiff_set (i : Fin 4) (start : ℤ) (length : ℕ) (S T : Finset (Site 3)) :
    extrudedRegion i start length (S \ T) =
      extrudedRegion i start length S \ extrudedRegion i start length T := by
  ext u
  simp only [mem_extrudedRegion, Finset.mem_sdiff]
  tauto

/-- A bounded projected physical hole has one bounded positive
face packet of the opposite charge. Given the protected projected
filling, the full original wrapper leaves exactly the two literal
holes and keeps the whole normal support of the full packet. -/
theorem TwoAxisCondition.exists_longHoleExport_packets {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (i : Fin 4) (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) :
    let Q := ContinuousRectangleTilings.deleteAxisPalette P i
    ∃ K : ℕ, ∀ (B cap physical : HalfOpenLatticeBox 3) (periodAxis : Fin 3) (gap : ℕ),
      ∀ (W : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) (a * M + gap) false true),
      (∀ j, B.lower j ≤ B.upper j) → (M : ℤ) ∣ B.upper periodAxis - B.lower periodAxis →
      physical.finsetCells ⊆ B.finsetCells →
      Disjoint W.frame.box.finsetCells physical.finsetCells →
      (∀ j, j ≠ W.frame.axis → 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ W.frame.box.upper j - W.frame.box.lower j) →
      ∀ (start : ℤ) (length : ℕ), M ∣ length →
      ∃ T : DirectedFacePacket (K := K) Q (W.trim (a * M) gap le_rfl)
          (finiteRegionCharge Q physical.finsetCells) gap,
        let inside := B.finsetCells ∩ T.region
        let whole := extrudedRegion i start length B.finsetCells
        let hole := extrudedRegion i start length physical.finsetCells
        let exportedPort := extrudedRegion i start length inside
        FiniteRegionTiling P (extrudedRegion i start length T.region) ∧
        Disjoint hole exportedPort ∧ (hole ∪ exportedPort) ⊆ whole ∧
        finiteRegionCharge Q (B.finsetCells \ (physical.finsetCells ∪ inside)) = 0 ∧
        (FiniteRegionTiling Q (B.finsetCells \ (physical.finsetCells ∪ inside)) →
          FiniteRegionTiling P (whole \ (hole ∪ exportedPort))) := by
  intro Q
  have hQ : TwoAxisCondition Q := hP.deleteAxisPalette i
  have hMQ : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M := by
    intro R hR j
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
    exact hM S hS (i.succAbove j)
  obtain ⟨K, hK⟩ := hQ.exists_uniform_directedFacePackets_with_margin M a hMpos ha haM hMQ
    (boxChargeCatalogueThree Q M)
  refine ⟨K, fun B cap physical periodAxis gap W hB hPeriod hSub hClear hw start length hLength => ?_⟩
  let q := finiteRegionCharge Q physical.finsetCells
  have hq : q ∈ boxChargeCatalogueThree Q M :=
    hQ.latticeBoxCharge_mem_catalogue_three M hMpos hMQ physical
  obtain ⟨T, hT⟩ := hK _ gap W q hq hw
  let inside := B.finsetCells ∩ T.region
  have hPsub : T.region ⊆ W.frame.box.finsetCells := by
    intro u hu
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
    apply (W.frame.box.mem_finsetCells_iff u).mpr
    intro j
    have h := ((T.boxes k).mem_finsetCells_iff u).mp hk j
    have hh := hT k j
    exact ⟨by omega, by omega⟩
  have hd : Disjoint physical.finsetCells inside :=
    hClear.symm.mono_right (Finset.inter_subset_right.trans hPsub)
  have hInside : inside ⊆ B.finsetCells := Finset.inter_subset_left
  have hFillSub : physical.finsetCells ∪ inside ⊆ B.finsetCells :=
    Finset.union_subset hSub hInside
  have hQ₀ := hQ.finiteRegionCharge_periodicSide_three M hMQ B hB periodAxis hPeriod
  have hp : finiteRegionCharge Q inside = -q := T.sourceCharge
  have hq0 : finiteRegionCharge Q (B.finsetCells \ (physical.finsetCells ∪ inside)) = 0 := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hFillSub, hQ₀,
      finiteRegionCharge_union _ _ _ hd, hp]
    change 0 - (q + -q) = 0
    simp
  have hdvd : ∀ R ∈ P, (R i : ℕ) ∣ length := fun R hR => (hM R hR i).trans hLength
  have hExtrude (A V : Finset (Site 3)) (h : A ⊆ V) :
      extrudedRegion i start length A ⊆ extrudedRegion i start length V := by
    intro u hu
    obtain ⟨h₁, h₂, h₃⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨h₁, h₂, h h₃⟩
  refine ⟨T, T.positive.extruded i start length hdvd, extrudedRegion_disjoint i start length hd,
    Finset.union_subset (hExtrude _ _ hSub) (hExtrude _ _ hInside), hq0, ?_⟩
  intro hFill
  have hLift := hFill.extruded i start length hdvd
  rw [extrudedRegion_sdiff_set] at hLift
  have hUnion : extrudedRegion i start length (physical.finsetCells ∪ inside) =
      extrudedRegion i start length physical.finsetCells ∪ extrudedRegion i start length inside := by
    ext u
    simp only [mem_extrudedRegion, Finset.mem_union]
    tauto
  rwa [hUnion] at hLift

end ContinuousRectangleTilings
