import Theorems.RectangleTilingsActualCohortInputBalance
import Theorems.RectangleTilingsPhysicalCohortConverter

/-! Place actual output arrays at the chosen room for a literal event cut. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags ProjectedArray

/-- The finite rectangular input catalogue sees the exact tagged cut
inventory, including the two literal parts of a G complement. -/
theorem LiteralCohortTags.cohortPrefixBase_eq_rectangularTerminals {ι : Type}
    (S : Finset ι) (A : ι → OpenCornerArenas) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (z : Cut S level len start top)
    (hPart : ∀ p ∈ S, (A p).Partitions)
    (hApart : (S : Set ι).PairwiseDisjoint fun p => (A p).carrier.finsetCells) :
    cohortPrefixBase S level len start top (fun p => (A p).footprint.finsetCells)
      (fun p => (A p).carrier.finsetCells) z = (openCornerEndpointTags S level len z.val).biUnion
        (fun t => ((A t.1).terminalBoxes t.2).finsetCells) := by
  classical
  obtain ⟨_, hCover, _⟩ := openCornerEndpointTags_exact S A level len z.val hPart hApart
  rw [hCover]
  have hz := cut_inside S level len start top z
  ext x
  simp only [cohortPrefixBase, Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨p, b⟩, hp⟩, hg, hx⟩
    obtain ⟨hs, hP, _, _⟩ := mem_tags.mp hp
    have hTag := (mem_groups S level len start top).mp hg
    cases b
    · have hE : level p = z.val := hTag
      exact Or.inr ⟨p, ⟨hs, hE, hP⟩, (hPart p hs).gTerminal_eq.symm ▸ hx⟩
    · exact Or.inl ⟨p, ⟨hs, hTag, hP⟩, hx⟩
  · rintro (⟨p, ⟨hp, he, hl⟩, hx⟩ | ⟨p, ⟨hp, he, hl⟩, hx⟩)
    · have ht : (p, true) ∈ tags S level len start top :=
        mem_tags.mpr ⟨hp, hl, by simpa [height, he] using hz.1, by simpa [height, he] using hz.2⟩
      exact ⟨⟨(p, true), ht⟩, (mem_groups S level len start top).mpr he, hx⟩
    · have ht : (p, false) ∈ tags S level len start top :=
        mem_tags.mpr ⟨hp, hl, by simpa [height, he] using hz.1, by simpa [height, he] using hz.2⟩
      exact ⟨⟨(p, false), ht⟩, (mem_groups S level len start top).mpr he, (hPart p hp).gTerminal_eq ▸ hx⟩

/-- Choose the bounded physical array pattern in the actual regular
room for each literal event height. The geometric charge depends on
the original cohort and the independently proved lower periodic core. -/
theorem TwoAxisCondition.exists_uniform_actualCohortOutputPattern_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (maxPorts : ℕ) :
    ∃ K : ℕ, ∀ {ι : Type} (S : Finset ι), S.card ≤ maxPorts →
      ∀ (A : ι → OpenCornerArenas) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
        (z : Cut S level len start top),
      (∀ p ∈ S, (A p).Partitions) → (S : Set ι).PairwiseDisjoint (fun p => (A p).carrier.finsetCells) →
      let input := cohortPrefixBase S level len start top (fun p => (A p).footprint.finsetCells)
        (fun p => (A p).carrier.finsetCells) z
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) input = 0 →
      ∀ (N : Finset (Site 3)) (width scale gap : ℕ) (O : HalfOpenLatticeBox 3),
      CohortCoreCover M width N → Disjoint input N → O.finsetCells ⊆ N →
      Nat.ModEq (M : ℕ) scale 1 →
      (∀ j, (footprintPackingWidth (M : ℕ) scale gap K : ℤ) ≤ O.upper j - O.lower j) →
      Nonempty (PhysicalCohortArrayPattern P M movie input O scale gap (z.val - start).toNat K) := by
  obtain ⟨K, solve⟩ := exists_uniform_networkOutput_arrays M movie hM (maxPorts * 3)
  refine ⟨K, ?_⟩
  intro ι S hCount A level len start top z hPart hApart input hZero
    N width scale gap O C hCore hRoom hPhase hFit
  have hEq := cohortPrefixBase_eq_rectangularTerminals S A level len start top z hPart hApart
  obtain ⟨n, hn, box, hPair, hCover⟩ := openCornerEndpointTags_finiteCatalogue S A level len z.val hPart hApart
  have hInput : Finset.univ.biUnion (fun t => (box t).finsetCells) = input := hCover.trans hEq.symm
  have hMP : ∀ R ∈ ContinuousRectangleTilings.deleteAxisPalette P movie, ∀ j, (R j : ℕ) ∣ (M : ℕ) := by
    intro R hR j
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hR
    exact hM r hr (movie.succAbove j)
  have hQ := hP.deleteAxisPalette movie
  have hPeriod : finiteRegionCharge (periodPalette M) (input ∪ N) = finiteRegionCharge (periodPalette M) input := by
    rw [finiteRegionCharge_union _ _ _ hCore, C.periodTiling M |>.charge_eq_zero, add_zero]
  have hCharge : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (input ∪ N) = 0 := by
    rw [finiteRegionCharge_union _ _ _ hCore, C.projected_charge_zero hQ hMP, hZero, add_zero]
  obtain ⟨k, hk, atoms, hh, hClear, hSep, hPositive, hOutput⟩ := solve n
    (hn.trans (Nat.mul_le_mul_right 3 hCount)) box hPair (input ∪ N) (hPeriod.trans (by rw [hInput])) hCharge
    scale gap (z.val - start).toNat O hPhase hFit
  exact ⟨⟨k, hk, atoms, hh, hClear, hSep, hPositive, hOutput.trans hPeriod⟩⟩

end ContinuousRectangleTilings
