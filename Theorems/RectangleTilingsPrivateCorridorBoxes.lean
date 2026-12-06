import Theorems.RectangleTilingsPrivateWires
import Theorems.RectangleTilingsNetworkPrefixPositivePieces
import Theorems.RectangleTilingsExactStretching

/-! Three literal rectangular prisms for each private routing wire. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

namespace PrivateWireSpec

def corridorBox (W : PrivateWireSpec) : Fin 3 → HalfOpenLatticeBox 3 :=
  ![⟨wireSite W.sourceLabel 0 (min W.sourceHeight W.level),
      wireSite (W.sourceLabel + 1) 1 (max W.sourceHeight W.level + 1)⟩,
    ⟨wireSite W.targetLabel 0 (min W.targetHeight W.level),
      wireSite (W.targetLabel + 1) 1 (max W.targetHeight W.level + 1)⟩,
    ⟨wireSite (min W.sourceLabel W.targetLabel) 1 W.level,
      wireSite (max W.sourceLabel W.targetLabel + 1) 2 (W.level + 1)⟩]

theorem corridorBox_width_ge (W : PrivateWireSpec) (p j : Fin 3) :
    1 ≤ (W.corridorBox p).upper j - (W.corridorBox p).lower j := by
  have h₀ : min W.sourceHeight W.level ≤ max W.sourceHeight W.level := min_le_max
  have h₁ : min W.targetHeight W.level ≤ max W.targetHeight W.level := min_le_max
  have h₂ : min W.sourceLabel W.targetLabel ≤ max W.sourceLabel W.targetLabel := min_le_max
  fin_cases p <;> fin_cases j <;> simp [corridorBox] <;> omega

theorem corridorBoxes_cover (W : PrivateWireSpec) :
    Finset.univ.biUnion (fun p => (W.corridorBox p).finsetCells) = W.gridCells := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, HalfOpenLatticeBox.mem_finsetCells_iff,
    mem_gridCells]
  constructor
  · rintro ⟨p, hp⟩
    fin_cases p
    · have h₀ := hp 0
      have h₁ := hp 1
      have h₂ := hp 2
      simp [corridorBox] at h₀ h₁ h₂
      exact Or.inl ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
    · have h₀ := hp 0
      have h₁ := hp 1
      have h₂ := hp 2
      simp [corridorBox] at h₀ h₁ h₂
      exact Or.inl ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · have h₀ := hp 0
      have h₁ := hp 1
      have h₂ := hp 2
      simp [corridorBox] at h₀ h₁ h₂
      exact Or.inr ⟨by omega, by omega, by omega, by omega⟩
  · rintro (⟨hy, hs | ht⟩ | hb)
    · refine ⟨0, fun j => ?_⟩
      fin_cases j <;> simp [corridorBox] <;> omega
    · refine ⟨1, fun j => ?_⟩
      fin_cases j <;> simp [corridorBox] <;> omega
    · refine ⟨2, fun j => ?_⟩
      fin_cases j <;> simp [corridorBox] <;> omega

theorem corridorBoxes_pairwiseDisjoint (W : PrivateWireSpec)
    (hne : W.sourceLabel ≠ W.targetLabel) :
    Pairwise (fun p q => Disjoint (W.corridorBox p).cells (W.corridorBox q).cells) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro u hu hv
  have h₀ := hu 0
  have h₁ := hu 1
  have h₀' := hv 0
  have h₁' := hv 1
  fin_cases p <;> fin_cases q <;> first
    | exact hpq rfl
    | simp [corridorBox] at h₀ h₁ h₀' h₁'; omega

theorem liftedCorridorBoxes_cover (W : PrivateWireSpec) (φ : Fin 3 → ℤ → ℤ)
    (hmono : ∀ j, StrictMono (φ j)) :
    Finset.univ.biUnion (fun p => (stretchedLatticeBox φ (W.corridorBox p)).finsetCells) =
      W.liftedCells φ := by
  simp only [PrivateWireSpec.liftedCells, wireGridLiftCells, ← W.corridorBoxes_cover]
  rw [Finset.biUnion_biUnion]
  apply Finset.biUnion_congr rfl
  intro p _
  exact (stretchedLatticeBox_gridPartition φ hmono (W.corridorBox p)).symm

theorem liftedCorridorBoxes_pairwiseDisjoint (W : PrivateWireSpec) (φ : Fin 3 → ℤ → ℤ)
    (hmono : ∀ j, StrictMono (φ j)) (hne : W.sourceLabel ≠ W.targetLabel) :
    Pairwise (fun p q => Disjoint (stretchedLatticeBox φ (W.corridorBox p)).finsetCells
      (stretchedLatticeBox φ (W.corridorBox q)).finsetCells) := by
  intro p q hpq
  have hd : Disjoint (W.corridorBox p).finsetCells (W.corridorBox q).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Set.disjoint_left.mp (W.corridorBoxes_pairwiseDisjoint hne hpq)
      (((W.corridorBox p).mem_finsetCells_iff u).mp hu) (((W.corridorBox q).mem_finsetCells_iff u).mp hv)
  have h := wireGridLiftCells_disjoint φ hmono hd
  simp only [wireGridLiftCells, wireGridBlock] at h
  rw [stretchedLatticeBox_gridPartition φ hmono (W.corridorBox p),
    stretchedLatticeBox_gridPartition φ hmono (W.corridorBox q)] at h
  exact h

/-- Each arbitrarily long private wire has just three thick prisms.
Every physical side is period-divisible when the mesh has one phase
on each coordinate, even for nonuniform stretched mesh intervals. -/
theorem liftedCorridorBoxes_widths (W : PrivateWireSpec) (φ : Fin 3 → ℤ → ℤ)
    (hmono : ∀ j, StrictMono (φ j)) (C M : ℕ)
    (hfat : ∀ j t, (C : ℤ) ≤ φ j (t + 1) - φ j t)
    (hphase : ∀ j u v, (M : ℤ) ∣ φ j v - φ j u) :
    ∀ p j, let B := stretchedLatticeBox φ (W.corridorBox p)
      (C : ℤ) ≤ B.upper j - B.lower j ∧ (M : ℤ) ∣ B.upper j - B.lower j := by
  intro p j B
  let U := W.corridorBox p
  have ha : U.lower j + 1 ≤ U.upper j := by
    have h := W.corridorBox_width_ge p j
    change 1 ≤ U.upper j - U.lower j at h
    omega
  have hb := (hmono j).monotone ha
  have hc := hfat j (U.lower j)
  change (C : ℤ) ≤ φ j (U.upper j) - φ j (U.lower j) ∧
    (M : ℤ) ∣ φ j (U.upper j) - φ j (U.lower j)
  exact ⟨by omega, hphase j _ _⟩

end PrivateWireSpec

/-- The entire finite wire family fills positively below a physical
prefix height, including when that height has arbitrary residue. -/
theorem TwoAxisCondition.exists_positivePrivateWirePrefixes {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (T : Finset ι) (W : ι → PrivateWireSpec)
      (φ : Fin 3 → ℤ → ℤ) (M : ℕ), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) →
      (∀ j, StrictMono (φ j)) → (∀ j t, (C : ℤ) ≤ φ j (t + 1) - φ j t) →
      (∀ j u v, (M : ℤ) ∣ φ j v - φ j u) →
      (∀ w ∈ T, (W w).sourceLabel ≠ (W w).targetLabel) →
      (T : Set ι).PairwiseDisjoint (fun r => (W r).endpointLabels) →
      (T : Set ι).InjOn (fun r => (W r).level) →
      ∀ (i : Fin 4) (start : ℤ) (front : ℕ), C ≤ front →
      FiniteRegionTiling P (extrudedRegion i start front (T.biUnion fun r => (W r).liftedCells φ)) := by
  obtain ⟨C, hC, hfill⟩ := hP.exists_networkPrefixCells_threshold_four
  refine ⟨C, hC, fun {ι} T W φ M hM hmono hfat hphase hdiff hsep hheight i start front hFront => ?_⟩
  rw [extrudedRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro r hr s hs hrs
    exact extrudedRegion_disjoint i start front
      (privateWires_liftedCells_pairwiseDisjoint T W φ hmono hsep hheight hr hs hrs)
  · intro r hr
    let B (p : Fin 3) := stretchedLatticeBox φ ((W r).corridorBox p)
    rw [← (W r).liftedCorridorBoxes_cover φ hmono]
    apply hfill M hM i Finset.univ B start front hFront
    · intro p _ q _ hpq
      exact (W r).liftedCorridorBoxes_pairwiseDisjoint φ hmono (hdiff r hr) hpq
    · intro p _ j
      exact ((W r).liftedCorridorBoxes_widths φ hmono C M hfat hphase p j).1
    · intro p _
      exact ⟨0, fun j _ => ((W r).liftedCorridorBoxes_widths φ hmono C M hfat hphase p j).2⟩

end ContinuousRectangleTilings
