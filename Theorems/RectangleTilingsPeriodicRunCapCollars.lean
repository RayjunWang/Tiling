import Theorems.RectangleTilingsPeriodicLaneEnclosure
import Theorems.RectangleTilingsRunCapCollarBox
import Theorems.RectangleTilingsProjectedRodExterior

/-! Simultaneous late-clearance collars with period-only movie restoration. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

/-- The original inner rods can have only a fixed minimum at normal
endpoints. The enlarged boxes are separated, remain nonspanning in
both transverse directions, and have the later boundary clearance. -/
theorem TwoAxisCondition.exists_separated_periodicRunCapCollars_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) :
    ∃ cutoff : ℕ, ∀ {ι : Type*} (I : Finset ι) (A : HalfOpenLatticeBox 3)
      (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3) (pad margin bound : ℕ),
      cutoff ≤ pad → (M : ℕ) ∣ pad →
      (∀ j, ((bound + 2 * (pad + margin) + 1 : ℕ) : ℤ) ≤ A.upper j - A.lower j) →
      (∀ p ∈ I, (R p).IsNestedIn A) →
      (∀ p ∈ I, ∀ j, (cutoff : ℤ) ≤ (R p).upper j - (R p).lower j) →
      (∀ p ∈ I, ∀ j ≠ normal p, (R p).upper j - (R p).lower j ≤ (bound : ℤ)) →
      (∀ p ∈ I, ∀ j, (M : ℤ) ∣ (R p).upper j - (R p).lower j) →
      (∀ p ∈ I, ∀ j, let need : ℤ := ((if j = normal p then cutoff else pad + margin : ℕ) : ℤ)
        ((R p).lower j = A.lower j ∨ need ≤ (R p).lower j - A.lower j) ∧
        ((R p).upper j = A.upper j ∨ need ≤ A.upper j - (R p).upper j)) →
      ((I : Set ι).Pairwise fun p q => (R p).SeparatedBy (R q)
        ((1 + 2 * (pad + margin) : ℕ) : ℤ)) →
      ∃ E : ι → HalfOpenLatticeBox 3,
        (∀ p ∈ I, (R p).IsNestedIn (E p) ∧ (E p).IsNestedIn A) ∧
        (∀ p ∈ I, ∀ j, (pad : ℤ) ≤ (E p).upper j - (E p).lower j) ∧
        (∀ p ∈ I, ∀ j ≠ normal p, (M : ℤ) ∣ (E p).upper j - (E p).lower j) ∧
        (∀ p ∈ I, ∀ j,
          ((E p).lower j = A.lower j ∨ (margin : ℤ) ≤ (E p).lower j - A.lower j) ∧
          ((E p).upper j = A.upper j ∨ (margin : ℤ) ≤ A.upper j - (E p).upper j)) ∧
        (∀ p ∈ I, ∀ j, (R p).lower j - (E p).lower j ≤ ((pad + margin : ℕ) : ℤ) ∧
          (E p).upper j - (R p).upper j ≤ ((pad + margin : ℕ) : ℤ)) ∧
        (∀ p ∈ I, ProjectedRodExterior.NonspanningTwo A (E p)) ∧
        ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) 1) ∧
        (∀ p ∈ I, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn A →
          (∀ j, Q.lower j < Q.upper j) → Q.SeparatedBy (E p) 0 → Q.SeparatedBy (R p) pad) ∧
        (∀ p ∈ I, ∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height →
          FiniteRegionTiling P (extrudedRegion movie start height
            ((E p).finsetCells \ (R p).finsetCells))) ∧
        (∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height →
          FiniteRegionTiling P (extrudedRegion movie start height
          (I.biUnion fun p => (E p).finsetCells \ (R p).finsetCells))) := by
  classical
  obtain ⟨cutoff, shell⟩ := hP.exists_positive_periodicLaneAnnulus_four M hM movie
  refine ⟨cutoff, ?_⟩
  intro ι I A R normal pad margin bound hCut hPeriod hRoom hNest hMin hBound hPer hFace hPair
  have mk (p : ↥I) := exists_runCapCollarBox A (R p) (normal p) M cutoff pad margin hCut hPeriod
    (hNest p p.property) (hPer p p.property) (fun j => (hFace p p.property j).1)
    (fun j => (hFace p p.property j).2)
  choose E hIn hOut hEPer hShell hGuard hGrow hWall using mk
  let S (p : ι) := if hp : p ∈ I then E ⟨p, hp⟩ else R p
  have hs (p : ι) (hp : p ∈ I) : S p = E ⟨p, hp⟩ := dif_pos hp
  have hGap (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (R p).lower j - (S p).lower j ≤ ((pad + margin : ℕ) : ℤ) ∧
        (S p).upper j - (R p).upper j ≤ ((pad + margin : ℕ) : ℤ) := hs p hp ▸ hGrow ⟨p, hp⟩ j
  have hSep : (I : Set ι).Pairwise fun p q => (S p).SeparatedBy (S q) 1 := by
    intro p hp q hq hpq
    have h := hPair hp hq hpq
    push_cast at h
    have he : (1 : ℤ) + 2 * ((pad : ℤ) + margin) =
        1 + ((pad : ℤ) + margin) + ((pad : ℤ) + margin) := by omega
    rw [he] at h
    exact h.expanded_both (fun j => by simpa only [Nat.cast_add] using hGap p hp j)
      (fun j => by simpa only [Nat.cast_add] using hGap q hq j)
  have hTile (p : ι) (hp : p ∈ I) (start : ℤ) (height : ℕ) (hHeight : (M : ℕ) ∣ height) :
      FiniteRegionTiling P (extrudedRegion movie start height ((S p).finsetCells \ (R p).finsetCells)) := by
    rw [hs p hp]
    exact shell _ _ (normal p) (hIn _) (hMin p hp)
      (fun j => (hShell ⟨p, hp⟩ j).1) (fun j => (hShell ⟨p, hp⟩ j).2)
      (hPer p hp (normal p)) (hEPer ⟨p, hp⟩) start height hHeight
  refine ⟨S, ?_, ?_, ?_, ?_, hGap, ?_, hSep, ?_, hTile, ?_⟩
  · intro p hp
    rw [hs p hp]
    exact ⟨hIn _, hOut _⟩
  · intro p hp j
    rw [hs p hp]
    apply runCapCollar_width (pad : ℤ) ?_ (hIn ⟨p, hp⟩) (hGuard ⟨p, hp⟩)
    intro j
    have h := hRoom j
    push_cast at h
    omega
  · intro p hp
    rw [hs p hp]
    exact hEPer ⟨p, hp⟩
  · intro p hp
    rw [hs p hp]
    exact hWall _
  · intro p hp
    have complement (k : Fin 3) : ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k :=
      (by decide : ∀ k : Fin 3, ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k) k
    obtain ⟨i, j, hij, hin, hjn⟩ := complement (normal p)
    have strict (k : Fin 3) (hkn : k ≠ normal p) :
        A.lower k < (S p).lower k ∨ (S p).upper k < A.upper k := by
      have h := hRoom k
      have hW := hBound p hp k hkn
      have hg := hGap p hp k
      have hN := hOut ⟨p, hp⟩ k
      rw [← hs p hp] at hN
      push_cast at h hg
      omega
    exact ⟨i, j, hij, strict i hin, strict j hjn⟩
  · intro p hp Q hQ hPos hApart
    apply hApart.protected_runCapCollar hQ hPos
    rw [hs p hp]
    exact hGuard _
  · intro start height hHeight
    rw [extrudedRegion_biUnion]
    apply FiniteRegionTiling.biUnion
    · intro p hp q hq hpq
      exact extrudedRegion_disjoint _ _ _ (((hSep hp hq hpq).disjoint_finsetCells (by decide)).mono
        Finset.sdiff_subset Finset.sdiff_subset)
    · exact fun p hp => hTile p hp start height hHeight

end ContinuousRectangleTilings

