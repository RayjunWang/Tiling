import Theorems.RectangleTilingsLiteralStageLimits
import Theorems.RectangleTilingsLiteralMoviePortsProtection

/-! Combine an ordinary literal cohort with a direct no-array collar. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

private theorem extrudedRegion_union_pair (movie : Fin 4) (start : ℤ) (height : ℕ)
    (A B : Finset (Site 3)) :
    extrudedRegion movie start height (A ∪ B) =
      extrudedRegion movie start height A ∪ extrudedRegion movie start height B := by
  ext x
  simp only [Finset.mem_union, mem_extrudedRegion]
  tauto

private theorem bool_biUnion {α : Type*} [DecidableEq α]
    (R : Bool → Finset α) : Finset.univ.biUnion R = R false ∪ R true := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨a, ha⟩
    cases a
    · exact Or.inl ha
    · exact Or.inr ha
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩

/-- A collar with no arrays can share the ordinary cohort's literal
cut. The new region is the exact disjoint union, the physical input
is the union of its two lower footprints, and the ordinary array is
unchanged. Each stream remains in its original literal box. -/
theorem LiteralCohortStageCertificate.exists_union_empty_right
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound height : ℕ} {start cut : ℤ}
    {arena input side sideInput : Finset (Site 3)} {n : ℕ} {a : Fin n → Atom P}
    (C : LiteralCohortStageCertificate P M movie scale upper bound start cut height arena input a)
    (D : LiteralCohortStageCertificate P M movie scale upper bound start cut height side sideInput
      (Fin.elim0 : Fin 0 → Atom P))
    (hApart : Disjoint arena side) (width guard : ℤ)
    (hWidthC : ∀ t j, j ≠ C.streams.normal t → width ≤ (C.streams.box t).upper j - (C.streams.box t).lower j)
    (hWidthD : ∀ t j, j ≠ D.streams.normal t → width ≤ (D.streams.box t).upper j - (D.streams.box t).lower j)
    (hGuardC : Pairwise fun t u =>
      (projectedLatticeBox (C.streams.box t) movie).SeparatedBy (projectedLatticeBox (C.streams.box u) movie) guard)
    (hGuardD : Pairwise fun t u =>
      (projectedLatticeBox (D.streams.box t) movie).SeparatedBy (projectedLatticeBox (D.streams.box u) movie) guard)
    (hCross : ∀ t u,
      (projectedLatticeBox (C.streams.box t) movie).SeparatedBy (projectedLatticeBox (D.streams.box u) movie) guard) :
    ∃ E : LiteralCohortStageCertificate P M movie scale upper (2 * bound) start cut height
        (arena ∪ side) (input ∪ sideInput) a,
      E.ports = C.ports ∪ D.ports ∧
      (∀ t j, j ≠ E.streams.normal t → width ≤ (E.streams.box t).upper j - (E.streams.box t).lower j) ∧
      (Pairwise fun t u =>
        (projectedLatticeBox (E.streams.box t) movie).SeparatedBy (projectedLatticeBox (E.streams.box u) movie) guard) ∧
      (∀ t, (∃ u, E.streams.box t = C.streams.box u ∧ E.streams.normal t = C.streams.normal u) ∨
        (∃ u, E.streams.box t = D.streams.box u ∧ E.streams.normal t = D.streams.normal u)) := by
  classical
  let row := arrayRowBase movie scale a
  let pref (Z : Finset (Site 3)) := literalPrefixRegion movie start cut Z
  let tail (Z : Finset (Site 3)) := literalTailRegion movie cut (start + (height : ℤ)) Z
  let full (Z : Finset (Site 3)) := extrudedRegion movie start height Z
  have hRow0 : arrayRowBase movie scale (Fin.elim0 : Fin 0 → Atom P) = ∅ := by simp [arrayRowBase]
  have hTail0 : tail ∅ = ∅ := by
    ext x
    simp [tail, literalTailRegion, mem_extrudedRegion]
  have hPref : pref (input ∪ sideInput) = pref input ∪ pref sideInput :=
    extrudedRegion_union_pair movie start _ _ _
  have hFull : full (arena ∪ side) = full arena ∪ full side :=
    extrudedRegion_union_pair movie start height _ _
  have hDPorts : D.ports ⊆ tail side := by
    simpa only [hRow0, Finset.sdiff_empty] using D.portsContained
  have hDNoArray : FiniteRegionTiling P (full side \ (pref sideInput ∪ D.ports)) := by
    have h : tail (arrayRowBase movie scale (Fin.elim0 : Fin 0 → Atom P)) = ∅ := by
      rw [hRow0]
      exact hTail0
    simpa only [pref, tail, full, h, Finset.union_empty] using D.positive
  have hFit (Z U : Finset (Site 3)) (hZU : Z ⊆ U) : (pref Z ⊆ full U) ∧ (tail Z ⊆ full U) := by
    have hc := C.cutFits
    have hF : (((cut - start).toNat : ℕ) : ℤ) = cut - start := Int.toNat_of_nonneg (sub_nonneg.mpr hc.1)
    have hR : (((start + (height : ℤ) - cut).toNat : ℕ) : ℤ) = start + (height : ℤ) - cut :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hc.2)
    constructor <;> intro x hx
    · obtain ⟨hlo, hu, hz⟩ := (mem_extrudedRegion movie start (cut - start).toNat Z x).mp hx
      rw [hF] at hu
      exact (mem_extrudedRegion _ _ _ _ x).mpr ⟨hlo, by omega, hZU hz⟩
    · obtain ⟨hlo, hu, hz⟩ := (mem_extrudedRegion movie cut (start + (height : ℤ) - cut).toNat Z x).mp hx
      rw [hR] at hu
      exact (mem_extrudedRegion _ _ _ _ x).mpr ⟨by omega, by omega, hZU hz⟩
  let K (t : Bool) := if t then pref sideInput ∪ D.ports else (pref input ∪ tail row) ∪ C.ports
  let B (t : Bool) := if t then full side else full arena
  let X (t : Bool) := if t then D.ports else C.ports
  let streams (t : Bool) : LiteralMoviePorts M movie (start + (height : ℤ)) upper bound true (X t) :=
    Bool.rec C.streams D.streams t
  have hCSub : C.ports ⊆ full arena :=
    C.portsContained.trans (hFit _ _ Finset.sdiff_subset).2
  have hDSub : D.ports ⊆ full side := hDPorts.trans (hFit _ _ Finset.Subset.rfl).2
  have hSub (t : Bool) : K t ⊆ B t := by
    cases t
    · exact Finset.union_subset (Finset.union_subset (hFit _ _ C.inputFits).1 (hFit _ _ C.arrayFits).2) hCSub
    · exact Finset.union_subset (hFit _ _ D.inputFits).1 hDSub
  have hStep (t : Bool) : FiniteRegionTiling P (B t \ K t) := by
    cases t
    · exact C.positive
    · exact hDNoArray
  have hAB : Disjoint (full arena) (full side) := extrudedRegion_disjoint movie start height hApart
  have hBB : Pairwise fun t u : Bool => Disjoint (B t) (B u) := by
    intro t u hne
    cases t <;> cases u
    · exact (hne rfl).elim
    · exact hAB
    · exact hAB.symm
    · exact (hne rfl).elim
  have hXX : Pairwise fun t u : Bool => Disjoint (X t) (X u) := by
    intro t u hne
    cases t <;> cases u
    · exact (hne rfl).elim
    · exact hAB.mono hCSub hDSub
    · exact hAB.symm.mono hDSub hCSub
    · exact (hne rfl).elim
  have hT := FiniteRegionTiling.biUnion_relative Finset.univ B K
    (fun _ _ _ _ e => hBB e) (fun t _ => hSub t) (fun t _ => hStep t)
  rw [bool_biUnion B, bool_biUnion K] at hT
  have hPortUnion : Finset.univ.biUnion X = C.ports ∪ D.ports := bool_biUnion X
  have hOmit : K false ∪ K true = (pref (input ∪ sideInput) ∪ tail row) ∪ Finset.univ.biUnion X := by
    rw [hPref, hPortUnion]
    change (((pref input ∪ tail row) ∪ C.ports) ∪ (pref sideInput ∪ D.ports)) = _
    ac_rfl
  change FiniteRegionTiling P ((full arena ∪ full side) \ (K false ∪ K true)) at hT
  rw [← hFull, hOmit] at hT
  have hTailMono {Z U : Finset (Site 3)} (hZU : Z ⊆ U) : tail Z ⊆ tail U := by
    intro x hx
    obtain ⟨hl, hu, h⟩ := (mem_extrudedRegion _ _ _ _ x).mp hx
    exact (mem_extrudedRegion _ _ _ _ x).mpr ⟨hl, hu, hZU h⟩
  have hPorts : Finset.univ.biUnion X ⊆ tail ((arena ∪ side) \ row) := by
    rw [hPortUnion]
    apply Finset.union_subset
    · apply C.portsContained.trans
      exact hTailMono (by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩)
    · apply hDPorts.trans
      exact hTailMono (by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx,
          fun h => Finset.disjoint_left.mp hApart (C.arrayFits h) hx⟩)
  let E : LiteralCohortStageCertificate P M movie scale upper (2 * bound) start cut height
      (arena ∪ side) (input ∪ sideInput) a :=
    ⟨C.cutFits, Finset.union_subset_union C.inputFits D.inputFits, C.arrayFits.trans Finset.subset_union_left,
      C.arrayHeight, C.arrayDisjoint, Finset.univ.biUnion X,
      (LiteralMoviePorts.biUnion X streams hXX).widenLimits le_rfl (by simp),
      hPorts, hT⟩
  have hWidths (t : Bool) : ∀ p j, j ≠ (streams t).normal p →
      width ≤ ((streams t).box p).upper j - ((streams t).box p).lower j := by
    cases t
    · exact hWidthC
    · exact hWidthD
  have hPair : Pairwise fun p q : Σ t : Bool, Fin (streams t).count =>
      (projectedLatticeBox ((streams p.1).box p.2) movie).SeparatedBy
        (projectedLatticeBox ((streams q.1).box q.2) movie) guard := by
    rintro ⟨p, t⟩ ⟨q, u⟩ h
    cases p <;> cases q
    · exact hGuardC (fun he => h (congrArg (Sigma.mk false) he))
    · exact hCross t u
    · obtain ⟨j, hj⟩ := hCross u t
      exact ⟨j, hj.elim Or.inr Or.inl⟩
    · exact hGuardD (fun he => h (congrArg (Sigma.mk true) he))
  obtain ⟨hw, hg⟩ := LiteralMoviePorts.biUnion_protection X streams hXX width guard hWidths hPair
  refine ⟨E, hPortUnion, hw, hg, ?_⟩
  intro t
  let ι := Σ b, Fin (streams b).count
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hBox : E.streams.box t = (streams (e t).1).box (e t).2 := rfl
  have hNormal : E.streams.normal t = (streams (e t).1).normal (e t).2 := rfl
  generalize e t = value at hBox hNormal
  obtain ⟨side, slot⟩ := value
  cases side
  · exact Or.inl ⟨slot, hBox, hNormal⟩
  · exact Or.inr ⟨slot, hBox, hNormal⟩

end ContinuousRectangleTilings
