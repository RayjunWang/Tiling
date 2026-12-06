import Theorems.RectangleTilingsCompactJunctionRefinement

/-!
# Orthant identities preserve the complete actual owner vector

An actual owner can contain several orthants of an auxiliary junction.
If the work box meets no other actual endpoint plane, ownership is constant
on each work-box orthant. Summing all such orthants therefore preserves
each actual owner's charge, without requiring an owner to be one orthant.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def junctionOrthant {d : ℕ} (g u : Site d) : Fin d → Bool :=
  fun i => decide (g i ≤ u i)

theorem inOrthantAt_iff_eq_junctionOrthant {d : ℕ}
    (g u : Site d) (σ : Fin d → Bool) :
    InOrthantAt g σ u ↔ σ = junctionOrthant g u := by
  constructor
  · intro h
    funext i
    have hi := h i
    change (if σ i then 0 ≤ u i - g i else u i - g i < 0) at hi
    by_cases hp : g i ≤ u i
    · have hs : σ i = true := by
        cases hs : σ i with
        | false => simp only [hs, Bool.false_eq_true, if_false] at hi; omega
        | true => rfl
      simp [junctionOrthant, hs, hp]
    · have hs : σ i = false := by
        cases hs : σ i with
        | false => rfl
        | true => simp only [hs, if_true] at hi; omega
      simp [junctionOrthant, hs, hp]
  · rintro rfl i
    change if decide (g i ≤ u i) then 0 ≤ u i - g i else u i - g i < 0
    by_cases hp : g i ≤ u i
    · simp [hp]
    · simp [hp]; omega

theorem sum_orthantChargeAt {d : ℕ} (P : Finset (Box d)) (g : Site d)
    (U : Finset (Site d)) :
    (∑ σ : Fin d → Bool, orthantChargeAt P g U σ) = finiteRegionCharge P U := by
  unfold orthantChargeAt finiteRegionCharge
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp only [inOrthantAt_iff_eq_junctionOrthant, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- No unselected actual endpoint crosses the physical work box. -/
def ActualJunctionWorkBox {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (A : ℕ) (anchor g : Site d) (W : HalfOpenLatticeBox d) : Prop :=
  (∀ u ∈ W.cells, CoordinateDistLE (A * F.scale) u anchor) ∧
    ∀ i level, level ∈ actualEndpointLevels F x A anchor i → level ≠ g i →
      level ≤ W.lower i ∨ W.upper i ≤ level

theorem ActualJunctionWorkBox.owner_eq_of_same_orthant {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {A : ℕ} {anchor g : Site d} {W : HalfOpenLatticeBox d}
    (h : ActualJunctionWorkBox F x A anchor g W)
    {u v : Site d} (hu : u ∈ W.cells) (hv : v ∈ W.cells)
    (hs : junctionOrthant g u = junctionOrthant g v) :
    F.boxAt x u = F.boxAt x v := by
  have hown := F.boxAt_contains x u
  have hchart := nearbyAssignedBoxes_mem F x A anchor u (h.1 u hu)
  have hvown : v ∈ (F.boxAt x u).cells := by
    intro i
    have hl : (F.boxAt x u).lower i ∈ actualEndpointLevels F x A anchor i :=
      (mem_actualEndpointLevels F x A anchor i _).mpr ⟨_, hchart, Or.inl rfl⟩
    have hh : (F.boxAt x u).upper i ∈ actualEndpointLevels F x A anchor i :=
      (mem_actualEndpointLevels F x A anchor i _).mpr ⟨_, hchart, Or.inr rfl⟩
    have hs' : (g i ≤ u i) ↔ (g i ≤ v i) := by
      have he := congrFun hs i
      simpa only [junctionOrthant, decide_eq_decide] using he
    have hui := hu i
    have hvi := hv i
    have hoi := hown i
    constructor
    · by_cases he : (F.boxAt x u).lower i = g i
      · rw [he]
        exact hs'.mp (he ▸ hoi.1)
      · rcases h.2 i _ hl he with hlo | hlo <;> omega
    · by_cases he : (F.boxAt x u).upper i = g i
      · rw [he]
        have hn : ¬ g i ≤ u i := by omega
        have hn' : ¬ g i ≤ v i := fun hv' => hn (hs'.mpr hv')
        omega
      · rcases h.2 i _ hh he with hhi | hhi <;> omega
  exact (F.boxAt_agrees_on_box x hvown).symm

/-- Several orthants may have the same owner. Empty work-box orthants
have no owner and contribute zero to every supported region. -/
def workOrthantHasOwner {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (W : HalfOpenLatticeBox d) (g : Site d) (σ : Fin d → Bool)
    (H : HalfOpenLatticeBox d) : Prop :=
  ∃ u ∈ W.cells, InOrthantAt g σ u ∧ F.boxAt x u = H

theorem ActualJunctionWorkBox.owner_iff_workOrthantHasOwner {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {A : ℕ} {anchor g : Site d} {W : HalfOpenLatticeBox d}
    (h : ActualJunctionWorkBox F x A anchor g W)
    {u : Site d} (hu : u ∈ W.cells) (σ : Fin d → Bool)
    (hs : InOrthantAt g σ u) (H : HalfOpenLatticeBox d) :
    F.boxAt x u = H ↔ workOrthantHasOwner F x W g σ H := by
  constructor
  · intro he
    exact ⟨u, hu, hs, he⟩
  · rintro ⟨v, hv, hvσ, hvH⟩
    have he : junctionOrthant g u = junctionOrthant g v :=
      ((inOrthantAt_iff_eq_junctionOrthant g u σ).mp hs).symm.trans
        ((inOrthantAt_iff_eq_junctionOrthant g v σ).mp hvσ)
    exact (h.owner_eq_of_same_orthant hu hv he).trans hvH

theorem ActualJunctionWorkBox.owner_vector_eq_orthant_sum {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {A : ℕ} {anchor g : Site d} {W : HalfOpenLatticeBox d}
    (h : ActualJunctionWorkBox F x A anchor g W)
    (P : Finset (Box d)) (U : Finset (Site d))
    (hU : ∀ u ∈ U, u ∈ W.cells) (H : HalfOpenLatticeBox d) :
    actualCarrierVector F x P U H =
      ∑ σ : Fin d → Bool, if workOrthantHasOwner F x W g σ H then
        orthantChargeAt P g U σ else 0 := by
  unfold actualCarrierVector
  rw [← sum_orthantChargeAt P g (actualCarrierFragment F x U H)]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases ho : workOrthantHasOwner F x W g σ H
  · rw [if_pos ho]
    unfold orthantChargeAt
    apply congrArg (finiteRegionCharge P)
    ext u
    simp only [actualCarrierFragment, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hu, _⟩, hs⟩
      exact ⟨hu, hs⟩
    · rintro ⟨hu, hs⟩
      exact ⟨⟨hu, (h.owner_iff_workOrthantHasOwner (hU u hu) σ hs H).mpr ho⟩, hs⟩
  · rw [if_neg ho]
    have he : (actualCarrierFragment F x U H).filter (InOrthantAt g σ) = ∅ := by
      ext u
      simp only [actualCarrierFragment, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hu, huH⟩, hs⟩
      exact ho ((h.owner_iff_workOrthantHasOwner (hU u hu) σ hs H).mp huH)
    simp only [orthantChargeAt, he, finiteRegionCharge, Finset.sum_empty]

/-- Any literal orthant charge replacement supported in the same genuine
work box preserves the entire actual owner vector, with multiplicities. -/
theorem ActualJunctionWorkBox.sum_owner_vector_eq_of_orthants
    {d nearFactor gap : ℕ} {F : RegulatedFaceFamily d nearFactor gap}
    {x : FreeBinaryShift d} {A : ℕ} {anchor g : Site d} {W : HalfOpenLatticeBox d}
    (h : ActualJunctionWorkBox F x A anchor g W)
    (P : Finset (Box d)) {ι : Type*} (S : Finset ι) (V : ι → Finset (Site d))
    (U : Finset (Site d)) (positive : Bool)
    (hV : ∀ j ∈ S, ∀ u ∈ V j, u ∈ W.cells)
    (hU : ∀ u ∈ U, u ∈ W.cells)
    (he : ∀ σ, (∑ j ∈ S, orthantChargeAt P g (V j) σ) =
      if positive then orthantChargeAt P g U σ else -orthantChargeAt P g U σ)
    (H : HalfOpenLatticeBox d) :
    (∑ j ∈ S, actualCarrierVector F x P (V j) H) =
      if positive then actualCarrierVector F x P U H else -actualCarrierVector F x P U H := by
  simp_rw [h.owner_vector_eq_orthant_sum P U hU H]
  have hsum : (∑ j ∈ S, actualCarrierVector F x P (V j) H) =
      ∑ σ : Fin d → Bool, if workOrthantHasOwner F x W g σ H then
        (∑ j ∈ S, orthantChargeAt P g (V j) σ) else 0 := by
    calc
      _ = ∑ j ∈ S, ∑ σ : Fin d → Bool,
          if workOrthantHasOwner F x W g σ H then orthantChargeAt P g (V j) σ else 0 := by
            apply Finset.sum_congr rfl
            intro j hj
            exact h.owner_vector_eq_orthant_sum P (V j) (hV j hj) H
      _ = _ := by rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro σ _; split_ifs <;> simp
  rw [hsum]
  simp_rw [he]
  cases positive
  · simp only [Bool.false_eq_true, if_false]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs <;> simp
  · simp only [if_true]

/-- The work-box premise follows from the actual finite endpoint atlas and
the scalar collar budget; its junction is the one used for compact inverse
reduction. It is not a supplied arrangement of orthant-shaped owners. -/
theorem exists_actualCompactJunctionWorkBox {nearFactor gap width collar : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (B : HalfOpenLatticeBox 4) (hB : ∀ i, B.lower i < B.upper i)
    (hwidth : ∀ i, B.upper i - B.lower i ≤ (width : ℤ))
    (hnear : 6 ≤ nearFactor) (hbudget : 2 * collar + width ≤ gap) :
    ∃ junction : Site 4,
      (∀ i, junction i ∈ actualEndpointLevels F x 3 B.lower i) ∧
      (∀ i, ((B.translate (-junction)).CrossesZero i ↔ i ∈ actualCoreCuts F x B)) ∧
      ActualJunctionWorkBox F x 3 B.lower junction (compactPacketWorkBox B (collar : ℤ)) := by
  obtain ⟨g, hg, hc, hf⟩ := exists_actualCompactJunction F x B hB hwidth hnear hbudget
  refine ⟨g, hg, hc, ?_, ?_⟩
  · intro u hu i
    have hi := hu i
    change B.lower i - (collar : ℤ) ≤ u i ∧ u i < B.upper i + (collar : ℤ) at hi
    have hw := hwidth i
    have hb : 2 * (collar : ℤ) + (width : ℤ) ≤ (gap : ℤ) := by exact_mod_cast hbudget
    have hgap : (gap : ℤ) ≤ 2 * (F.scale : ℤ) := by
      have hg : gap ≤ 2 * F.scale := by have hh := F.gap_lt_width; omega
      exact_mod_cast hg
    have hp : (0 : ℤ) ≤ collar := Nat.cast_nonneg _
    have hwp : (0 : ℤ) ≤ width := Nat.cast_nonneg _
    rw [abs_le]
    change -(3 * (F.scale : ℤ)) ≤ u i - B.lower i ∧ u i - B.lower i ≤ 3 * (F.scale : ℤ)
    constructor <;> omega
  · intro i level hl hn
    rcases hf i level hl hn with h | h
    · left
      change level ≤ B.lower i - (collar : ℤ)
      omega
    · right
      exact h

end ContinuousRectangleTilings
