import Theorems.RectangleTilingsParkedCollectorArrivalReadback

/-! Interleave original outside and machine source tags into the literal
left/right collector catalogues. Both the source-charge sum and full bridge
union are exact under this reindexing. No source is copied or dropped. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped BigOperators Classical

def collectorMachineShuffle {α β μ ν : Type} : (α ⊕ μ) ⊕ (β ⊕ ν) → (α ⊕ β) ⊕ (μ ⊕ ν)
  | .inl (.inl a) => .inl (.inl a)
  | .inl (.inr m) => .inr (.inl m)
  | .inr (.inl b) => .inl (.inr b)
  | .inr (.inr n) => .inr (.inr n)

theorem collectorMachineShuffle_injective {α β μ ν : Type} :
    Function.Injective (collectorMachineShuffle (α := α) (β := β) (μ := μ) (ν := ν)) := by
  have hInv : Function.LeftInverse
      (collectorMachineShuffle (α := α) (β := μ) (μ := β) (ν := ν))
      (collectorMachineShuffle (α := α) (β := β) (μ := μ) (ν := ν)) := by
    rintro ((a | m) | (b | n)) <;> rfl
  exact hInv.injective

theorem collectorMachineShuffle_mem {α β μ ν : Type}
    (L : Finset α) (R : Finset β) (F : Finset μ) (B : Finset ν)
    (p : (α ⊕ μ) ⊕ (β ⊕ ν)) :
    p ∈ (L.disjSum F).disjSum (R.disjSum B) →
      collectorMachineShuffle p ∈ (L.disjSum R).disjSum (F.disjSum B) := by
  rintro hp
  rcases p with (a | m) | (b | n)
  all_goals simp only [collectorMachineShuffle, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hp ⊢
  all_goals exact hp

theorem CollectorSpatialCatalogue.interleave_machine
    {α β μ ν κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    (L : Finset α) (R : Finset β) (F : Finset μ) (B : Finset ν)
    (outsideLeft : α → PeriodicMovieClip M movie) (outsideRight : β → PeriodicMovieClip M movie)
    (machineLeft : μ → PeriodicMovieClip M movie) (machineRight : ν → PeriodicMovieClip M movie)
    (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3) (cutoff minimum pad rawBound oldBound guard : ℕ)
    (hOutside : CollectorSpatialCatalogue M movie A (L.disjSum R) (Sum.elim outsideLeft outsideRight)
      J obstacle cutoff minimum pad rawBound oldBound guard)
    (hMachine : CollectorSpatialCatalogue M movie A (F.disjSum B) (Sum.elim machineLeft machineRight)
      J obstacle cutoff minimum pad rawBound oldBound guard)
    (hCross : ∀ p ∈ L.disjSum R, ∀ q ∈ F.disjSum B,
      ((Sum.elim outsideLeft outsideRight) p).footprint.SeparatedBy
        ((Sum.elim machineLeft machineRight) q).footprint (guard : ℤ)) :
    CollectorSpatialCatalogue M movie A ((L.disjSum F).disjSum (R.disjSum B))
      (Sum.elim (Sum.elim outsideLeft machineLeft) (Sum.elim outsideRight machineRight))
      J obstacle cutoff minimum pad rawBound oldBound guard := by
  have G := hOutside.disjSum hMachine hCross
  have H := G.pullback ((L.disjSum F).disjSum (R.disjSum B)) collectorMachineShuffle
    (fun p hp => collectorMachineShuffle_mem L R F B p hp)
    (fun _ _ _ _ h => collectorMachineShuffle_injective h)
  apply H.congr_clips
  · rintro ((a | m) | (b | n)) _ <;> rfl
  · rintro ((a | m) | (b | n)) _ <;> rfl

theorem collectorMachineSource_card {α β μ ν : Type}
    (L : Finset α) (R : Finset β) (F : Finset μ) (B : Finset ν) :
    (L.disjSum F).card + (R.disjSum B).card = L.card + R.card + F.card + B.card := by
  simp only [Finset.card_disjSum]
  omega

theorem collectorMachineSource_sum {α β μ ν V : Type} [AddCommMonoid V]
    (L : Finset α) (R : Finset β) (F : Finset μ) (B : Finset ν)
    (outsideLeft : α → V) (outsideRight : β → V) (machineLeft : μ → V) (machineRight : ν → V) :
    (∑ p ∈ L.disjSum F, Sum.elim outsideLeft machineLeft p) +
      (∑ p ∈ R.disjSum B, Sum.elim outsideRight machineRight p) =
    ((∑ p ∈ L, outsideLeft p) + (∑ p ∈ R, outsideRight p)) +
      ((∑ p ∈ F, machineLeft p) + (∑ p ∈ B, machineRight p)) := by
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]
  ac_rfl

private theorem biUnion_sum_elim {α β Ω : Type} (I : Finset α) (J : Finset β)
    (U : α → Finset Ω) (V : β → Finset Ω) :
    (I.disjSum J).biUnion (Sum.elim U V) = I.biUnion U ∪ J.biUnion V := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨p | q, hp, hu⟩
    · exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩
    · exact Or.inr ⟨q, Finset.inr_mem_disjSum.mp hp, hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨q, hq, hu⟩)
    · exact ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
    · exact ⟨.inr q, Finset.inr_mem_disjSum.mpr hq, hu⟩

theorem collectorMachineSource_union {α β μ ν Ω : Type}
    (L : Finset α) (R : Finset β) (F : Finset μ) (B : Finset ν)
    (outsideLeft : α → Finset Ω) (outsideRight : β → Finset Ω)
    (machineLeft : μ → Finset Ω) (machineRight : ν → Finset Ω) :
    ((L.disjSum F).biUnion (Sum.elim outsideLeft machineLeft)) ∪
      ((R.disjSum B).biUnion (Sum.elim outsideRight machineRight)) =
    (L.biUnion outsideLeft ∪ R.biUnion outsideRight) ∪ (F.biUnion machineLeft ∪ B.biUnion machineRight) := by
  rw [biUnion_sum_elim, biUnion_sum_elim]
  ac_rfl

end ContinuousRectangleTilings
