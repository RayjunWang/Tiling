import Theorems.RectangleTilingsProjectedSliceBalance
import Theorems.RectangleTilingsProjectedPositiveLift

/-!
# Literal four-dimensional event prefixes

Starting columns contribute the complement of their footprint in a
neutral work carrier. Ending columns contribute their actual footprint.
The two contributions balance independently at every exact endpoint.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Starting complements and ending footprints have total zero charge at
each interior event. Both index sets omit zero-length original ports. -/
theorem projectedEvent_prefixCharges_eq_zero {ι : Type*}
    (P : Finset (Box 4)) (i : Fin 4) (a z : ℤ) (L : ℕ) (F : Finset (Site 3))
    (ports : Finset ι) (start : ι → ℤ) (len : ι → ℕ)
    (base carrier : ι → Finset (Site 3))
    (hdisj : (ports : Set ι).PairwiseDisjoint (fun r => extrudedRegion i (start r) (len r) (base r)))
    (hsub : ports.biUnion (fun r => extrudedRegion i (start r) (len r) (base r)) ⊆
      extrudedRegion i a L F)
    (hzero : finiteRegionCharge P (extrudedRegion i a L F \
      ports.biUnion (fun r => extrudedRegion i (start r) (len r) (base r))) = 0)
    (hz : a < z ∧ z < a + (L : ℤ))
    (hcarrier : ∀ r ∈ ports, start r = z → 0 < len r →
      base r ⊆ carrier r ∧ finiteRegionCharge (deleteAxisPalette P i) (carrier r) = 0) :
    (∑ r ∈ ports.filter (fun r => start r + (len r : ℤ) = z ∧ 0 < len r),
      finiteRegionCharge (deleteAxisPalette P i) (base r)) +
    (∑ r ∈ ports.filter (fun r => start r = z ∧ 0 < len r),
      finiteRegionCharge (deleteAxisPalette P i) (carrier r \ base r)) = 0 := by
  have he := projectedPorts_event_charge_balance P i a z L F ports start len base hdisj hsub hzero hz
  have hs : (∑ r ∈ ports.filter (fun r => start r = z ∧ 0 < len r),
      finiteRegionCharge (deleteAxisPalette P i) (carrier r \ base r)) =
      ∑ r ∈ ports.filter (fun r => start r = z ∧ 0 < len r),
        -finiteRegionCharge (deleteAxisPalette P i) (base r) := by
    apply Finset.sum_congr rfl
    intro r hr
    obtain ⟨hm, hst, hlen⟩ := Finset.mem_filter.mp hr
    obtain ⟨hin, hZ⟩ := hcarrier r hm hst hlen
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hin, hZ, zero_sub]
  rw [hs, Finset.sum_neg_distrib, he, add_neg_cancel]

/-- A work carrier below a hole and the physical hole together form two
prefixes. The shorter prefix is over the carrier minus the hole footprint.
Taking the longer prefix to the top also gives the starting-column rule. -/
theorem interiorEvent_prefixes (i : Fin 4) (start : ℤ) (front len : ℕ)
    (F C : Finset (Site 3)) (hF : F ⊆ C) :
    let lower := extrudedRegion i start front C
    let hole := extrudedRegion i (start + (front : ℤ)) len F
    let short := extrudedRegion i start front (C \ F)
    let long := extrudedRegion i start (front + len) F
    Disjoint lower hole ∧ Disjoint short long ∧ lower ∪ hole = short ∪ long := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hl hh
    have h₁ := (mem_extrudedRegion _ _ _ _ _).mp hl
    have h₂ := (mem_extrudedRegion _ _ _ _ _).mp hh
    omega
  · apply Finset.disjoint_left.mpr
    intro u hs hl
    have h₁ := (mem_extrudedRegion _ _ _ _ _).mp hs
    have h₂ := (mem_extrudedRegion _ _ _ _ _).mp hl
    exact (Finset.mem_sdiff.mp h₁.2.2).2 h₂.2.2
  · ext u
    simp only [Finset.mem_union, mem_extrudedRegion, Nat.cast_add, Finset.mem_sdiff]
    constructor
    · rintro (⟨hlo, hhi, hc⟩ | ⟨hlo, hhi, hf⟩)
      · by_cases hmem : Fin.removeNth i u ∈ F
        · exact Or.inr ⟨hlo, by omega, hmem⟩
        · exact Or.inl ⟨hlo, hhi, hc, hmem⟩
      · exact Or.inr ⟨by omega, by omega, hf⟩
    · rintro (⟨hlo, hhi, hc, _⟩ | ⟨hlo, hhi, hf⟩)
      · exact Or.inl ⟨hlo, hhi, hc⟩
      · by_cases ht : u i < start + (front : ℤ)
        · exact Or.inl ⟨hlo, ht, hF hf⟩
        · exact Or.inr ⟨by omega, by omega, hf⟩

/-- A prefix converter leaves exactly F below the event and T above it.
The exterior remains one full-height piece. The split occurs at the
literal event level, with no height gap between the pieces. -/
theorem prefixConverter_region_partition (i : Fin 4) (start : ℤ) (front rear : ℕ)
    (base arena input output : Finset (Site 3))
    (hArena : arena ⊆ base) (hInput : input ⊆ arena) (hOutput : output ⊆ arena) :
    let outside := extrudedRegion i start (front + rear) (base \ arena)
    let below := extrudedRegion i start front (arena \ input)
    let above := extrudedRegion i (start + (front : ℤ)) rear (arena \ output)
    let holes := extrudedRegion i start front input ∪
      extrudedRegion i (start + (front : ℤ)) rear output
    Disjoint below above ∧ Disjoint outside (below ∪ above) ∧
      outside ∪ (below ∪ above) = extrudedRegion i start (front + rear) base \ holes := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hl hh
    have hlo := (mem_extrudedRegion _ _ _ _ _).mp hl
    have hhi := (mem_extrudedRegion _ _ _ _ _).mp hh
    omega
  · apply Finset.disjoint_left.mpr
    intro u hExt hh
    have hn := (Finset.mem_sdiff.mp ((mem_extrudedRegion _ _ _ _ _).mp hExt).2.2).2
    rcases Finset.mem_union.mp hh with h | h <;>
      exact hn (Finset.mem_sdiff.mp ((mem_extrudedRegion _ _ _ _ _).mp h).2.2).1
  · ext u
    simp only [Finset.mem_union, Finset.mem_sdiff, mem_extrudedRegion, Nat.cast_add]
    constructor
    · rintro (⟨hlo, hhi, hb, ha⟩ | (⟨hlo, hhi, ha, hi⟩ | ⟨hlo, hhi, ha, ho⟩))
      · refine ⟨⟨hlo, hhi, hb⟩, ?_⟩
        rintro (⟨_, _, hi⟩ | ⟨_, _, ho⟩)
        · exact ha (hInput hi)
        · exact ha (hOutput ho)
      · refine ⟨⟨hlo, by omega, hArena ha⟩, ?_⟩
        rintro (⟨_, _, hi'⟩ | ⟨hl, _, _⟩)
        · exact hi hi'
        · omega
      · refine ⟨⟨by omega, by omega, hArena ha⟩, ?_⟩
        rintro (⟨_, h', _⟩ | ⟨_, _, ho'⟩)
        · omega
        · exact ho ho'
    · rintro ⟨⟨hlo, hhi, hb⟩, hholes⟩
      by_cases ha : Fin.removeNth i u ∈ arena
      · by_cases ht : u i < start + (front : ℤ)
        · exact Or.inr (Or.inl ⟨hlo, ht, ha, fun hi => hholes (Or.inl ⟨hlo, ht, hi⟩)⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega, ha,
            fun ho => hholes (Or.inr ⟨by omega, by omega, ho⟩)⟩)
      · exact Or.inl ⟨hlo, hhi, hb, ha⟩

/-- Assemble the three positive subfillings of the prefix converter in
their actual disjoint regions. -/
theorem prefixConverter_assemble {P : Finset (Box 4)} (i : Fin 4) (start : ℤ) (front rear : ℕ)
    (base arena input output : Finset (Site 3))
    (hArena : arena ⊆ base) (hInput : input ⊆ arena) (hOutput : output ⊆ arena)
    (hexterior : FiniteRegionTiling P (extrudedRegion i start (front + rear) (base \ arena)))
    (hbelow : FiniteRegionTiling P (extrudedRegion i start front (arena \ input)))
    (habove : FiniteRegionTiling P (extrudedRegion i (start + (front : ℤ)) rear (arena \ output))) :
    FiniteRegionTiling P (extrudedRegion i start (front + rear) base \
      (extrudedRegion i start front input ∪ extrudedRegion i (start + (front : ℤ)) rear output)) := by
  obtain ⟨hb, hExt, he⟩ := prefixConverter_region_partition i start front rear base arena
    input output hArena hInput hOutput
  rw [← he]
  exact hexterior.union (hbelow.union habove hb) hExt

end ContinuousRectangleTilings

