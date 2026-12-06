import Theorems.RectangleTilingsStreamPhaseBalance
import Theorems.RectangleTilingsProtectedTransportStrip

/-! Resolve an entire literal phase class of a protected transport strip. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

/-- Positive local fills for the neutral projected complements close the
entire phase class on its actual channel supports. All other protected
carriers are kept in their original places. -/
theorem TwoAxisCondition.commonTransport_phaseStrip_positive {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) {κ ι : Type*} (i : Fin 4) (M n : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) (start : ℤ) (F : Finset (Site 3))
    (I : Finset ι) (lower : ι → ℤ) (width : ι → ℕ) (base : ι → Finset (Site 3))
    (hLo : ∀ t ∈ I, lower t ≡ start [ZMOD (M : ℤ)])
    (hHi : ∀ t ∈ I, lower t + (width t : ℤ) ≡ start [ZMOD (M : ℤ)])
    (S : Finset κ) (normal : κ → Fin 4) (lo : κ → ℤ) (len : κ → ℕ) (foot : κ → Finset (Site 3))
    (hLen : ∀ t ∈ S, M ∣ len t)
    (hSep : (S : Set κ).PairwiseDisjoint (fun t => extrudedRegion (normal t) (lo t) (len t) (foot t)))
    (hZero : finiteRegionCharge P (S.biUnion (fun t => extrudedRegion (normal t) (lo t) (len t) (foot t))) = 0) :
    let Q := ContinuousRectangleTilings.deleteAxisPalette P i
    let z (k : ℕ) := start + ((k * M : ℕ) : ℤ)
    let active (k : ℕ) := I.filter fun t => lower t ≤ z k ∧ z k + (M : ℤ) ≤ lower t + (width t : ℤ)
    let phase := S.filter fun t => normal t = i ∧ lo t ≡ start [ZMOD (M : ℤ)]
    let ports (k : ℕ) := (phase.filter (fun t => lo t ≤ z k ∧ z k < lo t + (len t : ℤ))).biUnion foot
    let domain (k : ℕ) := F \ (active k).biUnion base
    let carrier := I.biUnion fun t => extrudedRegion i (lower t) (width t) (base t)
    let target := phase.biUnion fun t => extrudedRegion i (lo t) (len t) (foot t)
    (∀ k < n, ports k ⊆ domain k) → (∀ k < n, finiteRegionCharge Q (domain k) = 0) →
    (∀ k < n, finiteRegionCharge Q (domain k \ ports k) = 0 →
      FiniteRegionTiling Q (domain k \ ports k)) →
    FiniteRegionTiling P (extrudedRegion i start (n * M) F \ (carrier ∪ target)) := by
  classical
  intro Q z active phase ports domain carrier target hInside hDomain hFill
  have hNeutral (k : ℕ) : finiteRegionCharge Q (ports k) = 0 :=
    hP.disjoint_streams_phase_union_charge_zero M hM S normal lo len foot hLen hSep hZero i start (z k)
  have hF (k : ℕ) (hk : k < n) : FiniteRegionTiling Q (F \ ((active k).biUnion base ∪ ports k)) := by
    have hEq : F \ ((active k).biUnion base ∪ ports k) = domain k \ ports k := by
      ext v
      simp only [domain, Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [hEq]
    apply hFill k hk
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ (hInside k hk), hDomain k hk, hNeutral k, sub_zero]
  have hPositive := commonTransport_alignedStrip_positive i M n hMpos (fun R hR => hM R hR i)
    start F I lower width base hLo hHi ports hF
  let staged := (Finset.range n).biUnion fun k => extrudedRegion i (z k) M (ports k)
  have hZ (k : ℕ) : z k ≡ start [ZMOD (M : ℤ)] := by
    have hd : (M : ℤ) ∣ ((k * M : ℕ) : ℤ) := by exact_mod_cast dvd_mul_left M k
    simpa only [z, add_zero] using (Int.ModEq.refl start).add (Int.modEq_zero_iff_dvd.mpr hd)
  have hBlock (k : ℕ) {u : Site 4} (hLow : z k ≤ u i) (hHigh : u i < z k + (M : ℤ)) :
      u ∈ target ↔ i.removeNth u ∈ ports k := by
    constructor
    · intro hu
      obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hu
      have hp := Finset.mem_filter.mp ht
      have hd : (M : ℤ) ∣ (len t : ℤ) := by exact_mod_cast hLen t hp.1
      have hh : lo t + (len t : ℤ) ≡ start [ZMOD (M : ℤ)] := by
        simpa only [add_zero] using hp.2.2.add (Int.modEq_zero_iff_dvd.mpr hd)
      obtain ⟨hlo, hhi, hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      rcases phaseBlock_inside_or_disjoint M hMpos start (lo t) (lo t + (len t : ℤ)) (z k) hp.2.2 hh (hZ k)
        with hn | hn | ⟨hl, hr⟩
      · omega
      · omega
      · exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hl, by omega⟩, hb⟩
    · intro hu
      obtain ⟨t, ht, hv⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hp, hlo, hhi⟩ := Finset.mem_filter.mp ht
      have htS := Finset.mem_filter.mp hp
      have hd : (M : ℤ) ∣ (len t : ℤ) := by exact_mod_cast hLen t htS.1
      have he : lo t + (len t : ℤ) ≡ start [ZMOD (M : ℤ)] := by
        simpa only [add_zero] using htS.2.2.add (Int.modEq_zero_iff_dvd.mpr hd)
      have hUpper := phaseBlock_inside_or_disjoint M hMpos start (lo t) (lo t + (len t : ℤ)) (z k)
        htS.2.2 he (hZ k)
      refine Finset.mem_biUnion.mpr ⟨t, hp, (mem_extrudedRegion _ _ _ _ _).mpr ⟨by omega, ?_, hv⟩⟩
      rcases hUpper with hn | hn | hn <;> omega
  have hAt (u : Site 4) (hu : u ∈ extrudedRegion i start (n * M) F) : u ∈ staged ↔ u ∈ target := by
    constructor
    · intro hs
      obtain ⟨k, _, hp⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨hl, hh, hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp hp
      exact (hBlock k hl hh).mpr hb
    · intro ht
      rw [← extrudedRegion_periodBlocks i start M n F] at hu
      obtain ⟨k, hk, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hl, hh, _⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      exact Finset.mem_biUnion.mpr ⟨k, hk,
        (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, (hBlock k hl hh).mp ht⟩⟩
  have hEq : extrudedRegion i start (n * M) F \ (carrier ∪ staged) =
      extrudedRegion i start (n * M) F \ (carrier ∪ target) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    by_cases h : u ∈ extrudedRegion i start (n * M) F
    · simp only [h, true_and, hAt u h]
    · simp only [h, false_and]
  rw [← hEq]
  exact hPositive

end ContinuousRectangleTilings
