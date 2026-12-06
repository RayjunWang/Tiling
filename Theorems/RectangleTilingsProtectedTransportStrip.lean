import Theorems.RectangleTilingsProcessorAlignment
import Theorems.RectangleTilingsCommonTransportBlocks

/-! A periodic target strip with literal aligned carriers and varying ports. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Positive projected fills produce the entire target strip with
straight carrier regions and target ports reserved on their exact
supports. The actual projected hole list is computed on each block. -/
theorem commonTransport_alignedStrip_positive {P : Finset (Box 4)} {ι : Type*}
    (i : Fin 4) (M n : ℕ) (hMpos : 0 < M) (hM : ∀ R ∈ P, (R i : ℕ) ∣ M)
    (start : ℤ) (F : Finset (Site 3))
    (I : Finset ι) (lower : ι → ℤ) (width : ι → ℕ) (base : ι → Finset (Site 3))
    (hLo : ∀ t ∈ I, lower t ≡ start [ZMOD (M : ℤ)])
    (hHi : ∀ t ∈ I, lower t + (width t : ℤ) ≡ start [ZMOD (M : ℤ)])
    (ports : ℕ → Finset (Site 3)) :
    let z (k : ℕ) := start + ((k * M : ℕ) : ℤ)
    let active (k : ℕ) := I.filter fun t => lower t ≤ z k ∧ z k + (M : ℤ) ≤ lower t + (width t : ℤ)
    let carriers := I.biUnion fun t => extrudedRegion i (lower t) (width t) (base t)
    let target := (Finset.range n).biUnion fun k => extrudedRegion i (z k) M (ports k)
    (∀ k < n, FiniteRegionTiling (deleteAxisPalette P i) (F \ ((active k).biUnion base ∪ ports k))) →
    FiniteRegionTiling P (extrudedRegion i start (n * M) F \ (carriers ∪ target)) := by
  classical
  intro z active carriers target hFill
  have hz (k : ℕ) : z k ≡ start [ZMOD (M : ℤ)] := by
    have hd : (M : ℤ) ∣ ((k * M : ℕ) : ℤ) := by exact_mod_cast dvd_mul_left M k
    have he := (Int.ModEq.refl (n := (M : ℤ)) start).add (Int.modEq_zero_iff_dvd.mpr hd)
    simpa only [z, add_zero] using he
  have hStep {k l : ℕ} (h : k < l) : z k + (M : ℤ) ≤ z l := by
    have hs : (k + 1) * M ≤ l * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt h)
    have hs' : (((k + 1) * M : ℕ) : ℤ) ≤ ((l * M : ℕ) : ℤ) := by exact_mod_cast hs
    simp only [Nat.add_mul, Nat.one_mul, Nat.cast_add] at hs'
    change start + ((k * M : ℕ) : ℤ) + (M : ℤ) ≤ start + ((l * M : ℕ) : ℤ)
    omega
  have hLocal (k : ℕ) (hk : k < n) :
      extrudedRegion i (z k) M F \ (carriers ∪ target) =
        extrudedRegion i (z k) M (F \ ((active k).biUnion base ∪ ports k)) := by
    have hs : extrudedRegion i (z k) M F \ (carriers ∪ target) =
        (extrudedRegion i (z k) M F \ carriers) \ target := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    have hc : extrudedRegion i (z k) M F \ carriers =
        extrudedRegion i (z k) M (F \ (active k).biUnion base) :=
      phaseBlock_sdiff_alignedCarriers i M hMpos start (z k) (hz k) F I lower width base hLo hHi
    rw [hs, hc]
    ext u
    have htarget (hl : z k ≤ u i) (hr : u i < z k + (M : ℤ)) :
        u ∈ target ↔ i.removeNth u ∈ ports k := by
      constructor
      · intro hu
        obtain ⟨l, _, hu⟩ := Finset.mem_biUnion.mp hu
        obtain ⟨hl', hr', hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
        rcases lt_trichotomy k l with h | rfl | h
        · exact False.elim ((not_lt_of_ge ((hStep h).trans hl')) hr)
        · exact hb
        · exact False.elim ((not_lt_of_ge ((hStep h).trans hl)) hr')
      · intro hu
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk,
          (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hr, hu⟩⟩
    simp only [Finset.mem_sdiff, mem_extrudedRegion, Finset.mem_union, not_or]
    constructor
    · rintro ⟨⟨hl, hr, hF, hA⟩, hT⟩
      exact ⟨hl, hr, hF, hA, fun hp => hT ((htarget hl hr).mpr hp)⟩
    · rintro ⟨hl, hr, hF, hA, hP⟩
      exact ⟨⟨hl, hr, hF, hA⟩, fun ht => hP ((htarget hl hr).mp ht)⟩
  have hcover : (Finset.range n).biUnion
      (fun k => extrudedRegion i (z k) M (F \ ((active k).biUnion base ∪ ports k))) =
        extrudedRegion i start (n * M) F \ (carriers ∪ target) := by
    rw [← extrudedRegion_periodBlocks i start M n F]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, h⟩
      have h' := Finset.mem_sdiff.mp ((hLocal k hk).symm ▸ h)
      exact ⟨⟨k, hk, h'.1⟩, h'.2⟩
    · rintro ⟨⟨k, hk, h⟩, hNot⟩
      exact ⟨k, hk, (hLocal k hk) ▸ (Finset.mem_sdiff.mpr ⟨h, hNot⟩)⟩
  rw [← hcover]
  apply commonTransportBlocks_positive (M := M) (hM := hM)
  · exact fun _ _ => dvd_refl _
  · intro k _ l _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (hStep h)
    · exact Or.inr (hStep h)
  · intro k hk
    exact hFill k (Finset.mem_range.mp hk)

end ContinuousRectangleTilings
