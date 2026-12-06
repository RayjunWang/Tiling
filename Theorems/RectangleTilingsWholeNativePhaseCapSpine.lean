import Theorems.RectangleTilingsNativePacketBulkJoin
import Theorems.RectangleTilingsPhaseAlignedNativeCharge

/-! Keep each native producer and its hole undivided across the phase cuts.
The caps occupy only the cells outside those full native producers. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.close_wholeNativePhaseCapSpine_three {P : Finset (Box 3)}
    {κ σ ν : Type} [Fintype κ] [Fintype σ]
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (A : HalfOpenLatticeBox 3) (lo hi : ℤ)
    (hA : ∀ j, A.lower j ≤ A.upper j) (hLo : A.lower 0 ≤ lo) (hSpan : lo ≤ hi)
    (hHi : hi ≤ A.upper 0) (hPhase : hi ≡ lo [ZMOD (M : ℤ)])
    (S : Finset ν) (W : ν → HalfOpenLatticeBox 3)
    (hW : ∀ i ∈ S, (W i).IsNestedIn (A.axisSlab 0 lo hi))
    (hEnds : ∀ i ∈ S, (W i).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (W i).upper 0 ≡ lo [ZMOD (M : ℤ)])
    (arena foreign ordinary : Finset (Site 3))
    (native old nativeOutput : κ → Finset (Site 3))
    (corner relay capOutput : σ → Finset (Site 3)) :
    let caps := phaseCapCells A 0 lo hi
    let nativeAll := Finset.univ.biUnion native
    let relayAll := Finset.univ.biUnion relay
    let middle := S.biUnion (fun i => (W i).finsetCells)
    let wrapper := caps ∪ middle
    let physical := Finset.univ.biUnion old
    let outputs := Finset.univ.biUnion (Sum.elim nativeOutput capOutput)
    wrapper = caps ∪ (arena ∪ (nativeAll ∪ relayAll)) →
    arena ⊆ middle → relayAll ⊆ middle →
    Disjoint arena (nativeAll ∪ relayAll) →
    Disjoint (arena ∪ (nativeAll ∪ relayAll)) foreign →
    finiteRegionCharge P (A.finsetCells \ physical) = 0 →
    finiteRegionCharge P (wrapper ∩ foreign) = 0 →
    ordinary ∪ Finset.univ.biUnion corner = caps \ (foreign ∪ nativeAll) →
    Disjoint ordinary (Finset.univ.biUnion corner) →
    FiniteRegionTiling P ordinary →
    (Pairwise fun i j : κ ⊕ σ => Disjoint (Sum.elim native relay i) (Sum.elim native relay j)) →
    (Pairwise fun i j => Disjoint (corner i) (corner j)) →
    (∀ i, old i ⊆ native i) →
    (∀ i, FiniteRegionTiling P ((native i \ old i) ∪ nativeOutput i)) →
    (∀ i, FiniteRegionTiling P ((corner i ∪ relay i) ∪ capOutput i)) →
    (∀ i : κ ⊕ σ, Sum.elim nativeOutput capOutput i ⊆ arena) →
    (Pairwise fun i j : κ ⊕ σ => Disjoint (Sum.elim nativeOutput capOutput i) (Sum.elim nativeOutput capOutput j)) →
    (finiteRegionCharge P (arena \ outputs) = 0 → FiniteRegionTiling P (arena \ outputs)) →
    FiniteRegionTiling P ((wrapper \ physical) \ foreign) := by
  intro caps nativeAll relayAll middle wrapper physical outputs hWrap hArena hRelay hArenaApart hAvoid hPhysicalZero
    hForeignZero hCover hOrdDis hOrdTile hCentralPair hCornerPair hOld hNativeTile hCapTile hOut hOutPair hFill
  obtain ⟨hCapSlab, hCapUnion⟩ := phaseCaps_partition A 0 lo hi hLo hSpan hHi
  have hSlab : middle ⊆ (A.axisSlab 0 lo hi).finsetCells := by
    intro u hu
    obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.mp hu
    exact (hW i hi).finsetCells_subset hm
  have hCapMiddle := hCapSlab.mono_right hSlab
  have hMiddleZero : finiteRegionCharge P middle = 0 :=
    hP.phaseAlignedBoxUnion_charge_zero_three M hM S W 0 lo hEnds
  have hNative (i : κ) : native i ⊆ nativeAll :=
    Finset.subset_biUnion_of_mem native (Finset.mem_univ i)
  have hRel (i : σ) : relay i ⊆ relayAll :=
    Finset.subset_biUnion_of_mem relay (Finset.mem_univ i)
  have hPhysNative : physical ⊆ nativeAll := by
    intro u hu
    obtain ⟨i, _, ho⟩ := Finset.mem_biUnion.mp hu
    exact hNative i (hOld i ho)
  have hPhysical : physical ⊆ wrapper := by
    rw [hWrap]
    exact hPhysNative.trans (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have hWrapInside : wrapper ⊆ A.finsetCells := by
    rw [← hCapUnion]
    exact Finset.union_subset Finset.subset_union_left (hSlab.trans Finset.subset_union_right)
  have hForeignPhys : Disjoint physical foreign :=
    hAvoid.mono_left (hPhysNative.trans (Finset.subset_union_left.trans Finset.subset_union_right))
  have hWhole := hP.phaseCapWrapper_residual_charge_zero_three M hM A 0 lo hi hA hLo hSpan hHi
    (Int.modEq_iff_dvd.mp hPhase.symm) middle physical (wrapper ∩ foreign) hSlab hMiddleZero
    (hPhysical.trans hWrapInside) hPhysicalZero (Finset.union_subset hPhysical Finset.inter_subset_left)
    (hForeignPhys.mono_right Finset.inter_subset_right) hForeignZero
  let cornerAll := Finset.univ.biUnion corner
  let node := Sum.elim native (fun i => corner i ∪ relay i)
  let raw := Sum.elim old (fun _ : σ => (∅ : Finset (Site 3)))
  let output := Sum.elim nativeOutput capOutput
  let kept := foreign ∪ ordinary
  have hCorner (i : σ) : corner i ⊆ cornerAll := Finset.subset_biUnion_of_mem corner (Finset.mem_univ i)
  have hOrd : ordinary ⊆ caps \ (foreign ∪ nativeAll) := hCover ▸ Finset.subset_union_left
  have hCorners : cornerAll ⊆ caps \ (foreign ∪ nativeAll) := hCover ▸ Finset.subset_union_right
  have hNativeApart : Disjoint nativeAll ordinary := by
    exact (Finset.sdiff_disjoint.mono_right Finset.subset_union_right).mono_left hOrd |>.symm
  have hRelayApart : Disjoint relayAll ordinary :=
    (hCapMiddle.mono_left (hOrd.trans Finset.sdiff_subset)).symm.mono_left hRelay
  have hCapNative : Disjoint cornerAll nativeAll :=
    (Finset.sdiff_disjoint.mono_right Finset.subset_union_right).mono_left hCorners
  have hCapRelay : Disjoint cornerAll relayAll :=
    (hCapMiddle.mono_left (hCorners.trans Finset.sdiff_subset)).mono_right hRelay
  have hNativeBase : nativeAll ⊆ wrapper \ kept := by
    intro u hu
    have hm : u ∈ nativeAll ∪ relayAll := Finset.mem_union_left _ hu
    refine Finset.mem_sdiff.mpr ⟨hWrap.symm ▸ Finset.mem_union_right _ (Finset.mem_union_right _ hm), ?_⟩
    rintro hf
    rcases Finset.mem_union.mp hf with hf | ho
    · exact Finset.disjoint_left.mp hAvoid (Finset.mem_union_right _ hm) hf
    · exact Finset.disjoint_left.mp hNativeApart hu ho
  have hRelayBase : relayAll ⊆ wrapper \ kept := by
    intro u hu
    have hm : u ∈ nativeAll ∪ relayAll := Finset.mem_union_right _ hu
    refine Finset.mem_sdiff.mpr ⟨hWrap.symm ▸ Finset.mem_union_right _ (Finset.mem_union_right _ hm), ?_⟩
    rintro hf
    rcases Finset.mem_union.mp hf with hf | ho
    · exact Finset.disjoint_left.mp hAvoid (Finset.mem_union_right _ hm) hf
    · exact Finset.disjoint_left.mp hRelayApart hu ho
  have hCornerBase : cornerAll ⊆ wrapper \ kept := by
    intro u hu
    obtain ⟨hc, hv⟩ := Finset.mem_sdiff.mp (hCorners hu)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left middle hc, fun hd => (Finset.mem_union.mp hd).elim
      (fun hf => hv (Finset.mem_union_left _ hf)) (fun ho => Finset.disjoint_left.mp hOrdDis ho hu)⟩
  have hNode (i : κ ⊕ σ) (_ : i ∈ Finset.univ) : node i ⊆ wrapper \ kept := by
    cases i with
    | inl i => exact (hNative i).trans hNativeBase
    | inr i => exact Finset.union_subset ((hCorner i).trans hCornerBase) ((hRel i).trans hRelayBase)
  have hPair : Pairwise fun i j : κ ⊕ σ => Disjoint (node i) (node j) := by
    intro i j hn
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hCentralPair hn
      | inr j =>
        exact Finset.disjoint_union_right.mpr ⟨hCapNative.symm.mono (hNative i) (hCorner j), hCentralPair hn⟩
    | inr i =>
      cases j with
      | inl j =>
        exact Finset.disjoint_union_left.mpr ⟨hCapNative.mono (hCorner i) (hNative j), hCentralPair hn⟩
      | inr j =>
        exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hCornerPair (fun e => hn (congrArg Sum.inr e)), hCapRelay.mono (hCorner i) (hRel j)⟩,
            Finset.disjoint_union_right.mpr ⟨hCapRelay.symm.mono (hRel i) (hCorner j), hCentralPair hn⟩⟩
  have hNodes : Finset.univ.biUnion node = nativeAll ∪ (cornerAll ∪ relayAll) := by
    ext u
    simp only [node, nativeAll, cornerAll, relayAll, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i | i, hi⟩
      · exact Or.inl ⟨i, hi⟩
      · rcases Finset.mem_union.mp hi with hc | hr
        · exact Or.inr (Or.inl ⟨i, hc⟩)
        · exact Or.inr (Or.inr ⟨i, hr⟩)
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨.inl i, hi⟩
      · exact ⟨.inr i, Finset.mem_union_left _ hi⟩
      · exact ⟨.inr i, Finset.mem_union_right _ hi⟩
  have hRaws : Finset.univ.biUnion raw = physical := by
    ext u
    simp only [raw, physical, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i | i, hi⟩
      · exact ⟨i, hi⟩
      · exact (Finset.notMem_empty _ hi).elim
    · rintro ⟨i, hi⟩
      exact ⟨.inl i, hi⟩
  have hFree : wrapper \ (kept ∪ Finset.univ.biUnion node) = arena := by
    rw [hNodes, hWrap]
    ext u
    simp only [kept, Finset.mem_sdiff, Finset.mem_union]
    have hh := Finset.ext_iff.mp hCover u
    simp only [Finset.mem_sdiff, Finset.mem_union] at hh
    have ha : u ∈ arena → u ∉ caps := fun h hc => Finset.disjoint_left.mp hCapMiddle hc (hArena h)
    have hb : u ∈ arena → u ∉ nativeAll ∪ relayAll := fun h hr => Finset.disjoint_left.mp hArenaApart h hr
    have hc : u ∈ arena → u ∉ foreign := fun h hf => Finset.disjoint_left.mp hAvoid (Finset.mem_union_left _ h) hf
    constructor
    · rintro ⟨hcap | h | hn | hr, hOut⟩
      · obtain ho | hx := hh.mpr ⟨hcap, fun h => h.elim
          (fun hf => hOut (Or.inl (Or.inl hf))) (fun hn => hOut (Or.inr (Or.inl hn)))⟩
        · exact (hOut (Or.inl (Or.inr ho))).elim
        · exact (hOut (Or.inr (Or.inr (Or.inl hx)))).elim
      · exact h
      · exact (hOut (Or.inr (Or.inl hn))).elim
      · exact (hOut (Or.inr (Or.inr (Or.inr hr)))).elim
    · intro h
      refine ⟨Or.inr (Or.inl h), ?_⟩
      rintro ((hf | ho) | hn | hx | hr)
      · exact hc h hf
      · exact ha h (hh.mp (Or.inl ho)).1
      · exact hb h (Finset.mem_union_left _ hn)
      · exact ha h (hh.mp (Or.inr hx)).1
      · exact hb h (Finset.mem_union_right _ hr)
  have hPlain : wrapper \ (foreign ∪ physical) = wrapper \ (physical ∪ wrapper ∩ foreign) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · exact fun ⟨hw, hn⟩ => ⟨hw, fun h => h.elim (fun hp => hn (Or.inr hp)) (fun hf => hn (Or.inl hf.2))⟩
    · exact fun ⟨hw, hn⟩ => ⟨hw, fun h => h.elim (fun hf => hn (Or.inr ⟨hw, hf⟩)) (fun hp => hn (Or.inl hp))⟩
  have hOrdInside : ordinary ⊆ wrapper \ (foreign ∪ physical) := by
    intro u hu
    obtain ⟨hc, hv⟩ := Finset.mem_sdiff.mp (hOrd hu)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left middle hc, fun ht =>
      hv ((Finset.mem_union.mp ht).elim (Finset.mem_union_left _) (fun hp => Finset.mem_union_right _ (hPhysNative hp)))⟩
  have hRemove : wrapper \ (kept ∪ Finset.univ.biUnion raw) = (wrapper \ (foreign ∪ physical)) \ ordinary := by
    rw [hRaws]
    ext u
    simp only [kept, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · exact fun ⟨hw, hn⟩ => ⟨⟨hw, fun h => h.elim (fun hf => hn (Or.inl (Or.inl hf))) (fun hp => hn (Or.inr hp))⟩,
        fun ho => hn (Or.inl (Or.inr ho))⟩
    · exact fun ⟨⟨hw, hn⟩, ho⟩ => ⟨hw, fun h => h.elim
        (fun hf => hf.elim (fun hf => hn (Or.inl hf)) ho) (fun hp => hn (Or.inr hp))⟩
  have hZero : finiteRegionCharge P (wrapper \ (kept ∪ Finset.univ.biUnion raw)) = 0 := by
    rw [hRemove, finiteRegionCharge_sdiff_of_subset _ _ _ hOrdInside, hPlain, hWhole, hOrdTile.charge_eq_zero, sub_zero]
  have h := FiniteRegionTiling.close_nativePacketBulk (P := P) Finset.univ wrapper kept node raw output hNode
    (fun i _ => by cases i <;> first | exact hOld _ | exact Finset.empty_subset _)
    (fun _ _ _ _ hne => hPair hne) (fun i _ => hFree.symm ▸ hOut i) (fun _ _ _ _ hne => hOutPair hne)
    (fun i _ => by cases i <;> first | exact hNativeTile _ | simpa [node, raw, output] using hCapTile _)
    (by rw [hFree]; exact hFill) hZero
  rw [hRemove] at h
  have hDone := (Finset.sdiff_union_of_subset hOrdInside) ▸ h.union hOrdTile Finset.sdiff_disjoint
  have hFinal : (wrapper \ physical) \ foreign = wrapper \ (foreign ∪ physical) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · exact fun ⟨⟨hw, hp⟩, hf⟩ => ⟨hw, fun h => h.elim hf hp⟩
    · exact fun ⟨hw, hn⟩ => ⟨⟨hw, fun hp => hn (Or.inr hp)⟩, fun hf => hn (Or.inl hf)⟩
  exact hFinal.symm ▸ hDone

end ContinuousRectangleTilings

