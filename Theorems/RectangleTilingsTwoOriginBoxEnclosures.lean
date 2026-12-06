import Theorems.RectangleTilingsTwoOriginEndpointGrid
import Theorems.RectangleTilingsDirectionalBandFootprints

/-! Common fat endpoint levels for arbitrary-residue bounded box families. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_twoOrigin_box_enclosures {d : ℕ} {ι : Type*} (I : Finset ι)
    (A : HalfOpenLatticeBox d) (B : ι → HalfOpenLatticeBox d) (M : ℕ+) (pad bound margin : ℕ)
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hBound : ∀ p ∈ I, ∀ j, (B p).upper j - (B p).lower j ≤ (bound : ℤ))
    (hGap : ∀ p ∈ I, ∀ j,
      ((B p).lower j = A.lower j ∨ (pad : ℤ) + (M : ℤ) ≤ (B p).lower j - A.lower j) ∧
      ((B p).upper j = A.upper j ∨ (pad : ℤ) + (M : ℤ) ≤ A.upper j - (B p).upper j))
    (hRoom : ∀ j, ((((I.card + 1) * (((M : ℕ) + bound + 2 * (pad + (M : ℕ)) + 1) * (M : ℕ)) : ℕ)) : ℤ)
      ≤ A.upper j - A.lower j)
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q)
      ((margin : ℤ) + ((pad : ℤ) + (M : ℤ)) + ((pad : ℤ) + (M : ℤ)))) :
    ∃ (E : ι → HalfOpenLatticeBox d) (levels : Fin d → Finset ℤ),
      (∀ p ∈ I, (B p).IsNestedIn (E p) ∧ (E p).IsNestedIn A) ∧
      (∀ p ∈ I, ∀ j, (M : ℤ) ∣ (E p).upper j - (E p).lower j) ∧
      (∀ j, A.lower j ∈ levels j ∧ A.upper j ∈ levels j ∧ (levels j).card ≤ 2 * I.card + 2) ∧
      (∀ p ∈ I, ∀ j, (E p).lower j ∈ levels j ∧ (E p).upper j ∈ levels j) ∧
      (∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (M : ℤ) ≤ y - x) ∧
      (∀ p ∈ I, ∀ j,
        (((B p).lower j = A.lower j ∧ (E p).lower j = A.lower j) ∨ (pad : ℤ) ≤ (B p).lower j - (E p).lower j) ∧
        (((B p).upper j = A.upper j ∧ (E p).upper j = A.upper j) ∨ (pad : ℤ) ≤ (E p).upper j - (B p).upper j) ∧
        (B p).lower j - (E p).lower j < (pad : ℤ) + (M : ℤ) ∧
        (E p).upper j - (B p).upper j < (pad : ℤ) + (M : ℤ)) ∧
      ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) (margin : ℤ)) := by
  classical
  let interval (j : Fin d) (p : ι) : EventInterval :=
    if hp : p ∈ I then ⟨(B p).lower j, (B p).upper j, (hNest p hp j).2.1⟩ else EventInterval.point 0
  have hRead (j : Fin d) (p : ι) (hp : p ∈ I) :
      (interval j p).lower = (B p).lower j ∧ (interval j p).upper = (B p).upper j := by
    simp [interval, hp]
  have hIn (j : Fin d) (p : ι) (hp : p ∈ I) :
      A.lower j ≤ (interval j p).lower ∧ (interval j p).upper ≤ A.upper j := by
    simpa only [(hRead j p hp).1, (hRead j p hp).2] using
      And.intro (hNest p hp j).1 (hNest p hp j).2.2
  have hWidths (j : Fin d) (p : ι) (hp : p ∈ I) : (interval j p).width ≤ bound := by
    apply Int.ofNat_le.mp
    rw [(interval j p).width_cast, (hRead j p hp).1, (hRead j p hp).2]
    exact hBound p hp j
  have h (j : Fin d) := exists_twoOrigin_interval_enclosures I (interval j) M (A.lower j) (A.upper j) pad bound
    (hIn j) (hWidths j)
    (fun p hp => by simpa only [(hRead j p hp).1, (hRead j p hp).2] using hGap p hp j) (hRoom j)
  choose lo hi levels hL hU hK hFat hShape hMargins using h
  let E (p : ι) : HalfOpenLatticeBox d := ⟨fun j => lo j p, fun j => hi j p⟩
  have hCalc (p : ι) (hp : p ∈ I) (j : Fin d) := hShape j p hp
  have hPad (p : ι) (hp : p ∈ I) (j : Fin d) := hMargins j p hp
  refine ⟨E, levels, ?_, ?_, fun j => ⟨hL j, hU j, hK j⟩, ?_, hFat, ?_, ?_⟩
  · intro p hp
    constructor
    · intro j
      have x := hCalc p hp j
      rw [(hRead j p hp).1, (hRead j p hp).2] at x
      exact ⟨x.2.2.2.1, (hNest p hp j).2.1, x.2.2.2.2.1⟩
    · intro j
      have x := hCalc p hp j
      rw [(hRead j p hp).1, (hRead j p hp).2] at x
      exact ⟨x.2.2.1, x.2.2.2.1.trans ((hNest p hp j).2.1.trans x.2.2.2.2.1),
        x.2.2.2.2.2.1⟩
  · exact fun p hp j => (hCalc p hp j).2.2.2.2.2.2
  · exact fun p hp j => ⟨(hCalc p hp j).1, (hCalc p hp j).2.1⟩
  · intro p hp j
    simpa only [E, (hRead j p hp).1, (hRead j p hp).2] using hPad p hp j
  · intro p hp q hq he
    have hExpansion (s : ι) (hs : s ∈ I) (j : Fin d) :=
      (show (B s).lower j - (E s).lower j < (pad : ℤ) + (M : ℤ) ∧
        (E s).upper j - (B s).upper j < (pad : ℤ) + (M : ℤ) by
          simpa only [E, (hRead j s hs).1, (hRead j s hs).2] using (hPad s hs j).2.2)
    exact (hSep hp hq he).expanded_both (fun j => ⟨(hExpansion p hp j).1.le, (hExpansion p hp j).2.le⟩)
      (fun j => ⟨(hExpansion q hq j).1.le, (hExpansion q hq j).2.le⟩)

end ContinuousRectangleTilings

