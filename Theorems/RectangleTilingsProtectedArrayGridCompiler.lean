import Theorems.RectangleTilingsProtectedArrayGridStrips
import Theorems.RectangleTilingsProtectedArrayRowPorts

/-! Joint protected compilation of the active rows of an actual array grid. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators Classical

variable {P : Finset (Box 4)}

theorem exists_positiveProtectedArrayGridStrips_four (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ (floor : ℕ) (G : ℤ), 0 ≤ G →
    ∃ pad C upper minScale : ℕ, 0 < pad ∧ 0 < C ∧ floor ≤ C ∧ 0 < upper ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ gap room exportBound : ℕ,
    ∀ {ι : Type} (I : Finset ι) (a : ι → Atom P) (B : HalfOpenLatticeBox 3) (axis : Fin 3)
      (width rows : ℕ) (label : ι → Fin rows) (mode : Fin rows → Option ℕ) (start : ℤ) (H : ℕ),
    let Q (q : Fin rows) := arrayGridStrip B axis width q.val
    let row (q : Fin rows) := I.filter (fun p => label p = q)
    let key := fun p => (a p).carrier
    I.card ≤ maxCount → 0 < width → (M : ℤ) ∣ (width : ℤ) →
    B.upper axis = B.lower axis + (rows : ℤ) * (width : ℤ) →
    (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
    (∀ q j, (room : ℤ) ≤ (Q q).upper j - (Q q).lower j) →
    (M : ℕ) ∣ H →
    (∀ p ∈ I, (mode (label p)).getD (a p).height ≤ H) →
    (∀ p ∈ I, ∀ j, (Q (label p)).lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ (Q (label p)).upper j) →
    ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
      (arrayFootprint movie (a q) scale) (gap : ℤ)) →
    (∀ q k, mode q = some k → 0 < k → pad ≤ k ∧ k + pad ≤ H ∧
      (∑ p ∈ row q, footprintCharge M movie (a p)) = 0) →
    Set.InjOn key (I : Set ι) →
    ∃ A Z : ArrayBoundary P movie scale, ∃ ports : Fin rows → Finset (Site 4),
      A.carriers = (I.filter fun p => mode (label p) = none).image key ∧
      Z.carriers = I.image key ∧
      (∀ p ∈ I, mode (label p) = none → A.height (key p) = (a p).height) ∧
      (∀ p ∈ I, Z.height (key p) = (mode (label p)).getD (a p).height) ∧
      PositiveArrayStage B.finsetCells A Z (Finset.univ.biUnion ports) start H ∧
      (∀ q, ports q = ∅ ∨ ∃ k : ℕ, mode q = some k ∧ 0 < k ∧
        ∃ R : GroupedArrayTopExports P M movie upper exportBound (start + (k : ℤ)) (start + (H : ℤ))
          ((Q q).finsetCells \ arrayRowBase movie scale (fun j => a ((row q).equivFin.symm j).val)),
        ports q = R.region) ∧
      ∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) (C + (M : ℕ)) (rows * exportBound) true
          (Finset.univ.biUnion ports),
        (∀ j k, k ≠ S.normal j → (C : ℤ) ≤ (S.box j).upper k - (S.box j).lower k ∧
          (S.box j).upper k - (S.box j).lower k < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun j k => (projectedLatticeBox (S.box j) movie).SeparatedBy
          (projectedLatticeBox (S.box k) movie) G) := by
  obtain ⟨D, hD, old⟩ := exists_positiveParallelArrayStrip_four hP movie
  refine ⟨D, hD, fun M hM hDM floor G hG => ?_⟩
  obtain ⟨oldPad, oldUpper, oldMin, hOldPad, _, hOldMin, old⟩ := old M hM hDM
  obtain ⟨C, lower, upper, newMin, hC, hFloor, hLower, hUpper, hNewMin, batch⟩ :=
    exists_positiveProtectedNeutralArrayRows_four hP M movie hM floor G hG
  let pad := max oldPad (max lower upper)
  let minimum := max oldMin newMin
  refine ⟨pad, C, upper, minimum, hOldPad.trans_le (le_max_left _ _), hC, hFloor, hUpper,
    hOldMin.trans_le (le_max_left _ _), ?_⟩
  intro scale hs hPhase maxCount
  obtain ⟨oldGap, oldRoom, oldBound, old⟩ := old scale ((le_max_left _ _).trans hs) hPhase maxCount
  obtain ⟨newGap, newRoom, bound, _, batch⟩ := batch scale ((le_max_right _ _).trans hs) hPhase maxCount
  let gap := max oldGap newGap
  let room := max oldRoom newRoom
  refine ⟨gap, room, bound, ?_⟩
  intro ι I a B axis width rows label mode start H Q row key hCount hw hWM hOuter hBP hRoom hH hFit
    hMargin hApart hNeutral hInj
  have hScale : 0 < scale := (hOldMin.trans_le (le_max_left _ _)).trans_le hs
  have smallMargin (g : ℕ) (hg : g ≤ gap) (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (Q (label p)).lower j + (g : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (g : ℤ) ≤ (Q (label p)).upper j := by
    have hh := hMargin p hp j
    have hg' : (g : ℤ) ≤ gap := Int.ofNat_le.mpr hg
    omega
  have smallApart (g : ℕ) (hg : g ≤ gap) :
      ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
        (arrayFootprint movie (a q) scale) (g : ℤ)) := by
    intro p hp q hq hn
    obtain ⟨j, hj⟩ := hApart hp hq hn
    have hg' : (g : ℤ) ≤ gap := Int.ofNat_le.mpr hg
    exact ⟨j, hj.imp (fun hh => by omega) (fun hh => by omega)⟩
  have oldLocal (q : Fin rows) := old (row q) a (Q q) (mode q) start H
    ((Finset.card_filter_le _ _).trans hCount)
    (fun j => (Int.ofNat_le.mpr (le_max_left oldRoom newRoom)).trans (hRoom q j))
    (arrayGridStrip_periodic B axis M width q.val hWM hBP) hH
    (fun p hp => by have hh := Finset.mem_filter.mp hp; simpa only [hh.2] using hFit p hh.1)
    (fun p hp j => by
      have hh := Finset.mem_filter.mp hp
      simpa only [hh.2] using smallMargin oldGap (le_max_left _ _) p hh.1 j)
    ((smallApart oldGap (le_max_left _ _)).mono (Finset.filter_subset _ _))
    (fun k hm hk => by
      obtain ⟨hl, hr, hz⟩ := hNeutral q k hm hk
      exact ⟨(le_max_left _ _).trans hl, by dsimp only [pad] at hr; omega, hz⟩)
    (hInj.mono (Finset.filter_subset _ _))
  choose oldA oldZ oldPorts hOldA hOldZ hOldReadA hOldReadZ hOldStages hOldPorts using oldLocal
  let Active := {q : Fin rows // ∃ k : ℕ, mode q = some k ∧ 0 < k}
  let n (q : Active) := (row q.val).card
  let e (q : Active) : Fin (n q) ≃ ↥(row q.val) := (row q.val).equivFin.symm
  let k (q : Active) := (mode q.val).getD 0
  have hMode (q : Active) : mode q.val = some (k q) := by
    obtain ⟨r, hr, _⟩ := q.property
    simpa only [k, hr, Option.getD_some] using hr
  have hk (q : Active) : 0 < k q := by
    obtain ⟨r, hr, hp⟩ := q.property
    simpa only [k, hr, Option.getD_some] using hp
  let b (q : Active) (j : Fin (n q)) : Atom P := { a (e q j).val with height := k q }
  have hNeutral' (q : Active) := hNeutral q.val (k q) (hMode q) (hk q)
  have hCharge (q : Active) : (∑ j, footprintCharge M movie (b q j)) = 0 := by
    change (∑ j, footprintCharge M movie (a (e q j).val)) = 0
    rw [(e q).sum_comp (fun s : ↥(row q.val) => footprintCharge M movie (a s.val))]
    exact (Finset.sum_attach _ _).trans (hNeutral' q).2.2
  have hInside (q : Active) (j : Fin (n q)) (t : Fin 3) :
      (Q q.val).lower t + (newGap : ℤ) ≤ (arrayFootprint movie (b q j) scale).lower t ∧
      (arrayFootprint movie (b q j) scale).upper t + (newGap : ℤ) ≤ (Q q.val).upper t := by
    have hh := Finset.mem_filter.mp (e q j).property
    simpa only [hh.2] using smallMargin newGap (le_max_right _ _) (e q j).val hh.1 t
  obtain ⟨family⟩ := batch n b (fun q => Q q.val) (fun _ => start) k (fun _ => H)
    (fun q => (Finset.card_filter_le _ _).trans hCount) (fun _ _ => rfl)
    (fun q => neutral_row_of_footprintCharge_zero M (b q) (fun _ => rfl) (hCharge q))
    (fun q => (le_max_left lower upper).trans ((le_max_right oldPad _).trans (hNeutral' q).1))
    (fun q => by
      have hh := (hNeutral' q).2.1
      have he : upper ≤ pad := (le_max_right lower upper).trans (le_max_right oldPad _)
      exact (Nat.add_le_add_left he (k q)).trans hh)
    (fun q j => (Int.ofNat_le.mpr (le_max_right oldRoom newRoom)).trans (hRoom q.val j))
    (fun q => arrayGridStrip_periodic B axis M width q.val.val hWM hBP)
    hInside
    (fun q j t hn => by
      have hj := Finset.mem_filter.mp (e q j).property
      have ht := Finset.mem_filter.mp (e q t).property
      exact smallApart newGap (le_max_right _ _) hj.1 ht.1
        (fun he => hn ((e q).injective (Subtype.ext he))))
    (fun q r hn => arrayGridStrips_pairwiseDisjoint B axis width rows (fun he => hn (Subtype.ext he)))
  have hFamilyKeys (q : Active) : (family.array q).carriers = (row q.val).image key := by
    apply (family.array q).carriers_eq_image_of_indexed (row q.val) key (family.count q)
      (hInj.mono (Finset.filter_subset _ _))
    intro p hp
    have hh := (family.atoms q ((e q).symm ⟨p, hp⟩)).1
    simpa only [b, Equiv.apply_symm_apply] using hh
  have hFamilyRead (q : Active) (p : ι) (hp : p ∈ row q.val) :
      (family.array q).height (key p) = (mode q.val).getD (a p).height := by
    have hm : key p ∈ (family.array q).carriers := by
      rw [hFamilyKeys q]; exact Finset.mem_image_of_mem _ hp
    simpa only [hMode q, Option.getD_some] using family.height q (key p) hm
  let chosenA (q : Fin rows) : ArrayBoundary P movie scale :=
    if hq : ∃ k, mode q = some k ∧ 0 < k then ArrayBoundary.empty P movie scale else oldA q
  let chosenZ (q : Fin rows) : ArrayBoundary P movie scale :=
    if hq : ∃ k, mode q = some k ∧ 0 < k then family.array ⟨q, hq⟩ else oldZ q
  let ports (q : Fin rows) : Finset (Site 4) :=
    if hq : ∃ k, mode q = some k ∧ 0 < k then (family.ports ⟨q, hq⟩).region else ∅
  have hInactive (q : Fin rows) (hq : ¬ ∃ k, mode q = some k ∧ 0 < k) : oldPorts q = ∅ := by
    rcases hOldPorts q with hh | ⟨r, hr, hp, _⟩
    · exact hh
    · exact False.elim (hq ⟨r, hr, hp⟩)
  have hA (q : Fin rows) : (chosenA q).carriers = if (mode q).isSome then ∅ else (row q).image key := by
    by_cases hq : ∃ k, mode q = some k ∧ 0 < k
    · rcases hq with ⟨r, hr, hp⟩
      have ha : ∃ k, mode q = some k ∧ 0 < k := ⟨r, hr, hp⟩
      simp only [chosenA, dif_pos ha, ArrayBoundary.empty, hr, Option.isSome_some, if_true]
    · simpa only [chosenA, dif_neg hq] using hOldA q
  have hZ (q : Fin rows) : (chosenZ q).carriers = (row q).image key := by
    by_cases hq : ∃ k, mode q = some k ∧ 0 < k
    · exact (show chosenZ q = family.array ⟨q, hq⟩ from dif_pos hq) ▸ hFamilyKeys ⟨q, hq⟩
    · simpa only [chosenZ, dif_neg hq] using hOldZ q
  have hReadA (q : Fin rows) (p : ι) (hp : p ∈ row q) (hm : mode q = none) :
      (chosenA q).height (key p) = (a p).height := by
    have hq : ¬ ∃ k, mode q = some k ∧ 0 < k := by simp [hm]
    simpa only [chosenA, dif_neg hq] using hOldReadA q p hp hm
  have hReadZ (q : Fin rows) (p : ι) (hp : p ∈ row q) :
      (chosenZ q).height (key p) = (mode q).getD (a p).height := by
    by_cases hq : ∃ k, mode q = some k ∧ 0 < k
    · simpa only [chosenZ, dif_pos hq] using hFamilyRead ⟨q, hq⟩ p hp
    · simpa only [chosenZ, dif_neg hq] using hOldReadZ q p hp
  have hStages (q : Fin rows) : PositiveArrayStage (Q q).finsetCells
      (chosenA q) (chosenZ q) (ports q) start H := by
    by_cases hq : ∃ k, mode q = some k ∧ 0 < k
    · simpa only [chosenA, chosenZ, ports, dif_pos hq] using family.positive ⟨q, hq⟩
    · simpa only [chosenA, chosenZ, ports, dif_neg hq, hInactive q hq] using hOldStages q
  obtain ⟨A, Z, hAall, hZall, hReadAall, hReadZall, hStage⟩ :=
    exists_indexedProtectedArrayGridJoin I a B axis width rows label mode start H chosenA chosenZ ports
      hScale hw hOuter hA hZ hReadA hReadZ hStages
  have hUnion : (Finset.univ.biUnion ports) = (Finset.univ.biUnion fun q : Active => (family.ports q).region) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      by_cases ha : ∃ k, mode q = some k ∧ 0 < k
      · exact ⟨⟨q, ha⟩, by simpa only [ports, dif_pos ha] using hq⟩
      · simp only [ports, dif_neg ha, Finset.notMem_empty] at hq
    · rintro ⟨q, hq⟩
      exact ⟨q.val, by simpa only [ports, dif_pos q.property] using hq⟩
  have hActiveCard : Fintype.card Active ≤ rows :=
    (Fintype.card_le_of_injective (fun q : Active => q.val) Subtype.val_injective).trans_eq (Fintype.card_fin rows)
  obtain ⟨S, equiv, _, hWidths, hSep⟩ := exists_protectedLiteralMoviePorts_of_rows M movie C upper bound
    (rows * bound) hC G hG (fun q : Active => start + (k q : ℤ)) (fun _ => start + (H : ℤ))
    (fun q => (Q q.val).finsetCells \ arrayRowBase movie scale (b q)) family.ports (start + (H : ℤ))
    (fun _ => rfl) family.widths family.separated
    (family.port_count.trans (Nat.mul_le_mul_right bound hActiveCard))
  have hPack : ∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) (C + (M : ℕ)) (rows * bound) true
      (Finset.univ.biUnion fun q : Active => (family.ports q).region),
      (∀ j t, t ≠ S.normal j → (C : ℤ) ≤ (S.box j).upper t - (S.box j).lower t ∧
        (S.box j).upper t - (S.box j).lower t < (C : ℤ) + (M : ℤ)) ∧
      Pairwise (fun j t => (projectedLatticeBox (S.box j) movie).SeparatedBy
        (projectedLatticeBox (S.box t) movie) G) := ⟨S, hWidths, hSep⟩
  rw [← hUnion] at hPack
  refine ⟨A, Z, ports, hAall, hZall, hReadAall, hReadZall, hStage, ?_, hPack⟩
  intro q
  by_cases hq : ∃ k, mode q = some k ∧ 0 < k
  · let qa : Active := ⟨q, hq⟩
    exact Or.inr ⟨k qa, hMode qa, hk qa, family.ports qa, by simp only [ports, dif_pos hq]; rfl⟩
  · exact Or.inl (by simp only [ports, dif_neg hq])

end ContinuousRectangleTilings.ProjectedArray
