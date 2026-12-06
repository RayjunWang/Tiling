import Theorems.RectangleTilingsSplitLongRunExport
import Theorems.RectangleTilingsStageJoins

/-! Assemble both positive halves while preserving the single original
physical region and the actual transverse separation of their exports. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings.LongRunExportAt

theorem join_splitExports {P : Finset (Box 4)} {normal : Fin 4} {B physical : HalfOpenLatticeBox 3}
    {exit : Fin 3} {start : ℤ} {left right a K : ℕ}
    (L : LongRunExportAt P normal B physical exit start left a K)
    (R : LongRunExportAt P normal B physical exit (start + (left : ℤ)) right a K)
    (M : ℕ) (hLP : M ∣ left) (hRP : M ∣ right) (hLeft : 0 < left) (hRight : 0 < right) :
    let idx := Fin L.count ⊕ Fin R.count
    let ports := Sum.elim L.port R.port
    let old := extrudedRegion normal start (left + right) physical.finsetCells
    let full := extrudedRegion normal start (left + right) B.finsetCells
    let reserved := (Finset.univ : Finset idx).biUnion fun p => (ports p).finsetCells
    (Fintype.card idx ≤ 2 * K) ∧
    (∀ p : idx, start ≤ (ports p).lower normal ∧ (ports p).lower normal < (ports p).upper normal ∧
      (ports p).upper normal ≤ start + ((left + right : ℕ) : ℤ) ∧
      (M : ℤ) ∣ (ports p).upper normal - (ports p).lower normal) ∧
    (∀ p : idx, (ports p).upper (normal.succAbove exit) = B.upper exit ∧
      ∀ j ≠ normal, (a : ℤ) ≤ (ports p).upper j - (ports p).lower j) ∧
    Pairwise (fun p q : idx => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
    Disjoint old reserved ∧ old ∪ reserved ⊆ full ∧
    FiniteRegionTiling P (full \ (old ∪ reserved)) := by
  classical
  intro idx ports old full reserved
  let lo := extrudedRegion normal start left physical.finsetCells
  let ro := extrudedRegion normal (start + (left : ℤ)) right physical.finsetCells
  let lf := extrudedRegion normal start left B.finsetCells
  let rf := extrudedRegion normal (start + (left : ℤ)) right B.finsetCells
  let lp := (Finset.univ : Finset (Fin L.count)).biUnion fun p => (L.port p).finsetCells
  let rp := (Finset.univ : Finset (Fin R.count)).biUnion fun p => (R.port p).finsetCells
  have hOld : lo ∪ ro = old := (extrudedRegion_append normal physical.finsetCells start left right).2
  obtain ⟨hApart, hFull⟩ := extrudedRegion_append normal B.finsetCells start left right
  change Disjoint lf rf at hApart
  change lf ∪ rf = full at hFull
  have hPorts : lp ∪ rp = reserved := by
    ext u
    change (u ∈ lp ∪ rp) ↔ u ∈ (Finset.univ : Finset idx).biUnion (fun p => (ports p).finsetCells)
    simp only [lp, rp, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
      · exact ⟨Sum.inl p, hp⟩
      · exact ⟨Sum.inr p, hp⟩
    · rintro ⟨p, hp⟩
      cases p with
      | inl p => exact Or.inl ⟨p, hp⟩
      | inr p => exact Or.inr ⟨p, hp⟩
  have hL : lo ∪ lp ⊆ lf := L.contained
  have hR : ro ∪ rp ⊆ rf := R.contained
  have hLO : lo ⊆ lf := Finset.subset_union_left.trans hL
  have hLP' : lp ⊆ lf := Finset.subset_union_right.trans hL
  have hRO : ro ⊆ rf := Finset.subset_union_left.trans hR
  have hRP' : rp ⊆ rf := Finset.subset_union_right.trans hR
  have hPortL (p : Fin L.count) : (L.port p).finsetCells ⊆ lf := fun _ hu =>
    hLP' (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩)
  have hPortR (p : Fin R.count) : (R.port p).finsetCells ⊆ rf := fun _ hu =>
    hRP' (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hl := L.count_le
    have hr := R.count_le
    simp only [idx, Fintype.card_sum, Fintype.card_fin]
    omega
  · intro p
    cases p with
    | inl p =>
        change start ≤ (L.port p).lower normal ∧ (L.port p).lower normal < (L.port p).upper normal ∧
          (L.port p).upper normal ≤ start + ((left + right : ℕ) : ℤ) ∧
          (M : ℤ) ∣ (L.port p).upper normal - (L.port p).lower normal
        rw [(L.geometry p).1, (L.geometry p).2.1, add_sub_cancel_left]
        exact ⟨le_rfl, by omega, by push_cast; omega,
          Int.natCast_dvd_natCast.mpr hLP⟩
    | inr p =>
        change start ≤ (R.port p).lower normal ∧ (R.port p).lower normal < (R.port p).upper normal ∧
          (R.port p).upper normal ≤ start + ((left + right : ℕ) : ℤ) ∧
          (M : ℤ) ∣ (R.port p).upper normal - (R.port p).lower normal
        rw [(R.geometry p).1, (R.geometry p).2.1, add_sub_cancel_left]
        exact ⟨by omega, by omega, by push_cast; omega,
          Int.natCast_dvd_natCast.mpr hRP⟩
  · intro p
    cases p with
    | inl p => exact (L.geometry p).2.2
    | inr p => exact (R.geometry p).2.2
  · intro p q hne
    cases p with
    | inl p =>
        cases q with
        | inl q => exact L.apart (fun h => hne (congrArg Sum.inl h))
        | inr q => exact hApart.mono (hPortL p) (hPortR q)
    | inr p =>
        cases q with
        | inl q => exact hApart.symm.mono (hPortR p) (hPortL q)
        | inr q => exact R.apart (fun h => hne (congrArg Sum.inr h))
  · rw [← hOld, ← hPorts, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨L.disjoint, hApart.mono hLO hRP'⟩, ⟨hApart.symm.mono hRO hLP', R.disjoint⟩⟩
  · rw [← hOld, ← hPorts, ← hFull, show (lo ∪ ro) ∪ (lp ∪ rp) = (lo ∪ lp) ∪ (ro ∪ rp) by ac_rfl]
    exact Finset.union_subset_union hL hR
  · rw [← hOld, ← hPorts, ← hFull]
    have hLit : (lf ∪ rf) \ ((lo ∪ ro) ∪ (lp ∪ rp)) = (lf \ (lo ∪ lp)) ∪ (rf \ (ro ∪ rp)) := by
      ext u
      have ha : ¬(u ∈ lf ∧ u ∈ rf) := fun h => Finset.disjoint_left.mp hApart h.1 h.2
      have hb : u ∈ lo → u ∈ lf := fun hu => hLO hu
      have hc : u ∈ ro → u ∈ rf := fun hu => hRO hu
      have hd : u ∈ lp → u ∈ lf := fun hu => hLP' hu
      have he : u ∈ rp → u ∈ rf := fun hu => hRP' hu
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨h | h, hfree⟩
        · exact Or.inl ⟨h, fun h' => hfree (by
            rcases h' with h' | h'
            · exact Or.inl (Or.inl h')
            · exact Or.inr (Or.inl h'))⟩
        · exact Or.inr ⟨h, fun h' => hfree (by
            rcases h' with h' | h'
            · exact Or.inl (Or.inr h')
            · exact Or.inr (Or.inr h'))⟩
      · rintro (⟨h, hfree⟩ | ⟨h, hfree⟩)
        · refine ⟨Or.inl h, ?_⟩
          rintro ((h' | h') | (h' | h'))
          · exact hfree (Or.inl h')
          · exact ha ⟨h, hc h'⟩
          · exact hfree (Or.inr h')
          · exact ha ⟨h, he h'⟩
        · refine ⟨Or.inr h, ?_⟩
          rintro ((h' | h') | (h' | h'))
          · exact ha ⟨hb h', h⟩
          · exact hfree (Or.inl h')
          · exact ha ⟨hd h', h⟩
          · exact hfree (Or.inr h')
    rw [hLit]
    exact (FiniteRegionTiling.union L.positive R.positive
      (hApart.mono Finset.sdiff_subset Finset.sdiff_subset))

end ContinuousRectangleTilings.LongRunExportAt