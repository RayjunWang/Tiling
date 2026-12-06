import Theorems.RectangleTilingsMovieCutGrid
import Theorems.RectangleTilingsChronologicalArrayMovie
import Mathlib.Data.Finset.Sort

/-!
# Literal chronological cells of the actual movie cut grid

Increasing actual cut levels give a bounded finite chronology. Every
reserved event or collector interval is retained whole, and every cell
has its literal periodic height and adjacent physical endpoints.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

structure LiteralMovieChronology (start finish : ℤ) (M : ℕ+) where
  count : ℕ
  cut : ℕ → ℤ
  origin : cut 0 = start
  final : cut count = finish
  increasing : ∀ k < count, cut k < cut (k + 1)
  phase : ∀ k ≤ count, cut k ≡ start [ZMOD (M : ℤ)]

namespace LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)

def cell (k : ℕ) : EventInterval :=
  if hk : k < C.count then ⟨C.cut k, C.cut (k + 1), (C.increasing k hk).le⟩ else EventInterval.point finish

theorem cell_lower {k : ℕ} (hk : k < C.count) : (C.cell k).lower = C.cut k := by simp only [cell, dif_pos hk]

theorem cell_upper {k : ℕ} (hk : k < C.count) : (C.cell k).upper = C.cut (k + 1) := by simp only [cell, dif_pos hk]

theorem cell_positive {k : ℕ} (hk : k < C.count) : (C.cell k).lower < (C.cell k).upper := by
  rw [C.cell_lower hk, C.cell_upper hk]
  exact C.increasing k hk

theorem cell_width_dvd {k : ℕ} (hk : k < C.count) : (M : ℕ) ∣ (C.cell k).width := by
  apply Int.natCast_dvd_natCast.mp
  rw [EventInterval.width_cast, C.cell_lower hk, C.cell_upper hk]
  exact Int.modEq_iff_dvd.mp ((C.phase k (Nat.le_of_lt hk)).trans (C.phase (k + 1) (by omega)).symm)

theorem cell_next {k : ℕ} (hk : k + 1 < C.count) : (C.cell k).upper = (C.cell (k + 1)).lower := by
  rw [C.cell_upper (by omega), C.cell_lower hk]

theorem cut_eq_origin_add_widths {k : ℕ} (hk : k ≤ C.count) :
    C.cut k = start + (((Finset.range k).sum (fun j => (C.cell j).width) : ℕ) : ℤ) := by
  induction k with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero] using C.origin
  | succ k ih =>
    have hprev := ih (by omega)
    have hwidth := (C.cell k).width_cast
    rw [C.cell_lower (by omega), C.cell_upper (by omega)] at hwidth
    rw [Finset.sum_range_succ, Nat.cast_add]
    omega

theorem total_width : (((Finset.range C.count).sum (fun j => (C.cell j).width) : ℕ) : ℤ) = finish - start := by
  have h := C.cut_eq_origin_add_widths le_rfl
  rw [C.final] at h
  omega

theorem cut_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ C.count) : C.cut i ≤ C.cut j := by
  induction j generalizing i with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases hi : i ≤ j
    · exact (ih hi (by omega)).trans (C.increasing j (by omega)).le
    · have he : i = j + 1 := by omega
      subst i
      exact le_rfl

theorem cell_bounds {k : ℕ} (hk : k < C.count) :
    start ≤ (C.cell k).lower ∧ (C.cell k).upper ≤ finish := by
  rw [C.cell_lower hk, C.cell_upper hk]
  exact ⟨C.origin.symm.le.trans (C.cut_mono (Nat.zero_le _) (by omega)),
    (C.cut_mono (by omega) le_rfl).trans C.final.le⟩

theorem exists_cell {z : ℤ} (hz : start ≤ z) (hz' : z < finish) :
    ∃ k < C.count, (C.cell k).lower ≤ z ∧ z < (C.cell k).upper := by
  have h : ∀ n ≤ C.count, z < C.cut n → ∃ k < n, C.cut k ≤ z ∧ z < C.cut (k + 1) := by
    intro n
    induction n with
    | zero => intro _ hn; rw [C.origin] at hn; omega
    | succ n ih =>
      intro hn hnz
      by_cases hprev : z < C.cut n
      · obtain ⟨k, hk, hl, hu⟩ := ih (by omega) hprev
        exact ⟨k, by omega, hl, hu⟩
      · exact ⟨n, by omega, by omega, hnz⟩
  obtain ⟨k, hk, hl, hu⟩ := h C.count le_rfl (by simpa only [C.final] using hz')
  exact ⟨k, hk, by simpa only [C.cell_lower hk, C.cell_upper hk] using And.intro hl hu⟩

/-- Literal cell slabs cover the whole middle, including a zero-length
middle with no cells. -/
theorem slab_biUnion (movie : Fin 4) (base : Finset (Site 3)) :
    (Finset.range C.count).biUnion (fun k => extrudedRegion movie (C.cell k).lower (C.cell k).width base) =
      extrudedRegion movie start ((Finset.range C.count).sum (fun k => (C.cell k).width)) base := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_extrudedRegion]
  constructor
  · rintro ⟨k, hk, hl, hu, hb⟩
    have hw := (C.cell k).width_cast
    have hB := C.cell_bounds hk
    have ht := C.total_width
    exact ⟨by omega, by omega, hb⟩
  · rintro ⟨hl, hu, hb⟩
    have ht := C.total_width
    obtain ⟨k, hk, hkl, hku⟩ := C.exists_cell hl (by omega)
    refine ⟨k, hk, hkl, ?_, hb⟩
    have hw := (C.cell k).width_cast
    omega

/-- Clipping each physical reserve to each stage gives precisely its
original restriction to the whole middle slab. -/
theorem physicalReserve_biUnion (movie : Fin 4) (base : Finset (Site 3))
    (physical : Finset (Site 4)) :
    (Finset.range C.count).biUnion (fun k => physical ∩
      extrudedRegion movie (C.cell k).lower (C.cell k).width base) =
      physical ∩ extrudedRegion movie start ((Finset.range C.count).sum (fun k => (C.cell k).width)) base := by
  rw [← C.slab_biUnion movie base]
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_inter]
  aesop

end LiteralMovieChronology

theorem exists_literalMovieChronology_of_cuts (cuts : Finset ℤ) (start finish : ℤ) (M : ℕ+)
    (hStart : start ∈ cuts) (hFinish : finish ∈ cuts)
    (hBounds : ∀ z ∈ cuts, start ≤ z ∧ z ≤ finish)
    (hPhase : ∀ z ∈ cuts, z ≡ start [ZMOD (M : ℤ)]) :
    ∃ C : LiteralMovieChronology start finish M,
      C.count + 1 = cuts.card ∧
      (∀ k < C.count, (C.cell k).isCutCell cuts) ∧
      ∀ A : EventInterval, A.isCutCell cuts → ∃ k < C.count, C.cell k = A := by
  have hCard : 0 < cuts.card := Finset.card_pos.mpr ⟨start, hStart⟩
  let E := cuts.orderEmbOfFin (rfl : cuts.card = cuts.card)
  let cut := fun k : ℕ => if hk : k < cuts.card then E ⟨k, hk⟩ else finish
  have hCut (k : ℕ) (hk : k < cuts.card) : cut k = E ⟨k, hk⟩ := dif_pos hk
  have hFirst : E ⟨0, hCard⟩ = start := by
    rw [Finset.orderEmbOfFin_zero rfl hCard]
    exact (Finset.min'_eq_iff cuts _ start).mpr ⟨hStart, fun z hz => (hBounds z hz).1⟩
  have hLast : E ⟨cuts.card - 1, by omega⟩ = finish := by
    rw [Finset.orderEmbOfFin_last rfl hCard]
    exact (Finset.max'_eq_iff cuts _ finish).mpr ⟨hFinish, fun z hz => (hBounds z hz).2⟩
  let C : LiteralMovieChronology start finish M := {
    count := cuts.card - 1
    cut := cut
    origin := (hCut 0 hCard).trans hFirst
    final := (hCut _ (by omega)).trans hLast
    increasing := by
      intro k hk
      rw [hCut k (by omega), hCut (k + 1) (by omega)]
      exact E.strictMono (by change k < k + 1; omega)
    phase := by
      intro k hk
      rw [hCut k (by omega)]
      exact hPhase _ (Finset.orderEmbOfFin_mem cuts rfl _) }
  have hRead (z : ℤ) (hz : z ∈ cuts) : ∃ i : Fin cuts.card, E i = z := by
    let i := (cuts.orderIsoOfFin rfl).symm ⟨z, hz⟩
    exact ⟨i, congrArg Subtype.val ((cuts.orderIsoOfFin rfl).apply_symm_apply ⟨z, hz⟩)⟩
  have hCellLo (k : ℕ) (hk : k < C.count) : (C.cell k).lower = E ⟨k, by dsimp only [C] at hk; omega⟩ :=
    (C.cell_lower hk).trans (hCut _ (by dsimp only [C] at hk; omega))
  have hCellHi (k : ℕ) (hk : k < C.count) : (C.cell k).upper = E ⟨k + 1, by dsimp only [C] at hk; omega⟩ :=
    (C.cell_upper hk).trans (hCut _ (by dsimp only [C] at hk; omega))
  refine ⟨C, by dsimp only [C]; omega, ?_, ?_⟩
  · intro k hk
    refine ⟨?_, ?_, C.cell_positive hk, ?_⟩
    · rw [hCellLo k hk]
      exact Finset.orderEmbOfFin_mem cuts rfl _
    · rw [hCellHi k hk]
      exact Finset.orderEmbOfFin_mem cuts rfl _
    · intro z hz hInside
      obtain ⟨i, hi⟩ := hRead z hz
      rw [hCellLo k hk, hCellHi k hk, ← hi] at hInside
      have hlo := E.lt_iff_lt.mp hInside.1
      have hhi := E.lt_iff_lt.mp hInside.2
      change k < i.val at hlo
      change i.val < k + 1 at hhi
      omega
  · intro A hA
    obtain ⟨i, hi⟩ := hRead A.lower hA.1
    obtain ⟨j, hj⟩ := hRead A.upper hA.2.1
    have hij : i < j := E.lt_iff_lt.mp (by rw [hi, hj]; exact hA.2.2.1)
    have hNext : j.val = i.val + 1 := by
      by_contra hn
      have hMid : i.val + 1 < cuts.card := by have h := j.isLt; change i.val < j.val at hij; omega
      have hz : E ⟨i.val + 1, hMid⟩ ∈ cuts := Finset.orderEmbOfFin_mem cuts rfl _
      apply hA.2.2.2 _ hz
      constructor
      · rw [← hi]
        exact E.strictMono (by change i.val < i.val + 1; omega)
      · rw [← hj]
        exact E.strictMono (by change i.val + 1 < j.val; change i.val < j.val at hij; omega)
    have hk : i.val < C.count := by dsimp only [C]; have h := j.isLt; omega
    refine ⟨i.val, hk, ?_⟩
    apply EventInterval.ext
    · exact (hCellLo _ hk).trans hi
    · rw [hCellHi _ hk]
      have he : (⟨i.val + 1, by dsimp only [C] at hk; omega⟩ : Fin cuts.card) = j := Fin.ext hNext.symm
      rw [he]
      exact hj

/-- The chronology of the actual event bands and the reserved free
collector has a uniform finite length; no reserved band is subdivided. -/
theorem exists_literalMovieChronology_of_nonoverlapping_bands {ι : Type*} (I : Finset ι)
    (band : ι → EventInterval) (start finish : ℤ) (M : ℕ+)
    (hOrder : start ≤ finish) (hFinish : finish ≡ start [ZMOD (M : ℤ)])
    (hBand : ∀ p ∈ I, start ≤ (band p).lower ∧ (band p).lower < (band p).upper ∧ (band p).upper ≤ finish)
    (hPhase : ∀ p ∈ I, (band p).lower ≡ start [ZMOD (M : ℤ)] ∧ (band p).upper ≡ start [ZMOD (M : ℤ)])
    (hApart : (I : Set ι).Pairwise fun p q =>
      (band p).upper ≤ (band q).lower ∨ (band q).upper ≤ (band p).lower) :
    ∃ C : LiteralMovieChronology start finish M,
      C.count ≤ 2 * I.card + 1 ∧ ∀ p ∈ I, ∃ k < C.count, C.cell k = band p := by
  let cuts := insert start (insert finish (I.image (fun p => (band p).lower) ∪ I.image (fun p => (band p).upper)))
  have hStart : start ∈ cuts := Finset.mem_insert_self _ _
  have hFinishMem : finish ∈ cuts := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hRead (z : ℤ) (hz : z ∈ cuts) :
      z = start ∨ z = finish ∨ ∃ p ∈ I, z = (band p).lower ∨ z = (band p).upper := by
    rcases Finset.mem_insert.mp hz with h | h
    · exact Or.inl h
    rcases Finset.mem_insert.mp h with h | h
    · exact Or.inr (Or.inl h)
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
      exact Or.inr (Or.inr ⟨p, hp, Or.inl he.symm⟩)
    · obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
      exact Or.inr (Or.inr ⟨p, hp, Or.inr he.symm⟩)
  have hBounds (z : ℤ) (hz : z ∈ cuts) : start ≤ z ∧ z ≤ finish := by
    rcases hRead z hz with rfl | rfl | ⟨p, hp, (rfl | rfl)⟩
    · exact ⟨le_rfl, hOrder⟩
    · exact ⟨hOrder, le_rfl⟩
    · exact ⟨(hBand p hp).1, (hBand p hp).2.1.le.trans (hBand p hp).2.2⟩
    · exact ⟨(hBand p hp).1.trans (hBand p hp).2.1.le, (hBand p hp).2.2⟩
  have hCutPhase (z : ℤ) (hz : z ∈ cuts) : z ≡ start [ZMOD (M : ℤ)] := by
    rcases hRead z hz with rfl | rfl | ⟨p, hp, (rfl | rfl)⟩
    · rfl
    · exact hFinish
    · exact (hPhase p hp).1
    · exact (hPhase p hp).2
  obtain ⟨C, hCount, _, hReadCell⟩ := exists_literalMovieChronology_of_cuts cuts start finish M
    hStart hFinishMem hBounds hCutPhase
  have hN : cuts.card ≤ 2 * I.card + 2 := by
    let U := I.image (fun p => (band p).lower) ∪ I.image (fun p => (band p).upper)
    have ha : cuts.card ≤ (insert finish U).card + 1 := Finset.card_insert_le _ _
    have hb := Finset.card_insert_le finish U
    have hc : U.card ≤ I.card + I.card := (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    omega
  refine ⟨C, by omega, fun p hp => hReadCell (band p) ?_⟩
  refine ⟨?_, ?_, (hBand p hp).2.1, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
  · intro z hz hZ
    obtain ⟨hBL, hPos, hBU⟩ := hBand p hp
    rcases hRead z hz with rfl | rfl | ⟨q, hq, hQ⟩
    · omega
    · omega
    · by_cases he : p = q
      · subst q
        rcases hQ with h | h <;> omega
      · have hSep := hApart hp hq he
        have hOrd := (band q).ordered
        rcases hSep with h | h <;> rcases hQ with hh | hh <;> omega

theorem exists_literalMovieChronology_of_bands {ι : Type*} (I : Finset ι)
    (band : ι → EventInterval) (start finish : ℤ) (M : ℕ+)
    (hOrder : start ≤ finish) (hFinish : finish ≡ start [ZMOD (M : ℤ)])
    (hBand : ∀ p ∈ I, start ≤ (band p).lower ∧ (band p).lower < (band p).upper ∧ (band p).upper ≤ finish)
    (hPhase : ∀ p ∈ I, (band p).lower ≡ start [ZMOD (M : ℤ)] ∧ (band p).upper ≡ start [ZMOD (M : ℤ)])
    (hApart : (I : Set ι).Pairwise fun p q => (band p).Separated (band q)) :
    ∃ C : LiteralMovieChronology start finish M,
      C.count ≤ 2 * I.card + 1 ∧ ∀ p ∈ I, ∃ k < C.count, C.cell k = band p := by
  apply exists_literalMovieChronology_of_nonoverlapping_bands I band start finish M hOrder hFinish hBand hPhase
  intro p hp q hq hne
  rcases hApart hp hq hne with h | h
  · exact Or.inl h.le
  · exact Or.inr h.le

end ContinuousRectangleTilings
