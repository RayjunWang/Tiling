import Theorems.RectangleTilingsPuncturedBackground

/-! A bounded positive background using only retained enclosure cuts. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def backgroundPlanes {d : ℕ} {ι : Type*} (B : HalfOpenLatticeBox d) (T : Finset ι)
    (E : ι → HalfOpenLatticeBox d) (j : Fin d) : Finset ℤ :=
  insert (B.lower j) (insert (B.upper j) (T.biUnion (fun t => { (E t).lower j, (E t).upper j })))

private theorem backgroundPlanes_card_le {d : ℕ} {ι : Type*} (B : HalfOpenLatticeBox d)
    (T : Finset ι) (E : ι → HalfOpenLatticeBox d) (j : Fin d) :
    (backgroundPlanes B T E j).card ≤ 2 * T.card + 2 := by
  classical
  let pair (t : ι) : Finset ℤ := {(E t).lower j, (E t).upper j}
  have hpair (t : ι) : (pair t).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hU : (T.biUnion pair).card ≤ 2 * T.card := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert t S ht hS =>
      rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ht]
      have h := Finset.card_union_le (pair t) (S.biUnion pair)
      have ht' := hpair t
      omega
  change (insert (B.lower j) (insert (B.upper j) (T.biUnion pair))).card ≤ _
  exact (Finset.card_insert_le _ _).trans
    (((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans (by omega)))

def coalescedBackgroundBoxes {d : ℕ} {ι : Type*} (B : HalfOpenLatticeBox d) (T : Finset ι)
    (E : ι → HalfOpenLatticeBox d) : Finset (HalfOpenLatticeBox d) := by
  classical
  exact (HalfOpenLatticeBox.latticeGridBoxes (backgroundPlanes B T E)).filter
    (fun S => S.lower ∈ B.finsetCells \ (T.biUnion fun t => (E t).finsetCells))

theorem coalescedBackgroundBoxes_spec {d : ℕ} {ι : Type*} (B : HalfOpenLatticeBox d)
    (T : Finset ι) (E : ι → HalfOpenLatticeBox d) :
    let cells := coalescedBackgroundBoxes B T E
    cells.card ≤ ((2 * T.card + 2) * (2 * T.card + 2)) ^ d ∧
    (cells : Set (HalfOpenLatticeBox d)).PairwiseDisjoint HalfOpenLatticeBox.finsetCells ∧
    cells.biUnion HalfOpenLatticeBox.finsetCells =
      B.finsetCells \ (T.biUnion fun t => (E t).finsetCells) := by
  classical
  intro cells
  let levels := backgroundPlanes B T E
  let U := B.finsetCells \ (T.biUnion fun t => (E t).finsetCells)
  have hB (k : Fin d) : B.lower k ∈ levels k ∧ B.upper k ∈ levels k := by
    simp [levels, backgroundPlanes]
  have hE (t : ι) (ht : t ∈ T) (k : Fin d) : (E t).lower k ∈ levels k ∧ (E t).upper k ∈ levels k := by
    constructor <;> apply Finset.mem_insert_of_mem <;> apply Finset.mem_insert_of_mem
    · exact Finset.mem_biUnion.mpr ⟨t, ht, by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨t, ht, by simp⟩
  have hS {S : HalfOpenLatticeBox d} (hg : S.IsGridCell levels) {u v : Site d}
      (hu : u ∈ S.cells) (hv : v ∈ S.cells) : u ∈ U ↔ v ∈ U := by
    simp only [U, Finset.mem_sdiff, Finset.mem_biUnion, HalfOpenLatticeBox.mem_finsetCells_iff]
    have he : (∃ t ∈ T, u ∈ (E t).cells) ↔ ∃ t ∈ T, v ∈ (E t).cells :=
      ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, (hg.mem_box_iff (hE t ht) hu hv).mp h⟩,
        fun ⟨t, ht, h⟩ => ⟨t, ht, (hg.mem_box_iff (hE t ht) hu hv).mpr h⟩⟩
    exact (hg.mem_box_iff hB hu hv).and he.not
  have hmem (S : HalfOpenLatticeBox d) : S ∈ cells ↔ S.IsGridCell levels ∧ S.lower ∈ U := by
    exact Finset.mem_filter.trans (and_congr_left' HalfOpenLatticeBox.mem_latticeGridBoxes)
  refine ⟨?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans
      (HalfOpenLatticeBox.latticeGridBoxes_card_le levels _ (backgroundPlanes_card_le B T E))
  · intro L hL R hR hne
    apply Finset.disjoint_left.mpr
    intro u hu hv
    apply hne
    exact ((hmem L).mp hL).1.eq_of_common_site ((hmem R).mp hR).1
      ((L.mem_finsetCells_iff u).mp hu) ((R.mem_finsetCells_iff u).mp hv)
  · ext u
    constructor
    · intro hu
      obtain ⟨S, hs, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hg, hlo⟩ := (hmem S).mp hs
      have hbase : S.lower ∈ S.cells := fun k => ⟨le_rfl, (hg k).2.2.1⟩
      exact (hS hg hbase ((S.mem_finsetCells_iff u).mp hu)).mp hlo
    · intro hu
      have hb := (B.mem_finsetCells_iff u).mp (Finset.mem_sdiff.mp hu).1
      obtain ⟨S, hg, hs⟩ := HalfOpenLatticeBox.exists_gridCell_containing levels u
        (fun k => ⟨B.lower k, (hB k).1, (hb k).1⟩) (fun k => ⟨B.upper k, (hB k).2, (hb k).2⟩)
      have hbase : S.lower ∈ S.cells := fun k => ⟨le_rfl, (hg k).2.2.1⟩
      exact Finset.mem_biUnion.mpr ⟨S, (hmem S).mpr ⟨hg, (hS hg hs hbase).mp hu⟩,
        (S.mem_finsetCells_iff u).mpr hs⟩

theorem coalescedRegularBackground_width {d C : ℕ} {ι : Type*}
    (B : HalfOpenLatticeBox d) (hC : 0 < C) (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (T : Finset ι) (lo hi : ι → Fin d → ℕ)
    (hlo : ∀ t ∈ T, ∀ j, lo t j ≤ regularBoxWidth B j / C)
    (hhi : ∀ t ∈ T, ∀ j, hi t j ≤ regularBoxWidth B j / C) :
    ∀ S ∈ coalescedBackgroundBoxes B T (fun t => regularBoxEnclosure B C (lo t) (hi t)),
      ∀ j, (C : ℤ) ≤ S.upper j - S.lower j := by
  classical
  let E (t : ι) := regularBoxEnclosure B C (lo t) (hi t)
  let cut (j : Fin d) := regularIntervalCut (B.lower j) (regularBoxWidth B j) C
  have hlevels (j : Fin d) (q : ℤ) (hq : q ∈ backgroundPlanes B T E j) :
      ∃ k ≤ regularBoxWidth B j / C, cut j k = q := by
    change q ∈ insert (B.lower j) (insert (B.upper j)
      (T.biUnion fun t => {(E t).lower j, (E t).upper j})) at hq
    rcases Finset.mem_insert.mp hq with he | hq
    · subst q
      exact ⟨0, Nat.zero_le _, regularIntervalCut_start _ _ _ hC (regularBoxWidth_ge B C hB j)⟩
    rcases Finset.mem_insert.mp hq with he | hq
    · subst q
      refine ⟨regularBoxWidth B j / C, le_rfl, ?_⟩
      change regularIntervalCut (B.lower j) (regularBoxWidth B j) C (regularBoxWidth B j / C) = _
      rw [regularIntervalCut_end, regularBoxWidth_cast B C hB j]
      omega
    obtain ⟨t, ht, hq⟩ := Finset.mem_biUnion.mp hq
    rcases Finset.mem_insert.mp hq with he | he
    · exact ⟨lo t j, hlo t ht j, he.symm⟩
    · exact ⟨hi t j, hhi t ht j, (Finset.mem_singleton.mp he).symm⟩
  intro S hS j
  have hg : S.IsGridCell (backgroundPlanes B T E) :=
    HalfOpenLatticeBox.mem_latticeGridBoxes.mp (Finset.mem_filter.mp hS).1
  obtain ⟨u, hu, hu'⟩ := hlevels j (S.lower j) (hg j).1
  obtain ⟨v, hv, hv'⟩ := hlevels j (S.upper j) (hg j).2.1
  have hm := (regularIntervalCut_strictMonoOn (B.lower j) (regularBoxWidth B j) C hC).monotoneOn
  have ht : u < v := by
    by_contra! hn
    have hle := hm hv hu hn
    change cut j v ≤ cut j u at hle
    rw [hu', hv'] at hle
    exact ((hg j).2.2.1.not_ge) hle
  have hsucc := Nat.succ_le_of_lt ht
  have hl := hm (hsucc.trans hv) hv hsucc
  have hC' := (regularIntervalCut_width (B.lower j) (regularBoxWidth B j) C u hC (ht.trans_le hv)).1
  change cut j (u + 1) ≤ cut j v at hl
  change (C : ℤ) ≤ cut j (u + 1) - cut j u at hC'
  rw [hv'] at hl
  rw [hu'] at hC'
  omega

/-- Keep only those shell slabs that contain a site. Every retained side
is fat, and none of the original puncture is filled. -/
theorem exists_thickShellBoxes {d C : ℕ} (outer inner : HalfOpenLatticeBox d)
    (hnest : inner.IsNestedIn outer)
    (ho : ∀ j, (C : ℤ) ≤ outer.upper j - outer.lower j)
    (hi : ∀ j, (C : ℤ) ≤ inner.upper j - inner.lower j)
    (hl : ∀ j, inner.lower j - outer.lower j = 0 ∨ (C : ℤ) ≤ inner.lower j - outer.lower j)
    (hr : ∀ j, outer.upper j - inner.upper j = 0 ∨ (C : ℤ) ≤ outer.upper j - inner.upper j) :
    ∃ pieces : Finset (HalfOpenLatticeBox d),
      pieces.card ≤ 2 * d ∧
      (∀ B ∈ pieces, ∀ j, (C : ℤ) ≤ B.upper j - B.lower j) ∧
      (pieces : Set (HalfOpenLatticeBox d)).PairwiseDisjoint HalfOpenLatticeBox.finsetCells ∧
      pieces.biUnion HalfOpenLatticeBox.finsetCells = outer.finsetCells \ inner.finsetCells := by
  classical
  let shell (p : Fin d × Bool) := shellSlab outer inner p.1 p.2
  let tags := (Finset.univ : Finset (Fin d × Bool)).filter fun p => (shell p).finsetCells.Nonempty
  let pieces := tags.image shell
  refine ⟨pieces, ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp [Nat.mul_comm]))
  · intro B hB j
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hB
    rcases eq_or_ne j p.1 with h | h
    · subst j
      obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hp).2
      have hut := ((shell p).mem_finsetCells_iff u).mp hu p.1
      have hpos : 0 < (shell p).upper p.1 - (shell p).lower p.1 := by omega
      have hn := shellSlab_normal_width outer inner p.1 p.2
      change (C : ℤ) ≤ (shellSlab outer inner p.1 p.2).upper p.1 -
        (shellSlab outer inner p.1 p.2).lower p.1
      rw [hn]
      have hg : 0 < (if p.2 then outer.upper p.1 - inner.upper p.1 else
          inner.lower p.1 - outer.lower p.1) := hn ▸ hpos
      split
      · rename_i htrue
        rw [if_pos htrue] at hg
        exact (hr p.1).resolve_left (ne_of_gt hg)
      · rename_i hfalse
        rw [if_neg hfalse] at hg
        exact (hl p.1).resolve_left (ne_of_gt hg)
    · unfold shell
      rw [shellSlab_transverse_width outer inner h]
      split
      · exact hi j
      · exact ho j
  · intro B hB D hD hBD
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hD
    exact shellSlabs_pairwiseDisjoint hnest (Set.mem_univ p) (Set.mem_univ q)
      (fun h => hBD (congrArg shell h))
  · rw [← shellSlabs_finsetCells hnest]
    ext u
    constructor
    · intro hu
      obtain ⟨S, hS, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩
    · intro hu
      obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨shell p,
        Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hu⟩⟩, rfl⟩, hu⟩

/-- A bounded thick rectangular cover of a punctured background using
the actual regular enclosures. The count is independent of all side lengths. -/
theorem exists_coalescedPunctureCover_of_enclosures {d C : ℕ} {ι : Type*}
    (B : HalfOpenLatticeBox d) (hC : 0 < C) (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (T : Finset ι) (H : ι → HalfOpenLatticeBox d) (lo hi : ι → Fin d → ℕ)
    (hlo : ∀ t ∈ T, ∀ j, lo t j ≤ regularBoxWidth B j / C)
    (hhi : ∀ t ∈ T, ∀ j, hi t j ≤ regularBoxWidth B j / C)
    (hfat : ∀ t ∈ T, ∀ j, (C : ℤ) ≤ (H t).upper j - (H t).lower j) :
    let E (t : ι) := regularBoxEnclosure B C (lo t) (hi t)
    (∀ t ∈ T, (H t).IsNestedIn (E t)) →
    (T : Set ι).PairwiseDisjoint (fun t => (E t).finsetCells) →
    (∀ t ∈ T, ∀ j, (H t).lower j - (E t).lower j = 0 ∨
      (C : ℤ) ≤ (H t).lower j - (E t).lower j) →
    (∀ t ∈ T, ∀ j, (E t).upper j - (H t).upper j = 0 ∨
      (C : ℤ) ≤ (E t).upper j - (H t).upper j) →
    ∃ pieces : Finset (HalfOpenLatticeBox d),
      pieces.card ≤ ((2 * T.card + 2) * (2 * T.card + 2)) ^ d + 2 * d * T.card ∧
      (∀ S ∈ pieces, ∀ j, (C : ℤ) ≤ S.upper j - S.lower j) ∧
      (pieces : Set (HalfOpenLatticeBox d)).PairwiseDisjoint HalfOpenLatticeBox.finsetCells ∧
      pieces.biUnion HalfOpenLatticeBox.finsetCells = B.finsetCells \ (T.biUnion fun t => (H t).finsetCells) := by
  classical
  intro E hn hsep hl hr
  let BG := coalescedBackgroundBoxes B T E
  obtain ⟨hBGn, hBGd, hBGc⟩ := coalescedBackgroundBoxes_spec B T E
  have hG := coalescedRegularBackground_width B hC hB T lo hi hlo hhi
  have hS (t : ↥T) := exists_thickShellBoxes (E t) (H t) (hn t t.property)
    (fun j => by
      have hk := hn t t.property j
      have hf := hfat t t.property j
      omega)
    (hfat t t.property) (hl t t.property) (hr t t.property)
  choose shell hsCount hsFat hsDis hsCover using hS
  let walls := T.attach.biUnion shell
  let pieces := BG ∪ walls
  have hb (S : HalfOpenLatticeBox d) (hS : S ∈ BG) :
      S.finsetCells ⊆ B.finsetCells \ (T.biUnion fun t => (E t).finsetCells) := by
    intro u hu
    rw [← hBGc]
    exact Finset.mem_biUnion.mpr ⟨S, hS, hu⟩
  have hw (t : ↥T) (S : HalfOpenLatticeBox d) (hS : S ∈ shell t) :
      S.finsetCells ⊆ (E t).finsetCells \ (H t).finsetCells := by
    intro u hu
    rw [← hsCover t]
    exact Finset.mem_biUnion.mpr ⟨S, hS, hu⟩
  have hEnclose (t : ι) (ht : t ∈ T) : (E t).finsetCells ⊆ B.finsetCells :=
    regularBoxEnclosure_subset B C hC hB (lo t) (hi t) (hlo t ht) (hhi t ht)
  have hInside (t : ι) (ht : t ∈ T) : (H t).finsetCells ⊆ (E t).finsetCells := by
    intro x hx
    apply ((E t).mem_finsetCells_iff x).mpr
    intro j
    have h := ((H t).mem_finsetCells_iff x).mp hx j
    exact ⟨(hn t ht j).1.trans h.1, h.2.trans_le (hn t ht j).2.2⟩
  refine ⟨pieces, ?_, ?_, ?_, ?_⟩
  · have hwall : walls.card ≤ 2 * d * T.card := by
      refine Finset.card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _t ∈ T.attach, 2 * d := Finset.sum_le_sum fun t _ => hsCount t
        _ = _ := by simp [Nat.mul_comm]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hBGn hwall)
  · intro S hS
    rcases Finset.mem_union.mp hS with hg | hw'
    · exact hG S hg
    · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hw'
      exact hsFat t S ht
  · have hbetween (S D : HalfOpenLatticeBox d) (hS : S ∈ BG) (hD : D ∈ walls) :
        Disjoint S.finsetCells D.finsetCells := by
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hD
      apply Finset.disjoint_left.mpr
      intro u hu hv
      exact (Finset.mem_sdiff.mp (hb S hS hu)).2
        (Finset.mem_biUnion.mpr ⟨t, t.property, (Finset.mem_sdiff.mp (hw t D ht hv)).1⟩)
    intro S hS D hD hne
    rcases Finset.mem_union.mp hS with hS | hS <;> rcases Finset.mem_union.mp hD with hD | hD
    · exact hBGd hS hD hne
    · exact hbetween S D hS hD
    · exact (hbetween D S hD hS).symm
    · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hS
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hD
      rcases eq_or_ne t u with rfl | htu
      · exact hsDis t ht hu hne
      · exact (hsep t.property u.property (fun h => htu (Subtype.ext h))).mono
          ((hw t S ht).trans Finset.sdiff_subset) ((hw u D hu).trans Finset.sdiff_subset)
  · ext x
    constructor
    · intro hx
      obtain ⟨S, hS, hx⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_union.mp hS with hS | hS
      · obtain ⟨hB', ho⟩ := Finset.mem_sdiff.mp (hb S hS hx)
        refine Finset.mem_sdiff.mpr ⟨hB', ?_⟩
        intro h
        obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp h
        exact ho (Finset.mem_biUnion.mpr ⟨t, ht, hInside t ht hx⟩)
      · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hS
        obtain ⟨hE, hh⟩ := Finset.mem_sdiff.mp (hw t S ht hx)
        refine Finset.mem_sdiff.mpr ⟨hEnclose t t.property hE, ?_⟩
        intro h
        obtain ⟨s, hs, hx⟩ := Finset.mem_biUnion.mp h
        rcases eq_or_ne (t : ι) s with rfl | hne
        · exact hh hx
        · exact Finset.disjoint_left.mp (hsep t.property hs hne) hE (hInside s hs hx)
    · intro hx
      obtain ⟨hB', hh⟩ := Finset.mem_sdiff.mp hx
      by_cases he : x ∈ T.biUnion (fun t => (E t).finsetCells)
      · obtain ⟨t, ht, he⟩ := Finset.mem_biUnion.mp he
        let v : ↥T := ⟨t, ht⟩
        have hWall : x ∈ (shell v).biUnion HalfOpenLatticeBox.finsetCells := by
          rw [hsCover v]
          exact Finset.mem_sdiff.mpr ⟨he, fun h => hh (Finset.mem_biUnion.mpr ⟨t, ht, h⟩)⟩
        obtain ⟨S, hs, hx⟩ := Finset.mem_biUnion.mp hWall
        exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨v, Finset.mem_attach _ _, hs⟩), hx⟩
      · have hBG : x ∈ BG.biUnion HalfOpenLatticeBox.finsetCells := by
          rw [hBGc]
          exact Finset.mem_sdiff.mpr ⟨hB', he⟩
        obtain ⟨S, hs, hx⟩ := Finset.mem_biUnion.mp hBG
        exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_union_left _ hs, hx⟩

end ContinuousRectangleTilings
