import Theorems.RectangleTilingsClippedTerminalFatness

/-! Fat local contacts retain whole clipped source cells. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapePartition

open TerminalEscapes SparseDetours

theorem tailPrism_fat_contact (a : ℕ) (A B : HalfOpenLatticeBox 2)
    (start : ℤ) (height : ℕ) (hHeight : a ≤ height) (axis : Fin 2)
    (hFace : A.upper axis = B.lower axis ∨ B.upper axis = A.lower axis)
    (hWidth : ∀ j ≠ axis, (a : ℤ) ≤ min (A.upper j) (B.upper j) - max (A.lower j) (B.lower j)) :
    FatRectangularFaceAdjacent a (tailPrismBox start height A) (tailPrismBox start height B) := by
  refine ⟨axis.succ, hFace, ?_⟩
  intro j hj
  refine Fin.cases ?_ (fun k hk => ?_) j hj
  · intro _
    change (a : ℤ) ≤ min (start + (height : ℤ)) (start + height) - max start start
    simpa only [min_self, max_self, add_sub_cancel_left] using Int.ofNat_le.mpr hHeight
  · exact hWidth k (fun he => hk (congrArg Fin.succ he))

theorem verticalPart_core_contact (a : ℕ) (left right lower coreLower coreUpper upper start : ℤ)
    (height : ℕ) (hHeight : a ≤ height) (hWidth : (a : ℤ) ≤ right - left) (k : Fin 3)
    (hk : k ≠ 0) :
    FatRectangularFaceAdjacent a
      (tailPrismBox start height (verticalPart left right lower coreLower coreUpper upper k))
      (tailPrismBox start height (verticalPart left right lower coreLower coreUpper upper 0)) := by
  apply tailPrism_fat_contact a _ _ start height hHeight 1
  · fin_cases k
    · exact (hk rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro j hj
    fin_cases j
    · fin_cases k <;>
        change (a : ℤ) ≤ min right right - max left left <;>
        simpa only [min_self, max_self] using hWidth
    · exact (hj rfl).elim

/-- If both possible extensions have fat positive lengths, a mesh-wide
band never cuts partially across the retained core. -/
theorem band_position_of_fat_extensions (a : ℕ) (lower upper y : ℤ)
    (hCore : (a : ℤ) ≤ upper - lower)
    (hLower : y < lower → (a : ℤ) ≤ lower - y)
    (hUpper : upper < y + (a : ℤ) → (a : ℤ) ≤ y + a - upper) :
    y + (a : ℤ) ≤ lower ∨ (lower ≤ y ∧ y + (a : ℤ) ≤ upper) ∨ upper ≤ y := by
  by_cases hl : y + (a : ℤ) ≤ lower
  · exact Or.inl hl
  by_cases hu : upper ≤ y
  · exact Or.inr (Or.inr hu)
  exact Or.inr (Or.inl ⟨by
    by_contra! h
    have hh := hLower h
    omega, by
    by_contra! h
    have hh := hUpper h
    omega⟩)

theorem band_inside_verticalPart (a : ℕ) (left right lower upper y : ℤ)
    (hPosition : y + (a : ℤ) ≤ lower ∨ (lower ≤ y ∧ y + (a : ℤ) ≤ upper) ∨ upper ≤ y) :
    ∃ k : Fin 3,
      (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).lower 1 ≤ y ∧
      y + (a : ℤ) ≤ (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).upper 1 := by
  rcases hPosition with hl | h | hu
  · refine ⟨1, ?_, hl⟩
    change min lower y ≤ y
    exact min_le_right _ _
  · exact ⟨0, h⟩
  · refine ⟨2, hu, ?_⟩
    change y + (a : ℤ) ≤ max upper (y + a)
    exact le_max_right _ _

theorem exists_live_bandPart (a : ℕ) (ha : 0 < a) (left right lower upper y : ℤ)
    (hWidth : left < right) (hCore : (a : ℤ) ≤ upper - lower)
    (hFat : ∀ k : Fin 3,
      (∀ j, (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).lower j <
        (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).upper j) →
      (a : ℤ) ≤ (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).upper 1 -
        (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).lower 1) :
    ∃ k : Fin 3,
      (∀ j, (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).lower j <
        (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).upper j) ∧
      (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).lower 1 ≤ y ∧
      y + (a : ℤ) ≤ (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).upper 1 := by
  have hp : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  have hLower (h : y < lower) : (a : ℤ) ≤ lower - y := by
    have hh := hFat 1 (by
      intro j
      fin_cases j
      · exact hWidth
      · change min lower y < lower
        simpa only [min_eq_right h.le] using h)
    change (a : ℤ) ≤ lower - min lower y at hh
    simpa only [min_eq_right h.le] using hh
  have hUpper (h : upper < y + (a : ℤ)) : (a : ℤ) ≤ y + a - upper := by
    have hh := hFat 2 (by
      intro j
      fin_cases j
      · exact hWidth
      · change upper < max upper (y + (a : ℤ))
        simpa only [max_eq_right h.le] using h)
    change (a : ℤ) ≤ max upper (y + (a : ℤ)) - upper at hh
    simpa only [max_eq_right h.le] using hh
  obtain ⟨k, hl, hu⟩ := band_inside_verticalPart a left right lower upper y
    (band_position_of_fat_extensions a lower upper y hCore hLower hUpper)
  refine ⟨k, ?_, hl, hu⟩
  intro j
  fin_cases j
  · fin_cases k <;> exact hWidth
  · exact lt_of_le_of_lt hl (lt_of_lt_of_le (by omega : y < y + (a : ℤ)) hu)

theorem bandPart_corridor_contact (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y start : ℤ)
    (height : ℕ) (hHeight : a ≤ height) (hTX : T.lower 0 ≤ T.upper 0)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0)
    (k : Fin 3) (hl : (sourcePart a T y k).lower 1 ≤ y)
    (hu : y + (a : ℤ) ≤ (sourcePart a T y k).upper 1) :
    FatRectangularFaceAdjacent a (tailPrismBox start height (sourcePart a T y k))
      (tailPrismBox start height (corridor a T q y)) := by
  apply tailPrism_fat_contact a _ _ start height hHeight 0
  · by_cases h : T.upper 0 ≤ q 0
    · left
      fin_cases k <;> simp [sourcePart, verticalPart, corridor, h, rectangle]
    · right
      fin_cases k <;> simp [sourcePart, verticalPart, corridor, h, rectangle]
  · intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · change (a : ℤ) ≤ min ((sourcePart a T y k).upper 1) ((corridor a T q y).upper 1) -
        max ((sourcePart a T y k).lower 1) ((corridor a T q y).lower 1)
      have hc : (corridor a T q y).lower 1 = y ∧ (corridor a T q y).upper 1 = y + (a : ℤ) := by
        by_cases h : T.upper 0 ≤ q 0 <;> simp [corridor, h, rectangle]
      rw [hc.1, hc.2, min_eq_right hu, max_eq_right hl]
      omega

theorem corridor_bandPart_contact (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y start : ℤ)
    (height : ℕ) (hHeight : a ≤ height) (hTX : T.lower 0 ≤ T.upper 0)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0)
    (k : Fin 3) (hl : (targetPart a q y k).lower 1 ≤ y)
    (hu : y + (a : ℤ) ≤ (targetPart a q y k).upper 1) :
    FatRectangularFaceAdjacent a (tailPrismBox start height (corridor a T q y))
      (tailPrismBox start height (targetPart a q y k)) := by
  apply fatRectangularFaceAdjacent_symm
  apply tailPrism_fat_contact a _ _ start height hHeight 0
  · by_cases h : T.upper 0 ≤ q 0
    · right
      fin_cases k <;> simp [targetPart, verticalPart, corridor, h, rectangle]
    · left
      fin_cases k <;> simp [targetPart, verticalPart, corridor, h, rectangle]
  · intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · have hc : (corridor a T q y).lower 1 = y ∧ (corridor a T q y).upper 1 = y + (a : ℤ) := by
        by_cases h : T.upper 0 ≤ q 0 <;> simp [corridor, h, rectangle]
      change (a : ℤ) ≤ min ((targetPart a q y k).upper 1) ((corridor a T q y).upper 1) -
        max ((targetPart a q y k).lower 1) ((corridor a T q y).lower 1)
      rw [hc.1, hc.2, min_eq_right hu, max_eq_right hl]
      omega

/-- A real seven-piece fat chart needs only fatness of its live pieces.
The normal height and the clipped source widths may have arbitrary residues. -/
theorem exists_local_prism_chart_of_live_fat (a : ℕ) (ha : 0 < a)
    (T : HalfOpenLatticeBox 2) (q : Site 2) (y start : ℤ) (height : ℕ)
    (hHeight : a ≤ height) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hX : T.upper 0 + (a : ℤ) ≤ q 0 ∨ q 0 + (a : ℤ) + a ≤ T.lower 0)
    (hLiveFat : ∀ i ∈ live a T q y, ∀ j,
      (a : ℤ) ≤ (primitive a T q y i).upper j - (primitive a T q y i).lower j) :
    ∃ (n : ℕ) (cell : Fin n → HalfOpenLatticeBox 3)
      (adj : Fin n → Fin n → Prop) (source target : Fin n),
      n ≤ 7 ∧ cell source = tailPrismBox start height T ∧
      cell target = tailPrismBox start height (square a q) ∧
      Finset.univ.biUnion (fun v => (cell v).finsetCells) = tailPrismCells start height (cells a T q y) ∧
      (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) ∧
      (∀ v j, (a : ℤ) ≤ (cell v).upper j - (cell v).lower j) ∧
      Symmetric adj ∧ (∀ v, Relation.ReflTransGen adj source v) ∧
      (∀ u v, adj u v → FatRectangularFaceAdjacent a (cell u) (cell v)) ∧
      ∀ D : ℕ, D ≤ a → ∀ u v, adj u v →
        ∃ F : OrientedFatFaceFrame cell D u v, ∀ j ≠ F.frame.axis,
          (a : ℤ) - 2 * (D : ℤ) ≤ F.frame.box.upper j - F.frame.box.lower j := by
  classical
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  have hOrdered (j : Fin 2) : T.lower j ≤ T.upper j := by have hh := hFat j; omega
  have hX0 : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0 := by
    rcases hX with hh | hh <;> omega
  let L := live a T q y
  let C (v : ↥L) := tailPrismBox start height (primitive a T q y v.val)
  have hWidth (v : ↥L) (j : Fin 3) : (a : ℤ) ≤ (C v).upper j - (C v).lower j := by
    refine Fin.cases ?_ (fun j => hLiveFat v.val v.property j) j
    change (a : ℤ) ≤ start + (height : ℤ) - start
    have hh := Int.ofNat_le.mpr hHeight
    omega
  have hs : (.inl 0 : Index) ∈ L := by
    apply (mem_live _ _ _ _ _).mpr
    intro j
    rw [primitive_source]
    have hh := hFat j
    omega
  have ht : (.inr (.inl 0) : Index) ∈ L := by
    apply (mem_live _ _ _ _ _).mpr
    intro j
    rw [primitive_target]
    change q j < q j + (a : ℤ)
    omega
  have hc : (.inr (.inr ()) : Index) ∈ L := by
    apply (mem_live _ _ _ _ _).mpr
    intro j
    fin_cases j
    · change (corridor a T q y).lower 0 < (corridor a T q y).upper 0
      have hh := hFat 0
      by_cases hx : T.upper 0 ≤ q 0
      · simp only [corridor, if_pos hx, rectangle, Matrix.cons_val_zero]
        rcases hX with hX | hX <;> omega
      · simp only [corridor, if_neg hx, rectangle, Matrix.cons_val_zero]
        rcases hX with hX | hX <;> omega
    · change (corridor a T q y).lower 1 < (corridor a T q y).upper 1
      by_cases hx : T.upper 0 ≤ q 0 <;> simp [corridor, hx, rectangle, ha]
  let s : ↥L := ⟨.inl 0, hs⟩
  let t : ↥L := ⟨.inr (.inl 0), ht⟩
  let c : ↥L := ⟨.inr (.inr ()), hc⟩
  let rel := fun u v : ↥L => FatRectangularFaceAdjacent a (C u) (C v)
  have hSourcePath (k : Fin 3) (hk : (.inl k : Index) ∈ L) :
      Relation.ReflTransGen rel s ⟨.inl k, hk⟩ := by
    by_cases he : k = 0
    · subst k
      exact .refl
    · apply Relation.ReflTransGen.single
      apply fatRectangularFaceAdjacent_symm
      exact verticalPart_core_contact a (T.lower 0) (T.upper 0) (min (T.lower 1) y)
        (T.lower 1) (T.upper 1) (max (T.upper 1) (y + a)) start height hHeight (hFat 0) k he
  have hTargetPath (k : Fin 3) (hk : (.inr (.inl k) : Index) ∈ L) :
      Relation.ReflTransGen rel t ⟨.inr (.inl k), hk⟩ := by
    by_cases he : k = 0
    · subst k
      exact .refl
    · apply Relation.ReflTransGen.single
      apply fatRectangularFaceAdjacent_symm
      exact verticalPart_core_contact a (q 0) (q 0 + a) (min (q 1) y) (q 1) (q 1 + a)
        (max (q 1 + a) (y + a)) start height hHeight (by omega) k he
  obtain ⟨ks, hks, hksL, hksU⟩ := exists_live_bandPart a ha (T.lower 0) (T.upper 0)
    (T.lower 1) (T.upper 1) y (by have hh := hFat 0; omega) (hFat 1)
    (fun k hk => hLiveFat (.inl k) ((mem_live _ _ _ _ _).mpr hk) 1)
  have hksMem : (.inl ks : Index) ∈ L := (mem_live _ _ _ _ _).mpr hks
  have hSC : Relation.ReflTransGen rel s c := (hSourcePath ks hksMem).tail
    (bandPart_corridor_contact a T q y start height hHeight (hOrdered 0) hX0 ks hksL hksU)
  obtain ⟨kt, hkt, hktL, hktU⟩ := exists_live_bandPart a ha (q 0) (q 0 + a)
    (q 1) (q 1 + a) y (by omega) (by omega)
    (fun k hk => hLiveFat (.inr (.inl k)) ((mem_live _ _ _ _ _).mpr hk) 1)
  have hktMem : (.inr (.inl kt) : Index) ∈ L := (mem_live _ _ _ _ _).mpr hkt
  have hCT : rel c ⟨.inr (.inl kt), hktMem⟩ :=
    corridor_bandPart_contact a T q y start height hHeight (hOrdered 0) hX0 kt hktL hktU
  have hRev : Relation.ReflTransGen rel ⟨.inr (.inl kt), hktMem⟩ t :=
    Relation.ReflTransGen.symmetric (fun _ _ h => fatRectangularFaceAdjacent_symm a h) (hTargetPath kt hktMem)
  have hST : Relation.ReflTransGen rel s t := (hSC.tail hCT).trans hRev
  have hConnected (v : ↥L) : Relation.ReflTransGen rel s v := by
    obtain ⟨v, hv⟩ := v
    cases v with
    | inl k => exact hSourcePath k hv
    | inr v =>
      cases v with
      | inl k => exact hST.trans (hTargetPath k hv)
      | inr v => cases v; exact hSC
  have hDisj : Pairwise fun v w : ↥L => Disjoint (C v).finsetCells (C w).finsetCells := by
    intro v w hvw
    apply Finset.disjoint_left.mpr
    intro z hzv hzw
    rw [← tailPrismCells_box] at hzv hzw
    exact Finset.disjoint_left.mp (primitive_disjoint a T q y (hOrdered 1) hX0
      (fun he => hvw (Subtype.ext he)))
      ((mem_tailPrismCells _ _ _ z).mp hzv).2.2 ((mem_tailPrismCells _ _ _ z).mp hzw).2.2
  have hCover : Finset.univ.biUnion (fun v : ↥L => (C v).finsetCells) =
      tailPrismCells start height (cells a T q y) := by
    rw [← live_cover a T q y hOrdered hX0]
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, ← tailPrismCells_box, mem_tailPrismCells]
    constructor
    · rintro ⟨v, hl, hu, hp⟩
      exact ⟨hl, hu, v.val, v.property, hp⟩
    · rintro ⟨hl, hu, v, hv, hp⟩
      exact ⟨⟨v, hv⟩, hl, hu, hp⟩
  let e : Fin L.card ≃ ↥L := L.equivFin.symm
  let cell (v : Fin L.card) := C (e v)
  let adj := fun u v : Fin L.card => FatRectangularFaceAdjacent a (cell u) (cell v)
  refine ⟨L.card, cell, adj, e.symm s, e.symm t, live_card_le a T q y, ?_, ?_, ?_, ?_,
    (fun v j => hWidth (e v) j), (fun _ _ h => fatRectangularFaceAdjacent_symm a h), ?_, (fun _ _ h => h), ?_⟩
  · simp only [cell, Equiv.apply_symm_apply, C, s, primitive_source]
  · simp only [cell, Equiv.apply_symm_apply, C, t, primitive_target]
  · rw [← hCover]
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ => ⟨e v, hv⟩, fun ⟨v, hv⟩ => ⟨e.symm v, by
      simpa only [cell, Equiv.apply_symm_apply] using hv⟩⟩
  · intro v w hvw
    apply Set.disjoint_left.mpr
    intro z hzv hzw
    exact Finset.disjoint_left.mp (hDisj (fun he => hvw (e.injective he)))
      (((cell v).mem_finsetCells_iff z).mpr hzv) (((cell w).mem_finsetCells_iff z).mpr hzw)
  · intro v
    have hp : Relation.ReflTransGen adj (e.symm s) (e.symm (e v)) := Relation.ReflTransGen.lift e.symm
      (fun _ _ h => by simpa only [adj, cell, Equiv.apply_symm_apply] using h) (hConnected (e v))
    simpa only [Equiv.symm_apply_apply] using hp
  · intro D hD u v huv
    have hd := Int.ofNat_le.mpr hD
    exact exists_orientedFatFaceFrame_of_contact cell D a huv
      (fun j => ⟨hd.trans (hWidth (e u) j), hd.trans (hWidth (e v) j)⟩)

end ContinuousRectangleTilings.TerminalEscapePartition
