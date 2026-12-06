import Theorems.RectangleTilingsSeparatedLongHoleExitFrames
import Theorems.RectangleTilingsRunFragmentSeparation

/-! Select the export windows wholly on one side of each contracted
physical interval. Stretching then preserves the literal outlet widths. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_interval_outside_physical (wallLo wallHi oldLo oldHi inset width : ℤ)
    (hIn : 0 ≤ inset) (hW : 0 ≤ width)
    (hLo : wallLo ≤ oldLo) (hOld : oldLo ≤ oldHi) (hHi : oldHi ≤ wallHi)
    (hSpace : 2 * (width + 2 * inset) ≤ (oldLo - wallLo) + (wallHi - oldHi)) :
    ∃ x : ℤ, wallLo + inset ≤ x ∧ x + width ≤ wallHi - inset ∧
      (x + width ≤ oldLo ∨ oldHi ≤ x) := by
  by_cases h : width + 2 * inset ≤ oldLo - wallLo
  · exact ⟨wallLo + inset, le_rfl, by omega, Or.inl (by omega)⟩
  · exact ⟨wallHi - inset - width, by omega, by omega, Or.inr (by omega)⟩

namespace OrientedFatFaceFrame

def restrictTangents {V : Type} {cell : V → HalfOpenLatticeBox 3} {D : ℕ} {s t : V}
    (W : OrientedFatFaceFrame cell D s t) (lo hi : Site 3)
    (hLo : ∀ j ≠ W.frame.axis, W.frame.box.lower j ≤ lo j)
    (hHi : ∀ j ≠ W.frame.axis, hi j ≤ W.frame.box.upper j) : OrientedFatFaceFrame cell D s t where
  frame :=
    { W.frame with
      box :=
        ⟨fun j => if j = W.frame.axis then W.frame.box.lower j else lo j,
          fun j => if j = W.frame.axis then W.frame.box.upper j else hi j⟩
      boxLower := by simpa only [if_pos rfl] using W.frame.boxLower
      boxUpper := by simpa only [if_pos rfl] using W.frame.boxUpper
      lowerDepth := by simpa only [if_pos rfl] using W.frame.lowerDepth
      upperDepth := by simpa only [if_pos rfl] using W.frame.upperDepth
      inset := by
        intro j hj
        obtain ⟨h₁, h₂, h₃, h₄⟩ := W.frame.inset j hj
        simp only [if_neg hj]
        exact ⟨h₁.trans (hLo j hj), h₂.trans (hLo j hj), by have hx := hHi j hj; omega,
          by have hx := hHi j hj; omega⟩ }
  incident := W.incident

end OrientedFatFaceFrame

theorem OrientedFatFaceFrame.trim_outside_physical {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {D depth gap : ℕ} {s t : V} (F : OrientedFatFaceFrame cell D s t)
    (h : depth + gap ≤ D) (H : HalfOpenLatticeBox 3)
    (hF : ∀ j, F.frame.box.upper j ≤ H.lower j ∨ H.upper j ≤ F.frame.box.lower j) :
    ∀ j, (F.trim depth gap h).frame.box.upper j ≤ H.lower j ∨
      H.upper j ≤ (F.trim depth gap h).frame.box.lower j := by
  intro j
  have hTrim := F.frame.trim_clearance depth gap h j
  have h0 := Int.natCast_nonneg gap
  rcases hF j with hl | hu
  · left
    have ht : (F.trim depth gap h).frame.box.upper j + (gap : ℤ) ≤ F.frame.box.upper j := hTrim.2
    omega
  · right
    have ht : F.frame.box.lower j + (gap : ℤ) ≤ (F.trim depth gap h).frame.box.lower j := hTrim.1
    omega

theorem HalfOpenLatticeBox.exists_two_upperExitFrames_outside_contracted_hole
    (B H : HalfOpenLatticeBox 3) (exit tangent : Fin 3) (hTan : tangent ≠ exit)
    (D : ℕ) (width guard : ℤ) (hWidth : 0 ≤ width) (hGuard : 0 ≤ guard)
    (hNested : H.IsNestedIn B) (hFront : H.upper exit + (D : ℤ) ≤ B.upper exit)
    (hSides : ∀ j ≠ exit, 2 * ((if j = tangent then 2 * width + guard else width) + 2 * (D : ℤ)) ≤
      (H.lower j - B.lower j) + (B.upper j - H.upper j)) :
    ∃ cap : HalfOpenLatticeBox 3,
      ∃ L R : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) D false true,
        L.frame.axis = exit ∧ R.frame.axis = exit ∧
        L.frame.level = B.upper exit ∧ R.frame.level = B.upper exit ∧
        (∀ j, (L.frame.box.upper j ≤ H.lower j ∧ R.frame.box.upper j ≤ H.lower j) ∨
          (H.upper j ≤ L.frame.box.lower j ∧ H.upper j ≤ R.frame.box.lower j)) ∧
        (∀ j ≠ exit, width = L.frame.box.upper j - L.frame.box.lower j) ∧
        (∀ j ≠ exit, width = R.frame.box.upper j - R.frame.box.lower j) ∧
        L.frame.box.upper tangent + guard ≤ R.frame.box.lower tangent := by
  have hDepth : (D : ℤ) ≤ B.upper exit - B.lower exit := by
    obtain ⟨h₁, h₂, _⟩ := hNested exit
    omega
  obtain ⟨cap, F, hAxis, hLevel, hLower, hWidthF, _, _, _⟩ := B.exists_upperExitFrame exit D hDepth
  let span (j : Fin 3) := if j = tangent then 2 * width + guard else width
  have hSpan (j : Fin 3) : width ≤ span j := by
    unfold span
    split <;> omega
  have hFree (j : Fin 3) (hj : j ≠ exit) :
      ∃ x : ℤ, B.lower j + (D : ℤ) ≤ x ∧ x + span j ≤ B.upper j - (D : ℤ) ∧
        (x + span j ≤ H.lower j ∨ H.upper j ≤ x) :=
    exists_interval_outside_physical (B.lower j) (B.upper j) (H.lower j) (H.upper j)
      D (span j) (Int.natCast_nonneg _) (hWidth.trans (hSpan j))
      (hNested j).1 (hNested j).2.1 (hNested j).2.2 (hSides j hj)
  let x (j : Fin 3) : ℤ := if hj : j ≠ exit then (hFree j hj).choose else 0
  have hx (j : Fin 3) (hj : j ≠ exit) :
      B.lower j + (D : ℤ) ≤ x j ∧ x j + span j ≤ B.upper j - (D : ℤ) ∧
        (x j + span j ≤ H.lower j ∨ H.upper j ≤ x j) := by
    simpa only [x, dif_pos hj] using (hFree j hj).choose_spec
  have hEnds (j : Fin 3) (hj : j ≠ exit) :
      F.frame.box.lower j = B.lower j + (D : ℤ) ∧ F.frame.box.upper j = B.upper j - (D : ℤ) := by
    have ha : j ≠ F.frame.axis := hAxis.symm ▸ hj
    have hInset := F.frame.inset j ha
    have hRoom : B.lower j + (D : ℤ) ≤ F.frame.box.lower j ∧
        F.frame.box.upper j + (D : ℤ) ≤ B.upper j := by
      rcases F.incident with h | h
      · simpa only [h.1, Bool.false_eq_true, if_false] using And.intro hInset.1 hInset.2.2.1
      · simpa only [h.2, Bool.false_eq_true, if_false] using And.intro hInset.2.1 hInset.2.2.2
    have hw := hWidthF j hj
    obtain ⟨h₁, h₂⟩ := hRoom
    omega
  let right (j : Fin 3) := x j + if j = tangent then width + guard else 0
  have hRight (j : Fin 3) : x j ≤ right j ∧ right j + width ≤ x j + span j := by
    by_cases h : j = tangent
    · simp only [right, span, if_pos h]
      omega
    · simp [right, span, h]
  have hLLo (j : Fin 3) (hj : j ≠ F.frame.axis) : F.frame.box.lower j ≤ x j := by
    rw [hAxis] at hj
    rw [(hEnds j hj).1]
    exact (hx j hj).1
  have hLHi (j : Fin 3) (hj : j ≠ F.frame.axis) : x j + width ≤ F.frame.box.upper j := by
    rw [hAxis] at hj
    rw [(hEnds j hj).2]
    have h := (hx j hj).2.1
    have hw := hSpan j
    omega
  have hRLo (j : Fin 3) (hj : j ≠ F.frame.axis) : F.frame.box.lower j ≤ right j :=
    (hLLo j hj).trans (hRight j).1
  have hRHi (j : Fin 3) (hj : j ≠ F.frame.axis) : right j + width ≤ F.frame.box.upper j := by
    rw [hAxis] at hj
    rw [(hEnds j hj).2]
    exact (hRight j).2.trans (hx j hj).2.1
  let L := F.restrictTangents x (fun j => x j + width) hLLo hLHi
  let R := F.restrictTangents right (fun j => right j + width) hRLo hRHi
  have hLR (j : Fin 3) (hj : j ≠ exit) :
      L.frame.box.lower j = x j ∧ L.frame.box.upper j = x j + width ∧
      R.frame.box.lower j = right j ∧ R.frame.box.upper j = right j + width := by
    have ha : j ≠ F.frame.axis := hAxis.symm ▸ hj
    simp only [L, R, OrientedFatFaceFrame.restrictTangents, if_neg ha, and_self]
  refine ⟨cap, L, R, hAxis, hAxis, hLevel, hLevel, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = exit
    · subst j
      right
      have hL : L.frame.box.lower exit = B.upper exit - (D : ℤ) := by
        simp only [L, OrientedFatFaceFrame.restrictTangents, if_pos hAxis.symm, hLower]
      have hR : R.frame.box.lower exit = B.upper exit - (D : ℤ) := by
        simp only [R, OrientedFatFaceFrame.restrictTangents, if_pos hAxis.symm, hLower]
      omega
    · obtain ⟨hLl, hLu, hRl, hRu⟩ := hLR j hj
      rw [hLl, hLu, hRl, hRu]
      have hW := hSpan j
      have hR := hRight j
      rcases (hx j hj).2.2 with h | h
      · exact Or.inl ⟨by omega, hR.2.trans h⟩
      · exact Or.inr ⟨h, h.trans hR.1⟩
  · intro j hj
    rw [(hLR j hj).1, (hLR j hj).2.1, add_sub_cancel_left]
  · intro j hj
    rw [(hLR j hj).2.2.1, (hLR j hj).2.2.2, add_sub_cancel_left]
  · rw [(hLR tangent hTan).2.1, (hLR tangent hTan).2.2.1]
    have hR : right tangent = x tangent + (width + guard) := by
      dsimp only [right]
      rw [if_pos rfl]
    omega

theorem SingleHoleContraction.stretch_width_eq_of_outside {d M minimum : ℕ}
    {A H : HalfOpenLatticeBox d} (C : SingleHoleContraction M minimum A H)
    (j : Fin d) (lo hi : ℤ) (hOrder : lo ≤ hi)
    (hAway : hi ≤ C.hole.lower j ∨ C.hole.upper j ≤ lo) :
    C.stretch j hi - C.stretch j lo = hi - lo := by
  rcases hAway with h | h
  · rw [C.below j hi h, C.below j lo (hOrder.trans h)]
  · rw [C.above j hi (h.trans hOrder), C.above j lo h]
    ring

theorem SingleHoleContraction.trimmed_stretch_inside_frame {d M minimum : ℕ}
    {A H : HalfOpenLatticeBox d} (C : SingleHoleContraction M minimum A H) (j : Fin d)
    {fL fU tL tU pL pU gap : ℤ}
    (hGap : 0 ≤ gap) (htL : fL + gap ≤ tL) (htU : tU + gap ≤ fU)
    (hpL : C.stretch j tL ≤ pL) (hpU : pU ≤ C.stretch j tU) :
    C.stretch j fL + gap ≤ pL ∧ pU + gap ≤ C.stretch j fU := by
  have hl := intervalLength_le_of_strictMono _ (C.increasing j) (show fL ≤ tL by omega)
  have hu := intervalLength_le_of_strictMono _ (C.increasing j) (show tU ≤ fU by omega)
  exact ⟨by omega, by omega⟩

theorem SingleHoleContraction.stretched_frame_difference {d M minimum : ℕ}
    {A H : HalfOpenLatticeBox d} (C : SingleHoleContraction M minimum A H) (j : Fin d)
    {lo hi lower upper width : ℤ}
    (hOrd : lo ≤ hi) (hAway : hi ≤ C.hole.lower j ∨ C.hole.upper j ≤ lo)
    (hWidth : hi - lo ≤ width) (hLower : C.stretch j lo ≤ lower) (hUpper : upper ≤ C.stretch j hi) :
    upper - lower ≤ width := by
  have h := C.stretch_width_eq_of_outside j lo hi hOrd hAway
  omega

end ContinuousRectangleTilings

