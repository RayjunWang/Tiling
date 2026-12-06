import Theorems.RectangleTilingsOpenCornerExitLinks
import Theorems.RectangleTilingsNetworkGridPlacement

/-!
# Aligned first rooms at literal physical exit cuts

An outward straight link uses a bounded longitudinal span and
two transverse offsets. Rounding the three lengths or offsets
puts the next room on the common grid without shifting the
original exit cut, including for a reflected exit.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem exists_gridAlignedOrientedInterval (a : ℤ) (reverse : Bool) (T m : ℕ) (hT : 0 < T) :
    ∃ q : ℕ, ∃ k : ℤ, m ≤ q ∧ q < m + 4 * T ∧
      (if reverse then a - q - 3 * (T : ℤ) else a + q) = k * gridPitch T := by
  have hT' : (0 : ℤ) < T := by exact_mod_cast hT
  have hp : 0 < gridPitch T := by dsimp only [gridPitch]; omega
  let b : ℤ := if reverse then a - m - 3 * (T : ℤ) else -a - m
  let r := b % gridPitch T
  have h0 : 0 ≤ r := Int.emod_nonneg _ hp.ne'
  have hlt : r < gridPitch T := Int.emod_lt_of_pos _ hp
  have he : (r.toNat : ℤ) = r := Int.toNat_of_nonneg h0
  have hlt' : r.toNat < 4 * T := by
    have h' : (r.toNat : ℤ) < ((4 * T : ℕ) : ℤ) := by
      rw [he, Nat.cast_mul]
      exact hlt
    exact_mod_cast h'
  have hmod := Int.emod_add_mul_ediv b (gridPitch T)
  change r + gridPitch T * (b / gridPitch T) = b at hmod
  refine ⟨m + r.toNat, if reverse then b / gridPitch T else -(b / gridPitch T),
    Nat.le_add_right _ _, by omega, ?_⟩
  cases hb : reverse
  · simp only [Bool.false_eq_true, if_false, Nat.cast_add, he, neg_mul]
    rw [mul_comm (b / gridPitch T)]
    have hB : b = -a - m := by simp [b, hb]
    omega
  · simp only [if_true, Nat.cast_add, he]
    rw [mul_comm (b / gridPitch T)]
    have hB : b = a - m - 3 * (T : ℤ) := by simp [b, hb]
    omega

/-- A bounded set of previously used grid indices needs only one
additional pitch for each index. -/
theorem exists_gridAlignedOrientedInterval_avoiding (a : ℤ) (reverse : Bool) (T m : ℕ) (hT : 0 < T)
    (used : Finset ℤ) :
    ∃ q : ℕ, ∃ k : ℤ, m ≤ q ∧ q < m + (used.card + 1) * (4 * T) ∧ k ∉ used ∧
      (if reverse then a - q - 3 * (T : ℤ) else a + q) = k * gridPitch T := by
  obtain ⟨q, k, hlo, hhi, hEq⟩ := exists_gridAlignedOrientedInterval a reverse T m hT
  let f (t : ℕ) : ℤ := if reverse then k - t else k + t
  have hInjective : Function.Injective f := by
    intro x y hxy
    cases hs : reverse <;> simp [f, hs] at hxy <;> omega
  let cand := (Finset.range (used.card + 1)).image f
  have hCard : cand.card = used.card + 1 := by
    simp [cand, Finset.card_image_of_injective _ hInjective]
  obtain ⟨v, hv, hUnused⟩ : ∃ v ∈ cand, v ∉ used := by
    by_contra! h
    have hLe := Finset.card_le_card h
    omega
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
  have ht' : t ≤ used.card := by simpa using Finset.mem_range.mp ht
  have hMul := Nat.mul_le_mul_right (4 * T) ht'
  have hLT : q + t * (4 * T) < m + (used.card + 1) * (4 * T) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨q + t * (4 * T), f t, hlo.trans (Nat.le_add_right _ _), hLT, hUnused, ?_⟩
  cases hs : reverse
  · simp only [hs, Bool.false_eq_true, if_false] at hEq
    simp only [f, hs, Bool.false_eq_true, if_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [add_mul]
    have hp' : (4 : ℤ) * T = gridPitch T := rfl
    rw [hp', ← hEq]
    ring
  · simp only [hs, if_true] at hEq
    simp only [f, hs, if_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [sub_mul]
    have hp' : (4 : ℤ) * T = gridPitch T := rfl
    rw [hp', ← hEq]
    ring

/-- The literal oriented exit has coordinate `cut`, independent of
the orientation. Other coordinates provide the transverse window. -/
def openCornerGridExitLink (anchor : Site 3) (s : Fin 3 → Bool) (i : Fin 3) (cut : ℤ)
    (q : Fin 3 → ℕ) (width span : ℕ) : HalfOpenLatticeBox 3 :=
  openCornerBox anchor s (fun j => if j = i then cut else (q j : ℤ))
    (fun j => if j = i then cut + span else (q j : ℤ) + width)

theorem exists_openCornerGridExitRoom_avoiding (a : Site 3) (s : Fin 3 → Bool) (i : Fin 3) (cut : ℤ)
    (T clearance minSpan : ℕ) (hT : 0 < T) (transverseWidth : Fin 3 → ℕ)
    (used : Fin 3 → Finset ℤ)
    (hFit : ∀ j ≠ i, 3 * T + ((used j).card + 1) * (4 * T) + clearance ≤ transverseWidth j) :
    ∃ (q : Fin 3 → ℕ) (p : Site 3) (span : ℕ),
      minSpan ≤ span ∧ span < minSpan + ((used i).card + 1) * (4 * T) ∧
      (∀ j ≠ i, clearance ≤ q j ∧ q j + 3 * T ≤ transverseWidth j) ∧
      (∀ j, p j ∉ used j) ∧
      CorridorRoomProfile (openCornerGridExitLink a s i cut q (3 * T) span)
        (openCornerGridExitLink a s i cut (openCornerExitOffset q T) T span)
        (placedGridRoom T p) (placedGridCore T p) i (s i) := by
  classical
  let b : Site 3 := fun j => if j = i then (if s i then a i - cut else a i + cut) else a j
  let m (j : Fin 3) := if j = i then minSpan else clearance
  choose offset site hmin hmax hUnused hLevel using
    fun j => exists_gridAlignedOrientedInterval_avoiding (b j) (s j) T (m j) hT (used j)
  refine ⟨offset, site, offset i, by simpa [m] using hmin i, by simpa [m] using hmax i, ?_, hUnused, ?_⟩
  · intro j hj
    have hlo : clearance ≤ offset j := by simpa only [m, if_neg hj] using hmin j
    have hhi : offset j < clearance + ((used j).card + 1) * (4 * T) := by
      simpa only [m, if_neg hj] using hmax j
    have hf := hFit j hj
    exact ⟨hlo, by omega⟩
  · constructor
    · have hx := hLevel i
      dsimp only [b] at hx
      cases hs : s i <;>
        simp [hs, openCornerGridExitLink, openCornerBox, placedGridRoom] at hx ⊢ <;> omega
    · intro j hj
      have hx := hLevel j
      dsimp only [b] at hx
      simp only [if_neg hj] at hx
      have hWidth : ((3 * T : ℕ) : ℤ) = 3 * (T : ℤ) := by push_cast; rfl
      cases hs : s j <;>
        simp [openCornerGridExitLink, openCornerBox, placedGridRoom, placedGridCore,
          openCornerExitOffset, hs, hj, hWidth] at hx ⊢ <;> omega

theorem exists_openCornerGridExitRoom (a : Site 3) (s : Fin 3 → Bool) (i : Fin 3) (cut : ℤ)
    (T clearance minSpan : ℕ) (hT : 0 < T) (transverseWidth : Fin 3 → ℕ)
    (hFit : ∀ j ≠ i, 3 * T + 4 * T + clearance ≤ transverseWidth j) :
    ∃ (q : Fin 3 → ℕ) (p : Site 3) (span : ℕ),
      minSpan ≤ span ∧ span < minSpan + 4 * T ∧
      (∀ j ≠ i, clearance ≤ q j ∧ q j + 3 * T ≤ transverseWidth j) ∧
      CorridorRoomProfile (openCornerGridExitLink a s i cut q (3 * T) span)
        (openCornerGridExitLink a s i cut (openCornerExitOffset q T) T span)
        (placedGridRoom T p) (placedGridCore T p) i (s i) := by
  obtain ⟨q, p, span, hlo, hhi, ht, _, hProf⟩ :=
    exists_openCornerGridExitRoom_avoiding a s i cut T clearance minSpan hT transverseWidth
      (fun _ => ∅) (fun j hj => by simpa using hFit j hj)
  exact ⟨q, p, span, hlo, by simpa using hhi, ht, hProf⟩

theorem openCornerGridExitLink_F (a : Site 3) (s : Fin 3 → Bool) (L q : Fin 3 → ℕ)
    (width span : ℕ) :
    openCornerGridExitLink a s 0 (L 0) q width span = openCornerFExitLink a s L q width span := by
  unfold openCornerGridExitLink openCornerFExitLink openCornerRect
  congr 1 <;> funext j <;> fin_cases j <;> simp

theorem openCornerGridExitLink_G (a : Site 3) (s : Fin 3 → Bool) (f L q : Fin 3 → ℕ)
    (width span : ℕ) :
    openCornerGridExitLink a s 1 ((L 1 : ℤ) + f 1) q width span =
      openCornerGExitLink a s f L q width span := by
  unfold openCornerGridExitLink openCornerGExitLink openCornerRect
  congr 1 <;> funext j <;> fin_cases j <;> simp

/-- The two actual node exits admit first rooms on a common chosen
grid, with longitudinal corrections strictly shorter than one pitch. -/
theorem exists_openCornerFGGridExitRooms (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (T clearance minSpan : ℕ) (hT : 0 < T)
    (hFit : ∀ j, 3 * T + 4 * T + clearance ≤ f j) :
    ∃ (qF qG : Fin 3 → ℕ) (pF pG : Site 3) (spanF spanG : ℕ),
      (minSpan ≤ spanF ∧ spanF < minSpan + 4 * T) ∧ (minSpan ≤ spanG ∧ spanG < minSpan + 4 * T) ∧
      (∀ j ≠ 0, clearance ≤ qF j ∧ qF j + 3 * T ≤ f j) ∧
      (∀ j ≠ 1, clearance ≤ qG j ∧ qG j + 3 * T ≤ f j) ∧
      CorridorRoomProfile (openCornerFExitLink a s L qF (3 * T) spanF)
        (openCornerFExitLink a s L (openCornerExitOffset qF T) T spanF)
        (placedGridRoom T pF) (placedGridCore T pF) 0 (s 0) ∧
      CorridorRoomProfile (openCornerGExitLink a s f L qG (3 * T) spanG)
        (openCornerGExitLink a s f L (openCornerExitOffset qG T) T spanG)
        (placedGridRoom T pG) (placedGridCore T pG) 1 (s 1) := by
  obtain ⟨qF, pF, spanF, h₁, h₂, h₃, h₄⟩ :=
    exists_openCornerGridExitRoom a s 0 (L 0) T clearance minSpan hT f (fun j _ => hFit j)
  obtain ⟨qG, pG, spanG, h₁', h₂', h₃', h₄'⟩ :=
    exists_openCornerGridExitRoom a s 1 ((L 1 : ℤ) + f 1) T clearance minSpan hT f (fun j _ => hFit j)
  rw [openCornerGridExitLink_F, openCornerGridExitLink_F] at h₄
  rw [openCornerGridExitLink_G, openCornerGridExitLink_G] at h₄'
  exact ⟨qF, qG, pF, pG, spanF, spanG, ⟨h₁, h₂⟩, ⟨h₁', h₂'⟩, h₃, h₃', h₄, h₄'⟩

/-- Simultaneously align a finite family of actual exit windows and
reserve distinct first-room column labels, avoiding an existing
finite list of reserved labels. The offsets and spans have a bound
depending only on the size of that list and the number of ports. -/
theorem exists_openCornerGridExitFamily {ι : Type*} (S : Finset ι) (used : Finset ℤ)
    (a : ι → Site 3) (s : ι → Fin 3 → Bool) (axis : ι → Fin 3)
    (cut : ι → ℤ) (f : ι → Fin 3 → ℕ) (T clearance minSpan : ℕ) (hT : 0 < T)
    (hFit : ∀ t ∈ S, ∀ j ≠ axis t,
      3 * T + (used.card + S.card + 1) * (4 * T) + clearance ≤ f t j) :
    ∃ (q : ι → Fin 3 → ℕ) (p : ι → Site 3) (span : ι → ℕ),
      (S : Set ι).InjOn (fun t => p t 0) ∧
      ∀ t ∈ S, p t 0 ∉ used ∧ minSpan ≤ span t ∧
        span t < minSpan + (used.card + S.card + 1) * (4 * T) ∧
        (∀ j ≠ axis t, clearance ≤ q t j ∧ q t j + 3 * T ≤ f t j) ∧
        CorridorRoomProfile (openCornerGridExitLink (a t) (s t) (axis t) (cut t) (q t) (3 * T) (span t))
          (openCornerGridExitLink (a t) (s t) (axis t) (cut t) (openCornerExitOffset (q t) T) T (span t))
          (placedGridRoom T (p t)) (placedGridCore T (p t)) (axis t) (s t (axis t)) := by
  classical
  let widthBound := (used.card + S.card + 1) * (4 * T)
  let Spec (t : ι) (q : Fin 3 → ℕ) (p : Site 3) (span : ℕ) : Prop :=
    p 0 ∉ used ∧ minSpan ≤ span ∧ span < minSpan + widthBound ∧
      (∀ j ≠ axis t, clearance ≤ q j ∧ q j + 3 * T ≤ f t j) ∧
      CorridorRoomProfile (openCornerGridExitLink (a t) (s t) (axis t) (cut t) q (3 * T) span)
        (openCornerGridExitLink (a t) (s t) (axis t) (cut t) (openCornerExitOffset q T) T span)
        (placedGridRoom T p) (placedGridCore T p) (axis t) (s t (axis t))
  have build (J : Finset ι) (hJ : J ⊆ S) :
      ∃ (q : ι → Fin 3 → ℕ) (p : ι → Site 3) (span : ι → ℕ),
        (J : Set ι).InjOn (fun t => p t 0) ∧ ∀ t ∈ J, Spec t (q t) (p t) (span t) := by
    induction J using Finset.induction_on with
    | empty => exact ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, by simp, by simp⟩
    | @insert t J ht ih =>
      have htS := hJ (Finset.mem_insert_self t J)
      have hJS : J ⊆ S := fun _ hj => hJ (Finset.mem_insert_of_mem hj)
      obtain ⟨q, p, span, hInj, hSpec⟩ := ih hJS
      let reserved := used ∪ J.image (fun u => p u 0)
      let localUsed (j : Fin 3) : Finset ℤ := if j = 0 then reserved else ∅
      have hc : reserved.card ≤ used.card + S.card := by
        calc
          _ ≤ used.card + (J.image (fun u => p u 0)).card := Finset.card_union_le _ _
          _ ≤ used.card + S.card :=
            Nat.add_le_add_left (Finset.card_image_le.trans (Finset.card_le_card hJS)) _
      have hW (j : Fin 3) : ((localUsed j).card + 1) * (4 * T) ≤ widthBound := by
        apply Nat.mul_le_mul_right
        by_cases hj : j = 0
        · simpa only [localUsed, if_pos hj] using Nat.add_le_add_right hc 1
        · simp [localUsed, hj]
      obtain ⟨q', p', span', hs, hs', hw, hUnique, hp⟩ :=
        exists_openCornerGridExitRoom_avoiding (a t) (s t) (axis t) (cut t) T clearance minSpan hT
          (f t) localUsed (fun j hj => by have h₁ := hFit t htS j hj; have h₂ := hW j; omega)
      have hNew : p' 0 ∉ reserved := by simpa only [localUsed, if_pos rfl] using hUnique 0
      refine ⟨Function.update q t q', Function.update p t p', Function.update span t span', ?_, ?_⟩
      · intro x hx y hy heq
        rw [Finset.mem_coe] at hx hy
        rcases Finset.mem_insert.mp hx with hxt | hx <;>
          rcases Finset.mem_insert.mp hy with hyt | hy
        · exact hxt.trans hyt.symm
        · subst x
          have hyn : y ≠ t := fun h => ht (h ▸ hy)
          simp only [Function.update_self, Function.update_of_ne hyn] at heq
          exact (hNew (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, heq.symm⟩))).elim
        · subst y
          have hxn : x ≠ t := fun h => ht (h ▸ hx)
          simp only [Function.update_self, Function.update_of_ne hxn] at heq
          exact (hNew (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, heq⟩))).elim
        · have hxn : x ≠ t := fun h => ht (h ▸ hx)
          have hyn : y ≠ t := fun h => ht (h ▸ hy)
          exact hInj hx hy (by simpa only [Function.update_of_ne hxn, Function.update_of_ne hyn] using heq)
      · intro u hu
        rcases Finset.mem_insert.mp hu with hut | hu
        · subst u
          simpa only [Function.update_self] using
            (show Spec t q' p' span' from
              ⟨fun he => hNew (Finset.mem_union_left _ he), hs,
                lt_of_lt_of_le hs' (Nat.add_le_add_left (hW (axis t)) _), hw, hp⟩)
        · have hnt : u ≠ t := fun h => ht (h ▸ hu)
          simpa only [Function.update_of_ne hnt] using hSpec u hu
  exact build S (Finset.Subset.refl _)

end ContinuousRectangleTilings

