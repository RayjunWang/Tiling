import Theorems.RectangleTilingsBidirectionalNativeRooms
import Theorems.RectangleTilingsNativeForeignClearance

/-! Actual source frames determine the native rooms. Sources at the two
movie faces remain fixed. A long phase supplies their normal room; late
guards are imposed only between entire original source frames. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours ProjectedRodExterior
open scoped Classical

def boundarySourceCoordinate (C mesh : ℕ) (lo hi f : ℤ) : ℤ :=
  if f < lo + 8 * (C : ℤ) then lo
  else if hi - (mesh : ℤ) ≤ f then hi - (mesh : ℤ)
  else f - 4 * (C : ℤ)

theorem boundarySourceCoordinate_spec (C mesh bound : ℕ) (lo hi f u : ℤ)
    (hInside : lo ≤ f ∧ f ≤ u ∧ u ≤ hi) (hWidth : u - f ≤ (bound : ℤ))
    (hMesh : bound + 8 * C ≤ mesh) (hAmbient : ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ hi - lo) :
    let p := boundarySourceCoordinate C mesh lo hi f
    lo ≤ p ∧ p + (mesh : ℤ) ≤ hi ∧ p ≤ f ∧ u ≤ p + (mesh : ℤ) ∧
      (p = lo ∨ 4 * (C : ℤ) ≤ p - lo) ∧
      (p + (mesh : ℤ) = hi ∨ 4 * (C : ℤ) ≤ hi - (p + (mesh : ℤ))) := by
  have hm := Int.ofNat_le.mpr hMesh
  push_cast at hm hAmbient
  dsimp only [boundarySourceCoordinate]
  split_ifs <;> omega

def boundaryNativeBackwards (C mesh : ℕ) (lo p : ℤ) : Bool :=
  decide (lo + 2 * (mesh : ℤ) + 4 * (C : ℤ) ≤ p)

theorem boundaryNativeInterval_spec (C mesh : ℕ) (lo hi f u p : ℤ)
    (hAmbient : ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ hi - lo)
    (hSource : lo ≤ p ∧ p + (mesh : ℤ) ≤ hi ∧ p ≤ f ∧ u ≤ p + (mesh : ℤ) ∧
      (p = lo ∨ 4 * (C : ℤ) ≤ p - lo) ∧
      (p + (mesh : ℤ) = hi ∨ 4 * (C : ℤ) ≤ hi - (p + (mesh : ℤ))))
    (hFU : f ≤ u) :
    let b := boundaryNativeBackwards C mesh lo p
    let l := nativeBranchLower mesh p b
    let r := nativeBranchUpper mesh p b
    lo ≤ l ∧ r ≤ hi ∧ l ≤ p ∧ p + (mesh : ℤ) ≤ r ∧ r - l = 3 * (mesh : ℤ) ∧
      (l = lo ∨ 4 * (C : ℤ) ≤ l - lo) ∧
      (r = hi ∨ 4 * (C : ℤ) ≤ hi - r) ∧
      f - 3 * (mesh : ℤ) ≤ l ∧ r ≤ u + 3 * (mesh : ℤ) := by
  push_cast at hAmbient
  dsimp only [boundaryNativeBackwards, nativeBranchLower, nativeBranchUpper]
  by_cases h : lo + 2 * (mesh : ℤ) + 4 * (C : ℤ) ≤ p
  · simp only [h, decide_true, if_true]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    omega

def boundaryNativeStart (B : HalfOpenLatticeBox 3) (mesh : ℕ) (upper : Bool) : ℤ :=
  if upper then B.upper 0 - (mesh : ℤ) else B.lower 0

structure BoundaryNativeRoomGeometry (C mesh : ℕ) (B : HalfOpenLatticeBox 3)
    (F : HalfOpenLatticeBox 2) (upper : Bool) (p : Site 2) (backwards : Bool) : Prop where
  frame_inside : F.IsNestedIn (square mesh p)
  inside : (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).IsNestedIn B
  lower_clear : ∀ j, (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).lower j = B.lower j ∨
    4 * (C : ℤ) ≤ (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).lower j - B.lower j
  upper_clear : ∀ j, (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).upper j = B.upper j ∨
    4 * (C : ℤ) ≤ B.upper j - (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).upper j
  widths : ∀ j, (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).upper j -
    (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).lower j =
    if j = 1 then 3 * (mesh : ℤ) else (mesh : ℤ)
  expansion : ∀ j : Fin 2,
    F.lower j - 3 * (mesh : ℤ) ≤
      (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).lower j.succ ∧
    (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).upper j.succ ≤ F.upper j + 3 * (mesh : ℤ)
  free_end : if upper then B.lower 0 < boundaryNativeStart B mesh upper
    else boundaryNativeStart B mesh upper + (mesh : ℤ) < B.upper 0

theorem exists_boundaryNativeRoomGeometry (C mesh bound : ℕ) (hMeshPos : 0 < mesh)
    (B : HalfOpenLatticeBox 3) (F : HalfOpenLatticeBox 2) (upper : Bool)
    (hFrame : F.IsNestedIn (tailLatticeBox B))
    (hWidth : ∀ j, F.upper j - F.lower j ≤ (bound : ℤ))
    (hMesh : bound + 8 * C ≤ mesh)
    (hLateral : ∀ j : Fin 2, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ B.upper j.succ - B.lower j.succ)
    (hMovie : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0) :
    ∃ p : Site 2, ∃ backwards : Bool, BoundaryNativeRoomGeometry C mesh B F upper p backwards := by
  let p : Site 2 := fun j => boundarySourceCoordinate C mesh (B.lower j.succ) (B.upper j.succ) (F.lower j)
  let backwards := boundaryNativeBackwards C mesh (B.lower 1) (p 0)
  have hS (j : Fin 2) :
      B.lower j.succ ≤ p j ∧ p j + (mesh : ℤ) ≤ B.upper j.succ ∧ p j ≤ F.lower j ∧ F.upper j ≤ p j + (mesh : ℤ) ∧
      (p j = B.lower j.succ ∨ 4 * (C : ℤ) ≤ p j - B.lower j.succ) ∧
      (p j + (mesh : ℤ) = B.upper j.succ ∨ 4 * (C : ℤ) ≤ B.upper j.succ - (p j + (mesh : ℤ))) :=
    boundarySourceCoordinate_spec C mesh bound
      (B.lower j.succ) (B.upper j.succ) (F.lower j) (F.upper j) (hFrame j) (hWidth j) hMesh (hLateral j)
  have hN : B.lower 1 ≤ nativeBranchLower mesh (p 0) backwards ∧
      nativeBranchUpper mesh (p 0) backwards ≤ B.upper 1 ∧
      nativeBranchLower mesh (p 0) backwards ≤ p 0 ∧ p 0 + (mesh : ℤ) ≤ nativeBranchUpper mesh (p 0) backwards ∧
      nativeBranchUpper mesh (p 0) backwards - nativeBranchLower mesh (p 0) backwards = 3 * (mesh : ℤ) ∧
      (nativeBranchLower mesh (p 0) backwards = B.lower 1 ∨ 4 * (C : ℤ) ≤ nativeBranchLower mesh (p 0) backwards - B.lower 1) ∧
      (nativeBranchUpper mesh (p 0) backwards = B.upper 1 ∨ 4 * (C : ℤ) ≤ B.upper 1 - nativeBranchUpper mesh (p 0) backwards) ∧
      F.lower 0 - 3 * (mesh : ℤ) ≤ nativeBranchLower mesh (p 0) backwards ∧
      nativeBranchUpper mesh (p 0) backwards ≤ F.upper 0 + 3 * (mesh : ℤ) :=
    boundaryNativeInterval_spec C mesh (B.lower 1) (B.upper 1) (F.lower 0) (F.upper 0) (p 0)
      (hLateral 0) (hS 0) (hFrame 0).2.1
  have hMp : (0 : ℤ) < mesh := Int.natCast_pos.mpr hMeshPos
  push_cast at hMovie
  refine ⟨p, backwards, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(hS j).2.2.1, (hFrame j).2.1, (hS j).2.2.2.1⟩
  · intro j
    fin_cases j
    · cases upper <;> simp [bidirectionalNativeRoom, tailPrismBox, boundaryNativeStart] <;> omega
    · change B.lower 1 ≤ nativeBranchLower mesh (p 0) backwards ∧
        nativeBranchLower mesh (p 0) backwards ≤ nativeBranchUpper mesh (p 0) backwards ∧
        nativeBranchUpper mesh (p 0) backwards ≤ B.upper 1
      exact ⟨hN.1, by have h := hN.2.2.2.2.1; omega, hN.2.1⟩
    · change B.lower 2 ≤ p 1 ∧ p 1 ≤ p 1 + (mesh : ℤ) ∧ p 1 + (mesh : ℤ) ≤ B.upper 2
      exact ⟨(hS 1).1, by omega, (hS 1).2.1⟩
  · intro j
    fin_cases j
    · cases upper <;> simp [bidirectionalNativeRoom, tailPrismBox, boundaryNativeStart] <;> omega
    · exact hN.2.2.2.2.2.1
    · exact (hS 1).2.2.2.2.1
  · intro j
    fin_cases j
    · cases upper <;> simp [bidirectionalNativeRoom, tailPrismBox, boundaryNativeStart] <;> omega
    · exact hN.2.2.2.2.2.2.1
    · exact (hS 1).2.2.2.2.2
  · intro j
    fin_cases j <;> cases backwards <;>
      simp [bidirectionalNativeRoom, bidirectionalNativeBase, tailPrismBox, nativeBranchLower, nativeBranchUpper] <;> ring
  · intro j
    fin_cases j
    · exact hN.2.2.2.2.2.2.2
    · have h := hS 1
      have hFu := (hFrame 1).2.1
      change F.lower 1 - 3 * (mesh : ℤ) ≤ p 1 ∧ p 1 + (mesh : ℤ) ≤ F.upper 1 + 3 * (mesh : ℤ)
      omega
  · cases upper <;> simp [boundaryNativeStart] <;> omega

namespace BoundaryNativeRoomGeometry

variable {C mesh : ℕ} {B : HalfOpenLatticeBox 3} {F : HalfOpenLatticeBox 2}
  {upper : Bool} {p : Site 2} {backwards : Bool}

theorem nonspanning (G : BoundaryNativeRoomGeometry C mesh B F upper p backwards)
    (hMeshPos : 0 < mesh)
    (hLateral : ∀ j : Fin 2, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ B.upper j.succ - B.lower j.succ) :
    NonspanningTwo B (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh) := by
  let R := bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh
  have hProper (j : Fin 2) : B.lower j.succ < R.lower j.succ ∨ R.upper j.succ < B.upper j.succ := by
    have hn := G.inside j.succ
    have hw := G.widths j.succ
    have ha := hLateral j
    have hm : (0 : ℤ) < mesh := Int.natCast_pos.mpr hMeshPos
    by_cases h : B.lower j.succ < R.lower j.succ
    · exact Or.inl h
    · right
      change R.upper j.succ - R.lower j.succ = _ at hw
      change B.lower j.succ ≤ R.lower j.succ ∧ R.lower j.succ ≤ R.upper j.succ ∧ R.upper j.succ ≤ B.upper j.succ at hn
      push_cast at ha
      split_ifs at hw <;> omega
  exact ⟨1, 2, by decide, hProper 0, hProper 1⟩

theorem separated_of_lateral_guard (G : BoundaryNativeRoomGeometry C mesh B F upper p backwards)
    {A : HalfOpenLatticeBox 3} {gap : ℤ}
    (h : F.SeparatedBy (tailLatticeBox A) (3 * (mesh : ℤ) + gap)) :
    (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).SeparatedBy A gap := by
  obtain ⟨j, hj | hj⟩ := h
  · have he := G.expansion j
    exact ⟨j.succ, Or.inl (by change F.upper j + (3 * (mesh : ℤ) + gap) ≤ A.lower j.succ at hj; omega)⟩
  · have he := G.expansion j
    exact ⟨j.succ, Or.inr (by change A.upper j.succ + (3 * (mesh : ℤ) + gap) ≤ F.lower j at hj; omega)⟩

theorem old_input_data (G : BoundaryNativeRoomGeometry C mesh B F upper p backwards)
    {n oldBound oldClear : ℕ} (old : Fin n → HalfOpenLatticeBox 3)
    (hOldNest : ∀ j, (old j).IsNestedIn B)
    (hFace : ∀ j, if upper then (old j).upper 0 = B.upper 0 else (old j).lower 0 = B.lower 0)
    (hWidth : ∀ j, (old j).upper 0 - (old j).lower 0 ≤ (oldBound : ℤ))
    (hLateral : ∀ j k, (oldClear : ℤ) ≤ (old j).lower k.succ - F.lower k ∧
      (oldClear : ℤ) ≤ F.upper k - (old j).upper k.succ)
    (hMesh : oldBound + oldClear ≤ mesh) :
    let start := boundaryNativeStart B mesh upper
    (∀ j, (old j).IsNestedIn (tailPrismBox start mesh (square mesh p))) ∧
    (∀ j, (old j).lower 0 = start ∨ (oldClear : ℤ) ≤ (old j).lower 0 - start) ∧
    (∀ j, (old j).upper 0 = start + (mesh : ℤ) ∨ (oldClear : ℤ) ≤ start + (mesh : ℤ) - (old j).upper 0) ∧
    (∀ j k, (oldClear : ℤ) ≤ (old j).lower k.succ - p k ∧
      (oldClear : ℤ) ≤ p k + (mesh : ℤ) - (old j).upper k.succ) := by
  intro start
  have hm := Int.ofNat_le.mpr hMesh
  push_cast at hm
  have hNorm (j : Fin n) :
      start ≤ (old j).lower 0 ∧ (old j).upper 0 ≤ start + (mesh : ℤ) ∧
      ((old j).lower 0 = start ∨ (oldClear : ℤ) ≤ (old j).lower 0 - start) ∧
      ((old j).upper 0 = start + (mesh : ℤ) ∨ (oldClear : ℤ) ≤ start + (mesh : ℤ) - (old j).upper 0) := by
    have hn := hOldNest j 0
    have hf := hFace j
    have hw := hWidth j
    cases upper <;> simp [start, boundaryNativeStart] at hf ⊢ <;> omega
  have hLat (j : Fin n) (k : Fin 2) : (oldClear : ℤ) ≤ (old j).lower k.succ - p k ∧
      (oldClear : ℤ) ≤ p k + (mesh : ℤ) - (old j).upper k.succ := by
    have hf := G.frame_inside k
    have hl := hLateral j k
    change p k ≤ F.lower k ∧ F.lower k ≤ F.upper k ∧ F.upper k ≤ p k + (mesh : ℤ) at hf
    omega
  refine ⟨?_, fun j => (hNorm j).2.2.1, fun j => (hNorm j).2.2.2, hLat⟩
  intro j k
  refine Fin.cases ?_ (fun k => ?_) k
  · change start ≤ (old j).lower 0 ∧ (old j).lower 0 ≤ (old j).upper 0 ∧ (old j).upper 0 ≤ start + (mesh : ℤ)
    exact ⟨(hNorm j).1, (hOldNest j 0).2.1, (hNorm j).2.1⟩
  · have hn := (hOldNest j k.succ).2.1
    have hl := hLat j k
    change p k ≤ (old j).lower k.succ ∧ (old j).lower k.succ ≤ (old j).upper k.succ ∧ (old j).upper k.succ ≤ p k + (mesh : ℤ)
    omega

end BoundaryNativeRoomGeometry

theorem boundaryNativeRooms_separated {C mesh : ℕ} {B : HalfOpenLatticeBox 3}
    {F H : HalfOpenLatticeBox 2} {up uq : Bool} {p q : Site 2} {bp bq : Bool}
    (G : BoundaryNativeRoomGeometry C mesh B F up p bp)
    (Hroom : BoundaryNativeRoomGeometry C mesh B H uq q bq) (gap : ℤ)
    (hTime : 2 * (mesh : ℤ) + gap ≤ B.upper 0 - B.lower 0)
    (hFrame : up = uq → F.SeparatedBy H (6 * (mesh : ℤ) + gap)) :
    (bidirectionalNativeRoom mesh p bp (boundaryNativeStart B mesh up) mesh).SeparatedBy
      (bidirectionalNativeRoom mesh q bq (boundaryNativeStart B mesh uq) mesh) gap := by
  by_cases h : up = uq
  · obtain ⟨j, hj | hj⟩ := hFrame h
    · have hp := G.expansion j
      have hq := Hroom.expansion j
      exact ⟨j.succ, Or.inl (by omega)⟩
    · have hp := G.expansion j
      have hq := Hroom.expansion j
      exact ⟨j.succ, Or.inr (by omega)⟩
  · refine ⟨0, ?_⟩
    cases up <;> cases uq <;> simp_all [bidirectionalNativeRoom, tailPrismBox, boundaryNativeStart] <;> omega

theorem exists_simultaneous_boundaryNativeRooms {ι : Type} (C mesh bound : ℕ) (hMeshPos : 0 < mesh)
    (B : HalfOpenLatticeBox 3) (F : ι → HalfOpenLatticeBox 2) (upper : ι → Bool)
    (hFrame : ∀ r, (F r).IsNestedIn (tailLatticeBox B))
    (hWidth : ∀ r j, (F r).upper j - (F r).lower j ≤ (bound : ℤ))
    (hMesh : bound + 8 * C ≤ mesh)
    (hLateral : ∀ j : Fin 2, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ B.upper j.succ - B.lower j.succ)
    (hMovie : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0)
    (hGuard : Pairwise fun r s => upper r = upper s → (F r).SeparatedBy (F s) (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1)) :
    ∃ (p : ι → Site 2) (backwards : ι → Bool),
      (∀ r, BoundaryNativeRoomGeometry C mesh B (F r) (upper r) (p r) (backwards r)) ∧
      (Pairwise fun r s =>
        (bidirectionalNativeRoom mesh (p r) (backwards r) (boundaryNativeStart B mesh (upper r)) mesh).SeparatedBy
          (bidirectionalNativeRoom mesh (p s) (backwards s) (boundaryNativeStart B mesh (upper s)) mesh) (6 * (C : ℤ) + 1)) ∧
      (∀ r, NonspanningTwo B
        (bidirectionalNativeRoom mesh (p r) (backwards r) (boundaryNativeStart B mesh (upper r)) mesh)) := by
  choose p backwards hG using fun r => exists_boundaryNativeRoomGeometry C mesh bound hMeshPos B (F r) (upper r)
    (hFrame r) (hWidth r) hMesh hLateral hMovie
  refine ⟨p, backwards, hG, ?_, fun r => (hG r).nonspanning hMeshPos hLateral⟩
  intro r s hrs
  apply boundaryNativeRooms_separated (hG r) (hG s) (6 * (C : ℤ) + 1)
  · push_cast at hMovie
    omega
  · simpa only [add_assoc] using hGuard hrs

end ContinuousRectangleTilings
