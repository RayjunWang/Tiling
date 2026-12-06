import Theorems.RectangleTilingsCapCollarPrimitives
import Theorems.RectangleTilingsCapCollarNormalMargins
import Theorems.RectangleTilingsCapForeignRunGeometry

/-! Actual bounded-column collars with late workspace and fixed
original physical thickness. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000

noncomputable section

namespace ContinuousRectangleTilings

open StationaryColumnCollar

theorem TwoAxisCondition.exists_boundedCapCollar_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (radius : ℤ) (hRadius : 0 ≤ radius)
    (pad : ℕ) :
    ∃ threshold : ℕ, 0 < threshold ∧
      ∀ (A F : HalfOpenLatticeBox 3) (movie : Fin 4) (start : ℤ) (height W margin : ℕ) (space : ℤ),
      F.IsNestedIn A → (∀ j, (threshold : ℤ) ≤ F.upper j - F.lower j) →
      (∀ j, F.upper j - F.lower j < A.upper j - A.lower j) →
      (∀ j, (F.lower j = A.lower j ∨ ((W + max margin pad : ℕ) : ℤ) ≤ F.lower j - A.lower j) ∧
        (F.upper j = A.upper j ∨ ((W + max margin pad : ℕ) : ℤ) ≤ A.upper j - F.upper j)) →
      (M : ℕ) ∣ W → threshold ≤ W → threshold ≤ height →
      0 ≤ space → space + 2 * radius + (M : ℤ) < (W : ℤ) →
      let E := ambientColumnCollar A F W
      F.IsNestedIn E ∧ E.IsNestedIn A ∧
      (∀ j, (W : ℤ) ≤ E.upper j - E.lower j) ∧
      (∀ j, F.lower j - E.lower j ≤ (W : ℤ) ∧ E.upper j - F.upper j ≤ (W : ℤ)) ∧
      (∀ j,
        (E.lower j = A.lower j ∨ (margin : ℤ) ≤ E.lower j - A.lower j) ∧
        (E.upper j = A.upper j ∨ (margin : ℤ) ≤ A.upper j - E.upper j)) ∧
      (∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn A → (∀ j, Q.lower j < Q.upper j) →
        Q.SeparatedBy E 0 → Q.SeparatedBy F space) ∧
      ∃ S : CapCollarPrimitives P M movie start height radius space E F,
        ∀ p, let j := S.normal p
          (S.box p).lower j ≥ A.lower j + (pad : ℤ) ∧ (S.box p).upper j + (pad : ℤ) ≤ A.upper j := by
  obtain ⟨cutoff, collars⟩ := hP.exists_capCollarPrimitives_four M hM radius hRadius
  let need := (2 * radius + (M : ℤ)).toNat + 1
  let threshold := max cutoff (max need (max 1 pad))
  have hOne : 1 ≤ threshold := (le_max_left 1 pad).trans ((le_max_right need _).trans (le_max_right _ _))
  have hNeed : need ≤ threshold := (le_max_left need _).trans (le_max_right _ _)
  have hPad : pad ≤ threshold := (le_max_right 1 pad).trans ((le_max_right need _).trans (le_max_right _ _))
  have hCut : cutoff ≤ threshold := le_max_left _ _
  refine ⟨threshold, lt_of_lt_of_le Nat.zero_lt_one hOne, ?_⟩
  intro A F movie start height W margin space hNest hInner hShort hFar hPer hW hHeight hSpace hWide E
  have hWpos : 0 < W := (lt_of_lt_of_le Nat.zero_lt_one hOne).trans_le hW
  have hFPos (j : Fin 3) : F.lower j < F.upper j := by
    have h := hInner j
    have h₁ : (1 : ℤ) ≤ threshold := Int.ofNat_le.mpr hOne
    omega
  have hNear (j : Fin 3) :
      (F.lower j = A.lower j ∨ (W : ℤ) ≤ F.lower j - A.lower j) ∧
      (F.upper j = A.upper j ∨ (W : ℤ) ≤ A.upper j - F.upper j) := by
    have h := hFar j
    push_cast at h
    have hNN := Int.natCast_nonneg (max margin pad)
    exact ⟨h.1.imp_right (fun h => by omega), h.2.imp_right (fun h => by omega)⟩
  obtain ⟨hInnerE, hEA, hGrow, hWidths, hFaces⟩ := ambientColumnCollar_spec A F W hWpos hNest hShort hNear
  have hWall (j : Fin 3) :
      (E.lower j = A.lower j ∨ (margin : ℤ) ≤ E.lower j - A.lower j) ∧
      (E.upper j = A.upper j ∨ (margin : ℤ) ≤ A.upper j - E.upper j) := by
    have h := hFar j
    have hh : (margin : ℤ) ≤ max margin pad := Int.ofNat_le.mpr (le_max_left _ _)
    have hr := hGrow j
    push_cast at h
    constructor
    · rcases h.1 with he | hb
      · exact Or.inl (by simp [E, ambientColumnCollar, he])
      · right
        change (margin : ℤ) ≤ (ambientColumnCollar A F W).lower j - A.lower j
        omega
    · rcases h.2 with he | hb
      · exact Or.inl (by simp [E, ambientColumnCollar, he])
      · right
        change (margin : ℤ) ≤ A.upper j - (ambientColumnCollar A F W).upper j
        omega
  have hSpaceGuard (Q : HalfOpenLatticeBox 3) (hQ : Q.IsNestedIn A)
      (hQP : ∀ j, Q.lower j < Q.upper j) (hD : Q.SeparatedBy E 0) : Q.SeparatedBy F space := by
    have h := outsideColumnCollar_box_separated (W := W) hQ hQP hFPos (by
      have hDis := hD.disjoint_finsetCells le_rfl
      apply Set.disjoint_left.mpr
      intro u hu hv
      exact Finset.disjoint_left.mp hDis ((Q.mem_finsetCells_iff u).mpr hu) ((E.mem_finsetCells_iff u).mpr hv))
    apply h.lower_gap
    have hMp : (0 : ℤ) ≤ (M : ℤ) := by positivity
    omega
  have hEW (j : Fin 3) : (W : ℤ) ≤ E.upper j - E.lower j := by
    have hSize := hShort j
    have hNested := hNest j
    by_cases hl : F.lower j = A.lower j <;> by_cases hu : F.upper j = A.upper j
    all_goals simp only [E, ambientColumnCollar, hl, hu, if_true, if_false] <;> omega
  have hNeed' : 2 * radius + (M : ℤ) < (threshold : ℤ) := by
    have h0 : (0 : ℤ) ≤ 2 * radius + (M : ℤ) := by positivity
    have h : (need : ℤ) ≤ threshold := Int.ofNat_le.mpr hNeed
    dsimp only [need] at h
    rw [Nat.cast_add, Int.toNat_of_nonneg h0] at h
    omega
  obtain ⟨S⟩ := collars E F W space movie start height hInnerE
    (fun j => (Int.ofNat_le.mpr hCut).trans (hInner j))
    (fun j => hNeed'.trans_le (hInner j)) hWidths hFaces hSpace hWide
    (Int.ofNat_le.mpr (hCut.trans hW)) (by exact_mod_cast hPer) (hCut.trans hHeight)
  refine ⟨hInnerE, hEA, hEW, (fun j => ⟨(hGrow j).2.1, (hGrow j).2.2.2⟩),
    hWall, hSpaceGuard, S, ?_⟩
  intro p j
  have hPadInner (k : Fin 3) : (pad : ℤ) ≤ F.upper k - F.lower k :=
    (Int.ofNat_le.mpr hPad).trans (hInner k)
  have hFarPad (k : Fin 3) :
      (F.lower k = A.lower k ∨ (W : ℤ) + (pad : ℤ) ≤ F.lower k - A.lower k) ∧
      (F.upper k = A.upper k ∨ (W : ℤ) + (pad : ℤ) ≤ A.upper k - F.upper k) := by
    have h := hFar k
    have hh : (pad : ℤ) ≤ max margin pad := Int.ofNat_le.mpr (le_max_right _ _)
    push_cast at h
    exact ⟨h.1.imp_right (fun h => by omega), h.2.imp_right (fun h => by omega)⟩
  have h := annularGridInterval_normal_margin W j (S.side p) (pad : ℤ)
    hNest hPadInner hFarPad (S.side_available p)
  let w := annularGridInterval E F j (some (S.side p))
  change A.lower j + (pad : ℤ) ≤ w.1 ∧ w.2 + (pad : ℤ) ≤ A.upper j at h
  have hS := S.normal_bounds p
  change (S.box p).lower j = w.1 ∧ (S.box p).upper j = w.2 at hS
  rwa [hS.1, hS.2]

end ContinuousRectangleTilings

