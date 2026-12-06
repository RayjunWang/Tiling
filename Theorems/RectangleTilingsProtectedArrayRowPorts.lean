import Theorems.RectangleTilingsLiteralMoviePorts

/-! Literal port inventories retaining protected widths and actual row sources. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem exists_protectedLiteralMoviePorts_of_rows {P : Finset (Box 4)} (M : ℕ+) (movie : Fin 4)
    (C upper bound totalBound : ℕ) (hC : 0 < C) (G : ℤ) (hG : 0 ≤ G)
    {κ : Type} [Fintype κ] (cut top : κ → ℤ) (U : κ → Finset (Site 3))
    (R : ∀ q, GroupedArrayTopExports P M movie upper bound (cut q) (top q) (U q))
    (face : ℤ) (hFace : ∀ q, top q = face)
    (hWidths : ∀ q t j, j ≠ (R q).normal t →
      (C : ℤ) ≤ ((R q).box t).upper j - ((R q).box t).lower j ∧
        ((R q).box t).upper j - ((R q).box t).lower j < (C : ℤ) + (M : ℤ))
    (hApart : Pairwise fun p q : Σ r : κ, Fin (R r).cover.count =>
      (projectedLatticeBox ((R p.1).box p.2) movie).SeparatedBy
        (projectedLatticeBox ((R q.1).box q.2) movie) G)
    (hCount : Fintype.card (Σ q : κ, Fin (R q).cover.count) ≤ totalBound) :
    ∃ S : LiteralMoviePorts M movie face (C + (M : ℕ)) totalBound true (Finset.univ.biUnion fun q => (R q).region),
    ∃ e : Fin S.count ≃ (Σ q : κ, Fin (R q).cover.count),
      (∀ j, S.box j = (R (e j).1).box (e j).2 ∧ S.normal j = (R (e j).1).normal (e j).2) ∧
      (∀ j k, k ≠ S.normal j → (C : ℤ) ≤ (S.box j).upper k - (S.box j).lower k ∧
        (S.box j).upper k - (S.box j).lower k < (C : ℤ) + (M : ℤ)) ∧
      Pairwise (fun j k => (projectedLatticeBox (S.box j) movie).SeparatedBy
        (projectedLatticeBox (S.box k) movie) G) := by
  let Index := Σ q : κ, Fin (R q).cover.count
  let e : Fin (Fintype.card Index) ≃ Index := (Fintype.equivFin Index).symm
  let box (j : Fin (Fintype.card Index)) := (R (e j).1).box (e j).2
  let normal (j : Fin (Fintype.card Index)) := (R (e j).1).normal (e j).2
  have hRead (q : κ) (j : Fin (R q).cover.count) (u : Site 4) (hu : u ∈ ((R q).box j).finsetCells) :
      movie.removeNth u ∈ (projectedLatticeBox ((R q).box j) movie).finsetCells := by
    apply (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mpr
    intro k
    exact (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hu (movie.succAbove k)
  let S : LiteralMoviePorts M movie face (C + (M : ℕ)) totalBound true
      (Finset.univ.biUnion fun q => (R q).region) := {
    count := Fintype.card Index
    count_le := hCount
    box := box
    normal := normal
    normal_ne j := (R (e j).1).normal_ne_movie (e j).2
    normal_pos := by
      intro j
      have hh := (R (e j).1).support (e j).2
      change (box j).lower (normal j) < (box j).upper (normal j)
      change (box j).lower (normal j) = _ ∧ (box j).upper (normal j) = _ ∧ _ at hh
      rw [hh.1, hh.2.1]
      exact ((R (e j).1).cover.geometry (e j).2).supportPositive
    periodic j := (R (e j).1).normal_period (e j).2
    transverse := by
      intro j k hk
      have hh := hWidths (e j).1 (e j).2 k hk
      exact ⟨lt_of_lt_of_le (by exact_mod_cast hC) hh.1, by simpa only [Nat.cast_add] using hh.2.le⟩
    on_face j := ((R (e j).1).support (e j).2).2.2.1.trans (hFace (e j).1)
    disjoint := by
      intro j k hn
      have hSep := hApart (fun he => hn (e.injective he))
      apply Finset.disjoint_left.mpr
      intro u hu hv
      exact Finset.disjoint_left.mp (hSep.disjoint_finsetCells hG)
        (hRead _ _ u hu) (hRead _ _ u hv)
    cover := by
      ext u
      constructor
      · intro hu
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨(e j).1, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨(e j).2, Finset.mem_univ _, hj⟩⟩
      · intro hu
        obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hu
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hq
        refine Finset.mem_biUnion.mpr ⟨e.symm ⟨q, j⟩, Finset.mem_univ _, ?_⟩
        change u ∈ ((R (e (e.symm ⟨q, j⟩)).1).box (e (e.symm ⟨q, j⟩)).2).finsetCells
        have hh := congrArg (fun y : Index => u ∈ ((R y.1).box y.2).finsetCells) (e.apply_symm_apply ⟨q, j⟩)
        exact hh.mpr hj }
  refine ⟨S, e, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro j k hk
    exact hWidths (e j).1 (e j).2 k hk
  · intro j k hn
    exact hApart (fun he => hn (e.injective he))

theorem projectedLatticeBox_reflect_movie (B : HalfOpenLatticeBox 4) (movie : Fin 4) (center : ℤ) :
    projectedLatticeBox (B.reflect movie center) movie = projectedLatticeBox B movie := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [projectedLatticeBox, Fin.removeNth, HalfOpenLatticeBox.reflect]

theorem LiteralMoviePorts.reflect_protected_widths {M : ℕ+} {movie : Fin 4} {face : ℤ}
    {C upper bound : ℕ} {cells : Finset (Site 4)} (S : LiteralMoviePorts M movie face upper bound true cells)
    (center G : ℤ)
    (hWidths : ∀ j k, k ≠ S.normal j → (C : ℤ) ≤ (S.box j).upper k - (S.box j).lower k ∧
      (S.box j).upper k - (S.box j).lower k < (C : ℤ) + (M : ℤ))
    (hApart : Pairwise fun j k => (projectedLatticeBox (S.box j) movie).SeparatedBy
      (projectedLatticeBox (S.box k) movie) G) :
    (∀ j k, k ≠ (S.reflect center).normal j →
      (C : ℤ) ≤ ((S.reflect center).box j).upper k - ((S.reflect center).box j).lower k ∧
      ((S.reflect center).box j).upper k - ((S.reflect center).box j).lower k < (C : ℤ) + (M : ℤ)) ∧
    Pairwise (fun j k => (projectedLatticeBox ((S.reflect center).box j) movie).SeparatedBy
      (projectedLatticeBox ((S.reflect center).box k) movie) G) := by
  constructor
  · intro j k hk
    have hh := hWidths j k hk
    change (C : ℤ) ≤ ((S.box j).reflect movie center).upper k - ((S.box j).reflect movie center).lower k ∧
      ((S.box j).reflect movie center).upper k - ((S.box j).reflect movie center).lower k < (C : ℤ) + (M : ℤ)
    by_cases he : k = movie
    · subst k
      simp only [HalfOpenLatticeBox.reflect, Function.update_self]
      constructor <;> omega
    · simpa only [LiteralMoviePorts.reflect, HalfOpenLatticeBox.reflect, Function.update_of_ne he] using hh
  · intro j k hn
    change (projectedLatticeBox ((S.box j).reflect movie center) movie).SeparatedBy
      (projectedLatticeBox ((S.box k).reflect movie center) movie) G
    simpa only [projectedLatticeBox_reflect_movie] using hApart hn

end ContinuousRectangleTilings.ProjectedArray
