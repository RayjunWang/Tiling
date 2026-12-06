import Theorems.RectangleTilingsGroupedArrayStreams

/-! Literal oriented intervals for the outgoing array streams. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

/-- Finite rectangular outlets through one movie face. Each carries
its own non-movie periodic normal interval. -/
structure LiteralMoviePorts (M : ℕ+) (movie : Fin 4) (face : ℤ) (upper bound : ℕ)
    (forward : Bool) (cells : Finset (Site 4)) where
  count : ℕ
  count_le : count ≤ bound
  box : Fin count → HalfOpenLatticeBox 4
  normal : Fin count → Fin 4
  normal_ne : ∀ j, normal j ≠ movie
  normal_pos : ∀ j, (box j).lower (normal j) < (box j).upper (normal j)
  periodic : ∀ j, (M : ℤ) ∣ (box j).upper (normal j) - (box j).lower (normal j)
  transverse : ∀ j k, k ≠ normal j → 0 < (box j).upper k - (box j).lower k ∧
    (box j).upper k - (box j).lower k ≤ (upper : ℤ)
  on_face : ∀ j, (if forward then (box j).upper movie else (box j).lower movie) = face
  disjoint : Pairwise (fun j k => Disjoint (box j).finsetCells (box k).finsetCells)
  cover : (Finset.univ : Finset (Fin count)).biUnion (fun j => (box j).finsetCells) = cells

namespace LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {cut top : ℤ} {upper bound : ℕ} {base : Finset (Site 3)}

def ofTopExports (R : GroupedArrayTopExports P M movie upper bound cut top base) :
    LiteralMoviePorts M movie top upper bound true R.region where
  count := R.cover.count
  count_le := R.cover.count_le
  box := R.box
  normal := R.normal
  normal_ne := R.normal_ne_movie
  normal_pos := by
    intro j
    have h := R.support j
    change _ < _
    change (R.box j).lower (R.normal j) = _ ∧ (R.box j).upper (R.normal j) = _ ∧ _ at h
    rw [h.1, h.2.1]
    exact (R.cover.geometry j).supportPositive
  periodic := R.normal_period
  transverse := fun j k h => (R.support j).2.2.2 k h
  on_face := fun j => (R.support j).2.2.1
  disjoint := R.disjoint
  cover := rfl

def empty (M : ℕ+) (movie : Fin 4) (face : ℤ) (upper bound : ℕ) (forward : Bool) :
    LiteralMoviePorts M movie face upper bound forward ∅ where
  count := 0
  count_le := Nat.zero_le _
  box := Fin.elim0
  normal := Fin.elim0
  normal_ne := fun j => Fin.elim0 j
  normal_pos := fun j => Fin.elim0 j
  periodic := fun j => Fin.elim0 j
  transverse := fun j => Fin.elim0 j
  on_face := fun j => Fin.elim0 j
  disjoint := fun j => Fin.elim0 j
  cover := by simp

def reflect {U : Finset (Site 4)} (S : LiteralMoviePorts M movie top upper bound true U) (c : ℤ) :
    LiteralMoviePorts M movie (c - top) upper bound false (reflectRegion movie c U) where
  count := S.count
  count_le := S.count_le
  box := fun j => (S.box j).reflect movie c
  normal := S.normal
  normal_ne := S.normal_ne
  normal_pos := by
    intro j
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne (S.normal_ne j)] using S.normal_pos j
  periodic := by
    intro j
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne (S.normal_ne j)] using S.periodic j
  transverse := by
    intro j k hk
    by_cases h : k = movie
    · subst k
      have hWidth := S.transverse j movie hk
      simp only [HalfOpenLatticeBox.reflect, Function.update_self]
      constructor <;> omega
    · simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne h] using S.transverse j k hk
  on_face := by
    intro j
    have h : (S.box j).upper movie = top := S.on_face j
    simp [HalfOpenLatticeBox.reflect, h]
  disjoint := by
    intro j k h
    rw [← reflectRegion_box, ← reflectRegion_box]
    exact reflectRegion_disjoint movie c (S.disjoint h)
  cover := by
    calc
      _ = Finset.univ.biUnion (fun j => reflectRegion movie c (S.box j).finsetCells) :=
        Finset.biUnion_congr rfl (fun j _ => (reflectRegion_box (S.box j) movie c).symm)
      _ = reflectRegion movie c (Finset.univ.biUnion fun j => (S.box j).finsetCells) :=
        (reflectRegion_biUnion movie c _ _).symm
      _ = _ := congrArg (reflectRegion movie c) S.cover

end LiteralMoviePorts
end ContinuousRectangleTilings.ProjectedArray

