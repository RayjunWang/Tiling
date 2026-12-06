import Theorems.RectangleTilingsPeriodicSourcePrimitiveSplit
import Theorems.RectangleTilingsFatFaceClearance

/-! Literal periodic splits keep wall contacts and protect every new endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

def HalfOpenLatticeBox.NormalWallMargins {d : ℕ} (R A : HalfOpenLatticeBox d) (normal : Fin d)
    (margin : ℕ) : Prop :=
  (R.lower normal = A.lower normal ∨ (margin : ℤ) ≤ R.lower normal - A.lower normal) ∧
  (R.upper normal = A.upper normal ∨ (margin : ℤ) ≤ A.upper normal - R.upper normal)

namespace PeriodicSourceSplit

theorem part_normalWallMargins {d : ℕ} {A B : HalfOpenLatticeBox d} {normal : Fin d}
    {M minimum buffer margin : ℕ} (Q : PeriodicSourceSplit A B normal M minimum buffer)
    (hA : B.IsNestedIn A) (hB : ∀ j, B.lower j < B.upper j) (hMin : 0 < minimum)
    (hMargin : margin ≤ minimum) (hWall : B.NormalWallMargins A normal margin)
    (s : Bool) (hs : s ∈ Q.sides) : (Q.part s).NormalWallMargins A normal margin := by
  have hPos (p : Bool) (hp : p ∈ Q.sides) (j : Fin d) : (Q.part p).lower j < (Q.part p).upper j := by
    by_cases hj : j = normal
    · subst j
      exact sub_pos.mp ((Int.natCast_pos.mpr hMin).trans_le (Q.normal_width p hp))
    · rw [(Q.transverse p hp j hj).1, (Q.transverse p hp j hj).2]
      exact hB j
  have hOrder (p q : Bool) (hp : p ∈ Q.sides) (hq : q ∈ Q.sides) (hn : p ≠ q) :
      (Q.part p).upper normal ≤ (Q.part q).lower normal ∨ (Q.part q).upper normal ≤ (Q.part p).lower normal := by
    have hDis : Disjoint (Q.part p).cells (Q.part q).cells := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact Finset.disjoint_left.mp (Q.disjoint hp hq hn)
        (((Q.part p).mem_finsetCells_iff x).mpr hx) (((Q.part q).mem_finsetCells_iff x).mpr hy)
    obtain ⟨j, hj | hj⟩ := HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint (hPos p hp) (hPos q hq) hDis
    · have hj' : j = normal := by
        by_contra h
        rw [(Q.transverse p hp j h).2, (Q.transverse q hq j h).1, add_zero] at hj
        exact (hB j).not_ge hj
      exact Or.inl (by simpa only [hj', add_zero] using hj)
    · have hj' : j = normal := by
        by_contra h
        rw [(Q.transverse q hq j h).2, (Q.transverse p hp j h).1, add_zero] at hj
        exact (hB j).not_ge hj
      exact Or.inr (by simpa only [hj', add_zero] using hj)
  have hlo : B.lower ∈ B.finsetCells := (B.mem_finsetCells_iff _).mpr fun j => ⟨le_rfl, hB j⟩
  let last (j : Fin d) := B.upper j - 1
  have hhi : last ∈ B.finsetCells := (B.mem_finsetCells_iff _).mpr fun j => by
    have hj := hB j
    dsimp only [last]
    omega
  rw [← Q.union_exact] at hlo hhi
  obtain ⟨p, hp, hplo⟩ := Finset.mem_biUnion.mp hlo
  obtain ⟨q, hq, hqhi⟩ := Finset.mem_biUnion.mp hhi
  have hp0 := ((Q.part p).mem_finsetCells_iff _).mp hplo normal
  have hq0 := ((Q.part q).mem_finsetCells_iff _).mp hqhi normal
  have heL : (Q.part p).lower normal = B.lower normal := le_antisymm hp0.1 (Q.nested p hp normal).1
  have heU : (Q.part q).upper normal = B.upper normal := by
    have h := (Q.nested q hq normal).2.2
    dsimp only [last] at hq0
    omega
  have hS := Q.nested s hs normal
  have hAmbient := hA normal
  have hm := Int.ofNat_le.mpr hMargin
  constructor
  · by_cases h : (Q.part s).lower normal = B.lower normal
    · rw [h]; exact hWall.1
    · have hne : p ≠ s := fun e => h (e ▸ heL)
      have hd := hOrder p s hp hs hne
      have hw := Q.normal_width p hp
      have hPositive := hPos s hs normal
      exact Or.inr (by rcases hd with hd | hd <;> omega)
  · by_cases h : (Q.part s).upper normal = B.upper normal
    · rw [h]; exact hWall.2
    · have hne : q ≠ s := fun e => h (e ▸ heU)
      have hd := hOrder q s hq hs hne
      have hw := Q.normal_width q hq
      have hPositive := hPos s hs normal
      exact Or.inr (by rcases hd with hd | hd <;> omega)

end PeriodicSourceSplit

/-- A primitive with a protected far end stays whole, even when its
normal width is only one period. When a split is needed, the interior
cut gains the requested wall clearance on both sides. -/
theorem HalfOpenLatticeBox.exists_periodicSourceWallSplit {d : ℕ} (A B : HalfOpenLatticeBox d)
    (normal : Fin d) (M minimum buffer : ℕ) (hM : 0 < M) (hBuffer : 0 < buffer)
    (hNested : B.IsNestedIn A) (hPos : ∀ j, B.lower j < B.upper j)
    (hMin : (minimum : ℤ) ≤ B.upper normal - B.lower normal)
    (hPeriod : (M : ℤ) ∣ B.upper normal - B.lower normal)
    (hWall : B.NormalWallMargins A normal buffer)
    (hRoom : 2 * (buffer : ℤ) + 2 * (max minimum buffer : ℤ) + (M : ℤ) ≤ A.upper normal - A.lower normal) :
    ∃ Q : PeriodicSourceSplit A B normal M minimum buffer,
      ∀ s ∈ Q.sides, (Q.part s).NormalWallMargins A normal buffer := by
  classical
  by_cases hFar : (buffer : ℤ) ≤ B.lower normal - A.lower normal ∨
      (buffer : ℤ) ≤ A.upper normal - B.upper normal
  · let Q : PeriodicSourceSplit A B normal M minimum buffer :=
      { sides := {false}
        part := fun _ => B
        nested := fun _ _ j => ⟨le_rfl, (hPos j).le, le_rfl⟩
        transverse := fun _ _ _ _ => ⟨rfl, rfl⟩
        normal_width := fun _ _ => hMin
        periodic := fun _ _ => hPeriod
        phase := fun _ _ => Int.ModEq.refl _
        far := fun _ _ => hFar
        union_exact := by simp
        disjoint := by
          intro s hs t ht hne
          exact (hne ((Finset.mem_singleton.mp hs).trans (Finset.mem_singleton.mp ht).symm)).elim }
    exact ⟨Q, fun _ _ => hWall⟩
  · let need := max minimum buffer
    have hNeed : (need : ℤ) ≤ B.upper normal - B.lower normal := by
      dsimp only [need]
      push Not at hFar
      have hNonneg : (0 : ℤ) ≤ max minimum buffer := Int.natCast_nonneg _
      have hM' : (0 : ℤ) < M := Int.natCast_pos.mpr hM
      omega
    have hRoom' : 2 * (buffer : ℤ) + 2 * (max need buffer : ℤ) + (M : ℤ) ≤
        A.upper normal - A.lower normal := by
      have hle : (buffer : ℤ) ≤ (need : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
      rw [max_eq_left hle]
      simpa only [need, Nat.cast_max] using hRoom
    obtain ⟨T⟩ := A.exists_periodicSourceSplit B normal M need buffer hM hBuffer hNested hNeed hPeriod hRoom'
    let Q : PeriodicSourceSplit A B normal M minimum buffer :=
      { sides := T.sides
        part := T.part
        nested := T.nested
        transverse := T.transverse
        normal_width := fun s hs => (Int.ofNat_le.mpr (le_max_left _ _)).trans (T.normal_width s hs)
        periodic := T.periodic
        phase := T.phase
        far := T.far
        union_exact := T.union_exact
        disjoint := T.disjoint }
    exact ⟨Q, T.part_normalWallMargins hNested hPos (hBuffer.trans_le (le_max_right _ _)) (le_max_right _ _) hWall⟩

end ContinuousRectangleTilings
