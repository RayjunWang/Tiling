import Theorems.RectangleTilingsWholeNativeSpineFineGrid
import Theorems.RectangleTilingsCollectorOuterBaseSliceExterior
import Theorems.RectangleTilingsPrivateCollectorCharge

/-! The actual spine primitives are phased inside the central slab. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes TerminalEscapePartition

theorem SelectedPlacement.selectedSpineCells_normal_phases {κ ι : Type} [Fintype κ]
    {mesh : ℕ+} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K mesh width mesh gap margin length q y level spineY)
    (A : HalfOpenLatticeBox 3) (M : ℕ) (hM : M ∣ (mesh : ℕ)) (hPhase : phase ≡ lower [ZMOD (M : ℤ)])
    (left right : ℤ) (hL : B.lower 0 ≤ left) (hR : right ≤ B.upper 0)
    (hB : B.IsNestedIn (tailLatticeBox A)) (hSpan : (mesh : ℤ) ≤ right - left)
    (hHeight : ∀ i, (mesh : ℕ) ≤ height i) (hLength : (mesh : ℕ) ≤ length) (hGap : (mesh : ℕ) ≤ gap)
    (hSource : ∀ i, lower ≤ start i ∧ start i + (height i : ℤ) ≤ upper)
    (hSourcePhase : ∀ i, start i ≡ phase [ZMOD (M : ℤ)] ∧ start i + (height i : ℤ) ≡ phase [ZMOD (M : ℤ)])
    (hLive : ∀ i v, v ∈ live mesh (T i) (q i) (y i) → ∀ j,
      (mesh : ℤ) ≤ (primitive mesh (T i) (q i) (y i) v).upper j - (primitive mesh (T i) (q i) (y i) v).lower j)
    (hRange : ∀ u ∈ arena mesh T q y start height level length left right spineY, lower ≤ u 0 ∧ u 0 < upper) :
    let C := cell mesh T q y start height level length left right spineY
    ∀ v, (C v).IsNestedIn (A.axisSlab 0 lower upper) ∧
      (C v).lower 0 ≡ lower [ZMOD (M : ℤ)] ∧ (C v).upper 0 ≡ lower [ZMOD (M : ℤ)] := by
  intro C v
  have hh : (mesh : ℤ) ≤ gap := Int.ofNat_le.mpr hGap
  have hY (i : κ) : q i 1 + (mesh : ℤ) + mesh ≤ spineY ∨
      spineY + (mesh : ℤ) + mesh ≤ q i 1 := (S.spineColumns i).imp (by intro h; omega) (by intro h; omega)
  have hFat (j : Fin 3) : (mesh : ℤ) ≤ (C v).upper j - (C v).lower j := by
    cases v with
    | inl p =>
      refine Fin.cases ?_ (fun k => ?_) j
      · change (mesh : ℤ) ≤ start p.1 + (height p.1 : ℤ) - start p.1
        simpa only [add_sub_cancel_left] using Int.ofNat_le.mpr (hHeight p.1)
      · exact hLive p.1 p.2.val (Finset.mem_erase.mp p.2.property).2 k
    | inr p =>
      exact PrivateColumnComb.cells_fat mesh q (columnStart start level) (columnHeight start height level length)
        level length left right spineY hLength (column_contains_common start height level length) hSpan hY p j
  have hNested : (C v).IsNestedIn (A.axisSlab 0 lower upper) := by
    apply HalfOpenLatticeBox.isNestedIn_of_nonempty_box_subset
      (fun j => sub_pos.mp ((Int.natCast_pos.mpr mesh.pos).trans_le (hFat j)))
    intro u hu
    have hA : u ∈ arena mesh T q y start height level length left right spineY :=
      Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hu⟩
    obtain ⟨hlo, hhi⟩ := hRange u hA
    let p : Site 2 := fun j => u j.succ
    have he : liftSite (u 0) p = u := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    have hp : p ∈ B.cells := S.arena_slice_inside_base left right hL hR (u 0) (he.symm ▸ hA)
    have hTail := hB.finsetCells_subset ((B.mem_finsetCells_iff p).mpr hp)
    have huTail := ((tailLatticeBox A).mem_finsetCells_iff p).mp hTail
    refine (A.mem_axisSlab_finsetCells 0 lower upper u).mpr ⟨hlo, hhi, ?_⟩
    intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    exact huTail k
  have hPh := cell_clipped_normal_phases M mesh T q y start height level length left right spineY
    lower upper phase
    (fun i => by simpa only [max_eq_right (hSource i).1, min_eq_right (hSource i).2] using hSourcePhase i)
    (by have h := S.commonLower; omega) (by have h := S.commonUpper; omega)
    (S.commonPhase.of_dvd (Int.natCast_dvd_natCast.mpr hM))
    (S.commonEndPhase.of_dvd (Int.natCast_dvd_natCast.mpr hM)) v
  have hn := hNested 0
  change lower ≤ (C v).lower 0 ∧ (C v).lower 0 ≤ (C v).upper 0 ∧ (C v).upper 0 ≤ upper at hn
  rw [max_eq_right hn.1, min_eq_right hn.2.2] at hPh
  exact ⟨hNested, hPh.1.trans hPhase, hPh.2.trans hPhase⟩

end ContinuousRectangleTilings.PrivateWrapper

