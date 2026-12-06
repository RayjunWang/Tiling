import Theorems.RectangleTilingsActualMovieBank
import Theorems.RectangleTilingsNativeForeignClearance

/-! Reserve three full-normal compartments before assigning individual
lane addresses. Increasing the number of addresses only widens the
compartments and does not add exterior chart obstacles. -/

set_option autoImplicit false
set_option maxHeartbeats 7100000
noncomputable section

namespace ContinuousRectangleTilings.PreselectedTransverseLanes

open scoped Classical

theorem exists_fineBank_in_compartments
    {τ κ : Type} [Fintype τ] {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
    {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {wide guard margin side : ℕ}
    (outerBank : PreselectedTransverseLanes mesh phase A (Finset.univ : Finset Unit) J O wide guard margin)
    (hSide : (mesh : ℕ) ∣ side)
    (hRoom : (Fintype.card τ + 1) * (side + (mesh : ℕ) * guard) ≤ wide) :
    ∃ L : PreselectedTransverseLanes mesh phase A (Finset.univ : Finset τ) J O side guard margin,
      ∀ p : τ × Fin 3, (L.box p).IsNestedIn (outerBank.box ((), p.2)) := by
  let e : τ ≃ Fin (Fintype.card τ) := Fintype.equivFin τ
  let pitch := side + (mesh : ℕ) * guard
  let offset (p : τ) := (e p).val * pitch
  let strip (n : Fin 3) := n.succAbove (0 : Fin 2)
  let house (n : Fin 3) := outerBank.box ((), n)
  let step (p : τ × Fin 3) (j : Fin 3) : ℕ := if j = strip p.2 then offset p.1 else 0
  let lower (p : τ × Fin 3) (j : Fin 3) := (house p.2).lower j + (step p j : ℤ)
  let fine (p : τ × Fin 3) : HalfOpenLatticeBox 3 :=
    ⟨lower p, fun j => if j = p.2 then (house p.2).upper j else lower p j + (side : ℤ)⟩
  have hStrip (n : Fin 3) : strip n ≠ n := Fin.succAbove_ne n 0
  have hPitch : (mesh : ℕ) ∣ pitch := dvd_add hSide (dvd_mul_right _ _)
  have hStep (p : τ × Fin 3) (j : Fin 3) : (mesh : ℕ) ∣ step p j := by
    by_cases h : j = strip p.2
    · simp only [step, if_pos h, offset]
      exact dvd_mul_of_dvd_right hPitch _
    · simp only [step, if_neg h, dvd_zero]
  have hSpace : side + guard ≤ pitch :=
    Nat.add_le_add_left (Nat.le_mul_of_pos_left guard mesh.pos) side
  have hLength (p : τ) : offset p + side ≤ wide := by
    have hSmall : side ≤ pitch := (Nat.le_add_right _ _).trans hSpace
    calc
      offset p + side ≤ ((e p).val + 1) * pitch := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_left hSmall _
      _ ≤ (Fintype.card τ + 1) * pitch :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right (e p).isLt.le 1)
      _ ≤ wide := hRoom
  have hFine (p : τ × Fin 3) : (fine p).IsNestedIn (house p.2) := by
    intro j
    by_cases hj : j = p.2
    · subst j
      have h := outerBank.nested ((), p.2) (Finset.mem_univ ()) p.2
      have hn := h.2.1
      have he : p.2 ≠ strip p.2 := (hStrip p.2).symm
      simpa only [fine, lower, step, if_neg he, if_pos rfl, Nat.cast_zero, add_zero] using
        (show (house p.2).lower p.2 ≤ (house p.2).lower p.2 ∧
          (house p.2).lower p.2 ≤ (house p.2).upper p.2 ∧
          (house p.2).upper p.2 ≤ (house p.2).upper p.2 from ⟨le_rfl, hn, le_rfl⟩)
    · have hs : step p j ≤ offset p.1 := by
        unfold step
        split <;> omega
      have hCast : (step p j : ℤ) + (side : ℤ) ≤ wide := by
        exact_mod_cast (Nat.add_le_add_right hs side).trans (hLength p.1)
      have hw := outerBank.transverse_width ((), p.2) (Finset.mem_univ ()) j hj
      have hN := Int.natCast_nonneg (step p j)
      have hS := Int.natCast_nonneg side
      simp only [fine, lower, if_neg hj]
      change (house p.2).lower j ≤ _ ∧ _ ≤ _ ∧ _ ≤ (house p.2).upper j
      change (house p.2).upper j - (house p.2).lower j = (wide : ℤ) at hw
      exact ⟨by omega, by omega, by omega⟩
  have hSpaceBetween {p q : τ} (h : (e p).val < (e q).val) :
      (offset p : ℤ) + (side : ℤ) + (guard : ℤ) ≤ (offset q : ℤ) := by
    have hn : offset p + side + guard ≤ offset q := by
      calc
        _ ≤ ((e p).val + 1) * pitch := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          exact Nat.add_le_add_left hSpace _
        _ ≤ (e q).val * pitch := Nat.mul_le_mul_right _ h
    exact_mod_cast hn
  let L : PreselectedTransverseLanes mesh phase A (Finset.univ : Finset τ) J O side guard margin := {
    box := fine
    nested := by
      intro p _ j
      obtain ⟨hl, _, hu⟩ := outerBank.nested ((), p.2) (Finset.mem_univ ()) j
      exact ⟨hl.trans (hFine p j).1, (hFine p j).2.1, (hFine p j).2.2.trans hu⟩
    normal_lower := by
      intro p _
      simpa only [fine, lower, step, if_neg (hStrip p.2).symm, Nat.cast_zero, add_zero, house] using
        outerBank.normal_lower ((), p.2) (Finset.mem_univ ())
    normal_upper := by
      intro p _
      simpa only [fine, if_pos rfl, house] using outerBank.normal_upper ((), p.2) (Finset.mem_univ ())
    transverse_width := by
      intro p _ j hj
      simp only [fine, if_neg hj, add_sub_cancel_left]
    transverse_phase := by
      intro p _ j hj
      have hOld := (outerBank.transverse_phase ((), p.2) (Finset.mem_univ ()) j hj).1
      have hZero : (step p j : ℤ) ≡ 0 [ZMOD (mesh : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr (hStep p j))
      have hSize : (side : ℤ) ≡ 0 [ZMOD (mesh : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hSide)
      have hLower : lower p j ≡ phase j [ZMOD (mesh : ℤ)] := by
        simpa only [lower, house, add_zero] using hOld.add hZero
      exact ⟨hLower, by simpa only [fine, if_neg hj, add_zero] using hLower.add hSize⟩
    transverse_margin := by
      intro p _ j hj
      obtain ⟨hl, hu⟩ := outerBank.transverse_margin ((), p.2) (Finset.mem_univ ()) j hj
      have hf := (hFine p j).2.2
      exact ⟨hl.trans (hFine p j).1, by change (house p.2).upper j + _ ≤ _ at hu; omega⟩
    clears_obstacles := by
      intro p _ q hq
      exact (outerBank.clears_obstacles ((), p.2) (Finset.mem_univ ()) q hq).mono_endpoints
        (fun j => ⟨(hFine p j).1, (hFine p j).2.2⟩)
    separated := by
      intro p _ q _ hne
      by_cases hn : p.2 = q.2
      · have hkeys : (e p.1).val ≠ (e q.1).val :=
          fun h => hne (Prod.ext (e.injective (Fin.ext h)) hn)
        let j := strip p.2
        have hpj : j ≠ p.2 := hStrip p.2
        have hjp : j = strip p.2 := rfl
        rcases lt_or_gt_of_ne hkeys with h | h
        · refine ⟨j, Or.inl ?_⟩
          have hs := hSpaceBetween h
          simp only [fine, lower, step, if_neg hpj, if_pos hjp, ← hn]
          omega
        · refine ⟨j, Or.inr ?_⟩
          have hs := hSpaceBetween h
          simp only [fine, lower, step, if_neg hpj, if_pos hjp, ← hn]
          omega
      · have hi (n : Fin 3) : ((), n) ∈ (Finset.univ : Finset Unit).product Finset.univ :=
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
        have h := outerBank.separated (hi p.2) (hi q.2)
          (fun he => hn (congrArg (fun t : Unit × Fin 3 => t.2) he))
        have hp := h.mono_endpoints (A := fine p) (fun j => ⟨(hFine p j).1, (hFine p j).2.2⟩)
        exact (hp.symm.mono_endpoints (A := fine q) (fun j => ⟨(hFine q j).1, (hFine q j).2.2⟩)).symm
  }
  exact ⟨L, hFine⟩

end ContinuousRectangleTilings.PreselectedTransverseLanes

namespace ContinuousRectangleTilings

theorem exists_uniform_movie_compartmentBank (mesh : ℕ+)
    (keyCount physicalCount side bound guard margin : ℕ) (hSide : (mesh : ℕ) ∣ side) :
    let compartmentSide := (keyCount + 1) * (side + (mesh : ℕ) * guard)
    ∃ wide : ℕ, 0 < wide ∧
    ∀ {ι τ : Type} [DecidableEq ι] [Fintype τ] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
      {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
      (W : ScheduledMovieRealization S) (room : HalfOpenLatticeBox 3) (phase : Site 3) (g0 B0 G : ℕ),
    Fintype.card τ ≤ keyCount → I.card ≤ physicalCount → max B0 W.expansion ≤ bound →
    (∀ j, room.upper j - room.lower j ≤ (bound : ℤ)) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    (∀ j, (wide : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) →
    ∃ outerBank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie)
      (Finset.univ : Finset Unit) (ScheduledMovieRealization.bankObstacleKeys I)
      (W.bankObstacle room) compartmentSide guard margin,
    ∃ fineBank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie)
      (Finset.univ : Finset τ) (ScheduledMovieRealization.bankObstacleKeys I)
      (W.bankObstacle room) side guard margin,
      ∀ p, (fineBank.box p).IsNestedIn (outerBank.box ((), p.2)) := by
  intro compartmentSide
  have hWideSide : (mesh : ℕ) ∣ compartmentSide :=
    dvd_mul_of_dvd_right (dvd_add hSide (dvd_mul_right _ _)) _
  obtain ⟨wide, hWide, build⟩ := exists_uniform_preselectedBank_forActualMovie mesh 1
    physicalCount compartmentSide bound guard margin hWideSide
  refine ⟨wide, hWide, ?_⟩
  intro ι τ _ _ P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK S
    W room phase g0 B0 G hKeys hCount hSize hRoom hGeom hLarge
  obtain ⟨outerBank⟩ := build W room phase (Finset.univ : Finset Unit) g0 B0 G
    (by simp) hCount hSize hRoom hGeom hLarge
  have hSlots : (Fintype.card τ + 1) * (side + (mesh : ℕ) * guard) ≤ compartmentSide :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hKeys _)
  obtain ⟨fineBank, hFine⟩ := outerBank.exists_fineBank_in_compartments hSide hSlots
  exact ⟨outerBank, fineBank, hFine⟩

end ContinuousRectangleTilings
