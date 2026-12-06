import Theorems.RectangleTilingsAuxiliaryNormalWallSplit

/-! Refine normal outlets after the final collector grid is selected.
Early wall contacts remain literal, and each primitive produces at most
two same-phase pieces regardless of the requested late far distance. -/

set_option autoImplicit false
set_option maxHeartbeats 9200000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.exists_periodicSourceWallSplit_splitMargins {d : ℕ}
    (A B : HalfOpenLatticeBox d) (normal : Fin d) (M minimum wall far : ℕ)
    (hM : 0 < M) (hFarPos : 0 < far)
    (hNested : B.IsNestedIn A) (hPos : ∀ j, B.lower j < B.upper j)
    (hMin : (minimum : ℤ) ≤ B.upper normal - B.lower normal)
    (hPeriod : (M : ℤ) ∣ B.upper normal - B.lower normal)
    (hWall : B.NormalWallMargins A normal wall)
    (hRoom : 2 * (far : ℤ) + 2 * ((max (max minimum wall) far : ℕ) : ℤ) + (M : ℤ) ≤
      A.upper normal - A.lower normal) :
    ∃ Q : PeriodicSourceSplit A B normal M minimum far,
      ∀ s ∈ Q.sides, (Q.part s).NormalWallMargins A normal wall := by
  classical
  by_cases hFar : (far : ℤ) ≤ B.lower normal - A.lower normal ∨
      (far : ℤ) ≤ A.upper normal - B.upper normal
  · let Q : PeriodicSourceSplit A B normal M minimum far :=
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
  · let need := max (max minimum wall) far
    have hNeed : (need : ℤ) ≤ B.upper normal - B.lower normal := by
      push Not at hFar
      have hRoom' : 2 * (far : ℤ) + 2 * (need : ℤ) + (M : ℤ) ≤ A.upper normal - A.lower normal := hRoom
      have hn := Int.natCast_nonneg need
      have hm := Int.natCast_pos.mpr hM
      omega
    have hRoom' : 2 * (far : ℤ) + 2 * (max need far : ℤ) + (M : ℤ) ≤
        A.upper normal - A.lower normal := by
      rw [max_eq_left (Int.ofNat_le.mpr (show far ≤ need from le_max_right _ _))]
      exact hRoom
    obtain ⟨T⟩ := A.exists_periodicSourceSplit B normal M need far hM hFarPos hNested hNeed hPeriod hRoom'
    let Q : PeriodicSourceSplit A B normal M minimum far :=
      { sides := T.sides
        part := T.part
        nested := T.nested
        transverse := T.transverse
        normal_width := fun s hs => (Int.ofNat_le.mpr ((le_max_left _ _).trans (le_max_left _ _))).trans (T.normal_width s hs)
        periodic := T.periodic
        phase := T.phase
        far := T.far
        union_exact := T.union_exact
        disjoint := T.disjoint }
    exact ⟨Q, T.part_normalWallMargins hNested hPos (hFarPos.trans_le (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_left _ _)) hWall⟩

end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover

theorem exists_wallSplit_with_indexed_minimum_splitMargins {M transverse bound wall far : ℕ} {U : Finset (Site 3)}
    (C : AuxiliaryBasePrimitiveCover M transverse bound U) (A : HalfOpenLatticeBox 3)
    (minimum : Fin C.count → ℕ)
    (hM : 0 < M) (hTransverse : 0 < transverse) (hMinimum : ∀ p, 0 < minimum p) (hFarPos : 0 < far)
    (hNormal : ∀ p, (minimum p : ℤ) ≤ (C.box p).upper (C.normal p) - (C.box p).lower (C.normal p))
    (hAmbient : U ⊆ A.finsetCells)
    (hRoom : ∀ p, let j := C.normal p
      2 * (far : ℤ) + 2 * ((max (max (minimum p) wall) far : ℕ) : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j)
    (hWall : ∀ p, (C.box p).NormalWallMargins A (C.normal p) wall) :
    ∃ D : AuxiliaryBasePrimitiveCover M transverse (2 * bound) U,
      ∃ origin : Fin D.count → Fin C.count,
        (∀ q, D.normal q = C.normal (origin q) ∧ (D.box q).IsNestedIn (C.box (origin q)) ∧
          (D.box q).lower (D.normal q) ≡ (C.box (origin q)).lower (D.normal q) [ZMOD (M : ℤ)]) ∧
        (∀ q, (D.box q).NormalWallMargins A (D.normal q) wall) ∧
        (∀ q, (minimum (origin q) : ℤ) ≤ (D.box q).upper (D.normal q) - (D.box q).lower (D.normal q)) ∧
        ∀ q, (far : ℤ) ≤ (D.box q).lower (D.normal q) - A.lower (D.normal q) ∨
          (far : ℤ) ≤ A.upper (D.normal q) - (D.box q).upper (D.normal q) := by
  classical
  have hPos (p : Fin C.count) (j : Fin 3) : (C.box p).lower j < (C.box p).upper j := by
    by_cases hj : j = C.normal p
    · subst j
      exact (C.geometry p).supportPositive
    · exact sub_pos.mp ((Int.natCast_pos.mpr hTransverse).trans_le ((C.geometry p).transverseFat j hj))
  have hSub (p : Fin C.count) : (C.box p).finsetCells ⊆ U := by
    intro x hx
    have h : x ∈ Finset.univ.biUnion (fun q => (C.box q).finsetCells) :=
      Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩
    rwa [C.cover] at h
  have hNest (p : Fin C.count) : (C.box p).IsNestedIn A := fun j => by
    obtain ⟨hl, hu⟩ := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset (hPos p) ((hSub p).trans hAmbient) j
    exact ⟨hl, (hPos p j).le, hu⟩
  choose S hL using fun p : Fin C.count => A.exists_periodicSourceWallSplit_splitMargins (C.box p) (C.normal p) M (minimum p) wall far hM hFarPos
    (hNest p) (hPos p) (hNormal p) (C.geometry p).supportPeriod (hWall p) (hRoom p)
  let K := Σ p : Fin C.count, ↥(S p).sides
  let e : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  let B (q : K) := (S q.1).part q.2.val
  let N (q : K) := C.normal q.1
  have hCount : Fintype.card K ≤ 2 * bound := by
    change Fintype.card (Σ p : Fin C.count, ↥(S p).sides) ≤ 2 * bound
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Fin C.count, 2 := Finset.sum_le_sum fun p _ => by simpa only [Fintype.card_coe] using (S p).card_le_two
      _ = 2 * C.count := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left 2 C.count_le
  have hDisj : Pairwise fun q r : K => Disjoint (B q).finsetCells (B r).finsetCells := by
    rintro ⟨p, s⟩ ⟨q, t⟩ h
    by_cases he : p = q
    · subst q
      exact (S p).disjoint s.property t.property (fun he => h (congrArg (Sigma.mk p) (Subtype.ext he)))
    · exact (C.disjoint he).mono ((S p).nested s.val s.property).finsetCells_subset
        ((S q).nested t.val t.property).finsetCells_subset
  have hCover : Finset.univ.biUnion (fun q => (B (e q)).finsetCells) = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hx
      exact hSub (e q).1 (((S (e q).1).nested (e q).2.val (e q).2.property).finsetCells_subset hq)
    · intro hx
      rw [← C.cover] at hx
      obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
      rw [← (S p).union_exact] at hp
      obtain ⟨s, hs, hmem⟩ := Finset.mem_biUnion.mp hp
      refine Finset.mem_biUnion.mpr ⟨e.symm ⟨p, ⟨s, hs⟩⟩, Finset.mem_univ _, ?_⟩
      rw [e.apply_symm_apply]
      exact hmem
  let D : AuxiliaryBasePrimitiveCover M transverse (2 * bound) U :=
    { count := Fintype.card K
      count_le := hCount
      box := B ∘ e
      normal := N ∘ e
      geometry := fun q => by
        let k := e q
        let t := (S k.1)
        refine ⟨sub_pos.mp ((Int.natCast_pos.mpr (hMinimum k.1)).trans_le (t.normal_width k.2.val k.2.property)),
          t.periodic k.2.val k.2.property, ?_⟩
        intro j hj
        change j ≠ C.normal k.1 at hj
        change (transverse : ℤ) ≤ (t.part k.2.val).upper j - (t.part k.2.val).lower j
        rw [(t.transverse k.2.val k.2.property j hj).1, (t.transverse k.2.val k.2.property j hj).2]
        exact (C.geometry k.1).transverseFat j hj
      disjoint := fun _ _ h => hDisj (fun he => h (e.injective he))
      cover := hCover }
  refine ⟨D, fun q => (e q).1, ?_, ?_, ?_, ?_⟩
  · intro q
    exact ⟨rfl, (S (e q).1).nested (e q).2.val (e q).2.property, (S (e q).1).phase (e q).2.val (e q).2.property⟩
  · intro q
    exact hL (e q).1 (e q).2.val (e q).2.property
  · intro q
    exact (S (e q).1).normal_width (e q).2.val (e q).2.property
  · intro q
    exact (S (e q).1).far (e q).2.val (e q).2.property

theorem exists_wallSplit_with_contactWidth_splitMargins {M transverse bound wall far : ℕ} {U : Finset (Site 3)}
    (C : AuxiliaryBasePrimitiveCover M transverse bound U) (A : HalfOpenLatticeBox 3)
    (hM : 0 < M) (hTransverse : 0 < transverse) (hWallPos : 0 < wall) (hFarPos : 0 < far)
    (hAmbient : U ⊆ A.finsetCells)
    (hRoom : ∀ j, 2 * (far : ℤ) + 2 * ((max wall far : ℕ) : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j)
    (hWall : ∀ p, (C.box p).NormalWallMargins A (C.normal p) wall)
    (hContact : ∀ p, (C.box p).NormalContactWidth A (C.normal p) wall) :
    ∃ D : AuxiliaryBasePrimitiveCover M transverse (2 * bound) U,
      ∃ origin : Fin D.count → Fin C.count,
        (∀ q, D.normal q = C.normal (origin q) ∧ (D.box q).IsNestedIn (C.box (origin q)) ∧
          (D.box q).lower (D.normal q) ≡ (C.box (origin q)).lower (D.normal q) [ZMOD (M : ℤ)]) ∧
        (∀ q, (D.box q).NormalWallMargins A (D.normal q) wall) ∧
        (∀ q, (far : ℤ) ≤ (D.box q).lower (D.normal q) - A.lower (D.normal q) ∨
          (far : ℤ) ≤ A.upper (D.normal q) - (D.box q).upper (D.normal q)) ∧
        ∀ q, (D.box q).NormalContactWidth A (D.normal q) wall := by
  classical
  let contact (p : Fin C.count) :=
    (C.box p).lower (C.normal p) = A.lower (C.normal p) ∨ (C.box p).upper (C.normal p) = A.upper (C.normal p)
  let minimum (p : Fin C.count) := if contact p then wall else 1
  have hMinPos (p : Fin C.count) : 0 < minimum p := by
    by_cases hp : contact p <;> simp [minimum, hp, hWallPos]
  have hMin (p : Fin C.count) : minimum p ≤ wall := by
    by_cases hp : contact p
    · exact (if_pos hp).le
    · exact (if_neg hp).trans_le (Nat.succ_le_of_lt hWallPos)
  have hNormal (p : Fin C.count) : (minimum p : ℤ) ≤ (C.box p).upper (C.normal p) - (C.box p).lower (C.normal p) := by
    by_cases hp : contact p
    · rw [show minimum p = wall from if_pos hp]
      exact hContact p hp
    · have h := (C.geometry p).supportPositive
      rw [show minimum p = 1 from if_neg hp]
      omega
  have hRoom' (p : Fin C.count) : let j := C.normal p
      2 * (far : ℤ) + 2 * ((max (max (minimum p) wall) far : ℕ) : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j := by
    dsimp only
    rw [max_eq_right (hMin p)]
    exact hRoom (C.normal p)
  obtain ⟨D, origin, hOrigin, hMargins, hWidths, hFar⟩ :=
    C.exists_wallSplit_with_indexed_minimum_splitMargins A minimum hM hTransverse hMinPos hFarPos hNormal hAmbient hRoom' hWall
  refine ⟨D, origin, hOrigin, hMargins, hFar, fun q hc => ?_⟩
  obtain ⟨hnormal, hNest, _⟩ := hOrigin q
  have h₁ := (hNest (D.normal q)).1
  have h₂ := (hNest (D.normal q)).2.2
  obtain ⟨hl, hu⟩ := hWall (origin q)
  rw [← hnormal] at hl hu
  have hp : contact (origin q) := by
    change (C.box (origin q)).lower (C.normal (origin q)) = A.lower (C.normal (origin q)) ∨
      (C.box (origin q)).upper (C.normal (origin q)) = A.upper (C.normal (origin q))
    rw [← hnormal]
    have hBp := Int.natCast_pos.mpr hWallPos
    rcases hc with h | h
    · rcases hl with hl | hl
      · exact Or.inl hl
      · exfalso
        omega
    · rcases hu with hu | hu
      · exact Or.inr hu
      · exfalso
        omega
  have h := hWidths q
  rwa [show minimum (origin q) = wall from if_pos hp] at h

end ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover
