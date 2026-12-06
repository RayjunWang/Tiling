import Theorems.RectangleTilingsIndexedMoviePorts

/-! Read back a protected indexed family without changing any outlet. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

theorem exists_literalTopPorts_of_protectedBoxes {κ : Type*} [Fintype κ]
    (M : ℕ+) (movie : Fin 4) (face : ℤ) (C bound : ℕ) (hC : 0 < C)
    (D : κ → HalfOpenLatticeBox 4) (normal : κ → Fin 4) (guard : ℤ) (hGuard : 0 ≤ guard)
    (hCount : Fintype.card κ ≤ bound)
    (hNe : ∀ p, normal p ≠ movie)
    (hPos : ∀ p, (D p).lower (normal p) < (D p).upper (normal p))
    (hPeriod : ∀ p, (M : ℤ) ∣ (D p).upper (normal p) - (D p).lower (normal p))
    (hWidth : ∀ p j, j ≠ normal p → (C : ℤ) ≤ (D p).upper j - (D p).lower j ∧
      (D p).upper j - (D p).lower j < (C : ℤ) + (M : ℤ))
    (hFace : ∀ p, (D p).upper movie = face)
    (hSep : Pairwise fun p q => (projectedLatticeBox (D p) movie).SeparatedBy
      (projectedLatticeBox (D q) movie) guard) :
    let U := Finset.univ.biUnion (fun p => (D p).finsetCells)
    ∃ S : LiteralMoviePorts M movie face (C + (M : ℕ)) bound true U,
      (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j) ∧
      Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
      ∃ e : Fin S.count ≃ κ, ∀ p, S.box p = D (e p) ∧ S.normal p = normal (e p) := by
  intro U
  have hApart : Pairwise fun p q => Disjoint (D p).finsetCells (D q).finsetCells := by
    intro p q hpq
    obtain ⟨j, hj⟩ := hSep hpq
    have hg : (D p).SeparatedBy (D q) guard := ⟨movie.succAbove j, hj⟩
    exact hg.disjoint_finsetCells hGuard
  obtain ⟨S, e, he⟩ := exists_literalMoviePorts_of_indexed M movie face (C + (M : ℕ)) bound true
    D normal hCount hNe hPos hPeriod
    (fun p j hj => by
      have h := hWidth p j hj
      exact ⟨(Int.ofNat_lt.mpr hC).trans_le h.1, by simpa only [Nat.cast_add] using h.2.le⟩)
    (fun p => hFace p) hApart
  refine ⟨S, ?_, ?_, e, he⟩
  · intro p j hj
    rw [(he p).1]
    exact (hWidth (e p) j (by simpa only [(he p).2] using hj)).1
  · intro p q hpq
    change (projectedLatticeBox (S.box p) movie).SeparatedBy (projectedLatticeBox (S.box q) movie) guard
    rw [(he p).1, (he q).1]
    exact hSep (fun h => hpq (e.injective h))

end ContinuousRectangleTilings.ProjectedArray

