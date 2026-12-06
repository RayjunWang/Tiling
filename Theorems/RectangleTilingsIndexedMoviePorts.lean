import Theorems.RectangleTilingsLiteralMovieClipReadback

/-! Read a finite protected outlet family as a literal movie-port catalogue. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

theorem exists_literalMoviePorts_of_indexed {κ : Type*} [Fintype κ]
    (M : ℕ+) (movie : Fin 4) (face : ℤ) (upper bound : ℕ) (forward : Bool)
    (D : κ → HalfOpenLatticeBox 4) (normal : κ → Fin 4)
    (hCount : Fintype.card κ ≤ bound)
    (hNe : ∀ p, normal p ≠ movie)
    (hPos : ∀ p, (D p).lower (normal p) < (D p).upper (normal p))
    (hPeriod : ∀ p, (M : ℤ) ∣ (D p).upper (normal p) - (D p).lower (normal p))
    (hWidth : ∀ p j, j ≠ normal p → 0 < (D p).upper j - (D p).lower j ∧
      (D p).upper j - (D p).lower j ≤ (upper : ℤ))
    (hFace : ∀ p, (if forward then (D p).upper movie else (D p).lower movie) = face)
    (hApart : Pairwise fun p q => Disjoint (D p).finsetCells (D q).finsetCells) :
    let U := (Finset.univ : Finset κ).biUnion (fun p => (D p).finsetCells)
    ∃ S : LiteralMoviePorts M movie face upper bound forward U,
      ∃ e : Fin S.count ≃ κ, ∀ p, S.box p = D (e p) ∧ S.normal p = normal (e p) := by
  intro U
  let n := Fintype.card κ
  let e : Fin n ≃ κ := (Fintype.equivFin κ).symm
  let S : LiteralMoviePorts M movie face upper bound forward U := {
    count := n
    count_le := hCount
    box := D ∘ e
    normal := normal ∘ e
    normal_ne := fun p => hNe (e p)
    normal_pos := fun p => hPos (e p)
    periodic := fun p => hPeriod (e p)
    transverse := fun p j => hWidth (e p) j
    on_face := fun p => hFace (e p)
    disjoint := fun _ _ h => hApart (fun he => h (e.injective he))
    cover := by
      ext u
      simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨p, h⟩ => ⟨e p, h⟩, fun ⟨p, h⟩ => ⟨e.symm p, by simpa using h⟩⟩ }
  exact ⟨S, e, fun _ => ⟨rfl, rfl⟩⟩

end ContinuousRectangleTilings.ProjectedArray
