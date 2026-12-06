import Theorems.RectangleTilingsBoundaryRecoderSandwich

/-! The real boundary of a recoding layout consists of the original
complementary input and output clips, indexed with an explicit side tag. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.RecodingLayout

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
  {U : Finset (Site 4)} {S : LiteralMoviePorts M movie face upper bound forward U}
  {W : EventInterval} {B : HalfOpenLatticeBox 3} {κ : Type}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {minimum central gap margin : ℕ}
  (L : RecodingLayout S W B J obstacle minimum central gap margin)

noncomputable def boundaryClip : Fin S.count ⊕ Fin S.count → PeriodicMovieClip M movie :=
  Sum.elim L.inputClip L.outputClip

def boundaryInward {n : ℕ} (forward : Bool) : Fin n ⊕ Fin n → Bool :=
  Sum.elim (fun _ => forward) (fun _ => !forward)

theorem boundaryClip_face (p : Fin S.count ⊕ Fin S.count) :
    let C := L.boundaryClip p
    if boundaryInward (forward := forward) p then C.start = W.lower
      else C.start + (C.width : ℤ) = W.upper := by
  intro C
  cases p with
  | inl p =>
    cases forward
    · change W.upper - (L.before p : ℤ) + (L.before p : ℤ) = _
      ring
    · rfl
  | inr p =>
    cases forward
    · rfl
    · change W.upper - (L.after p : ℤ) + (L.after p : ℤ) = _
      ring

theorem boundaryClip_width (p : Fin S.count ⊕ Fin S.count) :
    minimum ≤ (L.boundaryClip p).width ∧ (L.boundaryClip p).width < minimum + (M : ℕ) := by
  cases p with
  | inl p => exact L.before_bounds p
  | inr p => exact L.after_bounds p

theorem boundaryClip_transverse
    (p : Fin S.count ⊕ Fin S.count) (j : Fin 3)
    (hj : j ≠ (L.boundaryClip p).normal) :
    ∃ q : Fin S.count, (L.boundaryClip p).normal = (S.asPeriodicMovieClip q).normal ∧
      (L.boundaryClip p).footprint.upper j - (L.boundaryClip p).footprint.lower j =
        (S.footprint q).upper j - (S.footprint q).lower j := by
  cases p with
  | inl p => exact ⟨p, rfl, rfl⟩
  | inr p =>
    refine ⟨p, rfl, ?_⟩
    change L.shift p j + (S.footprint p).upper j -
        (L.shift p j + (S.footprint p).lower j) = _
    rw [add_sub_add_left_eq_sub]

theorem boundaryClip_footprints_disjoint :
    Pairwise fun p q => Disjoint (L.boundaryClip p).footprint.finsetCells
      (L.boundaryClip q).footprint.finsetCells := by
  rintro (p | p) (q | q) hne
  · exact S.footprints_pairwiseDisjoint (fun h => hne (congrArg Sum.inl h))
  · exact (L.output_clear_sources q p).disjoint_finsetCells (Int.natCast_nonneg _) |>.symm
  · exact (L.output_clear_sources p q).disjoint_finsetCells (Int.natCast_nonneg _)
  · exact (L.output_separated (fun h => hne (congrArg Sum.inr h))).disjoint_finsetCells (Int.natCast_nonneg _)

theorem boundaryClip_union :
    (Finset.univ : Finset (Fin S.count ⊕ Fin S.count)).biUnion (fun p => (L.boundaryClip p).movieCells) =
      L.inputRegion ∪ L.outputRegion := by
  ext x
  simp only [inputRegion, outputRegion, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | inl p => exact Or.inl ⟨p, hp⟩
    | inr p => exact Or.inr ⟨p, hp⟩
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
    · exact ⟨Sum.inl p, hp⟩
    · exact ⟨Sum.inr p, hp⟩

theorem boundaryClip_footprints_in_free
    (foreign : Finset (Site 3)) (hMinimum : 0 < minimum)
    (hInside : L.inputRegion ∪ L.outputRegion ⊆ extrudedRegion movie W.lower W.width (B.finsetCells \ foreign))
    (p : Fin S.count ⊕ Fin S.count) :
    (L.boundaryClip p).footprint.finsetCells ⊆ B.finsetCells \ foreign := by
  intro x hx
  let C := L.boundaryClip p
  have hw : 0 < C.width := hMinimum.trans_le (L.boundaryClip_width p).1
  let u : Site 4 := movie.insertNth C.start x
  have hu : u ∈ C.movieCells := by
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    simp only [u, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    exact ⟨le_rfl, lt_add_of_pos_right _ (Int.ofNat_lt.mpr hw), hx⟩
  have hm : u ∈ L.inputRegion ∪ L.outputRegion := by
    rw [← L.boundaryClip_union]
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩
  simpa only [u, Fin.removeNth_insertNth] using ((mem_extrudedRegion _ _ _ _ _).mp (hInside hm)).2.2

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.RecodingLayout

