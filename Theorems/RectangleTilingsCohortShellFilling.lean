import Theorems.RectangleTilingsCohortCoreCover

/-! Positive projected tiling on the regular protected shell. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

private theorem roomStrip_exactWidth (T : ℕ) (p : Site 3) (j : Fin 3) (c : Option Bool) :
    (annularGridInterval (placedGridRoom T p) (placedGridCore T p) j c).2 -
      (annularGridInterval (placedGridRoom T p) (placedGridCore T p) j c).1 = (T : ℤ) := by
  cases c with
  | none => simp only [annularGridInterval, placedGridCore]; omega
  | some b => cases b <;> simp only [annularGridInterval, placedGridRoom, placedGridCore] <;> omega

private theorem linkStrip_exactWidth {V E : Type} (S : RectilinearNetworkSkeleton V E)
    (T : ℕ) (e : E) (j : Fin 3) (hj : j ≠ S.axis e) (c : Option Bool) :
    (annularGridInterval (S.placedLink T e) (S.placedLinkCore T e) j c).2 -
      (annularGridInterval (S.placedLink T e) (S.placedLinkCore T e) j c).1 = (T : ℤ) := by
  have h := roomStrip_exactWidth T (S.site (S.left e)) j c
  cases c with
  | none =>
    simpa only [annularGridInterval, placedLinkCore, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
      placedRoomCore] using h
  | some b =>
    cases b <;>
      simpa only [annularGridInterval, placedLinkCore, placedLink, HalfOpenLatticeBox.axisSlab,
        Function.update_of_ne hj, placedRoom, placedRoomCore] using h

/-- Every retained strip of a regular room has exact width T, and
every transverse retained strip of a regular link has exact width T.
Opening additional terminal arms does not alter these facts. -/
def RectilinearNetworkSkeleton.shellCohortCoreCover {V E : Type} [Fintype V] [Fintype E]
    (S : RectilinearNetworkSkeleton V E) (T : ℕ) (hT : 0 < T)
    (A : V → Finset AnnularRoomIndex) (hA : ∀ v, A v ⊆ annularRoomArms)
    {M width : ℕ} (hWidth : width ≤ T) (hPeriod : M ∣ T) :
    let L := (S.place T hT).addEntranceArms A hA
    CohortCoreCover M width L.outerShell := by
  dsimp only
  let L := (S.place T hT).addEntranceArms A hA
  have hg : (0 : ℤ) < T := by exact_mod_cast hT
  have hWidth' : (width : ℤ) ≤ T := by exact_mod_cast hWidth
  have hPeriod' : (M : ℤ) ∣ (T : ℤ) := by exact_mod_cast hPeriod
  apply CohortCoreCover.ofIndexed L.shellBox (fun t j => hWidth'.trans (L.shellCell_width hg t j))
    ?_ (L.shellBox_pairwiseDisjoint hg) rfl
  rintro ⟨v | e, c⟩
  · refine ⟨0, fun j _ => ?_⟩
    change (M : ℤ) ∣ (annularGridInterval (placedGridRoom T (S.site v))
      (placedGridCore T (S.site v)) j (c.val j)).2 -
      (annularGridInterval (placedGridRoom T (S.site v)) (placedGridCore T (S.site v)) j (c.val j)).1
    rwa [roomStrip_exactWidth]
  · refine ⟨S.axis e, fun j hj => ?_⟩
    change (M : ℤ) ∣ (annularGridInterval (S.placedLink T e) (S.placedLinkCore T e) j (c.val j)).2 -
      (annularGridInterval (S.placedLink T e) (S.placedLinkCore T e) j (c.val j)).1
    rwa [linkStrip_exactWidth S T e j hj]

namespace CohortCoreCover

/-- Projected-original tiling of the actual fat periodic-cell cover.
A common period is needed on only one axis per piece. -/
theorem exists_projectedTiling_threshold {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
      (U : Finset (Site 3)) (_cover : CohortCoreCover M C U), FiniteRegionTiling Q U := by
  classical
  let u (j : Fin 3) : Fin 3 := j + 1
  let v (j : Fin 3) : Fin 3 := j + 2
  have hUV (j : Fin 3) : u j ≠ v j := by fin_cases j <;> decide
  have hJ (j k : Fin 3) (h₁ : k ≠ u j) (h₂ : k ≠ v j) : k = j := by
    fin_cases j <;> fin_cases k <;> simp_all [u, v]
  choose cut tile using (fun j => hQ.exists_twoAxisBandTiling_threshold (hUV j))
  let C := Finset.univ.sup cut + 1
  have hC : 0 < C := by dsimp [C]; omega
  refine ⟨C, hC, ?_⟩
  intro M hM U cover
  rw [← cover.cover]
  apply FiniteRegionTiling.biUnion
  · exact fun _ _ _ _ h => cover.disjoint h
  · intro t _
    obtain ⟨free, hf⟩ := cover.periodic t
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ free := by
      by_cases h : free = 0
      · exact ⟨1, by rw [h]; decide⟩
      · exact ⟨0, Ne.symm h⟩
    have hc : cut j ≤ C :=
      (Finset.le_sup (f := cut) (Finset.mem_univ j)).trans (Nat.le_add_right _ _)
    have hz : (cut j : ℤ) ≤ C := by exact_mod_cast hc
    apply tile j (cover.box t) (hz.trans (cover.fat t (u j))) (hz.trans (cover.fat t (v j)))
    · exact fun k => sub_nonneg.mp ((Int.natCast_nonneg C).trans (cover.fat t k))
    · intro R hR k hku hkv
      have he := hJ j k hku hkv
      subst k
      exact (Int.natCast_dvd_natCast.mpr (hM R hR j)).trans (hf j hj)

end CohortCoreCover

end ContinuousRectangleTilings

