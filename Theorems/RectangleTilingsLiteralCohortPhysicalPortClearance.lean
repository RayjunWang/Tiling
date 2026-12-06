import Theorems.RectangleTilingsProtectedLiteralEventStage

/-! Every emitted port starts after its own physical prefix has ended. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralCohortStageCertificate

theorem ports_disjoint_physical_of_prefixLedger {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound height : ℕ} {start : ℤ} {κ : Type} [Fintype κ]
    {cut : κ → ℤ} {arena input : κ → Finset (Site 3)} {count : κ → ℕ}
    {a : ∀ c, Fin (count c) → Atom P}
    (C : ∀ c, LiteralCohortStageCertificate P M movie scale upper bound start (cut c) height (arena c) (input c) (a c))
    {base parked : Finset (Site 3)} {physical prefill : Finset (Site 4)}
    (hIn : ∀ c, arena c ⊆ base \ parked)
    (hPair : Pairwise fun c d => Disjoint (arena c) (arena d))
    (hLedger : physical ∪ prefill = extrudedRegion movie start height parked ∪
      Finset.univ.biUnion (fun c => literalPrefixRegion movie start (cut c) (input c))) :
    Disjoint (Finset.univ.biUnion fun c => (C c).ports) physical := by
  apply Finset.disjoint_left.mpr
  intro u hu hPhysical
  obtain ⟨c, _, hPort⟩ := Finset.mem_biUnion.mp hu
  have hTail := (mem_extrudedRegion _ _ _ _ u).mp ((C c).portsContained hPort)
  have hPortBase := (Finset.mem_sdiff.mp hTail.2.2).1
  have hSource : u ∈ extrudedRegion movie start height parked ∪
      Finset.univ.biUnion (fun c => literalPrefixRegion movie start (cut c) (input c)) := by
    rw [← hLedger]
    exact Finset.mem_union_left _ hPhysical
  rcases Finset.mem_union.mp hSource with hPark | hPrefixes
  · exact (Finset.mem_sdiff.mp (hIn c hPortBase)).2 ((mem_extrudedRegion _ _ _ _ u).mp hPark).2.2
  · obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp hPrefixes
    have hPrefix := (mem_extrudedRegion _ _ _ _ u).mp hd
    by_cases h : c = d
    · subst d
      have hLength : ((cut c - start).toNat : ℤ) = cut c - start :=
        Int.toNat_of_nonneg (sub_nonneg.mpr (C c).cutFits.1)
      have hlo := hTail.1
      have hhi := hPrefix.2.1
      omega
    · exact Finset.disjoint_left.mp (hPair h) hPortBase ((C d).inputFits hPrefix.2.2)

end ContinuousRectangleTilings.ProjectedArray.LiteralCohortStageCertificate
