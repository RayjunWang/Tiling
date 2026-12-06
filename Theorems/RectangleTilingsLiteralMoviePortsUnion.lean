import Theorems.RectangleTilingsLiteralMoviePorts

/-! Assemble all local stream boxes on one actual movie face. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}

def biUnion {κ : Type*} [Fintype κ] (U : κ → Finset (Site 4))
    (S : ∀ q, LiteralMoviePorts M movie face upper bound forward (U q))
    (hSep : Pairwise fun p q => Disjoint (U p) (U q)) :
    LiteralMoviePorts M movie face upper (Fintype.card κ * bound) forward (Finset.univ.biUnion U) := by
  classical
  let ι := Σ q : κ, Fin (S q).count
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hCard : Fintype.card ι ≤ Fintype.card κ * bound := by
    change Fintype.card (Σ q : κ, Fin (S q).count) ≤ _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Finset.sum_le_sum (fun q _ => (S q).count_le)).trans_eq (by simp)
  let box (j : Fin (Fintype.card ι)) := (S (e j).1).box (e j).2
  let normal (j : Fin (Fintype.card ι)) := (S (e j).1).normal (e j).2
  refine ⟨Fintype.card ι, hCard, box, normal,
    (fun j => (S (e j).1).normal_ne (e j).2),
    (fun j => (S (e j).1).normal_pos (e j).2),
    (fun j => (S (e j).1).periodic (e j).2),
    (fun j => (S (e j).1).transverse (e j).2),
    (fun j => (S (e j).1).on_face (e j).2), ?_, ?_⟩
  · have hSub (q : κ) (j : Fin (S q).count) : ((S q).box j).finsetCells ⊆ U q := by
      intro u hu
      rw [← (S q).cover]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩
    have hs : Pairwise fun p q : ι => Disjoint ((S p.1).box p.2).finsetCells ((S q.1).box q.2).finsetCells := by
      rintro ⟨p, j⟩ ⟨q, k⟩ hne
      by_cases h : p = q
      · subst q
        exact (S p).disjoint (fun he => hne (by cases he; rfl))
      · exact (hSep h).mono (hSub p j) (hSub q k)
    exact fun j k hn => hs (fun he => hn (e.injective he))
  · ext u
    constructor
    · intro hu
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
      refine Finset.mem_biUnion.mpr ⟨(e j).1, Finset.mem_univ _, ?_⟩
      rw [← (S (e j).1).cover]
      exact Finset.mem_biUnion.mpr ⟨(e j).2, Finset.mem_univ _, hj⟩
    · intro hu
      obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hu
      rw [← (S q).cover] at hq
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hq
      refine Finset.mem_biUnion.mpr ⟨e.symm ⟨q, j⟩, Finset.mem_univ _, ?_⟩
      have eMem := congrArg (fun y : ι => u ∈ ((S y.1).box y.2).finsetCells)
        (e.apply_symm_apply ⟨q, j⟩)
      exact eMem.mpr hj

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

