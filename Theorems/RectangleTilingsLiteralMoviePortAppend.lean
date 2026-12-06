import Theorems.RectangleTilingsScheduledUnaryParking
import Theorems.RectangleTilingsProtectedRunBatchParkingKeys

/-! Same-face batches retain the exact original index and clip of each port. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (A : LiteralMoviePorts M movie face upper leftBound forward U)
  (B : LiteralMoviePorts M movie face upper rightBound forward V)

theorem box_subset (p : Fin A.count) : (A.box p).finsetCells ⊆ U := by
  intro u hu
  rw [← A.cover]
  exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩

def append (hDis : Disjoint U V) :
    LiteralMoviePorts M movie face upper (leftBound + rightBound) forward (U ∪ V) := by
  classical
  let index : Fin (A.count + B.count) ≃ Fin A.count ⊕ Fin B.count := finSumFinEquiv.symm
  let box : Fin A.count ⊕ Fin B.count → HalfOpenLatticeBox 4 := Sum.elim A.box B.box
  let normal : Fin A.count ⊕ Fin B.count → Fin 4 := Sum.elim A.normal B.normal
  refine ⟨A.count + B.count, Nat.add_le_add A.count_le B.count_le, box ∘ index,
    normal ∘ index, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    cases h : index j with
    | inl p => simpa [box, normal, h] using A.normal_ne p
    | inr p => simpa [box, normal, h] using B.normal_ne p
  · intro j
    cases h : index j with
    | inl p => simpa [box, normal, h] using A.normal_pos p
    | inr p => simpa [box, normal, h] using B.normal_pos p
  · intro j
    cases h : index j with
    | inl p => simpa [box, normal, h] using A.periodic p
    | inr p => simpa [box, normal, h] using B.periodic p
  · intro j k
    cases h : index j with
    | inl p => simpa [box, normal, h] using A.transverse p k
    | inr p => simpa [box, normal, h] using B.transverse p k
  · intro j
    cases h : index j with
    | inl p => simpa [box, h] using A.on_face p
    | inr p => simpa [box, h] using B.on_face p
  · intro j k hne
    have hIndex : index j ≠ index k := fun he => hne (index.injective he)
    cases hj : index j <;> cases hk : index k
    · exact (by simpa [box, hj, hk] using A.disjoint (by simpa [hj, hk] using hIndex))
    · simpa [box, hj, hk] using hDis.mono (A.box_subset _) (B.box_subset _)
    · simpa [box, hj, hk] using hDis.symm.mono (B.box_subset _) (A.box_subset _)
    · exact (by simpa [box, hj, hk] using B.disjoint (by simpa [hj, hk] using hIndex))
  · ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply,
      Finset.mem_union]
    constructor
    · rintro ⟨j, hj⟩
      cases h : index j with
      | inl p => exact Or.inl (A.box_subset p (by simpa [box, h] using hj))
      | inr p => exact Or.inr (B.box_subset p (by simpa [box, h] using hj))
    · intro hu
      rcases hu with hU | hV
      · rw [← A.cover] at hU
        obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hU
        exact ⟨index.symm (Sum.inl p), by simpa [box] using hp⟩
      · rw [← B.cover] at hV
        obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hV
        exact ⟨index.symm (Sum.inr p), by simpa [box] using hp⟩

def appendIndex (hDis : Disjoint U V) : Fin (A.append B hDis).count ≃ Fin A.count ⊕ Fin B.count :=
  finSumFinEquiv.symm

theorem append_box (hDis : Disjoint U V) (p : Fin (A.append B hDis).count) :
    (A.append B hDis).box p = Sum.elim A.box B.box (A.appendIndex B hDis p) := rfl

theorem append_normal (hDis : Disjoint U V) (p : Fin (A.append B hDis).count) :
    (A.append B hDis).normal p = Sum.elim A.normal B.normal (A.appendIndex B hDis p) := rfl

def appendKey {α β : Type*} (hDis : Disjoint U V)
    (left : Fin A.count ↪ α) (right : Fin B.count ↪ β) : Fin (A.append B hDis).count ↪ α ⊕ β :=
  (A.appendIndex B hDis).toEmbedding.trans (left.sumMap right)

theorem append_periodicClip (hDis : Disjoint U V) (p : Fin (A.append B hDis).count) :
    (A.append B hDis).asPeriodicMovieClip p =
      Sum.elim A.asPeriodicMovieClip B.asPeriodicMovieClip (A.appendIndex B hDis p) := by
  have axisRead {bound : ℕ} {cells : Finset (Site 4)}
      (T : LiteralMoviePorts M movie face upper bound forward cells) (q : Fin T.count) :
      (T.asPeriodicMovieClip q).axis = T.normal q := T.clipNormal_eq q
  cases h : A.appendIndex B hDis p <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
    apply PeriodicMovieClip.eq_of_box_axis
  all_goals
    first
    | rw [asPeriodicMovieClip_box, asPeriodicMovieClip_box, A.append_box B hDis, h]
      rfl
    | simp only [axisRead, A.append_normal B hDis, h, Sum.elim_inl, Sum.elim_inr]

theorem append_orientedClip (hDis : Disjoint U V) (p : Fin (A.append B hDis).count) :
    (A.append B hDis).orientedParkingClip p =
      Sum.elim A.orientedParkingClip B.orientedParkingClip (A.appendIndex B hDis p) := by
  unfold orientedParkingClip
  rw [A.append_periodicClip B hDis]
  cases A.appendIndex B hDis p <;> rfl

def weakenBounds {upper' bound' : ℕ} (hUpper : upper ≤ upper') (hCount : leftBound ≤ bound') :
    LiteralMoviePorts M movie face upper' bound' forward U where
  count := A.count
  count_le := A.count_le.trans hCount
  box := A.box
  normal := A.normal
  normal_ne := A.normal_ne
  normal_pos := A.normal_pos
  periodic := A.periodic
  transverse p j hj := ⟨(A.transverse p j hj).1,
    (A.transverse p j hj).2.trans (Int.ofNat_le.mpr hUpper)⟩
  on_face := A.on_face
  disjoint := A.disjoint
  cover := A.cover

theorem weakenBounds_orientedClip {upper' bound' : ℕ} (hUpper : upper ≤ upper')
    (hCount : leftBound ≤ bound') (p : Fin A.count) :
    (A.weakenBounds hUpper hCount).orientedParkingClip p = A.orientedParkingClip p := rfl

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
