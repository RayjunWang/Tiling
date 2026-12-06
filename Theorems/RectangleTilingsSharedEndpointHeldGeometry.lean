import Theorems.RectangleTilingsScheduledEventEndpointRooms

/-! Previously chosen holding rooms stay clear of later literal obstacles. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

variable {κ : Type} {M : ℕ+} {events : ℕ}
  {base : HalfOpenLatticeBox 3} {J : Finset κ} {obs : κ → HalfOpenLatticeBox 3}
  {side width depth margin outerMargin guard : ℕ}
  (G : SharedMovieEndpointGrid M events base J obs side width depth margin outerMargin guard)

theorem nested_room_avoids_original {R : HalfOpenLatticeBox 3} {t : MovieEndpointTag M events}
    (hR : R.IsNestedIn (G.room t)) (p : κ) (hp : p ∈ J) :
    R.SeparatedBy (obs p) (guard : ℤ) := by
  obtain ⟨j, h | h⟩ := G.originalAvoid p hp
  · exact ⟨j, Or.inl (by have a := (hR j).2.2; have b := (G.roomNested t j).2.2; omega)⟩
  · exact ⟨j, Or.inr (by have a := (hR j).1; have b := (G.roomNested t j).1; omega)⟩

theorem nested_rooms_separated {R S : HalfOpenLatticeBox 3} {t u : MovieEndpointTag M events}
    (hR : R.IsNestedIn (G.room t)) (hS : S.IsNestedIn (G.room u)) (h : t ≠ u) :
    R.SeparatedBy S (margin : ℤ) := by
  obtain ⟨j, h | h⟩ := G.roomPair h
  · exact ⟨j, Or.inl (by have a := (hR j).2.2; have b := (hS j).1; omega)⟩
  · exact ⟨j, Or.inr (by have a := (hS j).2.2; have b := (hR j).1; omega)⟩

theorem nested_room_margin {R : HalfOpenLatticeBox 3} {t : MovieEndpointTag M events}
    (hR : R.IsNestedIn (G.room t)) (j : Fin 3) :
    base.lower j + (outerMargin : ℤ) ≤ R.lower j ∧ R.upper j + (outerMargin : ℤ) ≤ base.upper j := by
  have h₁ := G.wall j
  have h₂ := G.roomNested t j
  have h₃ := hR j
  exact ⟨by omega, by omega⟩

/-- Once earlier and later groups are in their actual endpoint rooms,
only within-tag pairs use the mesh separation from the local compiler.
Parked locations selected outside the whole machine are uniformly clear. -/
theorem heldGroups_geometry {ι ν : Type} (hold : ι → HalfOpenLatticeBox 3)
    (tag : ι → MovieEndpointTag M events) (gap : ℕ) (hGap : gap ≤ margin)
    (hNest : ∀ p, (hold p).IsNestedIn (G.room (tag p)))
    (hWithin : Pairwise fun p q => tag p = tag q → (hold p).SeparatedBy (hold q) (gap : ℤ))
    (lane : ν → HalfOpenLatticeBox 3) (laneGap : ℤ)
    (hLanes : ∀ p, G.machine.SeparatedBy (lane p) laneGap) :
    (Pairwise fun p q => (hold p).SeparatedBy (hold q) (gap : ℤ)) ∧
      (∀ p q, q ∈ J → (hold p).SeparatedBy (obs q) (guard : ℤ)) ∧
      (∀ p q, (hold p).SeparatedBy (lane q) laneGap) ∧
      ∀ p j, base.lower j + (outerMargin : ℤ) ≤ (hold p).lower j ∧
        (hold p).upper j + (outerMargin : ℤ) ≤ base.upper j := by
  refine ⟨?_, fun p q hq => G.nested_room_avoids_original (hNest p) q hq, ?_,
    fun p j => G.nested_room_margin (hNest p) j⟩
  · intro p q hne
    by_cases h : tag p = tag q
    · exact hWithin hne h
    · exact (G.nested_rooms_separated (hNest p) (hNest q) h).lower_gap (Int.ofNat_le.mpr hGap)
  · intro p q
    obtain ⟨j, h | h⟩ := hLanes q
    · exact ⟨j, Or.inl (by have a := ((hNest p) j).2.2; have b := (G.roomNested (tag p) j).2.2; omega)⟩
    · exact ⟨j, Or.inr (by have a := ((hNest p) j).1; have b := (G.roomNested (tag p) j).1; omega)⟩

end ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid
