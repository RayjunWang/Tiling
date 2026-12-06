import Theorems.RectangleTilingsPositiveOrdinaryBankRegistry
import Theorems.RectangleTilingsSharedEndpointHeldGeometry

/-! The recoding array registry uses the union of the actual old and new
carriers. The geometry depends on the carriers and endpoint rooms, so it
applies to the periodic height representatives chosen by the recoder. -/
set_option autoImplicit false
set_option maxHeartbeats 8100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem EndpointArrayPlacement.exists_storeTags {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {M : ℕ+} {events : ℕ} {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {reverse : Bool}
    {gap : ℕ} {old born store : ArrayBoundary P movie scale}
    (L : EndpointArrayPlacement room reverse gap old) (R : EndpointArrayPlacement room reverse gap born)
    (hKeys : store.carriers = old.carriers ∪ born.carriers)
    (hFresh : ∀ p ∈ old.carriers, ∀ q ∈ born.carriers, (L.tag p).1 ≠ (R.tag q).1) :
    ∃ tag : ArrayCarrier P → MovieEndpointTag M events,
      (∀ p ∈ store.carriers, (arrayFootprint movie (store.atom p) scale).IsNestedIn (room (tag p))) ∧
      (store.carriers : Set (ArrayCarrier P)).Pairwise (fun p q => tag p = tag q →
        (arrayFootprint movie (store.atom p) scale).SeparatedBy (arrayFootprint movie (store.atom q) scale) (gap : ℤ)) := by
  let tag (p : ArrayCarrier P) := if p ∈ old.carriers then L.tag p else R.tag p
  have hMember (p : ArrayCarrier P) (hp : p ∈ store.carriers) : p ∈ old.carriers ∨ p ∈ born.carriers :=
    Finset.mem_union.mp (hKeys ▸ hp)
  refine ⟨tag, ?_, ?_⟩
  · intro p hp
    by_cases h : p ∈ old.carriers
    · exact (show tag p = L.tag p from if_pos h).symm ▸ L.nested p h
    · exact (show tag p = R.tag p from if_neg h).symm ▸ R.nested p ((hMember p hp).resolve_left h)
  · intro p hp q hq hn he
    by_cases hp' : p ∈ old.carriers <;> by_cases hq' : q ∈ old.carriers
    · exact L.sameRoomSeparated hp' hq' hn (by simpa only [tag, if_pos hp', if_pos hq'] using he)
    · have hqBorn := (hMember q hq).resolve_left hq'
      have ht : L.tag p = R.tag q := by simpa only [tag, if_pos hp', if_neg hq'] using he
      exact (hFresh p hp' q hqBorn (congrArg Prod.fst ht)).elim
    · have hpBorn := (hMember p hp).resolve_left hp'
      have ht : R.tag p = L.tag q := by simpa only [tag, if_neg hp', if_pos hq'] using he
      exact (hFresh q hq' p hpBorn (congrArg Prod.fst ht.symm)).elim
    · exact R.sameRoomSeparated ((hMember p hp).resolve_left hp') ((hMember q hq).resolve_left hq')
        hn (by simpa only [tag, if_neg hp', if_neg hq'] using he)

theorem OrdinaryRecodingActiveGeometry.of_taggedArrays
    {ι κ σ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale events : ℕ}
    {A : HalfOpenLatticeBox 3} {J : Finset κ} {obs : κ → HalfOpenLatticeBox 3}
    {side width depth margin outerMargin guard : ℕ}
    (G : SharedMovieEndpointGrid M events A J obs side width depth margin outerMargin guard)
    (nativeKeys : Finset ι) (native : ι → HalfOpenLatticeBox 3) (store : ArrayBoundary P movie scale)
    (tag : ArrayCarrier P → MovieEndpointTag M events)
    (minimumPhysical physicalBound nativeGuard arrayGap : ℕ)
    (hScale : minimumPhysical ≤ scale) (hBound : scale * (M : ℕ) ≤ physicalBound)
    (hGuardWall : nativeGuard ≤ outerMargin) (hGuardNative : nativeGuard ≤ guard)
    (hGuardRooms : nativeGuard ≤ margin) (hGuardArray : nativeGuard ≤ arrayGap)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hNativeNest : ∀ i ∈ nativeKeys, (native i).IsNestedIn A)
    (hNativeWidth : ∀ i ∈ nativeKeys, ∀ j,
      (minimumPhysical : ℤ) ≤ (native i).upper j - (native i).lower j ∧
        (native i).upper j - (native i).lower j ≤ (physicalBound : ℤ))
    (hNativeWall : ∀ i ∈ nativeKeys, ∀ j,
      ((native i).lower j = A.lower j ∨ (nativeGuard : ℤ) ≤ (native i).lower j - A.lower j) ∧
        ((native i).upper j = A.upper j ∨ (nativeGuard : ℤ) ≤ A.upper j - (native i).upper j))
    (hNativePair : (nativeKeys : Set ι).Pairwise fun p q => (native p).SeparatedBy (native q) (nativeGuard : ℤ))
    (hNativeRegistry : ∀ i ∈ nativeKeys, ∃ q ∈ J, (native i).IsNestedIn (obs q))
    (hHeld : ∀ p ∈ store.carriers, (arrayFootprint movie (store.atom p) scale).IsNestedIn (G.room (tag p)))
    (hHeldPair : (store.carriers : Set (ArrayCarrier P)).Pairwise (fun p q => tag p = tag q →
      (arrayFootprint movie (store.atom p) scale).SeparatedBy (arrayFootprint movie (store.atom q) scale) (arrayGap : ℤ)))
    (fixed : Finset σ) (clip : σ → PeriodicMovieClip M movie) (sourceGap : ℕ)
    (hParked : ∀ p ∈ fixed, G.machine.SeparatedBy (clip p).footprint (sourceGap : ℤ)) :
    OrdinaryRecodingActiveGeometry A nativeKeys native store minimumPhysical physicalBound nativeGuard ∧
      ∀ p ∈ fixed, ∀ q ∈ store.carriers,
        (clip p).footprint.SeparatedBy (arrayFootprint movie (store.atom q) scale) (sourceGap : ℤ) := by
  have hMachine (p : ArrayCarrier P) (hp : p ∈ store.carriers) :
      (arrayFootprint movie (store.atom p) scale).IsNestedIn G.machine :=
    fun j => ⟨(G.roomNested (tag p) j).1.trans (hHeld p hp j).1,
      (hHeld p hp j).2.1, (hHeld p hp j).2.2.trans (G.roomNested (tag p) j).2.2⟩
  refine ⟨⟨hNativeNest, hNativeWidth, hNativeWall, hNativePair, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun p hp j => ⟨(G.nested j).1.trans (hMachine p hp j).1,
      (hMachine p hp j).2.1, (hMachine p hp j).2.2.trans (G.nested j).2.2⟩
  · intro p _ j
    rw [arrayFootprint_width]
    have hp : 0 < ((store.atom p).tile.val (movie.succAbove j) : ℕ) :=
      ((store.atom p).tile.val (movie.succAbove j)).pos
    have hm := Nat.le_of_dvd M.pos (hM p.1.val p.1.property (movie.succAbove j))
    exact ⟨Int.ofNat_le.mpr (hScale.trans (Nat.le_mul_of_pos_right _ hp)),
      Int.ofNat_le.mpr ((Nat.mul_le_mul_left _ hm).trans hBound)⟩
  · intro p hp j
    have h := G.nested_room_margin (hHeld p hp) j
    have hg := Int.ofNat_le.mpr hGuardWall
    exact ⟨by have h' := h.1; omega, by have h' := h.2; omega⟩
  · intro p hp q hq hn
    by_cases htag : tag p = tag q
    · exact (hHeldPair hp hq hn htag).lower_gap (Int.ofNat_le.mpr hGuardArray)
    · exact (G.nested_rooms_separated (hHeld p hp) (hHeld q hq) htag).lower_gap (Int.ofNat_le.mpr hGuardRooms)
  · intro i hi p hp
    obtain ⟨q, hq, hn⟩ := hNativeRegistry i hi
    exact (((G.nested_room_avoids_original (hHeld p hp) q hq).symm.mono_endpoints
      (fun j => ⟨(hn j).1, (hn j).2.2⟩)).lower_gap (Int.ofNat_le.mpr hGuardNative))
  · intro p hp q hq
    exact ((hParked p hp).mono_endpoints (fun j => ⟨(hMachine q hq j).1, (hMachine q hq j).2.2⟩)).symm

end ContinuousRectangleTilings.ProjectedArray
