import Theorems.RectangleTilingsActualEventLateRegions
import Theorems.RectangleTilingsNativeBranchGeometry

/-! Literal native source footprints, trimmed G slabs and direct collars are distinct. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

theorem StartingColumnCollar.directBase_disjoint_footprint (C : StartingColumnCollar) :
    Disjoint C.directBase C.original.footprint.finsetCells := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp [StartingColumnCollar.directBase, StartingColumnCollar.face, StartingColumnCollar.corner,
    StartingColumnCollar.original, openCornerArenas, mem_openCornerRect, Nat.cast_add] at hx hy
  omega

namespace LiteralCohortTags

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
  (F carrier : ι → Finset (Site 3)) (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)

theorem slotTrimmedInput_subset_raw
    (hRead : ∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val)
    (hY : ∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1)
    (hZ : ∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2)
    (t : Slot S level len start top) :
    slotTrimmedInput S level len start top F carrier C t ⊆ slotRawInput S level len start top F carrier t := by
  classical
  by_cases ht : t ∈ startingCollarSlots S level len start top
  · let v : ↥(startingCollarSlots S level len start top) := ⟨t, ht⟩
    rw [slotTrimmedInput, dif_pos ht, ← hRead v, ← (C v).directInput_union_remainingG (hY v) (hZ v)]
    exact Finset.subset_union_right
  · rw [slotTrimmedInput, dif_neg ht]

theorem slotRawInput_disjoint_sameOwner {t u : Slot S level len start top} (hne : t ≠ u)
    (hOwner : eventOwner S level len start top t = eventOwner S level len start top u) :
    Disjoint (slotRawInput S level len start top F carrier t)
      (slotRawInput S level len start top F carrier u) := by
  have hkey : t.val.1 = u.val.1 := congrArg Subtype.val hOwner
  have hFlag : t.val.2 ≠ u.val.2 :=
    fun h => hne (Subtype.ext (Prod.ext hkey h))
  cases ht : t.val.2 <;> cases hu : u.val.2
  · exact (hFlag (ht.trans hu.symm)).elim
  · simpa [slotRawInput, ht, hu, hkey] using
      (Finset.sdiff_disjoint : Disjoint (carrier u.val.1 \ F u.val.1) (F u.val.1))
  · simpa [slotRawInput, ht, hu, hkey] using
      (Finset.sdiff_disjoint : Disjoint (carrier u.val.1 \ F u.val.1) (F u.val.1)).symm
  · exact (hFlag (ht.trans hu.symm)).elim

theorem slotRawInput_subset_nativeTerminals
    (anchor : ι → Site 3) (s : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (hF : ∀ p, F p = (openCornerArenas (anchor p) (s p) (f p) (L p)).footprint.finsetCells)
    (hC : ∀ p, carrier p = (openCornerArenas (anchor p) (s p) (f p) (L p)).carrier.finsetCells)
    (hSize : ∀ p ∈ S, ∀ j, f p j ≤ L p j)
    (t : Slot S level len start top) :
    slotRawInput S level len start top F carrier t ⊆
      (eventMode S level len start top t.val.1).nativeTerminals (anchor t.val.1) (s t.val.1) (f t.val.1) (L t.val.1) := by
  let p := t.val.1
  cases ht : t.val.2
  · have hTag := eventMode_hasExit S level len start top t
    have hMode : (eventMode S level len start top p).hasExit 1 := by
      simpa [p, axis, ht, eventOwner] using hTag
    have hG := (openCornerArenas_partitions (anchor p) (s p) (f p) (L p) (hSize p (mem_tags.mp t.property).1)).gTerminal_eq
    simpa [slotRawInput, p, ht, hF, hC, hG] using
      (eventMode S level len start top p).gInput_subset_nativeTerminals (anchor p) (s p) (f p) (L p) hMode
  · simpa [slotRawInput, p, ht, hF] using
      (eventMode S level len start top p).fInput_subset_nativeTerminals (anchor p) (s p) (f p) (L p)

theorem slotRawInput_disjoint_parkedFootprint {H : ℕ} (hTop : top = start + (H : ℤ))
    (t : Slot S level len start top) (hp : t.val.1 ∈ parkedBandPorts S start H level len) :
    Disjoint (slotRawInput S level len start top F carrier t) (F t.val.1) := by
  classical
  have hh := (Finset.mem_filter.mp hp).2.2.2
  have hTag := (mem_tags.mp t.property).2.2.2
  cases ht : t.val.2
  · simpa [slotRawInput, ht] using (Finset.sdiff_disjoint : Disjoint (carrier t.val.1 \ F t.val.1) (F t.val.1))
  · simp [height, ht] at hTag
    omega

end LiteralCohortTags

end ContinuousRectangleTilings

