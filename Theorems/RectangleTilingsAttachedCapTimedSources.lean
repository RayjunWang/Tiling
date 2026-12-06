import Theorems.RectangleTilingsCapBackwardEventParkingAssembly
import Theorems.RectangleTilingsPreselectedTimedSourceBatch

/-! Park the actual cap and adjacent backward event together with their original distinct source faces. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

@[simp] theorem backwardCapEventKeys_eq_univ {M : ℕ+} {movie : Fin 4} {capFace eventFace : ℤ}
    {cu cb eu eb : ℕ} {U V : Finset (Site 4)}
    (cap : LiteralMoviePorts M movie capFace cu cb false U)
    (event : LiteralMoviePorts M movie eventFace eu eb false V) :
    backwardCapEventKeys cap event = Finset.univ := by
  ext p
  cases p <;> simp [backwardCapEventKeys]

theorem backwardCapEventSource_pairwise {M : ℕ+} {movie : Fin 4} {capFace eventFace clearance : ℤ}
    {cu cb eu eb : ℕ} {U V : Finset (Site 4)}
    (cap : LiteralMoviePorts M movie capFace cu cb false U)
    (event : LiteralMoviePorts M movie eventFace eu eb false V)
    (hCap : Pairwise fun p q => (cap.footprint p).SeparatedBy (cap.footprint q) clearance)
    (hEvent : Pairwise fun p q => (event.footprint p).SeparatedBy (event.footprint q) clearance)
    (hCross : ∀ p q, (cap.footprint p).SeparatedBy (event.footprint q) clearance) :
    ((backwardCapEventKeys cap event : Finset (Fin cap.count ⊕ Fin event.count)) :
      Set (Fin cap.count ⊕ Fin event.count)).Pairwise fun p q =>
        ((backwardCapEventSource cap event p).footprint).SeparatedBy
          (backwardCapEventSource cap event q).footprint clearance := by
  intro p _ q _ h
  rcases p with p | p <;> rcases q with q | q
  · exact hCap (fun he => h (congrArg Sum.inl he))
  · exact hCross p q
  · exact (hCross q p).symm
  · exact hEvent (fun he => h (congrArg Sum.inr he))

theorem TwoAxisCondition.exists_uniform_attachedCapTimedBankParking_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (minWidth slotNeed : ℕ) :
    ∃ transverse slot : ℕ, 0 < transverse ∧ 0 < slot ∧ slotNeed ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ {ι κ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
      {I : Finset ι} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
      (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
      {capFace : ℤ} {capUpper capBound eventUpper eventBound : ℕ} {U V : Finset (Site 4)}
      (W : EventInterval) (cap : LiteralMoviePorts M movie capFace capUpper capBound false U)
      (event : LiteralMoviePorts M movie W.upper eventUpper eventBound false V)
      (key : (Fin cap.count ⊕ Fin event.count) ↪ ι) (hKey : ∀ p, key p ∈ I) (slack upper : ℕ),
    let source := backwardCapEventSource cap event
    let keys := backwardCapEventKeys cap event
    0 < cap.count → (cap.count + event.count) * slot ≤ W.width → (M : ℕ) ∣ W.width →
    W.upper ≤ capFace → W.upper ≡ capFace [ZMOD (M : ℤ)] →
    upper + (M : ℕ) + 2 * slack ≤ side → gap ≤ slack →
    (∀ p, (source p).footprint.IsNestedIn A) →
    (∀ p j, j ≠ (source p).normal →
      (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j ∧
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (upper : ℤ)) →
    (∀ p q, q ∈ I → ∀ j, Disjoint (L.box (q, j)).finsetCells (source p).footprint.finsetCells) →
    ∃ R : FixedRunParking M movie A keys source J O gap margin,
    ∃ C : LiteralMovieChronology (-W.upper) (-W.lower) M, ∃ hCount : C.count = keys.card,
    Nonempty (FixedRunParking.UnaryParkingConnectors (P := P) R C hCount (-W.lower) minWidth) ∧
      (∀ p, (R.parked p).footprint.IsNestedIn (L.box (key p, (source p).normal))) ∧
      (∀ p, R.shift p = (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack source p) ∧
      (∀ k < C.count, slot ≤ (C.cell k).width) := by
  obtain ⟨transverse, slot, hTrans, hSlot, hSlotNeed, hSlotM, build⟩ :=
    PreselectedTransverseLanes.exists_uniform_timedBatchParking_four hP M movie hM minWidth slotNeed
  refine ⟨transverse, slot, hTrans, hSlot, hSlotNeed, hSlotM, ?_⟩
  intro ι κ mesh phase A I J O side gap margin L capFace capUpper capBound eventUpper eventBound U V W cap event key hKey
    slack upper source keys hCountPos hTime hPeriod hEnd hPhase hRoom hSlack hNested hWidth hClear
  let window := W.movieOriented false
  have hWindowLo : window.lower = -W.upper := rfl
  have hWindowHi : window.upper = -W.lower := rfl
  have hWindows p : (source p).start + ((source p).width : ℤ) ≤ window.lower ∧
      (source p).start + ((source p).width : ℤ) ≡ window.lower [ZMOD (M : ℤ)] := by
    rcases p with p | p
    · change (cap.orientedParkingClip p).start + ((cap.orientedParkingClip p).width : ℤ) ≤ window.lower ∧ _
      change _ ∧ (cap.orientedParkingClip p).start + ((cap.orientedParkingClip p).width : ℤ) ≡ window.lower [ZMOD (M : ℤ)]
      rw [cap.orientedParkingClip_end p, hWindowLo]
      exact ⟨neg_le_neg hEnd, hPhase.symm.neg⟩
    · change (event.orientedParkingClip p).start + ((event.orientedParkingClip p).width : ℤ) ≤ window.lower ∧ _
      change _ ∧ (event.orientedParkingClip p).start + ((event.orientedParkingClip p).width : ℤ) ≡ window.lower [ZMOD (M : ℤ)]
      rw [event.orientedParkingClip_end p, hWindowLo]
      exact ⟨le_rfl, Int.ModEq.refl _⟩
  have hPos (p : Fin cap.count ⊕ Fin event.count) (j : Fin 3) : (source p).footprint.lower j < (source p).footprint.upper j := by
    apply lt_of_sub_pos
    by_cases hj : j = (source p).normal
    · subst j
      have hN : (M : ℤ) ≤ (source p).footprint.upper (source p).normal - (source p).footprint.lower (source p).normal := by
        rcases p with p | p
        · exact cap.orientedParkingClip_normal_lower p
        · exact event.orientedParkingClip_normal_lower p
      exact (Int.ofNat_lt.mpr M.pos).trans_le hN
    · exact (Int.ofNat_lt.mpr hTrans).trans_le (hWidth p j hj).1
  have hCard : Fintype.card (Fin cap.count ⊕ Fin event.count) = cap.count + event.count := by simp
  have hNonempty : 0 < Fintype.card (Fin cap.count ⊕ Fin event.count) := by rw [hCard]; omega
  have hCapTime : Fintype.card (Fin cap.count ⊕ Fin event.count) * slot ≤ window.width := by
    rw [hCard, W.movieOriented_width]
    exact hTime
  have hPeriod' : (M : ℕ) ∣ window.width := by rw [W.movieOriented_width]; exact hPeriod
  have hK : keys = Finset.univ := backwardCapEventKeys_eq_univ cap event
  rw [hK]
  exact build L key source hKey window window.upper slack upper hNonempty hCapTime hPeriod' le_rfl (Int.ModEq.refl _)
    hRoom hSlack hWindows hNested hPos hWidth hClear

end ContinuousRectangleTilings
