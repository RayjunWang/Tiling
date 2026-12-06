import Theorems.RectangleTilingsStreamBridgeReadback

/-! The actual before and after bridges of one phase-recoding operation. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

/-- The outgoing raw width determines two complementary recoding clips
and an inward collector clip. All new widths can be chosen before the
actual slab lengths and positions are known. -/
theorem exists_recodeAndCollect_widths (S : PeriodicMovieClip M movie) (minimum : ℕ) :
    ∃ incoming outgoing collector : ℕ,
      minimum ≤ incoming ∧ incoming < minimum + (M : ℕ) ∧
      minimum ≤ outgoing ∧ outgoing < minimum + (M : ℕ) ∧
      minimum ≤ collector ∧ collector < minimum + (M : ℕ) ∧
      (M : ℕ) ∣ S.width + incoming ∧ (M : ℕ) ∣ incoming + outgoing ∧
      (M : ℕ) ∣ outgoing + collector ∧ Nat.ModEq (M : ℕ) S.width outgoing := by
  obtain ⟨incoming, outgoing, hil, hih, hol, hoh, hi, ho, phase⟩ :=
    exists_two_stream_complements M S.width minimum
  obtain ⟨collector, hcl, hch, hc⟩ := exists_complementary_stream_thickness M outgoing minimum
  exact ⟨incoming, outgoing, collector, hil, hih, hol, hoh, hcl, hch, hi, ho, hc, phase⟩

/-- Actual straight spans end precisely at the two faces exposed by the
recoding pair and by the final collector. The long normal interval of
the stream survives translation of the later span. -/
theorem exists_recodeAndCollect_bridges (S : PeriodicMovieClip M movie)
    (δ : Site 3) (hNormal : δ S.normal = 0)
    (lo : ℤ) (H : ℕ) (finish : ℤ) (incoming outgoing collector : ℕ)
    (hFirst : S.start + (S.width : ℤ) ≤ lo)
    (hFirstPhase : S.start + (S.width : ℤ) ≡ lo [ZMOD (M : ℤ)])
    (hLast : lo + (H : ℤ) ≤ finish)
    (hLastPhase : lo + (H : ℤ) ≡ finish [ZMOD (M : ℤ)])
    (hIn : (M : ℕ) ∣ S.width + incoming)
    (hOut : (M : ℕ) ∣ outgoing + collector) :
    ∃ first last : StraightMovieBridge M movie,
      first.outgoing = S ∧ first.incoming = S.atFace lo incoming ∧
      last.outgoing = (S.translateFootprint δ).atFace (lo + (H : ℤ) - (outgoing : ℤ)) outgoing ∧
      last.incoming = (S.translateFootprint δ).atFace finish collector ∧
      last.cut = lo + (H : ℤ) ∧
      last.incoming.axis = S.axis ∧ last.incoming.normalStart = S.normalStart ∧
      last.incoming.normalLength = S.normalLength := by
  let first : StraightMovieBridge M movie := ⟨S, lo, incoming, hFirst, hFirstPhase, hIn⟩
  let clip := (S.translateFootprint δ).atFace (lo + (H : ℤ) - (outgoing : ℤ)) outgoing
  have hCut : clip.start + (clip.width : ℤ) = lo + (H : ℤ) := by
    change lo + (H : ℤ) - (outgoing : ℤ) + (outgoing : ℤ) = _
    ring
  let last : StraightMovieBridge M movie :=
    ⟨clip, finish, collector, (le_of_eq hCut).trans hLast, hCut.symm ▸ hLastPhase, hOut⟩
  refine ⟨first, last, rfl, rfl, rfl, rfl, hCut, rfl, ?_, ?_⟩
  · exact S.translateFootprint_normalStart δ hNormal
  · exact S.translateFootprint_normalLength δ

end ContinuousRectangleTilings.PeriodicMovieClip
