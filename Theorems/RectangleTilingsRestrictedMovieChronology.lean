import Theorems.RectangleTilingsCapRecodingChronology
import Theorems.RectangleTilingsLiteralRecoderPhaseClosure

/-! Take actual contiguous or reflected portions of the original movie.
The original cuts, phases, and literal event intervals are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace ContinuousRectangleTilings.LiteralMovieChronology

variable {M : ℕ+} {start finish : ℤ}
  (C : LiteralMovieChronology start finish M)

def subChronology (a b : ℕ) (hab : a ≤ b) (hb : b ≤ C.count) :
    LiteralMovieChronology (C.cut a) (C.cut b) M where
  count := b - a
  cut k := C.cut (a + k)
  origin := by rw [Nat.add_zero]
  final := by rw [Nat.add_sub_of_le hab]
  increasing k hk := by
    change C.cut (a + k) < C.cut (a + (k + 1))
    rw [← Nat.add_assoc]
    exact C.increasing (a + k) (by omega)
  phase k hk := by
    change C.cut (a + k) ≡ C.cut a [ZMOD (M : ℤ)]
    exact (C.phase (a + k) (by omega)).trans (C.phase a (hab.trans hb)).symm

theorem subChronology_cell (a b : ℕ) (hab : a ≤ b) (hb : b ≤ C.count)
    (k : ℕ) (hk : k < b - a) :
    (C.subChronology a b hab hb).cell k = C.cell (a + k) := by
  let T := C.subChronology a b hab hb
  have hT : k < T.count := hk
  have hC : a + k < C.count := by omega
  change T.cell k = C.cell (a + k)
  apply EventInterval.ext
  · rw [T.cell_lower hT, C.cell_lower hC]
    rfl
  · rw [T.cell_upper hT, C.cell_upper hC]
    change C.cut (a + (k + 1)) = C.cut (a + k + 1)
    rw [Nat.add_assoc]

def reflectedChronology (center : ℤ) :
    LiteralMovieChronology (center - finish) (center - start) M where
  count := C.count
  cut k := center - C.cut (C.count - k)
  origin := by rw [Nat.sub_zero, C.final]
  final := by rw [Nat.sub_self, C.origin]
  increasing k hk := by
    have h : C.count - (k + 1) < C.count := by omega
    have hi := C.increasing (C.count - (k + 1)) h
    have he : C.count - (k + 1) + 1 = C.count - k := by omega
    rw [he] at hi
    exact sub_lt_sub_left hi _
  phase k hk := by
    have hF : finish ≡ start [ZMOD (M : ℤ)] := C.final ▸ (C.phase C.count le_rfl)
    exact (Int.ModEq.refl center).sub ((C.phase (C.count - k) (Nat.sub_le _ _)).trans hF.symm)

theorem reflectedChronology_cell_bounds (center : ℤ) (k : ℕ) (hk : k < C.count) :
    let T := C.reflectedChronology center
    let j := C.count - (k + 1)
    (T.cell k).lower = center - (C.cell j).upper ∧
      (T.cell k).upper = center - (C.cell j).lower ∧ (T.cell k).width = (C.cell j).width := by
  intro T j
  have hT : k < T.count := hk
  have hj : j < C.count := by dsimp only [j]; omega
  have he : j + 1 = C.count - k := by dsimp only [j]; omega
  have hL : (T.cell k).lower = center - (C.cell j).upper := by
    rw [T.cell_lower hT, C.cell_upper hj, he]
    rfl
  have hR : (T.cell k).upper = center - (C.cell j).lower := by
    rw [T.cell_upper hT, C.cell_lower hj]
    rfl
  refine ⟨hL, hR, ?_⟩
  apply Int.ofNat_inj.mp
  rw [(T.cell k).width_cast, (C.cell j).width_cast, hL, hR]
  ring

end ContinuousRectangleTilings.LiteralMovieChronology

