import Theorems.RectangleTilingsSignedPalettes

/-!
# Geometric separation of core packets and literal face rods

Private indices are used simultaneously in every bounded free coordinate.
This includes two rods whose face and run directions are exchanged.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

/-- Private slots on either side of one coarse coordinate plane. -/
def protectedLaneLower (center pitch clearance : ℤ) (slot : ℕ) (positive : Bool) : ℤ :=
  if positive then center + clearance + (slot : ℤ) * pitch
  else center - clearance - ((slot : ℤ) + 1) * pitch

def InProtectedLane {d : ℕ} (B : HalfOpenLatticeBox d) (center : Site d)
    (pitch clearance : ℤ) (slot : ℕ) (positive : Bool) (i : Fin d) : Prop :=
  protectedLaneLower (center i) pitch clearance slot positive ≤ B.lower i ∧
    B.upper i ≤ protectedLaneLower (center i) pitch clearance slot positive + pitch

theorem protectedLaneLower_step (center pitch clearance : ℤ) (hp : 0 ≤ pitch)
    {s t : ℕ} (hst : s < t) :
    protectedLaneLower center pitch clearance s true + pitch ≤
        protectedLaneLower center pitch clearance t true ∧
      protectedLaneLower center pitch clearance t false + pitch ≤
        protectedLaneLower center pitch clearance s false := by
  have hst' : (s : ℤ) + 1 ≤ (t : ℤ) := by omega
  have hm := mul_le_mul_of_nonneg_right hst' hp
  simp only [protectedLaneLower, if_true, Bool.false_eq_true, if_false]
  constructor <;> nlinarith

theorem InProtectedLane.separated_of_ne_slot {d : ℕ} {B C : HalfOpenLatticeBox d}
    {center : Site d} {pitch clearance : ℤ} {s t : ℕ} {positive negative : Bool} {i : Fin d}
    (hB : InProtectedLane B center pitch clearance s positive i)
    (hC : InProtectedLane C center pitch clearance t negative i)
    (hp : 0 ≤ pitch) (hc : 0 ≤ clearance) (hst : s ≠ t) : B.SeparatedOnAxis C i := by
  have hs : 0 ≤ (s : ℤ) * pitch := mul_nonneg (Nat.cast_nonneg _) hp
  have ht : 0 ≤ (t : ℤ) * pitch := mul_nonneg (Nat.cast_nonneg _) hp
  rcases hB with ⟨hBl, hBu⟩
  rcases hC with ⟨hCl, hCu⟩
  cases positive <;> cases negative
  · rcases lt_or_gt_of_ne hst with h | h
    · have hh := (protectedLaneLower_step (center i) pitch clearance hp h).2
      exact Or.inr (hCu.trans (hh.trans hBl))
    · have hh := (protectedLaneLower_step (center i) pitch clearance hp h).2
      exact Or.inl (hBu.trans (hh.trans hCl))
  · simp only [protectedLaneLower, Bool.false_eq_true, if_false, if_true] at hBl hBu hCl hCu
    exact Or.inl (by nlinarith)
  · simp only [protectedLaneLower, Bool.false_eq_true, if_false, if_true] at hBl hBu hCl hCu
    exact Or.inr (by nlinarith)
  · rcases lt_or_gt_of_ne hst with h | h
    · have hh := (protectedLaneLower_step (center i) pitch clearance hp h).1
      exact Or.inl (hBu.trans (hh.trans hCl))
    · have hh := (protectedLaneLower_step (center i) pitch clearance hp h).1
      exact Or.inr (hCu.trans (hh.trans hBl))

theorem tube_separated_from_protectedLane {d : ℕ} {B C : HalfOpenLatticeBox d}
    {center : Site d} {extent pitch clearance : ℤ} {slot : ℕ} {side : Bool} {i : Fin d}
    (hB : center i - extent ≤ B.lower i ∧ B.upper i ≤ center i + extent)
    (hC : InProtectedLane C center pitch clearance slot side i)
    (hp : 0 ≤ pitch) (hclear : extent ≤ clearance) : B.SeparatedOnAxis C i := by
  have hs : 0 ≤ (slot : ℤ) * pitch := mul_nonneg (Nat.cast_nonneg _) hp
  rcases hC with ⟨hCl, hCu⟩
  cases side
  · simp only [protectedLaneLower, Bool.false_eq_true, if_false] at hCl hCu
    exact Or.inr (by nlinarith [hB.1])
  · simp only [protectedLaneLower, if_true] at hCl hCu
    exact Or.inl (by nlinarith [hB.2])

structure ProtectedCorePalette (B : HalfOpenLatticeBox 4) (center : Site 4)
    (extent pitch clearance : ℤ) (cuts : Finset (Fin 4)) (slot : ℕ) where
  side : Fin 4 → Bool
  cut_tube : ∀ i ∈ cuts, center i - extent ≤ B.lower i ∧ B.upper i ≤ center i + extent
  free_lane : ∀ i ∉ cuts, InProtectedLane B center pitch clearance slot (side i) i

structure ProtectedRodPalette (B : HalfOpenLatticeBox 4) (center : Site 4)
    (extent pitch clearance : ℤ) (face run : Fin 4) (slot : ℕ) where
  side : Fin 4 → Bool
  face_tube : center face - extent ≤ B.lower face ∧ B.upper face ≤ center face + extent
  free_lane : ∀ i, i ≠ face → i ≠ run →
    InProtectedLane B center pitch clearance slot (side i) i

theorem ProtectedCorePalette.core_disjoint {B C : HalfOpenLatticeBox 4}
    {center : Site 4} {extent pitch clearance : ℤ} {cuts₁ cuts₂ : Finset (Fin 4)} {s t : ℕ}
    (hB : ProtectedCorePalette B center extent pitch clearance cuts₁ s)
    (hC : ProtectedCorePalette C center extent pitch clearance cuts₂ t)
    (hcount : cuts₂.card ≤ 3) (hp : 0 ≤ pitch) (hc : 0 ≤ clearance)
    (he : extent ≤ clearance) (hst : s ≠ t) : Disjoint B.cells C.cells := by
  apply core_core_disjoint cuts₁ cuts₂ hcount
  · intro i hi hj
    exact tube_separated_from_protectedLane (hB.cut_tube i hi) (hC.free_lane i hj) hp he
  · intro i hi hj
    exact (hB.free_lane i hi).separated_of_ne_slot (hC.free_lane i hj) hp hc hst

theorem ProtectedCorePalette.rod_disjoint {B C : HalfOpenLatticeBox 4}
    {center : Site 4} {extent pitch clearance : ℤ} {cuts : Finset (Fin 4)}
    {face run : Fin 4} {s t : ℕ}
    (hB : ProtectedCorePalette B center extent pitch clearance cuts s)
    (hC : ProtectedRodPalette C center extent pitch clearance face run t)
    (hp : 0 ≤ pitch) (hc : 0 ≤ clearance) (he : extent ≤ clearance) (hst : s ≠ t) :
    Disjoint B.cells C.cells := by
  apply core_rod_disjoint cuts face run
  · intro i hi hf hr
    exact tube_separated_from_protectedLane (hB.cut_tube i hi) (hC.free_lane i hf hr) hp he
  · intro i hi hf hr
    exact (hB.free_lane i hi).separated_of_ne_slot (hC.free_lane i hf hr) hp hc hst

theorem ProtectedRodPalette.rod_disjoint {B C : HalfOpenLatticeBox 4}
    {center : Site 4} {extent pitch clearance : ℤ} {face₁ run₁ face₂ run₂ : Fin 4} {s t : ℕ}
    (hB : ProtectedRodPalette B center extent pitch clearance face₁ run₁ s)
    (hC : ProtectedRodPalette C center extent pitch clearance face₂ run₂ t)
    (hp : 0 ≤ pitch) (hc : 0 ≤ clearance) (he : extent ≤ clearance) (hst : s ≠ t) :
    Disjoint B.cells C.cells := by
  apply rod_rod_disjoint face₁ run₁ face₂ run₂
  · intro hf hr
    exact tube_separated_from_protectedLane hB.face_tube (hC.free_lane face₁ hf hr) hp he
  · intro i hf hr hf' hr'
    exact (hB.free_lane i hf hr).separated_of_ne_slot (hC.free_lane i hf' hr') hp hc hst

/-- A boundary gap is either zero or at least the prescribed padding. -/
def EndpointBoundaryPadded (lo hi padding point : ℤ) : Prop :=
  (point = lo ∨ lo + padding ≤ point) ∧ (point = hi ∨ point + padding ≤ hi)

def BoxEndpointsPadded {d : ℕ} (B stratum : HalfOpenLatticeBox d) (padding : ℤ) : Prop :=
  ∀ i, EndpointBoundaryPadded (stratum.lower i) (stratum.upper i) padding (B.lower i) ∧
    EndpointBoundaryPadded (stratum.lower i) (stratum.upper i) padding (B.upper i)

/-- Width and the two outer boundary gaps control both literal endpoints. -/
theorem boxEndpointsPadded_of_outer_gaps {d : ℕ} {B stratum : HalfOpenLatticeBox d}
    {padding : ℤ} (hn : B.IsNestedIn stratum)
    (hw : ∀ i, padding ≤ B.upper i - B.lower i)
    (hg : ∀ i, (B.lower i = stratum.lower i ∨ stratum.lower i + padding ≤ B.lower i) ∧
      (B.upper i = stratum.upper i ∨ B.upper i + padding ≤ stratum.upper i)) :
    BoxEndpointsPadded B stratum padding := by
  intro i
  have h := hn i
  have w := hw i
  exact ⟨⟨(hg i).1, Or.inr (by omega)⟩, ⟨Or.inr (by omega), (hg i).2⟩⟩

/-- Endpoint padding survives each literal correction; no sweep-through
placement or cancellation of a physical correction is used. -/
theorem SignedCompactMove.endpointRun_padded {d : ℕ} (S : SignedCompactMove d)
    (stratum : HalfOpenLatticeBox d) (padding : ℤ)
    (hs : BoxEndpointsPadded S.source stratum padding)
    (ht : BoxEndpointsPadded S.target stratum padding) (upper : Bool) :
    BoxEndpointsPadded (S.endpointRun upper) stratum padding := by
  have hb : BoxEndpointsPadded S.base stratum padding := by
    cases hf : S.forward
    · simpa [SignedCompactMove.target, hf] using ht
    · simpa [SignedCompactMove.source, hf] using hs
  have hm : BoxEndpointsPadded (S.base.translate (Pi.single S.axis (S.distance : ℤ))) stratum padding := by
    cases hf : S.forward
    · simpa [SignedCompactMove.source, hf] using hs
    · simpa [SignedCompactMove.target, hf] using ht
  intro i
  by_cases hi : i = S.axis
  · subst i
    have hb' := hb S.axis
    have hm' := hm S.axis
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.single_eq_same] at hm'
    cases upper <;>
      simp only [SignedCompactMove.endpointRun, compactRelocationRun, Bool.false_eq_true,
        if_false, if_true, HalfOpenLatticeBox.axisSlab, Function.update_self]
    · exact ⟨hb'.1, by simpa [add_comm] using hm'.1⟩
    · exact ⟨hb'.2, by simpa [add_comm] using hm'.2⟩
  · simpa only [SignedCompactMove.endpointRun, compactRelocationRun,
      HalfOpenLatticeBox.axisSlab, Function.update_of_ne hi] using hb i

end ContinuousRectangleTilings
