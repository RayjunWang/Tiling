import Theorems.RectangleTilingsColoredMarkers
import Theorems.RectangleTilingsRegulatedCover

set_option autoImplicit false

namespace ContinuousRectangleTilings

noncomputable def markerCode {d n : ℕ} (M : Set (FreeBinaryShift d))
    (c : FreeBinaryShift d → Site d → Fin n) (x : FreeBinaryShift d) (u : Site d) :
    Option ℕ :=
  if markerConfiguration M x u then some (c x u).val else none

theorem markerCode_eq_some_iff {d n : ℕ} (M : Set (FreeBinaryShift d))
    (c : FreeBinaryShift d → Site d → Fin n)
    (x : FreeBinaryShift d) (u : Site d) (k : ℕ) :
    markerCode M c x u = some k ↔ u ∈ markerPositions M x ∧ (c x u).val = k := by
  rw [← markerConfiguration_true_set M x]
  change (if markerConfiguration M x u then some (c x u).val else none) = some k ↔
    markerConfiguration M x u = true ∧ (c x u).val = k
  cases markerConfiguration M x u <;> simp


theorem markerCode_isClopen_fiber {d n : ℕ} {M : Set (FreeBinaryShift d)}
    (hM : IsClopen M) {c : FreeBinaryShift d → Site d → Fin n} (hc : Continuous c)
    (u : Site d) (k : Option ℕ) : IsClopen {x | markerCode M c x u = k} := by
  let f : FreeBinaryShift d → Bool × Fin n := fun x => (markerConfiguration M x u, c x u)
  have hf : Continuous f := ((continuous_apply u).comp (continuous_markerConfiguration hM)).prodMk
    ((continuous_apply u).comp hc)
  let S : Set (Bool × Fin n) := {a | (if a.1 then some a.2.val else none) = k}
  change IsClopen (f ⁻¹' S)
  exact ⟨(isClosed_discrete S).preimage hf, (isOpen_discrete S).preimage hf⟩

theorem markerCode_equivariant {d n : ℕ} (M : Set (FreeBinaryShift d))
    {c : FreeBinaryShift d → Site d → Fin n}
    (heq : ∀ g x, c (shiftFree g x) = shift g (c x))
    (g : Site d) (x : FreeBinaryShift d) :
    markerCode M c (shiftFree g x) = shift g (markerCode M c x) := by
  funext u
  unfold markerCode
  rw [markerConfiguration_equivariant, heq]
  rfl

/-- The same finite adjustment parameters can be used on all configurations. -/
structure RegulatedFaceFamily (d nearFactor gap : ℕ) where
  scale : ℕ
  scale_pos : 0 < scale
  room : ℕ
  radius : ℕ
  colors : ℕ
  packing : ℕ
  code : FreeBinaryShift d → Site d → Option ℕ
  code_isClopen : ∀ u k, IsClopen {x | code x u = k}
  code_equivariant : ∀ g x, code (shiftFree g x) = shift g (code x)
  ready (x : FreeBinaryShift d) : FaceAdjustment.Ready
    ⟨code x, scale, radius, room, gap⟩ colors packing
  distance_le : 6 * (scale + room) + nearFactor * scale ≤ radius
  gap_lt_width : gap < 2 * scale + 1
  width_le : 2 * scale + 1 + 2 * room ≤ 3 * scale

namespace RegulatedFaceFamily

variable {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)

def adjustment (x : FreeBinaryShift d) : FaceAdjustment d :=
  ⟨F.code x, F.scale, F.radius, F.room, gap⟩

noncomputable def cover (x : FreeBinaryShift d) : BoundedMarkerBoxCover d :=
  (F.ready x).cover

theorem adjustment_equivariant (g : Site d) (x : FreeBinaryShift d) :
    F.adjustment (shiftFree g x) = (F.adjustment x).translated g := by
  unfold adjustment
  rw [F.code_equivariant]
  rfl

end RegulatedFaceFamily


theorem exists_regulatedFaceFamily (d nearFactor gap : ℕ) :
    Nonempty (RegulatedFaceFamily d nearFactor gap) := by
  let K := nearFactor + 8
  let m := 2 * (2 * K + 1) ^ d
  let room := 10 * (m + 1) * (gap + 1)
  let R := 10 * room
  let radius := K * (R + 1)
  obtain ⟨M, hM, hmarks, c, hc, heq, hproper⟩ := exists_uniform_colored_lattice_markers d R K
  have hb : m * (2 * gap + 1) < room + 1 := by
    dsimp only [room]
    nlinarith
  have hroom : gap + 1 ≤ room := by
    dsimp only [room]
    have p : 1 ≤ 10 * (m + 1) := by omega
    simpa only [one_mul] using Nat.mul_le_mul_right (gap + 1) p
  have hnear : 6 * (R + room) + nearFactor * R ≤ radius := by
    have h₁ : 6 * (R + room) ≤ 7 * R := by dsimp [R]; omega
    have h₂ : (7 + nearFactor) * R ≤ K * R :=
      Nat.mul_le_mul_right R (by dsimp [K]; omega)
    have h₃ : K * R ≤ radius := Nat.mul_le_mul_left K (Nat.le_succ R)
    calc
      _ ≤ 7 * R + nearFactor * R := Nat.add_le_add_right h₁ _
      _ = (7 + nearFactor) * R := (Nat.add_mul _ _ _).symm
      _ ≤ _ := h₂.trans h₃
  have hclose : 2 * (R + room) ≤ radius := by omega
  let code := markerCode M c
  have hmark (x : FreeBinaryShift d) :
      (⟨code x, R, radius, room, gap⟩ : FaceAdjustment d).markers = markerPositions M x := by
    ext u
    change (∃ k, code x u = some k) ↔ _
    constructor
    · rintro ⟨k, h⟩
      exact ((markerCode_eq_some_iff M c x u k).mp h).1
    · intro hu
      exact ⟨(c x u).val, (markerCode_eq_some_iff M c x u _).mpr ⟨hu, rfl⟩⟩
  refine ⟨{
    scale := R
    scale_pos := by dsimp [R]; omega
    room := room
    radius := radius
    colors := uniformMarkerColorCount d K
    packing := K
    code := code
    code_isClopen := markerCode_isClopen_fiber hM hc
    code_equivariant := markerCode_equivariant M heq
    ready := ?_
    distance_le := hnear
    gap_lt_width := by dsimp [R]; omega
    width_le := by dsimp [R]; omega }⟩
  intro x
  refine ⟨?_, ?_, ?_, le_rfl, hb, hclose, ?_⟩
  · intro s k hs
    have h : (c x s).val = k := ((markerCode_eq_some_iff M c x s k).mp hs).2
    exact h ▸ (c x s).isLt
  · rw [hmark x]
    exact (hmarks x).1
  · rw [hmark x]
    exact (hmarks x).2
  · intro s t k hs ht hclose'
    by_contra hst
    obtain ⟨hsm, hsc⟩ := (markerCode_eq_some_iff M c x s k).mp hs
    obtain ⟨htm, htc⟩ := (markerCode_eq_some_iff M c x t k).mp ht
    exact hproper x s t hsm htm hst hclose'.symm (Fin.ext (hsc.trans htc.symm))

end ContinuousRectangleTilings
