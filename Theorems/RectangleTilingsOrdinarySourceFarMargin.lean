import Theorems.RectangleTilingsWallCompiledLiteralCohorts
import Theorems.RectangleTilingsWallSelectedStartingStage

/-! Keep the late room needed by a collector independent of early wall contact. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.normalFarMargin_of_width {d : ℕ}
    {A R : HalfOpenLatticeBox d} (j : Fin d) (far : ℤ)
    (hWidth : R.upper j - R.lower j + 2 * far ≤ A.upper j - A.lower j) :
    far ≤ R.lower j - A.lower j ∨ far ≤ A.upper j - R.upper j := by
  omega

def EventStreamFarMargin (B : HalfOpenLatticeBox 3) (movie : Fin 4)
    (Q : HalfOpenLatticeBox 4) (normal : Fin 4) (far : ℕ) : Prop :=
  ∀ j, movie.succAbove j = normal →
    (far : ℤ) ≤ Q.lower normal - B.lower j ∨ (far : ℤ) ≤ B.upper j - Q.upper normal

def EventStreamProtectionWithFar (B : HalfOpenLatticeBox 3) (movie : Fin 4)
    (Q : HalfOpenLatticeBox 4) (normal : Fin 4) (buffer late : ℕ) (guard : ℤ) : Prop :=
  EventStreamProtection B movie Q normal buffer guard ∧
    EventStreamFarMargin B movie Q normal (max buffer late)

structure OrdinaryFarRoom (B : HalfOpenLatticeBox 3) (M buffer late mesh : ℕ)
    {ι : Type} (S : Finset ι) (carrierWidth : ι → Fin 3 → ℕ) : Prop where
  splitRoom : ∀ j, 4 * ((max buffer late : ℕ) : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j
  haloRoom : ∀ j, (mesh : ℤ) + 2 * ((max buffer late : ℕ) : ℤ) ≤ B.upper j - B.lower j
  carrierRoom : ∀ p ∈ S, ∀ j, (carrierWidth p j : ℤ) + 2 * ((max buffer late : ℕ) : ℤ) ≤
    B.upper j - B.lower j

namespace EventStreamFarMargin

theorem of_normal_readback {B R : HalfOpenLatticeBox 3} {movie normal : Fin 4}
    {Q : HalfOpenLatticeBox 4} {j : Fin 3} {far : ℕ}
    (hn : movie.succAbove j = normal)
    (hl : R.lower j ≤ Q.lower normal) (hu : Q.upper normal ≤ R.upper j)
    (h : (far : ℤ) ≤ R.lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - R.upper j) :
    EventStreamFarMargin B movie Q normal far := by
  intro i hi
  have e : i = j := Fin.succAbove_right_injective (hi.trans hn.symm)
  subst i
  exact h.imp (fun hL => by omega) (fun hU => by omega)

theorem lower_bound {B : HalfOpenLatticeBox 3} {movie normal : Fin 4}
    {Q : HalfOpenLatticeBox 4} {far floor : ℕ}
    (h : EventStreamFarMargin B movie Q normal far) (hFloor : floor ≤ far) :
    EventStreamFarMargin B movie Q normal floor :=
  fun j hj => (h j hj).imp ((Int.ofNat_le.mpr hFloor).trans ·) ((Int.ofNat_le.mpr hFloor).trans ·)

theorem reflect_movie {B : HalfOpenLatticeBox 3} {movie normal : Fin 4}
    {Q : HalfOpenLatticeBox 4} {far : ℕ} (h : EventStreamFarMargin B movie Q normal far) (c : ℤ)
    (hn : normal ≠ movie) : EventStreamFarMargin B movie (Q.reflect movie c) normal far := by
  intro j hj
  simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne hn] using h j hj

end EventStreamFarMargin

namespace StartingColumnCollar

theorem source_farMargin_of_faceWidth (C : StartingColumnCollar) (B : HalfOpenLatticeBox 3)
    (movie : Fin 4) (Q : HalfOpenLatticeBox 4) (axis : Fin 4) (k : Fin 2) (far : ℕ)
    (hAxis : axis = movie.succAbove (normal k))
    (hL : Q.lower axis = (C.face k).lower (normal k))
    (hU : Q.upper axis = (C.face k).upper (normal k))
    (hRoom : (C.collarWidth k : ℤ) + 2 * (far : ℤ) ≤ B.upper (normal k) - B.lower (normal k)) :
    EventStreamFarMargin B movie Q axis far := by
  apply EventStreamFarMargin.of_normal_readback hAxis.symm hL.ge hU.le
  apply HalfOpenLatticeBox.normalFarMargin_of_width
  simpa only [C.face_normal_width] using hRoom

end StartingColumnCollar

end ContinuousRectangleTilings
