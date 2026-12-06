import Theorems.RectangleTilingsActualCapRoomEmission
import Theorems.RectangleTilingsCausalOrdinaryArrayState

/-! The real upper-cap carriers initialize the backward chronology in
their own endpoint compartment, with the other holding rooms empty. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {T : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X T regularGuard lookWidth lookReach}
  {events side width depth margin outerMargin reserveGap : ℕ}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
  (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obstacle side width depth margin outerMargin reserveGap)
  {scale aperture arrayBound portBound arrayGap : ℕ} {guard : ℤ}
  {rows cols n : ℕ} {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard obstacle J
    rows cols width depth side margin arrayGap reserveGap n row col)

def actualEndpointPlacement (guardGap : ℕ)
    (hNest : ∀ p ∈ Z.array.carriers,
      (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn (G.room (upperCapEndpointTag M events top)))
    (hPair : (Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (guardGap : ℤ)) :
    EndpointArrayPlacement G.room true guardGap Z.array where
  tag := fun _ => upperCapEndpointTag M events top
  side := fun _ _ => rfl
  residue := fun p hp => congrArg (fun h : ℕ => h % (M : ℕ)) (Z.array_heights p hp).symm
  nested := hNest
  sameRoomSeparated := fun _ hp _ hq hn _ => hPair hp hq hn

def actualInwardCapState (mesh guardGap slotsPerBirth arraysPerSlot : ℕ)
    (hNest : ∀ p ∈ Z.array.carriers,
      (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn (G.room (upperCapEndpointTag M events top)))
    (hPair : (Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (guardGap : ℤ)) :
    CausalOrdinaryArrayState G.room true mesh guardGap slotsPerBirth arraysPerSlot (Z.array.waitingDual M) 0 (Z.array.waitingDual M) :=
  CausalOrdinaryArrayState.start ((Z.actualEndpointPlacement G guardGap hNest hPair).beforeCell_reflected_of_cap (fun _ _ => rfl))

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput
