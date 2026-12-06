import Theorems.RectangleTilingsSharedEndpointHeldGeometry
import Theorems.RectangleTilingsForeignPaddingSeparation
import Theorems.RectangleTilingsSharedRealizedUpperCap

/-! The next event's actual residue rooms have separate periodic envelopes
inside the shared machine, with a known count before any cap is compiled. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000

namespace ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

variable {κ : Type} {M : ℕ+} {events : ℕ}
  {base : HalfOpenLatticeBox 3} {J : Finset κ} {obs : κ → HalfOpenLatticeBox 3}
  {side width depth margin outerMargin guard : ℕ}
  (G : SharedMovieEndpointGrid M events base J obs side width depth margin outerMargin guard)

def eventRoomEnvelope (event : Fin events) (reverse : Bool) (padding : ℕ) (r : Fin (M : ℕ)) :
    HalfOpenLatticeBox 3 :=
  ⟨fun j => (G.room (some event, reverse, r)).lower j - (padding : ℤ),
    fun j => (G.room (some event, reverse, r)).upper j + (padding : ℤ)⟩

theorem room_inner_margin (tag : MovieEndpointTag M events) (j : Fin 3) :
    G.machine.lower j + (margin : ℤ) ≤ (G.room tag).lower j ∧
      (G.room tag).upper j + (margin : ℤ) ≤ G.machine.upper j := by
  by_cases hj : j = 0
  · subst j
    have h := G.strips tag 0 (arrayGridStrip G.machine 1 width (movieEndpointColumn tag).val) (Or.inr rfl)
    simpa only [arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)] using h
  · have h := G.strips tag j (arrayGridStrip G.machine 0 width (movieEndpointRow tag).val) (Or.inl rfl)
    simpa only [arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using h

theorem eventRoomEnvelope_geometry (event : Fin events) (reverse : Bool)
    (padding clearance : ℕ) (hGap : clearance + 2 * padding ≤ margin) :
    let room := G.room
    let E := G.eventRoomEnvelope event reverse padding
    (∀ r, (E r).IsNestedIn G.machine) ∧
    (∀ r j, (E r).upper j - (E r).lower j = ((side + 2 * padding : ℕ) : ℤ)) ∧
    Pairwise (fun r s => (E r).SeparatedBy (E s) (clearance : ℤ)) ∧
    (∀ tag, tag.1 ≠ some event → ∀ r, (room tag).SeparatedBy (E r) (clearance : ℤ)) := by
  intro room E
  have hPadding : padding ≤ margin := by omega
  have hGrow (r : Fin (M : ℕ)) (j : Fin 3) :
      (room (some event, reverse, r)).lower j - (E r).lower j ≤ (padding : ℤ) ∧
      (E r).upper j - (room (some event, reverse, r)).upper j ≤ (padding : ℤ) := by
    dsimp only [E, room, eventRoomEnvelope]
    constructor <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r j
    have hW := G.room_inner_margin (some event, reverse, r) j
    have hN := G.roomNested (some event, reverse, r) j
    change G.machine.lower j ≤ (G.room (some event, reverse, r)).lower j - (padding : ℤ) ∧
      _ ∧ (G.room (some event, reverse, r)).upper j + (padding : ℤ) ≤ G.machine.upper j
    have hPad := Int.ofNat_le.mpr hPadding
    have hNonneg := Int.natCast_nonneg padding
    exact ⟨by omega, by change (G.room (some event, reverse, r)).lower j - _ ≤
      (G.room (some event, reverse, r)).upper j + _; omega, by omega⟩
  · intro r j
    change (room (some event, reverse, r)).upper j + (padding : ℤ) -
      ((room (some event, reverse, r)).lower j - (padding : ℤ)) = _
    have h := G.roomWidth (some event, reverse, r) j
    change (room (some event, reverse, r)).upper j - (room (some event, reverse, r)).lower j = _ at h
    push_cast
    omega
  · intro r s hrs
    have h := G.roomPair (show (some event, reverse, r) ≠ (some event, reverse, s) by
      intro he; exact hrs (congrArg (fun t : MovieEndpointTag M events => t.2.2) he))
    refine HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := (padding : ℤ))
      (budgetC := (padding : ℤ)) (h.lower_gap ?_) (hGrow r) (hGrow s)
    exact_mod_cast (show clearance + padding + padding ≤ margin by omega)
  · intro tag hTag r
    have h := G.roomPair (show tag ≠ (some event, reverse, r) from fun he => hTag (congrArg Prod.fst he))
    refine HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := 0)
      (budgetC := (padding : ℤ)) (h.lower_gap ?_) (fun _ => by simp [room]) (hGrow r)
    simpa only [add_zero] using (show (clearance : ℤ) + (padding : ℤ) ≤ (margin : ℤ) by omega)

theorem eventRoomEnvelope_outerFacts (event : Fin events) (reverse : Bool)
    (padding coarse : ℕ) (hCoarse : 0 < coarse) (hMargin : padding ≤ margin)
    (hOuter : 4 * coarse ≤ outerMargin) :
    let E := G.eventRoomEnvelope event reverse padding
    (∀ r, (E r).IsNestedIn base) ∧
    (∀ r, ProjectedRodExterior.NonspanningTwo base (E r)) ∧
    ∀ r j, 4 * (coarse : ℤ) ≤ (E r).lower j - base.lower j ∧
      4 * (coarse : ℤ) ≤ base.upper j - (E r).upper j := by
  intro E
  have hRoom (r : Fin (M : ℕ)) (j : Fin 3) :
      G.machine.lower j ≤ (E r).lower j ∧ (E r).lower j ≤ (E r).upper j ∧
        (E r).upper j ≤ G.machine.upper j := by
    have h := G.room_inner_margin (some event, reverse, r) j
    have hN := G.roomNested (some event, reverse, r) j
    change G.machine.lower j ≤ (G.room (some event, reverse, r)).lower j - (padding : ℤ) ∧
      (G.room (some event, reverse, r)).lower j - (padding : ℤ) ≤
        (G.room (some event, reverse, r)).upper j + (padding : ℤ) ∧
      (G.room (some event, reverse, r)).upper j + (padding : ℤ) ≤ G.machine.upper j
    omega
  have hWall (r : Fin (M : ℕ)) (j : Fin 3) :
      4 * (coarse : ℤ) ≤ (E r).lower j - base.lower j ∧
        4 * (coarse : ℤ) ≤ base.upper j - (E r).upper j := by
    have ho := G.wall j
    have hi := hRoom r j
    have hC : 4 * (coarse : ℤ) ≤ (outerMargin : ℤ) := by exact_mod_cast hOuter
    omega
  refine ⟨fun r j => ⟨(G.nested j).1.trans (hRoom r j).1, (hRoom r j).2.1,
    (hRoom r j).2.2.trans (G.nested j).2.2⟩, ?_, hWall⟩
  intro r
  have hp : (0 : ℤ) < coarse := Int.ofNat_lt.mpr hCoarse
  exact ⟨0, 1, by decide, Or.inl (by have h := (hWall r 0).1; omega),
    Or.inl (by have h := (hWall r 1).1; omega)⟩

theorem separates_of_clearEventRoomEnvelope (event : Fin events) (reverse : Bool)
    (padding : ℕ) (r : Fin (M : ℕ)) (source X : HalfOpenLatticeBox 3)
    (hClear : source.SeparatedBy (G.eventRoomEnvelope event reverse padding r) 0)
    (hX : X.IsNestedIn (G.room (some event, reverse, r))) :
    source.SeparatedBy X (padding : ℤ) := by
  obtain ⟨j, h | h⟩ := hClear
  · have hXj := (hX j).1
    change source.upper j + 0 ≤ (G.room (some event, reverse, r)).lower j - (padding : ℤ) at h
    exact ⟨j, Or.inl (by omega)⟩
  · have hXj := (hX j).2.2
    change (G.room (some event, reverse, r)).upper j + (padding : ℤ) + 0 ≤ source.lower j at h
    exact ⟨j, Or.inr (by omega)⟩

end ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid
