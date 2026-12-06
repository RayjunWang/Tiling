import Theorems.RectangleTilingsNativeCorePrefix
import Theorems.RectangleTilingsAttachExteriorCharts

/-! Actual fat contacts along the native interior prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

private theorem CorridorRoomProfile.outerFatContact
    {B C R S : HalfOpenLatticeBox 3} {axis : Fin 3} {side : Bool} {width : ℤ}
    (p : CorridorRoomProfile B C R S axis side)
    (h : ∀ j ≠ axis, width ≤ R.upper j - R.lower j) :
    FatRectangularFaceAdjacent width B R := by
  refine ⟨axis, ?_, ?_⟩
  · cases side
    · exact Or.inl p.end_face
    · exact Or.inr p.end_face
  · intro j hj
    have hs := p.transverse j hj
    rw [← hs.1, ← hs.2.1, min_self, max_self]
    exact h j hj

def FixedApertureBentExit.nativePathBox
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) : Fin 7 → HalfOpenLatticeBox 3 :=
  ![X.native.literalArmCore, X.native.outerLink, placedGridRoom T X.native.site,
    placedGridBend T X.native.site X.far (openCornerTurnAxis axis) (s (openCornerTurnAxis axis)) false,
    placedGridRoom T X.far, nativeDeliveryColumn (nativeBeforeLanding R (s 2) plane) T X.far (s 2),
    nativeLandingRoom R T wing X.far (s 2) plane]

theorem FixedApertureBentExit.nativePathBox_cover
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) :
    (Finset.univ.biUnion fun k => (X.nativePathBox R wing plane k).finsetCells) = X.nativePathCore R wing plane := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, FixedApertureBentExit.nativePathCore,
    StackedPhysicalExit.bentTrackCells, Finset.mem_union]
  constructor
  · rintro ⟨k, h⟩
    fin_cases k
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl h)))))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro (((h | (((h | h) | h) | h)) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
    · exact ⟨6, h⟩

/-- The actual seven inner primitives are connected through six full
or inherited-width faces, from the original terminal to the late landing. -/
theorem FixedApertureBentExit.nativePathBox_connected
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (width : ℕ) (hW : width ≤ T) :
    let B := X.nativePathBox R wing plane
    ∀ k, Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent (width : ℤ) (B u) (B v)) 0 k := by
  intro B k
  let q := openCornerTurnAxis axis
  let E := X.native
  have hT : (width : ℤ) ≤ T := Int.ofNat_le.mpr hW
  have h3 : (width : ℤ) ≤ 3 * (T : ℤ) := by omega
  have hRoom (p : Site 3) (j : Fin 3) :
      (width : ℤ) ≤ (placedGridRoom T p).upper j - (placedGridRoom T p).lower j := by
    simpa [placedGridRoom] using h3
  have lower {U V : HalfOpenLatticeBox 3} {g : ℤ} (h : (width : ℤ) ≤ g)
      (e : FatRectangularFaceAdjacent g U V) : FatRectangularFaceAdjacent (width : ℤ) U V := by
    obtain ⟨j, hj, hT⟩ := e
    exact ⟨j, hj, fun i hi => h.trans (hT i hi)⟩
  have e01 : FatRectangularFaceAdjacent (width : ℤ) (B 0) (B 1) :=
    lower h3 X.literalArmCore_joins_link
  have e12 : FatRectangularFaceAdjacent (width : ℤ) (B 1) (B 2) :=
    E.profile.outerFatContact (fun j _ => hRoom E.site j)
  obtain ⟨pL, pR⟩ := placedGridBend_roomProfiles T E.site X.far q (s q)
    (fun j hj => (X.same j hj).symm)
  have e23 : FatRectangularFaceAdjacent (width : ℤ) (B 2) (B 3) := by
    obtain ⟨i, hi, hW⟩ := pL.outerFatContact (fun j _ => hRoom E.site j)
    refine ⟨i, hi.symm, ?_⟩
    intro j hj
    rw [min_comm, max_comm]
    exact hW j hj
  have e34 : FatRectangularFaceAdjacent (width : ℤ) (B 3) (B 4) :=
    pR.outerFatContact (fun j _ => hRoom X.far j)
  have e45 : FatRectangularFaceAdjacent (width : ℤ) (B 4) (B 5) :=
    lower hT (nativeDeliveryColumn_joins_farRoom (nativeBeforeLanding R (s 2) plane) T X.far (s 2))
  have e56 : FatRectangularFaceAdjacent (width : ℤ) (B 5) (B 6) :=
    lower hT (nativeLandingRoom_delivery_contact R T wing X.far (s 2) plane)
  let adj (u v : Fin 7) := FatRectangularFaceAdjacent (width : ℤ) (B u) (B v)
  have h1 : Relation.ReflTransGen adj 0 1 := .single e01
  have h2 : Relation.ReflTransGen adj 0 2 := h1.tail e12
  have h3' : Relation.ReflTransGen adj 0 3 := h2.tail e23
  have h4 : Relation.ReflTransGen adj 0 4 := h3'.tail e34
  have h5 : Relation.ReflTransGen adj 0 5 := h4.tail e45
  have h6 : Relation.ReflTransGen adj 0 6 := h5.tail e56
  fin_cases k
  · exact .refl
  · exact h1
  · exact h2
  · exact h3'
  · exact h4
  · exact h5
  · exact h6

end ContinuousRectangleTilings
