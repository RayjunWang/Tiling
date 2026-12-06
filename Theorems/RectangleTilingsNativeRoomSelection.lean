import Theorems.RectangleTilingsControlledRegularEnclosures
import Theorems.RectangleTilingsForeignEnclosureGeometry
import Theorems.RectangleTilingsSparseRegularEndpointCuts
import Theorems.RectangleTilingsRodPrivateColumns

/-! Actual clipped native rooms selected around bounded physical ports. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

structure NativeRoomGeometry {κ : Type} (C bound : ℕ) (ambient : HalfOpenLatticeBox 3)
    (port room : κ → HalfOpenLatticeBox 3) : Prop where
  contains : ∀ i, (port i).IsNestedIn (room i)
  inside : ∀ i, (room i).IsNestedIn ambient
  endpoints : ∀ i, HasRegularEndpoints ambient C (room i)
  width : ∀ i j, (C : ℤ) ≤ (room i).upper j - (room i).lower j ∧
    (room i).upper j - (room i).lower j ≤ ((bound + 6 * C : ℕ) : ℤ)
  expansion : ∀ i j, (room i).upper j - (port i).upper j ≤ 3 * (C : ℤ) ∧
    (port i).lower j - (room i).lower j ≤ 3 * (C : ℤ)
  lowerPort : ∀ i j, ((port i).lower j = (room i).lower j ∧ (room i).lower j = ambient.lower j) ∨
    (C : ℤ) ≤ (port i).lower j - (room i).lower j
  upperPort : ∀ i j, ((port i).upper j = (room i).upper j ∧ (room i).upper j = ambient.upper j) ∨
    (C : ℤ) ≤ (room i).upper j - (port i).upper j

theorem exists_nativeRoomGeometry {κ : Type} [Fintype κ] (C bound : ℕ) (hC : 0 < C)
    (ambient : HalfOpenLatticeBox 3) (port : κ → HalfOpenLatticeBox 3)
    (hAmbient : ∀ j, ((bound + C : ℕ) : ℤ) ≤ ambient.upper j - ambient.lower j)
    (hNest : ∀ i, (port i).IsNestedIn ambient)
    (hPositive : ∀ i j, (port i).lower j < (port i).upper j)
    (hBound : ∀ i j, (port i).upper j - (port i).lower j ≤ (bound : ℤ))
    (hLower : ∀ i j, (port i).lower j = ambient.lower j ∨ (C : ℤ) ≤ (port i).lower j - ambient.lower j)
    (hUpper : ∀ i j, (port i).upper j = ambient.upper j ∨ (C : ℤ) ≤ ambient.upper j - (port i).upper j) :
    ∃ room, NativeRoomGeometry C bound ambient port room := by
  classical
  have hB (j : Fin 3) : (C : ℤ) ≤ ambient.upper j - ambient.lower j := by
    have h := hAmbient j
    push_cast at h
    omega
  obtain ⟨lo, hi, hlo, hhi, hContains, hPadLower, hPadUpper, hContactLower, hContactUpper⟩ :=
    exists_boundaryControlledRegularEnclosures hC ambient Finset.univ port hB
      (fun i _ => hNest i) (fun i _ => hLower i) (fun i _ => hUpper i)
  let room (i : κ) := regularBoxEnclosure ambient C (lo i) (hi i)
  have hn (i : κ) (j : Fin 3) : (room i).lower j ≤ (port i).lower j ∧
      (port i).lower j ≤ (port i).upper j ∧ (port i).upper j ≤ (room i).upper j :=
    hContains i (Finset.mem_univ _) j
  have hInside (i : κ) : (room i).IsNestedIn ambient := by
    apply regularBoxEnclosure_nested_of_ordered hC ambient (lo i) (hi i) hB (hlo i) (hhi i)
    intro j
    change (room i).lower j ≤ (room i).upper j
    have h := hn i j
    omega
  have hExpansion (i : κ) (j : Fin 3) : (room i).upper j - (port i).upper j ≤ 3 * (C : ℤ) ∧
      (port i).lower j - (room i).lower j ≤ 3 * (C : ℤ) :=
    ⟨(hPadUpper i (Finset.mem_univ _) j).2, (hPadLower i (Finset.mem_univ _) j).2⟩
  have hLowerPort (i : κ) (j : Fin 3) :
      ((port i).lower j = (room i).lower j ∧ (room i).lower j = ambient.lower j) ∨
        (C : ℤ) ≤ (port i).lower j - (room i).lower j := by
    rcases hContactLower i (Finset.mem_univ _) j with he | hg
    · exact Or.inl ⟨by have h := hn i j; have hi := hInside i j; omega,
        by have h := hn i j; have hi := hInside i j; omega⟩
    · exact Or.inr hg
  have hUpperPort (i : κ) (j : Fin 3) :
      ((port i).upper j = (room i).upper j ∧ (room i).upper j = ambient.upper j) ∨
        (C : ℤ) ≤ (room i).upper j - (port i).upper j := by
    rcases hContactUpper i (Finset.mem_univ _) j with he | hg
    · exact Or.inl ⟨by have h := hn i j; have hi := hInside i j; omega,
        by have h := hn i j; have hi := hInside i j; omega⟩
    · exact Or.inr hg
  refine ⟨room, ⟨(fun i => hContains i (Finset.mem_univ _)), hInside,
    (fun i => regularBoxEnclosure_hasRegularEndpoints ambient C (lo i) (hi i) (hlo i) (hhi i)),
    ?_, hExpansion, hLowerPort, hUpperPort⟩⟩
  intro i j
  have hN := hn i j
  have hE := hExpansion i j
  have hP := hPositive i j
  have hBnd := hBound i j
  constructor
  · rcases hLowerPort i j with ⟨hl, hlB⟩ | hl
    · rcases hUpperPort i j with ⟨hu, huB⟩ | hu
      · have hAmbient' := hAmbient j
        push_cast at hAmbient'
        omega
      · omega
    · omega
  · push_cast
    omega

def nativeRoomStart {κ : Type} (room : κ → HalfOpenLatticeBox 3) (i : κ) : ℤ := (room i).lower 0
def nativeRoomHeight {κ : Type} (room : κ → HalfOpenLatticeBox 3) (i : κ) : ℕ :=
  ((room i).upper 0 - (room i).lower 0).toNat
def nativeRoomBase {κ : Type} (room : κ → HalfOpenLatticeBox 3) (i : κ) : HalfOpenLatticeBox 2 :=
  RodPrivateColumns.transverse (room i)

theorem nativeRoom_prism_eq {κ : Type} (room : κ → HalfOpenLatticeBox 3)
    (hOrder : ∀ i, (room i).lower 0 ≤ (room i).upper 0) (i : κ) :
    tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i) = room i := by
  have hc : (nativeRoomHeight room i : ℤ) = (room i).upper 0 - (room i).lower 0 :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hOrder i))
  apply HalfOpenLatticeBox.ext
  · funext j
    exact Fin.cases rfl (fun _ => rfl) j
  · funext j
    refine Fin.cases ?_ (fun _ => rfl) j
    change (room i).lower 0 + (nativeRoomHeight room i : ℤ) = (room i).upper 0
    omega

end ContinuousRectangleTilings
