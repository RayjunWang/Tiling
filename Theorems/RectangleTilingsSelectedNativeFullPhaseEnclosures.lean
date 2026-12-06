import Theorems.RectangleTilingsNativeFullPhaseEnclosures
import Theorems.RectangleTilingsSelectedNativeCapGeometry

/-! Choose a full native producer around the actual first path, using the
same lateral phase as the cap partition and later collector. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem RawWholeFingerGeometry.exists_selectedNativeFullPhaseEnclosures
    {κ ι : Type} [Fintype κ] {firstMesh : ℕ+} {bound capDepth period : ℕ} {A : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry firstMesh bound capDepth A physical room lo hi phase period)
    {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
    {N K gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
      (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse A) lo hi phase
      N K firstMesh (wholeFingerWidth bound firstMesh capDepth) firstMesh gap margin length q y level spineY)
    (lateralPhase : Site 3) (mesh pad rim : ℕ) (hMesh : 0 < mesh) (hPad : mesh ≤ pad) (hRim : 2 * mesh ≤ rim)
    (hBound : ∀ i j, (physical i).upper j - (physical i).lower j ≤ (bound : ℤ)) :
    let H := wholeNativeEnclosure firstMesh room q y
    let expansion := 3 * (wholeFingerExpansion firstMesh capDepth : ℤ) +
      RodTerminalEscapes.radius N K firstMesh (wholeFingerWidth bound firstMesh capDepth) firstMesh gap margin
    let total := expansion + ((pad + mesh : ℕ) : ℤ)
    (∀ j ≠ (0 : Fin 3), (bound : ℤ) + 2 * expansion < A.upper j - A.lower j) →
    (∀ i j, j ≠ (0 : Fin 3) →
      ((physical i).lower j = A.lower j ∨ total + (rim : ℤ) ≤ (physical i).lower j - A.lower j) ∧
      ((physical i).upper j = A.upper j ∨ total + (rim : ℤ) ≤ A.upper j - (physical i).upper j)) →
    ∃ (E : κ → HalfOpenLatticeBox 3) (corner : κ → Fin 2 → Bool),
      (∀ i, (physical i).IsNestedIn (H i) ∧ (H i).IsNestedIn (E i) ∧ (E i).IsNestedIn A) ∧
      (∀ i, (E i).lower 0 = (room i).lower 0 ∧ (E i).upper 0 = (room i).upper 0) ∧
      (∀ i j, (physical i).lower j - (E i).lower j ≤ total ∧ (E i).upper j - (physical i).upper j ≤ total) ∧
      (∀ i (j : Fin 2), let k := j.succ
        (((E i).lower k = (H i).lower k ∧ (H i).lower k = A.lower k) ∨ (pad : ℤ) ≤ (H i).lower k - (E i).lower k) ∧
        (((E i).upper k = (H i).upper k ∧ (H i).upper k = A.upper k) ∨ (pad : ℤ) ≤ (E i).upper k - (H i).upper k) ∧
        ((E i).lower k = A.lower k ∨ (rim : ℤ) ≤ (E i).lower k - A.lower k) ∧
        ((E i).upper k = A.upper k ∨ (rim : ℤ) ≤ A.upper k - (E i).upper k) ∧
        (E i).lower k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (lateralPhase k) mesh ∧
        (E i).upper k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (lateralPhase k) mesh ∧
        (if corner i j then (E i).lower k + (pad : ℤ) ≤ (H i).lower k
          else (H i).upper k + (pad : ℤ) ≤ (E i).upper k) ∧
        (H i).upper k - (H i).lower k + (pad : ℤ) ≤ (E i).upper k - (E i).lower k) := by
  intro H expansion total hAmbient hWall
  have hEnd (i : κ) : nativeRoomStart room i + (nativeRoomHeight room i : ℤ) = (room i).upper 0 := by
    rw [G.source_height_cast]
    dsimp only [nativeRoomStart]
    omega
  have hEH (i : κ) : (H i).lower 0 = (room i).lower 0 ∧ (H i).upper 0 = (room i).upper 0 := ⟨rfl, hEnd i⟩
  have hInside (i : κ) : (H i).IsNestedIn A := by
    intro j
    refine Fin.cases ?_ (fun j => S.native_hull_nested firstMesh.pos i j) j
    rw [(hEH i).1, (hEH i).2]
    exact G.inside i 0
  have hSource (i : κ) : (physical i).IsNestedIn (H i) := by
    intro j
    refine Fin.cases ?_ (fun j => G.physical_nested_native_hull S i j) j
    rw [(hEH i).1, (hEH i).2]
    exact G.contains i 0
  have hExpand (i : κ) (j : Fin 3) : (H i).upper j - (physical i).upper j ≤ expansion ∧
      (physical i).lower j - (H i).lower j ≤ expansion := G.nativeProducer_physical_expansion S i j
  have hL (i : κ) (j : Fin 3) (hj : j ≠ 0) :
      (H i).lower j ≠ A.lower j ∨ (H i).upper j ≠ A.upper j := by
    by_contra hn
    push Not at hn
    have h := hExpand i j
    have hA := hAmbient j hj
    have hb := hBound i j
    omega
  have hGuard (i : κ) (j : Fin 3) (hj : j ≠ 0) :
      ((H i).lower j = A.lower j ∨ ((pad + mesh + rim : ℕ) : ℤ) ≤ (H i).lower j - A.lower j) ∧
      ((H i).upper j = A.upper j ∨ ((pad + mesh + rim : ℕ) : ℤ) ≤ A.upper j - (H i).upper j) := by
    have h := hExpand i j
    have hl := hInside i j
    have hs := hSource i j
    have hw := hWall i j hj
    dsimp only [total] at hw
    push_cast at hw ⊢
    exact ⟨hw.1.imp (by intro he; omega) (by intro he; omega),
      hw.2.imp (by intro he; omega) (by intro he; omega)⟩
  choose E corner hOld hIn hE0 hE1 hGrowth hData using fun i =>
    A.exists_nativeFullPhaseEnclosure (H i) lateralPhase mesh pad rim hMesh hPad hRim (hInside i) (hL i) (hGuard i)
  refine ⟨E, corner, (fun i => ⟨hSource i, hOld i, hIn i⟩),
    (fun i => ⟨(hE0 i).trans (hEH i).1, (hE1 i).trans (hEH i).2⟩), ?_, ?_⟩
  · intro i j
    have h := hExpand i j
    have he := hGrowth i j
    dsimp only [total]
    omega
  · intro i j k
    obtain ⟨hLo, hHi, hlo, hhi, hCL, hCU, hC, hW⟩ := hData i j
    exact ⟨(by split at hLo <;> rename_i hs <;> first | exact Or.inl ⟨hLo, hs⟩ | exact Or.inr hLo),
      (by split at hHi <;> rename_i hs <;> first | exact Or.inl ⟨hHi, hs⟩ | exact Or.inr hHi),
      hlo, hhi, hCL, hCU, hC, hW⟩

end ContinuousRectangleTilings

