import Theorems.RectangleTilingsFixedArrayEnds
import Theorems.RectangleTilingsExactArrayIndex

/-! Fixed outside carriers and their exact residue inventories. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)}

def Atom.carrier (a : Atom P) : ArrayCarrier P := (a.tile, a.anchor)

namespace ArrayBoundary

variable {movie : Fin 4} {scale : ℕ}

def residueInventory (M : ℕ+) (A : ArrayBoundary P movie scale) : Multiset (Atom P) :=
  A.carriers.val.map fun p => (A.atom p).heightResidue M

theorem residueInventory_carriers (M : ℕ+) (A : ArrayBoundary P movie scale) :
    (A.residueInventory M).map Atom.carrier = A.carriers.val := by
  simp only [residueInventory, Multiset.map_map]
  change A.carriers.val.map (fun p => p) = A.carriers.val
  exact Multiset.map_id _

theorem mem_residueInventory (M : ℕ+) (A : ArrayBoundary P movie scale) (a : Atom P) :
    a ∈ A.residueInventory M ↔ a.carrier ∈ A.carriers ∧ a = (A.atom a.carrier).heightResidue M := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp h
    exact ⟨hp, rfl⟩
  · rintro ⟨hp, he⟩
    exact Multiset.mem_map.mpr ⟨a.carrier, hp, he.symm⟩

theorem carriers_of_keyInventory {ι : Type*} (A : ArrayBoundary P movie scale)
    (I : Finset ι) (key : ι → ArrayCarrier P) (hVal : I.val.map key = A.carriers.val) :
    I.image key = A.carriers ∧ Set.InjOn key (I : Set ι) := by
  have hN : (I.val.map key).Nodup := by rw [hVal]; exact A.carriers.nodup
  refine ⟨?_, fun p hp q hq he => Multiset.inj_on_of_nodup_map hN p hp q hq he⟩
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have h : key q ∈ I.val.map key := Multiset.mem_map.mpr ⟨q, hq, rfl⟩
    rwa [hVal] at h
  · intro hp
    have h : p ∈ I.val.map key := by rw [hVal]; exact hp
    obtain ⟨q, hq, he⟩ := Multiset.mem_map.mp h
    exact Finset.mem_image.mpr ⟨q, hq, he⟩

/-- Fixed input carriers occupy row zero and the death-residue column. -/
def InputRoomSlots (M : ℕ+) (A : ArrayBoundary P movie scale)
    (room : HalfOpenLatticeBox 3) (width gap : ℕ) : Prop :=
  ∀ p ∈ A.carriers, ∀ k G,
    (G = arrayGridStrip room 0 width 0 ∨
      G = arrayGridStrip room 1 width (A.height p % (M : ℕ) + 1)) →
    (G : HalfOpenLatticeBox 3).lower k + (gap : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).lower k ∧
      (arrayFootprint movie (A.atom p) scale).upper k + (gap : ℤ) ≤ G.upper k

/-- Fixed output carriers occupy their birth-residue row and column zero. -/
def OutputRoomSlots (M : ℕ+) (A : ArrayBoundary P movie scale)
    (room : HalfOpenLatticeBox 3) (width gap : ℕ) : Prop :=
  ∀ p ∈ A.carriers, ∀ k G,
    (G = arrayGridStrip room 0 width (A.height p % (M : ℕ) + 1) ∨
      G = arrayGridStrip room 1 width 0) →
    (G : HalfOpenLatticeBox 3).lower k + (gap : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).lower k ∧
      (arrayFootprint movie (A.atom p) scale).upper k + (gap : ℤ) ≤ G.upper k

end ArrayBoundary

namespace ArrayTrack

theorem exists_indexed_catalogue (T : Multiset (ArrayTrack P)) :
    ∃ t : Fin T.card → ArrayTrack P, (Finset.univ : Finset (Fin T.card)).val.map t = T := by
  induction T using Quotient.inductionOn with
  | h l =>
    change ∃ t : Fin l.length → ArrayTrack P, (Finset.univ : Finset (Fin l.length)).val.map t = (l : Multiset _)
    exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]⟩

def RoomFits (M : ℕ+) (movie : Fin 4) (scale : ℕ) (room : HalfOpenLatticeBox 3)
    (width gap : ℕ) (t : ArrayTrack P) (a : Atom P) : Prop :=
  ∀ k G,
    (G = arrayGridStrip room 0 width (t.birthRow M).val ∨
      G = arrayGridStrip room 1 width (t.deathColumn M movie).val) →
    (G : HalfOpenLatticeBox 3).lower k + (gap : ℤ) ≤ (arrayFootprint movie a scale).lower k ∧
      (arrayFootprint movie a scale).upper k + (gap : ℤ) ≤ G.upper k

theorem indexed_inputInventory {ι : Type*} (I : Finset ι) (t : ι → ArrayTrack P) :
    inputInventory (I.val.map t) = (I.filter fun p => (t p).kind = .input).val.map (fun p => (t p).source) := by
  simp only [inputInventory, Multiset.filter_map, Multiset.map_map, Function.comp_def, Finset.filter_val]

theorem indexed_outputInventory {ι : Type*} (M : ℕ+) (movie : Fin 4)
    (I : Finset ι) (t : ι → ArrayTrack P) :
    outputInventory (I.val.map t) M movie = (I.filter fun p => (t p).kind = .output).val.map
      (fun p => ((t p).after movie).heightResidue M) := by
  simp only [outputInventory, Multiset.filter_map, Multiset.map_map, Function.comp_def, Finset.filter_val]

theorem input_source_readback {ι : Type*} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (A : ArrayBoundary P movie scale) (I : Finset ι) (t : ι → ArrayTrack P)
    (hRead : inputInventory (I.val.map t) = A.residueInventory M)
    (p : ι) (hp : p ∈ I) (hKind : (t p).kind = .input) :
    (t p).source.carrier ∈ A.carriers ∧
      (t p).source = (A.atom (t p).source.carrier).heightResidue M := by
  apply (A.mem_residueInventory M _).mp
  rw [← hRead, indexed_inputInventory]
  exact Multiset.mem_map.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hKind⟩, rfl⟩

theorem output_source_readback {ι : Type*} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (A : ArrayBoundary P movie scale) (I : Finset ι) (t : ι → ArrayTrack P)
    (hRead : outputInventory (I.val.map t) M movie = A.residueInventory M)
    (p : ι) (hp : p ∈ I) (hKind : (t p).kind = .output) (hHeight : (t p).source.height < (M : ℕ)) :
    (t p).source.carrier ∈ A.carriers ∧
      (t p).source = (A.atom (t p).source.carrier).heightResidue M := by
  apply (A.mem_residueInventory M _).mp
  rw [← hRead, indexed_outputInventory]
  refine Multiset.mem_map.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hKind⟩, ?_⟩
  simp only [after, hKind, reduceCtorEq, if_false]
  apply Atom.ext
  · rfl
  · rfl
  · exact Nat.mod_eq_of_lt hHeight

theorem input_carriers_val {ι : Type*} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (A : ArrayBoundary P movie scale) (I : Finset ι) (t : ι → ArrayTrack P)
    (hRead : inputInventory (I.val.map t) = A.residueInventory M) :
    (I.filter fun p => (t p).kind = .input).val.map (fun p => (t p).source.carrier) = A.carriers.val := by
  have h := congrArg (Multiset.map Atom.carrier) hRead
  rw [indexed_inputInventory, A.residueInventory_carriers M, Multiset.map_map] at h
  exact h

theorem output_carriers_val {ι : Type*} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (A : ArrayBoundary P movie scale) (I : Finset ι) (t : ι → ArrayTrack P)
    (hRead : outputInventory (I.val.map t) M movie = A.residueInventory M) :
    (I.filter fun p => (t p).kind = .output).val.map (fun p => (t p).source.carrier) = A.carriers.val := by
  have h := congrArg (Multiset.map Atom.carrier) hRead
  rw [indexed_outputInventory, A.residueInventory_carriers M, Multiset.map_map] at h
  have he (p : ι) : (((t p).after movie).heightResidue M).carrier = (t p).source.carrier := by
    exact Prod.ext ((t p).after_tile_anchor movie).1 ((t p).after_tile_anchor movie).2
  simpa only [Function.comp_apply, he] using h

theorem input_roomFits {ι : Type*} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (A : ArrayBoundary P movie scale) (I : Finset ι) (t : ι → ArrayTrack P)
    (hRead : inputInventory (I.val.map t) = A.residueInventory M)
    (room : HalfOpenLatticeBox 3) (width gap : ℕ) (hSlots : A.InputRoomSlots M room width gap)
    (p : ι) (hp : p ∈ I) (hKind : (t p).kind = .input) :
    RoomFits M movie scale room width gap (t p) (t p).source := by
  obtain ⟨q, hq, hS⟩ : ∃ q ∈ A.carriers, (t p).source = (A.atom q).heightResidue M := by
    have h := input_source_readback M A I t hRead p hp hKind
    exact ⟨_, h.1, h.2⟩
  intro k G hG
  have hF : arrayFootprint movie (t p).source scale = arrayFootprint movie (A.atom q) scale := by
    rw [hS]
    rfl
  rw [hF]
  apply hSlots q hq k G
  rcases hG with hG | hG
  · left
    simpa only [birthRow, hKind, if_pos, Fin.val_zero] using hG
  · right
    simpa [deathColumn, after, hKind, hS, Atom.heightResidue, ArrayBoundary.atom, Nat.mod_mod] using hG

theorem output_roomFits {ι : Type*} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (A : ArrayBoundary P movie scale) (I : Finset ι) (t : ι → ArrayTrack P)
    (hRead : outputInventory (I.val.map t) M movie = A.residueInventory M)
    (room : HalfOpenLatticeBox 3) (width gap : ℕ) (hSlots : A.OutputRoomSlots M room width gap)
    (p : ι) (hp : p ∈ I) (hKind : (t p).kind = .output) (hHeight : (t p).source.height < (M : ℕ)) :
    RoomFits M movie scale room width gap (t p) (t p).source := by
  obtain ⟨q, hq, hS⟩ : ∃ q ∈ A.carriers, (t p).source = (A.atom q).heightResidue M := by
    have h := output_source_readback M A I t hRead p hp hKind hHeight
    exact ⟨_, h.1, h.2⟩
  intro k G hG
  have hF : arrayFootprint movie (t p).source scale = arrayFootprint movie (A.atom q) scale := by
    rw [hS]
    rfl
  rw [hF]
  apply hSlots q hq k G
  rcases hG with hG | hG
  · left
    simpa [birthRow, hKind, hS, Atom.heightResidue, ArrayBoundary.atom, Nat.mod_mod] using hG
  · right
    simpa only [deathColumn, hKind, if_pos, Fin.val_zero] using hG

end ArrayTrack

/-- The endpoint slots separate input and output families from each
other. Within each family the actual outside separation and exact
inventory multiplicity rule out duplicate fixed carriers. -/
theorem exists_outsideArrayTrackPlacement_with_fixed_ends {movie : Fin 4} {scale : ℕ}
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (n gap width : ℕ) (ha : Nat.ModEq (M : ℕ) scale 1)
    (room : HalfOpenLatticeBox 3) (t : Fin n → ArrayTrack P)
    (A B : ArrayBoundary P movie scale)
    (hInput : ArrayTrack.inputInventory ((Finset.univ : Finset (Fin n)).val.map t) = A.residueInventory M)
    (hOutput : ArrayTrack.outputInventory ((Finset.univ : Finset (Fin n)).val.map t) M movie = B.residueInventory M)
    (hHeight : ∀ j, (t j).source.height < (M : ℕ))
    (hInputSlots : A.InputRoomSlots M room width gap) (hOutputSlots : B.OutputRoomSlots M room width gap)
    (hInputSep : (A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (A.atom p) scale).SeparatedBy (arrayFootprint movie (A.atom q) scale) (gap : ℤ))
    (hOutputSep : (B.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (B.atom p) scale).SeparatedBy (arrayFootprint movie (B.atom q) scale) (gap : ℤ))
    (hWide : footprintPackingWidth (M : ℕ) scale gap n ≤ width)
    (hDepth : (footprintPackingWidth (M : ℕ) scale gap n : ℤ) ≤ room.upper 2 - room.lower 2)
    (hRows : (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ) ≤ room.upper 0 - room.lower 0)
    (hCols : (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ) ≤ room.upper 1 - room.lower 1) :
    ∃ placed : Fin n → Atom P,
      (∀ j, (t j).kind = .input ∨ (t j).kind = .output → placed j = (t j).source) ∧
      (∀ j, (placed j).tile = (t j).source.tile ∧ (placed j).height = (t j).source.height ∧
        (t j).source.height < (M : ℕ) ∧ footprintCharge M movie (placed j) = footprintCharge M movie (t j).source) ∧
      (∀ j, ArrayTrack.RoomFits M movie scale room width gap (t j) (placed j)) ∧
      Pairwise (fun j k => (arrayFootprint movie (placed j) scale).SeparatedBy
        (arrayFootprint movie (placed k) scale) (gap : ℤ)) ∧
      ((Finset.univ.filter fun j => (t j).kind = .input).image fun j => (placed j).carrier) = A.carriers ∧
      ((Finset.univ.filter fun j => (t j).kind = .output).image fun j => (placed j).carrier) = B.carriers := by
  let I : Finset (Fin n) := Finset.univ
  let key (j : Fin n) := (t j).source.carrier
  have hInVal := ArrayTrack.input_carriers_val M A I t hInput
  have hOutVal := ArrayTrack.output_carriers_val M B I t hOutput
  obtain ⟨hInImage, hInInj⟩ := A.carriers_of_keyInventory (I.filter fun j => (t j).kind = .input) key hInVal
  obtain ⟨hOutImage, hOutInj⟩ := B.carriers_of_keyInventory (I.filter fun j => (t j).kind = .output) key hOutVal
  have hFits (j : Fin n) (hj : (t j).kind = .input ∨ (t j).kind = .output) :
      ArrayTrack.RoomFits M movie scale room width gap (t j) (t j).source := by
    rcases hj with hj | hj
    · exact ArrayTrack.input_roomFits M A I t hInput room width gap hInputSlots j (Finset.mem_univ _) hj
    · exact ArrayTrack.output_roomFits M B I t hOutput room width gap hOutputSlots j (Finset.mem_univ _) hj (hHeight j)
  have hCross (j k : Fin n) (hj : (t j).kind = .input) (hk : (t k).kind = .output) :
      (arrayFootprint movie (t j).source scale).SeparatedBy (arrayFootprint movie (t k).source scale) (gap : ℤ) := by
    have hNe : ((t j).birthRow M).val ≠ ((t k).birthRow M).val := by
      intro he
      have hj0 := ((t j).birthRow_eq_zero_iff M).mpr hj
      have hk0 := (Fin.ext he).symm.trans hj0
      have hki := ((t k).birthRow_eq_zero_iff M).mp hk0
      simp only [hk, reduceCtorEq] at hki
    exact arrayGridStrip_separated_inside room 0 width _ _ gap hNe _ _
      (hFits j (Or.inl hj) 0 _ (Or.inl rfl)) (hFits k (Or.inr hk) 0 _ (Or.inl rfl))
  have hFixedSep (j k : Fin n) (hne : j ≠ k)
      (hj : (t j).kind = .input ∨ (t j).kind = .output)
      (hk : (t k).kind = .input ∨ (t k).kind = .output) :
      (arrayFootprint movie (t j).source scale).SeparatedBy (arrayFootprint movie (t k).source scale) (gap : ℤ) := by
    rcases hj with hj | hj <;> rcases hk with hk | hk
    · have hJ := ArrayTrack.input_source_readback M A I t hInput j (Finset.mem_univ _) hj
      have hK := ArrayTrack.input_source_readback M A I t hInput k (Finset.mem_univ _) hk
      have hKey : key j ≠ key k := fun he => hne (hInInj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩) he)
      have hFj : arrayFootprint movie (t j).source scale = arrayFootprint movie (A.atom (key j)) scale :=
        (congrArg (fun a => arrayFootprint movie a scale) hJ.2).trans rfl
      have hFk : arrayFootprint movie (t k).source scale = arrayFootprint movie (A.atom (key k)) scale :=
        (congrArg (fun a => arrayFootprint movie a scale) hK.2).trans rfl
      rw [hFj, hFk]
      exact hInputSep hJ.1 hK.1 hKey
    · exact hCross j k hj hk
    · obtain ⟨axis, hh⟩ := hCross k j hk hj
      exact ⟨axis, hh.symm⟩
    · have hJ := ArrayTrack.output_source_readback M B I t hOutput j (Finset.mem_univ _) hj (hHeight j)
      have hK := ArrayTrack.output_source_readback M B I t hOutput k (Finset.mem_univ _) hk (hHeight k)
      have hKey : key j ≠ key k := fun he => hne (hOutInj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩) he)
      have hFj : arrayFootprint movie (t j).source scale = arrayFootprint movie (B.atom (key j)) scale :=
        (congrArg (fun a => arrayFootprint movie a scale) hJ.2).trans rfl
      have hFk : arrayFootprint movie (t k).source scale = arrayFootprint movie (B.atom (key k)) scale :=
        (congrArg (fun a => arrayFootprint movie a scale) hK.2).trans rfl
      rw [hFj, hFk]
      exact hOutputSep hJ.1 hK.1 hKey
  obtain ⟨placed, hFixed, hPlace, hFit, hSep⟩ := exists_arrayTrackPlacement_with_fixed_ends M movie hM
    n scale gap width ha room t hWide hDepth hRows hCols hFits hFixedSep
  have hKey (j : Fin n) (hj : (t j).kind = .input ∨ (t j).kind = .output) :
      (placed j).carrier = key j := congrArg Atom.carrier (hFixed j hj)
  refine ⟨placed, hFixed, ?_, hFit, hSep, ?_, ?_⟩
  · intro j
    refine ⟨(hPlace j).1, (hPlace j).2.1, hHeight j, ?_⟩
    have h := footprintCharge_anchor_congr M movie (t j).source (placed j).anchor (hPlace j).2.2
    rw [← h]
    unfold footprintCharge
    rw [(hPlace j).1]
  · calc
      _ = (I.filter fun j => (t j).kind = .input).image key := by
        apply Finset.image_congr
        intro j hj
        exact hKey j (Or.inl (Finset.mem_filter.mp hj).2)
      _ = A.carriers := hInImage
  · calc
      _ = (I.filter fun j => (t j).kind = .output).image key := by
        apply Finset.image_congr
        intro j hj
        exact hKey j (Or.inr (Finset.mem_filter.mp hj).2)
      _ = B.carriers := hOutImage

end ContinuousRectangleTilings.ProjectedArray
