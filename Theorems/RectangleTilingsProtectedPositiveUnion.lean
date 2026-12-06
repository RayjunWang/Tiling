import Theorems.RectangleTilingsProtectedRunPlacement

/-!
# Positive unions of colocated protected core and face packets

The two kinds use one common private index alphabet. Different packets
are disjoint by coordinate geometry, and each packet keeps its own internal
tiling and literal charge contribution.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

inductive CoreRodPaletteKind where
  | core (cuts : Finset (Fin 4))
  | rod (face run : Fin 4)

def CoreRodPaletteKind.IsProper : CoreRodPaletteKind → Prop
  | .core cuts => cuts.card ≤ 3
  | .rod _ _ => True

def CoreRodPalette (B : HalfOpenLatticeBox 4) (center : Site 4)
    (extent pitch clearance : ℤ) (slot : ℕ) : CoreRodPaletteKind → Type
  | .core cuts => ProtectedCorePalette B center extent pitch clearance cuts slot
  | .rod face run => ProtectedRodPalette B center extent pitch clearance face run slot

def CoreRodPalette.enlarge_extent {B : HalfOpenLatticeBox 4} {center : Site 4}
    {extent extent' pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (T : CoreRodPalette B center extent pitch clearance slot kind) (he : extent ≤ extent') :
    CoreRodPalette B center extent' pitch clearance slot kind := by
  cases kind with
  | core cuts =>
    refine ⟨T.side, ?_, T.free_lane⟩
    intro i hi
    have h := T.cut_tube i hi
    exact ⟨by omega, by omega⟩
  | rod face run =>
    refine ⟨T.side, ?_, T.free_lane⟩
    have h := T.face_tube
    exact ⟨by omega, by omega⟩

theorem coreRodPalette_disjoint {B C : HalfOpenLatticeBox 4} {center : Site 4}
    {extent pitch clearance : ℤ} {s t : ℕ} {kind₁ kind₂ : CoreRodPaletteKind}
    (hB : CoreRodPalette B center extent pitch clearance s kind₁)
    (hC : CoreRodPalette C center extent pitch clearance t kind₂)
    (hvalid : kind₂.IsProper) (hp : 0 ≤ pitch) (hc : 0 ≤ clearance)
    (he : extent ≤ clearance) (hst : s ≠ t) : Disjoint B.cells C.cells := by
  cases kind₁ with
  | core cuts₁ =>
    cases kind₂ with
    | core cuts₂ => exact hB.core_disjoint hC hvalid hp hc he hst
    | rod face run => exact hB.rod_disjoint hC hp hc he hst
  | rod face₁ run₁ =>
    cases kind₂ with
    | core cuts₂ => exact (hC.rod_disjoint hB hp hc he hst.symm).symm
    | rod face₂ run₂ => exact hB.rod_disjoint hC hp hc he hst

structure ProtectedPositivePacket (P : Finset (Box 4)) (center : Site 4)
    (extent pitch clearance : ℤ) (slot : ℕ) (kind : CoreRodPaletteKind) where
  count : ℕ
  box : Fin count → HalfOpenLatticeBox 4
  internal_disjoint : Pairwise fun k l => Disjoint (box k).cells (box l).cells
  palette : ∀ k, CoreRodPalette (box k) center extent pitch clearance slot kind
  tiling : FiniteRegionTiling P (Finset.univ.biUnion (fun k => (box k).finsetCells))

def ProtectedPositivePacket.region {P : Finset (Box 4)} {center : Site 4}
    {extent pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (T : ProtectedPositivePacket P center extent pitch clearance slot kind) : Finset (Site 4) :=
  Finset.univ.biUnion (fun k => (T.box k).finsetCells)

/-- One common extent can cover different finite compact and rod catalogues.
This changes no physical box or literal charge. -/
def ProtectedPositivePacket.enlarge_extent {P : Finset (Box 4)} {center : Site 4}
    {extent extent' pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (T : ProtectedPositivePacket P center extent pitch clearance slot kind) (he : extent ≤ extent') :
    ProtectedPositivePacket P center extent' pitch clearance slot kind where
  count := T.count
  box := T.box
  internal_disjoint := T.internal_disjoint
  palette k := (T.palette k).enlarge_extent he
  tiling := T.tiling

theorem ProtectedPositivePacket.enlarge_extent_region {P : Finset (Box 4)} {center : Site 4}
    {extent extent' pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (T : ProtectedPositivePacket P center extent pitch clearance slot kind) (he : extent ≤ extent') :
    (T.enlarge_extent he).region = T.region := rfl

theorem ProtectedPositivePacket.disjoint_region {P : Finset (Box 4)} {center : Site 4}
    {extent pitch clearance : ℤ} {s t : ℕ} {kind₁ kind₂ : CoreRodPaletteKind}
    (S : ProtectedPositivePacket P center extent pitch clearance s kind₁)
    (T : ProtectedPositivePacket P center extent pitch clearance t kind₂)
    (hvalid : kind₂.IsProper) (hp : 0 ≤ pitch) (hc : 0 ≤ clearance)
    (he : extent ≤ clearance) (hst : s ≠ t) : Disjoint S.region T.region := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp hv
  exact Set.disjoint_left.mp
    (coreRodPalette_disjoint (S.palette k) (T.palette l) hvalid hp hc he hst)
    (((S.box k).mem_finsetCells_iff u).mp hk) (((T.box l).mem_finsetCells_iff u).mp hl)

/-- The mixed finite union is tiled positively, and its full actual owner
vector is the literal sum of the retained packet vectors. -/
theorem protectedPositivePacket_union {ι : Type*} [DecidableEq ι] {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (P : Finset (Box 4)) (center : Site 4) (extent pitch clearance : ℤ)
    (indices : Finset ι) (slot : ι → ℕ) (kind : ι → CoreRodPaletteKind)
    (packet : ∀ r, ProtectedPositivePacket P center extent pitch clearance (slot r) (kind r))
    (hvalid : ∀ r ∈ indices, (kind r).IsProper)
    (hslot : Set.InjOn slot (indices : Set ι))
    (hp : 0 ≤ pitch) (hc : 0 ≤ clearance) (he : extent ≤ clearance) :
    FiniteRegionTiling P (indices.biUnion (fun r => (packet r).region)) ∧ ∀ H,
      actualCarrierVector F x P (indices.biUnion (fun r => (packet r).region)) H =
        ∑ r ∈ indices, actualCarrierVector F x P (packet r).region H := by
  have hd : (indices : Set ι).PairwiseDisjoint (fun r => (packet r).region) := by
    intro r hr s hs hne
    exact (packet r).disjoint_region (packet s) (hvalid s hs) hp hc he
      (fun h => hne (hslot hr hs h))
  exact ⟨FiniteRegionTiling.biUnion indices _ hd (fun r _ => (packet r).tiling),
    fun H => actualCarrierVector_biUnion F x P indices _ hd H⟩

theorem protectedRunBox_union {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3}
    {M a : ℕ} {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {origin : Site 3} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (packet : CenteredPositiveRunPacket P run axes M a hM c origin guard start L hL m)
    (level : ℤ) :
    Finset.univ.biUnion (fun k => (protectedRunBox packet level k).finsetCells) =
      packet.shiftedRegion level := by
  ext u
  simp only [protectedRunBox, HalfOpenLatticeBox.finsetCells_translate_image,
    CenteredPositiveRunPacket.shiftedRegion, CenteredPositiveRunPacket.region,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  aesop

def CenteredPositiveRunPacket.toProtectedPositivePacket
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a K : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (center : Site 4) (pitch clearance : ℤ) (slot : ℕ) (side : Fin 4 → Bool)
    (packet : CenteredPositiveRunPacket P run axes M a hM c
      (protectedRunOrigin run center pitch clearance slot side) guard start L hL m)
    (hm : m ≤ K) (hwidth : (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch) :
    ProtectedPositivePacket P center ((a * M : ℕ) : ℤ) pitch clearance slot
      (.rod (run.succAbove (axes 0)) run) where
  count := m
  box := protectedRunBox packet (center (run.succAbove (axes 0)))
  internal_disjoint k l hne := HalfOpenLatticeBox.disjoint_translate (packet.disjoint hne) _
  palette k := packet.protected_palette center pitch clearance slot side hm hwidth k
  tiling := by rw [protectedRunBox_union]; exact packet.shifted_tiling _

theorem runGeometryCells_eq_finsetCells_palette {d : ℕ} (B : HalfOpenLatticeBox d) :
    runGeometryCells B = B.finsetCells := by
  ext u
  rw [mem_runGeometryCells, B.mem_finsetCells_iff]

def ProtectedCoreRelocation.toProtectedPositivePacket {M : ℕ} {P : Finset (Box 4)}
    {B stratum : HalfOpenLatticeBox 4} {center : Site 4} {extent pitch clearance padding : ℤ}
    {cuts : Finset (Fin 4)} {slot : ℕ}
    (T : ProtectedCoreRelocation M B stratum center extent pitch clearance padding cuts slot)
    (h : FiniteRegionTiling P (runGeometryCells B)) :
    ProtectedPositivePacket P center extent pitch clearance slot (.core cuts) where
  count := 1
  box := fun _ => B.translate T.shift
  internal_disjoint k l hne := False.elim (hne (Subsingleton.elim k l))
  palette _ := T.palette
  tiling := by
    have ht := T.tiling h
    rw [runGeometryCells_eq_finsetCells_palette] at ht
    simpa using ht

end ContinuousRectangleTilings
