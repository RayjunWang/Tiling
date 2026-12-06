import Theorems.RectangleTilingsUniformRunPackets
import Theorems.RectangleTilingsDirectionalFreeCollector

/-! Select the actual run packets on the physical event schedule. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

noncomputable def DirectionalHoleKind.transverseOfBaseRun {movie : Fin 4}
    (kind : DirectionalHoleKind movie) (h : kind.isBaseRun = true) :
    {normal : TransverseMovieAxis movie // kind = .baseRun normal.val normal.property} := by
  cases kind with
  | bounded => cases h
  | movieLong => cases h
  | baseRun i hi => exact ⟨⟨i, hi⟩, rfl⟩

abbrev PhysicalRunIndex {ι : Type*} {movie : Fin 4} (I : Finset ι) (kind : ι → DirectionalHoleKind movie) :=
  {p : ι // p ∈ I ∧ (kind p).isBaseRun = true}

def physicalRunAxis {ι : Type*} {movie : Fin 4} {I : Finset ι} {kind : ι → DirectionalHoleKind movie}
    (p : PhysicalRunIndex I kind) : TransverseMovieAxis movie :=
  ((kind p.val).transverseOfBaseRun p.property.2).val

theorem physicalRunAxis_kind {ι : Type*} {movie : Fin 4} {I : Finset ι} {kind : ι → DirectionalHoleKind movie}
    (p : PhysicalRunIndex I kind) :
    kind p.val = .baseRun (physicalRunAxis p).val (physicalRunAxis p).property :=
  ((kind p.val).transverseOfBaseRun p.property.2).property

/-- Assign every actual long physical hole to its scheduled band and
build all its wrapper packets. The reserve family is jointly disjoint
and each reserve avoids every other literal physical hole. -/
theorem TwoAxisCondition.exists_allocatedScheduledRuns_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ minimum padding a K : ℕ, 0 < minimum ∧ 0 < a ∧
    ∀ {ι β : Type} (I : Finset ι) (ordered : List β)
      (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie)
      (bottom top basePadding margin bound widthLimit clearance : ℕ) (band : β → EventInterval),
      padding ≤ basePadding →
      basePadding + (M : ℕ) + margin ≤ clearance →
      widthLimit + bottom + top ≤ clearance →
      1 + 2 * (bound + 2 * basePadding + (M : ℕ)) ≤ clearance →
      (∀ j, (bound : ℤ) < A.upper j - A.lower j) →
      (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p)) →
      ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) →
      ordered.Pairwise (fun C D => (band C).upper < (band D).lower) →
      (∀ C ∈ ordered, A.lower movie + (bottom : ℤ) ≤ (band C).lower ∧
        (band C).upper ≤ A.upper movie - (top : ℤ) ∧ (band C).width ≤ widthLimit) →
      (∀ p ∈ I, (kind p).isBaseRun = true → ∃ C ∈ ordered,
        (if (B p).lower movie = A.lower movie then (band C).lower = A.lower movie + (bottom : ℤ)
          else (band C).lower + (padding : ℤ) ≤ (B p).lower movie) ∧
        (if (B p).upper movie = A.upper movie then (band C).upper = A.upper movie - (top : ℤ)
          else (B p).upper movie + (padding : ℤ) ≤ (band C).upper)) →
      ∃ (assign : PhysicalRunIndex I kind → β)
        (packet : ∀ p : PhysicalRunIndex I kind,
          ScheduledRunPacket P A (B p.val) movie (physicalRunAxis p).val M bottom top
            (bound + 2 * basePadding + M) a K (band (assign p))),
        (∀ p, assign p ∈ ordered) ∧
        Pairwise (fun p q => Disjoint (packet p).reserve.finsetCells (packet q).reserve.finsetCells) ∧
        (∀ p q, q ∈ I → p.val ≠ q → Disjoint (packet p).reserve.finsetCells (B q).finsetCells) := by
  classical
  obtain ⟨D, hD, make⟩ := hP.exists_uniform_scheduledRunPackets_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨minimum, padding, a, K, hMin, ha, make⟩ := make M hM hDM
  refine ⟨minimum, padding, a, K, hMin, ha, ?_⟩
  intro ι β I ordered A B kind bottom top basePadding margin bound widthLimit clearance band
    hPad hClear hShort hSpace hWide hHoles hPair hOrder hBand hRun
  let X := PhysicalRunIndex I kind
  let expansion := bound + 2 * basePadding + (M : ℕ)
  have hLocal (p : X) := hRun p.val p.property.1 p.property.2
  choose assign hLabel hStart hFinish using hLocal
  have hPacket (p : X) :
      Nonempty (ScheduledRunPacket P A (B p.val) movie (physicalRunAxis p).val M bottom top
        expansion a K (band (assign p))) := by
    have hGeom := hHoles p.val p.property.1
    rw [physicalRunAxis_kind p] at hGeom
    exact make (physicalRunAxis p) basePadding margin bound clearance hPad hClear A (B p.val) hGeom
      (fun j _ => hWide j) bottom top (band (assign p)) (hBand _ (hLabel p)).1
      (hBand _ (hLabel p)).2.1 (hStart p) (hFinish p)
  let packet (p : X) := Classical.choice (hPacket p)
  let selected := I.filter (fun p => (kind p).isBaseRun = true)
  let embed : ↥selected ↪ X :=
    ⟨fun p => ⟨p.val, Finset.mem_filter.mp p.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun x : X => x.val) h)⟩
  let runs : Finset X := selected.attach.map embed
  have hAll (p : X) : p ∈ runs := by
    let q : ↥selected :=
      ⟨p.val, Finset.mem_filter.mpr p.property⟩
    exact Finset.mem_map.mpr ⟨q, Finset.mem_attach _ _, Subtype.ext rfl⟩
  have hWidth (C : β) (hC : C ∈ ordered) : (band C).width + bottom + top ≤ clearance := by
    have h := (hBand C hC).2.2
    omega
  have hPositive (p : X) : (B p.val).lower movie < (B p.val).upper movie := by
    have h := (hHoles p.val p.property.1).minimum_width movie
    have hMin' : (0 : ℤ) < minimum := by exact_mod_cast hMin
    omega
  have hRooms : 1 + expansion + expansion ≤ clearance := by
    change 1 + 2 * expansion ≤ clearance at hSpace
    omega
  have hDis := scheduledRunPacket_pairwise runs ordered assign band (fun p => (physicalRunAxis p).val)
    A (fun p => B p.val) movie M bottom top expansion a K clearance packet (fun p _ => hLabel p) hOrder
    (fun C hC => ⟨(hBand C hC).1, (hBand C hC).2.1, hWidth C hC⟩) hRooms
    (fun p _ => hPositive p) (fun {p} _ {q} _ hn => hPair p.property.1 q.property.1 (fun h => hn (Subtype.ext h)))
  refine ⟨assign, packet, hLabel, fun {p q} hn => hDis (hAll p) (hAll q) hn, ?_⟩
  intro p q hq hn
  exact (packet p).geometry.avoids_otherHole (hPositive p) (hWidth _ (hLabel p)) (by omega)
    (hPair p.property.1 hq hn)

end ContinuousRectangleTilings

