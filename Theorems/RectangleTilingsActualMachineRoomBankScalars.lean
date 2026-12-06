import Theorems.RectangleTilingsActualMachineScheduleScalars

/-! The actual machine dimensions determine the late room and bank
thresholds. The width-first scheduler can choose an ambient box only
after those thresholds have been computed. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

structure ActualOutsideRoomFloors where
  endpointSide : ℕ
  machineSide : ℕ
  roomMargin : ℕ
  laneSide : ℕ
  laneGap : ℕ
  laneMargin : ℕ
  outerMargin : ℕ
  reserveGap : ℕ
  ambient : ℕ
  clearance : ℕ
  bankSlack : ℕ

namespace ActualOutsideRoomFloors

def endpointNeed (F : ActualOutsideRoomFloors) (M : ℕ+) (scale arrayGap : ℕ) : ℕ :=
  max F.endpointSide (scale * (M : ℕ) + 2 * arrayGap)

def machineNeed (F : ActualOutsideRoomFloors) (M : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (scale arrayGap arrayRoom trackCount : ℕ) : ℕ :=
  max F.machineSide (max E.exteriorMinimum
    (max arrayRoom (max L.roomFloor (footprintPackingWidth (M : ℕ) scale arrayGap trackCount))))

def roomMarginNeed (F : ActualOutsideRoomFloors) (arrayGap : ℕ) : ℕ :=
  max F.roomMargin arrayGap

end ActualOutsideRoomFloors

structure ActualMachineGridBankScalars where
  exteriorMesh : ℕ
  reach : ℕ
  bound : ℕ
  grow : ℕ
  slack : ℕ
  bankSide : ℕ
  bankGap : ℕ
  bankMargin : ℕ
  reserveGap : ℕ
  outerMargin : ℕ
  ambient : ℕ
  clearance : ℕ

namespace ActualMachineGridBankScalars

def choose (M bankMesh : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (F : ActualOutsideRoomFloors)
    (oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient : ℕ) :
    ActualMachineGridBankScalars :=
  let machineBound := ((M : ℕ) + 1) * width + depth
  let exteriorMesh := (M : ℕ) * (E.exteriorMinimum + 2 * exteriorFat + exteriorClearance + (M : ℕ) + 1)
  let bound := max machineBound E.rawBound
  let reach := max (bound + E.exteriorMinimum) exteriorFat
  let grow := max (4 * exteriorMesh) (reach + 2 * exteriorMesh)
  let reserveGap := max F.reserveGap (max centerGuard
    (max L.sourceGap.toNat (max (2 * grow + 1) (4 * exteriorMesh + grow + 1))))
  let bankGap := max F.laneGap reserveGap
  let bankMargin := max F.laneMargin (max E.clearance (max centerGuard (4 * exteriorMesh)))
  let outerMargin := max F.outerMargin (max E.phasePad (max centerGuard
    (max L.guard.toNat (max E.clearance (4 * exteriorMesh)))))
  let slack := max F.bankSlack F.laneGap
  let bankSide := (bankMesh : ℕ) * (max F.laneSide (E.rawBound + (M : ℕ) + 2 * slack) + 1)
  let ambient := F.ambient + centerAmbient + (machineBound + 2 * centerGuard) +
    (2 * reach + 4 * exteriorMesh + exteriorFat) + (oldBound + 8 * exteriorMesh + 1) +
    (bound + 2 * grow + 1) + L.width.toNat + L.height.toNat + (E.fine : ℕ) + 2 * (E.phasePad + (M : ℕ))
  let clearance := max F.clearance (max centerGuard (max exteriorClearance (max (8 * exteriorMesh + 1) L.guard.toNat)))
  ⟨exteriorMesh, reach, bound, grow, slack, bankSide, bankGap, bankMargin, reserveGap, outerMargin, ambient, clearance⟩

/-- The lane interior uses the local parking gap. The larger projected
exterior separation affects placement of the boxes, and may be chosen
after their transverse widths. -/
theorem choose_lane_width (M bankMesh : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (F : ActualOutsideRoomFloors)
    (oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient : ℕ) :
    let B := choose M bankMesh E L F oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient
    B.slack = max F.bankSlack F.laneGap ∧
      B.bankSide = (bankMesh : ℕ) *
        (max F.laneSide (E.rawBound + (M : ℕ) + 2 * max F.bankSlack F.laneGap) + 1) :=
  ⟨rfl, rfl⟩

theorem choose_mesh_bounds (M bankMesh : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (F : ActualOutsideRoomFloors)
    (oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient : ℕ) :
    let B := choose M bankMesh E L F oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient
    max E.exteriorMinimum (max exteriorFat exteriorClearance) ≤ B.exteriorMesh ∧
      (M : ℕ) ∣ B.exteriorMesh ∧ 2 * exteriorFat + (M : ℕ) ≤ B.exteriorMesh ∧
      B.bound + E.exteriorMinimum ≤ B.reach ∧ exteriorFat ≤ B.reach ∧
      B.grow = max (4 * B.exteriorMesh) (B.reach + 2 * B.exteriorMesh) ∧
      (((M : ℕ) + 1) * width + depth) ≤ B.bound ∧ E.rawBound ≤ B.bound := by
  intro B
  let need := E.exteriorMinimum + 2 * exteriorFat + exteriorClearance + (M : ℕ) + 1
  have hNeed : need ≤ (M : ℕ) * need := Nat.le_mul_of_pos_left need M.pos
  have hMesh : need ≤ B.exteriorMesh := hNeed
  refine ⟨?_, dvd_mul_right _ _, ?_, le_max_left _ _, le_max_right _ _, rfl, le_max_left _ _, le_max_right _ _⟩
  · refine (max_le ?_ (max_le ?_ ?_)).trans hMesh <;> dsimp only [need] <;> omega
  · have ht : 2 * exteriorFat + (M : ℕ) ≤ need := by dsimp only [need]; omega
    exact ht.trans hMesh

theorem choose_bank_bounds (M bankMesh : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (F : ActualOutsideRoomFloors)
    (oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient : ℕ) :
    let B := choose M bankMesh E L F oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient
    (bankMesh : ℕ) ∣ B.bankSide ∧ 0 < B.bankSide ∧ E.rawBound + (M : ℕ) + 2 * B.slack ≤ B.bankSide ∧
      F.laneGap ≤ B.slack ∧ B.reserveGap ≤ B.bankGap ∧
      2 * B.grow + 1 ≤ B.reserveGap ∧ 4 * B.exteriorMesh + B.grow + 1 ≤ B.reserveGap ∧
      centerGuard ≤ B.reserveGap ∧ L.sourceGap ≤ (B.reserveGap : ℤ) ∧
      4 * B.exteriorMesh ≤ B.bankMargin ∧ centerGuard ≤ B.bankMargin ∧ E.clearance ≤ B.bankMargin ∧
      4 * B.exteriorMesh ≤ B.outerMargin ∧ centerGuard ≤ B.outerMargin ∧
      max L.guard (E.clearance : ℤ) ≤ (B.outerMargin : ℤ) := by
  intro B
  have hSupport : max F.laneSide (E.rawBound + (M : ℕ) + 2 * B.slack) + 1 ≤ B.bankSide :=
    Nat.le_mul_of_pos_left _ bankMesh.pos
  have hGapL : L.sourceGap.toNat ≤ B.reserveGap :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hWallL : L.guard.toNat ≤ B.outerMargin :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hWallEarly : E.clearance ≤ B.outerMargin :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨dvd_mul_right _ _, (Nat.succ_pos _).trans_le hSupport,
    (le_max_right _ _).trans ((Nat.le_succ _).trans hSupport), le_max_right _ _, le_max_right _ _,
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_left _ _).trans (le_max_right _ _), ?_,
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  · have h := Int.ofNat_le.mpr hGapL
    omega
  · exact max_le (by have h := Int.ofNat_le.mpr hWallL; omega) (Int.ofNat_le.mpr hWallEarly)

theorem choose_ambient_bounds (M bankMesh : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (F : ActualOutsideRoomFloors)
    (oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient : ℕ) :
    let B := choose M bankMesh E L F oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient
    F.ambient ≤ B.ambient ∧ centerAmbient ≤ B.ambient ∧
      (((M : ℕ) + 1) * width + depth + 2 * centerGuard) ≤ B.ambient ∧
      2 * B.reach + 4 * B.exteriorMesh + exteriorFat ≤ B.ambient ∧
      oldBound + 8 * B.exteriorMesh < B.ambient ∧ B.bound + 2 * B.grow < B.ambient ∧
      F.clearance ≤ B.clearance ∧ centerGuard ≤ B.clearance ∧
      exteriorClearance ≤ B.clearance ∧ 8 * B.exteriorMesh + 1 ≤ B.clearance := by
  intro B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩ <;>
    dsimp only [B, choose] <;> omega

theorem choose_collar_bounds (M bankMesh : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (F : ActualOutsideRoomFloors)
    (oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient : ℕ) :
    let B := choose M bankMesh E L F oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient
    L.height + 2 * ((E.phasePad : ℤ) + (M : ℤ)) ≤ (B.ambient : ℤ) ∧
      max L.width (E.fine : ℤ) ≤ (B.ambient : ℤ) ∧ L.guard ≤ (B.clearance : ℤ) := by
  intro B
  have hg : L.guard.toNat ≤ B.clearance :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have h1 : L.height.toNat + 2 * (E.phasePad + (M : ℕ)) ≤ B.ambient := by
    dsimp only [B, choose]
    omega
  have h2 : L.width.toNat ≤ B.ambient := by
    dsimp only [B, choose]
    omega
  have h3 : (E.fine : ℕ) ≤ B.ambient := by
    dsimp only [B, choose]
    omega
  refine ⟨?_, max_le ?_ (Int.ofNat_le.mpr h3), ?_⟩
  · have h := Int.ofNat_le.mpr h1
    push_cast at h
    omega
  · have h := Int.ofNat_le.mpr h2
    omega
  · have h := Int.ofNat_le.mpr hg
    omega

end ActualMachineGridBankScalars

theorem exists_actualMachineRoomBank_dimensionsFirst
    (M : ℕ+) (E : ActualMachineEarlyScalars) (Lc : ActualMachineCollarScalars)
    (F : ActualOutsideRoomFloors) (scale arrayGap arrayRoom trackCount K bankCount physicalBound : ℕ) :
    ∃ side width depth : ℕ,
      0 < side ∧ 0 < width ∧ 0 < depth ∧ (M : ℕ) ∣ side ∧ (M : ℕ) ∣ width ∧ (M : ℕ) ∣ depth ∧
      F.endpointNeed M scale arrayGap ≤ side ∧ F.machineNeed M E Lc scale arrayGap arrayRoom trackCount ≤ width ∧
      F.machineNeed M E Lc scale arrayGap arrayRoom trackCount ≤ depth ∧
    ∀ (bankMesh : ℕ+) (oldBound exteriorFat exteriorClearance centerGuard centerAmbient : ℕ),
    let data := ActualMachineGridBankScalars.choose M bankMesh E Lc F oldBound width depth
      exteriorFat exteriorClearance centerGuard centerAmbient
    let bankRoom := (bankCount + 1) * (data.bankSide + (bankMesh : ℕ) * data.bankGap)
    let machineBound := ((M : ℕ) + 1) * width + depth
    ∃ ambientNeed : ℕ, 0 < ambientNeed ∧ data.ambient ≤ ambientNeed ∧
    ∀ {ι τ : Type} [DecidableEq ι] [Fintype τ] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4}
      {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
      (W : ScheduledMovieRealization S) (phase : Site 3) (g0 B0 G₀ : ℕ),
    Fintype.card τ ≤ bankCount → I.card ≤ K → max B0 W.expansion ≤ physicalBound →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G₀ (kind p)) →
    (∀ j, (ambientNeed : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) →
    let base := projectedLatticeBox A movie
    let physical (p : ι) := projectedLatticeBox (W.physicalBox p) movie
    ∃ G : SharedMovieEndpointGrid M (ActualOutsideMovieScalars.eventSlots K) base I physical side width depth
      (F.roomMarginNeed arrayGap) data.outerMargin data.reserveGap,
    ∃ outerBank : PreselectedTransverseLanes bankMesh phase base (Finset.univ : Finset Unit)
      (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle G.machine) bankRoom data.bankGap data.bankMargin,
    ∃ fineBank : PreselectedTransverseLanes bankMesh phase base (Finset.univ : Finset τ)
      (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle G.machine) data.bankSide data.bankGap data.bankMargin,
      (∀ p, (fineBank.box p).IsNestedIn (outerBank.box ((), p.2))) ∧
      ∀ j, (F.machineNeed M E Lc scale arrayGap arrayRoom trackCount : ℤ) ≤ G.machine.upper j - G.machine.lower j ∧
        G.machine.upper j - G.machine.lower j ≤ (machineBound : ℤ) := by
  obtain ⟨side, width, depth, hs, hw, hd, hsM, hwM, hdM, hsNeed, hwNeed, hdNeed, build⟩ :=
    exists_realizedMovieRoomBank_dimensionsFirst M (ActualOutsideMovieScalars.eventSlots K) bankCount K physicalBound
      (F.endpointNeed M scale arrayGap) (F.machineNeed M E Lc scale arrayGap arrayRoom trackCount) (F.roomMarginNeed arrayGap)
  refine ⟨side, width, depth, hs, hw, hd, hsM, hwM, hdM, hsNeed, hwNeed, hdNeed, ?_⟩
  intro bankMesh oldBound exteriorFat exteriorClearance centerGuard centerAmbient data bankRoom machineBound
  have hBank := (ActualMachineGridBankScalars.choose_bank_bounds M bankMesh E Lc F oldBound width depth
    exteriorFat exteriorClearance centerGuard centerAmbient).1
  obtain ⟨need, hn, build⟩ := build bankMesh data.bankSide data.bankGap data.bankMargin data.outerMargin data.reserveGap hBank
  refine ⟨max need data.ambient, hn.trans_le (le_max_left _ _), le_max_right _ _, ?_⟩
  intro ι τ _ _ P A I B movie kind bottom top length gap countBound maxWidth oldExpansion oldA oldK S
    W phase g0 B0 G₀ hKeys hCount hBound hGeom hAmbient
  exact build W phase g0 B0 G₀ hKeys hCount hBound hGeom
    (fun j => (Int.ofNat_le.mpr (le_max_left _ _)).trans (hAmbient j))

end ContinuousRectangleTilings
