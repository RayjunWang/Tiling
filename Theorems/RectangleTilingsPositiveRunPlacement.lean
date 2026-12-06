import Theorems.RectangleTilingsFiniteGraphRoutingCatalogue
import Theorems.RectangleTilingsEndpointAvoidance
import Theorems.RectangleTilingsRequestColoring

/-!
# Simultaneous positive run packets at literal shared coarse faces

Finite requests use private blocks of lane slots. Their original normal
intervals are untouched. The room needed for these slots is stated
explicitly and is derived from regulated endpoint separation for actual
adjacent coarse owners.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem LatticeUnitAdjacent.coordinateDist {d : ℕ} {u v : Site d}
    (h : LatticeUnitAdjacent u v) : CoordinateDistLE 1 u v := by
  obtain ⟨i, hi, hrest⟩ := h
  intro k
  by_cases hki : k = i
  · subst k
    rcases hi with hi | hi <;> rw [abs_le] <;> norm_num <;> omega
  · rw [hrest k hki, sub_self, abs_zero]
    exact Nat.cast_nonneg _

theorem ActualCarrierOwnersAdjacent.levels_separated {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {U : Finset (Site d)} {D E : HalfOpenLatticeBox d}
    (h : ActualCarrierOwnersAdjacent F x U D E) (hnear : 1 ≤ nearFactor * F.scale)
    (i : Fin d) (a b : ℤ)
    (ha : (a = D.lower i ∨ a = D.upper i) ∨ (a = E.lower i ∨ a = E.upper i))
    (hb : (b = D.lower i ∨ b = D.upper i) ∨ (b = E.lower i ∨ b = E.upper i))
    (hab : a ≠ b) : (gap : ℤ) < |a - b| := by
  obtain ⟨_, u, _, v, _, huv, huD, hvE⟩ := h
  have huv' := huv.coordinateDist.mono hnear
  rw [← huD, ← hvE] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact F.boxAt_levels_separated x (CoordinateDistLE.refl _ u) ha hb hab
  · exact F.boxAt_levels_separated x huv'.symm ha hb hab
  · exact F.boxAt_levels_separated x huv' ha hb hab
  · exact F.boxAt_levels_separated x (CoordinateDistLE.refl _ v) ha hb hab

/-- Every nonempty tangential overlap of actual adjacent owners has
width greater than the prescribed regulated gap. -/
theorem ActualCarrierOwnersAdjacent.tangent_overlap_gap {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {U : Finset (Site d)} {D E : HalfOpenLatticeBox d}
    (h : ActualCarrierOwnersAdjacent F x U D E) (hnear : 1 ≤ nearFactor * F.scale)
    (i : Fin d) (hoverlap : max (D.lower i) (E.lower i) < min (D.upper i) (E.upper i)) :
    (gap : ℤ) < min (D.upper i) (E.upper i) - max (D.lower i) (E.lower i) := by
  have ha : (max (D.lower i) (E.lower i) = D.lower i ∨ max (D.lower i) (E.lower i) = D.upper i) ∨
      (max (D.lower i) (E.lower i) = E.lower i ∨ max (D.lower i) (E.lower i) = E.upper i) := by
    by_cases hlo : D.lower i ≤ E.lower i
    · exact Or.inr (Or.inl (max_eq_right hlo))
    · exact Or.inl (Or.inl (max_eq_left (le_of_not_ge hlo)))
  have hb : (min (D.upper i) (E.upper i) = D.lower i ∨ min (D.upper i) (E.upper i) = D.upper i) ∨
      (min (D.upper i) (E.upper i) = E.lower i ∨ min (D.upper i) (E.upper i) = E.upper i) := by
    by_cases hhi : D.upper i ≤ E.upper i
    · exact Or.inl (Or.inr (min_eq_left hhi))
    · exact Or.inr (Or.inr (min_eq_right (le_of_not_ge hhi)))
  have hs := h.levels_separated hnear i _ _ ha hb (ne_of_lt hoverlap)
  rw [abs_of_neg (sub_neg.mpr hoverlap)] at hs
  omega

def positiveFacePacketPitch (M a guard : ℕ) : ℕ := a * M + M + guard

def sharedFaceLower {d : ℕ} (D E : HalfOpenLatticeBox d) : Site d :=
  fun i => max (D.lower i) (E.lower i)

def sharedFaceUpper {d : ℕ} (D E : HalfOpenLatticeBox d) : Site d :=
  fun i => min (D.upper i) (E.upper i)

structure FaceRunPacketRequest (P : Finset (Box 4)) (M a : ℕ)
    (hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M) (face : Fin 4) (level : ℤ) where
  run : Fin 4
  axes : Fin 3 ≃ Fin 3
  face_eq : run.succAbove (axes 0) = face
  start : ℤ
  length : ℕ
  multiple : M ∣ length
  charge : RectangleChargeRing (deleteAxisPalette P run)
  count : ℕ
  generate : ∀ origin guard, Nonempty (CenteredPositiveRunPacket P run axes M a hM
    (projectedAxisShift (deleteAxisPalette P run) (axes 0) (-level) charge)
    origin guard start length multiple count)

def faceRequestLaneOrigin {P : Finset (Box 4)} {M a : ℕ}
    {hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M} {face : Fin 4} {level : ℤ}
    (D E : HalfOpenLatticeBox 4) (request : FaceRunPacketRequest P M a hM face level)
    (K clearance guard rank : ℕ) : Site 3 :=
  fun k => sharedFaceLower D E (request.run.succAbove k) + (clearance : ℤ) +
    ((rank * K : ℕ) : ℤ) * (positiveFacePacketPitch M a guard : ℤ)

abbrev ScheduledFacePacket {P : Finset (Box 4)} {M a : ℕ}
    {hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M} {face : Fin 4} {level : ℤ}
    (D E : HalfOpenLatticeBox 4) (request : FaceRunPacketRequest P M a hM face level)
    (K clearance guard rank : ℕ) :=
  CenteredPositiveRunPacket P request.run request.axes M a hM
    (projectedAxisShift (deleteAxisPalette P request.run) (request.axes 0) (-level) request.charge)
    (faceRequestLaneOrigin D E request K clearance guard rank) guard
    request.start request.length request.multiple request.count

def scheduledFaceBox {P : Finset (Box 4)} {M a : ℕ}
    {hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M} {face : Fin 4} {level : ℤ}
    {D E : HalfOpenLatticeBox 4} {request : FaceRunPacketRequest P M a hM face level}
    {K clearance guard rank : ℕ}
    (packet : ScheduledFacePacket D E request K clearance guard rank) (k : Fin request.count) :
    HalfOpenLatticeBox 4 := (packet.box k).translate (Pi.single face level)

theorem ScheduledFacePacket.free_axis_lane {P : Finset (Box 4)} {M a : ℕ}
    {hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M} {face : Fin 4} {level : ℤ}
    {D E : HalfOpenLatticeBox 4} {request : FaceRunPacketRequest P M a hM face level}
    {K clearance guard rank : ℕ}
    (packet : ScheduledFacePacket D E request K clearance guard rank) (k : Fin request.count)
    (j : Fin 4) (hjrun : j ≠ request.run) (hjface : j ≠ face) :
    sharedFaceLower D E j + (clearance : ℤ) +
        (((rank * K + k.val : ℕ) : ℤ) * (positiveFacePacketPitch M a guard : ℤ)) ≤
      (scheduledFaceBox packet k).lower j ∧
      (scheduledFaceBox packet k).upper j + (guard : ℤ) ≤
        sharedFaceLower D E j + (clearance : ℤ) +
          (((rank * K + k.val + 1 : ℕ) : ℤ) * (positiveFacePacketPitch M a guard : ℤ)) := by
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjrun
  have hj : j' ≠ request.axes 0 := by
    intro he
    apply hjface
    rw [he, request.face_eq]
  have hlane := packet.lane k j' hj
  have hp : ((a * M : ℕ) : ℤ) + (M : ℤ) + (guard : ℤ) = (positiveFacePacketPitch M a guard : ℤ) := by
    simp only [positiveFacePacketPitch, Nat.cast_add]
  rw [hp] at hlane
  simp only [scheduledFaceBox, HalfOpenLatticeBox.translate, Pi.add_apply,
    Pi.single_eq_of_ne hjface, zero_add]
  constructor
  · calc
      _ = faceRequestLaneOrigin D E request K clearance guard rank j' +
          (k.val : ℤ) * (positiveFacePacketPitch M a guard : ℤ) := by
        simp only [faceRequestLaneOrigin, Nat.cast_add]
        ring
      _ ≤ _ := hlane.1
  · calc
      _ ≤ faceRequestLaneOrigin D E request K clearance guard rank j' +
          ((k.val : ℤ) + 1) * (positiveFacePacketPitch M a guard : ℤ) := hlane.2
      _ = _ := by simp only [faceRequestLaneOrigin, Nat.cast_add, Nat.cast_one]; ring

theorem face_packet_slot_le_capacity {J K m : ℕ} (rank : Fin J) (k : Fin m) (hm : m ≤ K) :
    rank.val * K + k.val + 1 ≤ J * K := by
  have hk : k.val + 1 ≤ K := (Nat.succ_le_of_lt k.isLt).trans hm
  have hr : rank.val + 1 ≤ J := Nat.succ_le_of_lt rank.isLt
  have hmul := Nat.mul_le_mul_right K hr
  nlinarith

theorem ScheduledFacePacket.fits_shared_face {P : Finset (Box 4)} {M a J : ℕ}
    {hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M} {face : Fin 4} {level : ℤ}
    {D E : HalfOpenLatticeBox 4} {request : FaceRunPacketRequest P M a hM face level}
    {K clearance guard : ℕ} (rank : Fin J)
    (packet : ScheduledFacePacket D E request K clearance guard rank.val)
    (hcount : request.count ≤ K)
    (hDface : D.upper face = level) (hEface : E.lower face = level)
    (hDroom : D.lower face + ((a * M : ℕ) : ℤ) ≤ level)
    (hEroom : level + ((a * M : ℕ) : ℤ) ≤ E.upper face)
    (hcapacity : ∀ j ≠ face, sharedFaceLower D E j + 2 * (clearance : ℤ) +
      ((J * K : ℕ) : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ sharedFaceUpper D E j)
    (hinterval : sharedFaceLower D E request.run ≤ request.start ∧
      request.start + (request.length : ℤ) ≤ sharedFaceUpper D E request.run)
    (k : Fin request.count) :
    FitsOrientedSharedFace D E face level (scheduledFaceBox packet k) := by
  have hfaceBounds := packet.face k
  rw [request.face_eq] at hfaceBounds
  have hrunface : request.run ≠ face := by
    intro he
    exact (Fin.succAbove_ne request.run (request.axes 0)) (request.face_eq.trans he.symm)
  constructor
  · exact hDface
  · exact hEface
  · simp only [scheduledFaceBox, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.single_eq_same]
    have h := hfaceBounds.1
    omega
  · simp only [scheduledFaceBox, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.single_eq_same]
    have h := hfaceBounds.2.2.2
    omega
  · intro j hj
    by_cases hjrun : j = request.run
    · subst j
      have hn := packet.normal k
      simpa only [scheduledFaceBox, HalfOpenLatticeBox.translate, Pi.add_apply,
        Pi.single_eq_of_ne hrunface, zero_add, hn.1, hn.2] using hinterval
    · have hlane := packet.free_axis_lane k j hjrun hj
      have hslot := face_packet_slot_le_capacity rank k hcount
      have hp0 : (0 : ℤ) ≤ (positiveFacePacketPitch M a guard : ℤ) := Nat.cast_nonneg _
      have hslots := mul_le_mul_of_nonneg_right (show ((rank.val * K + k.val + 1 : ℕ) : ℤ) ≤
        ((J * K : ℕ) : ℤ) by exact_mod_cast hslot) hp0
      have hlo0 : (0 : ℤ) ≤ (((rank.val * K + k.val : ℕ) : ℤ) * (positiveFacePacketPitch M a guard : ℤ)) :=
        mul_nonneg (Nat.cast_nonneg _) hp0
      have hc0 : (0 : ℤ) ≤ (clearance : ℤ) := Nat.cast_nonneg _
      have hg0 : (0 : ℤ) ≤ (guard : ℤ) := Nat.cast_nonneg _
      have hcap := hcapacity j hj
      change sharedFaceLower D E j ≤ (scheduledFaceBox packet k).lower j ∧
        (scheduledFaceBox packet k).upper j ≤ sharedFaceUpper D E j
      constructor <;> omega

theorem ScheduledFacePacket.free_axis_clearance {P : Finset (Box 4)} {M a J : ℕ}
    {hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M} {face : Fin 4} {level : ℤ}
    {D E : HalfOpenLatticeBox 4} {request : FaceRunPacketRequest P M a hM face level}
    {K clearance guard : ℕ} (rank : Fin J)
    (packet : ScheduledFacePacket D E request K clearance guard rank.val)
    (hcount : request.count ≤ K)
    (hcapacity : ∀ j ≠ face, sharedFaceLower D E j + 2 * (clearance : ℤ) +
      ((J * K : ℕ) : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ sharedFaceUpper D E j)
    (k : Fin request.count) (j : Fin 4) (hjface : j ≠ face) (hjrun : j ≠ request.run) :
    sharedFaceLower D E j + (clearance : ℤ) ≤ (scheduledFaceBox packet k).lower j ∧
      (scheduledFaceBox packet k).upper j + (clearance : ℤ) ≤ sharedFaceUpper D E j := by
  have hlane := packet.free_axis_lane k j hjrun hjface
  have hslot := face_packet_slot_le_capacity rank k hcount
  have hp0 : (0 : ℤ) ≤ (positiveFacePacketPitch M a guard : ℤ) := Nat.cast_nonneg _
  have hslots := mul_le_mul_of_nonneg_right (show ((rank.val * K + k.val + 1 : ℕ) : ℤ) ≤
    ((J * K : ℕ) : ℤ) by exact_mod_cast hslot) hp0
  have hlo0 : (0 : ℤ) ≤ (((rank.val * K + k.val : ℕ) : ℤ) * (positiveFacePacketPitch M a guard : ℤ)) :=
    mul_nonneg (Nat.cast_nonneg _) hp0
  have hg0 : (0 : ℤ) ≤ (guard : ℤ) := Nat.cast_nonneg _
  have hcap := hcapacity j hjface
  constructor <;> omega

theorem ActualCarrierOwnersAdjacent.face_packet_capacity {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {U : Finset (Site 4)} {D E : HalfOpenLatticeBox 4}
    (h : ActualCarrierOwnersAdjacent F x U D E) (hnear : 1 ≤ nearFactor * F.scale)
    (face : Fin 4) (level : ℤ) (hDface : D.upper face = level) (hEface : E.lower face = level)
    (hoverlap : ∀ j ≠ face, sharedFaceLower D E j < sharedFaceUpper D E j)
    (M a J K clearance guard : ℕ) (hextent : a * M ≤ gap)
    (hgap : 2 * clearance + (J * K) * positiveFacePacketPitch M a guard ≤ gap) :
    D.lower face + ((a * M : ℕ) : ℤ) ≤ level ∧
      level + ((a * M : ℕ) : ℤ) ≤ E.upper face ∧
      ∀ j ≠ face, sharedFaceLower D E j + 2 * (clearance : ℤ) +
        ((J * K : ℕ) : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ sharedFaceUpper D E j := by
  have hext : ((a * M : ℕ) : ℤ) ≤ (gap : ℤ) := by exact_mod_cast hextent
  have hcapacity : 2 * (clearance : ℤ) + ((J * K : ℕ) : ℤ) *
      (positiveFacePacketPitch M a guard : ℤ) ≤ (gap : ℤ) := by exact_mod_cast hgap
  have hwidth : (gap : ℤ) < D.upper face - D.lower face ∧
      (gap : ℤ) < E.upper face - E.lower face := by
    obtain ⟨_, u, _, v, _, _, huD, hvE⟩ := h
    have hu := (F.boxAt_width x u face).1
    have hv := (F.boxAt_width x v face).1
    rw [huD] at hu
    rw [hvE] at hv
    exact ⟨hu, hv⟩
  refine ⟨by omega, by omega, ?_⟩
  intro j hj
  have hs := h.tangent_overlap_gap hnear j (hoverlap j hj)
  change (gap : ℤ) < sharedFaceUpper D E j - sharedFaceLower D E j at hs
  omega

theorem CommonIntervalOwnerRouting.interval_inside_edge_owners
    {nearFactor gap : ℕ} {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4}
    {V : Type*} [Fintype V] {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (hpos : B.lower i < B.upper i)
    (D E : V) (hne : T.weight D E ≠ 0) :
    sharedFaceLower (owner D) (owner E) i ≤ B.lower i ∧
      B.upper i ≤ sharedFaceUpper (owner D) (owner E) i := by
  have hcontains (z : ℤ) (hlo : B.lower i ≤ z) (hhi : z < B.upper i) :
      (owner D).lower i ≤ z ∧ z < (owner D).upper i ∧
        (owner E).lower i ≤ z ∧ z < (owner E).upper i := by
    obtain ⟨_, u, hu, v, hv, _, huD, hvE⟩ := T.adjacent D E hne z hlo hhi
    have hui := F.boxAt_contains x u i
    have hvi := F.boxAt_contains x v i
    rw [huD] at hui
    rw [hvE] at hvi
    have huz := literalSliceBox_normal B i z ((mem_runGeometryCells _ _).mp hu)
    have hvz := literalSliceBox_normal B i z ((mem_runGeometryCells _ _).mp hv)
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hlo := hcontains (B.lower i) le_rfl hpos
  have hhi := hcontains (B.upper i - 1) (by omega) (by omega)
  change max ((owner D).lower i) ((owner E).lower i) ≤ B.lower i ∧
    B.upper i ≤ min ((owner D).upper i) ((owner E).upper i)
  omega

theorem HalfOpenLatticeBox.disjoint_translate {d : ℕ} {B C : HalfOpenLatticeBox d}
    (h : Disjoint B.cells C.cells) (g : Site d) : Disjoint (B.translate g).cells (C.translate g).cells := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  have he : g + (u - g) = u := by abel
  apply Set.disjoint_left.mp h
  · apply (B.mem_translate_iff g (u - g)).mp
    rw [he]; exact hu
  · apply (C.mem_translate_iff g (u - g)).mp
    rw [he]; exact hv

theorem face_packet_slots_ordered {J K m n : ℕ} (r s : Fin J) (k : Fin m) (l : Fin n)
    (hm : m ≤ K) (hrs : r.val < s.val) :
    r.val * K + k.val + 1 ≤ s.val * K + l.val := by
  have hk : k.val + 1 ≤ K := (Nat.succ_le_of_lt k.isLt).trans hm
  have hr : r.val + 1 ≤ s.val := Nat.succ_le_of_lt hrs
  have hm := Nat.mul_le_mul_right K hr
  nlinarith

/-- A shared face has three tangent axes. Any two run directions leave
one common private lane, so all scheduled carriers are disjoint. -/
theorem scheduled_face_packets_pairwiseDisjoint {P : Finset (Box 4)} {M a J : ℕ}
    {hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M} {face : Fin 4} {level : ℤ}
    (D E : HalfOpenLatticeBox 4) (request : Fin J → FaceRunPacketRequest P M a hM face level)
    (K clearance guard : ℕ) (hcount : ∀ r, (request r).count ≤ K)
    (packet : ∀ r, ScheduledFacePacket D E (request r) K clearance guard r.val) :
    Pairwise fun u v : Σ r : Fin J, Fin (request r).count =>
      Disjoint (scheduledFaceBox (packet u.1) u.2).cells (scheduledFaceBox (packet v.1) v.2).cells := by
  rintro ⟨r, k⟩ ⟨s, l⟩ hne
  change Disjoint (scheduledFaceBox (packet r) k).cells (scheduledFaceBox (packet s) l).cells
  by_cases hrs : r = s
  · subst s
    have hkl : k ≠ l := by intro he; subst l; exact hne rfl
    exact HalfOpenLatticeBox.disjoint_translate ((packet r).disjoint hkl) _
  · apply rod_rod_disjoint face (request r).run face (request s).run
    · intro he _; exact (he rfl).elim
    · intro j hjface hjr _ hjs
      have hr := (packet r).free_axis_lane k j hjr hjface
      have hs := (packet s).free_axis_lane l j hjs hjface
      have hp0 : (0 : ℤ) ≤ (positiveFacePacketPitch M a guard : ℤ) := Nat.cast_nonneg _
      have hg0 : (0 : ℤ) ≤ (guard : ℤ) := Nat.cast_nonneg _
      rcases lt_trichotomy r.val s.val with hlt | heq | hgt
      · have ho := face_packet_slots_ordered r s k l (hcount r) hlt
        have hm := mul_le_mul_of_nonneg_right (show ((r.val * K + k.val + 1 : ℕ) : ℤ) ≤
          ((s.val * K + l.val : ℕ) : ℤ) by exact_mod_cast ho) hp0
        exact Or.inl (by omega)
      · exact (hrs (Fin.ext heq)).elim
      · have ho := face_packet_slots_ordered s r l k (hcount s) hgt
        have hm := mul_le_mul_of_nonneg_right (show ((s.val * K + l.val + 1 : ℕ) : ℤ) ≤
          ((r.val * K + k.val : ℕ) : ℤ) by exact_mod_cast ho) hp0
        exact Or.inr (by omega)

theorem ScheduledFacePacket.mem_shiftedRegion {P : Finset (Box 4)} {M a : ℕ}
    {hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M} {face : Fin 4} {level : ℤ}
    {D E : HalfOpenLatticeBox 4} {request : FaceRunPacketRequest P M a hM face level}
    {K clearance guard rank : ℕ}
    (packet : ScheduledFacePacket D E request K clearance guard rank) (u : Site 4) :
    u ∈ packet.shiftedRegion level ↔ ∃ k, u ∈ (scheduledFaceBox packet k).cells := by
  classical
  have hg : (Pi.single (request.run.succAbove (request.axes 0)) level : Site 4) =
      Pi.single face level := congrArg (fun j : Fin 4 => (Pi.single j level : Site 4)) request.face_eq
  constructor
  · intro hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨k, _, hv⟩ := Finset.mem_biUnion.mp hv
    refine ⟨k, ?_⟩
    rw [hg]
    exact ((packet.box k).mem_translate_iff _ _).mpr (((packet.box k).mem_finsetCells_iff v).mp hv)
  · rintro ⟨k, hu⟩
    let g : Site 4 := Pi.single face level
    have he : g + (u - g) = u := by abel
    have hv : u - g ∈ (packet.box k).cells := by
      apply ((packet.box k).mem_translate_iff g (u - g)).mp
      rw [he]
      exact hu
    apply Finset.mem_image.mpr
    refine ⟨u - g, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
      ((packet.box k).mem_finsetCells_iff _).mpr hv⟩, ?_⟩
    rw [hg]
    exact he

def facePacketBatchRegion {P : Finset (Box 4)} {M a J : ℕ}
    {hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M} {face : Fin 4} {level : ℤ}
    {D E : HalfOpenLatticeBox 4} {request : Fin J → FaceRunPacketRequest P M a hM face level}
    {K clearance guard : ℕ}
    (packet : ∀ r, ScheduledFacePacket D E (request r) K clearance guard r.val) : Finset (Site 4) :=
  Finset.univ.biUnion (fun r => (packet r).shiftedRegion level)

theorem scheduled_face_packet_regions_pairwiseDisjoint {P : Finset (Box 4)} {M a J : ℕ}
    {hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M} {face : Fin 4} {level : ℤ}
    (D E : HalfOpenLatticeBox 4) (request : Fin J → FaceRunPacketRequest P M a hM face level)
    (K clearance guard : ℕ) (hcount : ∀ r, (request r).count ≤ K)
    (packet : ∀ r, ScheduledFacePacket D E (request r) K clearance guard r.val) :
    (Set.univ : Set (Fin J)).PairwiseDisjoint (fun r => (packet r).shiftedRegion level) := by
  have hd := scheduled_face_packets_pairwiseDisjoint D E request K clearance guard hcount packet
  intro r _ s _ hrs
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨k, huk⟩ := ((packet r).mem_shiftedRegion u).mp hu
  obtain ⟨l, hul⟩ := ((packet s).mem_shiftedRegion u).mp hv
  have hne : (⟨r, k⟩ : Σ r : Fin J, Fin (request r).count) ≠ ⟨s, l⟩ := by
    intro he
    exact hrs (congrArg (fun z : Σ r : Fin J, Fin (request r).count => z.1) he)
  exact Set.disjoint_left.mp (hd hne) huk hul

def faceRequestCharge {P : Finset (Box 4)} {M a : ℕ}
    {hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M} {face : Fin 4} {level : ℤ}
    (request : FaceRunPacketRequest P M a hM face level) : RectangleChargeRing P :=
  projectedRunChargeMap P request.run M (fun C hC => hM C hC request.run)
    request.start request.length request.multiple request.charge

def faceOwnerCharge {P : Finset (Box 4)} (D E H : HalfOpenLatticeBox 4)
    (c : RectangleChargeRing P) : RectangleChargeRing P := by
  classical
  exact (if H = D then c else 0) + (if H = E then -c else 0)

structure PositiveFaceBatch {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (P : Finset (Box 4)) (M a J : ℕ)
    (hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M) (face : Fin 4) (level : ℤ)
    (D E : HalfOpenLatticeBox 4) (request : Fin J → FaceRunPacketRequest P M a hM face level)
    (K clearance guard : ℕ) where
  packet : ∀ r, ScheduledFacePacket D E (request r) K clearance guard r.val
  fits : ∀ r k, FitsOrientedSharedFace D E face level (scheduledFaceBox (packet r) k)
  free_clearance : ∀ r k j, j ≠ face → j ≠ (request r).run →
    sharedFaceLower D E j + (clearance : ℤ) ≤ (scheduledFaceBox (packet r) k).lower j ∧
      (scheduledFaceBox (packet r) k).upper j + (clearance : ℤ) ≤ sharedFaceUpper D E j
  disjoint : Pairwise fun u v : Σ r : Fin J, Fin (request r).count =>
    Disjoint (scheduledFaceBox (packet u.1) u.2).cells (scheduledFaceBox (packet v.1) v.2).cells
  tiling : FiniteRegionTiling P (facePacketBatchRegion packet)
  charge : ∀ H, actualCarrierVector F x P (facePacketBatchRegion packet) H =
    ∑ r : Fin J, faceOwnerCharge D E H (faceRequestCharge (request r))

theorem exists_positive_face_batch {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (P : Finset (Box 4)) (M a J : ℕ)
    (hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M) (face : Fin 4) (level : ℤ)
    (D E : HalfOpenLatticeBox 4) (request : Fin J → FaceRunPacketRequest P M a hM face level)
    (K clearance guard : ℕ) (hcount : ∀ r, (request r).count ≤ K)
    (hne : D ≠ E) (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (hDface : D.upper face = level) (hEface : E.lower face = level)
    (hDroom : D.lower face + ((a * M : ℕ) : ℤ) ≤ level)
    (hEroom : level + ((a * M : ℕ) : ℤ) ≤ E.upper face)
    (hcapacity : ∀ j ≠ face, sharedFaceLower D E j + 2 * (clearance : ℤ) +
      ((J * K : ℕ) : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ sharedFaceUpper D E j)
    (hinterval : ∀ r, sharedFaceLower D E (request r).run ≤ (request r).start ∧
      (request r).start + ((request r).length : ℤ) ≤ sharedFaceUpper D E (request r).run) :
    Nonempty (PositiveFaceBatch F x P M a J hM face level D E request K clearance guard) := by
  classical
  let packet (r : Fin J) : ScheduledFacePacket D E (request r) K clearance guard r.val :=
    Classical.choice ((request r).generate (faceRequestLaneOrigin D E (request r) K clearance guard r.val) guard)
  have hfit (r : Fin J) (k : Fin (request r).count) :
      FitsOrientedSharedFace D E face level (scheduledFaceBox (packet r) k) :=
    (packet r).fits_shared_face r (hcount r) hDface hEface hDroom hEroom hcapacity (hinterval r) k
  have hregions := scheduled_face_packet_regions_pairwiseDisjoint D E request K clearance guard hcount packet
  refine ⟨{
    packet := packet
    fits := hfit
    free_clearance := fun r k j hjface hjrun =>
      (packet r).free_axis_clearance r (hcount r) hcapacity k j hjface hjrun
    disjoint := scheduled_face_packets_pairwiseDisjoint D E request K clearance guard hcount packet
    tiling := ?_
    charge := ?_ }⟩
  · apply FiniteRegionTiling.biUnion
    · simpa only [Finset.coe_univ] using hregions
    · intro r _
      exact (packet r).shifted_tiling level
  · intro H
    rw [facePacketBatchRegion, actualCarrierVector_biUnion F x P _ _
      (by simpa only [Finset.coe_univ] using hregions)]
    apply Finset.sum_congr rfl
    intro r _
    have hfit' (k : Fin (request r).count) : FitsOrientedSharedFace D E
        ((request r).run.succAbove ((request r).axes 0)) level
        (((packet r).box k).translate (Pi.single ((request r).run.succAbove ((request r).axes 0)) level)) := by
      simpa only [(request r).face_eq] using hfit r k
    have hp := (packet r).shifted_placement F x level D E hne hD hE hfit'
    exact (packet r).shifted_owner_vector F x level D E hp H

/-- For actual regulated neighbors the capacity inequalities above follow
from choosing the prescribed coarse gap after the finite packet counts. -/
theorem exists_actual_positive_face_batch {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (P : Finset (Box 4)) (M a J : ℕ)
    (hM : ∀ C ∈ P, ∀ k : Fin 4, (C k : ℕ) ∣ M) (face : Fin 4) (level : ℤ)
    (D E : HalfOpenLatticeBox 4) (request : Fin J → FaceRunPacketRequest P M a hM face level)
    (K clearance guard : ℕ) (hcount : ∀ r, (request r).count ≤ K)
    {U : Finset (Site 4)} (hadj : ActualCarrierOwnersAdjacent F x U D E)
    (hnear : 1 ≤ nearFactor * F.scale) (hDface : D.upper face = level) (hEface : E.lower face = level)
    (hoverlap : ∀ j ≠ face, sharedFaceLower D E j < sharedFaceUpper D E j)
    (hextent : a * M ≤ gap)
    (hgap : 2 * clearance + (J * K) * positiveFacePacketPitch M a guard ≤ gap)
    (hinterval : ∀ r, sharedFaceLower D E (request r).run ≤ (request r).start ∧
      (request r).start + ((request r).length : ℤ) ≤ sharedFaceUpper D E (request r).run) :
    Nonempty (PositiveFaceBatch F x P M a J hM face level D E request K clearance guard) := by
  have hcapacity := hadj.face_packet_capacity hnear face level hDface hEface hoverlap
    M a J K clearance guard hextent hgap
  have hne := hadj.1
  have hreal : (∃ u, F.boxAt x u = D) ∧ (∃ u, F.boxAt x u = E) := by
    obtain ⟨_, u, _, v, _, _, hu, hv⟩ := hadj
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  exact exists_positive_face_batch F x P M a J hM face level D E request K clearance guard hcount
    hne hreal.1 hreal.2 hDface hEface hcapacity.1 hcapacity.2.1 hcapacity.2.2 hinterval

end ContinuousRectangleTilings
