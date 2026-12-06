import Theorems.RectangleTilingsSidePortEmission
import Theorems.RectangleTilingsEventClustering
import Theorems.RectangleTilingsSourceWindowPalette

/-!
# Placement of physical side-port carriers

The carrier touches the original side face and has exactly `3 * M`
macro squares per coordinate. The physical footprint is recovered by
literal grid cuts. A bounded vertical event cluster converts the
original three-dimensional separation into horizontal carrier gaps.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours

def sidePortGridSize (M : ℕ+) : Box 2 := fun _ => ⟨3 * (M : ℕ), by positivity⟩

def sidePortCarrierOrigin (B F : HalfOpenLatticeBox 2) (a : ℕ) (M : ℕ+)
    (normal : Fin 2) (upper : Bool) : Site 2 :=
  fun i => if i = normal then
    if upper then B.upper i - ((a * (3 * M) : ℕ) : ℤ) else B.lower i
  else F.lower i - ((a * M : ℕ) : ℤ)

def sidePortCarrier (B F : HalfOpenLatticeBox 2) (a : ℕ) (M : ℕ+)
    (normal : Fin 2) (upper : Bool) : HalfOpenLatticeBox 2 :=
  macroGridBox (sidePortCarrierOrigin B F a M normal upper) a (sidePortGridSize M)

def sidePortCutLower (M : ℕ+) (normal : Fin 2) (upper : Bool) (count : Fin 2 → ℕ) : Fin 2 → ℕ :=
  fun i => if i = normal then if upper then 3 * (M : ℕ) - count i else 0 else M

def sidePortCutUpper (M : ℕ+) (normal : Fin 2) (upper : Bool) (count : Fin 2 → ℕ) : Fin 2 → ℕ :=
  fun i => sidePortCutLower M normal upper count i + count i

private theorem sidePort_gridCut_exact (x : ℤ) (a n k : ℕ) (ha : 0 < a) (hk : k ≤ n) :
    regularIntervalCut x (a * n) a k = x + ((a * k : ℕ) : ℤ) := by
  unfold regularIntervalCut
  rw [Nat.mul_div_cancel_left _ ha]
  split
  · rw [Nat.mul_comm k a]
  · have he : k = n := by omega
    rw [he]

theorem sidePortCarrier_width (B F : HalfOpenLatticeBox 2) (a : ℕ) (M : ℕ+)
    (normal : Fin 2) (upper : Bool) (i : Fin 2) :
    (sidePortCarrier B F a M normal upper).upper i - (sidePortCarrier B F a M normal upper).lower i =
      ((a * (3 * M) : ℕ) : ℤ) := by
  simp only [sidePortCarrier, macroGridBox, runGeometryBox, sidePortGridSize, add_sub_cancel_left]
  rfl

theorem sidePortCarrier_periodic (B F : HalfOpenLatticeBox 2) (a : ℕ) (M : ℕ+)
    (normal : Fin 2) (upper : Bool) (i : Fin 2) :
    ((M : ℕ) : ℤ) ∣
      (sidePortCarrier B F a M normal upper).upper i - (sidePortCarrier B F a M normal upper).lower i := by
  rw [sidePortCarrier_width]
  apply Int.natCast_dvd_natCast.mpr
  exact ⟨a * 3, by ring⟩

/-- The designated face of the physical footprint agrees with the base face. -/
def SidePortOnFace (B F : HalfOpenLatticeBox 2) (normal : Fin 2) (upper : Bool) : Prop :=
  if upper then F.upper normal = B.upper normal else F.lower normal = B.lower normal

/-- The fixed carrier touches the same normal face and leaves the required
clearance at its other faces. The physical footprint is an exact enclosure
in its macro grid. -/
theorem sidePortCarrier_spec (B F : HalfOpenLatticeBox 2) (a C : ℕ) (M : ℕ+)
    (normal : Fin 2) (upper : Bool) (count : Fin 2 → ℕ)
    (ha : 0 < a) (hCount : ∀ i, count i ≤ M)
    (hF : ∀ i, F.upper i - F.lower i = ((a * count i : ℕ) : ℤ))
    (hFace : SidePortOnFace B F normal upper)
    (hB : ((a * (3 * M) : ℕ) : ℤ) + (C : ℤ) ≤ B.upper normal - B.lower normal)
    (hTang : ∀ i ≠ normal, B.lower i + ((a * M : ℕ) : ℤ) + (C : ℤ) ≤ F.lower i ∧
      F.upper i + 2 * ((a * M : ℕ) : ℤ) + (C : ℤ) ≤ B.upper i) :
    let A := sidePortCarrier B F a M normal upper
    let lo := sidePortCutLower M normal upper count
    let hi := sidePortCutUpper M normal upper count
    (∀ i, lo i ≤ regularBoxWidth A i / a) ∧ (∀ i, hi i ≤ regularBoxWidth A i / a) ∧
    regularBoxEnclosure A a lo hi = F ∧ A.IsNestedIn B ∧ SidePortOnFace B A normal upper ∧
    (∀ i, A.lower i = B.lower i ∨ (C : ℤ) ≤ A.lower i - B.lower i) ∧
    (∀ i, A.upper i = B.upper i ∨ (C : ℤ) ≤ B.upper i - A.upper i) ∧
    (∀ i, F.lower i - ((a * (3 * M) : ℕ) : ℤ) ≤ A.lower i ∧
      A.upper i ≤ F.upper i + ((a * (3 * M) : ℕ) : ℤ)) ∧
    (∀ i ≠ normal, ((a * M : ℕ) : ℤ) ≤ F.lower i - A.lower i ∧
      ((a * M : ℕ) : ℤ) ≤ A.upper i - F.upper i) := by
  let A := sidePortCarrier B F a M normal upper
  let lo := sidePortCutLower M normal upper count
  let hi := sidePortCutUpper M normal upper count
  have hOrder (i : Fin 2) : F.lower i ≤ F.upper i := by
    have h := hF i
    have hN : (0 : ℤ) ≤ ((a * count i : ℕ) : ℤ) := Int.natCast_nonneg _
    omega
  have hSpan (i : Fin 2) : F.upper i - F.lower i ≤ ((a * M : ℕ) : ℤ) := by
    rw [hF]
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_left a (hCount i))
  have h3 : ((a * (3 * M) : ℕ) : ℤ) = 3 * ((a * M : ℕ) : ℤ) := by
    push_cast
    ring
  have hW (i : Fin 2) : A.upper i = A.lower i + ((a * (3 * M) : ℕ) : ℤ) := by
    have h := sidePortCarrier_width B F a M normal upper i
    change A.upper i - A.lower i = _ at h
    omega
  have hNat (i : Fin 2) : regularBoxWidth A i = a * (3 * (M : ℕ)) := by
    simp only [regularBoxWidth, A, sidePortCarrier_width, Int.toNat_natCast]
  have hHi (i : Fin 2) : hi i ≤ 3 * (M : ℕ) := by
    have hCount' := hCount i
    by_cases hn : i = normal
    · subst i
      have hCount' := hCount normal
      cases upper <;> simp [hi, sidePortCutUpper, sidePortCutLower] <;> omega
    · simp only [hi, sidePortCutUpper, sidePortCutLower, hn, if_false]
      omega
  have hLo (i : Fin 2) : lo i ≤ 3 * (M : ℕ) := (Nat.le_add_right _ _).trans (hHi i)
  have hLower (i : Fin 2) : F.lower i = A.lower i + ((a * lo i : ℕ) : ℤ) := by
    have hWidth := hF i
    have hCount' : count i ≤ 3 * (M : ℕ) := by have := hCount i; omega
    have hMul : a * count i ≤ a * (3 * (M : ℕ)) := Nat.mul_le_mul_left a hCount'
    by_cases hn : i = normal
    · subst i
      cases upper
      · have hf : F.lower normal = B.lower normal := hFace
        simp [A, lo, sidePortCarrier, macroGridBox, runGeometryBox, sidePortCarrierOrigin, sidePortCutLower, hf]
      · have hf : F.upper normal = B.upper normal := hFace
        have hl : A.lower normal = B.upper normal - ((a * (3 * M) : ℕ) : ℤ) := by
          simp [A, sidePortCarrier, sidePortCarrierOrigin, macroGridBox, runGeometryBox]
        have ho : lo normal = 3 * (M : ℕ) - count normal := by simp [lo, sidePortCutLower]
        rw [hl, ho, Nat.mul_sub, Nat.cast_sub hMul]
        omega
    · have he : A.lower i = F.lower i - ((a * M : ℕ) : ℤ) := by
        simp only [A, sidePortCarrier, macroGridBox, runGeometryBox, sidePortCarrierOrigin, hn, if_false]
      rw [he]
      change F.lower i = (F.lower i - ((a * M : ℕ) : ℤ)) + ((a * lo i : ℕ) : ℤ)
      simp [lo, sidePortCutLower, hn]
  have hUpper (i : Fin 2) : F.upper i = A.lower i + ((a * hi i : ℕ) : ℤ) := by
    have hl := hLower i
    have hf := hF i
    change F.upper i = A.lower i + ((a * (lo i + count i) : ℕ) : ℤ)
    rw [Nat.mul_add, Nat.cast_add]
    omega
  have hGeom (i : Fin 2) :
      (B.lower i ≤ A.lower i ∧ A.lower i ≤ A.upper i ∧ A.upper i ≤ B.upper i) ∧
      (A.lower i = B.lower i ∨ (C : ℤ) ≤ A.lower i - B.lower i) ∧
      (A.upper i = B.upper i ∨ (C : ℤ) ≤ B.upper i - A.upper i) ∧
      (F.lower i - ((a * (3 * M) : ℕ) : ℤ) ≤ A.lower i ∧
        A.upper i ≤ F.upper i + ((a * (3 * M) : ℕ) : ℤ)) := by
    have hS : (0 : ℤ) ≤ ((a * M : ℕ) : ℤ) := Int.natCast_nonneg _
    have hPosC : (0 : ℤ) ≤ C := Int.natCast_nonneg _
    by_cases hn : i = normal
    · subst i
      cases upper
      · have hl : A.lower normal = B.lower normal := by
          simp [A, sidePortCarrier, sidePortCarrierOrigin, macroGridBox, runGeometryBox]
        have hf : F.lower normal = B.lower normal := hFace
        have hw := hW normal
        have ho := hOrder normal
        rw [h3] at hB hw ⊢
        exact ⟨⟨by omega, by omega, by omega⟩, Or.inl hl, Or.inr (by omega), ⟨by omega, by omega⟩⟩
      · have hl : A.lower normal = B.upper normal - ((a * (3 * M) : ℕ) : ℤ) := by
          simp [A, sidePortCarrier, sidePortCarrierOrigin, macroGridBox, runGeometryBox]
        have hw := hW normal
        have hh : A.upper normal = B.upper normal := by omega
        have hf : F.upper normal = B.upper normal := hFace
        have ho := hOrder normal
        rw [h3] at hB hl hw ⊢
        exact ⟨⟨by omega, by omega, by omega⟩, Or.inr (by omega), Or.inl hh, ⟨by omega, by omega⟩⟩
    · have hl : A.lower i = F.lower i - ((a * M : ℕ) : ℤ) := by
        simp [A, sidePortCarrier, sidePortCarrierOrigin, macroGridBox, runGeometryBox, hn]
      have hw := hW i
      have ht := hTang i hn
      have ho := hOrder i
      rw [h3] at hw ⊢
      exact ⟨⟨by omega, by omega, by omega⟩, Or.inr (by omega), Or.inr (by omega), ⟨by omega, by omega⟩⟩
  refine ⟨fun i => ?_, fun i => ?_, ?_, fun i => (hGeom i).1, ?_,
    fun i => (hGeom i).2.1, fun i => (hGeom i).2.2.1, fun i => (hGeom i).2.2.2, ?_⟩
  · change lo i ≤ regularBoxWidth A i / a
    rw [hNat, Nat.mul_div_cancel_left _ ha]
    exact hLo i
  · change hi i ≤ regularBoxWidth A i / a
    rw [hNat, Nat.mul_div_cancel_left _ ha]
    exact hHi i
  · apply HalfOpenLatticeBox.ext <;> funext i
    · change regularIntervalCut (A.lower i) (regularBoxWidth A i) a (lo i) = F.lower i
      rw [hNat, sidePort_gridCut_exact _ _ _ _ ha (hLo i)]
      exact (hLower i).symm
    · change regularIntervalCut (A.lower i) (regularBoxWidth A i) a (hi i) = F.upper i
      rw [hNat, sidePort_gridCut_exact _ _ _ _ ha (hHi i)]
      exact (hUpper i).symm
  · cases upper with
    | false =>
      simp [SidePortOnFace, sidePortCarrier, sidePortCarrierOrigin, macroGridBox, runGeometryBox]
    | true =>
      change A.upper normal = B.upper normal
      rw [hW]
      have hl : A.lower normal = B.upper normal - ((a * (3 * M) : ℕ) : ℤ) := by
        simp [A, sidePortCarrier, sidePortCarrierOrigin, macroGridBox, runGeometryBox]
      rw [hl, sub_add_cancel]
  · intro i hn
    change ((a * M : ℕ) : ℤ) ≤ F.lower i - A.lower i ∧
      ((a * M : ℕ) : ℤ) ≤ A.upper i - F.upper i
    have hl : A.lower i = F.lower i - ((a * M : ℕ) : ℤ) := by
      simp [A, sidePortCarrier, sidePortCarrierOrigin, macroGridBox, runGeometryBox, hn]
    have hw := hW i
    have hs := hSpan i
    rw [h3] at hw
    exact ⟨by omega, by omega⟩

def sidePortEvent (z : ℤ) (depth : ℕ) : EventInterval :=
  ⟨z, z + (depth : ℤ), le_add_of_nonneg_right (Int.natCast_nonneg _)⟩

/-- Round one cluster's absorption stage outward to the period lattice.
The stage and its height are common to all ports, and every port keeps
its own exact lower endpoint and depth. -/
theorem exists_sidePortClusterAlignedStage {ι : Type*} (ports : Finset ι)
    (level : ι → ℤ) (depth : ι → ℕ) (M margin : ℕ) (hM : 0 < M) :
    let hull := eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) ports
    ∃ (start : ℤ) (H : ℕ) (front : ι → ℕ),
      (M : ℤ) ∣ start ∧ M ∣ H ∧ H ≤ hull.width + 2 * margin + 2 * M ∧
      (∀ p ∈ ports, start + (front p : ℤ) = level p ∧
        margin ≤ front p ∧ front p + depth p + margin ≤ H) ∧
      ∀ p q, level p = level q → front p = front q := by
  let source (p : ι) := sidePortEvent (level p) (depth p)
  let hull := eventPhysicalHull source ports
  let E := eventWorkEnvelope M margin (fun _ => 0) hM hull
  let front (p : ι) := (level p - E.lower).toNat
  obtain ⟨hl, hu⟩ := eventWorkEnvelope_dvd M margin (fun _ => 0) hM hull
  have hw : M ∣ E.width := by
    apply Int.natCast_dvd_natCast.mp
    rw [EventInterval.width_cast]
    exact dvd_sub hu hl
  have hSize : E.width ≤ hull.width + 2 * margin + 2 * M := by
    simpa only [Nat.add_zero] using eventWorkEnvelope_width_le M margin (fun _ => 0) hM hull
  refine ⟨E.lower, E.width, front, hl, hw, hSize, ?_, ?_⟩
  · intro p hp
    have hPad := eventWorkEnvelope_member_padding source hp M margin (fun _ => 0) hM
    change E.lower + (margin : ℤ) ≤ level p ∧ level p + (depth p : ℤ) + (margin : ℤ) ≤ E.upper at hPad
    obtain ⟨hleft, hright⟩ := hPad
    have hMargin : (0 : ℤ) ≤ margin := Int.natCast_nonneg margin
    have hc : (front p : ℤ) = level p - E.lower := Int.toNat_of_nonneg (by omega)
    have hwidth := E.width_cast
    refine ⟨by omega, Int.ofNat_le.mp (by omega), Int.ofNat_le.mp ?_⟩
    push_cast
    omega
  · intro p q he
    simp only [front, he]

/-- Two literal ports in the same bounded cluster must separate along
a horizontal axis once the prescribed gap exceeds the physical hull. -/
theorem sidePort_horizontalClear_of_cluster {ι : Type*} (ports : Finset ι)
    (F : ι → HalfOpenLatticeBox 2) (level : ι → ℤ) (depth : ι → ℕ)
    {p q : ι} (hp : p ∈ ports) (hq : q ∈ ports) (G : ℤ)
    (hG : ((eventPhysicalHull (fun j => sidePortEvent (level j) (depth j)) ports).width : ℤ) < G)
    (hSep : sourceWindowsClear G (tailPrismBox (level p) (depth p) (F p))
      (tailPrismBox (level q) (depth q) (F q))) :
    sourceWindowsClear G (F p) (F q) := by
  obtain ⟨i, hi⟩ := hSep
  refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
  intro h
  let E := eventPhysicalHull (fun j => sidePortEvent (level j) (depth j)) ports
  have hp' := inside_eventPhysicalHull (fun j => sidePortEvent (level j) (depth j)) hp
  have hq' := inside_eventPhysicalHull (fun j => sidePortEvent (level j) (depth j)) hq
  change (E.width : ℤ) < G at hG
  rw [EventInterval.width_cast] at hG
  change E.lower ≤ level p ∧ level p + (depth p : ℤ) ≤ E.upper at hp'
  change E.lower ≤ level q ∧ level q + (depth q : ℤ) ≤ E.upper at hq'
  change level p + (depth p : ℤ) + G ≤ level q ∨ level q + (depth q : ℤ) + G ≤ level p at h
  have hPosP := Int.natCast_nonneg (depth p)
  have hPosQ := Int.natCast_nonneg (depth q)
  rcases h with h | h <;> omega

private theorem separatedBy_of_carrierReach {A A' B B' : HalfOpenLatticeBox 2} {G g r s : ℤ}
    (h : sourceWindowsClear G A B) (hr : ∀ i, A.lower i - r ≤ A'.lower i ∧ A'.upper i ≤ A.upper i + r)
    (hs : ∀ i, B.lower i - s ≤ B'.lower i ∧ B'.upper i ≤ B.upper i + s) (hG : g + r + s ≤ G) :
    A'.SeparatedBy B' g := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨hl, hu⟩ := hr i
  obtain ⟨hl', hu'⟩ := hs i
  change A.upper i + G ≤ B.lower i ∨ B.upper i + G ≤ A.lower i at hi
  rcases hi with hi | hi
  · exact ⟨i, Or.inl (by omega)⟩
  · exact ⟨i, Or.inr (by omega)⟩

set_option maxHeartbeats 700000 in
/-- Generate the full tagged clearance and exact cut data expected by
side-port emission. The parked squares are already clear of the original
physical ports, and the work cluster carries a strict vertical bound. -/
theorem sidePort_prepare_cluster {ι : Type} (ports : Finset ι) (B : HalfOpenLatticeBox 2)
    (F : ι → HalfOpenLatticeBox 2) (normal : ι → Fin 2) (upper : ι → Bool)
    (count : ι → Fin 2 → ℕ) (level : ι → ℤ) (depth : ι → ℕ)
    (a C : ℕ) (M : ℕ+) (ha : 0 < a) (passive : Boundary a) (G : ℤ)
    (hPass : BottomPortClearance C B passive.anchors (square a))
    (hCount : ∀ p ∈ ports, ∀ i, count p i ≤ M)
    (hF : ∀ p ∈ ports, ∀ i, (F p).upper i - (F p).lower i = ((a * count p i : ℕ) : ℤ))
    (hFace : ∀ p ∈ ports, SidePortOnFace B (F p) (normal p) (upper p))
    (hB : ∀ i, ((a * (3 * M) : ℕ) : ℤ) + (C : ℤ) ≤ B.upper i - B.lower i)
    (hTang : ∀ p ∈ ports, ∀ i ≠ normal p,
      B.lower i + ((a * M : ℕ) : ℤ) + (C : ℤ) ≤ (F p).lower i ∧
      (F p).upper i + 2 * ((a * M : ℕ) : ℤ) + (C : ℤ) ≤ B.upper i)
    (hFat : C ≤ a * (3 * M))
    (hRange : ((eventPhysicalHull (fun j => sidePortEvent (level j) (depth j)) ports).width : ℤ) < G)
    (hG : 6 * (C : ℤ) + 2 * ((a * (3 * M) : ℕ) : ℤ) ≤ G)
    (hSep : ∀ p ∈ ports, ∀ q ∈ ports, p ≠ q →
      sourceWindowsClear G (tailPrismBox (level p) (depth p) (F p))
        (tailPrismBox (level q) (depth q) (F q)))
    (hSparse : ∀ p ∈ ports, ∀ x ∈ passive.anchors,
      sourceWindowsClear (6 * (C : ℤ) + ((a * (3 * M) : ℕ) : ℤ)) (F p) (square a x)) :
    let A := fun p => sidePortCarrier B (F p) a M (normal p) (upper p)
    let lo := fun p => sidePortCutLower M (normal p) (upper p) (count p)
    let hi := fun p => sidePortCutUpper M (normal p) (upper p) (count p)
    BottomPortClearance C B (ports.disjSum passive.anchors) (Sum.elim A (square a)) ∧
    (∀ p ∈ ports, ∀ i, lo p i ≤ regularBoxWidth (A p) i / a) ∧
    (∀ p ∈ ports, ∀ i, hi p i ≤ regularBoxWidth (A p) i / a) ∧
    (∀ p ∈ ports, regularBoxEnclosure (A p) a (lo p) (hi p) = F p) ∧
    (∀ p ∈ ports, ∀ i, ((M : ℕ) : ℤ) ∣ (A p).upper i - (A p).lower i) ∧
    (∀ p ∈ ports, SidePortOnFace B (A p) (normal p) (upper p)) := by
  let A (p : ι) := sidePortCarrier B (F p) a M (normal p) (upper p)
  let lo (p : ι) := sidePortCutLower M (normal p) (upper p) (count p)
  let hi (p : ι) := sidePortCutUpper M (normal p) (upper p) (count p)
  let R : ℤ := ((a * (3 * M) : ℕ) : ℤ)
  have hPrepared (p : ι) (hp : p ∈ ports) :=
    sidePortCarrier_spec B (F p) a C M (normal p) (upper p) (count p) ha
      (hCount p hp) (hF p hp) (hFace p hp) (hB (normal p)) (hTang p hp)
  have hl (p : ι) (hp : p ∈ ports) : (A p).IsNestedIn B := (hPrepared p hp).2.2.2.1
  have hReach (p : ι) (hp : p ∈ ports) (i : Fin 2) :
      (F p).lower i - R ≤ (A p).lower i ∧ (A p).upper i ≤ (F p).upper i + R :=
    (hPrepared p hp).2.2.2.2.2.2.2.1 i
  have hPP (p q : ι) (hp : p ∈ ports) (hq : q ∈ ports) (hne : p ≠ q) :
      (A p).SeparatedBy (A q) (6 * (C : ℤ)) := by
    apply separatedBy_of_carrierReach
      (sidePort_horizontalClear_of_cluster ports F level depth hp hq G hRange (hSep p hp q hq hne))
      (hReach p hp) (hReach q hq)
    change 6 * (C : ℤ) + R + R ≤ G
    linarith only [hG, show R = ((a * (3 * M) : ℕ) : ℤ) from rfl]
  have hPS (p : ι) (x : Site 2) (hp : p ∈ ports) (hx : x ∈ passive.anchors) :
      (A p).SeparatedBy (square a x) (6 * (C : ℤ)) := by
    apply separatedBy_of_carrierReach (hSparse p hp x hx) (hReach p hp)
      (s := 0) (fun _ => by simp)
    simp [R]
  have hSP (x : Site 2) (p : ι) (hx : x ∈ passive.anchors) (hp : p ∈ ports) :
      (square a x).SeparatedBy (A p) (6 * (C : ℤ)) := by
    obtain ⟨i, hi⟩ := hPS p x hp hx
    exact ⟨i, hi.symm⟩
  refine ⟨⟨hPass.baseThick, ?_, ?_, ?_, ?_, ?_⟩,
    fun p hp => (hPrepared p hp).1, fun p hp => (hPrepared p hp).2.1,
    fun p hp => (hPrepared p hp).2.2.1,
    fun p _ i => sidePortCarrier_periodic B (F p) a M (normal p) (upper p) i,
    fun p hp => (hPrepared p hp).2.2.2.2.1⟩
  · rintro (p | x) h
    · exact hl p (Finset.inl_mem_disjSum.mp h)
    · exact hPass.nested x (Finset.inr_mem_disjSum.mp h)
  · rintro (p | x) h i
    · change (C : ℤ) ≤ (A p).upper i - (A p).lower i
      rw [sidePortCarrier_width]
      exact Int.ofNat_le.mpr hFat
    · exact hPass.portThick x (Finset.inr_mem_disjSum.mp h) i
  · rintro (p | x) h i
    · exact (hPrepared p (Finset.inl_mem_disjSum.mp h)).2.2.2.2.2.1 i
    · exact hPass.lowerGap x (Finset.inr_mem_disjSum.mp h) i
  · rintro (p | x) h i
    · exact (hPrepared p (Finset.inl_mem_disjSum.mp h)).2.2.2.2.2.2.1 i
    · exact hPass.upperGap x (Finset.inr_mem_disjSum.mp h) i
  · rintro (p | x) hp (q | y) hq hne
    · exact hPP p q (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq)
        (fun he => hne (congrArg Sum.inl he))
    · exact hPS p y (Finset.inl_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq)
    · exact hSP x q (Finset.inr_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq)
    · exact hPass.separated x (Finset.inr_mem_disjSum.mp hp) y (Finset.inr_mem_disjSum.mp hq)
        (fun he => hne (congrArg Sum.inr he))

end ContinuousRectangleTilings

