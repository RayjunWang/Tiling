import Theorems.RectangleTilingsCoarsePartition
import Mathlib.Data.Prod.Lex
import Mathlib.Order.PiLex
import Mathlib.Topology.LocallyConstant.Basic

/-!
# A local conflict palette for carrier requests

Requests at a site have ordered chart-relative descriptors. An auxiliary
box supplies the origin for grid-cell coordinates. Order the requests in
one cell by their offsets and descriptors to obtain a finite rank.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

noncomputable section

variable {d : ℕ} {κ : Type*} [LinearOrder κ]

/-- Requests within radius `N`, recorded at offsets from the supplied center. -/
def requestChart (requests : Site d → Finset κ) (N : ℕ) (center : Site d) :
    Finset (Site d × κ) :=
  (latticeCube d N).biUnion fun z =>
    (requests (center + z)).map ⟨fun k => (z, k), fun _ _ h => congrArg Prod.snd h⟩

@[simp] theorem mem_requestChart (requests : Site d → Finset κ) (N : ℕ) (center z : Site d)
    (k : κ) : (z, k) ∈ requestChart requests N center ↔
      z ∈ latticeCube d N ∧ k ∈ requests (center + z) := by
  simp [requestChart, Finset.mem_biUnion, Finset.mem_map]

/-- Chart-relative grid cell occupied by the given site. -/
def requestGridCell (N : ℕ) (origin p : Site d) : Site d :=
  fun i => (p i - origin i) / (N : ℤ)

private def requestGridOrigin (N : ℕ) (origin b : Site d) : Site d :=
  fun i => origin i + (N : ℤ) * b i

private theorem requestGrid_remainder {N : ℕ} (hN : 0 < N) (origin p : Site d) (i : Fin d) :
    let c := requestGridOrigin N origin (requestGridCell N origin p)
    0 ≤ (p - c) i ∧ (p - c) i < (N : ℤ) := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have he := Int.emod_add_mul_ediv (p i - origin i) (N : ℤ)
  have he' : (p - requestGridOrigin N origin (requestGridCell N origin p)) i =
      (p i - origin i) % (N : ℤ) := by
    change p i - (origin i + (N : ℤ) * ((p i - origin i) / (N : ℤ))) = _
    omega
  dsimp only
  rw [he']
  exact ⟨Int.emod_nonneg _ hN'.ne', Int.emod_lt_of_pos _ hN'⟩

private def requestCellChart (requests : Site d → Finset κ) (N : ℕ) (B : HalfOpenLatticeBox d)
    (b : Site d) : Finset (Site d × κ) := by
  classical
  let c := requestGridOrigin N B.lower b
  exact (requestChart requests N c).filter (fun a => c + a.1 ∈ B.cells ∧
    ∀ i, 0 ≤ a.1 i ∧ a.1 i < (N : ℤ))

private def requestOrderKey (a : Site d × κ) : Lex (Lex (Site d) × κ) :=
  toLex (toLex a.1, a.2)

omit [LinearOrder κ] in
private theorem requestOrderKey_injective :
    Function.Injective (requestOrderKey (d := d) (κ := κ)) := by
  intro a b h
  have he : (toLex a.1, a.2) = (toLex b.1, b.2) :=
    congrArg (ofLex : Lex (Lex (Site d) × κ) → Lex (Site d) × κ) h
  exact Prod.ext (congrArg (fun k : Lex (Site d) × κ => ofLex k.1) he)
    (congrArg Prod.snd he)

private def requestRank (S : Finset (Site d × κ)) (a : Site d × κ) : ℕ :=
  (S.filter fun b => requestOrderKey b < requestOrderKey a).card

private theorem requestRank_lt_card {S : Finset (Site d × κ)} {a : Site d × κ} (ha : a ∈ S) :
    requestRank S a < S.card :=
  Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨a, ha, lt_irrefl _⟩)

private theorem requestRank_injOn (S : Finset (Site d × κ)) :
    (S : Set (Site d × κ)).InjOn (requestRank S) := by
  intro a ha b hb h
  have hlt {a b : Site d × κ} (ha : a ∈ S) (hab : requestOrderKey a < requestOrderKey b) :
      requestRank S a < requestRank S b := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun z hz => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hab⟩, ?_⟩
    intro he
    have hx : a ∈ S.filter (fun z => requestOrderKey z < requestOrderKey b) :=
      Finset.mem_filter.mpr ⟨ha, hab⟩
    rw [← he] at hx
    exact (lt_irrefl _) (Finset.mem_filter.mp hx).2
  rcases lt_trichotomy (requestOrderKey a) (requestOrderKey b) with hab | hab | hab
  · exact False.elim ((ne_of_lt (hlt ha hab)) h)
  · exact requestOrderKey_injective hab
  · exact False.elim ((ne_of_lt (hlt hb hab)) h.symm)

/-- Color a descriptor at `p` by its local grid coordinates and within-cell rank. -/
def requestConflictColor (requests : Site d → Finset κ) (N : ℕ)
    (B : HalfOpenLatticeBox d) (p : Site d) (k : κ) : Site d × ℕ :=
  let b := requestGridCell N B.lower p
  let c := requestGridOrigin N B.lower b
  (b, requestRank (requestCellChart requests N B b) (p - c, k))

private theorem own_request_mem_requestCellChart {N : ℕ} (hN : 0 < N)
    (requests : Site d → Finset κ) (B : HalfOpenLatticeBox d)
    (p : Site d) (k : κ) (hp : p ∈ B.cells) (hk : k ∈ requests p) :
    let b := requestGridCell N B.lower p
    let c := requestGridOrigin N B.lower b
    (p - c, k) ∈ requestCellChart requests N B b := by
  classical
  dsimp only
  let b := requestGridCell N B.lower p
  let c := requestGridOrigin N B.lower b
  have hr (i : Fin d) : 0 ≤ (p-c) i ∧ (p-c) i < (N : ℤ) :=
    requestGrid_remainder hN B.lower p i
  have he : c + (p - c) = p := by abel
  unfold requestCellChart
  apply Finset.mem_filter.mpr
  refine ⟨(mem_requestChart requests N c _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · exact (mem_latticeCube _).mpr fun i => by
      rw [abs_of_nonneg (hr i).1]
      exact (hr i).2.le
  · change k ∈ requests (c + (p - c))
    rwa [he]
  · change c + (p - c) ∈ B.cells ∧ ∀ i, 0 ≤ (p - c) i ∧ (p - c) i < (N : ℤ)
    exact ⟨he.symm ▸ hp, hr⟩

/-- The orbitwise palette is independent of the lattice scale. -/
def requestConflictPalette (d L K : ℕ) : Finset (Site d × ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Ico (0 : ℤ) (2 * (L : ℤ)))).product (Finset.range K)

theorem requestConflictPalette_card (d L K : ℕ) :
    (requestConflictPalette d L K).card = (2 * L) ^ d * K := by
  have h : (Finset.Ico (0 : ℤ) (2 * (L : ℤ))).card = 2 * L := by
    rw [Int.card_Ico]
    omega
  simp [requestConflictPalette, Fintype.card_piFinset, h]

theorem requestConflictColor_mem_palette {N L K : ℕ} (hN : 0 < N)
    (requests : Site d → Finset κ) (B : HalfOpenLatticeBox d) (p : Site d) (k : κ)
    (hp : p ∈ B.cells) (hk : k ∈ requests p)
    (hwidth : ∀ i, B.upper i - B.lower i ≤ (2 * L * N : ℕ))
    (hdensity : ∀ c, (requestChart requests N c).card ≤ K) :
    requestConflictColor requests N B p k ∈ requestConflictPalette d L K := by
  classical
  apply Finset.mem_product.mpr
  constructor
  · apply Fintype.mem_piFinset.mpr
    intro i
    have hN' : (0 : ℤ) < N := by exact_mod_cast hN
    have hi := hp i
    have hw := hwidth i
    push_cast at hw
    change (p i - B.lower i) / (N : ℤ) ∈ Finset.Ico 0 (2 * (L : ℤ))
    apply Finset.mem_Ico.mpr
    exact ⟨Int.ediv_nonneg (by omega) hN'.le,
      (Int.ediv_lt_iff_lt_mul hN').mpr (by omega)⟩
  · apply Finset.mem_range.mpr
    let b := requestGridCell N B.lower p
    let c := requestGridOrigin N B.lower b
    change requestRank (requestCellChart requests N B b) (p - c, k) < K
    apply (requestRank_lt_card (own_request_mem_requestCellChart hN requests B p k hp hk)).trans_le
    have hsub : requestCellChart requests N B b ⊆ requestChart requests N c :=
      Finset.filter_subset _ _
    exact (Finset.card_le_card hsub).trans (hdensity c)

private theorem auxiliary_boxes_eq_of_near_same_grid {N L C : ℕ} (hN : 0 < N) (hL : C + 1 ≤ L)
    (boxes : Site d → HalfOpenLatticeBox d) (p q : Site d)
    (hstable : ∀ u v, v ∈ (boxes u).cells → boxes v = boxes u)
    (hwidth : ∀ u i, (L * N : ℕ) ≤ (boxes u).upper i - (boxes u).lower i)
    (hnear : CoordinateDistLE (C * N) p q)
    (hsame : requestGridCell N (boxes p).lower p = requestGridCell N (boxes q).lower q) :
    boxes p = boxes q := by
  let b := requestGridCell N (boxes p).lower p
  let x := requestGridOrigin N (boxes p).lower b
  let y := requestGridOrigin N (boxes q).lower b
  let w : Site d := fun i => max ((boxes p).lower i) ((boxes q).lower i)
  have hclose (i : Fin d) : |(boxes p).lower i - (boxes q).lower i| < (L * N : ℕ) := by
    have hp : 0 ≤ (p - x) i ∧ (p - x) i < (N : ℤ) :=
      requestGrid_remainder hN (boxes p).lower p i
    have hq : 0 ≤ (q - y) i ∧ (q - y) i < (N : ℤ) := by
      simpa only [← hsame] using requestGrid_remainder hN (boxes q).lower q i
    have hd : (boxes p).lower i - (boxes q).lower i =
        p i - q i - ((p - x) i - (q - y) i) := by
      simp only [Pi.sub_apply, x, y, requestGridOrigin]
      ring
    have hl : (((C + 1) * N : ℕ) : ℤ) ≤ ((L * N : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right N hL
    have hn := abs_le.mp (hnear i)
    push_cast at hl hn ⊢
    rw [add_mul, one_mul] at hl
    rw [hd, abs_lt]
    constructor <;> omega
  have hp : w ∈ (boxes p).cells := by
    intro i
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hclose i)
    have hw := hwidth p i
    change (boxes p).lower i ≤ max ((boxes p).lower i) ((boxes q).lower i) ∧
      max ((boxes p).lower i) ((boxes q).lower i) < (boxes p).upper i
    exact ⟨le_max_left _ _, max_lt (by omega) (by omega)⟩
  have hq : w ∈ (boxes q).cells := by
    intro i
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hclose i)
    have hw := hwidth q i
    change (boxes q).lower i ≤ max ((boxes p).lower i) ((boxes q).lower i) ∧
      max ((boxes p).lower i) ((boxes q).lower i) < (boxes q).upper i
    exact ⟨le_max_right _ _, max_lt (by omega) (by omega)⟩
  exact (hstable p w hp).symm.trans (hstable q w hq)

/-- Nearby distinct requests receive distinct colors, including requests
on different face patches. -/
theorem requestConflictColor_ne_of_near {N L C : ℕ} (hN : 0 < N) (hL : C + 1 ≤ L)
    (requests : Site d → Finset κ) (boxes : Site d → HalfOpenLatticeBox d)
    (hcontain : ∀ p, p ∈ (boxes p).cells)
    (hstable : ∀ u v, v ∈ (boxes u).cells → boxes v = boxes u)
    (hwidth : ∀ u i, (L * N : ℕ) ≤ (boxes u).upper i - (boxes u).lower i)
    {p q : Site d} {k l : κ} (hk : k ∈ requests p) (hl : l ∈ requests q)
    (hnear : CoordinateDistLE (C * N) p q) (hne : (p, k) ≠ (q, l)) :
    requestConflictColor requests N (boxes p) p k ≠ requestConflictColor requests N (boxes q) q l := by
  intro he
  have hb := congrArg Prod.fst he
  change requestGridCell N (boxes p).lower p = requestGridCell N (boxes q).lower q at hb
  have hB := auxiliary_boxes_eq_of_near_same_grid hN hL boxes p q hstable hwidth hnear hb
  rw [← hB] at hb he
  let b := requestGridCell N (boxes p).lower p
  let c := requestGridOrigin N (boxes p).lower b
  change b = requestGridCell N (boxes p).lower q at hb
  have hp := own_request_mem_requestCellChart hN requests (boxes p) p k (hcontain p) hk
  have hq := own_request_mem_requestCellChart hN requests (boxes p) q l
    (hB ▸ hcontain q) hl
  dsimp only at hq
  rw [← hb] at hq
  have hr := congrArg Prod.snd he
  change requestRank (requestCellChart requests N (boxes p) b) (p - c, k) =
    requestRank (requestCellChart requests N (boxes p) (requestGridCell N (boxes p).lower q))
      (q - requestGridOrigin N (boxes p).lower (requestGridCell N (boxes p).lower q), l) at hr
  rw [← hb] at hr
  have he' : (p - c, k) = (q - c, l) :=
    requestRank_injOn _ hp hq hr
  have hpq : p - c = q - c := congrArg Prod.fst he'
  have hkl : k = l := congrArg Prod.snd he'
  exact hne (Prod.ext (sub_left_inj.mp hpq) hkl)

/-- The color at `p` needs its own auxiliary box and only requests
within distance `N` of `p`. -/
theorem requestConflictColor_eq_of_local_agreement {N : ℕ} (hN : 0 < N)
    {requests other : Site d → Finset κ} {B D : HalfOpenLatticeBox d}
    (p : Site d) (k : κ) (hBD : B = D)
    (h : ∀ q, CoordinateDistLE N q p → requests q = other q) :
    requestConflictColor requests N B p k = requestConflictColor other N D p k := by
  subst D
  let b := requestGridCell N B.lower p
  let c := requestGridOrigin N B.lower b
  have he : requestCellChart requests N B b = requestCellChart other N B b := by
    ext a
    obtain ⟨z, l⟩ := a
    simp only [requestCellChart, Finset.mem_filter, mem_requestChart]
    change
      (z ∈ latticeCube d N ∧ l ∈ requests (c + z)) ∧
          ((c + z) ∈ B.cells ∧ ∀ i, 0 ≤ z i ∧ z i < (N : ℤ)) ↔
      (z ∈ latticeCube d N ∧ l ∈ other (c + z)) ∧
          ((c + z) ∈ B.cells ∧ ∀ i, 0 ≤ z i ∧ z i < (N : ℤ))
    by_cases hz : ∀ i, 0 ≤ z i ∧ z i < (N : ℤ)
    · have hdist : CoordinateDistLE N (c + z) p := by
        intro i
        have hp : 0 ≤ (p-c) i ∧ (p-c) i < (N : ℤ) := requestGrid_remainder hN B.lower p i
        have hi := hz i
        simp only [Pi.sub_apply, Pi.add_apply] at hp ⊢
        rw [abs_le]
        constructor <;> omega
      rw [h _ hdist]
    · simp [hz]
  change (b, requestRank (requestCellChart requests N B b) (p - c, k)) =
    (b, requestRank (requestCellChart other N B b) (p - c, k))
  rw [he]

/-- Translating the boxes and requests leaves the chosen color unchanged. -/
theorem requestConflictColor_translate (N : ℕ) (g : Site d)
    (requests shifted : Site d → Finset κ) (hreq : ∀ q, shifted (g + q) = requests q)
    (B : HalfOpenLatticeBox d) (p : Site d) (k : κ) :
    requestConflictColor shifted N (B.translate g) (g + p) k =
      requestConflictColor requests N B p k := by
  let b := requestGridCell N B.lower p
  let c := requestGridOrigin N B.lower b
  have hb : requestGridCell N (B.translate g).lower (g + p) = b := by
    have he : g + p - (g + B.lower) = p - B.lower := by abel
    exact funext fun i => congrArg (fun z : Site d => z i / (N : ℤ)) he
  have hc : requestGridOrigin N (B.translate g).lower b = g + c := by
    funext i
    simp [requestGridOrigin, HalfOpenLatticeBox.translate, c, add_assoc]
  have he : requestCellChart shifted N (B.translate g) b = requestCellChart requests N B b := by
    ext a
    obtain ⟨z, l⟩ := a
    simp only [requestCellChart, Finset.mem_filter, mem_requestChart, hc, add_assoc]
    rw [hreq (c + z), HalfOpenLatticeBox.mem_translate_iff]
  have hsub : (g + p) - (g + c) = p - c := by abel
  unfold requestConflictColor
  dsimp only
  rw [hb, hc, he, hsub]

/-- Pointwise continuous request lists and a continuous auxiliary box
give a locally constant color. -/
theorem isLocallyConstant_requestConflictColor {X : Type*} [TopologicalSpace X]
    {N : ℕ} (hN : 0 < N) (requests : X → Site d → Finset κ)
    (boxes : X → Site d → HalfOpenLatticeBox d)
    (hreq : ∀ q, IsLocallyConstant (fun x => requests x q))
    (hbox : ∀ q, Continuous (fun x => boxes x q)) (p : Site d) (k : κ) :
    IsLocallyConstant (fun x => requestConflictColor (requests x) N (boxes x p) p k) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  let W := (latticeCube d N).image (fun z => p + z)
  let U := {y | boxes y p = boxes x p} ∩ ⋂ q ∈ W, {y | requests y q = requests x q}
  have hb : IsLocallyConstant (fun y => boxes y p) :=
    (IsLocallyConstant.iff_continuous _).mpr (hbox p)
  refine ⟨U, (hb.isOpen_fiber _).inter
    (isOpen_biInter_finset fun q _ => (hreq q).isOpen_fiber _),
    ⟨rfl, Set.mem_iInter₂.mpr (fun _ _ => rfl)⟩, ?_⟩
  intro y hy
  apply requestConflictColor_eq_of_local_agreement hN p k hy.1
  intro q hq
  have hz : q - p ∈ latticeCube d N := (coordinateDistLE_iff_sub_mem_cube _ _).mp hq
  have hqW : q ∈ W := Finset.mem_image.mpr ⟨q - p, hz, by abel⟩
  exact Set.mem_iInter₂.mp hy.2 q hqW

private def auxiliaryInterval (s lo hi p : ℤ) : ℤ × ℤ :=
  let n := (hi - lo) / s
  let k := min ((p - lo) / s) (n - 1)
  let a := lo + s * k
  (a, if k = n - 1 then hi else a + s)

private theorem auxiliaryInterval_spec {s lo hi p : ℤ} (hs : 0 < s) (hw : s ≤ hi - lo)
    (hp : lo ≤ p ∧ p < hi) :
    let A := auxiliaryInterval s lo hi p
    (lo ≤ A.1 ∧ A.1 ≤ p ∧ p < A.2 ∧ A.2 ≤ hi) ∧
    (s ≤ A.2 - A.1 ∧ A.2 - A.1 < 2 * s) ∧
    ∀ q, A.1 ≤ q → q < A.2 → auxiliaryInterval s lo hi q = A := by
  dsimp only
  let n := (hi - lo) / s
  let u := (p - lo) / s
  let k := min u (n - 1)
  let a := lo + s * k
  have hn : 1 ≤ n := (Int.le_ediv_iff_mul_le hs).mpr (by simpa using hw)
  have hu : 0 ≤ u := Int.ediv_nonneg (by omega) hs.le
  have hk0 : 0 ≤ k := le_min hu (by omega)
  have hkn : k ≤ n - 1 := min_le_right _ _
  have hku : k ≤ u := min_le_left _ _
  have heL := Int.emod_add_mul_ediv (hi - lo) s
  change (hi - lo) % s + s * n = hi - lo at heL
  have hremL := Int.emod_nonneg (hi - lo) hs.ne'
  have hremL' := Int.emod_lt_of_pos (hi - lo) hs
  have heP := Int.emod_add_mul_ediv (p - lo) s
  change (p - lo) % s + s * u = p - lo at heP
  have hremP := Int.emod_nonneg (p - lo) hs.ne'
  have hremP' := Int.emod_lt_of_pos (p - lo) hs
  have hal : lo ≤ a := le_add_of_nonneg_right (mul_nonneg hs.le hk0)
  have hap : a ≤ p := by
    have h := mul_le_mul_of_nonneg_left hku hs.le
    change lo + s * k ≤ p
    omega
  have hq (q : ℤ) (haq : a ≤ q) : k ≤ (q - lo) / s := by
    apply (Int.le_ediv_iff_mul_le hs).mpr
    rw [mul_comm]
    change lo + s * k ≤ q at haq
    omega
  change (lo ≤ a ∧ a ≤ p ∧ p < (if k = n - 1 then hi else a + s) ∧
      (if k = n - 1 then hi else a + s) ≤ hi) ∧
    (s ≤ (if k = n - 1 then hi else a + s) - a ∧
      (if k = n - 1 then hi else a + s) - a < 2 * s) ∧
    ∀ q, a ≤ q → q < (if k = n - 1 then hi else a + s) →
      auxiliaryInterval s lo hi q = (a, if k = n - 1 then hi else a + s)
  by_cases hlast : k = n - 1
  · rw [if_pos hlast]
    have he : s * n = s * k + s := by rw [hlast, mul_sub, mul_one]; omega
    have hw' : s ≤ hi - a ∧ hi - a < 2 * s := by
      change s ≤ hi - (lo + s * k) ∧ hi - (lo + s * k) < 2 * s
      constructor <;> omega
    refine ⟨⟨hal, hap, hp.2, le_rfl⟩, hw', fun q haq _ => ?_⟩
    have hidx : min ((q - lo) / s) (n - 1) = k :=
      (min_eq_right (hlast ▸ hq q haq)).trans hlast.symm
    simp only [auxiliaryInterval]
    change (lo + s * min ((q - lo) / s) (n - 1), _) = _
    rw [hidx, if_pos hlast]
  · rw [if_neg hlast]
    have hku' : k = u := by
      rcases le_total u (n - 1) with h | h
      · exact min_eq_left h
      · exact (hlast (min_eq_right h)).elim
    have hp' : p < a + s := by
      change p < lo + s * k + s
      rw [hku']
      omega
    have hhi : a + s ≤ hi := by
      have h := mul_le_mul_of_nonneg_left (show k + 1 ≤ n by omega) hs.le
      rw [mul_add, mul_one] at h
      change lo + s * k + s ≤ hi
      omega
    refine ⟨⟨hal, hap, hp', hhi⟩, ⟨by omega, by omega⟩, fun q haq hqa => ?_⟩
    have hupper : (q - lo) / s < k + 1 := by
      apply (Int.ediv_lt_iff_lt_mul hs).mpr
      rw [add_mul, one_mul, mul_comm k s]
      change q < lo + s * k + s at hqa
      omega
    have heq : (q - lo) / s = k := by have := hq q haq; omega
    have hidx : min ((q - lo) / s) (n - 1) = k := by rw [heq, min_eq_left hkn]
    simp only [auxiliaryInterval]
    change (lo + s * min ((q - lo) / s) (n - 1), _) = _
    rw [hidx, if_neg hlast]

private theorem auxiliaryInterval_translate (s g lo hi p : ℤ) :
    auxiliaryInterval s (g + lo) (g + hi) (g + p) =
      (g + (auxiliaryInterval s lo hi p).1, g + (auxiliaryInterval s lo hi p).2) := by
  unfold auxiliaryInterval
  rw [show g + hi - (g + lo) = hi - lo by omega, show g + p - (g + lo) = p - lo by omega]
  dsimp only
  split <;> simp_all [add_assoc]

private def subdivideAuxiliaryBox (s : ℕ) (B : HalfOpenLatticeBox d) (p : Site d) :
    HalfOpenLatticeBox d :=
  ⟨fun i => (auxiliaryInterval s (B.lower i) (B.upper i) (p i)).1,
    fun i => (auxiliaryInterval s (B.lower i) (B.upper i) (p i)).2⟩

/-- The existing continuous regulated partition can be refined to widths
between `s` and `2*s` using the lower corner of each regulated box. -/
theorem exists_continuous_requestAuxiliaryBoxes (d s : ℕ) (hs : 0 < s) :
    ∃ boxes : FreeBinaryShift d → Site d → HalfOpenLatticeBox d,
      (∀ p, Continuous (fun x => boxes x p)) ∧
      (∀ x p, p ∈ (boxes x p).cells) ∧
      (∀ x p q, q ∈ (boxes x p).cells → boxes x q = boxes x p) ∧
      (∀ g x p, boxes (shiftFree g x) (g + p) = (boxes x p).translate g) ∧
      (∀ x p i, (s : ℤ) ≤ (boxes x p).upper i - (boxes x p).lower i ∧
        (boxes x p).upper i - (boxes x p).lower i ≤ (2 * s : ℕ)) := by
  obtain ⟨_, _, boxes, hcontinuous, hcontain, hstable, htranslate, hwidth, _⟩ :=
    exists_regulatedCoarsePartition d 0 s
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  let aux (x : FreeBinaryShift d) (p : Site d) := subdivideAuxiliaryBox s (boxes x p) p
  have hspec (x : FreeBinaryShift d) (p : Site d) (i : Fin d) :=
    auxiliaryInterval_spec hs' (hwidth x p i).1.le (hcontain x p i)
  refine ⟨aux, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    have hc : Continuous (fun B : HalfOpenLatticeBox d => subdivideAuxiliaryBox s B p) :=
      continuous_of_discreteTopology
    exact hc.comp (hcontinuous p)
  · exact fun x p i => ⟨(hspec x p i).1.2.1, (hspec x p i).1.2.2.1⟩
  · intro x p q hq
    have hq' : q ∈ (boxes x p).cells := fun i =>
      ⟨(hspec x p i).1.1.trans (hq i).1, (hq i).2.trans_le (hspec x p i).1.2.2.2⟩
    have h (i : Fin d) := (hspec x p i).2.2 (q i) (hq i).1 (hq i).2
    change subdivideAuxiliaryBox s (boxes x q) q = subdivideAuxiliaryBox s (boxes x p) p
    rw [hstable x p q hq']
    exact HalfOpenLatticeBox.ext (funext fun i => congrArg Prod.fst (h i))
      (funext fun i => congrArg Prod.snd (h i))
  · intro g x p
    change subdivideAuxiliaryBox s (boxes (shiftFree g x) (g + p)) (g + p) = _
    rw [htranslate]
    have h (i : Fin d) :=
      auxiliaryInterval_translate (s : ℤ) (g i) ((boxes x p).lower i) ((boxes x p).upper i) (p i)
    exact HalfOpenLatticeBox.ext (funext fun i => congrArg Prod.fst (h i))
      (funext fun i => congrArg Prod.snd (h i))
  · intro x p i
    exact ⟨(hspec x p i).2.1.1, by exact_mod_cast (hspec x p i).2.1.2.le⟩

/-- Actual continuous equivariant conflict coloring of request lists with
bounded density. Only the density and interaction factor enter the palette
size. The auxiliary partition is constructed on the free shift. -/
theorem exists_continuous_requestConflictColoring {N L C K : ℕ}
    (hN : 0 < N) (hL : C + 1 ≤ L)
    (requests : FreeBinaryShift d → Site d → Finset κ)
    (hreq : ∀ p, IsLocallyConstant (fun x => requests x p))
    (htranslate : ∀ g x p, requests (shiftFree g x) (g + p) = requests x p)
    (hdensity : ∀ x p, (requestChart (requests x) N p).card ≤ K) :
    ∃ color : FreeBinaryShift d → Site d → κ → Site d × ℕ,
      (∀ p k, IsLocallyConstant (fun x => color x p k)) ∧
      (∀ g x p k, color (shiftFree g x) (g + p) k = color x p k) ∧
      (∀ x p k, k ∈ requests x p → color x p k ∈ requestConflictPalette d L K) ∧
      (∀ x p q k l, k ∈ requests x p → l ∈ requests x q →
        CoordinateDistLE (C * N) p q → (p, k) ≠ (q, l) → color x p k ≠ color x q l) := by
  have hLp : 0 < L := by omega
  obtain ⟨boxes, hcont, hcontain, hstable, hboxTranslate, hwidth⟩ :=
    exists_continuous_requestAuxiliaryBoxes d (L * N) (Nat.mul_pos hLp hN)
  let color (x : FreeBinaryShift d) (p : Site d) (k : κ) :=
    requestConflictColor (requests x) N (boxes x p) p k
  refine ⟨color, isLocallyConstant_requestConflictColor hN requests boxes hreq hcont, ?_, ?_, ?_⟩
  · intro g x p k
    change requestConflictColor (requests (shiftFree g x)) N (boxes (shiftFree g x) (g + p))
      (g + p) k = _
    rw [hboxTranslate]
    exact requestConflictColor_translate N g (requests x) (requests (shiftFree g x))
      (htranslate g x) (boxes x p) p k
  · intro x p k hk
    apply requestConflictColor_mem_palette hN (requests x) (boxes x p) p k (hcontain x p) hk
    · intro i
      simpa only [Nat.mul_assoc] using (hwidth x p i).2
    · exact hdensity x
  · intro x p q k l hk hl hnear hne
    exact requestConflictColor_ne_of_near hN hL (requests x) (boxes x)
      (hcontain x) (hstable x) (fun u i => (hwidth x u i).1) hk hl hnear hne

end

end ContinuousRectangleTilings
