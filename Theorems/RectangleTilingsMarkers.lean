import Definitions.Def_ContinuousRectangleTilings20261201
import Mathlib.Topology.Clopen
import Mathlib.Topology.Bases
import Mathlib.Data.Countable.Basic
import Mathlib.Tactic

/-!
# Clopen markers for finite sets of lattice shifts

Local finite-coordinate separation gives a countable clopen independent cover.
A greedy construction then gives a clopen independent set whose finite shift
saturation covers the whole free binary shift.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open Set Topology TopologicalSpace

instance markerFreeBinaryShiftSecondCountable (d : ℕ) :
    SecondCountableTopology (FreeBinaryShift d) := by
  unfold FreeBinaryShift
  exact Subtype.secondCountableTopology _

@[simp] theorem marker_shiftFree_zero {d : ℕ} (x : FreeBinaryShift d) :
    shiftFree 0 x = x := by
  apply Subtype.ext
  funext u
  simp [shiftFree, shift]

theorem marker_shiftFree_add {d : ℕ} (g h : Site d) (x : FreeBinaryShift d) :
    shiftFree g (shiftFree h x) = shiftFree (g + h) x := by
  apply Subtype.ext
  funext u
  change x.val ((u - g) - h) = x.val (u - (g + h))
  simp only [sub_sub]

@[simp] theorem marker_shiftFree_neg_cancel {d : ℕ} (g : Site d) (x : FreeBinaryShift d) :
    shiftFree (-g) (shiftFree g x) = x := by
  rw [marker_shiftFree_add]
  simp

theorem continuous_marker_shiftFree {d : ℕ} (g : Site d) :
    Continuous (shiftFree g : FreeBinaryShift d → FreeBinaryShift d) := by
  exact (continuous_pi (fun u => (continuous_apply (u - g)).comp continuous_subtype_val)).subtype_mk
    (fun x => (shiftFree g x).property)

def ShiftIndependent {d : ℕ} (F : Finset (Site d)) (S : Set (FreeBinaryShift d)) : Prop :=
  ∀ g ∈ F, g ≠ 0 → ∀ x ∈ S, shiftFree g x ∉ S

/-- A finite set of nontrivial shifts can be separated by one clopen cylinder
neighborhood of any free configuration. -/
theorem exists_clopen_shift_independent_neighborhood {d : ℕ} (F : Finset (Site d))
    (x : FreeBinaryShift d) :
    ∃ U : Set (FreeBinaryShift d), IsClopen U ∧ x ∈ U ∧ ShiftIndependent F U := by
  classical
  let G := ↥(F.erase 0)
  have hsep (g : G) : ∃ u : Site d, x.val (u - g.val) ≠ x.val u := by
    have hne : shift g.val x.val ≠ x.val := by
      intro heq
      exact (Finset.mem_erase.mp g.property).1 (x.property g.val heq)
    exact Function.ne_iff.mp hne
  choose u hu using hsep
  let C (g : G) : Set (FreeBinaryShift d) :=
    {y | y.val (u g) = x.val (u g) ∧ y.val (u g - g.val) = x.val (u g - g.val)}
  have hC (g : G) : IsClopen (C g) := by
    have heval (v : Site d) : Continuous (fun y : FreeBinaryShift d => y.val v) :=
      (continuous_apply v).comp continuous_subtype_val
    exact ((isClopen_discrete {x.val (u g)}).preimage (heval (u g))).inter
      ((isClopen_discrete {x.val (u g - g.val)}).preimage (heval (u g - g.val)))
  refine ⟨⋂ g : G, C g, isClopen_iInter_of_finite hC, ?_, ?_⟩
  · exact mem_iInter.mpr (fun _ => ⟨rfl, rfl⟩)
  · intro g hg hgne y hy hshift
    let a : G := ⟨g, Finset.mem_erase.mpr ⟨hgne, hg⟩⟩
    have hy' := mem_iInter.mp hy a
    have hshift' := mem_iInter.mp hshift a
    have hleft : y.val (u a - g) = x.val (u a) := hshift'.1
    exact hu a (hy'.2.symm.trans hleft)

/-- Second countability turns the local independent neighborhoods into a
countable clopen cover, allowing empty entries in the enumeration. -/
theorem exists_countable_clopen_independent_cover {d : ℕ} (F : Finset (Site d)) :
    ∃ C : ℕ → Set (FreeBinaryShift d),
      (∀ n, IsClopen (C n)) ∧ (∀ n, ShiftIndependent F (C n)) ∧
      ∀ x : FreeBinaryShift d, ∃ n, x ∈ C n := by
  classical
  choose U hU hx hI using exists_clopen_shift_independent_neighborhood F
  obtain ⟨T, hTcount, hT⟩ := isOpen_iUnion_countable U (fun x => (hU x).isOpen)
  letI : Countable T := hTcount.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat (Option T)
  let C : ℕ → Set (FreeBinaryShift d) := fun n =>
    match e n with
    | none => ∅
    | some t => U t.val
  refine ⟨C, ?_, ?_, ?_⟩
  · intro n
    cases hn : e n with
    | none => simpa only [C, hn] using
        (isClopen_empty : IsClopen (∅ : Set (FreeBinaryShift d)))
    | some t => simpa only [C, hn] using hU t.val
  · intro n
    cases hn : e n with
    | none =>
      have heq : C n = ∅ := by simp only [C, hn]
      rw [heq]
      intro g _ _ x hx
      exact False.elim hx
    | some t => simpa only [C, hn] using hI t.val
  · intro x
    have hxU : x ∈ ⋃ y, U y := mem_iUnion.mpr ⟨x, hx x⟩
    rw [← hT] at hxU
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxU
    obtain ⟨n, hn⟩ := he (some (⟨t, ht⟩ : T))
    exact ⟨n, by simpa only [C, hn] using hxt⟩

/-- Points whose one-step `F` neighborhood meets a set. -/
def markerSaturation {d : ℕ} (F : Finset (Site d)) (S : Set (FreeBinaryShift d)) :
    Set (FreeBinaryShift d) := ⋃ g ∈ F, shiftFree g ⁻¹' S

theorem isClopen_markerSaturation {d : ℕ} (F : Finset (Site d))
    {S : Set (FreeBinaryShift d)} (hS : IsClopen S) : IsClopen (markerSaturation F S) :=
  isClopen_biUnion_finset (fun g _ => hS.preimage (continuous_marker_shiftFree g))

/-- At stage `n`, add the still-unblocked part of the `n`th clopen cover set. -/
def markerStage {d : ℕ} (F : Finset (Site d)) (C : ℕ → Set (FreeBinaryShift d)) :
    ℕ → Set (FreeBinaryShift d)
  | 0 => ∅
  | n + 1 => markerStage F C n ∪ (C n \ markerSaturation F (markerStage F C n))

theorem markerStage_monotone {d : ℕ} (F : Finset (Site d))
    (C : ℕ → Set (FreeBinaryShift d)) : Monotone (markerStage F C) := by
  apply monotone_nat_of_le_succ
  intro n
  exact subset_union_left

theorem isClopen_markerStage {d : ℕ} (F : Finset (Site d))
    (C : ℕ → Set (FreeBinaryShift d)) (hC : ∀ n, IsClopen (C n)) :
    ∀ n, IsClopen (markerStage F C n) := by
  intro n
  induction n with
  | zero => exact isClopen_empty
  | succ n ih => exact ih.union ((hC n).diff (isClopen_markerSaturation F ih))

theorem independent_markerStage {d : ℕ} (F : Finset (Site d))
    (hFsymm : ∀ g ∈ F, -g ∈ F) (C : ℕ → Set (FreeBinaryShift d))
    (hC : ∀ n, ShiftIndependent F (C n)) : ∀ n, ShiftIndependent F (markerStage F C n) := by
  intro n
  induction n with
  | zero =>
    intro g _ _ x hx
    exact False.elim hx
  | succ n ih =>
    intro g hg hgne x hx hy
    change x ∈ markerStage F C n ∪ (C n \ markerSaturation F (markerStage F C n)) at hx
    change shiftFree g x ∈ markerStage F C n ∪
      (C n \ markerSaturation F (markerStage F C n)) at hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact ih g hg hgne x hx hy
    · apply hy.2
      refine mem_iUnion.mpr ⟨-g, mem_iUnion.mpr ⟨hFsymm g hg, ?_⟩⟩
      change shiftFree (-g) (shiftFree g x) ∈ markerStage F C n
      simpa only [marker_shiftFree_neg_cancel] using hx
    · exact hx.2 (mem_iUnion.mpr ⟨g, mem_iUnion.mpr ⟨hg, hy⟩⟩)
    · exact hC n g hg hgne x hx.1 hy.1

def markerSet {d : ℕ} (F : Finset (Site d)) (C : ℕ → Set (FreeBinaryShift d)) :
    Set (FreeBinaryShift d) := ⋃ n, markerStage F C n

theorem isOpen_markerSet {d : ℕ} (F : Finset (Site d))
    (C : ℕ → Set (FreeBinaryShift d)) (hC : ∀ n, IsClopen (C n)) :
    IsOpen (markerSet F C) :=
  isOpen_iUnion (fun n => (isClopen_markerStage F C hC n).isOpen)

theorem independent_markerSet {d : ℕ} (F : Finset (Site d))
    (hFsymm : ∀ g ∈ F, -g ∈ F) (C : ℕ → Set (FreeBinaryShift d))
    (hC : ∀ n, ShiftIndependent F (C n)) : ShiftIndependent F (markerSet F C) := by
  intro g hg hgne x hx hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  obtain ⟨m, hm⟩ := mem_iUnion.mp hy
  exact independent_markerStage F hFsymm C hC (max n m) g hg hgne x
    (markerStage_monotone F C (le_max_left n m) hn)
    (markerStage_monotone F C (le_max_right n m) hm)

theorem markerSet_saturates {d : ℕ} (F : Finset (Site d)) (hFzero : 0 ∈ F)
    (C : ℕ → Set (FreeBinaryShift d)) (hcover : ∀ x, ∃ n, x ∈ C n) :
    ∀ x : FreeBinaryShift d, ∃ g ∈ F, shiftFree g x ∈ markerSet F C := by
  intro x
  obtain ⟨n, hn⟩ := hcover x
  by_cases hx : x ∈ markerSaturation F (markerStage F C n)
  · obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp hx
    exact ⟨g, hg, mem_iUnion.mpr ⟨n, hxg⟩⟩
  · have hnew : x ∈ markerStage F C (n + 1) := Or.inr ⟨hn, hx⟩
    refine ⟨0, hFzero, ?_⟩
    simpa only [marker_shiftFree_zero] using
      (mem_iUnion.mpr ⟨n + 1, hnew⟩ : x ∈ markerSet F C)

/-- Maximality makes the complement of the open independent union open as
well: every nonmarker has a nonzero `F`-neighbor in the marker set. -/
theorem isClopen_markerSet {d : ℕ} (F : Finset (Site d)) (hFzero : 0 ∈ F)
    (hFsymm : ∀ g ∈ F, -g ∈ F) (C : ℕ → Set (FreeBinaryShift d))
    (hCclopen : ∀ n, IsClopen (C n)) (hCind : ∀ n, ShiftIndependent F (C n))
    (hcover : ∀ x, ∃ n, x ∈ C n) : IsClopen (markerSet F C) := by
  classical
  have hopen := isOpen_markerSet F C hCclopen
  have hind := independent_markerSet F hFsymm C hCind
  have hcomp : (markerSet F C)ᶜ = ⋃ g ∈ F.erase 0, shiftFree g ⁻¹' markerSet F C := by
    ext x
    constructor
    · intro hx
      obtain ⟨g, hg, hxg⟩ := markerSet_saturates F hFzero C hcover x
      have hgne : g ≠ 0 := by
        rintro rfl
        exact hx (by simpa only [marker_shiftFree_zero] using hxg)
      exact mem_iUnion₂.mpr ⟨g, Finset.mem_erase.mpr ⟨hgne, hg⟩, hxg⟩
    · intro hx hxM
      obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp hx
      exact hind g (Finset.mem_erase.mp hg).2 (Finset.mem_erase.mp hg).1 x hxM hxg
  have hcompopen : IsOpen (markerSet F C)ᶜ := by
    rw [hcomp]
    exact isOpen_biUnion (fun g _ => hopen.preimage (continuous_marker_shiftFree g))
  exact ⟨isOpen_compl_iff.mp hcompopen, hopen⟩

/-- A clopen marker is independent under the nonzero shifts in a finite
symmetric set, and every configuration is within an `F`-shift of a marker. -/
theorem exists_clopen_marker {d : ℕ} (F : Finset (Site d)) (hFzero : 0 ∈ F)
    (hFsymm : ∀ g ∈ F, -g ∈ F) :
    ∃ M : Set (FreeBinaryShift d), IsClopen M ∧ ShiftIndependent F M ∧
      ∀ x : FreeBinaryShift d, ∃ g ∈ F, shiftFree g x ∈ M := by
  obtain ⟨C, hCclopen, hCind, hcover⟩ := exists_countable_clopen_independent_cover F
  exact ⟨markerSet F C,
    isClopen_markerSet F hFzero hFsymm C hCclopen hCind hcover,
    independent_markerSet F hFsymm C hCind,
    markerSet_saturates F hFzero C hcover⟩

end ContinuousRectangleTilings
