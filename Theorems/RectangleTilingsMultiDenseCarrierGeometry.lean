import Theorems.RectangleTilingsMultiDenseTransferChain

/-! The actual waiting obstacles for a finite dense-packet movie. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.MultiDenseTransferChain
open TypedParticle ParticleBoundaryStages ParticleRestGaps SparseDetours SparseDetourStages
open RealizedParticleReplacement MultiDenseContextMovies ParticleParking
open scoped Classical

abbrev WaitingIndex (N : ℕ) := Σ _ : Fin N, Option (Site 2)

def waitingTags {P : Finset (Box 3)} {M : ℕ+} {a N : ℕ} {work : Fin N → HalfOpenLatticeBox 2}
    (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells) (t j : Fin N) : Finset (Option (Site 2)) :=
  if j.val < t.val then (T j).sparse.anchors.image some else {none}

def waitingIndex {P : Finset (Box 3)} {M : ℕ+} {a N : ℕ} {work : Fin N → HalfOpenLatticeBox 2}
    (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells) (t : Fin N) : Finset (WaitingIndex N) :=
  (Finset.univ.erase t).sigma (waitingTags T t)

@[simp] theorem mem_waitingIndex_none {P : Finset (Box 3)} {M : ℕ+} {a N : ℕ}
    {work : Fin N → HalfOpenLatticeBox 2}
    (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells) (t j : Fin N) :
    ⟨j, none⟩ ∈ waitingIndex T t ↔ j ≠ t ∧ ¬j.val < t.val := by
  by_cases hlt : j.val < t.val <;> simp [waitingIndex, waitingTags, hlt]

@[simp] theorem mem_waitingIndex_some {P : Finset (Box 3)} {M : ℕ+} {a N : ℕ}
    {work : Fin N → HalfOpenLatticeBox 2}
    (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells) (t j : Fin N) (u : Site 2) :
    ⟨j, some u⟩ ∈ waitingIndex T t ↔ j ≠ t ∧ j.val < t.val ∧ u ∈ (T j).sparse.anchors := by
  by_cases hlt : j.val < t.val <;> simp [waitingIndex, waitingTags, hlt]

def waitingOrigin {N : ℕ} (origin : Fin N → Site 2) (x : WaitingIndex N) : Site 2 :=
  x.2.elim (origin x.1) id

def waitingSizes {N : ℕ} (sizes : Fin N → Box 2) (x : WaitingIndex N) : Box 2 :=
  x.2.elim (sizes x.1) (fun _ _ => 1)

def waitingOccupied {N : ℕ} (sizes : Fin N → Box 2) (occupied : ∀ j, Finset (Offset (sizes j)))
    (x : WaitingIndex N) : Finset (Offset (waitingSizes sizes x)) := by
  rcases x with ⟨j, tag⟩
  cases tag with
  | none => exact occupied j
  | some _ => exact Finset.univ

theorem unit_macro_box (p : Site 2) (a : ℕ) : macroGridBox p a (fun _ => 1) = square a p := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> simp [macroGridBox, runGeometryBox, square]

theorem unit_kept_cells (p : Site 2) (a : ℕ) (ha : 0 < a) :
    (Finset.univ : Finset (Offset (fun _ : Fin 2 => (1 : ℕ+)))).biUnion
      (fun o => (macroCellBox p a o).finsetCells) = (square a p).finsetCells := by
  have hA := (macroSubset_univ_agrees_macro p a ha (fun _ => 1) 0).1
  have hf : (Boundary.macroSubset p a ha (fun _ => 1) Finset.univ (fun _ => 0)).footprints =
      (Boundary.macro p a ha (fun _ => 1) 0).footprints := by
    unfold Boundary.footprints
    rw [hA]
  rw [Boundary.macroSubset_footprints, Boundary.macro_footprints, unit_macro_box] at hf
  exact hf

/-- Earlier sparse particles are literal singleton occupied macro packets;
later dense arrays remain single whole-carrier obstacles. -/
theorem waiting_footprints {P : Finset (Box 3)} {M : ℕ+} {a N : ℕ}
    {work : Fin N → HalfOpenLatticeBox 2}
    (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells)
    (origin : Fin N → Site 2) (sizes : Fin N → Box 2) (occupied : ∀ j, Finset (Offset (sizes j)))
    (ha : 0 < a)
    (hdense : ∀ j, (T j).dense.footprints = (occupied j).biUnion (fun o => (macroCellBox (origin j) a o).finsetCells))
    (t : Fin N) :
    (Finset.univ.erase t).biUnion (fun j => (stagePacket T t.val j).footprints) =
      (waitingIndex T t).biUnion (fun x => (waitingOccupied sizes occupied x).biUnion
        (fun o => (macroCellBox (waitingOrigin origin x) a o).finsetCells)) := by
  ext u
  constructor
  · intro hu
    obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp hu
    have hjt : j ≠ t := (Finset.mem_erase.mp hj).1
    by_cases hlt : j.val < t.val
    · simp only [stagePacket, if_pos hlt] at hu
      obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp hu
      refine Finset.mem_biUnion.mpr ⟨⟨j, some v⟩, (mem_waitingIndex_some T t j v).mpr ⟨hjt, hlt, hv⟩, ?_⟩
      change u ∈ (Finset.univ : Finset (Offset (fun _ : Fin 2 => (1 : ℕ+)))).biUnion
        (fun o => (macroCellBox v a o).finsetCells)
      rw [unit_kept_cells v a ha]
      exact hu
    · simp only [stagePacket, if_neg hlt, hdense] at hu
      refine Finset.mem_biUnion.mpr ⟨⟨j, none⟩, (mem_waitingIndex_none T t j).mpr ⟨hjt, hlt⟩, ?_⟩
      exact hu
  · intro hu
    obtain ⟨⟨j, tag⟩, hj, hu⟩ := Finset.mem_biUnion.mp hu
    cases tag with
    | none =>
      obtain ⟨hjt, hlt⟩ := (mem_waitingIndex_none T t j).mp hj
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hjt, Finset.mem_univ _⟩, ?_⟩
      simpa only [stagePacket, if_neg hlt, hdense] using hu
    | some v =>
      obtain ⟨hjt, hlt, hv⟩ := (mem_waitingIndex_some T t j v).mp hj
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hjt, Finset.mem_univ _⟩, ?_⟩
      change u ∈ (Finset.univ : Finset (Offset (fun _ : Fin 2 => (1 : ℕ+)))).biUnion
        (fun o => (macroCellBox v a o).finsetCells) at hu
      rw [unit_kept_cells v a ha] at hu
      simpa only [stagePacket, if_pos hlt] using (Finset.mem_biUnion.mpr ⟨v, hv, hu⟩ : u ∈ (T j).sparse.footprints)

theorem waitingIndex_card_le {P : Finset (Box 3)} {M : ℕ+} {a N : ℕ}
    {work : Fin N → HalfOpenLatticeBox 2}
    (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells) (t : Fin N) (B : ℕ)
    (hb : ∀ j, (T j).sparse.anchors.card ≤ B) : (waitingIndex T t).card ≤ N * (B + 1) := by
  rw [waitingIndex, Finset.card_sigma]
  calc
    ∑ j ∈ Finset.univ.erase t, (waitingTags T t j).card ≤ ∑ _j ∈ Finset.univ.erase t, (B + 1) := by
      apply Finset.sum_le_sum
      intro j _
      unfold waitingTags
      split
      · exact Finset.card_image_le.trans ((hb j).trans (Nat.le_succ B))
      · simp
    _ = (Finset.univ.erase t).card * (B + 1) := by simp
    _ ≤ N * (B + 1) := Nat.mul_le_mul_right _ (by simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := t))

theorem separated_subboxes {A B W V : HalfOpenLatticeBox 2} {g : ℤ}
    (h : W.SeparatedBy V g) (hA : A.IsNestedIn W) (hB : B.IsNestedIn V) : A.SeparatedBy B g :=
  ParticleTransportPlan.separated_symm ((ParticleTransportPlan.separated_symm (h.subbox_left hA)).subbox_left hB)

/-- Whole waiting obstacles inherit ambient geometry from their work
rectangles. Separation inside one rectangle is checked separately. -/
theorem stageGeometry_of_owner {N C : ℕ} {ι : Type} (base : HalfOpenLatticeBox 2)
    (work : Fin N → HalfOpenLatticeBox 2) (t : Fin N) (I : Finset ι)
    (box : ι → HalfOpenLatticeBox 2) (owner : ι → Fin N)
    (hm : ∀ j, BoxMargin C base (work j))
    (hw : ∀ j k, (C : ℤ) ≤ (work j).upper k - (work j).lower k)
    (hs : ∀ i j, i ≠ j → (work i).SeparatedBy (work j) (6 * (C : ℤ)))
    (hne : ∀ i ∈ I, owner i ≠ t)
    (hn : ∀ i ∈ I, (box i).IsNestedIn (work (owner i)))
    (hthick : ∀ i ∈ I, ∀ k, (C : ℤ) ≤ (box i).upper k - (box i).lower k)
    (hinside : ∀ i ∈ I, ∀ j ∈ I, owner i = owner j → i ≠ j →
      (box i).SeparatedBy (box j) (6 * (C : ℤ))) : StageGeometry C base I box (work t) := by
  have hworkOrder (j : Fin N) (k : Fin 2) : (work j).lower k ≤ (work j).upper k := by
    have := hw j k
    have := Int.natCast_nonneg C
    omega
  have hnest (tag : Option ι) (ht : tag ∈ holeTags I) :
      (taggedHole (work t) box tag).IsNestedIn base := by
    cases tag with
    | none => exact (hm t).nested (hworkOrder t)
    | some i =>
      have hi : i ∈ I := by simpa [holeTags] using ht
      exact (BoxMargin.of_nested (hn i hi) (hm (owner i))).nested (fun k => (hn i hi k).2.1)
  have hmargin (tag : Option ι) (ht : tag ∈ holeTags I) : BoxMargin C base (taggedHole (work t) box tag) := by
    cases tag with
    | none => exact hm t
    | some i => exact BoxMargin.of_nested (hn i (by simpa [holeTags] using ht)) (hm (owner i))
  refine ⟨?_, hnest, hthick, ?_, ?_, ?_⟩
  · intro k
    have h := hm t k
    have hwidth := hw t k
    have hc := Int.natCast_nonneg C
    omega
  · intro tag ht k
    right
    have h := (hmargin tag ht k).1
    omega
  · intro tag ht k
    right
    have h := (hmargin tag ht k).2
    omega
  · intro tag ht other ho hno
    cases tag with
    | none =>
      cases other with
      | none => exact (hno rfl).elim
      | some j =>
        have hj : j ∈ I := by simpa [holeTags] using ho
        exact separated_subboxes (hs t (owner j) (hne j hj).symm) (fun k => ⟨le_rfl, hworkOrder t k, le_rfl⟩) (hn j hj)
    | some i =>
      have hi : i ∈ I := by simpa [holeTags] using ht
      cases other with
      | none => exact separated_subboxes (hs (owner i) t (hne i hi)) (hn i hi) (fun k => ⟨le_rfl, hworkOrder t k, le_rfl⟩)
      | some j =>
        have hj : j ∈ I := by simpa [holeTags] using ho
        by_cases he : owner i = owner j
        · exact hinside i hi j hj he (fun he' => hno (congrArg some he'))
        · exact separated_subboxes (hs (owner i) (owner j) he) (hn i hi) (hn j hj)

/-- The canonical dense/sparse waiting index has the full geometry
required by the complete positive chain theorem. Dense packets remain
whole obstacles and only parked singleton squares use sparse separation. -/
theorem waiting_stageGeometry {P : Finset (Box 3)} {M : ℕ+} {a N C : ℕ}
    {work : Fin N → HalfOpenLatticeBox 2}
    (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells)
    (base : HalfOpenLatticeBox 2) (origin : Fin N → Site 2) (sizes : Fin N → Box 2)
    (hCa : C ≤ a) (hm : ∀ j, BoxMargin C base (work j))
    (hs : ∀ i j, i ≠ j → (work i).SeparatedBy (work j) (6 * (C : ℤ)))
    (hdense : ∀ j, (macroGridBox (origin j) a (sizes j)).IsNestedIn (work j))
    (hpark : ∀ j u, u ∈ (T j).sparse.anchors → (square a u).IsNestedIn (work j))
    (hparkSep : ∀ j u, u ∈ (T j).sparse.anchors → ∀ v ∈ (T j).sparse.anchors, u ≠ v →
      (square a u).SeparatedBy (square a v) (6 * (C : ℤ))) (t : Fin N) :
    StageGeometry C base (waitingIndex T t)
      (fun x => macroGridBox (waitingOrigin origin x) a (waitingSizes sizes x)) (work t) := by
  have hCa' : (C : ℤ) ≤ a := by exact_mod_cast hCa
  have hwidth (j : Fin N) (k : Fin 2) : (C : ℤ) ≤ (work j).upper k - (work j).lower k := by
    have hn := hdense j k
    have hw := macroGrid_thick (origin j) a (sizes j) k
    omega
  apply stageGeometry_of_owner base work t (waitingIndex T t)
    (fun x => macroGridBox (waitingOrigin origin x) a (waitingSizes sizes x)) Sigma.fst hm hwidth hs
  · intro x hx
    exact (Finset.mem_erase.mp (Finset.mem_sigma.mp hx).1).1
  · rintro ⟨j, tag⟩ hj
    cases tag with
    | none => exact hdense j
    | some u =>
      change (macroGridBox u a (fun _ => 1)).IsNestedIn (work j)
      rw [unit_macro_box]
      exact hpark j u ((mem_waitingIndex_some T t j u).mp hj).2.2
  · rintro ⟨j, tag⟩ _ k
    cases tag with
    | none => exact hCa'.trans (macroGrid_thick (origin j) a (sizes j) k)
    | some u =>
      change (C : ℤ) ≤ (macroGridBox u a (fun _ => 1)).upper k - (macroGridBox u a (fun _ => 1)).lower k
      rw [unit_macro_box]
      change (C : ℤ) ≤ u k + (a : ℤ) - u k
      omega
  · rintro ⟨i, tag⟩ hi ⟨j, tag'⟩ hj he hne
    change i = j at he
    subst j
    cases tag with
    | none =>
      cases tag' with
      | none => exact (hne rfl).elim
      | some v =>
        have hnot := ((mem_waitingIndex_none T t i).mp hi).2
        exact (hnot ((mem_waitingIndex_some T t i v).mp hj).2.1).elim
    | some u =>
      cases tag' with
      | none =>
        have hnot := ((mem_waitingIndex_none T t i).mp hj).2
        exact (hnot ((mem_waitingIndex_some T t i u).mp hi).2.1).elim
      | some v =>
        change (macroGridBox u a (fun _ => 1)).SeparatedBy (macroGridBox v a (fun _ => 1)) (6 * (C : ℤ))
        rw [unit_macro_box, unit_macro_box]
        exact hparkSep i u ((mem_waitingIndex_some T t i u).mp hi).2.2 v
          ((mem_waitingIndex_some T t i v).mp hj).2.2 (fun huv => hne (congrArg (fun w => (⟨i, some w⟩ : WaitingIndex N)) huv))

/-- Complete dispersal from concrete original carriers and parked
layouts. The stagewise obstacle list and its geometry are derived,
with a uniform count bound for the waiting obstacles. -/
theorem exists_multi_disperse_protected_workspaces_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {N : ℕ} (a : ℕ) (ha : 0 < a) (base : HalfOpenLatticeBox 2)
      (work : Fin N → HalfOpenLatticeBox 2)
      (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells)
      (origin : Fin N → Site 2) (sizes : Fin N → Box 2) (occupied : ∀ j, Finset (Offset (sizes j)))
      (S B H₀ D : ℕ), 0 < N → C ≤ a → 6 * C ≤ S →
      (∀ j, BoxMargin C base (work j)) →
      (∀ i j, i ≠ j → (work i).SeparatedBy (work j) (S : ℤ)) →
      (∀ j, (macroGridBox (origin j) a (sizes j)).IsNestedIn (work j)) →
      (∀ j u, u ∈ (T j).sparse.anchors → (square a u).IsNestedIn (work j)) →
      (∀ j u, u ∈ (T j).sparse.anchors → ∀ v ∈ (T j).sparse.anchors, u ≠ v →
        (square a u).SeparatedBy (square a v) (S : ℤ)) →
      (∀ j, (T j).dense.footprints = (occupied j).biUnion (fun o => (macroCellBox (origin j) a o).finsetCells)) →
      (∀ j, (T j).sparse.anchors.card ≤ B) →
      (∀ j u, (u ∈ (T j).dense.anchors → (T j).dense.height u ≤ H₀) ∧
        (u ∈ (T j).sparse.anchors → (T j).sparse.height u ≤ H₀)) →
      (∀ j, H₀ ≤ (T j).duration) → (∀ j, 0 < (T j).duration ∧ (T j).duration ≤ D) →
      (∀ t, (waitingIndex T t).card ≤ N * (B + 1)) ∧
      ∃ input output : Boundary a,
        IsFamilyBoundary Finset.univ (fun j => (T j).dense) input ∧
        IsFamilyBoundary Finset.univ (fun j => (T j).sparse) output ∧
        ∀ start : ℤ, ∃ U : Boundary a,
          PositiveBoundaryStage P base.finsetCells input U ∅ start (∑ j : Fin N, (T j).duration) ∧
          PhaseMatched (M : ℕ) U output ∧
          (M : ℕ) ∣ (∑ j : Fin N, (T j).duration) ∧
          0 < (∑ j : Fin N, (T j).duration) ∧ (∑ j : Fin N, (T j).duration) ≤ N * D := by
  obtain ⟨C, hC, hchain⟩ := exists_multi_disperse_chain_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM N a ha base work T origin sizes occupied S B H₀ D hN hCa hCS hm hs hdense hpark hparkSep hfoot hcard hheight hH₀ hD
  have hCS' : 6 * (C : ℤ) ≤ S := by exact_mod_cast hCS
  have hs' (i j : Fin N) (hne : i ≠ j) : (work i).SeparatedBy (work j) (6 * (C : ℤ)) :=
    (hs i j hne).lower_gap hCS'
  have hp' (j : Fin N) (u : Site 2) (hu : u ∈ (T j).sparse.anchors)
      (v : Site 2) (hv : v ∈ (T j).sparse.anchors) (hne : u ≠ v) :
      (square a u).SeparatedBy (square a v) (6 * (C : ℤ)) := (hparkSep j u hu v hv hne).lower_gap hCS'
  refine ⟨fun t => waitingIndex_card_le T t B hcard, ?_⟩
  apply hchain M hM a ha base work T (waitingIndex T)
    (fun _ => waitingOrigin origin) (fun _ => waitingSizes sizes) (fun _ => waitingOccupied sizes occupied) D hN hCa
  · intro i _ j _ hne
    exact (hs' i j hne).disjoint_finsetCells (by positivity)
  · exact waiting_stageGeometry T base origin sizes hCa hm hs' hdense hpark hp'
  · intro j k
    have hn := hdense j k
    have hw := macroGrid_thick (origin j) a (sizes j) k
    have hc : (C : ℤ) ≤ a := by exact_mod_cast hCa
    omega
  · exact waiting_footprints T origin sizes occupied ha hfoot
  · intro t j _ u hu
    by_cases hj : j.val < t.val
    · simp only [stagePacket, if_pos hj] at hu ⊢
      exact ((hheight j u).2 hu).trans (hH₀ t)
    · simp only [stagePacket, if_neg hj] at hu ⊢
      exact ((hheight j u).1 hu).trans (hH₀ t)
  · exact hD

/-- Reversing the owner order converts the waiting state of a gathering
movie to the same dense-versus-singleton carrier decomposition. -/
theorem gather_waiting_reindex {P : Finset (Box 3)} {M : ℕ+} {a N : ℕ}
    {work : Fin N → HalfOpenLatticeBox 2}
    (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells) (t : Fin N) :
    (Finset.univ.erase t).biUnion (fun j => (stagePacket (fun j => reverseTransfer (T j)) t.val j).footprints) =
      (Finset.univ.erase t.rev).biUnion
        (fun j => (stagePacket (fun j => T j.rev) t.rev.val j).footprints) := by
  ext u
  constructor
  · intro hu
    obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp hu
    have hne : j ≠ t := (Finset.mem_erase.mp hj).1
    have hneVal : j.val ≠ t.val := fun he => hne (Fin.ext he)
    have hlt : j.rev.val < t.rev.val ↔ ¬j.val < t.val := by
      have hjr : j.rev.val = N - (j.val + 1) := rfl
      have htr : t.rev.val = N - (t.val + 1) := rfl
      have := j.isLt; have := t.isLt; omega
    have hd : (T j.rev.rev).dense = (T j).dense := congrArg (fun k : Fin N => (T k).dense) (Fin.rev_rev j)
    have hs : (T j.rev.rev).sparse = (T j).sparse := congrArg (fun k : Fin N => (T k).sparse) (Fin.rev_rev j)
    refine Finset.mem_biUnion.mpr ⟨j.rev, Finset.mem_erase.mpr
      ⟨fun he => hne (by simpa using congrArg Fin.rev he), Finset.mem_univ _⟩, ?_⟩
    by_cases hjt : j.val < t.val
    · have hrev : ¬j.rev.val < t.rev.val := by omega
      simpa only [stagePacket, if_pos hjt, if_neg hrev, reverseTransfer, hd] using hu
    · have hrev : j.rev.val < t.rev.val := hlt.mpr hjt
      simpa only [stagePacket, if_neg hjt, if_pos hrev, reverseTransfer, hs] using hu
  · intro hu
    obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp hu
    have hne : j ≠ t.rev := (Finset.mem_erase.mp hj).1
    have hneVal : j.rev.val ≠ t.val := fun he => hne (by simpa using congrArg Fin.rev (Fin.ext he))
    have hlt : j.val < t.rev.val ↔ ¬j.rev.val < t.val := by
      have hjr : j.rev.val = N - (j.val + 1) := rfl
      have htr : t.rev.val = N - (t.val + 1) := rfl
      have := j.isLt; have := t.isLt; omega
    refine Finset.mem_biUnion.mpr ⟨j.rev, Finset.mem_erase.mpr
      ⟨fun he => hne (by simpa using congrArg Fin.rev he), Finset.mem_univ _⟩, ?_⟩
    by_cases hjt : j.rev.val < t.val
    · have hrev : ¬j.val < t.rev.val := by omega
      simpa only [stagePacket, if_pos hjt, if_neg hrev, reverseTransfer] using hu
    · have hrev : j.val < t.rev.val := hlt.mpr hjt
      simpa only [stagePacket, if_neg hjt, if_pos hrev, reverseTransfer] using hu


theorem exists_multi_gather_protected_workspaces_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {N : ℕ} (a : ℕ) (ha : 0 < a) (base : HalfOpenLatticeBox 2)
      (work : Fin N → HalfOpenLatticeBox 2)
      (T : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells)
      (origin : Fin N → Site 2) (sizes : Fin N → Box 2) (occupied : ∀ j, Finset (Offset (sizes j)))
      (S B H₀ D : ℕ), 0 < N → C ≤ a → 6 * C ≤ S →
      (∀ j, BoxMargin C base (work j)) →
      (∀ i j, i ≠ j → (work i).SeparatedBy (work j) (S : ℤ)) →
      (∀ j, (macroGridBox (origin j) a (sizes j)).IsNestedIn (work j)) →
      (∀ j u, u ∈ (T j).sparse.anchors → (square a u).IsNestedIn (work j)) →
      (∀ j u, u ∈ (T j).sparse.anchors → ∀ v ∈ (T j).sparse.anchors, u ≠ v →
        (square a u).SeparatedBy (square a v) (S : ℤ)) →
      (∀ j, (T j).dense.footprints = (occupied j).biUnion (fun o => (macroCellBox (origin j) a o).finsetCells)) →
      (∀ j, (T j).sparse.anchors.card ≤ B) →
      (∀ j u, (u ∈ (T j).dense.anchors → (T j).dense.height u ≤ H₀) ∧
        (u ∈ (T j).sparse.anchors → (T j).sparse.height u ≤ H₀)) →
      (∀ j, H₀ ≤ (T j).duration) → (∀ j, 0 < (T j).duration ∧ (T j).duration ≤ D) →
      (∀ t : Fin N, (waitingIndex (fun j => T j.rev) t.rev).card ≤ N * (B + 1)) ∧
      ∃ input output : Boundary a,
        IsFamilyBoundary Finset.univ (fun j => (T j).sparse) input ∧
        IsFamilyBoundary Finset.univ (fun j => (T j).dense) output ∧
        ∀ start : ℤ, ∃ U : Boundary a,
          PositiveBoundaryStage P base.finsetCells input U ∅ start (∑ j : Fin N, (T j).duration) ∧
          PhaseMatched (M : ℕ) U output ∧
          (M : ℕ) ∣ (∑ j : Fin N, (T j).duration) ∧
          0 < (∑ j : Fin N, (T j).duration) ∧ (∑ j : Fin N, (T j).duration) ≤ N * D := by
  obtain ⟨C, hC, hchain⟩ := exists_multi_gather_chain_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM N a ha base work T origin sizes occupied S B H₀ D hN hCa hCS hm hs hdense hpark hparkSep hfoot hcard hheight hH₀ hD
  let mirror : ∀ j : Fin N, BoundaryTransfer P M (a := a) (work j.rev).finsetCells := fun j => T j.rev
  let mo := fun j : Fin N => origin j.rev
  let ms := fun j : Fin N => sizes j.rev
  let mi := fun j : Fin N => occupied j.rev
  have hCS' : 6 * (C : ℤ) ≤ S := by exact_mod_cast hCS
  have hs' (i j : Fin N) (hne : i ≠ j) : (work i).SeparatedBy (work j) (6 * (C : ℤ)) :=
    (hs i j hne).lower_gap hCS'
  have hp' (j : Fin N) (u : Site 2) (hu : u ∈ (T j).sparse.anchors)
      (v : Site 2) (hv : v ∈ (T j).sparse.anchors) (hne : u ≠ v) :
      (square a u).SeparatedBy (square a v) (6 * (C : ℤ)) := (hparkSep j u hu v hv hne).lower_gap hCS'
  have hmsep (i j : Fin N) (hne : i ≠ j) :
      (work i.rev).SeparatedBy (work j.rev) (6 * (C : ℤ)) :=
    hs' i.rev j.rev (fun he => hne (by simpa using congrArg Fin.rev he))
  have hgeometry (t : Fin N) : StageGeometry C base (waitingIndex mirror t.rev)
      (fun x => macroGridBox (waitingOrigin mo x) a (waitingSizes ms x)) (work t) := by
    have hg := waiting_stageGeometry mirror base mo ms hCa (fun j => hm j.rev) hmsep
      (fun j => hdense j.rev) (fun j u hu => hpark j.rev u hu) (fun j u hu v hv hne => hp' j.rev u hu v hv hne) t.rev
    simpa only [Fin.rev_rev] using hg
  refine ⟨fun t : Fin N => waitingIndex_card_le mirror t.rev B (fun j => hcard j.rev), ?_⟩
  apply hchain M hM a ha base work T (fun t => waitingIndex mirror t.rev)
    (fun _ => waitingOrigin mo) (fun _ => waitingSizes ms) (fun _ => waitingOccupied ms mi) D hN hCa
  · intro i _ j _ hne
    exact (hs' i j hne).disjoint_finsetCells (by positivity)
  · exact hgeometry
  · intro j k
    have hn := hdense j k
    have hw := macroGrid_thick (origin j) a (sizes j) k
    have hc : (C : ℤ) ≤ a := by exact_mod_cast hCa
    omega
  · intro t
    exact (gather_waiting_reindex T t).trans (waiting_footprints mirror mo ms mi ha (fun j => hfoot j.rev) t.rev)
  · intro t j _ u hu
    by_cases hj : j.val < t.val
    · simp only [stagePacket, if_pos hj, reverseTransfer] at hu ⊢
      exact ((hheight j u).1 hu).trans (hH₀ t)
    · simp only [stagePacket, if_neg hj, reverseTransfer] at hu ⊢
      exact ((hheight j u).2 hu).trans (hH₀ t)
  · exact hD
end ContinuousRectangleTilings.MultiDenseTransferChain
