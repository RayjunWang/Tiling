import Theorems.RectangleTilingsChargeStretching
import Theorems.RectangleTilingsDirectionalGeometry

/-!
# Exact fat reconstruction on a centered coordinate mesh

Each compressed unit expands by a fixed positive baseline. Put the two
remaining multiples of the period in the units adjacent to the cut.
The exterior collars then expand at the baseline rate.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

private def centeredMesh (a leftExtra rightExtra t : ℤ) : ℤ :=
  a * t + (if 0 < t then rightExtra else 0) - (if t < 0 then leftExtra else 0)

private theorem centeredMesh_increment (a leftExtra rightExtra t : ℤ) :
    centeredMesh a leftExtra rightExtra (t + 1) - centeredMesh a leftExtra rightExtra t =
      if t = -1 then a + leftExtra else if t = 0 then a + rightExtra else a := by
  by_cases hleft : t < -1
  · have h₁ : t < 0 := by omega
    have h₂ : t + 1 < 0 := by omega
    have h₃ : ¬ 0 < t := by omega
    have h₄ : ¬ 0 < t + 1 := by omega
    have h₅ : t ≠ -1 := by omega
    have h₆ : t ≠ 0 := by omega
    simp only [centeredMesh, h₁, h₂, h₃, h₄, h₅, h₆, if_true, if_false]
    ring
  by_cases he : t = -1
  · subst t
    norm_num [centeredMesh, add_comm]
  by_cases hz : t = 0
  · subst t
    norm_num [centeredMesh]
  · have h₁ : 0 < t := by omega
    have h₂ : 0 < t + 1 := by omega
    have h₃ : ¬ t < 0 := by omega
    have h₄ : ¬ t + 1 < 0 := by omega
    simp only [centeredMesh, he, hz, h₁, h₂, h₃, h₄, if_true, if_false]
    ring

/-- Expand the two depths of an interval about the cut zero exactly.
For a zero compressed depth the corresponding target depth is also zero. -/
theorem exists_exact_centered_mesh (M : ℕ) (a l r L R : ℤ)
    (ha : 0 < a) (hmod : Int.ModEq (M : ℤ) a 1)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hlL : a * l ≤ L) (hrR : a * r ≤ R)
    (hlres : Int.ModEq (M : ℤ) l L) (hrres : Int.ModEq (M : ℤ) r R)
    (hlzero : l = 0 → L = 0) (hrzero : r = 0 → R = 0) :
    ∃ φ : ℤ → ℤ, AdmissibleChargeMesh M φ ∧ StrictMono φ ∧
      (∀ t, a ≤ φ (t + 1) - φ t) ∧
      φ 0 = 0 ∧ φ (-l) = -L ∧ φ r = R ∧
      (∀ t ≤ -l, φ (-l) - φ t = a * (-l - t)) ∧
      (∀ t ≥ r, φ t - φ r = a * (t - r)) := by
  let eL := L - a * l
  let eR := R - a * r
  let φ := centeredMesh a eL eR
  have hLnon : 0 ≤ eL := sub_nonneg.mpr hlL
  have hRnon : 0 ≤ eR := sub_nonneg.mpr hrR
  have hLdiv : (M : ℤ) ∣ eL := by
    have h : Int.ModEq (M : ℤ) (a * l) l := by
      simpa only [one_mul] using hmod.mul (Int.ModEq.refl l)
    exact (h.trans hlres).dvd
  have hRdiv : (M : ℤ) ∣ eR := by
    have h : Int.ModEq (M : ℤ) (a * r) r := by
      simpa only [one_mul] using hmod.mul (Int.ModEq.refl r)
    exact (h.trans hrres).dvd
  have h0L : l = 0 → eL = 0 := by
    intro h
    simp [eL, h, hlzero h]
  have h0R : r = 0 → eR = 0 := by
    intro h
    simp [eR, h, hrzero h]
  have hwidth (t : ℤ) : a ≤ φ (t + 1) - φ t := by
    rw [centeredMesh_increment]
    split_ifs <;> omega
  have hadmissible : AdmissibleChargeMesh M φ := by
    intro t
    rw [centeredMesh_increment]
    split_ifs
    · simpa only [add_zero] using hmod.add (Int.modEq_zero_iff_dvd.mpr hLdiv)
    · simpa only [add_zero] using hmod.add (Int.modEq_zero_iff_dvd.mpr hRdiv)
    · exact hmod
  have hmono : StrictMono φ := strictMono_int_of_lt_succ fun t =>
    sub_pos.mp (ha.trans_le (hwidth t))
  have hφzero : φ 0 = 0 := by simp [φ, centeredMesh]
  have hleft (t : ℤ) (ht : t ≤ -l) : φ t = a * t - eL := by
    have hnp : ¬ 0 < t := by omega
    by_cases hn : t < 0
    · simp [φ, centeredMesh, hnp, hn]
    · have h : l = 0 := by omega
      simp [φ, centeredMesh, hnp, hn, h0L h]
  have hright (t : ℤ) (ht : r ≤ t) : φ t = a * t + eR := by
    have hnn : ¬ t < 0 := by omega
    by_cases hp : 0 < t
    · simp [φ, centeredMesh, hnn, hp]
    · have h : r = 0 := by omega
      simp [φ, centeredMesh, hnn, hp, h0R h]
  refine ⟨φ, hadmissible, hmono, hwidth, hφzero, ?_, ?_, ?_, ?_⟩
  · rw [hleft _ le_rfl]
    dsimp [eL]
    ring
  · rw [hright _ le_rfl]
    dsimp [eR]
    ring
  · intro t ht
    rw [hleft _ le_rfl, hleft _ ht]
    ring
  · intro t ht
    rw [hright _ ht, hright _ le_rfl]
    ring

private theorem residue_representative (M : ℕ) (hM : 0 < M) (g h : ℤ) :
    ∃ k, g ≤ k ∧ k < g + (M : ℤ) ∧ Int.ModEq (M : ℤ) k h := by
  have hMi : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  refine ⟨g + (h - g) % (M : ℤ), ?_, ?_, ?_⟩
  · exact le_add_of_nonneg_right (Int.emod_nonneg _ hMi.ne')
  · have he := Int.emod_lt_of_pos (h - g) hMi
    omega
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨(h - g) / (M : ℤ), ?_⟩
    have he := Int.emod_add_mul_ediv (h - g) (M : ℤ)
    omega

/-- Both positive depths reduce to a finite interval of residue
representatives. The resulting mesh recovers the original depths exactly,
has every unit width at least the baseline, and preserves the phase. -/
theorem exists_bounded_representative_mesh (M : ℕ) (hM : 0 < M)
    (a g L R : ℤ) (ha : 0 < a) (hg : 0 < g)
    (hmod : Int.ModEq (M : ℤ) a 1)
    (hL : a * (g + (M : ℤ)) ≤ L) (hR : a * (g + (M : ℤ)) ≤ R) :
    ∃ l r, g ≤ l ∧ l < g + (M : ℤ) ∧ g ≤ r ∧ r < g + (M : ℤ) ∧
      Int.ModEq (M : ℤ) l L ∧ Int.ModEq (M : ℤ) r R ∧
      ∃ φ : ℤ → ℤ, AdmissibleChargeMesh M φ ∧ StrictMono φ ∧
        (∀ t, a ≤ φ (t + 1) - φ t) ∧ φ 0 = 0 ∧ φ (-l) = -L ∧ φ r = R ∧
        (∀ t ≤ -l, φ (-l) - φ t = a * (-l - t)) ∧
        (∀ t ≥ r, φ t - φ r = a * (t - r)) := by
  obtain ⟨l, hlg, hlM, hls⟩ := residue_representative M hM g L
  obtain ⟨r, hrg, hrM, hrs⟩ := residue_representative M hM g R
  refine ⟨l, r, hlg, hlM, hrg, hrM, hls, hrs, ?_⟩
  exact exists_exact_centered_mesh M a l r L R ha hmod (hg.le.trans hlg) (hg.le.trans hrg)
    ((mul_le_mul_of_nonneg_left hlM.le ha.le).trans hL)
    ((mul_le_mul_of_nonneg_left hrM.le ha.le).trans hR) hls hrs (by omega) (by omega)

private theorem exists_mesh_interval (f : ℤ → ℤ) (hf : StrictMono f)
    (a b v : ℤ) (hlo : f a ≤ v) (hhi : v < f b) :
    ∃ u, a ≤ u ∧ u < b ∧ f u ≤ v ∧ v < f (u + 1) := by
  have hab : a < b := hf.lt_iff_lt.mp (hlo.trans_lt hhi)
  let eligible := (Finset.Ico a b).filter (fun u => f u ≤ v)
  have hnonempty : eligible.Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hab⟩, hlo⟩⟩
  let u := eligible.max' hnonempty
  obtain ⟨hu, huv⟩ := Finset.mem_filter.mp (Finset.max'_mem eligible hnonempty)
  obtain ⟨hua, hub⟩ := Finset.mem_Ico.mp hu
  refine ⟨u, hua, hub, huv, ?_⟩
  by_contra! h
  by_cases hs : u + 1 < b
  · have hmem : u + 1 ∈ eligible :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hs⟩, h⟩
    have hmax : u + 1 ≤ u := eligible.le_max' _ hmem
    omega
  · have he : u + 1 = b := by omega
    rw [he] at h
    exact (not_le_of_gt hhi) h

private theorem exists_mesh_cell {d : ℕ} (φ : Fin d → ℤ → ℤ)
    (hmono : ∀ i, StrictMono (φ i)) (B : HalfOpenLatticeBox d)
    {v : Site d} (hv : v ∈ (stretchedLatticeBox φ B).finsetCells) :
    ∃ u : Site d, ∀ i, φ i (u i) ≤ v i ∧ v i < φ i (u i + 1) := by
  classical
  have h (i : Fin d) := (HalfOpenLatticeBox.mem_finsetCells_iff _ v).mp hv i
  choose u hu using fun i => exists_mesh_interval (φ i) (hmono i) (B.lower i) (B.upper i)
    (v i) (h i).1 (h i).2
  exact ⟨u, fun i => (hu i).2.2⟩

private theorem mem_stretched_iff_mem_mesh_cell {d : ℕ} (φ : Fin d → ℤ → ℤ)
    (hmono : ∀ i, StrictMono (φ i)) (B : HalfOpenLatticeBox d)
    (u v : Site d) (hu : ∀ i, φ i (u i) ≤ v i ∧ v i < φ i (u i + 1)) :
    v ∈ (stretchedLatticeBox φ B).finsetCells ↔ u ∈ B.finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro hv i
    have hi := hv i
    change φ i (B.lower i) ≤ v i ∧ v i < φ i (B.upper i) at hi
    constructor
    · by_contra! h
      have he := (hmono i).monotone (show u i + 1 ≤ B.lower i by omega)
      exact (not_lt_of_ge hi.1) ((hu i).2.trans_le he)
    · exact (hmono i).lt_iff_lt.mp ((hu i).1.trans_lt hi.2)
  · intro hx i
    change φ i (B.lower i) ≤ v i ∧ v i < φ i (B.upper i)
    exact ⟨((hmono i).monotone (hx i).1).trans (hu i).1,
      (hu i).2.trans_le ((hmono i).monotone (show u i + 1 ≤ B.upper i from (hx i).2))⟩

/-- The stretched unit cells partition the stretch of a literal box,
including when the coordinate mesh has variable intervals. -/
theorem stretchedLatticeBox_gridPartition {d : ℕ} (φ : Fin d → ℤ → ℤ)
    (hmono : ∀ i, StrictMono (φ i)) (B : HalfOpenLatticeBox d) :
    B.finsetCells.biUnion
      (fun u => (stretchedLatticeBox φ (⟨u, fun i => u i + 1⟩ : HalfOpenLatticeBox d)).finsetCells) =
        (stretchedLatticeBox φ B).finsetCells := by
  ext v
  constructor
  · intro hv
    obtain ⟨u, hu, hm⟩ := Finset.mem_biUnion.mp hv
    have hm' := (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hm
    exact (mem_stretched_iff_mem_mesh_cell φ hmono B u v hm').mpr hu
  · intro hv
    obtain ⟨u, hu⟩ := exists_mesh_cell φ hmono B hv
    exact Finset.mem_biUnion.mpr ⟨u, (mem_stretched_iff_mem_mesh_cell φ hmono B u v hu).mp hv,
      (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mpr hu⟩

private theorem tileBounds_finsetCells {d : ℕ} {P : Finset (Box d)} (A : AnchoredBox P) :
    A.latticeBounds.finsetCells = A.finsetCells := by
  ext u
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, AnchoredBox.mem_finsetCells_iff,
    A.latticeBounds_cells]

/-- A finite shell tiling stretches into a disjoint partition with one
expanded carrier for each original tile. -/
theorem stretchedShell_carrier_partition {d : ℕ} {P : Finset (Box d)}
    (φ : Fin d → ℤ → ℤ) (hmono : ∀ i, StrictMono (φ i)) (W C : HalfOpenLatticeBox d)
    (T : Finset (AnchoredBox P))
    (hdisj : (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells)
    (hcover : T.biUnion AnchoredBox.finsetCells = W.finsetCells \ C.finsetCells) :
    let carrier := fun A => stretchedLatticeBox φ A.latticeBounds
    (T : Set (AnchoredBox P)).PairwiseDisjoint (fun A => (carrier A).finsetCells) ∧
      T.biUnion (fun A => (carrier A).finsetCells) =
        (stretchedLatticeBox φ W).finsetCells \ (stretchedLatticeBox φ C).finsetCells := by
  classical
  let cells := fun A : AnchoredBox P => (stretchedLatticeBox φ A.latticeBounds).finsetCells
  have hmem {u v : Site d} (hu : ∀ i, φ i (u i) ≤ v i ∧ v i < φ i (u i + 1))
      (A : AnchoredBox P) : v ∈ cells A ↔ u ∈ A.finsetCells := by
    change v ∈ (stretchedLatticeBox φ A.latticeBounds).finsetCells ↔ _
    rw [mem_stretched_iff_mem_mesh_cell φ hmono _ u v hu, tileBounds_finsetCells]
  change (T : Set (AnchoredBox P)).PairwiseDisjoint cells ∧ T.biUnion cells = _
  constructor
  · intro A hA B hB hne
    apply Finset.disjoint_left.mpr
    intro v hvA hvB
    obtain ⟨u, hu⟩ := exists_mesh_cell φ hmono A.latticeBounds hvA
    exact Finset.disjoint_left.mp (hdisj hA hB hne) ((hmem hu A).mp hvA) ((hmem hu B).mp hvB)
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨A, hA, hvA⟩
      obtain ⟨u, hu⟩ := exists_mesh_cell φ hmono A.latticeBounds hvA
      have h := Finset.mem_biUnion.mpr ⟨A, hA, (hmem hu A).mp hvA⟩
      rw [hcover, Finset.mem_sdiff] at h
      exact ⟨(mem_stretched_iff_mem_mesh_cell φ hmono W u v hu).mpr h.1,
        fun hC => h.2 ((mem_stretched_iff_mem_mesh_cell φ hmono C u v hu).mp hC)⟩
    · rintro ⟨hvW, hvC⟩
      obtain ⟨u, hu⟩ := exists_mesh_cell φ hmono W hvW
      have h : u ∈ W.finsetCells \ C.finsetCells :=
        Finset.mem_sdiff.mpr ⟨(mem_stretched_iff_mem_mesh_cell φ hmono W u v hu).mp hvW,
          fun hC => hvC ((mem_stretched_iff_mem_mesh_cell φ hmono C u v hu).mpr hC)⟩
      rw [← hcover] at h
      obtain ⟨A, hA, huA⟩ := Finset.mem_biUnion.mp h
      exact ⟨A, hA, (hmem hu A).mpr huA⟩

/-- Stretched annuli retain an actual positive tiling on the original
palette, using the expanded carrier partition before refining each carrier. -/
theorem finiteRegionTiling_stretchedShell {d : ℕ} {P : Finset (Box d)}
    (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (φ : Fin d → ℤ → ℤ) (hφ : ∀ i, AdmissibleChargeMesh M (φ i))
    (hmono : ∀ i, StrictMono (φ i)) (W C : HalfOpenLatticeBox d)
    (hT : FiniteRegionTiling P (W.finsetCells \ C.finsetCells)) :
    FiniteRegionTiling P
      ((stretchedLatticeBox φ W).finsetCells \ (stretchedLatticeBox φ C).finsetCells) := by
  obtain ⟨T, hdisj, hcover⟩ := hT
  obtain ⟨hdisj', hcover'⟩ := stretchedShell_carrier_partition φ hmono W C T hdisj hcover
  rw [← hcover']
  apply FiniteRegionTiling.biUnion T _ hdisj'
  intro A _
  have hordered (i : Fin d) : A.latticeBounds.lower i ≤ A.latticeBounds.upper i := by
    change A.anchor i ≤ A.anchor i + (A.tile.val i : ℤ)
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hdvd (i : Fin d) : (A.tile.val i : ℤ) ∣ A.latticeBounds.upper i - A.latticeBounds.lower i := by
    change (A.tile.val i : ℤ) ∣ A.anchor i + (A.tile.val i : ℤ) - A.anchor i
    simp
  obtain ⟨tiles, _, hd, hc⟩ := exists_stretchedGridTiling A.tile M (hM _ A.tile.property) φ hφ
    (fun i => (hmono i).monotone) A.latticeBounds hordered hdvd
  exact ⟨tiles, hd, hc⟩

end ContinuousRectangleTilings

