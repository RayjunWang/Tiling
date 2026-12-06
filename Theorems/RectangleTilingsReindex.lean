import Theorems.RectangleTilingsLayer
import Theorems.RectangleTilingsSubdivision
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

set_option autoImplicit false

namespace ContinuousRectangleTilings

variable {m n : ℕ}

/-- Reorder lattice coordinates along an equivalence of coordinate sets. -/
def reindexSite (e : Fin m ≃ Fin n) : Site n ≃+ Site m where
  toFun u := fun i => u (e i)
  invFun u := fun i => u (e.symm i)
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp
  map_add' _ _ := rfl

@[simp] theorem reindexSite_apply (e : Fin m ≃ Fin n) (u : Site n) (i : Fin m) :
    reindexSite e u i = u (e i) := rfl

@[simp] theorem reindexSite_symm_apply (e : Fin m ≃ Fin n) (u : Site m) (i : Fin n) :
    (reindexSite e).symm u i = u (e.symm i) := rfl

def reindexBox (e : Fin m ≃ Fin n) (R : Box n) : Box m :=
  fun i => R (e i)

def reindexBoxEmbedding (e : Fin m ≃ Fin n) : Box n ↪ Box m where
  toFun := reindexBox e
  inj' := by
    intro R S h
    funext i
    simpa only [reindexBox, Equiv.apply_symm_apply] using congrFun h (e.symm i)

def reindexPalette (e : Fin m ≃ Fin n) (P : Finset (Box n)) : Finset (Box m) :=
  P.map (reindexBoxEmbedding e)

def reindexLabel (e : Fin m ≃ Fin n) {P : Finset (Box n)} (l : TileLabel P) :
    TileLabel (reindexPalette e P) where
  tile := ⟨reindexBox e l.tile.val,
    Finset.mem_map.mpr ⟨l.tile.val, l.tile.property, rfl⟩⟩
  offset := fun i => l.offset (e i)

private def unreindexOffset (e : Fin m ≃ Fin n) (R : Box n)
    (v : Offset (reindexBox e R)) : Offset R :=
  fun i => ⟨(v (e.symm i)).val, by
    simpa only [reindexBox, Equiv.apply_symm_apply] using (v (e.symm i)).isLt⟩

private theorem reindexLabel_unreindexOffset (e : Fin m ≃ Fin n)
    {P : Finset (Box n)} (l : TileLabel P)
    (v : Offset (reindexLabel e l).tile.val) :
    reindexLabel e (⟨l.tile, unreindexOffset e l.tile.val v⟩ : TileLabel P) =
      ⟨(reindexLabel e l).tile, v⟩ := by
  have hv : (fun i => unreindexOffset e l.tile.val v (e i)) = v := by
    funext i
    apply Fin.ext
    exact congrArg (fun j : Fin m => (v j).val) (e.symm_apply_apply i)
  change TileLabel.mk (reindexLabel e l).tile _ = _
  rw [hv]

private theorem unreindexSite_offset (e : Fin m ≃ Fin n) {P : Finset (Box n)}
    (l : TileLabel P) (u : Site m) (v : Offset (reindexLabel e l).tile.val) :
    (reindexSite e).symm
        (u - offsetVector (reindexLabel e l).offset + offsetVector v) =
      (reindexSite e).symm u - offsetVector l.offset +
        offsetVector (unreindexOffset e l.tile.val v) := by
  funext i
  have h : (l.offset (e (e.symm i))).val = (l.offset i).val :=
    congrArg (fun j : Fin n => (l.offset j).val) (e.apply_symm_apply i)
  simp only [reindexSite_symm_apply, Pi.add_apply, Pi.sub_apply, offsetVector,
    reindexLabel, unreindexOffset, h]

/-- Pull a free binary configuration back along the site-coordinate isomorphism. -/
def reindexFree (e : Fin m ≃ Fin n) (x : FreeBinaryShift m) : FreeBinaryShift n := by
  refine ⟨fun u => x.val (reindexSite e u), ?_⟩
  intro g hg
  apply (reindexSite e).injective
  change reindexSite e g = 0
  apply x.property
  funext u
  have h := congrFun hg ((reindexSite e).symm u)
  change x.val (reindexSite e ((reindexSite e).symm u - g)) =
    x.val (reindexSite e ((reindexSite e).symm u)) at h
  simpa only [map_sub, AddEquiv.apply_symm_apply] using h

theorem continuous_reindexFree (e : Fin m ≃ Fin n) : Continuous (reindexFree e) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro u
  exact (continuous_apply (reindexSite e u)).comp
    (continuous_subtype_val : Continuous (Subtype.val : FreeBinaryShift m → Site m → Bool))

theorem reindexFree_equivariant (e : Fin m ≃ Fin n)
    (g : Site m) (x : FreeBinaryShift m) :
    reindexFree e (shiftFree g x) =
      shiftFree ((reindexSite e).symm g) (reindexFree e x) := by
  apply Subtype.ext
  funext u
  change x.val (reindexSite e u - g) =
    x.val (reindexSite e (u - (reindexSite e).symm g))
  rw [map_sub, AddEquiv.apply_symm_apply]

/-- Reorder the sites, types, and offset coordinates of a tiling together. -/
def reindexTiling (e : Fin m ≃ Fin n) {P : Finset (Box n)} (x : TilingSpace P) :
    TilingSpace (reindexPalette e P) := by
  refine ⟨fun u => reindexLabel e (x.val ((reindexSite e).symm u)), ?_⟩
  intro u v
  let l := x.val ((reindexSite e).symm u)
  change reindexLabel e (x.val ((reindexSite e).symm
    (u - offsetVector (reindexLabel e l).offset + offsetVector v))) =
      ⟨(reindexLabel e l).tile, v⟩
  rw [unreindexSite_offset]
  have h := x.property ((reindexSite e).symm u) (unreindexOffset e l.tile.val v)
  change x.val ((reindexSite e).symm u - offsetVector l.offset +
    offsetVector (unreindexOffset e l.tile.val v)) = ⟨l.tile, _⟩ at h
  rw [h]
  exact reindexLabel_unreindexOffset e l v

theorem continuous_reindexTiling (e : Fin m ≃ Fin n) {P : Finset (Box n)} :
    Continuous (reindexTiling e (P := P)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro u
  have hlabel : Continuous (reindexLabel e (P := P)) := continuous_of_discreteTopology
  have hval : Continuous (Subtype.val : TilingSpace P → Site n → TileLabel P) :=
    continuous_subtype_val
  exact hlabel.comp ((continuous_apply ((reindexSite e).symm u)).comp hval)

theorem reindexTiling_equivariant (e : Fin m ≃ Fin n) {P : Finset (Box n)}
    (g : Site n) (x : TilingSpace P) :
    reindexTiling e (shiftTiling g x) =
      shiftTiling (reindexSite e g) (reindexTiling e x) := by
  apply Subtype.ext
  funext u
  change reindexLabel e (x.val ((reindexSite e).symm u - g)) =
    reindexLabel e (x.val ((reindexSite e).symm (u - reindexSite e g)))
  rw [map_sub, AddEquiv.symm_apply_apply]

/-- Continuous tileability is invariant under any permutation of coordinates. -/
theorem hasContinuousTiling_reindex (e : Fin m ≃ Fin n) {P : Finset (Box n)}
    (h : HasContinuousTiling P) : HasContinuousTiling (reindexPalette e P) := by
  obtain ⟨f, hf, hequiv⟩ := h
  refine ⟨fun x => reindexTiling e (f (reindexFree e x)),
    (continuous_reindexTiling e).comp (hf.comp (continuous_reindexFree e)), ?_⟩
  intro g x
  change reindexTiling e (f (reindexFree e (shiftFree g x))) =
    shiftTiling g (reindexTiling e (f (reindexFree e x)))
  rw [reindexFree_equivariant, hequiv, reindexTiling_equivariant,
    AddEquiv.apply_symm_apply]

@[simp] theorem reindex_axisBar (e : Fin m ≃ Fin n) (i : Fin n) (p : ℕ+) :
    reindexBox e (axisBar i p) = axisBar (e.symm i) p := by
  funext j
  simp only [reindexBox, axisBar, Equiv.apply_eq_iff_eq_symm_apply]

@[simp] theorem padBox_axisBar {r k : ℕ} (i : Fin r) (p : ℕ+) :
    padBox (k := k) (axisBar i p) = axisBar (i.castAdd k) p := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · simp [padBox, axisBar]
  · have h : a.natAdd r ≠ i.castAdd k := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    simp [padBox, axisBar, h]

/-- Any two distinct coordinate directions can be moved to the first two axes. -/
theorem exists_two_axis_reindex {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    ∃ e : Fin (2 + (d - 2)) ≃ Fin d,
      e ((0 : Fin 2).castAdd (d - 2)) = i ∧
      e ((1 : Fin 2).castAdd (d - 2)) = j := by
  classical
  have hd : 2 ≤ d := by
    by_contra h
    have hi : i.val = 0 := by omega
    have hj : j.val = 0 := by omega
    exact hij (Fin.ext (hi.trans hj.symm))
  let f : Fin 2 → Fin d := fun a => ⟨a.val, lt_of_lt_of_le a.isLt hd⟩
  let g : Fin 2 → Fin d := ![i, j]
  have hf : Function.Injective f := by
    intro a b h
    exact Fin.ext (congrArg (fun z : Fin d => z.val) h)
  have hg : Function.Injective g := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [g]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  have hdim : 2 + (d - 2) = d := by omega
  let e : Fin (2 + (d - 2)) ≃ Fin d := (finCongr hdim).trans σ
  refine ⟨e, ?_, ?_⟩
  · change σ ((finCongr hdim) ((0 : Fin 2).castAdd (d - 2))) = i
    have hc : (finCongr hdim) ((0 : Fin 2).castAdd (d - 2)) = f 0 := by
      apply Fin.ext
      rfl
    rw [hc]
    exact hσ 0
  · change σ ((finCongr hdim) ((1 : Fin 2).castAdd (d - 2))) = j
    have hc : (finCongr hdim) ((1 : Fin 2).castAdd (d - 2)) = f 1 := by
      apply Fin.ext
      rfl
    rw [hc]
    exact hσ 1

/-- Reindexing and restriction to the zero layer turn a continuous tiling by
two arbitrary orthogonal bars into one by the two standard planar bars. -/
theorem hasContinuousPlanarBars_of_orthogonalBars {d : ℕ} (i j : Fin d) (hij : i ≠ j)
    (p q : ℕ+)
    (h : HasContinuousTiling ({axisBar i p, axisBar j q} : Finset (Box d))) :
    HasContinuousTiling ({axisBar (0 : Fin 2) p, axisBar (1 : Fin 2) q} : Finset (Box 2)) := by
  classical
  obtain ⟨e, he0, he1⟩ := exists_two_axis_reindex i j hij
  have hi : e.symm i = (0 : Fin 2).castAdd (d - 2) := by
    simpa only [Equiv.symm_apply_apply] using (congrArg e.symm he0).symm
  have hj : e.symm j = (1 : Fin 2).castAdd (d - 2) := by
    simpa only [Equiv.symm_apply_apply] using (congrArg e.symm he1).symm
  have hP :
      reindexPalette e ({axisBar i p, axisBar j q} : Finset (Box d)) =
        padPalette ({axisBar (0 : Fin 2) p, axisBar (1 : Fin 2) q} : Finset (Box 2)) (d - 2) := by
    simp [reindexPalette, padPalette, reindexBoxEmbedding, padBoxEmbedding, hi, hj]
  have h' := hasContinuousTiling_reindex e h
  rw [hP] at h'
  exact hasContinuousTiling_of_padPalette (by decide : 0 < 2) h'

end ContinuousRectangleTilings
