import Theorems.RectangleTilingsPositiveCohortBand

/-! Exact finite grouping of physical endpoint slots in a periodic band. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open scoped BigOperators

variable {ι : Type}

def height (level : ι → ℤ) (len : ι → ℕ) (t : ι × Bool) : ℤ :=
  if t.2 then level t.1 + (len t.1 : ℤ) else level t.1

def tags (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ) : Finset (ι × Bool) := by
  classical
  exact (S.product Finset.univ).filter fun t => 0 < len t.1 ∧ start < height level len t ∧ height level len t < top

theorem mem_tags {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ} {t : ι × Bool} :
    t ∈ tags S level len start top ↔ t.1 ∈ S ∧ 0 < len t.1 ∧
      start < height level len t ∧ height level len t < top := by
  classical
  simp [tags]

theorem card_tags_le (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ) :
    (tags S level len start top).card ≤ 2 * S.card := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp [mul_comm])

variable (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)

abbrev Slot := ↥(tags S level len start top)

def cuts : Finset ℤ := (tags S level len start top).image (height level len)

abbrev Cut := ↥(cuts S level len start top)

def groups (z : Cut S level len start top) : Finset (Slot S level len start top) :=
  Finset.univ.filter fun t => height level len t.val = z.val

theorem mem_groups {z : Cut S level len start top} {t : Slot S level len start top} :
    t ∈ groups S level len start top z ↔ height level len t.val = z.val := by
  simp [groups]

def port (t : Slot S level len start top) : ι := t.val.1

def axis (t : Slot S level len start top) : Fin 3 := if t.val.2 then 0 else 1

theorem axis_ne_vertical (t : Slot S level len start top) : axis S level len start top t ≠ 2 := by
  unfold axis
  split <;> decide

theorem groups_pairwiseDisjoint : Pairwise fun z z' : Cut S level len start top =>
    Disjoint (groups S level len start top z) (groups S level len start top z') := by
  intro z z' h
  apply Finset.disjoint_left.mpr
  intro t ht ht'
  exact h (Subtype.ext (((mem_groups S level len start top).mp ht).symm.trans
    ((mem_groups S level len start top).mp ht')))

theorem group_nonempty (z : Cut S level len start top) : (groups S level len start top z).Nonempty := by
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp z.property
  exact ⟨⟨t, ht⟩, (mem_groups S level len start top).mpr he⟩

def groupExtra (z : Cut S level len start top) : ℕ := (groups S level len start top z).card - 1

theorem group_card (z : Cut S level len start top) :
    (groups S level len start top z).card = groupExtra S level len start top z + 1 := by
  have h := Finset.card_pos.mpr (group_nonempty S level len start top z)
  unfold groupExtra
  omega

theorem cut_inside (z : Cut S level len start top) : start < z.val ∧ z.val < top := by
  obtain ⟨t, ht, h⟩ := Finset.mem_image.mp z.property
  have hu := mem_tags.mp ht
  exact h ▸ hu.2.2

theorem axis_ne_of_same_port (t u : Slot S level len start top) (h : t ≠ u)
    (he : port S level len start top t = port S level len start top u) :
    axis S level len start top t ≠ axis S level len start top u := by
  intro ha
  apply h
  apply Subtype.ext
  apply Prod.ext he
  unfold axis at ha
  cases ht : t.val.2 <;> cases hu : u.val.2 <;> simp_all

theorem group_port_injOn (z : Cut S level len start top) :
    (groups S level len start top z : Set (Slot S level len start top)).InjOn (port S level len start top) := by
  intro t ht u hu he
  have ht' := (mem_groups S level len start top).mp ht
  have hu' := (mem_groups S level len start top).mp hu
  have hval := (mem_tags.mp t.property).2.1
  apply Subtype.ext
  apply Prod.ext he
  change t.val.1 = u.val.1 at he
  cases ht'' : t.val.2 <;> cases hu'' : u.val.2 <;> simp_all [height]

/-- The groups retain precisely the positive-length physical endpoints
at their literal height, with no additional members. -/
def physicalSlotsEquiv (z : Cut S level len start top) :
    PhysicalEndpointCohort.Slot S level len z.val ≃ ↥(groups S level len start top z) := by
  classical
  have hIn := cut_inside S level len start top z
  let mk (t : PhysicalEndpointCohort.Slot S level len z.val) : ι × Bool :=
    (PhysicalEndpointCohort.port t, match t with | .inl _ => true | .inr _ => false)
  have hMem (t : PhysicalEndpointCohort.Slot S level len z.val) :
      (mk t).1 ∈ S ∧ 0 < len (mk t).1 ∧ height level len (mk t) = z.val := by
    cases t with
    | inl t =>
      have h := Finset.mem_filter.mp t.property
      exact ⟨h.1, h.2.2, by simpa [mk, PhysicalEndpointCohort.port, height] using h.2.1⟩
    | inr t =>
      have h := Finset.mem_filter.mp t.property
      exact ⟨h.1, h.2.2, by simpa [mk, PhysicalEndpointCohort.port, height] using h.2.1⟩
  let lift (t : PhysicalEndpointCohort.Slot S level len z.val) : Slot S level len start top :=
    ⟨mk t, mem_tags.mpr ⟨(hMem t).1, (hMem t).2.1, by rw [(hMem t).2.2]; exact hIn⟩⟩
  let view (t : PhysicalEndpointCohort.Slot S level len z.val) : ↥(groups S level len start top z) :=
    ⟨lift t, (mem_groups S level len start top).mpr (hMem t).2.2⟩
  apply Equiv.ofBijective view
  constructor
  · intro t u he
    apply PhysicalEndpointCohort.port_injective
    exact congrArg (fun v : ↥(groups S level len start top z) => v.val.val.1) he
  · intro t
    have h := mem_tags.mp t.val.property
    have hz := (mem_groups S level len start top).mp t.property
    by_cases ht : t.val.val.2 = true
    · have hE : t.val.val.1 ∈ PhysicalEndpointCohort.endings S level len z.val :=
        Finset.mem_filter.mpr ⟨h.1, by simpa [height, ht] using hz, h.2.1⟩
      refine ⟨Sum.inl ⟨t.val.val.1, hE⟩, Subtype.ext (Subtype.ext ?_)⟩
      exact Prod.ext rfl ht.symm
    · have hFalse : t.val.val.2 = false := Bool.eq_false_of_not_eq_true ht
      have hS : t.val.val.1 ∈ PhysicalEndpointCohort.starts S level len z.val :=
        Finset.mem_filter.mpr ⟨h.1, by simpa [height, hFalse] using hz, h.2.1⟩
      refine ⟨Sum.inr ⟨t.val.val.1, hS⟩, Subtype.ext (Subtype.ext ?_)⟩
      exact Prod.ext rfl hFalse.symm

@[simp] theorem physicalSlotsEquiv_port (z : Cut S level len start top)
    (t : PhysicalEndpointCohort.Slot S level len z.val) :
    port S level len start top ((physicalSlotsEquiv S level len start top z) t).val = PhysicalEndpointCohort.port t :=
  rfl

@[simp] theorem physicalSlotsEquiv_axis (z : Cut S level len start top)
    (t : PhysicalEndpointCohort.Slot S level len z.val) :
    axis S level len start top ((physicalSlotsEquiv S level len start top z) t).val = PhysicalEndpointCohort.axis t := by
  cases t <;> rfl

/-- Each group cut has its own projected balance equation, even when
other literal times in the same stage are arbitrarily close. -/
theorem group_signed_eq_zero_of_original_region
    {P : Finset (Box 4)} (i : Fin 4) (originalStart : ℤ) (H : ℕ)
    (ambient : Finset (Site 3)) (F : ι → HalfOpenLatticeBox 3)
    (hBefore : originalStart ≤ start) (hAfter : top ≤ originalStart + (H : ℤ))
    (hDisj : (S : Set ι).PairwiseDisjoint (fun t => extrudedRegion i (level t) (len t) (F t).finsetCells))
    (hFit : S.biUnion (fun t => extrudedRegion i (level t) (len t) (F t).finsetCells) ⊆
      extrudedRegion i originalStart H ambient)
    (hZero : finiteRegionCharge P (extrudedRegion i originalStart H ambient \
      S.biUnion (fun t => extrudedRegion i (level t) (len t) (F t).finsetCells)) = 0)
    (z : Cut S level len start top) :
    let Q := deleteAxisPalette P i
    (∑ t ∈ groups S level len start top z,
      if axis S level len start top t = 0 then
        finiteRegionCharge Q (F (port S level len start top t)).finsetCells
      else -finiteRegionCharge Q (F (port S level len start top t)).finsetCells) = 0 := by
  classical
  let Q := deleteAxisPalette P i
  let s (t : Slot S level len start top) := if axis S level len start top t = 0 then
    finiteRegionCharge Q (F (port S level len start top t)).finsetCells
    else -finiteRegionCharge Q (F (port S level len start top t)).finsetCells
  let e := (Fintype.equivFin (PhysicalEndpointCohort.Slot S level len z.val)).symm
  let view := e.trans (physicalSlotsEquiv S level len start top z)
  have hZ := cut_inside S level len start top z
  have h := PhysicalEndpointCohort.signed_input_eq_zero_of_physical_event i originalStart z.val H ambient S level len F
    hDisj hFit hZero ⟨hBefore.trans_lt hZ.1, hZ.2.trans_le hAfter⟩ e
  have h' : (∑ t, s (view t).val) = 0 := by
    simpa only [s, view, Equiv.trans_apply, physicalSlotsEquiv_axis, physicalSlotsEquiv_port] using h
  rw [Fintype.sum_bijective view view.bijective _ (fun x => s x.val) (fun _ => rfl)] at h'
  change (∑ t ∈ groups S level len start top z, s t) = 0
  change (∑ t ∈ (groups S level len start top z).attach, s t.val) = 0 at h'
  rwa [Finset.sum_attach] at h'

end ContinuousRectangleTilings.LiteralCohortTags
