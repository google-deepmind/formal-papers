module

public import PaperLib.Optimization.SetOptimization.Defs

/-! # Set Optimization: Multiobjective Vectorization Theory
Finite-dimensional multiobjective vectorization `(VP_p)` for lower set optimization following
Eichfelder–Quintana–Rocktäschel (2022), *SIAM J. Optimization* 32(2), 1184–1209, over general
decision spaces `X` and criterion index types `ι`, with `EuclideanSpace ℝ ι` bridges.

## Main declarations
- `SetOptimization.vpFeasibleSet`, `SetOptimization.vpObj`, `SetOptimization.vpEpsWargmin`,
  `SetOptimization.vpWargmin`, `SetOptimization.vpEpsWargminProj`, `SetOptimization.vpWargminProj`,
  and `SetOptimization.euclidVp*` counterparts and `WithLp.equiv` bridges.
- `SetOptimization.vpEpsWargminProj_mono`, `SetOptimization.vpWargminProj_subset_wargminLower`,
  `SetOptimization.wargminLower_eq_iInter_iUnion_vpEpsWargminProj`,
  `SetOptimization.exists_vpWargminProj_subset_and_wargminLower_subset_of_isBounded`,
  `SetOptimization.vpWargminProj_max_one_ncard_sub_one_eq_wargminLower`,
  `SetOptimization.vpWargminProj_sSup_paretoMinimalSet_ncard_eq_wargminLower`,
  `SetOptimization.exists_mem_closure_iUnion_vpWargminProj_setLowerLe`, and `euclid*` forms.

## References

* Gabriele Eichfelder, Ernest Quintana, *Set-based Robust Optimization of Uncertain
  Multiobjective Problems via Epigraphical Reformulations*, arXiv:2212.14018 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace SetOptimization

section CoordExplicit
variable {X ι : Type*} (Ω : Set X) (F : X → Set (ι → ℝ))
/-- Product feasible set `{(x, y) | x ∈ Ω ∧ ∀ r : Fin p, y r ∈ F x}` of `(VP_p)`. -/
def vpFeasibleSet (p : ℕ) : Set (X × (Fin p → ι → ℝ)) := {u | u.1 ∈ Ω ∧ ∀ r : Fin p, u.2 r ∈ F u.1}

theorem vpFeasibleSet_def (p : ℕ) :
    vpFeasibleSet Ω F p = {xy | xy.1 ∈ Ω ∧ ∀ r : Fin p, xy.2 r ∈ F xy.1} := by rfl

/-- Objective map `J_p(x, y)(r, i) = y r i` of the `p`-fold vectorization problem `(VP_p)`. -/
def vpObj {X ι : Type*} {p : ℕ} (xy : X × (Fin p → ι → ℝ)) (ri : Fin p × ι) : ℝ := xy.2 ri.1 ri.2

theorem vpObj_def {X ι : Type*} {p : ℕ} (u : X × (Fin p → ι → ℝ)) (j : Fin p × ι) :
    vpObj u j = u.2 j.1 j.2 := by rfl

@[simp, grind =] theorem vpObj_apply {X ι : Type*} {p : ℕ} (u : X × (Fin p → ι → ℝ))
    (j : Fin p × ι) : vpObj u j = u.2 j.1 j.2 := by rfl

/-- Set of Kutateladze `ε`-weakly efficient solutions of the `p`-fold vectorization `(VP_p)`. -/
def vpEpsWargmin (ε : ℝ) (p : ℕ) : Set (X × (Fin p → ι → ℝ)) :=
  {xy | Multiobjective.IsEpsWeaklyEfficient ε (vpFeasibleSet Ω F p) vpObj xy}

theorem vpEpsWargmin_def (ε : ℝ) (p : ℕ) : vpEpsWargmin Ω F ε p =
    {u | Multiobjective.IsEpsWeaklyEfficient ε (vpFeasibleSet Ω F p) vpObj u} := by rfl

/-- Set of exact (`0`-weakly efficient) solutions of `(VP_p)`. -/
def vpWargmin (p : ℕ) : Set (X × (Fin p → ι → ℝ)) := vpEpsWargmin Ω F 0 p

theorem vpWargmin_def (p : ℕ) : vpWargmin Ω F p = vpEpsWargmin Ω F 0 p := by rfl

/-- Decision-space projection `{xBar | ∃ yBar, (xBar, yBar) ∈ vpEpsWargmin Ω F ε p}` of `(VP_p)`. -/
def vpEpsWargminProj (ε : ℝ) (p : ℕ) : Set X := {x | ∃ y, (x, y) ∈ vpEpsWargmin Ω F ε p}

theorem vpEpsWargminProj_def (ε : ℝ) (p : ℕ) :
    vpEpsWargminProj Ω F ε p = {x | ∃ y, (x, y) ∈ vpEpsWargmin Ω F ε p} := by rfl

theorem vpEpsWargminProj_subset (ε : ℝ) (p : ℕ) : vpEpsWargminProj Ω F ε p ⊆ Ω :=
  fun _ ⟨_, hy⟩ ↦ hy.mem.1

/-- Decision-space projection of exact (`ε = 0`) weakly efficient solutions of `(VP_p)`. -/
def vpWargminProj (p : ℕ) : Set X := vpEpsWargminProj Ω F 0 p

theorem vpWargminProj_def (p : ℕ) : vpWargminProj Ω F p = vpEpsWargminProj Ω F 0 p := by rfl

theorem vpWargminProj_subset (p : ℕ) : vpWargminProj Ω F p ⊆ Ω := vpEpsWargminProj_subset Ω F 0 p
end CoordExplicit

section CoordImplicit
variable {X ι : Type*} {Ω : Set X} {F : X → Set (ι → ℝ)}
@[simp, grind =] theorem mem_vpFeasibleSet_iff {p : ℕ} {xy : X × (Fin p → ι → ℝ)} :
    xy ∈ vpFeasibleSet Ω F p ↔ xy.1 ∈ Ω ∧ ∀ r : Fin p, xy.2 r ∈ F xy.1 := by rfl

@[simp, grind =] theorem mem_vpEpsWargmin_iff {ε : ℝ} {p : ℕ} {u : X × (Fin p → ι → ℝ)} :
    u ∈ vpEpsWargmin Ω F ε p ↔
      Multiobjective.IsEpsWeaklyEfficient ε (vpFeasibleSet Ω F p) vpObj u := by rfl

/-- Set-relation characterization of `(xBar, yBar) ∈ vpEpsWargmin Ω F ε p` via `SetLowerLt`. -/
theorem mem_vpEpsWargmin_iff_not_setLowerLt {ε : ℝ} {p : ℕ} {xBar : X} {yBar : Fin p → ι → ℝ} :
    (xBar, yBar) ∈ vpEpsWargmin Ω F ε p ↔ xBar ∈ Ω ∧ (∀ r, yBar r ∈ F xBar) ∧
      ∀ x ∈ Ω, ¬ SetLowerLt (F x) (Set.range fun r : Fin p ↦ fun i ↦ yBar r i - ε) := by classical
  simp only [mem_vpEpsWargmin_iff, Multiobjective.isEpsWeaklyEfficient_iff, mem_vpFeasibleSet_iff,
    Multiobjective.stronglyDominates_iff, vpObj_apply, setLowerLt_iff, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff]
  exact ⟨fun ⟨⟨hx, hy⟩, hnd⟩ ↦ ⟨hx, hy, fun x hxΩ hlt ↦ hnd (x, fun r ↦ (hlt r).choose)
      ⟨hxΩ, fun r ↦ (hlt r).choose_spec.1⟩ fun ⟨r, i⟩ ↦ (hlt r).choose_spec.2 i⟩,
    fun ⟨hx, hy, hnd⟩ ↦ ⟨⟨hx, hy⟩, fun ⟨x, y⟩ ⟨hxΩ, hyF⟩ hdom ↦
      hnd x hxΩ fun r ↦ ⟨y r, hyF r, fun i ↦ hdom (r, i)⟩⟩⟩

@[simp, grind =] theorem mem_vpWargmin_iff {p : ℕ} {u : X × (Fin p → ι → ℝ)} :
    u ∈ vpWargmin Ω F p ↔ Multiobjective.IsWeaklyEfficient (vpFeasibleSet Ω F p) vpObj u := by
  rw [vpWargmin_def, mem_vpEpsWargmin_iff, Multiobjective.isEpsWeaklyEfficient_zero_iff]

/-- Set-relation characterization of `(xBar, yBar) ∈ vpWargmin Ω F p` via `Set.range yBar`. -/
theorem mem_vpWargmin_iff_not_setLowerLt {p : ℕ} {xBar : X} {yBar : Fin p → ι → ℝ} :
    (xBar, yBar) ∈ vpWargmin Ω F p ↔
      xBar ∈ Ω ∧ (∀ r, yBar r ∈ F xBar) ∧ ∀ x ∈ Ω, ¬ SetLowerLt (F x) (Set.range yBar) := by
  simpa only [vpWargmin_def, sub_zero] using
    mem_vpEpsWargmin_iff_not_setLowerLt (Ω := Ω) (F := F) (ε := 0) (p := p)

@[simp, grind =] theorem mem_vpEpsWargminProj_iff {ε : ℝ} {p : ℕ} {xBar : X} :
    xBar ∈ vpEpsWargminProj Ω F ε p ↔ ∃ yBar, (xBar, yBar) ∈ vpEpsWargmin Ω F ε p := by rfl

theorem vpEpsWargminProj_mono_eps {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (p : ℕ) :
    vpEpsWargminProj Ω F ε₁ p ⊆ vpEpsWargminProj Ω F ε₂ p := fun _ ⟨yBar, hy⟩ ↦ ⟨yBar, hy.mono hε⟩

@[simp, grind =] theorem mem_vpWargminProj_iff {p : ℕ} {xBar : X} :
    xBar ∈ vpWargminProj Ω F p ↔ ∃ yBar : Fin p → ι → ℝ, (xBar, yBar) ∈ vpWargmin Ω F p := by rfl

@[simp] theorem vpEpsWargminProj_zero_eq_empty (Ω : Set X) (F : X → Set (ι → ℝ)) (ε : ℝ) :
    vpEpsWargminProj Ω F ε 0 = ∅ := by
  ext x; simp only [mem_vpEpsWargminProj_iff, mem_vpEpsWargmin_iff_not_setLowerLt,
    Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun _ hx _ hnd ↦ hnd x hx (by simp [setLowerLt_iff])

@[simp] theorem vpWargminProj_zero_eq_empty (Ω : Set X) (F : X → Set (ι → ℝ)) :
    vpWargminProj Ω F 0 = ∅ := vpEpsWargminProj_zero_eq_empty Ω F 0
end CoordImplicit

section EuclidExplicit
variable {X ι : Type*} (Ω : Set X) (F : X → Set (EuclideanSpace ℝ ι))
/-- Euclidean product feasible set of `(VP_p)` for `F : X → Set (EuclideanSpace ℝ ι)`. -/
def euclidVpFeasibleSet (p : ℕ) : Set (X × (Fin p → EuclideanSpace ℝ ι)) :=
  {xy | xy.1 ∈ Ω ∧ ∀ r : Fin p, xy.2 r ∈ F xy.1}

theorem euclidVpFeasibleSet_def (p : ℕ) :
    euclidVpFeasibleSet Ω F p = {xy | xy.1 ∈ Ω ∧ ∀ r : Fin p, xy.2 r ∈ F xy.1} := by rfl

/-- Euclidean objective map `euclidVpObj (x, y) (r, i) = (y r).ofLp i` of `(VP_p)`. -/
def euclidVpObj {X ι : Type*} {p : ℕ} (u : X × (Fin p → EuclideanSpace ℝ ι)) (j : Fin p × ι) : ℝ :=
  (u.2 j.1).ofLp j.2

theorem euclidVpObj_def {X ι : Type*} {p : ℕ} (u : X × (Fin p → EuclideanSpace ℝ ι))
    (j : Fin p × ι) : euclidVpObj u j = (u.2 j.1).ofLp j.2 := by rfl

@[simp, grind =] theorem euclidVpObj_apply {X ι : Type*} {p : ℕ}
    (u : X × (Fin p → EuclideanSpace ℝ ι)) (j : Fin p × ι) : euclidVpObj u j = (u.2 j.1).ofLp j.2 :=
  by rfl

/-- Set of Kutateladze `ε`-weakly efficient solutions of `(VP_p)` on `EuclideanSpace ℝ ι`. -/
def euclidVpEpsWargmin (ε : ℝ) (p : ℕ) : Set (X × (Fin p → EuclideanSpace ℝ ι)) :=
  {u | Multiobjective.IsEpsWeaklyEfficient ε (euclidVpFeasibleSet Ω F p) euclidVpObj u}

theorem euclidVpEpsWargmin_def (ε : ℝ) (p : ℕ) : euclidVpEpsWargmin Ω F ε p =
    {u | Multiobjective.IsEpsWeaklyEfficient ε (euclidVpFeasibleSet Ω F p) euclidVpObj u} := by rfl

/-- Decision-space projection of `euclidVpEpsWargmin Ω F ε p`. -/
def euclidVpEpsWargminProj (ε : ℝ) (p : ℕ) : Set X := {x | ∃ y, (x, y) ∈ euclidVpEpsWargmin Ω F ε p}

theorem euclidVpEpsWargminProj_def (ε : ℝ) (p : ℕ) :
    euclidVpEpsWargminProj Ω F ε p = {x | ∃ y, (x, y) ∈ euclidVpEpsWargmin Ω F ε p} := by rfl

theorem euclidVpEpsWargminProj_subset (ε : ℝ) (p : ℕ) : euclidVpEpsWargminProj Ω F ε p ⊆ Ω :=
  fun _ ⟨_, hy⟩ ↦ hy.mem.1

/-- Decision-space projection of exact weakly efficient solutions of Euclidean `(VP_p)`. -/
def euclidVpWargminProj (p : ℕ) : Set X := euclidVpEpsWargminProj Ω F 0 p

theorem euclidVpWargminProj_def (p : ℕ) :
    euclidVpWargminProj Ω F p = euclidVpEpsWargminProj Ω F 0 p := by rfl

theorem euclidVpWargminProj_subset (p : ℕ) : euclidVpWargminProj Ω F p ⊆ Ω :=
  euclidVpEpsWargminProj_subset Ω F 0 p
end EuclidExplicit
section EuclidImplicit
variable {X ι : Type*} {Ω : Set X} {F : X → Set (EuclideanSpace ℝ ι)}
@[simp, grind =] theorem mem_euclidVpFeasibleSet_iff {p : ℕ}
    {u : X × (Fin p → EuclideanSpace ℝ ι)} :
    u ∈ euclidVpFeasibleSet Ω F p ↔ u.1 ∈ Ω ∧ ∀ r : Fin p, u.2 r ∈ F u.1 := by rfl

@[simp, grind =] theorem mem_euclidVpEpsWargmin_iff {ε : ℝ} {p : ℕ}
    {u : X × (Fin p → EuclideanSpace ℝ ι)} : u ∈ euclidVpEpsWargmin Ω F ε p ↔
      Multiobjective.IsEpsWeaklyEfficient ε (euclidVpFeasibleSet Ω F p) euclidVpObj u := by rfl

private lemma mem_euclidVpEpsWargmin_iff_vpEpsWargmin {ε : ℝ} {p : ℕ} {x : X}
    {y : Fin p → EuclideanSpace ℝ ι} : (x, y) ∈ euclidVpEpsWargmin Ω F ε p ↔
      (x, fun r ↦ (y r).ofLp) ∈ vpEpsWargmin Ω (fun u ↦ (WithLp.equiv 2 (ι → ℝ)) '' F u) ε p := by
  classical
  simp only [mem_euclidVpEpsWargmin_iff, mem_vpEpsWargmin_iff,
    Multiobjective.isEpsWeaklyEfficient_iff, mem_euclidVpFeasibleSet_iff, mem_vpFeasibleSet_iff,
    Multiobjective.stronglyDominates_iff, euclidVpObj_apply, vpObj_apply, Set.mem_image,
    WithLp.equiv_apply]
  refine ⟨fun ⟨⟨hx, hy⟩, hnd⟩ ↦ ⟨⟨hx, fun r ↦ ⟨y r, hy r, rfl⟩⟩, fun ⟨u, w⟩ ⟨hu, hw⟩ hdom ↦
      hnd (u, fun r ↦ (hw r).choose) ⟨hu, fun r ↦ (hw r).choose_spec.1⟩
        fun ⟨r, i⟩ ↦ by simpa [(hw r).choose_spec.2] using hdom (r, i)⟩,
    fun ⟨⟨hx, hy⟩, hnd⟩ ↦ ⟨⟨hx, fun r ↦ ?_⟩, fun ⟨u, w⟩ ⟨hu, hw⟩ hdom ↦
      hnd (u, fun r ↦ (w r).ofLp) ⟨hu, fun r ↦ ⟨w r, hw r, rfl⟩⟩ hdom⟩⟩
  obtain ⟨z, hz, hzeq⟩ := hy r; rwa [← (WithLp.equiv 2 (ι → ℝ)).injective hzeq]

@[simp, grind =] theorem mem_euclidVpEpsWargminProj_iff {ε : ℝ} {p : ℕ} {x : X} :
    x ∈ euclidVpEpsWargminProj Ω F ε p ↔ ∃ y, (x, y) ∈ euclidVpEpsWargmin Ω F ε p := by rfl

/-- Bridge identifying `euclidVpEpsWargminProj` with `vpEpsWargminProj` via `WithLp.equiv`. -/
theorem euclidVpEpsWargminProj_eq_vpEpsWargminProj (Ω : Set X) (F : X → Set (EuclideanSpace ℝ ι))
    (ε : ℝ) (p : ℕ) : euclidVpEpsWargminProj Ω F ε p =
      vpEpsWargminProj Ω (fun x ↦ (WithLp.equiv 2 (ι → ℝ)) '' F x) ε p := by
  ext x; simp only [mem_euclidVpEpsWargminProj_iff, mem_vpEpsWargminProj_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨fun r ↦ (y r).ofLp, mem_euclidVpEpsWargmin_iff_vpEpsWargmin.mp hy⟩,
    fun ⟨w, hw⟩ ↦ ⟨fun r ↦ (WithLp.equiv 2 (ι → ℝ)).symm (w r),
      mem_euclidVpEpsWargmin_iff_vpEpsWargmin.mpr hw⟩⟩

@[simp, grind =] theorem mem_euclidVpWargminProj_iff {p : ℕ} {x : X} :
    x ∈ euclidVpWargminProj Ω F p ↔ ∃ y : Fin p → EuclideanSpace ℝ ι,
      Multiobjective.IsWeaklyEfficient (euclidVpFeasibleSet Ω F p) euclidVpObj (x, y) := by
  simp only [euclidVpWargminProj_def, mem_euclidVpEpsWargminProj_iff, mem_euclidVpEpsWargmin_iff,
    Multiobjective.isEpsWeaklyEfficient_zero_iff]

/-- Bridge identifying `euclidVpWargminProj` with `vpWargminProj` via `WithLp.equiv`. -/
theorem euclidVpWargminProj_eq_vpWargminProj (Ω : Set X) (F : X → Set (EuclideanSpace ℝ ι))
    (p : ℕ) : euclidVpWargminProj Ω F p =
      vpWargminProj Ω (fun x ↦ (WithLp.equiv 2 (ι → ℝ)) '' F x) p :=
  euclidVpEpsWargminProj_eq_vpEpsWargminProj Ω F 0 p
end EuclidImplicit
section VectorizationProperties
private lemma exists_fin_linf_cover {ι : Type*} [Finite ι] {K : Set (ι → ℝ)} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) {δ : ℝ} (hδ : 0 < δ) : ∃ (p : ℕ) (_ : 1 ≤ p) (z : Fin p → ι → ℝ),
      (∀ r, z r ∈ K) ∧ ∀ w ∈ K, ∃ r : Fin p, ∀ i : ι, |w i - z r i| < δ := by classical
  let box : K → Set (ι → ℝ) := fun z ↦ ⋂ i, (fun w : ι → ℝ ↦ |w i - z.val i|) ⁻¹' Set.Iio δ
  obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover box (fun _ ↦ isOpen_iInter_of_finite fun i ↦
      isOpen_Iio.preimage (((continuous_apply i).sub continuous_const).abs))
    fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Set.mem_iInter.mpr fun _ ↦ by simpa using hδ⟩
  have ht_ne : t.Nonempty := t.eq_empty_or_nonempty.resolve_left fun hemp ↦ by
    obtain ⟨w, hw⟩ := hK_ne; simpa [hemp] using ht hw
  let e : Fin t.card ≃ t := t.equivFin.symm
  refine ⟨t.card, ht_ne.card_pos, fun r ↦ (e r).val.val, fun r ↦ (e r).val.property, fun w hw ↦ ?_⟩
  obtain ⟨z, ⟨hz_t, hwz⟩⟩ := Set.mem_iUnion₂.mp (ht hw)
  exact ⟨e.symm ⟨z, hz_t⟩, by simpa [box, e] using hwz⟩

private lemma mem_vpEpsWargminProj_of_cover {X ι : Type*} {Ω : Set X} {F : X → Set (ι → ℝ)} {x : X}
    {ε : ℝ} {p : ℕ} (hx : x ∈ wargminLower Ω F) (y : Fin p → ι → ℝ) (hy : ∀ r, y r ∈ F x)
    (hcov : ∀ z ∈ F x, ∃ r : Fin p, ∀ i : ι, |z i - y r i| < ε) : x ∈ vpEpsWargminProj Ω F ε p :=
  ⟨y, mem_vpEpsWargmin_iff_not_setLowerLt.mpr ⟨hx.mem, hy, fun u hu hlt ↦
    hx.not_setLowerLt hu fun z hz ↦ by
      obtain ⟨r, hr⟩ := hcov z hz; obtain ⟨v, hv, hdom⟩ := hlt (fun i ↦ y r i - ε) ⟨r, rfl⟩
      exact ⟨v, hv, fun i ↦ by linarith [neg_abs_le (z i - y r i), hr i, hdom i]⟩⟩⟩

private lemma image_withLp_nonempty_compact {X ι : Type*} {Ω : Set X}
    {F : X → Set (EuclideanSpace ℝ ι)} (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x)) :
    ∀ x ∈ Ω, ((WithLp.equiv 2 (ι → ℝ)) '' F x).Nonempty ∧
      IsCompact ((WithLp.equiv 2 (ι → ℝ)) '' F x) :=
  fun x hx ↦ ⟨(hF x hx).1.image _, (hF x hx).2.image (PiLp.homeomorph 2 fun _ : ι ↦ ℝ).continuous⟩
section CoordProps
variable {X ι : Type*} {Ω : Set X} {F : X → Set (ι → ℝ)}
/-- **Monotonicity in `p`**: `vpEpsWargminProj Ω F ε p₁ ⊆ vpEpsWargminProj Ω F ε p₂`. -/
theorem vpEpsWargminProj_mono {ε : ℝ} {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) :
    vpEpsWargminProj Ω F ε p₁ ⊆ vpEpsWargminProj Ω F ε p₂ := by
  rintro xBar ⟨yBar, ⟨⟨hxBar, hyBar_mem⟩, hnd⟩⟩
  let yTilde : Fin p₂ → ι → ℝ := fun r ↦ if h : r.val < p₁ then yBar ⟨r.val, h⟩ else yBar ⟨0, hp₁⟩
  refine ⟨yTilde, ⟨hxBar, fun r ↦ by dsimp only [yTilde]; split_ifs with h <;> exact hyBar_mem _⟩,
    fun ⟨x, y⟩ ⟨hx, hy⟩ hdom ↦ hnd ⟨x, fun r ↦ y ⟨r.val, lt_of_lt_of_le r.isLt hp⟩⟩
      ⟨hx, fun _ ↦ hy _⟩ fun ⟨r, i⟩ ↦ by
        simpa [vpObj_apply, yTilde, r.isLt] using hdom (⟨r.val, lt_of_lt_of_le r.isLt hp⟩, i)⟩

theorem vpWargminProj_mono {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) :
    vpWargminProj Ω F p₁ ⊆ vpWargminProj Ω F p₂ := vpEpsWargminProj_mono hp₁ hp

/-- **Inner approximation**: `vpWargminProj Ω F p ⊆ wargminLower Ω F` for every `p : ℕ`. -/
theorem vpWargminProj_subset_wargminLower (Ω : Set X) (F : X → Set (ι → ℝ)) (p : ℕ) :
    vpWargminProj Ω F p ⊆ wargminLower Ω F := fun _ hxBar ↦ by
  obtain ⟨yBar, hyBar⟩ := mem_vpWargminProj_iff.mp hxBar
  rw [mem_vpWargmin_iff_not_setLowerLt] at hyBar; exact ⟨hyBar.1, fun x hx hlt ↦
    hyBar.2.2 x hx (hlt.trans_le fun _ ⟨r, hr⟩ ↦ ⟨yBar r, hyBar.2.1 r, hr ▸ le_rfl⟩)⟩

theorem iUnion_vpWargminProj_subset_wargminLower (Ω : Set X) (F : X → Set (ι → ℝ)) :
    (⋃ (p : ℕ) (_ : 1 ≤ p), vpWargminProj Ω F p) ⊆ wargminLower Ω F :=
  Set.iUnion₂_subset fun p _ ↦ vpWargminProj_subset_wargminLower Ω F p

/-- **Asymptotic approximation** of `wargminLower Ω F` via `vpEpsWargminProj`. -/
theorem wargminLower_eq_iInter_iUnion_vpEpsWargminProj [Finite ι] [Nonempty ι]
    (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x)) : wargminLower Ω F =
      ⋂ (ε : ℝ) (_ : 0 < ε), ⋃ (p : ℕ) (_ : 1 ≤ p), vpEpsWargminProj Ω F ε p := by classical
  let _ := Fintype.ofFinite ι; refine Set.Subset.antisymm (fun xBar hxBar ↦ ?_) fun xBar hxBar ↦ ?_
  · simp only [Set.mem_iInter, Set.mem_iUnion]; intro ε hε; obtain ⟨p, hp, yBar, hyBar, hcov⟩ :=
      exists_fin_linf_cover (hF xBar hxBar.mem).1 (hF xBar hxBar.mem).2 hε
    exact ⟨p, hp, mem_vpEpsWargminProj_of_cover hxBar yBar hyBar hcov⟩
  · simp only [Set.mem_iInter, Set.mem_iUnion] at hxBar
    obtain ⟨p₁, _, hp₁_mem⟩ := hxBar 1 zero_lt_one
    have hxBar_Ω : xBar ∈ Ω := vpEpsWargminProj_subset Ω F 1 p₁ hp₁_mem
    refine ⟨hxBar_Ω, fun x hx hlt ↦ ?_⟩
    let V : ({y : ι → ℝ // y ∈ F x} × {δ : ℝ // 0 < δ}) → Set (ι → ℝ) :=
      fun yd ↦ ⋂ i : ι, (fun z : ι → ℝ ↦ z i) ⁻¹' Set.Ioi (yd.1.val i + yd.2.val)
    obtain ⟨t, ht⟩ := (hF xBar hxBar_Ω).2.elim_finite_subcover V
      (fun _ ↦ isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i))
      fun z hz ↦ by
        obtain ⟨y, hy, hyz⟩ := hlt z hz
        let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ z i - y i
        have hm : 0 < m :=
          (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ sub_pos.mpr (hyz i)
        refine Set.mem_iUnion.mpr ⟨(⟨y, hy⟩, ⟨m / 2, half_pos hm⟩), Set.mem_iInter.mpr fun i ↦ ?_⟩
        exact Set.mem_Ioi.mpr (by linarith [Finset.inf'_le (fun j ↦ z j - y j) (Finset.mem_univ i)])
    have ht_ne : t.Nonempty := t.eq_empty_or_nonempty.resolve_left fun hemp ↦ by
      obtain ⟨z, hz⟩ := (hF xBar hxBar_Ω).1; simpa [hemp] using ht hz
    obtain ⟨p, _, yBar, ⟨⟨_, hyBar⟩, hnd⟩⟩ :=
      hxBar (t.inf' ht_ne fun yd ↦ yd.2.val)
          ((Finset.lt_inf'_iff ht_ne).mpr fun yd _ ↦ yd.2.property)
    choose yd hyd_t hyd_V using fun r : Fin p ↦ (by simpa using ht (hyBar r) :
      ∃ yd ∈ t, yBar r ∈ V yd)
    refine hnd (x, fun r ↦ (yd r).1.val) ⟨hx, fun r ↦ (yd r).1.property⟩ fun ⟨r, i⟩ ↦ ?_
    have hV_ri : (yd r).1.val i + (yd r).2.val < yBar r i := Set.mem_iInter.mp (hyd_V r) i
    dsimp [vpObj]; linarith [Finset.inf'_le (fun u ↦ u.2.val) (hyd_t r)]

/-- For finite `ι`, `Bornology.IsBounded` in `ι → ℝ` is equivalent to coordinatewise boundedness. -/
theorem isBounded_iff_exists_forall_abs_le [Finite ι] {B : Set (ι → ℝ)} :
    Bornology.IsBounded B ↔ ∃ M : ℝ, ∀ y ∈ B, ∀ i : ι, |y i| ≤ M := by classical
  let _ := Fintype.ofFinite ι; refine ⟨fun hB ↦ ?_, fun ⟨M, hM⟩ ↦ ?_⟩
  · choose r hr using fun i : ι ↦
      (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp (hB.image_eval i)
    refine ⟨∑ i : ι, max 0 (r i), fun y hy i ↦ ?_⟩
    have hyi : |y i| ≤ r i := by simpa [Real.dist_eq] using hr i ⟨y, hy, rfl⟩
    exact hyi.trans ((le_max_right 0 _).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_left 0 (r j)) (Finset.mem_univ i)))
  · exact (Bornology.IsBounded.pi fun _ ↦
      (isCompact_Icc (a := -max 0 M) (b := max 0 M)).isBounded).subset
        fun y hy i _ ↦ abs_le.mp ((hM y hy i).trans (le_max_right 0 M))

/-- **Uniform `p` approximation under bounded `wargminLower` image**. -/
theorem exists_vpWargminProj_subset_and_wargminLower_subset_of_isBounded [Finite ι]
    (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x))
    (hbdd : Bornology.IsBounded (⋃ x ∈ wargminLower Ω F, F x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, 1 ≤ p ∧ vpWargminProj Ω F p ⊆ wargminLower Ω F ∧
      wargminLower Ω F ⊆ vpEpsWargminProj Ω F ε p := by classical
  rcases (wargminLower Ω F).eq_empty_or_nonempty with hemp | _
  · exact ⟨1, le_rfl, vpWargminProj_subset_wargminLower Ω F 1, hemp ▸ Set.empty_subset _⟩
  · obtain ⟨M₀, hM₀⟩ := isBounded_iff_exists_forall_abs_le.mp hbdd; let M : ℝ := max 0 M₀
    obtain ⟨p, hp, z, _, hcov⟩ := exists_fin_linf_cover
      (⟨fun _ ↦ 0, fun _ _ ↦ ⟨by linarith [le_max_left 0 M₀], le_max_left 0 M₀⟩⟩ :
        (Set.univ.pi fun _ : ι ↦ Set.Icc (-M) M).Nonempty)
      (isCompact_univ_pi fun _ ↦ isCompact_Icc) (half_pos hε)
    refine ⟨p, hp, vpWargminProj_subset_wargminLower Ω F p, fun xBar hxBar ↦ ?_⟩
    obtain ⟨y₀, hy₀⟩ := (hF xBar hxBar.mem).1
    let hit : Fin p → Prop := fun r ↦ ∃ y ∈ F xBar, ∀ i : ι, |y i - z r i| < ε / 2
    let yBar : Fin p → ι → ℝ := fun r ↦ if h : hit r then h.choose else y₀
    refine mem_vpEpsWargminProj_of_cover hxBar yBar
      (fun r ↦ by dsimp only [yBar]; split_ifs with h; exacts [h.choose_spec.1, hy₀]) fun w hw ↦ ?_
    obtain ⟨r, hr⟩ := hcov w fun i _ ↦
      abs_le.mp ((hM₀ w (Set.mem_biUnion hxBar hw) i).trans (le_max_right 0 M₀))
    have hhit : hit r := ⟨w, hw, hr⟩; refine ⟨r, fun i ↦ ?_⟩
    have hyr : |yBar r i - z r i| < ε / 2 := by simpa [yBar, hhit] using hhit.choose_spec.2 i
    have htri : |w i - yBar r i| ≤ |w i - z r i| + |yBar r i - z r i| := by
      simpa [abs_sub_comm (z r i) (yBar r i)] using abs_sub_le (w i) (z r i) (yBar r i)
    linarith [hr i]

/-- Coordinatewise-bounded version of uniform `p` approximation on `wargminLower Ω F`. -/
theorem exists_vpWargminProj_subset_and_wargminLower_subset_of_coord_bdd [Finite ι]
    (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x))
    (hbdd : ∃ M : ℝ, ∀ x ∈ wargminLower Ω F, ∀ y ∈ F x, ∀ i : ι, |y i| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, 1 ≤ p ∧ vpWargminProj Ω F p ⊆ wargminLower Ω F ∧
      wargminLower Ω F ⊆ vpEpsWargminProj Ω F ε p := by
  obtain ⟨M, hM⟩ := hbdd; refine exists_vpWargminProj_subset_and_wargminLower_subset_of_isBounded hF
    (isBounded_iff_exists_forall_abs_le.mpr ⟨M, fun y hy i ↦ ?_⟩) hε
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp hy; exact hM x hx y hyx i

/-- **Exactness for finite `Ω`**: `vpWargminProj Ω F (max 1 (Ω.ncard - 1)) = wargminLower Ω F`. -/
theorem vpWargminProj_max_one_ncard_sub_one_eq_wargminLower [Finite ι] [Nonempty ι]
    (hΩ_fin : Ω.Finite) (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x)) :
    vpWargminProj Ω F (max 1 (Ω.ncard - 1)) = wargminLower Ω F := by classical
  let i₀ : ι := Classical.arbitrary ι; let p : ℕ := max 1 (Ω.ncard - 1)
  refine Set.Subset.antisymm (vpWargminProj_subset_wargminLower Ω F p) fun xBar hxBar ↦ ?_
  have hD_fin : (Ω \ {xBar}).Finite := hΩ_fin.sdiff; have hcard_le : hD_fin.toFinset.card ≤ p := by
    rw [← Set.ncard_eq_toFinset_card _ hD_fin, Set.ncard_sdiff_singleton_of_mem hxBar.mem]
    exact le_max_right 1 _
  obtain ⟨y₀, hy₀⟩ :=
    paretoMinimalSet_nonempty_of_isCompact (hF xBar hxBar.mem).2 (hF xBar hxBar.mem).1
  let e : Fin hD_fin.toFinset.card ≃ hD_fin.toFinset := hD_fin.toFinset.equivFin.symm
  choose yMin hyMin hndMin using fun j : Fin hD_fin.toFinset.card ↦
    show ∃ y ∈ paretoMinimalSet (F xBar), ∀ w ∈ F
        (e j).val, ¬ Multiobjective.StronglyDominates w y by
      have hnot := hxBar.not_setLowerLt ((hD_fin.mem_toFinset.mp (e j).property).1)
      rw [setLowerLt_iff] at hnot; push Not at hnot; obtain ⟨w₀, hw₀, hnd⟩ := hnot
      obtain ⟨y, hy, hyw₀⟩ := exists_mem_paretoMinimalSet_le_of_isCompact (hF xBar hxBar.mem).2 hw₀
      exact ⟨y, hy, fun w hw hdom ↦ hnd w hw fun i ↦ lt_of_lt_of_le (hdom i) (hyw₀ i)⟩
  let yBar : Fin p → ι → ℝ :=
      fun r ↦ if h : r.val < hD_fin.toFinset.card then yMin ⟨r.val, h⟩ else y₀
  have hyBar_min : ∀ r, yBar r ∈ paretoMinimalSet (F xBar) := fun r ↦ by
    dsimp only [yBar]; split_ifs with h; exacts [hyMin ⟨r.val, h⟩, hy₀]
  refine mem_vpWargminProj_iff.mpr ⟨yBar, mem_vpWargmin_iff.mpr
    ⟨⟨hxBar.mem, fun r ↦ (hyBar_min r).1⟩, fun ⟨x, y⟩ ⟨hx, hy⟩ hdom ↦ ?_⟩⟩
  by_cases hxeq : x = xBar
  · subst hxeq; let r₀ : Fin p := ⟨0, le_max_left 1 _⟩
    have heq : y r₀ = yBar r₀ := (hyBar_min r₀).2 (y r₀) (hy r₀) fun i ↦ (hdom (r₀, i)).le
    have hlt₀ : y r₀ i₀ < yBar r₀ i₀ := hdom (r₀, i₀); exact lt_irrefl _ (heq ▸ hlt₀)
  · let j : Fin hD_fin.toFinset.card := e.symm ⟨x, hD_fin.mem_toFinset.mpr ⟨hx, hxeq⟩⟩
    let r : Fin p := ⟨j.val, lt_of_lt_of_le j.isLt hcard_le⟩; have her : (e j).val = x := by
        simp [j]
    have hyr : yBar r = yMin j := by simp [yBar, r, j.isLt]
    exact hndMin j (y r) (her.symm ▸ hy r) fun i ↦ hyr ▸ hdom (r, i)

/-- Specialization of finite-`Ω` exactness when `2 ≤ Ω.ncard` at `p = Ω.ncard - 1`. -/
theorem vpWargminProj_ncard_sub_one_eq_wargminLower [Finite ι] [Nonempty ι] (hΩ_fin : Ω.Finite)
    (hcard : 2 ≤ Ω.ncard) (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x)) :
    1 ≤ Ω.ncard - 1 ∧ vpWargminProj Ω F (Ω.ncard - 1) = wargminLower Ω F :=
  have hp : 1 ≤ Ω.ncard - 1 := Nat.le_sub_of_add_le hcard
  ⟨hp, by simpa only [max_eq_right hp] using
    vpWargminProj_max_one_ncard_sub_one_eq_wargminLower hΩ_fin hF⟩

/-- **Exactness under uniformly bounded Pareto minimal cardinality**. -/
theorem vpWargminProj_eq_wargminLower_of_paretoMinimalSet_ncard_le [Finite ι]
    (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x)) {q : ℕ}
    (hcard : ∀ x ∈ Ω, (paretoMinimalSet (F x)).Finite ∧ (paretoMinimalSet (F x)).ncard ≤ q) :
    vpWargminProj Ω F q = wargminLower Ω F := by classical
  refine Set.Subset.antisymm (vpWargminProj_subset_wargminLower Ω F q) fun xBar hxBar ↦ ?_
  obtain ⟨hM_fin, hM_le⟩ := hcard xBar hxBar.mem; let t : Finset (ι → ℝ) := hM_fin.toFinset
  have ht_pos : 0 < t.card := Set.ncard_eq_toFinset_card _ hM_fin ▸
    (paretoMinimalSet_nonempty_of_isCompact (hF xBar hxBar.mem).2
      (hF xBar hxBar.mem).1).ncard_pos hM_fin
  have ht_le : t.card ≤ q := by rwa [← Set.ncard_eq_toFinset_card _ hM_fin]
  let e : Fin t.card ≃ t := t.equivFin.symm
  let yBar : Fin q → ι → ℝ :=
      fun r ↦ if h : r.val < t.card then (e ⟨r.val, h⟩).val else (e ⟨0, ht_pos⟩).val
  refine mem_vpWargminProj_iff.mpr ⟨yBar, mem_vpWargmin_iff_not_setLowerLt.mpr ⟨hxBar.mem,
    fun r ↦ by dsimp only [yBar]; split_ifs with h <;>
      exact paretoMinimalSet_subset (F xBar) (hM_fin.mem_toFinset.mp (e _).property),
    fun x hx hlt ↦ hxBar.not_setLowerLt hx ((SetLowerLt.trans_le (B := paretoMinimalSet (F xBar)))
      (fun z hz ↦ ?_) (setLowerLe_paretoMinimalSet_of_isCompact (hF xBar hxBar.mem).2))⟩⟩
  let idx : Fin t.card := e.symm ⟨z, hM_fin.mem_toFinset.mpr hz⟩
  exact hlt z ⟨⟨idx.val, lt_of_lt_of_le idx.isLt ht_le⟩, by simp [yBar, idx.isLt, idx]⟩

/-- **Supremum-cardinality exactness** for `paretoMinimalSet` cardinalities over `Ω`. -/
theorem vpWargminProj_sSup_paretoMinimalSet_ncard_eq_wargminLower [Finite ι] (hΩ_ne : Ω.Nonempty)
    (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x)) (hbdd : ∃ M : ℕ, ∀ x ∈ Ω,
      (paretoMinimalSet (F x)).Finite ∧ (paretoMinimalSet (F x)).ncard ≤ M) :
    let p := sSup ((fun x ↦ (paretoMinimalSet (F x)).ncard) '' Ω)
    1 ≤ p ∧ vpWargminProj Ω F p = wargminLower Ω F := by
  dsimp only; obtain ⟨M, hM⟩ := hbdd; obtain ⟨x₀, hx₀⟩ := hΩ_ne
  have hS_bdd : BddAbove ((fun x ↦ (paretoMinimalSet (F x)).ncard) '' Ω) :=
    ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (hM x hx).2⟩
  exact ⟨(Nat.succ_le_of_lt ((paretoMinimalSet_nonempty_of_isCompact (hF x₀ hx₀).2
      (hF x₀ hx₀).1).ncard_pos (hM x₀ hx₀).1)).trans (le_csSup hS_bdd ⟨x₀, hx₀, rfl⟩),
    vpWargminProj_eq_wargminLower_of_paretoMinimalSet_ncard_le hF fun x hx ↦
      ⟨(hM x hx).1, le_csSup hS_bdd ⟨x, hx, rfl⟩⟩⟩
end CoordProps

section EuclidProps
variable {X ι : Type*} {Ω : Set X} {F : X → Set (EuclideanSpace ℝ ι)}
/-- Euclidean monotonicity of `euclidVpEpsWargminProj` in `p` for `1 ≤ p₁ ≤ p₂`. -/
theorem euclidVpEpsWargminProj_mono {ε : ℝ} {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) :
    euclidVpEpsWargminProj Ω F ε p₁ ⊆ euclidVpEpsWargminProj Ω F ε p₂ := by
  simpa only [euclidVpEpsWargminProj_eq_vpEpsWargminProj] using vpEpsWargminProj_mono hp₁ hp

theorem euclidVpWargminProj_mono {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) :
    euclidVpWargminProj Ω F p₁ ⊆ euclidVpWargminProj Ω F p₂ := euclidVpEpsWargminProj_mono hp₁ hp

/-- Euclidean inner approximation: `euclidVpWargminProj Ω F p ⊆ euclidWargminLower Ω F`. -/
theorem euclidVpWargminProj_subset_euclidWargminLower (Ω : Set X)
    (F : X → Set (EuclideanSpace ℝ ι)) (p : ℕ) :
    euclidVpWargminProj Ω F p ⊆ euclidWargminLower Ω F := by
  simpa only [euclidVpWargminProj_eq_vpWargminProj, euclidWargminLower_eq_wargminLower] using
    vpWargminProj_subset_wargminLower Ω _ p

theorem iUnion_euclidVpWargminProj_subset_euclidWargminLower (Ω : Set X)
    (F : X → Set (EuclideanSpace ℝ ι)) :
    (⋃ (p : ℕ) (_ : 1 ≤ p), euclidVpWargminProj Ω F p) ⊆ euclidWargminLower Ω F :=
  Set.iUnion₂_subset fun p _ ↦ euclidVpWargminProj_subset_euclidWargminLower Ω F p

/-- Euclidean asymptotic approximation characterization of `euclidWargminLower Ω F`. -/
theorem euclidWargminLower_eq_iInter_iUnion_euclidVpEpsWargminProj [Finite ι] [Nonempty ι]
    (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x)) : euclidWargminLower Ω F =
      ⋂ (ε : ℝ) (_ : 0 < ε), ⋃ (p : ℕ) (_ : 1 ≤ p), euclidVpEpsWargminProj Ω F ε p := by
  simp only [euclidWargminLower_eq_wargminLower, euclidVpEpsWargminProj_eq_vpEpsWargminProj,
    wargminLower_eq_iInter_iUnion_vpEpsWargminProj (image_withLp_nonempty_compact hF)]

private lemma euclid_isBounded_iff_isBounded_image {B : Set (EuclideanSpace ℝ ι)} :
    Bornology.IsBounded B ↔ Bornology.IsBounded ((WithLp.equiv 2 (ι → ℝ)) '' B) :=
  Bornology.isBounded_induced

/-- For finite `ι`, boundedness in `EuclideanSpace ℝ ι` equals coordinatewise boundedness. -/
theorem euclid_isBounded_iff_exists_forall_abs_le [Finite ι] {B : Set (EuclideanSpace ℝ ι)} :
    Bornology.IsBounded B ↔ ∃ M : ℝ, ∀ y ∈ B, ∀ i : ι, |y.ofLp i| ≤ M := by
  rw [euclid_isBounded_iff_isBounded_image, isBounded_iff_exists_forall_abs_le]
  simp only [Set.mem_image, WithLp.equiv_apply, forall_exists_index, and_imp]
  exact exists_congr fun M ↦ ⟨fun h x hx ↦ h x.ofLp x hx rfl, fun h _ x hx hxy ↦ hxy ▸ h x hx⟩

/-- Euclidean uniform `p` approximation under bounded `euclidWargminLower` image. -/
theorem exists_euclidVpWargminProj_subset_and_euclidWargminLower_subset_of_isBounded [Finite ι]
    (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x))
    (hbdd : Bornology.IsBounded (⋃ x ∈ euclidWargminLower Ω F, F x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, 1 ≤ p ∧ euclidVpWargminProj Ω F p ⊆ euclidWargminLower Ω F ∧
      euclidWargminLower Ω F ⊆ euclidVpEpsWargminProj Ω F ε p := by
  simp only [euclidVpWargminProj_eq_vpWargminProj, euclidWargminLower_eq_wargminLower,
    euclidVpEpsWargminProj_eq_vpEpsWargminProj]
  refine exists_vpWargminProj_subset_and_wargminLower_subset_of_isBounded
    (image_withLp_nonempty_compact hF) ?_ hε
  rwa [← Set.image_iUnion₂, ← euclidWargminLower_eq_wargminLower,
    ← euclid_isBounded_iff_isBounded_image]

/-- Euclidean exactness for finite `Ω` at `p = max 1 (Ω.ncard - 1)`. -/
theorem euclidVpWargminProj_max_one_ncard_sub_one_eq_euclidWargminLower [Finite ι] [Nonempty ι]
    (hΩ_fin : Ω.Finite) (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x)) :
    euclidVpWargminProj Ω F (max 1 (Ω.ncard - 1)) = euclidWargminLower Ω F := by
  simpa only [euclidVpWargminProj_eq_vpWargminProj, euclidWargminLower_eq_wargminLower] using
    vpWargminProj_max_one_ncard_sub_one_eq_wargminLower hΩ_fin (image_withLp_nonempty_compact hF)

/-- Euclidean exactness for finite `Ω` with `2 ≤ Ω.ncard` at `p = Ω.ncard - 1`. -/
theorem euclidVpWargminProj_ncard_sub_one_eq_euclidWargminLower [Finite ι] [Nonempty ι]
    (hΩ_fin : Ω.Finite) (hcard : 2 ≤ Ω.ncard) (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x)) :
    1 ≤ Ω.ncard - 1 ∧ euclidVpWargminProj Ω F (Ω.ncard - 1) = euclidWargminLower Ω F := by
  simpa only [euclidVpWargminProj_eq_vpWargminProj, euclidWargminLower_eq_wargminLower] using
    vpWargminProj_ncard_sub_one_eq_wargminLower hΩ_fin hcard (image_withLp_nonempty_compact hF)

/-- Euclidean exactness under uniformly bounded `euclidParetoMinimalSet` cardinality `q`. -/
theorem euclidVpWargminProj_eq_euclidWargminLower_of_euclidParetoMinimalSet_ncard_le [Finite ι]
    (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x)) {q : ℕ} (hcard : ∀ x ∈ Ω,
      (euclidParetoMinimalSet (F x)).Finite ∧ (euclidParetoMinimalSet (F x)).ncard ≤ q) :
    euclidVpWargminProj Ω F q = euclidWargminLower Ω F := by
  rw [euclidVpWargminProj_eq_vpWargminProj, euclidWargminLower_eq_wargminLower]
  exact vpWargminProj_eq_wargminLower_of_paretoMinimalSet_ncard_le
    (image_withLp_nonempty_compact hF) fun x hx ↦
      ⟨image_euclidParetoMinimalSet (F x) ▸ (hcard x hx).1.image _,
        euclidParetoMinimalSet_ncard_eq (F x) ▸ (hcard x hx).2⟩

/-- Euclidean supremum-cardinality exactness for `euclidParetoMinimalSet`. -/
theorem euclidVpWargminProj_sSup_euclidParetoMinimalSet_ncard_eq_euclidWargminLower [Finite ι]
    (hΩ_ne : Ω.Nonempty) (hF : ∀ x ∈ Ω, (F x).Nonempty ∧ IsCompact (F x)) (hbdd : ∃ M : ℕ, ∀ x ∈ Ω,
      (euclidParetoMinimalSet (F x)).Finite ∧ (euclidParetoMinimalSet (F x)).ncard ≤ M) :
    let p := sSup ((fun x ↦ (euclidParetoMinimalSet (F x)).ncard) '' Ω)
    1 ≤ p ∧ euclidVpWargminProj Ω F p = euclidWargminLower Ω F := by
  dsimp only; obtain ⟨M, hM⟩ := hbdd
  rw [show ((fun x ↦ (euclidParetoMinimalSet (F x)).ncard) '' Ω) =
      ((fun x ↦ (paretoMinimalSet ((WithLp.equiv 2 (ι → ℝ)) '' F x)).ncard) '' Ω) by
    ext n; simp [euclidParetoMinimalSet_ncard_eq],
    euclidVpWargminProj_eq_vpWargminProj, euclidWargminLower_eq_wargminLower]
  exact vpWargminProj_sSup_paretoMinimalSet_ncard_eq_wargminLower hΩ_ne
    (image_withLp_nonempty_compact hF) ⟨M, fun x hx ↦
      ⟨image_euclidParetoMinimalSet (F x) ▸ (hM x hx).1.image _,
        euclidParetoMinimalSet_ncard_eq (F x) ▸ (hM x hx).2⟩⟩
end EuclidProps
end VectorizationProperties

section SufficientVectorization
variable {X ι : Type*} [TopologicalSpace X] [FirstCountableTopology X] [Finite ι] [Nonempty ι]
private lemma exists_mem_closure_iUnion_vpWargminProj_setLowerLe_aux {Ω : Set X}
    {F : X → Set (ι → ℝ)} {C : Set (X × (ι → ℝ))} (hΩ : IsCompact Ω)
    (hF : ∀ u ∈ Ω, (F u).Nonempty ∧ IsCompact (F u)) (hbdd : Bornology.IsBounded (⋃ u ∈ Ω, F u))
    (hC_closed : IsClosed C) (hC_iff : ∀ u ∈ Ω, ∀ y : ι → ℝ, (u, y) ∈ C ↔ y ∈ F u) :
    ∀ x ∈ Ω, ∃ xBar ∈ closure (⋃ (p : ℕ) (_ : 1 ≤ p), vpWargminProj Ω F p),
      xBar ∈ Ω ∧ SetLowerLe (F xBar) (F x) := by classical
  let _ := Fintype.ofFinite ι; intro x hx
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_exists_forall_abs_le.mp hbdd; let M : ℝ := max 0 M₀
  let K : Set (ι → ℝ) := Set.univ.pi fun _ : ι ↦ Set.Icc (-M) M
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem_K : ∀ u ∈ Ω, ∀ y ∈ F u, y ∈ K := fun u hu y hy i _ ↦
    abs_le.mp ((hM₀ y (Set.mem_biUnion hu hy) i).trans (le_max_right 0 M₀))
  choose pk hpk zk hzk_mem hzk_cov using fun k : ℕ ↦
    exists_fin_linf_cover (hF x hx).1 (hF x hx).2 (one_div_pos.mpr (Nat.cast_add_one_pos k))
  have hsol : ∀ k : ℕ, ∃ uy : X × (Fin (pk k) → ι → ℝ),
      uy ∈ vpWargmin Ω F (pk k) ∧ ∀ r, uy.2 r ≤ zk k r := fun k ↦ by
    let Ck := (⋂ r : Fin (pk k), (fun uy : X × (Fin (pk k) → ι → ℝ) ↦ (uy.1, uy.2 r)) ⁻¹' C) ∩
      ⋂ (r : Fin (pk k)) (i : ι),
        (fun uy : X × (Fin (pk k) → ι → ℝ) ↦ uy.2 r i) ⁻¹' Set.Iic (zk k r i)
    have hCk : IsClosed Ck := (isClosed_iInter fun r ↦
      hC_closed.preimage (continuous_fst.prodMk ((continuous_apply r).comp continuous_snd))).inter
      (isClosed_iInter fun r ↦ isClosed_iInter fun i ↦ isClosed_Iic.preimage
        ((continuous_apply i).comp ((continuous_apply r).comp continuous_snd)))
    let Sk := (Ω ×ˢ Set.univ.pi fun _ : Fin (pk k) ↦ K) ∩ Ck
    have hSk_iff : ∀ u y, (u, y) ∈ Sk ↔ u ∈ Ω ∧ (∀ r, y r ∈ F u) ∧ ∀ r, y r ≤ zk k r := fun u y ↦ by
      simp only [Sk, Ck, Set.mem_inter_iff, Set.mem_prod, Set.mem_pi, Set.mem_univ,
        forall_true_left, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic, Pi.le_def]
      exact ⟨fun ⟨⟨hu, _⟩, hyC, hle⟩ ↦ ⟨hu, fun r ↦ (hC_iff u hu (y r)).mp (hyC r), hle⟩,
        fun ⟨hu, hy, hle⟩ ↦ ⟨⟨hu, fun r ↦ hmem_K u hu (y r) (hy r)⟩,
          fun r ↦ (hC_iff u hu (y r)).mpr (hy r), hle⟩⟩
    let Φk : X × (Fin (pk k) → ι → ℝ) → ℝ := fun uy ↦ ∑ r : Fin (pk k), ∑ i : ι, uy.2 r i
    have hΦk : Continuous Φk := continuous_finsetSum _ fun r _ ↦ continuous_finsetSum _
      fun i _ ↦ (continuous_apply i).comp ((continuous_apply r).comp continuous_snd)
    obtain ⟨⟨u₀, y₀⟩, huy₀, hmin⟩ :=
      ((hΩ.prod (isCompact_univ_pi fun _ ↦ hK_comp)).inter_right hCk).exists_isMinOn
        ⟨(x, zk k), (hSk_iff x (zk k)).mpr ⟨hx, hzk_mem k, fun _ ↦ le_rfl⟩⟩ hΦk.continuousOn
    obtain ⟨hu₀, hy₀, hle₀⟩ := (hSk_iff u₀ y₀).mp huy₀
    refine ⟨(u₀, y₀), mem_vpWargmin_iff.mpr ⟨⟨hu₀, hy₀⟩, fun ⟨u, w⟩ ⟨hu, hw⟩ hdom ↦ ?_⟩, hle₀⟩
    have hle_sum : Φk (u₀, y₀) ≤ Φk (u, w) :=
      hmin ((hSk_iff u w).mpr ⟨hu, hw, fun r i ↦ (hdom (r, i)).le.trans (hle₀ r i)⟩)
    let _ : Nonempty (Fin (pk k)) := ⟨⟨0, hpk k⟩⟩
    exact lt_irrefl _ (hle_sum.trans_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun r _ ↦ Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hdom (r, i)))
  choose uy hyk_warg hyk_le using hsol
  have hxk_Ω : ∀ k, (uy k).1 ∈ Ω := fun k ↦ (mem_vpWargmin_iff.mp (hyk_warg k)).1.1
  obtain ⟨xBar, hxBar_Ω, φ, hφ_mono, hx_tendsto⟩ := hΩ.tendsto_subseq hxk_Ω
  refine ⟨xBar, mem_closure_of_tendsto hx_tendsto (Filter.Eventually.of_forall fun m ↦
    Set.mem_iUnion₂.mpr ⟨pk (φ m), hpk (φ m), mem_vpWargminProj_iff.mpr ⟨_, hyk_warg (φ m)⟩⟩),
    hxBar_Ω, fun z hz ↦ ?_⟩; choose rm hrm using fun m : ℕ ↦ hzk_cov (φ m) z hz
  let wm : ℕ → ι → ℝ := fun m ↦ (uy (φ m)).2 (rm m)
  have hwm_F : ∀ m, wm m ∈ F (uy (φ m)).1 :=
    fun m ↦ (mem_vpWargmin_iff.mp (hyk_warg (φ m))).1.2 (rm m)
  obtain ⟨yBar, _, ψ, hψ_mono, hw_tendsto⟩ :=
    hK_comp.tendsto_subseq fun m ↦ hmem_K _ (hxk_Ω (φ m)) (wm m) (hwm_F m)
  have hpair_C : (xBar, yBar) ∈ C :=
    hC_closed.mem_of_tendsto ((hx_tendsto.comp hψ_mono.tendsto_atTop).prodMk_nhds hw_tendsto)
      (Filter.Eventually.of_forall fun j ↦ (hC_iff _ (hxk_Ω (φ (ψ j))) _).mpr (hwm_F (ψ j)))
  refine ⟨yBar, (hC_iff xBar hxBar_Ω yBar).mp hpair_C, fun i ↦ ?_⟩
  have hzero : Filter.Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((φ (ψ j) : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  refine le_of_tendsto_of_tendsto (((continuous_apply i).tendsto yBar).comp hw_tendsto)
    (by simpa only [add_zero] using (tendsto_const_nhds (x := z i)).add hzero)
    (Filter.Eventually.of_forall fun j ↦ ?_); dsimp only [Function.comp_apply]
  linarith [hyk_le (φ (ψ j)) (rm (ψ j)) i, hrm (ψ j) i,
    abs_sub_comm (z i) (zk (φ (ψ j)) (rm (ψ j)) i), le_abs_self (zk (φ (ψ j)) (rm (ψ j)) i - z i)]

/-- **Sufficient vectorization and image-space closure property** (restricted-graph form). -/
theorem exists_mem_closure_iUnion_vpWargminProj_setLowerLe {Ω : Set X} {F : X → Set (ι → ℝ)}
    (hΩ : IsCompact Ω) (hF : ∀ u ∈ Ω, (F u).Nonempty ∧ IsCompact (F u))
    (hbdd : Bornology.IsBounded (⋃ u ∈ Ω, F u))
    (hclosed : IsClosed {uy : X × (ι → ℝ) | uy.1 ∈ Ω ∧ uy.2 ∈ F uy.1}) :
    ∀ x ∈ Ω, ∃ xBar ∈ closure (⋃ (p : ℕ) (_ : 1 ≤ p), vpWargminProj Ω F p),
      xBar ∈ Ω ∧ SetLowerLe (F xBar) (F x) :=
  exists_mem_closure_iUnion_vpWargminProj_setLowerLe_aux hΩ hF hbdd hclosed
    fun _ hu _ ↦ ⟨fun h ↦ h.2, fun hy ↦ ⟨hu, hy⟩⟩

/-- **Sufficient vectorization and image-space closure property** (full-graph form). -/
theorem exists_mem_closure_iUnion_vpWargminProj_setLowerLe_of_isClosed_graph {Ω : Set X}
    {F : X → Set (ι → ℝ)} (hΩ : IsCompact Ω) (hF : ∀ u ∈ Ω, (F u).Nonempty ∧ IsCompact (F u))
    (hbdd : Bornology.IsBounded (⋃ u ∈ Ω, F u))
    (hclosed : IsClosed {uy : X × (ι → ℝ) | uy.2 ∈ F uy.1}) :
    ∀ x ∈ Ω, ∃ xBar ∈ closure (⋃ (p : ℕ) (_ : 1 ≤ p), vpWargminProj Ω F p),
      xBar ∈ Ω ∧ SetLowerLe (F xBar) (F x) :=
  exists_mem_closure_iUnion_vpWargminProj_setLowerLe_aux hΩ hF hbdd hclosed fun _ _ _ ↦ Iff.rfl

private lemma exists_mem_closure_iUnion_euclidVpWargminProj_aux {Ω : Set X}
    {F : X → Set (EuclideanSpace ℝ ι)} {C : Set (X × EuclideanSpace ℝ ι)} (hΩ : IsCompact Ω)
    (hF : ∀ u ∈ Ω, (F u).Nonempty ∧ IsCompact (F u)) (hbdd : Bornology.IsBounded (⋃ u ∈ Ω, F u))
    (hC_closed : IsClosed C) (hC_iff : ∀ u ∈ Ω, ∀ y : EuclideanSpace ℝ ι, (u, y) ∈ C ↔ y ∈ F u) :
    ∀ x ∈ Ω, ∃ xBar ∈ closure (⋃ (p : ℕ) (_ : 1 ≤ p), euclidVpWargminProj Ω F p),
      xBar ∈ Ω ∧ euclidSetLowerLe (F xBar) (F x) := by
  let e := PiLp.homeomorph 2 fun _ : ι ↦ ℝ
  simp only [euclidVpWargminProj_eq_vpWargminProj, euclidSetLowerLe_iff_setLowerLe_image]
  refine exists_mem_closure_iUnion_vpWargminProj_setLowerLe_aux hΩ
    (image_withLp_nonempty_compact hF)
    (by rwa [← Set.image_iUnion₂, ← euclid_isBounded_iff_isBounded_image])
    (hC_closed.preimage (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
    fun u hu y ↦ ?_; simp only [Set.mem_preimage, hC_iff u hu, Set.mem_image]
  exact ⟨fun hy ↦ ⟨_, hy, e.apply_symm_apply y⟩, fun ⟨z, hz, hzy⟩ ↦ hzy ▸ e.symm_apply_apply z ▸ hz⟩

/-- Euclidean sufficient vectorization and image-space closure property (restricted-graph form). -/
theorem exists_mem_closure_iUnion_euclidVpWargminProj_euclidSetLowerLe {Ω : Set X}
    {F : X → Set (EuclideanSpace ℝ ι)} (hΩ : IsCompact Ω)
    (hF : ∀ u ∈ Ω, (F u).Nonempty ∧ IsCompact (F u)) (hbdd : Bornology.IsBounded (⋃ u ∈ Ω, F u))
    (hclosed : IsClosed {uy : X × EuclideanSpace ℝ ι | uy.1 ∈ Ω ∧ uy.2 ∈ F uy.1}) :
    ∀ x ∈ Ω, ∃ xBar ∈ closure (⋃ (p : ℕ) (_ : 1 ≤ p), euclidVpWargminProj Ω F p),
      xBar ∈ Ω ∧ euclidSetLowerLe (F xBar) (F x) :=
  exists_mem_closure_iUnion_euclidVpWargminProj_aux hΩ hF hbdd hclosed
    fun _ hu _ ↦ ⟨fun h ↦ h.2, fun hy ↦ ⟨hu, hy⟩⟩

/-- Euclidean sufficient vectorization and image-space closure property (full-graph form). -/
theorem exists_mem_closure_iUnion_euclidVpWargminProj_euclidSetLowerLe_of_isClosed_graph {Ω : Set X}
    {F : X → Set (EuclideanSpace ℝ ι)} (hΩ : IsCompact Ω)
    (hF : ∀ u ∈ Ω, (F u).Nonempty ∧ IsCompact (F u)) (hbdd : Bornology.IsBounded (⋃ u ∈ Ω, F u))
    (hclosed : IsClosed {uy : X × EuclideanSpace ℝ ι | uy.2 ∈ F uy.1}) :
    ∀ x ∈ Ω, ∃ xBar ∈ closure (⋃ (p : ℕ) (_ : 1 ≤ p), euclidVpWargminProj Ω F p),
      xBar ∈ Ω ∧ euclidSetLowerLe (F xBar) (F x) :=
  exists_mem_closure_iUnion_euclidVpWargminProj_aux hΩ hF hbdd hclosed fun _ _ _ ↦ Iff.rfl
end SufficientVectorization
section SeparationWitnesses
/-- **Vectorization separation (`p = 1` vs `p = 2`) and `ε = 1` threshold** on `Ω₁ = {0, 1, 2}`. -/
theorem exists_vpWargminProj_one_ssubset_two_eq_wargminLower :
    ∃ F₁ : ℝ → Set (Fin 2 → ℝ), let Ω₁ : Set ℝ := {0, 1, 2}
      (∀ x ∈ Ω₁, (F₁ x).Nonempty ∧ IsCompact (F₁ x)) ∧ vpWargminProj Ω₁ F₁ 1 = {1, 2} ∧
        vpWargminProj Ω₁ F₁ 2 = Ω₁ ∧ wargminLower Ω₁ F₁ = Ω₁ ∧
        vpWargminProj Ω₁ F₁ 1 ⊂ vpWargminProj Ω₁ F₁ 2 ∧
        (∀ ε < 1, (0 : ℝ) ∉ vpEpsWargminProj Ω₁ F₁ ε 1) ∧
        (∀ ε ≥ 1, (0 : ℝ) ∈ vpEpsWargminProj Ω₁ F₁ ε 1) := by
  let Ω₁ : Set ℝ := {0, 1, 2}; let F₁ : ℝ → Set (Fin 2 → ℝ) := fun x ↦
    if x = 0 then {![0, 2], ![2, 0]} else if x = 1 then {![-1, 1]} else {![1, -1]}
  have hF₁0 : F₁ 0 = {![0, 2], ![2, 0]} := by dsimp [F₁]; norm_num
  have hF₁1 : F₁ 1 = {![-1, 1]} := by dsimp [F₁]; norm_num
  have hF₁2 : F₁ 2 = {![1, -1]} := by dsimp [F₁]; norm_num
  have hF₁ : ∀ x ∈ Ω₁, (F₁ x).Nonempty ∧ IsCompact (F₁ x) := by
    rintro x (rfl | rfl | rfl)
    exacts [hF₁0 ▸ ⟨⟨![0, 2], by simp⟩, ((Set.finite_singleton _).insert _).isCompact⟩,
      hF₁1 ▸ ⟨⟨![-1, 1], rfl⟩, isCompact_singleton⟩, hF₁2 ▸ ⟨⟨![1, -1], rfl⟩, isCompact_singleton⟩]
  have hlb : ∀ x ∈ Ω₁, ∀ v ∈ F₁ x, -1 ≤ v 0 ∧ -1 ≤ v 1 := by
    rintro x (rfl | rfl | rfl) v hv
    · rw [hF₁0] at hv; rcases hv with rfl | rfl <;> norm_num
    all_goals simp only [hF₁1, hF₁2, Set.mem_singleton_iff] at hv; subst hv; norm_num
  have h1_vp1 : (1 : ℝ) ∈ vpWargminProj Ω₁ F₁ 1 := ⟨fun _ ↦ ![-1, 1], ⟨⟨by simp [Ω₁],
    fun _ ↦ by rw [hF₁1]; rfl⟩, fun ⟨x, y⟩ ⟨hx, hy⟩ hdom ↦ by
      have h0 := hdom (0, 0); dsimp [vpObj] at h0; linarith [(hlb x hx (y 0) (hy 0)).1]⟩⟩
  have h2_vp1 : (2 : ℝ) ∈ vpWargminProj Ω₁ F₁ 1 := ⟨fun _ ↦ ![1, -1], ⟨⟨by simp [Ω₁],
    fun _ ↦ by rw [hF₁2]; rfl⟩, fun ⟨x, y⟩ ⟨hx, hy⟩ hdom ↦ by
      have h1 := hdom (0, 1); dsimp [vpObj] at h1; linarith [(hlb x hx (y 0) (hy 0)).2]⟩⟩
  have h0_warg : (0 : ℝ) ∈ wargminLower Ω₁ F₁ := ⟨by simp [Ω₁], fun x hx hlt ↦ by
    rcases hx with rfl | rfl | rfl
    · exact SetLowerLt.irrefl (hF₁ 0 (by simp [Ω₁])).2 (hF₁ 0 (by simp [Ω₁])).1 hlt
    · obtain ⟨a, ha, hdom⟩ := hlt ![2, 0] (by simp [hF₁0])
      rw [hF₁1] at ha; subst ha; have h1 := hdom 1; norm_num at h1
    · obtain ⟨a, ha, hdom⟩ := hlt ![0, 2] (by simp [hF₁0])
      rw [hF₁2] at ha; subst ha; have h0 := hdom 0; norm_num at h0⟩
  have hwarg : wargminLower Ω₁ F₁ = Ω₁ := Set.Subset.antisymm (wargminLower_subset Ω₁ F₁) <| by
    rintro x (rfl | rfl | rfl); exacts [h0_warg, vpWargminProj_subset_wargminLower Ω₁ F₁ 1 h1_vp1,
      vpWargminProj_subset_wargminLower Ω₁ F₁ 1 h2_vp1]
  have h0_not_eps : ∀ ε < 1, (0 : ℝ) ∉ vpEpsWargminProj Ω₁ F₁ ε 1 := by
    rintro ε hε ⟨yBar, ⟨⟨_, hyBar⟩, hnd⟩⟩
    rcases (by simpa [hF₁0] using hyBar 0 : yBar 0 = ![0, 2] ∨ yBar 0 = ![2, 0]) with h | h
    · refine hnd (1, fun _ ↦ ![-1, 1]) ⟨by simp [Ω₁], fun _ ↦ by rw [hF₁1]; rfl⟩ fun ⟨r, i⟩ ↦ ?_
      fin_cases r; fin_cases i <;> dsimp [vpObj] <;> rw [h] <;> norm_num <;> linarith
    · refine hnd (2, fun _ ↦ ![1, -1]) ⟨by simp [Ω₁], fun _ ↦ by rw [hF₁2]; rfl⟩ fun ⟨r, i⟩ ↦ ?_
      fin_cases r; fin_cases i <;> dsimp [vpObj] <;> rw [h] <;> norm_num <;> linarith
  have h0_eps : ∀ ε ≥ 1, (0 : ℝ) ∈ vpEpsWargminProj Ω₁ F₁ ε 1 := fun ε hε ↦
    ⟨fun _ ↦ ![0, 2], ⟨⟨by simp [Ω₁], fun _ ↦ by rw [hF₁0]; simp⟩, fun ⟨x, y⟩ ⟨hx, hy⟩ hdom ↦ by
      have h0 := hdom (0, 0); dsimp [vpObj] at h0; linarith [(hlb x hx (y 0) (hy 0)).1]⟩⟩
  have hvp1 : vpWargminProj Ω₁ F₁ 1 = {1, 2} := Set.Subset.antisymm
    (fun x hx ↦ by rcases vpWargminProj_subset Ω₁ F₁ 1 hx with rfl | rfl | rfl; exacts
      [(h0_not_eps 0 zero_lt_one hx).elim, by simp, by simp])
    fun x hx ↦ by rcases hx with rfl | rfl; exacts [h1_vp1, h2_vp1]
  have hncard : Ω₁.ncard = 3 := by dsimp [Ω₁]; rw [Set.ncard_insert_of_notMem (by norm_num),
    Set.ncard_insert_of_notMem (by norm_num), Set.ncard_singleton]
  have hvp2 : vpWargminProj Ω₁ F₁ 2 = Ω₁ := by
    have h := vpWargminProj_max_one_ncard_sub_one_eq_wargminLower
      (((Set.finite_singleton 2).insert 1).insert 0) hF₁; rwa [hncard, hwarg] at h
  refine ⟨F₁, hF₁, hvp1, hvp2, hwarg, hvp1.symm ▸ hvp2.symm ▸ ⟨fun x hx ↦ ?_, fun h ↦ ?_⟩,
    h0_not_eps, h0_eps⟩
  · rcases hx with rfl | rfl <;> simp [Ω₁]
  · have h0 : (0 : ℝ) ∈ ({1, 2} : Set ℝ) := h (by simp [Ω₁]); norm_num at h0

/-- **Infinite Pareto front strict inclusion**: on `Ω₂ = [0, 1]`, `(⋃ p ≥ 1, vpWargminProj Ω₂ F₂ p)`
equals `(0, 1] ⊂ [0, 1] = wargminLower Ω₂ F₂ = closure (⋃ p ≥ 1, vpWargminProj Ω₂ F₂ p)`. -/
theorem exists_iUnion_vpWargminProj_ssubset_wargminLower :
    ∃ F₂ : ℝ → Set (Fin 2 → ℝ), let Ω₂ : Set ℝ := Set.Icc 0 1
      (∀ x ∈ Ω₂, (F₂ x).Nonempty ∧ IsCompact (F₂ x)) ∧
        (∀ p ≥ 1, vpWargminProj Ω₂ F₂ p = Set.Ioc 0 1) ∧
        (⋃ (p : ℕ) (_ : 1 ≤ p), vpWargminProj Ω₂ F₂ p) = Set.Ioc 0 1 ∧ wargminLower Ω₂ F₂ = Ω₂ ∧
        (⋃ (p : ℕ) (_ : 1 ≤ p), vpWargminProj Ω₂ F₂ p) ⊂ wargminLower Ω₂ F₂ ∧
        closure (⋃ (p : ℕ) (_ : 1 ≤ p), vpWargminProj Ω₂ F₂ p) = wargminLower Ω₂ F₂ := by classical
  let Ω₂ : Set ℝ := Set.Icc 0 1; let seg : ℝ → Fin 2 → ℝ := fun t ↦ ![t, -t]
  let F₂ : ℝ → Set (Fin 2 → ℝ) := fun x ↦
    if x = 0 then seg '' Set.Icc 0 1 else {![-1, -x], ![x, -2]}
  have hF₂ : ∀ x ∈ Ω₂, (F₂ x).Nonempty ∧ IsCompact (F₂ x) := fun x _ ↦ by
    by_cases hx0 : x = 0
    · subst hx0; simp only [F₂, ↓reduceIte]; exact ⟨⟨seg 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
        isCompact_Icc.image (continuous_pi fun i ↦ by
          fin_cases i; exacts [continuous_id', continuous_id'.neg])⟩
    · simp only [F₂, hx0, ↓reduceIte]
      exact ⟨⟨![-1, -x], by simp⟩, ((Set.finite_singleton _).insert _).isCompact⟩
  have h_lb : ∀ u ∈ Ω₂, ∀ v ∈ F₂ u, -1 ≤ v 0 := fun u ⟨hu0, _⟩ v hv ↦ by
    by_cases hu : u = 0
    · subst hu; obtain ⟨t, ⟨ht0, _⟩, rfl⟩ := (by simpa [F₂] using hv : ∃ t ∈ Set.Icc 0 1, seg t = v)
      dsimp [seg]; linarith
    · simp only [F₂, hu, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl <;> dsimp <;> linarith
  have hIoc_vp1 : Set.Ioc 0 1 ⊆ vpWargminProj Ω₂ F₂ 1 := fun x ⟨hx0, hx1⟩ ↦
    ⟨fun _ ↦ ![-1, -x], ⟨⟨⟨hx0.le, hx1⟩, fun _ ↦ by simp [F₂, ne_of_gt hx0]⟩,
      fun ⟨u, y⟩ ⟨hu, hy⟩ hdom ↦ by
        have h0 := hdom (0, 0); dsimp [vpObj] at h0; linarith [h_lb u hu (y 0) (hy 0)]⟩⟩
  have h0_warg : (0 : ℝ) ∈ wargminLower Ω₂ F₂ := ⟨⟨le_rfl, zero_le_one⟩, fun u hu hlt ↦ by
    by_cases hu0 : u = 0
    · subst hu0
      exact SetLowerLt.irrefl (hF₂ 0 ⟨le_rfl, zero_le_one⟩).2 (hF₂ 0 ⟨le_rfl, zero_le_one⟩).1 hlt
    · obtain ⟨a, ha, hdom⟩ := hlt (seg u) (by simp only [F₂, ↓reduceIte]; exact ⟨u, hu, rfl⟩)
      simp only [F₂, hu0, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl <;> [have h := hdom 1; have h := hdom 0] <;> dsimp [seg] at h <;>
        linarith⟩
  have hwarg : wargminLower Ω₂ F₂ = Ω₂ := Set.Subset.antisymm (wargminLower_subset Ω₂ F₂)
    fun x hx ↦ if hx0 : x = 0 then hx0 ▸ h0_warg else vpWargminProj_subset_wargminLower Ω₂ F₂ 1
      (hIoc_vp1 ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩)
  have h0_not_vpp : ∀ p ≥ 1, (0 : ℝ) ∉ vpWargminProj Ω₂ F₂ p := fun p _ h0mem ↦ by
    obtain ⟨yBar, hyBar⟩ := mem_vpWargminProj_iff.mp h0mem
    rw [mem_vpWargmin_iff_not_setLowerLt] at hyBar; obtain ⟨_, hyBar_mem, hnd⟩ := hyBar
    choose t ht_mem ht_eq using fun r : Fin p ↦ (by simpa [F₂] using hyBar_mem r :
      ∃ t ∈ Set.Icc (0 : ℝ) 1, seg t = yBar r)
    obtain ⟨u, hu_Ioc, hu_not_range⟩ :=
      ((Set.Ioc_infinite (zero_lt_one' ℝ)).sdiff (Set.finite_range t)).nonempty
    refine hnd u ⟨hu_Ioc.1.le, hu_Ioc.2⟩ (setLowerLt_iff.mpr fun _ ⟨r, hr⟩ ↦ ?_)
    rw [← hr, ← ht_eq r]
    rcases lt_or_gt_of_ne (fun h : u = t r ↦ hu_not_range ⟨r, h.symm⟩) with hlt | hgt
    · exact ⟨![u, -2], by simp [F₂, ne_of_gt hu_Ioc.1],
        fun i ↦ by fin_cases i <;> dsimp [seg] <;> linarith [(ht_mem r).2]⟩
    · exact ⟨![-1, -u], by simp [F₂, ne_of_gt hu_Ioc.1],
        fun i ↦ by fin_cases i <;> dsimp [seg] <;> linarith [(ht_mem r).1]⟩
  have hvpp : ∀ p ≥ 1, vpWargminProj Ω₂ F₂ p = Set.Ioc 0 1 := fun p hp ↦ Set.Subset.antisymm
    (fun x hx ↦ ⟨lt_of_le_of_ne (vpWargminProj_subset Ω₂ F₂ p hx).1
      (Ne.symm fun h0 ↦ h0_not_vpp p hp (h0 ▸ hx)), (vpWargminProj_subset Ω₂ F₂ p hx).2⟩)
    (hIoc_vp1.trans (vpWargminProj_mono le_rfl hp))
  have hunion : (⋃ (p : ℕ) (_ : 1 ≤ p), vpWargminProj Ω₂ F₂ p) = Set.Ioc 0 1 :=
    Set.Subset.antisymm (Set.iUnion₂_subset fun p hp ↦ (hvpp p hp).le) fun x hx ↦
      Set.mem_iUnion₂.mpr ⟨1, le_rfl, (hvpp 1 le_rfl).symm ▸ hx⟩
  refine ⟨F₂, hF₂, hvpp, hunion, hwarg, ?_, by rw [hunion, hwarg, closure_Ioc (zero_ne_one' ℝ)]⟩
  rw [hunion, hwarg]; exact ⟨Set.Ioc_subset_Icc_self, fun h ↦ (h ⟨le_rfl, zero_le_one⟩).1.ne rfl⟩

/-- **Singleton `Ω` sharpness witnesses** on `Ω₃ = {0}` with `F₃ 0 = {![0, 0], ![1, 1]}`. -/
theorem exists_singleton_vpWargminProj_zero_ne_one_eq_wargminLower :
    ∃ F₃ : ℝ → Set (Fin 2 → ℝ), let Ω₃ : Set ℝ := {0}
      (∀ x ∈ Ω₃, (F₃ x).Nonempty ∧ IsCompact (F₃ x)) ∧
        wargminLower Ω₃ F₃ = {0} ∧ vpWargminProj Ω₃ F₃ 1 = {0} ∧ vpWargminProj Ω₃ F₃ 0 = ∅ ∧
        vpWargminProj Ω₃ F₃ 0 ≠ wargminLower Ω₃ F₃ ∧
        ((0 : ℝ), fun _ : Fin 1 ↦ (![0, 0] : Fin 2 → ℝ)) ∈ vpWargmin Ω₃ F₃ 1 ∧
        (![1, 1] : Fin 2 → ℝ) ∈ F₃ 0 ∧
        ((0 : ℝ), fun _ : Fin 1 ↦ (![1, 1] : Fin 2 → ℝ)) ∉ vpWargmin Ω₃ F₃ 1 := by
  let Ω₃ : Set ℝ := {0}; let F₃ : ℝ → Set (Fin 2 → ℝ) := fun _ ↦ {![0, 0], ![1, 1]}
  have hF₃ : ∀ x ∈ Ω₃, (F₃ x).Nonempty ∧ IsCompact (F₃ x) :=
    fun _ _ ↦ ⟨⟨![0, 0], by simp [F₃]⟩, ((Set.finite_singleton _).insert _).isCompact⟩
  have h0_pair : ((0 : ℝ), fun _ : Fin 1 ↦ (![0, 0] : Fin 2 → ℝ)) ∈ vpWargmin Ω₃ F₃ 1 :=
    mem_vpWargmin_iff.mpr ⟨⟨rfl, fun _ ↦ by simp [F₃]⟩, fun ⟨x, y⟩ ⟨_, hy⟩ hdom ↦ by
      have h0 := hdom (0, 0); have hy0 := hy 0
      simp only [F₃, Set.mem_insert_iff, Set.mem_singleton_iff] at hy0
      rcases hy0 with h | h <;> [have hc := congr_fun h 0; have hc := congr_fun h 0] <;>
        dsimp [vpObj] at hc h0 <;> linarith⟩
  have hvp1 : vpWargminProj Ω₃ F₃ 1 = {0} := Set.Subset.antisymm (vpWargminProj_subset Ω₃ F₃ 1)
    fun x hx ↦ hx.symm ▸ mem_vpWargminProj_iff.mpr ⟨_, h0_pair⟩
  have hwarg : wargminLower Ω₃ F₃ = {0} := Set.Subset.antisymm (wargminLower_subset Ω₃ F₃)
    (hvp1 ▸ vpWargminProj_subset_wargminLower Ω₃ F₃ 1)
  refine ⟨F₃, hF₃, hwarg, hvp1, vpWargminProj_zero_eq_empty Ω₃ F₃,
    by rw [vpWargminProj_zero_eq_empty, hwarg]; exact (Set.singleton_nonempty 0).ne_empty.symm,
    h0_pair, by simp [F₃], fun h11 ↦ (mem_vpWargmin_iff.mp h11).2 (0, fun _ ↦ ![0, 0])
      ⟨rfl, fun _ ↦ by simp [F₃]⟩ fun ⟨r, i⟩ ↦ by fin_cases r; fin_cases i <;> norm_num [vpObj]⟩
end SeparationWitnesses

end SetOptimization
