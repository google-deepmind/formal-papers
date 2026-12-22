module

public import PaperLib.Geometry.DiscreteConformal.HyperbolicDegen

/-!
# Continuous Angle Extension, Boundary Blowup, and Asymptotic Decay of Hyperbolic Triangles

Establishes the boundary blowup of the hyperbolic single-triangle angle Jacobian along each active
degeneration frontier $\partial V_i \cap U_\varepsilon$, constructs Xu's continuous angle extension
`hyperAngleExt` on $U_\varepsilon = \{u \mid \mathrm{HyperParamValid}\,\varepsilon\,u\}$ (and
`hyperAngleExtF` on $\mathbb{R}^3$), proves Xu's general-$\varepsilon$ edge-cosine comparability
and asymptotic inner-angle decay as $f_i \to +\infty$, and provides concrete frontier and
admissible witnesses.

## Main declarations

- `DiscreteConformal.hyperUDom`, `DiscreteConformal.hyperBasepoint`, `DiscreteConformal.hyperUAdm`,
  `DiscreteConformal.hyperCoordHomeomorph`, `DiscreteConformal.mem_interior_hyperDegenRegion_iff`,
  `DiscreteConformal.mem_frontier_hyperDegenRegion_iff`,
  `DiscreteConformal.mem_interior_hyperDegenRegionF_iff`,
  `DiscreteConformal.mem_frontier_hyperDegenRegionF_iff`,
  `DiscreteConformal.hyperUOfF_mem_frontier_hyperDegenRegion_iff`.
- `DiscreteConformal.hyperEdgeWeightNum_pos_on_frontier_degen`,
  `DiscreteConformal.tendsto_hyperEdgeWeight_atTop_of_frontier`,
  `DiscreteConformal.tendsto_hyperTriJacobian_offDiag_atBot_of_frontier`,
  `DiscreteConformal.tendsto_hyperTriJacobian_diag_atTop_of_frontier`,
  `DiscreteConformal.tendsto_hyperTriJacobian_offDiag_atBot_of_frontierF`,
  `DiscreteConformal.tendsto_hyperTriJacobian_diag_atTop_of_frontierF`.
- `DiscreteConformal.hyperAngleExt`, `DiscreteConformal.hyperAngleExtF`,
  `DiscreteConformal.continuousOn_hyperAngleExt`, `DiscreteConformal.continuous_hyperAngleExtF`,
  `DiscreteConformal.hyperAngleExt_sum_le_pi`, `DiscreteConformal.hyperAngleExt_sum_lt_pi_iff`.
- `DiscreteConformal.hyperCoshLowerConst`, `DiscreteConformal.hyperCoshEdgeLen_ge_mul_add`,
  `DiscreteConformal.hyperCoshEdgeLen_le_one_add_abs_mul`,
  `DiscreteConformal.exists_hyperAngle_lt_of_large_f`,
  `DiscreteConformal.exists_hyperAngleExtF_lt_of_large_f`,
  `DiscreteConformal.exists_hyperAngleExt_lt_of_near_zero`.
- `DiscreteConformal.mem_frontier_and_hyperAngleExt_vertexScaling_witness`.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace DiscreteConformal

/-! ### Hyperbolic Parameter Domain, Canonical Basepoint, and Degeneration Frontiers -/

/-- Open convex domain $U_\varepsilon = \{u : \mathrm{Fin}\,3 \to \mathbb{R} \mid
\mathrm{HyperParamValid}\,\varepsilon\,u\}$ of generalized hyperbolic conformal factors. -/
def hyperUDom (ε : Fin 3 → ℝ) : Set (Fin 3 → ℝ) := {u | HyperParamValid ε u}

lemma hyperUDom_def (ε : Fin 3 → ℝ) : hyperUDom ε = {u | HyperParamValid ε u} := rfl

@[simp, grind =] lemma mem_hyperUDom_iff {ε u : Fin 3 → ℝ} :
    u ∈ hyperUDom ε ↔ HyperParamValid ε u := Iff.rfl

/-- Open admissible subset $\Omega_u^H = \{u : \mathrm{Fin}\,3 \to \mathbb{R} \mid
\mathrm{IsHyperTriAdmissible}\,\varepsilon\,\eta\,u\} \subseteq U_\varepsilon$. -/
def hyperUAdm (ε η : Fin 3 → ℝ) : Set (Fin 3 → ℝ) := {u | IsHyperTriAdmissible ε η u}

lemma hyperUAdm_def (ε η : Fin 3 → ℝ) : hyperUAdm ε η = {u | IsHyperTriAdmissible ε η u} := rfl

@[simp, grind =] lemma mem_hyperUAdm_iff {ε η u : Fin 3 → ℝ} :
    u ∈ hyperUAdm ε η ↔ IsHyperTriAdmissible ε η u := Iff.rfl

lemma hyperUAdm_subset_hyperUDom (ε η : Fin 3 → ℝ) : hyperUAdm ε η ⊆ hyperUDom ε :=
  fun _ hu ↦ hu.1

lemma isOpen_hyperUDom (ε : Fin 3 → ℝ) : IsOpen (hyperUDom ε) := isOpen_hyperParamValid ε

lemma convex_hyperUDom (ε : Fin 3 → ℝ) : Convex ℝ (hyperUDom ε) := by
  intro x hx y hy a b ha hb hab i hi; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy i hi
  · linarith [mul_neg_of_pos_of_neg ha' (hx i hi), mul_nonpos_of_nonneg_of_nonpos hb (hy i hi).le]

/-- Canonical basepoint $u_{\mathrm{base}}(\varepsilon)_a = \mathrm{hyperUOfF}(\varepsilon_a, 0)$ in
`hyperUDom ε` corresponding to $f = 0 \in \mathbb{R}^3$. -/
noncomputable def hyperBasepoint (ε : Fin 3 → ℝ) : Fin 3 → ℝ := fun a ↦ hyperUOfF (ε a) 0

lemma hyperBasepoint_def (ε : Fin 3 → ℝ) : hyperBasepoint ε = fun a ↦ hyperUOfF (ε a) 0 := rfl

@[simp, grind =] lemma hyperBasepoint_apply (ε : Fin 3 → ℝ) (a : Fin 3) :
    hyperBasepoint ε a = hyperUOfF (ε a) 0 := rfl

lemma hyperBasepoint_mem_hyperUDom (ε : Fin 3 → ℝ) : hyperBasepoint ε ∈ hyperUDom ε :=
  hyperParamValid_hyperUOfF ε 0

@[simp, grind =] lemma hyperBasepoint_comp_perm (ε : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    hyperBasepoint (ε ∘ σ) = hyperBasepoint ε ∘ σ := rfl

private def homeoPerm (σ : Equiv.Perm (Fin 3)) : Homeomorph (Fin 3 → ℝ) (Fin 3 → ℝ) where
  toFun u := u ∘ σ; invFun u := u ∘ σ.symm
  left_inv u := by ext i; simp
  right_inv u := by ext i; simp
  continuous_toFun := continuous_pi fun i ↦ continuous_apply (σ i)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (σ.symm i)

/-- Coordinate homeomorphism $\Phi_\varepsilon : \mathbb{R}^3 \simeq_{\mathrm{top}} U_\varepsilon$
mapping $f \mapsto (\mathrm{hyperUOfF}(\varepsilon_a, f_a))_a$ when $\varepsilon \in \{0, 1\}^3$. -/
noncomputable def hyperCoordHomeomorph {ε : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1) :
    Homeomorph (Fin 3 → ℝ) (hyperUDom ε) where
  toFun f := ⟨fun a ↦ hyperUOfF (ε a) (f a), hyperParamValid_hyperUOfF ε f⟩
  invFun u := fun a ↦ hyperFOfU (ε a) (u.val a)
  left_inv f := funext fun a ↦ hyperFOfU_hyperUOfF (hε a) (f a)
  right_inv u := Subtype.ext (funext fun a ↦ hyperUOfF_hyperFOfU (hε a) (u.property a))
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun a ↦ (contDiff_hyperUOfF (ε a)).continuous.comp (continuous_apply a)) _
  continuous_invFun := continuous_pi fun a ↦
    (contDiffOn_hyperFOfU (hε a)).continuousOn.comp_continuous
      ((continuous_apply a).comp continuous_subtypeVal) fun u ↦ u.property a

@[simp, grind =] lemma hyperCoordHomeomorph_apply {ε : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1)
    (f : Fin 3 → ℝ) (a : Fin 3) :
    ((hyperCoordHomeomorph hε f : hyperUDom ε) : Fin 3 → ℝ) a = hyperUOfF (ε a) (f a) := rfl

@[simp, grind =] lemma hyperCoordHomeomorph_symm_apply {ε : Fin 3 → ℝ}
    (hε : ∀ a, ε a = 0 ∨ ε a = 1) (u : hyperUDom ε) (a : Fin 3) :
    (hyperCoordHomeomorph hε).symm u a = hyperFOfU (ε a) (u.val a) := rfl

/-- Relative complement `hyperUDom ε \ hyperDegenRegion ε η q` is open in `Fin 3 → ℝ`. -/
lemma isOpen_hyperUDom_sdiff_degenRegion {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (q : Fin 3) : IsOpen (hyperUDom ε \ hyperDegenRegion ε η q) := by
  rw [isOpen_iff_mem_nhds]; rintro u ⟨hu, hnu⟩
  have hlt : hyperEdgeLen ε η u q <
      hyperEdgeLen ε η u (triNext q) + hyperEdgeLen ε η u (triPrev q) :=
    not_le.mp fun hle ↦ hnu ⟨hu, hle⟩
  have hc_q := (continuousOn_hyperEdgeLen h q).continuousAt ((isOpen_hyperUDom ε).mem_nhds hu)
  have hc_sum := ((continuousOn_hyperEdgeLen h (triNext q)).add
    (continuousOn_hyperEdgeLen h (triPrev q))).continuousAt ((isOpen_hyperUDom ε).mem_nhds hu)
  filter_upwards [(isOpen_hyperUDom ε).mem_nhds hu,
    (hc_q.prodMk_nhds hc_sum).eventually ((isOpen_lt continuous_fst continuous_snd).mem_nhds hlt)]
    with v hv1 hv2 using ⟨hv1, fun hm ↦ not_le_of_gt hv2 hm.2⟩

private lemma closure_inter_hyperUDom_hyperDegenRegion {ε η : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (q : Fin 3) :
    closure (hyperDegenRegion ε η q) ∩ hyperUDom ε = hyperDegenRegion ε η q := by
  ext u; simp only [mem_inter_iff, mem_hyperUDom_iff]
  refine ⟨fun ⟨hu_cl, hu⟩ ↦ ?_, fun hm ↦ ⟨subset_closure hm, hm.1⟩⟩
  by_contra hnu
  obtain ⟨v, hv_out, hv_in⟩ :=
    mem_closure_iff.mp hu_cl _ (isOpen_hyperUDom_sdiff_degenRegion h q) ⟨hu, hnu⟩
  exact hv_out.2 hv_in

/-- Under `HyperTriStructCond ε η`, any valid non-admissible point `u ∈ hyperUDom ε` lies in an
active degeneration region `hyperDegenRegion ε η q` with `q ∈ hyperDegenIdx ε η`. -/
lemma exists_mem_hyperDegenRegion_of_not_admissible {ε η u : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hu : HyperParamValid ε u)
    (hadm : ¬ IsHyperTriAdmissible ε η u) :
    ∃ q ∈ hyperDegenIdx ε η, u ∈ hyperDegenRegion ε η q := by
  have hm : u ∈ {w | HyperParamValid ε w} \ {w | IsHyperTriAdmissible ε η w} := ⟨hu, hadm⟩
  rw [hyperParamValid_diff_hyperTriAdmissible h] at hm
  simpa only [mem_iUnion, exists_prop] using hm

private lemma tendsto_update_hyperUOfF_add {ε u : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1)
    (hu : HyperParamValid ε u) (q : Fin 3) :
    Tendsto (fun n : ℕ ↦
        Function.update u q (hyperUOfF (ε q) (hyperFOfU (ε q) (u q) + 1 / ((n : ℝ) + 1))))
      atTop (𝓝 u) := by
  refine tendsto_pi_nhds.mpr fun a ↦ ?_
  by_cases ha : a = q
  · subst ha; simp only [Function.update_self]
    have ht : Tendsto (fun n : ℕ ↦ hyperFOfU (ε a) (u a) + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (hyperFOfU (ε a) (u a) + 0)) := tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at ht
    exact (((contDiff_hyperUOfF (ε a)).continuous.tendsto _).comp ht).trans
      (by rw [hyperUOfF_hyperFOfU (hε a) (hu a)])
  · simp [Function.update_of_ne ha]

private lemma hyperUOfF_add_pos_gt {ε : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1)
    {u : Fin 3 → ℝ} (hu : HyperParamValid ε u) (q : Fin 3) (n : ℕ) :
    u q < hyperUOfF (ε q) (hyperFOfU (ε q) (u q) + 1 / ((n : ℝ) + 1)) := by
  conv_lhs => rw [← hyperUOfF_hyperFOfU (hε q) (hu q)]
  exact strictMono_hyperUOfF (hε q) (lt_add_of_pos_right _ (by positivity))

/-- Under `HyperTriStructCond ε η` and `0 < hyperDegenCoeff ε η q`, a valid point
`u ∈ hyperUDom ε` lies in `interior (hyperDegenRegion ε η q)` iff
`u q < hyperDegenThreshU ε η q (u (triNext q)) (u (triPrev q))`. -/
theorem mem_interior_hyperDegenRegion_iff {ε η u : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (hu : HyperParamValid ε u) {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) :
    u ∈ interior (hyperDegenRegion ε η q) ↔
      u q < hyperDegenThreshU ε η q (u (triNext q)) (u (triPrev q)) := by
  have hcont_φ : ContinuousOn (fun v : Fin 3 → ℝ ↦
      hyperDegenThreshU ε η q (v (triNext q)) (v (triPrev q))) (hyperUDom ε) :=
    ContinuousOn.comp (g := fun p : ℝ × ℝ ↦ hyperDegenThreshU ε η q p.1 p.2)
      (f := fun v : Fin 3 → ℝ ↦ (v (triNext q), v (triPrev q)))
      (contDiffOn_hyperDegenThreshU h hq).continuousOn
      ((continuous_apply (triNext q)).prodMk (continuous_apply (triPrev q))).continuousOn
      fun v hv ↦ ⟨hv (triNext q), hv (triPrev q)⟩
  refine ⟨fun hint ↦ ?_, fun hlt ↦ ?_⟩
  · refine lt_of_le_of_ne ((mem_hyperDegenRegion_iff_thresh h hq u).mp (interior_subset hint)).2
      fun heq ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hint
    obtain ⟨n, hn⟩ := ((tendsto_update_hyperUOfF_add h.1 hu q).eventually
      (Metric.ball_mem_nhds u hr)).exists
    have hv_le := ((mem_hyperDegenRegion_iff_thresh h hq _).mp (interior_subset (hball hn))).2
    simp only [Function.update_self, Function.update_of_ne (triNext_ne_self q),
      Function.update_of_ne (triPrev_ne_self q), ← heq] at hv_le
    linarith [hyperUOfF_add_pos_gt h.1 hu q n]
  · let S : Set (Fin 3 → ℝ) :=
      {v ∈ hyperUDom ε | v q < hyperDegenThreshU ε η q (v (triNext q)) (v (triPrev q))}
    have hopen : IsOpen S := by
      rw [isOpen_iff_mem_nhds]; rintro v ⟨hv, hv_lt⟩
      filter_upwards [(isOpen_hyperUDom ε).mem_nhds hv,
        ((continuous_apply q).continuousAt.prodMk_nhds
          (hcont_φ.continuousAt ((isOpen_hyperUDom ε).mem_nhds hv))).eventually
          ((isOpen_lt continuous_fst continuous_snd).mem_nhds hv_lt)] with w hw1 hw2 using
        ⟨hw1, hw2⟩
    exact interior_maximal (fun v (hv : v ∈ S) ↦
      (mem_hyperDegenRegion_iff_thresh h hq v).mpr ⟨hv.1, hv.2.le⟩) hopen ⟨hu, hlt⟩

/-- Under `HyperTriStructCond ε η` and `0 < hyperDegenCoeff ε η q`, a valid point
`u ∈ hyperUDom ε` lies on `frontier (hyperDegenRegion ε η q)` iff
`u q = hyperDegenThreshU ε η q (u (triNext q)) (u (triPrev q))`. -/
theorem mem_frontier_hyperDegenRegion_iff {ε η u : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (hu : HyperParamValid ε u) {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) :
    u ∈ frontier (hyperDegenRegion ε η q) ↔
      u q = hyperDegenThreshU ε η q (u (triNext q)) (u (triPrev q)) := by
  have hcl : u ∈ closure (hyperDegenRegion ε η q) ↔ u ∈ hyperDegenRegion ε η q :=
    ⟨fun hcl ↦ (closure_inter_hyperUDom_hyperDegenRegion h q).subset ⟨hcl, hu⟩,
      fun hm ↦ subset_closure hm⟩
  rw [frontier, Set.mem_sdiff, hcl, mem_hyperDegenRegion_iff_thresh h hq,
    mem_interior_hyperDegenRegion_iff h hu hq]
  exact ⟨fun ⟨⟨_, hle⟩, hnot⟩ ↦ le_antisymm hle (not_lt.mp hnot),
    fun heq ↦ ⟨⟨hu, heq.le⟩, not_lt.mpr heq.ge⟩⟩

lemma hyperEdgeLen_add_eq_on_frontier {ε η u : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (hu : HyperParamValid ε u) {q : Fin 3} (hfr : u ∈ frontier (hyperDegenRegion ε η q)) :
    hyperEdgeLen ε η u (triNext q) + hyperEdgeLen ε η u (triPrev q) = hyperEdgeLen ε η u q := by
  have hq : 0 < hyperDegenCoeff ε η q := not_le.mp fun hle ↦ by
    rw [hyperDegenRegion_eq_empty_of_nonpos h hle, frontier_empty] at hfr; exact hfr
  exact (hyperEdgeLen_add_eq_iff_thresh h hu hq).mpr
    ((mem_frontier_hyperDegenRegion_iff h hu hq).mp hfr)

lemma frontier_hyperDegenRegion_subset_closure_admissible {ε η u₀ : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hu₀ : HyperParamValid ε u₀) {q : Fin 3}
    (hfr : u₀ ∈ frontier (hyperDegenRegion ε η q)) :
    u₀ ∈ closure {u | IsHyperTriAdmissible ε η u} := by
  have hq : 0 < hyperDegenCoeff ε η q := not_le.mp fun hle ↦ by
    rw [hyperDegenRegion_eq_empty_of_nonpos h hle, frontier_empty] at hfr; exact hfr
  have hu₀_mem := (closure_inter_hyperUDom_hyperDegenRegion h q).subset ⟨hfr.1, hu₀⟩
  have heq := (mem_frontier_hyperDegenRegion_iff h hu₀ hq).mp hfr
  let seq : ℕ → Fin 3 → ℝ := fun n ↦
    Function.update u₀ q (hyperUOfF (ε q) (hyperFOfU (ε q) (u₀ q) + 1 / ((n : ℝ) + 1)))
  have hseq_lim := tendsto_update_hyperUOfF_add h.1 hu₀ q
  set W : Set (Fin 3 → ℝ) :=
    ⋂ p : Fin 3, if p = q then hyperUDom ε else hyperUDom ε \ hyperDegenRegion ε η p
  have hW_open : IsOpen W := isOpen_iInter_of_finite fun p ↦ by
    split_ifs <;> [exact isOpen_hyperUDom ε; exact isOpen_hyperUDom_sdiff_degenRegion h p]
  have hu₀_W : u₀ ∈ W := mem_iInter.mpr fun p ↦ by
    split_ifs with hpq
    · exact hu₀
    · exact ⟨hu₀, fun hp ↦
        Set.disjoint_left.mp (hyperDegenRegion_pairwise_disjoint h hpq) hp hu₀_mem⟩
  refine mem_closure_of_tendsto hseq_lim ?_
  filter_upwards [hseq_lim.eventually (hW_open.mem_nhds hu₀_W)] with n hn
  have hn_dom : HyperParamValid ε (seq n) := by simpa [W, seq] using mem_iInter.mp hn q
  by_contra hnot
  obtain ⟨p, _, hp_mem⟩ := exists_mem_hyperDegenRegion_of_not_admissible h hn_dom hnot
  by_cases hpq : p = q
  · subst hpq
    have hle := ((mem_hyperDegenRegion_iff_thresh h hq (seq n)).mp hp_mem).2
    simp only [seq, Function.update_self, Function.update_of_ne (triNext_ne_self p),
      Function.update_of_ne (triPrev_ne_self p), ← heq] at hle
    linarith [hyperUOfF_add_pos_gt h.1 hu₀ p n]
  · exact (by simpa [W, seq, hpq] using mem_iInter.mp hn p :
      seq n ∈ hyperUDom ε \ hyperDegenRegion ε η p).2 hp_mem

lemma nhdsWithin_hyperTriAdmissible_neBot_of_frontier {ε η u₀ : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hu₀ : HyperParamValid ε u₀) {q : Fin 3}
    (hfr : u₀ ∈ frontier (hyperDegenRegion ε η q)) :
    (𝓝[{u | IsHyperTriAdmissible ε η u}] u₀).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp
    (frontier_hyperDegenRegion_subset_closure_admissible h hu₀ hfr)

/-- Under `HyperTriStructCond ε η` and `0 < hyperDegenCoeff ε η q`, a point `f : Fin 3 → ℝ` lies
in `interior (hyperDegenRegionF ε η q)` iff
`f q < hyperDegenThreshF ε η q (f (triNext q)) (f (triPrev q))`. -/
theorem mem_interior_hyperDegenRegionF_iff {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) (f : Fin 3 → ℝ) :
    f ∈ interior (hyperDegenRegionF ε η q) ↔
      f q < hyperDegenThreshF ε η q (f (triNext q)) (f (triPrev q)) := by
  have hcont : Continuous (fun g : Fin 3 → ℝ ↦
      hyperDegenThreshF ε η q (g (triNext q)) (g (triPrev q))) :=
    Continuous.comp (g := fun p : ℝ × ℝ ↦ hyperDegenThreshF ε η q p.1 p.2)
      (f := fun g : Fin 3 → ℝ ↦ (g (triNext q), g (triPrev q)))
      (contDiff_hyperDegenThreshF h hq).continuous
      ((continuous_apply (triNext q)).prodMk (continuous_apply (triPrev q)))
  let S : Set (Fin 3 → ℝ) :=
    {g : Fin 3 → ℝ | g q < hyperDegenThreshF ε η q (g (triNext q)) (g (triPrev q))}
  refine ⟨fun hint ↦ lt_of_le_of_ne
      ((mem_hyperDegenRegionF_iff_thresh h hq f).mp (interior_subset hint)) fun heq ↦ ?_,
    fun hlt ↦ interior_maximal (fun g (hg : g ∈ S) ↦
        (mem_hyperDegenRegionF_iff_thresh h hq g).mpr (le_of_lt hg))
      (isOpen_lt (continuous_apply q) hcont) hlt⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior f hint
  have hlim : Tendsto (fun n : ℕ ↦ Function.update f q (f q + 1 / ((n : ℝ) + 1)))
      atTop (𝓝 f) := by
    refine tendsto_pi_nhds.mpr fun a ↦ ?_
    by_cases ha : a = q
    · subst ha; simp only [Function.update_self]
      have ht : Tendsto (fun n : ℕ ↦ f a + 1 / ((n : ℝ) + 1)) atTop (𝓝 (f a + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rwa [add_zero] at ht
    · simp [Function.update_of_ne ha]
  obtain ⟨n, hn⟩ := (hlim.eventually (Metric.ball_mem_nhds f hr)).exists
  have hv_le := (mem_hyperDegenRegionF_iff_thresh h hq _).mp (interior_subset (hball hn))
  simp only [Function.update_self, Function.update_of_ne (triNext_ne_self q),
    Function.update_of_ne (triPrev_ne_self q), ← heq] at hv_le
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

/-- Under `HyperTriStructCond ε η` and `0 < hyperDegenCoeff ε η q`, `f : Fin 3 → ℝ` lies on
`frontier (hyperDegenRegionF ε η q)` iff
`f q = hyperDegenThreshF ε η q (f (triNext q)) (f (triPrev q))`. -/
theorem mem_frontier_hyperDegenRegionF_iff {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) (f : Fin 3 → ℝ) :
    f ∈ frontier (hyperDegenRegionF ε η q) ↔
      f q = hyperDegenThreshF ε η q (f (triNext q)) (f (triPrev q)) := by
  rw [frontier, Set.mem_sdiff, (isClosed_hyperDegenRegionF h q).closure_eq,
    mem_hyperDegenRegionF_iff_thresh h hq, mem_interior_hyperDegenRegionF_iff h hq]
  exact ⟨fun ⟨hle, hnot⟩ ↦ le_antisymm hle (not_lt.mp hnot),
    fun heq ↦ ⟨heq.le, not_lt.mpr heq.ge⟩⟩

/-- Under `HyperTriStructCond ε η`, the coordinate map `f ↦ (fun a ↦ hyperUOfF (ε a) (f a))`
maps `frontier (hyperDegenRegionF ε η q)` bijectively onto
`frontier (hyperDegenRegion ε η q) ∩ hyperUDom ε`: `hyperUOfF` sends `f` into
`frontier (hyperDegenRegion ε η q)` iff `f ∈ frontier (hyperDegenRegionF ε η q)`. -/
theorem hyperUOfF_mem_frontier_hyperDegenRegion_iff {ε η : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (q : Fin 3) (f : Fin 3 → ℝ) :
    (fun a ↦ hyperUOfF (ε a) (f a)) ∈ frontier (hyperDegenRegion ε η q) ↔
      f ∈ frontier (hyperDegenRegionF ε η q) := by
  by_cases hq : 0 < hyperDegenCoeff ε η q
  · rw [mem_frontier_hyperDegenRegion_iff h (hyperParamValid_hyperUOfF ε f) hq,
      mem_frontier_hyperDegenRegionF_iff h hq]
    simp only [hyperDegenThreshU_def, hyperFOfU_hyperUOfF (h.1 _)]
    exact (strictMono_hyperUOfF (h.1 q)).injective.eq_iff
  · rw [hyperDegenRegion_eq_empty_of_nonpos h (not_lt.mp hq),
      hyperDegenRegionF_eq_empty_of_nonpos h (not_lt.mp hq), frontier_empty]
    simp

lemma frontier_hyperDegenRegionF_subset_closure_admissible {ε η f₀ : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) {q : Fin 3} (hfr : f₀ ∈ frontier (hyperDegenRegionF ε η q)) :
    f₀ ∈ closure {f : Fin 3 → ℝ | IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a))} := by
  let u₀ : Fin 3 → ℝ := fun a ↦ hyperUOfF (ε a) (f₀ a)
  have hu₀_dom : HyperParamValid ε u₀ := hyperParamValid_hyperUOfF ε f₀
  have hu₀_cl := frontier_hyperDegenRegion_subset_closure_admissible h hu₀_dom
    ((hyperUOfF_mem_frontier_hyperDegenRegion_iff h q f₀).mpr hfr)
  let F : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u a ↦ hyperFOfU (ε a) (u a)
  have hF_cont : ContinuousAt F u₀ := continuousAt_pi.mpr fun a ↦
    ((contDiffOn_hyperFOfU (h.1 a)).continuousOn.continuousAt
      (by
        by_cases hεa : ε a = 1
        · rw [show {x : ℝ | ε a = 1 → x < 0} = Iio 0 by ext; simp [hεa]]
          exact isOpen_Iio.mem_nhds (mem_Iio.mpr (hu₀_dom a hεa))
        · rw [show {x : ℝ | ε a = 1 → x < 0} = univ by ext; simp [hεa]]
          exact Filter.univ_mem)).comp (continuous_apply a).continuousAt
  have hFu₀ : F u₀ = f₀ := funext fun a ↦ hyperFOfU_hyperUOfF (h.1 a) (f₀ a)
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨u, huU, hu_adm⟩ := mem_closure_iff_nhds.mp hu₀_cl (F ⁻¹' U)
    (hF_cont.preimage_mem_nhds (hFu₀ ▸ hU))
  refine ⟨F u, huU, ?_⟩
  have hu_eq : (fun a ↦ hyperUOfF (ε a) (F u a)) = u :=
    funext fun a ↦ hyperUOfF_hyperFOfU (h.1 a) (hu_adm.1 a)
  change IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (F u a))
  rwa [hu_eq]

lemma nhdsWithin_hyperTriAdmissibleF_neBot_of_frontier {ε η f₀ : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) {q : Fin 3} (hfr : f₀ ∈ frontier (hyperDegenRegionF ε η q)) :
    (𝓝[{f : Fin 3 → ℝ | IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a))}] f₀).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (frontier_hyperDegenRegionF_subset_closure_admissible h hfr)

/-! ### Boundary Blowup of Edge Weights and `hyperTriJacobian` -/

private lemma mem_frontier_hyperDegenRegion_perm {ε η u : Fin 3 → ℝ} (σ : Equiv.Perm (Fin 3))
    {q : Fin 3} (hu : u ∈ frontier (hyperDegenRegion ε η (σ q))) :
    (u ∘ σ) ∈ frontier (hyperDegenRegion (ε ∘ σ) (η ∘ σ) q) := by
  let Φ := homeoPerm σ
  have hpre : Φ ⁻¹' hyperDegenRegion (ε ∘ σ) (η ∘ σ) q = hyperDegenRegion ε η (σ q) := by
    ext v; exact hyperDegenRegion_perm_iff σ ε η v q
  change u ∈ Φ ⁻¹' frontier (hyperDegenRegion (ε ∘ σ) (η ∘ σ) q)
  rwa [Φ.preimage_frontier, hpre]

private lemma edgeWeightNum_pos_on_frontier_zero {ε η u₀ : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hu₀ : HyperParamValid ε u₀)
    (hfr : u₀ ∈ frontier (hyperDegenRegion ε η 0)) :
    0 < hyperEdgeWeightNum ε η u₀ 1 ∧ 0 < hyperEdgeWeightNum ε η u₀ 2 := by
  have hq : 0 < hyperDegenCoeff ε η 0 := not_le.mp fun hle ↦ by
    rw [hyperDegenRegion_eq_empty_of_nonpos h hle, frontier_empty] at hfr; exact hfr
  have hsum_len := hyperEdgeLen_add_eq_on_frontier h hu₀ hfr
  rw [triNext_zero, triPrev_zero] at hsum_len
  have hc1 := h.one_lt_hyperCoshEdgeLen hu₀ 1; have hc2 := h.one_lt_hyperCoshEdgeLen hu₀ 2
  have hc0 := h.one_lt_hyperCoshEdgeLen hu₀ 0
  set l1 := hyperEdgeLen ε η u₀ 1; set l2 := hyperEdgeLen ε η u₀ 2
  have hcosh1 : hyperCoshEdgeLen ε η u₀ 1 = Real.cosh l1 := (Real.cosh_arcosh hc1.le).symm
  have hcosh2 : hyperCoshEdgeLen ε η u₀ 2 = Real.cosh l2 := (Real.cosh_arcosh hc2.le).symm
  have hcosh0 : hyperCoshEdgeLen ε η u₀ 0 = Real.cosh (l1 + l2) := by
    rw [hsum_len, hyperEdgeLen_def, Real.cosh_arcosh hc0.le]
  have hs1_pos : 0 < Real.sinh l1 := Real.sinh_pos_iff.mpr (Real.arcosh_pos hc1)
  have hs2_pos : 0 < Real.sinh l2 := Real.sinh_pos_iff.mpr (Real.arcosh_pos hc2)
  set C0 := hyperVertexCosh (ε 0) (u₀ 0); set C1 := hyperVertexCosh (ε 1) (u₀ 1)
  set C2 := hyperVertexCosh (ε 2) (u₀ 2)
  have hd_pos : 0 < (Real.cosh l1 * C0 - C2) / Real.sinh l1 +
      (Real.cosh l2 * C0 - C1) / Real.sinh l2 := by
    have hd0 := hyperEdgeLen_deriv_sum_pos_of_degen h hu₀ hq
    dsimp only [triNext_zero, triPrev_zero] at hd0
    have hs1_eq : Real.sqrt (Real.cosh l1 ^ 2 - 1) = Real.sinh l1 := by
      rw [show Real.cosh l1 ^ 2 - 1 = Real.sinh l1 ^ 2 by
        linear_combination Real.cosh_sq_sub_sinh_sq l1, Real.sqrt_sq hs1_pos.le]
    have hs2_eq : Real.sqrt (Real.cosh l2 ^ 2 - 1) = Real.sinh l2 := by
      rw [show Real.cosh l2 ^ 2 - 1 = Real.sinh l2 ^ 2 by
        linear_combination Real.cosh_sq_sub_sinh_sq l2, Real.sqrt_sq hs2_pos.le]
    change 0 < (hyperCoshEdgeLen ε η u₀ 1 * C0 - C2) /
        Real.sqrt (hyperCoshEdgeLen ε η u₀ 1 ^ 2 - 1) +
        (hyperCoshEdgeLen ε η u₀ 2 * C0 - C1) /
        Real.sqrt (hyperCoshEdgeLen ε η u₀ 2 ^ 2 - 1) at hd0
    rwa [hcosh1, hcosh2, hs1_eq, hs2_eq] at hd0
  have hN1 := hyperEdgeWeightNum_eq_cosLaw (η := η) h.1 hu₀ 1
  have hN2 := hyperEdgeWeightNum_eq_cosLaw (η := η) h.1 hu₀ 2
  dsimp only [triNext_one, triPrev_one, triNext_two, triPrev_two] at hN1 hN2
  rw [hcosh0, hcosh1, hcosh2] at hN1 hN2
  have hid1 : hyperEdgeWeightNum ε η u₀ 1 = Real.sinh l1 ^ 2 * Real.sinh l2 *
      ((Real.cosh l1 * C0 - C2) / Real.sinh l1 + (Real.cosh l2 * C0 - C1) / Real.sinh l2) := by
    rw [hN1]; field_simp [hs1_pos.ne', hs2_pos.ne']; rw [Real.cosh_add]
    linear_combination (Real.cosh l2 * C0 - C1) * Real.cosh_sq_sub_sinh_sq l1
  have hid2 : hyperEdgeWeightNum ε η u₀ 2 = Real.sinh l1 * Real.sinh l2 ^ 2 *
      ((Real.cosh l1 * C0 - C2) / Real.sinh l1 + (Real.cosh l2 * C0 - C1) / Real.sinh l2) := by
    rw [hN2]; field_simp [hs1_pos.ne', hs2_pos.ne']; rw [Real.cosh_add]
    linear_combination (Real.cosh l1 * C0 - C2) * Real.cosh_sq_sub_sinh_sq l2
  exact ⟨hid1 ▸ mul_pos (mul_pos (pow_pos hs1_pos 2) hs2_pos) hd_pos,
    hid2 ▸ mul_pos (mul_pos hs1_pos (pow_pos hs2_pos 2)) hd_pos⟩

/-- At any boundary point `u₀ ∈ frontier (hyperDegenRegion ε η i) ∩ hyperUDom ε` under
`HyperTriStructCond ε η`, both incident edge-weight numerators `hyperEdgeWeightNum ε η u₀ k`
(`k ≠ i`) are strictly positive. -/
theorem hyperEdgeWeightNum_pos_on_frontier_degen {ε η u₀ : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hu₀ : HyperParamValid ε u₀) {i k : Fin 3}
    (hfr : u₀ ∈ frontier (hyperDegenRegion ε η i)) (hki : k ≠ i) :
    0 < hyperEdgeWeightNum ε η u₀ k := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have hpos := edgeWeightNum_pos_on_frontier_zero ((hyperTriStructCond_perm σ).mpr h)
    ((hyperParamValid_perm σ).mpr hu₀) (mem_frontier_hyperDegenRegion_perm σ
      (by dsimp [σ]; rwa [Equiv.swap_apply_left]))
  have hk_ne : σ.symm k ≠ 0 := fun heq ↦ hki (by simpa [σ] using congrArg σ heq)
  have hperm := hyperEdgeWeightNum_perm σ ε η u₀ (σ.symm k)
  rw [Equiv.apply_symm_apply] at hperm; rw [← hperm]
  rcases show σ.symm k = 1 ∨ σ.symm k = 2 by
      revert hk_ne; generalize σ.symm k = m; fin_cases m <;> decide with heq | heq <;> rw [heq]
  · exact hpos.1
  · exact hpos.2

private lemma continuousOn_hyperGramDet {ε : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1)
    (η : Fin 3 → ℝ) : ContinuousOn (fun u ↦ hyperGramDet ε η u) (hyperUDom ε) := by
  simp_rw [hyperGramDet_def]; have hc := fun k ↦ continuousOn_hyperCoshEdgeLen hε η k
  exact (((continuousOn_const.add (((continuousOn_const.mul (hc 0)).mul (hc 1)).mul (hc 2))).sub
    ((hc 0).pow 2)).sub ((hc 1).pow 2)).sub ((hc 2).pow 2)

private lemma continuousOn_hyperEdgeWeightNum {ε : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1)
    (η : Fin 3 → ℝ) (k : Fin 3) :
    ContinuousOn (fun u ↦ hyperEdgeWeightNum ε η u k) (hyperUDom ε) := by
  simp_rw [hyperEdgeWeightNum_def]
  have hC := fun a ↦ continuousOn_hyperVertexCosh (hε a)
  have hS := fun a ↦ continuousOn_hyperVertexSinh (hε a)
  exact (((((hC k).mul ((hS (triNext k)).pow 2)).mul ((hS (triPrev k)).pow 2)).mul
    continuousOn_const).add (((((hC (triNext k)).mul (hS (triNext k))).mul
      ((hS (triPrev k)).pow 2)).mul (hS k)).mul continuousOn_const)).add
    (((((hC (triPrev k)).mul ((hS (triNext k)).pow 2)).mul (hS (triPrev k))).mul (hS k)).mul
      continuousOn_const)

/-- As admissible `u` converges to `u₀ ∈ frontier (hyperDegenRegion ε η i)` in `hyperUDom ε`,
each incident edge weight `hyperEdgeWeight ε η u k` (`k ≠ i`) diverges to `+∞`. -/
theorem tendsto_hyperEdgeWeight_atTop_of_frontier {ε η u₀ : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hu₀ : HyperParamValid ε u₀) {i k : Fin 3}
    (hfr : u₀ ∈ frontier (hyperDegenRegion ε η i)) (hki : k ≠ i) :
    Tendsto (fun u ↦ hyperEdgeWeight ε η u k)
      (𝓝[{u | IsHyperTriAdmissible ε η u}] u₀) atTop := by
  have hN₀ := hyperEdgeWeightNum_pos_on_frontier_degen h hu₀ hfr hki
  have hGram₀ : hyperGramDet ε η u₀ = 0 := by
    have hsum := hyperEdgeLen_add_eq_on_frontier h hu₀ hfr
    have hc := fun m ↦ h.one_lt_hyperCoshEdgeLen hu₀ m
    have hprod := hyperGram_cosh_eq_sinh_prod (hyperEdgeLen ε η u₀)
    simp only [hyperEdgeLen_def, Real.cosh_arcosh (hc 0).le, Real.cosh_arcosh (hc 1).le,
      Real.cosh_arcosh (hc 2).le] at hprod
    rw [hyperGramDet_def, hprod]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, triNext_zero, triPrev_zero,
        triNext_one, triPrev_one, triNext_two, triPrev_two, hyperEdgeLen_def] at hsum <;>
      rw [← hsum]
    · rw [show -(_ + _) + _ + _ = (0 : ℝ) by ring, zero_div, Real.sinh_zero, mul_zero]
    · rw [show _ - (_ + _) + _ = (0 : ℝ) by ring, zero_div, Real.sinh_zero, mul_zero, zero_mul]
    · rw [show _ + _ - (_ + _) = (0 : ℝ) by ring, zero_div, Real.sinh_zero, mul_zero, zero_mul,
        zero_mul]
  let den : (Fin 3 → ℝ) → ℝ := fun u ↦
    (hyperCoshEdgeLen ε η u k ^ 2 - 1) * Real.sqrt (hyperGramDet ε η u)
  have hden_cont : ContinuousOn den (hyperUDom ε) :=
    (((continuousOn_hyperCoshEdgeLen h.1 η k).pow 2).sub continuousOn_const).mul
      (continuousOn_hyperGramDet h.1 η).sqrt
  have hden_gt : Tendsto den (𝓝[{u | IsHyperTriAdmissible ε η u}] u₀) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      rw [show (0 : ℝ) = den u₀ by simp [den, hGram₀]]
      exact (hden_cont.continuousAt ((isOpen_hyperUDom ε).mem_nhds hu₀)).tendsto.mono_left
        nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun u hu ↦
        mul_pos (by nlinarith [hu.2.1 k]) (Real.sqrt_pos.mpr hu.hyperGramDet_pos)⟩
  have hnum_tend : Tendsto (fun u ↦ hyperEdgeWeightNum ε η u k)
      (𝓝[{u | IsHyperTriAdmissible ε η u}] u₀) (𝓝 (hyperEdgeWeightNum ε η u₀ k)) :=
    ((continuousOn_hyperEdgeWeightNum h.1 η k).continuousAt
      ((isOpen_hyperUDom ε).mem_nhds hu₀)).tendsto.mono_left nhdsWithin_le_nhds
  exact (Tendsto.pos_mul_atTop hN₀ hnum_tend (tendsto_inv_nhdsGT_zero.comp hden_gt)).congr
    fun u ↦ by dsimp [Function.comp_apply, den]; rw [hyperEdgeWeight_def, div_eq_mul_inv]

/-- Off-diagonal boundary blowup: as admissible `u` approaches
`u₀ ∈ frontier (hyperDegenRegion ε η i) ∩ hyperUDom ε`, `hyperTriJacobian ε η u i j → -∞`
(`j ≠ i`). -/
theorem tendsto_hyperTriJacobian_offDiag_atBot_of_frontier {ε η u₀ : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hu₀ : HyperParamValid ε u₀) {i j : Fin 3}
    (hfr : u₀ ∈ frontier (hyperDegenRegion ε η i)) (hij : i ≠ j) :
    Tendsto (fun u ↦ hyperTriJacobian ε η u i j)
      (𝓝[{u | IsHyperTriAdmissible ε η u}] u₀) atBot := by
  have hki : triOther i j ≠ i := by revert hij; fin_cases i <;> fin_cases j <;> decide
  exact (tendsto_neg_atTop_atBot.comp
    (tendsto_hyperEdgeWeight_atTop_of_frontier h hu₀ hfr hki)).congr fun u ↦
    (hyperTriJacobian_offDiag ε η u hij).symm

/-- Diagonal boundary blowup: as admissible `u` approaches
`u₀ ∈ frontier (hyperDegenRegion ε η i) ∩ hyperUDom ε`, `hyperTriJacobian ε η u i i → +∞`. -/
theorem tendsto_hyperTriJacobian_diag_atTop_of_frontier {ε η u₀ : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hu₀ : HyperParamValid ε u₀) {i : Fin 3}
    (hfr : u₀ ∈ frontier (hyperDegenRegion ε η i)) :
    Tendsto (fun u ↦ hyperTriJacobian ε η u i i)
      (𝓝[{u | IsHyperTriAdmissible ε η u}] u₀) atTop := by
  have h1 := tendsto_hyperEdgeWeight_atTop_of_frontier h hu₀ hfr (triNext_ne_self i)
  have h2 := tendsto_hyperEdgeWeight_atTop_of_frontier h hu₀ hfr (triPrev_ne_self i)
  refine tendsto_atTop.mpr fun M ↦ ?_
  filter_upwards [tendsto_atTop.mp h1 (max M 0), tendsto_atTop.mp h2 0,
    self_mem_nhdsWithin] with u hu1 hu2 hadm
  rw [hyperTriJacobian_diag]
  nlinarith [hadm.2.1 (triNext i), hadm.2.1 (triPrev i), le_max_left M 0, le_max_right M 0]

private lemma tendsto_hyperUOfF_nhdsWithin_of_frontierF (ε η f₀ : Fin 3 → ℝ) :
    Tendsto (fun f : Fin 3 → ℝ ↦ fun a ↦ hyperUOfF (ε a) (f a))
      (𝓝[{f : Fin 3 → ℝ | IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a))}] f₀)
      (𝓝[{u | IsHyperTriAdmissible ε η u}] (fun a ↦ hyperUOfF (ε a) (f₀ a))) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun _ hf ↦ hf⟩
  have hc : Continuous (fun f : Fin 3 → ℝ ↦ fun a ↦ hyperUOfF (ε a) (f a)) :=
    continuous_pi fun a ↦ (contDiff_hyperUOfF (ε a)).continuous.comp (continuous_apply a)
  exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Off-diagonal boundary blowup in unified $f$-coordinates: under `HyperTriStructCond ε η`, as
admissible `f` approaches `f₀ ∈ frontier (hyperDegenRegionF ε η i)`, the $u$-coordinate Jacobian
entry `hyperTriJacobian ε η (fun a ↦ hyperUOfF (ε a) (f a)) i j` diverges to $-\infty$
(`i ≠ j`). -/
theorem tendsto_hyperTriJacobian_offDiag_atBot_of_frontierF {ε η f₀ : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) {i j : Fin 3}
    (hfr : f₀ ∈ frontier (hyperDegenRegionF ε η i)) (hij : i ≠ j) :
    Tendsto (fun f ↦ hyperTriJacobian ε η (fun a ↦ hyperUOfF (ε a) (f a)) i j)
      (𝓝[{f : Fin 3 → ℝ | IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a))}] f₀)
      atBot :=
  (tendsto_hyperTriJacobian_offDiag_atBot_of_frontier h (hyperParamValid_hyperUOfF ε f₀)
    ((hyperUOfF_mem_frontier_hyperDegenRegion_iff h i f₀).mpr hfr) hij).comp
    (tendsto_hyperUOfF_nhdsWithin_of_frontierF ε η f₀)

/-- Diagonal boundary blowup in unified $f$-coordinates: under `HyperTriStructCond ε η`, as
admissible `f` approaches `f₀ ∈ frontier (hyperDegenRegionF ε η i)`, the $u$-coordinate Jacobian
entry `hyperTriJacobian ε η (fun a ↦ hyperUOfF (ε a) (f a)) i i` diverges to $+\infty$. -/
theorem tendsto_hyperTriJacobian_diag_atTop_of_frontierF {ε η f₀ : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) {i : Fin 3}
    (hfr : f₀ ∈ frontier (hyperDegenRegionF ε η i)) :
    Tendsto (fun f ↦ hyperTriJacobian ε η (fun a ↦ hyperUOfF (ε a) (f a)) i i)
      (𝓝[{f : Fin 3 → ℝ | IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a))}] f₀)
      atTop :=
  (tendsto_hyperTriJacobian_diag_atTop_of_frontier h (hyperParamValid_hyperUOfF ε f₀)
    ((hyperUOfF_mem_frontier_hyperDegenRegion_iff h i f₀).mpr hfr)).comp
    (tendsto_hyperUOfF_nhdsWithin_of_frontierF ε η f₀)

/-! ### Continuous Extension of Hyperbolic Inner Angles -/

/-- Continuous extension $\widetilde{\theta}_i$ of the hyperbolic inner angle at vertex `i : Fin 3`
in $u$-coordinates: `hyperAngle` on the admissible domain, `Real.pi` on `hyperDegenRegion ε η i`,
and `0` elsewhere. -/
noncomputable def hyperAngleExt (ε η u : Fin 3 → ℝ) (i : Fin 3) : ℝ := by
  classical
  exact if IsHyperTriAdmissible ε η u then hyperAngle ε η u i
    else if u ∈ hyperDegenRegion ε η i then Real.pi else 0

/-- Continuous extension $\widetilde{\theta}_i^F : \mathbb{R}^3 \to [0, \pi]$ in unified
$f$-coordinates. -/
noncomputable def hyperAngleExtF (ε η f : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  hyperAngleExt ε η (fun a ↦ hyperUOfF (ε a) (f a)) i

lemma hyperAngleExtF_def (ε η f : Fin 3 → ℝ) (i : Fin 3) :
    hyperAngleExtF ε η f i = hyperAngleExt ε η (fun a ↦ hyperUOfF (ε a) (f a)) i := rfl

@[grind =] lemma hyperAngleExt_of_admissible {ε η u : Fin 3 → ℝ}
    (hu : IsHyperTriAdmissible ε η u) (i : Fin 3) :
    hyperAngleExt ε η u i = hyperAngle ε η u i := by unfold hyperAngleExt; exact ite_eq_left hu

lemma hyperAngleExt_of_mem_degenRegion {ε η u : Fin 3 → ℝ} {i : Fin 3}
    (hu : u ∈ hyperDegenRegion ε η i) : hyperAngleExt ε η u i = Real.pi := by
  have hnot : ¬ IsHyperTriAdmissible ε η u := fun hadm ↦
    not_lt_of_ge (mem_hyperDegenRegion_iff.mp hu).2 (hadm.2.2 i)
  unfold hyperAngleExt; rw [ite_eq_right hnot, ite_eq_left hu]

lemma hyperAngleExt_of_not_admissible_of_not_mem {ε η u : Fin 3 → ℝ} {i : Fin 3}
    (hadm : ¬ IsHyperTriAdmissible ε η u) (hmem : u ∉ hyperDegenRegion ε η i) :
    hyperAngleExt ε η u i = 0 := by unfold hyperAngleExt; rw [ite_eq_right hadm, ite_eq_right hmem]

lemma hyperAngleExt_of_mem_degenRegion_of_ne {ε η u : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q i : Fin 3} (hu : u ∈ hyperDegenRegion ε η q) (hne : i ≠ q) :
    hyperAngleExt ε η u i = 0 :=
  hyperAngleExt_of_not_admissible_of_not_mem
    (fun hadm ↦ not_lt_of_ge (mem_hyperDegenRegion_iff.mp hu).2 (hadm.2.2 q))
    (fun hi ↦ Set.disjoint_left.mp (hyperDegenRegion_pairwise_disjoint h hne) hi hu)

lemma hyperAngleExt_def (ε η u : Fin 3 → ℝ) (i : Fin 3) [Decidable (IsHyperTriAdmissible ε η u)]
    [Decidable (u ∈ hyperDegenRegion ε η i)] :
    hyperAngleExt ε η u i = if IsHyperTriAdmissible ε η u then hyperAngle ε η u i
      else if u ∈ hyperDegenRegion ε η i then Real.pi else 0 := by
  split_ifs with hadm hmem
  · exact hyperAngleExt_of_admissible hadm i
  · exact hyperAngleExt_of_mem_degenRegion hmem
  · exact hyperAngleExt_of_not_admissible_of_not_mem hadm hmem

lemma hyperAngleExtF_of_mem_degenRegionF {ε η f : Fin 3 → ℝ} {i : Fin 3}
    (hf : f ∈ hyperDegenRegionF ε η i) : hyperAngleExtF ε η f i = Real.pi :=
  hyperAngleExt_of_mem_degenRegion (hyperDegenRegionF_iff_hyperUOfF_mem.mp hf)

lemma hyperAngleExtF_of_mem_degenRegionF_of_ne {ε η f : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q i : Fin 3} (hf : f ∈ hyperDegenRegionF ε η q) (hne : i ≠ q) :
    hyperAngleExtF ε η f i = 0 :=
  hyperAngleExt_of_mem_degenRegion_of_ne h (hyperDegenRegionF_iff_hyperUOfF_mem.mp hf) hne

@[simp, grind =] lemma hyperAngleExt_perm (σ : Equiv.Perm (Fin 3)) (ε η u : Fin 3 → ℝ)
    (i : Fin 3) : hyperAngleExt (ε ∘ σ) (η ∘ σ) (u ∘ σ) i = hyperAngleExt ε η u (σ i) := by
  classical unfold hyperAngleExt; rw [isHyperTriAdmissible_perm, hyperDegenRegion_perm_iff,
    hyperAngle_perm]

@[simp, grind =] lemma hyperAngleExtF_perm (σ : Equiv.Perm (Fin 3)) (ε η f : Fin 3 → ℝ)
    (i : Fin 3) : hyperAngleExtF (ε ∘ σ) (η ∘ σ) (f ∘ σ) i = hyperAngleExtF ε η f (σ i) :=
  hyperAngleExt_perm σ ε η (fun a ↦ hyperUOfF (ε a) (f a)) i

/-- Under `HyperTriStructCond ε η` and `HyperParamValid ε u`, `hyperAngleExt ε η u i` equals
`Real.arccos (hyperCosAngle ε η u i)`. -/
theorem hyperAngleExt_eq_arccos_cosAngle {ε η u : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (hu : HyperParamValid ε u) (i : Fin 3) :
    hyperAngleExt ε η u i = Real.arccos (hyperCosAngle ε η u i) := by
  by_cases hadm : IsHyperTriAdmissible ε η u
  · rw [hyperAngleExt_of_admissible hadm, hyperAngle_def]
  · obtain ⟨q, _, hq_mem⟩ := exists_mem_hyperDegenRegion_of_not_admissible h hu hadm
    have hl_le := (mem_hyperDegenRegion_iff.mp hq_mem).2
    set l := hyperEdgeLen ε η u
    have hl_pos : ∀ m : Fin 3, 0 < l m := fun m ↦ Real.arcosh_pos (h.one_lt_hyperCoshEdgeLen hu m)
    have hden_pos : 0 < Real.sinh (l (triNext i)) * Real.sinh (l (triPrev i)) :=
      mul_pos (Real.sinh_pos_iff.mpr (hl_pos _)) (Real.sinh_pos_iff.mpr (hl_pos _))
    by_cases hiq : i = q
    · subst hiq; rw [hyperAngleExt_of_mem_degenRegion hq_mem, eq_comm]
      refine Real.arccos_of_le_neg_one ((div_le_iff₀ hden_pos).mpr ?_)
      have hcosh_le : Real.cosh (l (triNext i) + l (triPrev i)) ≤ Real.cosh (l i) := by
        rw [Real.cosh_le_cosh, abs_of_pos (add_pos (hl_pos _) (hl_pos _)), abs_of_pos (hl_pos _)]
        exact hl_le
      rw [Real.cosh_add] at hcosh_le; linarith [hyperCosAngle_def ε η u i]
    · rw [hyperAngleExt_of_mem_degenRegion_of_ne h hq_mem hiq, eq_comm]
      refine Real.arccos_of_one_le ((le_div_iff₀ hden_pos).mpr ?_)
      have hcases : q = triNext i ∨ q = triPrev i := by
        revert hiq; fin_cases q <;> fin_cases i <;> decide
      have hcosh_ge : Real.cosh (l i) ≤ Real.cosh (l (triNext i) - l (triPrev i)) := by
        rw [Real.cosh_le_cosh, abs_of_pos (hl_pos i)]
        rcases hcases with rfl | rfl
        · simp only [triNext_triNext, triPrev_triNext] at hl_le
          exact (le_abs_self _).trans' (by linarith)
        · simp only [triNext_triPrev, triPrev_triPrev] at hl_le
          rw [abs_sub_comm]; exact (le_abs_self _).trans' (by linarith)
      rw [Real.cosh_sub] at hcosh_ge; linarith [hyperCosAngle_def ε η u i]

/-- Under `HyperTriStructCond ε η`, `u ↦ hyperAngleExt ε η u i` is continuous on `hyperUDom ε`. -/
theorem continuousOn_hyperAngleExt {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) (i : Fin 3) :
    ContinuousOn (fun u ↦ hyperAngleExt ε η u i) (hyperUDom ε) := by
  refine ContinuousOn.congr (f := fun u ↦ Real.arccos (hyperCosAngle ε η u i)) ?_
    fun u hu ↦ hyperAngleExt_eq_arccos_cosAngle h hu i
  have hl := fun m ↦ continuousOn_hyperEdgeLen h m
  refine Real.continuous_arccos.comp_continuousOn ?_; simp_rw [hyperCosAngle_def]
  exact (((Real.continuous_cosh.comp_continuousOn (hl (triNext i))).mul
      (Real.continuous_cosh.comp_continuousOn (hl (triPrev i)))).sub
    (Real.continuous_cosh.comp_continuousOn (hl i))).div
    ((Real.continuous_sinh.comp_continuousOn (hl (triNext i))).mul
      (Real.continuous_sinh.comp_continuousOn (hl (triPrev i)))) fun u hu ↦
    (mul_pos (Real.sinh_pos_iff.mpr (Real.arcosh_pos (h.one_lt_hyperCoshEdgeLen hu _)))
      (Real.sinh_pos_iff.mpr (Real.arcosh_pos (h.one_lt_hyperCoshEdgeLen hu _)))).ne'

/-- Under `HyperTriStructCond ε η`, `f ↦ hyperAngleExtF ε η f i` is continuous on `Fin 3 → ℝ`. -/
theorem continuous_hyperAngleExtF {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) (i : Fin 3) :
    Continuous (fun f : Fin 3 → ℝ ↦ hyperAngleExtF ε η f i) := by
  simp_rw [hyperAngleExtF_def]
  exact (continuousOn_hyperAngleExt h i).comp_continuous
    (continuous_pi fun a ↦ (contDiff_hyperUOfF (ε a)).continuous.comp (continuous_apply a))
    fun f ↦ hyperParamValid_hyperUOfF ε f

lemma hyperAngleExt_mem_Icc (ε η u : Fin 3 → ℝ) (i : Fin 3) :
    hyperAngleExt ε η u i ∈ Icc 0 Real.pi := by
  classical unfold hyperAngleExt; split_ifs
  · rw [hyperAngle_def]; exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  · exact ⟨Real.pi_nonneg, le_rfl⟩
  · exact ⟨le_rfl, Real.pi_nonneg⟩

lemma hyperAngleExtF_mem_Icc (ε η f : Fin 3 → ℝ) (i : Fin 3) :
    hyperAngleExtF ε η f i ∈ Icc 0 Real.pi := hyperAngleExt_mem_Icc ε η _ i

/-- Under `HyperTriStructCond ε η` and `HyperParamValid ε u`,
$\sum_i \widetilde{\theta}_i(u) \le \pi$. -/
theorem hyperAngleExt_sum_le_pi {ε η u : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (hu : HyperParamValid ε u) : ∑ i : Fin 3, hyperAngleExt ε η u i ≤ Real.pi := by
  by_cases hadm : IsHyperTriAdmissible ε η u
  · simp_rw [hyperAngleExt_of_admissible hadm]
    have harea := hyperArea_pos hadm; rw [hyperArea_def] at harea; linarith
  · obtain ⟨q, _, hq_mem⟩ := exists_mem_hyperDegenRegion_of_not_admissible h hu hadm
    rw [Finset.sum_eq_single q
      (fun i _ hiq ↦ hyperAngleExt_of_mem_degenRegion_of_ne h hq_mem hiq)
      (fun hnot ↦ absurd (Finset.mem_univ q) hnot), hyperAngleExt_of_mem_degenRegion hq_mem]

/-- Under `HyperTriStructCond ε η` and `HyperParamValid ε u`,
$\sum_i \widetilde{\theta}_i(u) < \pi$ iff `IsHyperTriAdmissible ε η u`. -/
theorem hyperAngleExt_sum_lt_pi_iff {ε η u : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (hu : HyperParamValid ε u) :
    ∑ i : Fin 3, hyperAngleExt ε η u i < Real.pi ↔ IsHyperTriAdmissible ε η u := by
  refine ⟨fun hlt ↦ ?_, fun hadm ↦ ?_⟩
  · by_contra hadm
    obtain ⟨q, _, hq_mem⟩ := exists_mem_hyperDegenRegion_of_not_admissible h hu hadm
    rw [Finset.sum_eq_single q
      (fun i _ hiq ↦ hyperAngleExt_of_mem_degenRegion_of_ne h hq_mem hiq)
      (fun hnot ↦ absurd (Finset.mem_univ q) hnot), hyperAngleExt_of_mem_degenRegion hq_mem] at hlt
    exact lt_irrefl _ hlt
  · simp_rw [hyperAngleExt_of_admissible hadm]
    have harea := hyperArea_pos hadm; rw [hyperArea_def] at harea; linarith

/-! ### Edge Cosine Comparability and Asymptotic Angle Decay as $f_i \to +\infty$ -/

/-- Explicit positive lower comparability constant for $\cosh l_k$ when $\varepsilon_i = 1$ and
$\varepsilon_j \in \{0, 1\}$. -/
noncomputable def hyperCoshLowerConst (ηk : ℝ) : ℝ :=
  if 0 < ηk then min 1 ηk else (1 + ηk) / 2

lemma hyperCoshLowerConst_def (ηk : ℝ) :
    hyperCoshLowerConst ηk = if 0 < ηk then min 1 ηk else (1 + ηk) / 2 := rfl

lemma hyperCoshLowerConst_pos {εj ηk : ℝ} (hεj : εj = 0 ∨ εj = 1) (hedge : 0 < εj + ηk) :
    0 < hyperCoshLowerConst ηk := by
  rw [hyperCoshLowerConst_def]; split_ifs with hpos
  · exact lt_min zero_lt_one hpos
  · rcases hεj with rfl | rfl <;> linarith

/-- Upper edge-cosine comparability bound:
$\cosh l_{ij} \le (1 + |\eta_k|)(C_i C_j + S_i S_j)$. -/
theorem hyperCoshEdgeLen_le_one_add_abs_mul {ε η u : Fin 3 → ℝ}
    (hε : ∀ a, ε a = 0 ∨ ε a = 1) (hu : HyperParamValid ε u) {i j : Fin 3} (hij : i ≠ j) :
    let k := triOther i j
    hyperCoshEdgeLen ε η u k ≤
      (1 + |η k|) * (hyperVertexCosh (ε i) (u i) * hyperVertexCosh (ε j) (u j) +
        hyperVertexSinh (ε i) (u i) * hyperVertexSinh (ε j) (u j)) := by
  intro k
  have hCi := hyperVertexCosh_pos (hε i) (hu i); have hCj := hyperVertexCosh_pos (hε j) (hu j)
  have hSi := hyperVertexSinh_pos (hε i) (hu i); have hSj := hyperVertexSinh_pos (hε j) (hu j)
  rw [show k = triOther i j from rfl, hyperCoshEdgeLen_eq_of_other hij]
  have hle : η (triOther i j) ≤ 1 + |η (triOther i j)| := by
    linarith [le_abs_self (η (triOther i j))]
  have h1 : 0 ≤ |η (triOther i j)| *
      (hyperVertexCosh (ε i) (u i) * hyperVertexCosh (ε j) (u j)) := by positivity
  linarith [mul_le_mul_of_nonneg_right hle (show 0 ≤ hyperVertexSinh (ε i) (u i) *
    hyperVertexSinh (ε j) (u j) by positivity)]

/-- Lower edge-cosine comparability bound: under `HyperTriStructCond ε η`, `HyperParamValid ε u`,
and `ε i = 1`, for `j ≠ i` with `k = triOther i j`, `0 < hyperCoshLowerConst (η k)` and
$\lambda(\eta_k)(C_i C_j + S_i S_j) \le \cosh l_k$. -/
theorem hyperCoshEdgeLen_ge_mul_add {ε η u : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (hu : HyperParamValid ε u) {i j : Fin 3} (hεi : ε i = 1) (hij : i ≠ j) :
    let k := triOther i j
    0 < hyperCoshLowerConst (η k) ∧
      hyperCoshLowerConst (η k) * (hyperVertexCosh (ε i) (u i) * hyperVertexCosh (ε j) (u j) +
        hyperVertexSinh (ε i) (u i) * hyperVertexSinh (ε j) (u j)) ≤
          hyperCoshEdgeLen ε η u k := by
  intro k
  have hk_ends : (triNext k = i ∧ triPrev k = j) ∨ (triNext k = j ∧ triPrev k = i) := by
    dsimp only [k]; revert hij; fin_cases i <;> fin_cases j <;> decide
  have hedge : 0 < ε j + η k := by
    have he := (h.2 k).2.2.1
    rcases hk_ends with ⟨hn, hp⟩ | ⟨hn, hp⟩ <;> rw [hn, hp, hεi] at he <;> linarith
  refine ⟨hyperCoshLowerConst_pos (h.1 j) hedge, ?_⟩
  have hCi := hyperVertexCosh_pos (h.1 i) (hu i); have hCj := hyperVertexCosh_pos (h.1 j) (hu j)
  have hSi := hyperVertexSinh_pos (h.1 i) (hu i); have hSj := hyperVertexSinh_pos (h.1 j) (hu j)
  rw [show k = triOther i j from rfl, hyperCoshEdgeLen_eq_of_other hij, hyperCoshLowerConst_def]
  split_ifs with hpos
  · nlinarith [min_le_left 1 (η (triOther i j)), min_le_right 1 (η (triOther i j)),
      mul_pos hCi hCj, mul_pos hSi hSj]
  · push Not at hpos
    have hεj : ε j = 1 := (h.1 j).resolve_left fun hz ↦ by linarith
    have hS_lt : ∀ m : Fin 3, ε m = 1 →
        hyperVertexSinh (ε m) (u m) < hyperVertexCosh (ε m) (u m) := fun m hm ↦ by
      have hsq : hyperVertexCosh (ε m) (u m) ^ 2 - hyperVertexSinh (ε m) (u m) ^ 2 = 1 := by
        simpa [hm] using hyperVertexCosh_sq_sub_mul_sinh_sq (h.1 m)
          (one_sub_mul_exp_two_pos (h.1 m) (hu m)).ne'
      have hpos_m := hyperVertexCosh_pos (h.1 m) (hu m)
      nlinarith [sq_nonneg (hyperVertexCosh (ε m) (u m) - hyperVertexSinh (ε m) (u m))]
    have hmul := mul_lt_mul'' (hS_lt i hεi) (hS_lt j hεj) hSi.le hSj.le
    nlinarith [mul_le_mul_of_nonpos_left hmul.le hpos]

private lemma cosh_sub_div_cosh_add_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.cosh (a - b) / Real.cosh (a + b) < 1 / min (Real.cosh a) (Real.cosh b) := by
  have hsum_pos : 0 < Real.cosh (a + b) := Real.cosh_pos _
  have hmin_pos : 0 < min (Real.cosh a) (Real.cosh b) := lt_min (Real.cosh_pos _) (Real.cosh_pos _)
  rw [div_lt_div_iff₀ hsum_pos hmin_pos, one_mul]
  have hprod_lt : Real.cosh a * Real.cosh b < Real.cosh (a + b) := by
    rw [Real.cosh_add]; linarith [mul_pos (Real.sinh_pos_iff.mpr ha) (Real.sinh_pos_iff.mpr hb)]
  rcases le_total a b with hab | hab
  · have hsub_le : Real.cosh (a - b) ≤ Real.cosh b := by
      rw [Real.cosh_le_cosh, abs_of_nonpos (by linarith), abs_of_pos hb]; linarith
    exact (mul_le_mul hsub_le (min_le_left _ _) hmin_pos.le (Real.cosh_pos _).le).trans_lt
      (mul_comm (Real.cosh b) (Real.cosh a) ▸ hprod_lt)
  · have hsub_le : Real.cosh (a - b) ≤ Real.cosh a := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith), abs_of_pos ha]; linarith
    exact (mul_le_mul hsub_le (min_le_right _ _) hmin_pos.le (Real.cosh_pos _).le).trans_lt hprod_lt

private lemma hyperCosAngle_gt_of_large_sinh {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {i : Fin 3} (hεi : ε i = 1) {del : ℝ} (hdel : 0 < del) (hdel_le : del ≤ 2) {f : Fin 3 → ℝ}
    (hadm : IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a)))
    (hS_gt : max 1 (max (8 / (min (hyperCoshLowerConst (η (triPrev i)))
        (hyperCoshLowerConst (η (triNext i))) * del))
      (Real.sqrt (8 * (1 + |η i|) / (min (hyperCoshLowerConst (η (triPrev i)))
        (hyperCoshLowerConst (η (triNext i))) ^ 2 * del)))) <
      hyperVertexSinh (ε i) (hyperUOfF (ε i) (f i))) :
    1 - del < hyperCosAngle ε η (fun a ↦ hyperUOfF (ε a) (f a)) i := by
  set j := triNext i; set k := triPrev i
  have hij : i ≠ j := (triNext_ne_self i).symm; have hik : i ≠ k := (triPrev_ne_self i).symm
  have hjk : j ≠ k := triNext_ne_triPrev i
  have ho_ij : triOther i j = k := by dsimp only [j, k]; fin_cases i <;> decide
  have ho_ik : triOther i k = j := by dsimp only [j, k]; fin_cases i <;> decide
  have ho_jk : triOther j k = i := by dsimp only [j, k]; fin_cases i <;> decide
  set u := fun a ↦ hyperUOfF (ε a) (f a); have hu := hyperParamValid_hyperUOfF ε f
  have hlk_c := ho_ij ▸ (hyperCoshEdgeLen_ge_mul_add h hu hεi hij).1
  have hlj_c := ho_ik ▸ (hyperCoshEdgeLen_ge_mul_add h hu hεi hik).1
  set lam := min (hyperCoshLowerConst (η k)) (hyperCoshLowerConst (η j))
  have hlam : 0 < lam := lt_min hlk_c hlj_c
  set mu := 1 + |η i|; have hmu : 0 < mu := by positivity
  let Ci := hyperVertexCosh (ε i) (u i); let Si := hyperVertexSinh (ε i) (u i)
  let Cj := hyperVertexCosh (ε j) (u j); let Sj := hyperVertexSinh (ε j) (u j)
  let Ck := hyperVertexCosh (ε k) (u k); let Sk := hyperVertexSinh (ε k) (u k)
  have hSi_pos := hyperVertexSinh_pos (h.1 i) (hu i)
  have hSj_pos := hyperVertexSinh_pos (h.1 j) (hu j)
  have hSk_pos := hyperVertexSinh_pos (h.1 k) (hu k)
  have hCi_pos := hyperVertexCosh_pos (h.1 i) (hu i)
  have hCj_pos := hyperVertexCosh_pos (h.1 j) (hu j)
  have hCk_pos := hyperVertexCosh_pos (h.1 k) (hu k)
  have hCi_gt_Si : Si < Ci := by
    have hsq : Ci ^ 2 - Si ^ 2 = 1 := by
      have h1 := hyperVertexCosh_sq_sub_mul_sinh_sq (ε := ε i) (t := u i) (h.1 i)
        (one_sub_mul_exp_two_pos (h.1 i) (hu i)).ne'
      change Ci ^ 2 - ε i * Si ^ 2 = 1 at h1; rwa [hεi, one_mul] at h1
    nlinarith [sq_nonneg (Ci - Si), hCi_pos]
  let lk := hyperEdgeLen ε η u k; let lj := hyperEdgeLen ε η u j; let li := hyperEdgeLen ε η u i
  have hlk_pos := hadm.hyperEdgeLen_pos k; have hlj_pos := hadm.hyperEdgeLen_pos j
  have hck_ge : lam * (Ci * Cj + Si * Sj) ≤ Real.cosh lk := by
    change _ ≤ Real.cosh (hyperEdgeLen ε η u k)
    rw [hyperEdgeLen_def, Real.cosh_arcosh (hadm.2.1 k).le]
    have hge := (hyperCoshEdgeLen_ge_mul_add h hu hεi hij).2; rw [ho_ij] at hge
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hge
  have hcj_ge : lam * (Ci * Ck + Si * Sk) ≤ Real.cosh lj := by
    change _ ≤ Real.cosh (hyperEdgeLen ε η u j)
    rw [hyperEdgeLen_def, Real.cosh_arcosh (hadm.2.1 j).le]
    have hge := (hyperCoshEdgeLen_ge_mul_add h hu hεi hik).2; rw [ho_ik] at hge
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hge
  have hci_le : Real.cosh li ≤ mu * (Cj * Ck + Sj * Sk) := by
    change Real.cosh (hyperEdgeLen ε η u i) ≤ _
    rw [hyperEdgeLen_def, Real.cosh_arcosh (hadm.2.1 i).le, ← ho_jk]
    simpa [ho_jk, mu, Cj, Ck, Sj, Sk] using hyperCoshEdgeLen_le_one_add_abs_mul (η := η) h.1 hu hjk
  let nu := Real.cosh (lj - lk) / Real.cosh (lj + lk)
  let om := Real.cosh li / Real.cosh (lj + lk)
  have hsum_pos : 0 < Real.cosh (lj + lk) := Real.cosh_pos _
  have hnu_ub : nu < 1 / (lam * Si) := by
    have hmin_ge : lam * Si < min (Real.cosh lj) (Real.cosh lk) := by
      refine lt_min ((mul_lt_mul_of_pos_left hCi_gt_Si hlam).trans_le ?_)
        ((mul_lt_mul_of_pos_left hCi_gt_Si hlam).trans_le ?_)
      · have hCk1 := mul_le_mul_of_nonneg_left (one_le_hyperVertexCosh (h.1 k) (hu k)) hCi_pos.le
        exact (mul_le_mul_of_nonneg_left (by linarith [mul_pos hSi_pos hSk_pos]) hlam.le).trans
          hcj_ge
      · have hCj1 := mul_le_mul_of_nonneg_left (one_le_hyperVertexCosh (h.1 j) (hu j)) hCi_pos.le
        exact (mul_le_mul_of_nonneg_left (by linarith [mul_pos hSi_pos hSj_pos]) hlam.le).trans
          hck_ge
    exact (cosh_sub_div_cosh_add_lt hlj_pos hlk_pos).trans
      ((one_div_lt_one_div (lt_min (Real.cosh_pos _) (Real.cosh_pos _))
        (mul_pos hlam hSi_pos)).mpr hmin_ge)
  have hom_ub : om ≤ mu / (lam ^ 2 * Si ^ 2) := by
    have hprod_ge : lam ^ 2 * Si ^ 2 * (Cj * Ck + Sj * Sk) ≤ Real.cosh (lj + lk) := by
      have h1 : Real.cosh lj * Real.cosh lk ≤ Real.cosh (lj + lk) := by
        rw [Real.cosh_add]
        linarith [mul_pos (Real.sinh_pos_iff.mpr hlj_pos) (Real.sinh_pos_iff.mpr hlk_pos)]
      have h2 := mul_le_mul hcj_ge hck_ge (by positivity) (Real.cosh_pos _).le
      have h3 : Si ^ 2 * (Cj * Ck + Sj * Sk) ≤ (Ci * Ck + Si * Sk) * (Ci * Cj + Si * Sj) := by
        have hCi2 : Si ^ 2 ≤ Ci ^ 2 := by
          simpa only [sq] using mul_self_le_mul_self hSi_pos.le hCi_gt_Si.le
        have hsub : (Ci * Ck + Si * Sk) * (Ci * Cj + Si * Sj) -
            (Ci ^ 2 * (Cj * Ck) + Si ^ 2 * (Sj * Sk)) = Ci * Si * (Ck * Sj + Cj * Sk) := by ring
        have hnn : 0 ≤ Ci * Si * (Ck * Sj + Cj * Sk) := by positivity
        linarith [mul_le_mul_of_nonneg_right hCi2 (mul_pos hCj_pos hCk_pos).le]
      exact ((by ring : lam ^ 2 * Si ^ 2 * (Cj * Ck + Sj * Sk) =
          lam ^ 2 * (Si ^ 2 * (Cj * Ck + Sj * Sk))) ▸
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans
        ((by ring : lam ^ 2 * ((Ci * Ck + Si * Sk) * (Ci * Cj + Si * Sj)) =
          (lam * (Ci * Ck + Si * Sk)) * (lam * (Ci * Cj + Si * Sj))) ▸ h2.trans h1)
    rw [div_le_div_iff₀ hsum_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_right hci_le (by positivity)).trans
      ((by ring : mu * (Cj * Ck + Sj * Sk) * (lam ^ 2 * Si ^ 2) =
        mu * (lam ^ 2 * Si ^ 2 * (Cj * Ck + Sj * Sk))) ▸
        mul_le_mul_of_nonneg_left hprod_ge hmu.le)
  have hnu_lt_del : nu < del / 8 := hnu_ub.trans <| by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [(div_lt_iff₀ (by positivity)).mp
      (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hS_gt)]
  have hom_lt_del : om < del / 8 := hom_ub.trans_lt <| by
    have hmul := mul_self_lt_mul_self (Real.sqrt_nonneg _)
      (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hS_gt)
    rw [Real.mul_self_sqrt (by positivity)] at hmul
    have hsq : 8 * mu / (lam ^ 2 * del) < Si ^ 2 := by simpa only [sq] using hmul
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [(div_lt_iff₀ (by positivity)).mp hsq]
  have h1_sub_nu : 0 < 1 - nu := by linarith
  have hcos_eq : hyperCosAngle ε η u i = (1 + nu - 2 * om) / (1 - nu) := by
    rw [hyperCosAngle_def]
    change (Real.cosh lj * Real.cosh lk - Real.cosh li) / (Real.sinh lj * Real.sinh lk) = _
    have hprod_c : 2 * (Real.cosh lj * Real.cosh lk) =
        Real.cosh (lj + lk) + Real.cosh (lj - lk) := by rw [Real.cosh_add, Real.cosh_sub]; ring
    have hprod_s : 2 * (Real.sinh lj * Real.sinh lk) =
        Real.cosh (lj + lk) - Real.cosh (lj - lk) := by rw [Real.cosh_add, Real.cosh_sub]; ring
    have hden_ne : Real.sinh lj * Real.sinh lk ≠ 0 :=
      (mul_pos (Real.sinh_pos_iff.mpr hlj_pos) (Real.sinh_pos_iff.mpr hlk_pos)).ne'
    rw [div_eq_div_iff hden_ne h1_sub_nu.ne']
    have h1nu : 1 - nu = (Real.cosh (lj + lk) - Real.cosh (lj - lk)) / Real.cosh (lj + lk) := by
      dsimp [nu]; field_simp [hsum_pos.ne']
    have hnum : 1 + nu - 2 * om = (Real.cosh (lj + lk) + Real.cosh (lj - lk) -
        2 * Real.cosh li) / Real.cosh (lj + lk) := by dsimp [nu, om]; field_simp [hsum_pos.ne']
    rw [h1nu, hnum, ← hprod_c, ← hprod_s]; field_simp [hsum_pos.ne']
  rw [hcos_eq, lt_div_iff₀ h1_sub_nu]
  have hnu_nn : 0 ≤ nu := div_nonneg (Real.cosh_pos _).le hsum_pos.le
  nlinarith [mul_nonneg hdel.le hnu_nn, mul_le_mul_of_nonneg_right hdel_le hnu_nn]

/-- Asymptotic inner-angle decay on admissible triangles: under `HyperTriStructCond ε η` and
`ε i = 1`, for every `ε_ang > 0` there exists `L > 0` such that whenever `f : Fin 3 → ℝ` induces an
admissible hyperbolic triangle and `L < f i`,
`hyperAngle ε η (fun a ↦ hyperUOfF (ε a) (f a)) i < ε_ang`. -/
theorem exists_hyperAngle_lt_of_large_f {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {i : Fin 3} (hεi : ε i = 1) {ε_ang : ℝ} (hε_ang : 0 < ε_ang) :
    ∃ L > 0, ∀ f : Fin 3 → ℝ,
      IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a)) → L < f i →
        hyperAngle ε η (fun a ↦ hyperUOfF (ε a) (f a)) i < ε_ang := by
  by_cases hpi : Real.pi ≤ ε_ang
  · exact ⟨1, zero_lt_one, fun f hadm _ ↦ (hyperAngle_lt_pi hadm i).trans_le hpi⟩
  · push Not at hpi
    set del := 1 - Real.cos ε_ang
    have hcos_lt : Real.cos ε_ang < 1 := Real.cos_zero ▸ Real.strictAntiOn_cos
      (mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩) (mem_Icc.mpr ⟨hε_ang.le, hpi.le⟩) hε_ang
    have hdel : 0 < del := sub_pos.mpr hcos_lt
    have hdel_le : del ≤ 2 := by dsimp [del]; linarith [Real.neg_one_le_cos ε_ang]
    let B : ℝ := max (8 / (min (hyperCoshLowerConst (η (triPrev i)))
        (hyperCoshLowerConst (η (triNext i))) * del))
      (Real.sqrt (8 * (1 + |η i|) / (min (hyperCoshLowerConst (η (triPrev i)))
        (hyperCoshLowerConst (η (triNext i))) ^ 2 * del)))
    set Smin := max 1 B
    have hSmin_pos : 0 < Smin := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨Real.log Smin + 1, by linarith [Real.log_nonneg (le_max_left 1 B)], fun f hadm hfi ↦ ?_⟩
    have hS_gt : Smin < hyperVertexSinh (ε i) (hyperUOfF (ε i) (f i)) := by
      rw [hyperVertexSinh_hyperUOfF (h.1 i) (f i), ← Real.exp_log hSmin_pos]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hcos_gt := hyperCosAngle_gt_of_large_sinh h hεi hdel hdel_le hadm hS_gt
    rw [show 1 - del = Real.cos ε_ang by dsimp [del]; ring] at hcos_gt
    rw [hyperAngle_def, ← Real.arccos_cos hε_ang.le hpi.le]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos ε_ang) hcos_gt
      (abs_lt.mp (hadm.abs_hyperCosAngle_lt_one i)).2.le

/-- Global asymptotic extended-angle decay in $f$-coordinates: under `HyperTriStructCond ε η` and
`ε i = 1`, for every `ε_ang > 0` there exists `L > 0` such that for all generalized conformal
factors `f : Fin 3 → ℝ`, `L < f i` implies `hyperAngleExtF ε η f i < ε_ang`. -/
theorem exists_hyperAngleExtF_lt_of_large_f {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {i : Fin 3} (hεi : ε i = 1) {ε_ang : ℝ} (hε_ang : 0 < ε_ang) :
    ∃ L > 0, ∀ f : Fin 3 → ℝ, L < f i → hyperAngleExtF ε η f i < ε_ang := by
  set ε' := min ε_ang (Real.pi / 2); have hε' : 0 < ε' := lt_min hε_ang (by positivity)
  obtain ⟨L, hL, hbound⟩ := exists_hyperAngle_lt_of_large_f h hεi hε'
  refine ⟨L, hL, fun f hfi ↦ lt_of_lt_of_le (b := ε') ?_ (min_le_left _ _)⟩
  set u := fun a ↦ hyperUOfF (ε a) (f a); have hu := hyperParamValid_hyperUOfF ε f
  by_cases hadm : IsHyperTriAdmissible ε η u
  · rw [hyperAngleExtF_def, hyperAngleExt_of_admissible hadm]; exact hbound f hadm hfi
  · obtain ⟨q, hq_idx, hq_mem⟩ := exists_mem_hyperDegenRegion_of_not_admissible h hu hadm
    by_cases hiq : i = q
    · subst hiq; rw [mem_hyperDegenIdx] at hq_idx
      have hfi_le := (mem_hyperDegenRegionF_iff_thresh h hq_idx f).mp
        (hyperDegenRegionF_iff_hyperUOfF_mem.mpr hq_mem)
      set f_fr := Function.update f i (hyperDegenThreshF ε η i (f (triNext i)) (f (triPrev i)))
      set u_fr := fun a ↦ hyperUOfF (ε a) (f_fr a)
      have hu_fr_valid := hyperParamValid_hyperUOfF ε f_fr
      have hu_fr_fr : u_fr ∈ frontier (hyperDegenRegion ε η i) := by
        rw [mem_frontier_hyperDegenRegion_iff h hu_fr_valid hq_idx]
        simp [f_fr, hyperDegenThreshU_def, Function.update_of_ne (triNext_ne_self i),
          Function.update_of_ne (triPrev_ne_self i), hyperFOfU_hyperUOfF (h.1 _)]
      have hfr_gt_L : L < f_fr i := by
        simp only [f_fr, Function.update_self]; exact hfi.trans_le hfi_le
      have hneBot := nhdsWithin_hyperTriAdmissible_neBot_of_frontier h hu_fr_valid hu_fr_fr
      have hcont_ang : Tendsto (fun u ↦ hyperAngleExt ε η u i)
          (𝓝[{v | IsHyperTriAdmissible ε η v}] u_fr) (𝓝 (hyperAngleExt ε η u_fr i)) :=
        ((continuousOn_hyperAngleExt h i).continuousAt
          ((isOpen_hyperUDom ε).mem_nhds hu_fr_valid)).tendsto.mono_left nhdsWithin_le_nhds
      have hnhds_i : {x : ℝ | ε i = 1 → x < 0} ∈ 𝓝 (u_fr i) := by
        rw [show {x : ℝ | ε i = 1 → x < 0} = Iio 0 by ext; simp [hεi]]
        exact isOpen_Iio.mem_nhds (mem_Iio.mpr (hu_fr_valid i hεi))
      have hf_i_cont : ContinuousAt (fun v : Fin 3 → ℝ ↦ hyperFOfU (ε i) (v i)) u_fr :=
        ContinuousAt.comp (g := hyperFOfU (ε i)) (f := fun v : Fin 3 → ℝ ↦ v i)
          ((contDiffOn_hyperFOfU (h.1 i)).continuousOn.continuousAt hnhds_i)
          (continuous_apply i).continuousAt
      have hev_le : ∀ᶠ v in 𝓝[{v | IsHyperTriAdmissible ε η v}] u_fr,
          hyperAngleExt ε η v i ≤ ε' := by
        filter_upwards [self_mem_nhdsWithin,
          (hf_i_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (Ioi_mem_nhds ((hyperFOfU_hyperUOfF (h.1 i) (f_fr i)).symm ▸ hfr_gt_L)),
          ((isOpen_hyperUDom ε).mem_nhds hu_fr_valid |> nhdsWithin_le_nhds)]
          with v hv_adm hv_gt hv_dom
        rw [hyperAngleExt_of_admissible hv_adm]
        have hv_eq : (fun a ↦ hyperUOfF (ε a) (hyperFOfU (ε a) (v a))) = v :=
          funext fun a ↦ hyperUOfF_hyperFOfU (h.1 a) (hv_dom a)
        rw [← hv_eq]; exact (hbound _ (hv_eq.symm ▸ hv_adm) hv_gt).le
      have hpi_le := le_of_tendsto hcont_ang hev_le
      rw [hyperAngleExt_of_mem_degenRegion
        ((closure_inter_hyperUDom_hyperDegenRegion h i).subset ⟨hu_fr_fr.1, hu_fr_valid⟩)] at hpi_le
      linarith [min_le_right ε_ang (Real.pi / 2), Real.pi_pos]
    · rw [hyperAngleExtF_def, hyperAngleExt_of_mem_degenRegion_of_ne h hq_mem hiq]; exact hε'

/-- Global asymptotic extended-angle decay in $u$-coordinates: under `HyperTriStructCond ε η` and
`ε i = 1`, for every `ε_ang > 0` there exists `c < 0` such that for all `u ∈ hyperUDom ε`,
`c < u i` implies `hyperAngleExt ε η u i < ε_ang`. -/
theorem exists_hyperAngleExt_lt_of_near_zero {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {i : Fin 3} (hεi : ε i = 1) {ε_ang : ℝ} (hε_ang : 0 < ε_ang) :
    ∃ c < 0, ∀ u : Fin 3 → ℝ, HyperParamValid ε u → c < u i →
      hyperAngleExt ε η u i < ε_ang := by
  obtain ⟨L, _, hbound⟩ := exists_hyperAngleExtF_lt_of_large_f h hεi hε_ang
  refine ⟨hyperUOfF 1 L, hyperUOfF_neg_of_one L, fun u hu hui ↦ ?_⟩
  have hu_eq : (fun a ↦ hyperUOfF (ε a) (hyperFOfU (ε a) (u a))) = u :=
    funext fun a ↦ hyperUOfF_hyperFOfU (h.1 a) (hu a)
  have hfi : L < hyperFOfU (ε i) (u i) := by
    have hlt := strictMonoOn_hyperFOfU (ε := 1) (Or.inr rfl)
      (fun _ ↦ hyperUOfF_neg_of_one L) (fun _ ↦ hu i hεi) hui
    rwa [hyperFOfU_hyperUOfF (Or.inr rfl), ← hεi] at hlt
  have hres := hbound (fun a ↦ hyperFOfU (ε a) (u a)) hfi
  rwa [hyperAngleExtF_def, hu_eq] at hres

/-! ### Concrete `[Nontrivial]` Witnesses -/

/-- Positive admissible witness: on the equilateral hyperbolic vertex-scaling triangle
($\varepsilon \equiv 0, \eta \equiv 1, u \equiv 0$), `hyperAngleExt` agrees with `hyperAngle` and
has sum strictly less than $\pi$. -/
lemma hyperAngleExt_equilateral_zero_witness :
    (∀ i : Fin 3, hyperAngleExt (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) i =
      hyperAngle (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) i) ∧
      ∑ i : Fin 3, hyperAngleExt (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) i < Real.pi := by
  have hcond : HyperTriStructCond (fun _ ↦ 0) (fun _ ↦ 1) :=
    ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  refine ⟨fun i ↦ hyperAngleExt_of_admissible isHyperTriAdmissible_equilateral_zero i, ?_⟩
  exact (hyperAngleExt_sum_lt_pi_iff hcond isHyperTriAdmissible_equilateral_zero.1).mpr
    isHyperTriAdmissible_equilateral_zero

/-- Degenerate frontier & angle witness: for hyperbolic vertex scaling ($\varepsilon \equiv 0,
\eta \equiv 1$), $(0, 0, \varphi_2(0, 0))$ lies on `frontier (hyperDegenRegion ... 2) ∩ hyperUDom`
with `hyperAngleExt ... 2 = π` and `hyperAngleExt ... 0 = 0`. -/
lemma mem_frontier_and_hyperAngleExt_vertexScaling_witness :
    let u₀ : Fin 3 → ℝ := ![0, 0, hyperDegenThreshU (fun _ ↦ 0) (fun _ ↦ 1) 2 0 0]
    u₀ ∈ frontier (hyperDegenRegion (fun _ ↦ 0) (fun _ ↦ 1) 2) ∧
      HyperParamValid (fun _ ↦ 0) u₀ ∧
      hyperAngleExt (fun _ ↦ 0) (fun _ ↦ 1) u₀ 2 = Real.pi ∧
      hyperAngleExt (fun _ ↦ 0) (fun _ ↦ 1) u₀ 0 = 0 := by
  intro u₀
  have hcond : HyperTriStructCond (fun _ ↦ 0) (fun _ ↦ 1) :=
    ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  have hcoeff : 0 < hyperDegenCoeff (fun _ ↦ 0) (fun _ ↦ 1) 2 := by
    rw [hyperDegenCoeff_def]; norm_num
  have hu₀ : HyperParamValid (fun _ ↦ 0) u₀ := fun _ h1 ↦ absurd h1 zero_ne_one
  have hfr : u₀ ∈ frontier (hyperDegenRegion (fun _ ↦ 0) (fun _ ↦ 1) 2) := by
    rw [mem_frontier_hyperDegenRegion_iff hcond hu₀ hcoeff]; simp [u₀, triNext_two, triPrev_two]
  have hmem : u₀ ∈ hyperDegenRegion (fun _ ↦ 0) (fun _ ↦ 1) 2 :=
    (closure_inter_hyperUDom_hyperDegenRegion hcond 2).subset ⟨hfr.1, hu₀⟩
  exact ⟨hfr, hu₀, hyperAngleExt_of_mem_degenRegion hmem,
    hyperAngleExt_of_mem_degenRegion_of_ne hcond hmem (by decide)⟩

end DiscreteConformal
