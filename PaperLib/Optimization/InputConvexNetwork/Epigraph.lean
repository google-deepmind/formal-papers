module

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Optimization.InputConvexNetwork.Basic

/-!
# Epigraph Reformulations and Optimality Tightness for Input Convex Neural Networks

Optimization infrastructure for exact epigraph relaxations of input convex neural
networks (FICNNs) and general multi-surrogate composite objectives:

1. **Abstract multi-surrogate and single-surrogate epigraph tightness**: for any finite family of
   epigraph-dominated surrogates `IsEpigraphDominated` combined with an analytical term `g` and
   positive weights `lam r > 0`, every minimizer of the relaxed epigraph problem attains exact
   forward-pass outputs, yields a canonical tightened minimizer, projects onto an exact minimizer
   on `S`, and preserves infima unconditionally.
2. **FICNN ReLU LP epigraph reformulation**: linear hidden-layer epigraph inequalities
   `Ficnn.IsEpigraphHidden`, full LP feasibility `Ficnn.IsEpigraphFeasible`, exact ReLU equations
   `Ficnn.IsExactReluHidden`, convexity of the LP epigraph set, slack-tightening dominance under
   `Ficnn.IsNonnegWeights`, single-surrogate LP tightness, and multi-surrogate FICNN tightness.
3. **Convex monotone output activation epigraph and `Real.softplus`**: epigraph feasibility
   `Ficnn.IsActEpigraphFeasible`, convexity for convex `ψ`, dominance and binding optimality for
   monotone `ψ`, and the `Real.softplus` specialization (tightness of both Softplus and ReLU).
4. **Nontrivial `Fin 2` witnesses and sharpness counterexamples**: positive and negative witnesses
   for `IsEpigraphDominated`, `Ficnn.IsEpigraphFeasible`, `Ficnn.IsExactReluHidden`, and
   `Ficnn.IsActEpigraphFeasible Real.softplus`, together with explicit `Fin 2` counterexamples
   demonstrating sharpness of `Ficnn.IsNonnegWeights` and positivity of the weight `λ > 0`.

## Main declarations

- **Abstract epigraph tightness**: `Optimization.IsEpigraphDominated`,
  `Optimization.IsEpigraphDominated.fwd_mem`, `Optimization.IsEpigraphDominated.le_of_epigraph`,
  `Optimization.multiSurrogate_epigraph_nonempty_iff`,
  `Optimization.multiSurrogate_epigraph_obj_le`,
  `Optimization.multiSurrogate_epigraph_bddBelow_iff`,
  `Optimization.multiSurrogate_epigraph_isMinOn_iff`,
  `Optimization.multiSurrogate_epigraph_tight_at_opt`,
  `Optimization.multiSurrogate_epigraph_sInf_eq`, `Optimization.singleSurrogate_epigraph_obj_le`,
  `Optimization.singleSurrogate_epigraph_isMinOn_iff`,
  `Optimization.singleSurrogate_epigraph_tight_at_opt`,
  `Optimization.singleSurrogate_epigraph_sInf_eq`.
- **FICNN ReLU LP epigraph reformulation**: `Optimization.Ficnn.HiddenState`,
  `Optimization.Ficnn.epigraphOutput`, `Optimization.Ficnn.epigraphOutput_evalHidden`,
  `Optimization.Ficnn.IsEpigraphHidden`, `Optimization.Ficnn.IsEpigraphFeasible`,
  `Optimization.Ficnn.IsExactReluHidden`, `Optimization.Ficnn.isExactReluHidden_evalHidden`,
  `Optimization.Ficnn.isExactReluHidden_iff_eq_evalHidden`,
  `Optimization.Ficnn.isEpigraphHidden_evalHidden`, `Optimization.Ficnn.isEpigraphFeasible_eval`,
  `Optimization.Ficnn.convex_epigraphSet`, `Optimization.Ficnn.evalHidden_le_of_isEpigraphHidden`,
  `Optimization.Ficnn.eval_le_of_isEpigraphFeasible`,
  `Optimization.Ficnn.isEpigraphDominated_evalScalar`, `Optimization.Ficnn.epigraph_lp_tightness`,
  `Optimization.Ficnn.epigraph_lp_isMinOn_iff`, `Optimization.Ficnn.epigraph_lp_sInf_eq`,
  `Optimization.Ficnn.multiSurrogate_lp_tightness`,
  `Optimization.Ficnn.multiSurrogate_lp_isMinOn_iff`.
- **Output activation epigraph and `Real.softplus`**: `Optimization.Ficnn.IsActEpigraphFeasible`,
  `Optimization.Ficnn.convex_actEpigraphSet`, `Optimization.Ficnn.isEpigraphDominated_act`,
  `Optimization.Ficnn.actEpigraph_tight_at_opt`, `Optimization.Ficnn.softplus_epigraph_convex`,
  `Optimization.Ficnn.isEpigraphDominated_softplus`,
  `Optimization.Ficnn.softplus_epigraph_tight_at_opt`.
- **Nontrivial `Fin 2` witnesses and sharpness counterexamples**:
  `Optimization.exists_isEpigraphDominated_fin2`,
  `Optimization.exists_not_isEpigraphDominated_fin2`,
  `Optimization.exists_ficnn_isEpigraphFeasible_fin2`,
  `Optimization.exists_ficnn_not_isEpigraphFeasible_fin2`,
  `Optimization.exists_ficnn_softplus_epigraph_witnesses_fin2`,
  `Optimization.exists_ficnn_epigraph_unbounded_of_neg_weight_fin2`,
  `Optimization.exists_ficnn_epigraph_unbounded_of_neg_coeff_fin2`.

## References

* Yu Liu, Jan Kronqvist, Fabricio Oliveira, *Input convex neural networks as surrogates in
  mathematical optimisation*, arXiv:2608.09707 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix

namespace Optimization

/-! ### 1. Abstract Multi-Surrogate and Single-Surrogate Epigraph Tightness -/

section AbstractEpigraph

/-- An epigraph relaxation predicate `E : X → H → ℝ → Prop` is *epigraph-dominated* by a target
function `f : X → ℝ` with forward witness map `hFwd : X → H` if `(hFwd x, f x)` is feasible for
every input `x`, and every feasible pair `(h, y)` upper-bounds `f x`. -/
def IsEpigraphDominated {X H : Type*} (f : X → ℝ) (E : X → H → ℝ → Prop) (hFwd : X → H) : Prop :=
  (∀ x, E x (hFwd x) (f x)) ∧ (∀ x h y, E x h y → f x ≤ y)

theorem isEpigraphDominated_def {X H : Type*} (f : X → ℝ) (E : X → H → ℝ → Prop) (hFwd : X → H) :
    IsEpigraphDominated f E hFwd = ((∀ x, E x (hFwd x) (f x)) ∧ (∀ x h y, E x h y → f x ≤ y)) :=
  rfl

@[simp, grind =]
theorem isEpigraphDominated_iff {X H : Type*} (f : X → ℝ) (E : X → H → ℝ → Prop) (hFwd : X → H) :
    IsEpigraphDominated f E hFwd ↔ (∀ x, E x (hFwd x) (f x)) ∧ (∀ x h y, E x h y → f x ≤ y) :=
  Iff.rfl

/-- Canonical forward-pass feasibility extracted from `IsEpigraphDominated`. -/
theorem IsEpigraphDominated.fwd_mem {X H : Type*} {f : X → ℝ} {E : X → H → ℝ → Prop}
    {hFwd : X → H} (hdom : IsEpigraphDominated f E hFwd) (x : X) : E x (hFwd x) (f x) :=
  hdom.1 x

/-- Lower-bound dominance extracted from `IsEpigraphDominated`. -/
theorem IsEpigraphDominated.le_of_epigraph {X H : Type*} {f : X → ℝ} {E : X → H → ℝ → Prop}
    {hFwd : X → H} (hdom : IsEpigraphDominated f E hFwd) {x : X} {h : H} {y : ℝ}
    (hE : E x h y) : f x ≤ y :=
  hdom.2 x h y hE

/-- The multi-surrogate epigraph feasible set is nonempty iff the decision set `S` is nonempty. -/
theorem multiSurrogate_epigraph_nonempty_iff {X κ : Type*} {H : κ → Type*} {S : Set X}
    {f : κ → X → ℝ} {E : (r : κ) → X → H r → ℝ → Prop} {hFwd : (r : κ) → X → H r}
    (hdom : ∀ r, IsEpigraphDominated (f r) (E r) (hFwd r)) :
    ({p : X × ((r : κ) → H r) × (κ → ℝ) | p.1 ∈ S ∧ ∀ r, E r p.1 (p.2.1 r) (p.2.2 r)}).Nonempty ↔
      S.Nonempty :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, hp.1⟩,
    fun ⟨x, hx⟩ ↦ ⟨(x, fun r ↦ hFwd r x, fun r ↦ f r x), hx, fun r ↦ (hdom r).fwd_mem x⟩⟩

section MultiSurrogate

variable {X κ : Type*} [Fintype κ] {H : κ → Type*}

/-- Objective monotonicity for a finite family of epigraph-dominated surrogates combined with an
analytical term `g` and nonnegative weights `lam`: every epigraph-feasible point upper-bounds the
exact forward-pass objective. -/
theorem multiSurrogate_epigraph_obj_le {g : X → ℝ} {lam : κ → ℝ} {f : κ → X → ℝ}
    {E : (r : κ) → X → H r → ℝ → Prop} {hFwd : (r : κ) → X → H r}
    (hlam : ∀ r, 0 ≤ lam r) (hdom : ∀ r, IsEpigraphDominated (f r) (E r) (hFwd r))
    {x : X} {h : (r : κ) → H r} {y : κ → ℝ} (hE : ∀ r, E r x (h r) (y r)) :
    g x + ∑ r, lam r * f r x ≤ g x + ∑ r, lam r * y r :=
  add_le_add_right
    (Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_left ((hdom r).le_of_epigraph (hE r)) (hlam r))
    (g x)

/-- Boundedness below of the multi-surrogate epigraph objective image is equivalent to boundedness
below of the exact forward-pass objective image on `S`. -/
theorem multiSurrogate_epigraph_bddBelow_iff {S : Set X} {g : X → ℝ} {lam : κ → ℝ}
    {f : κ → X → ℝ} {E : (r : κ) → X → H r → ℝ → Prop} {hFwd : (r : κ) → X → H r}
    (hlam : ∀ r, 0 ≤ lam r) (hdom : ∀ r, IsEpigraphDominated (f r) (E r) (hFwd r)) :
    BddBelow ((fun p : X × ((r : κ) → H r) × (κ → ℝ) ↦ g p.1 + ∑ r, lam r * p.2.2 r) ''
        {p | p.1 ∈ S ∧ ∀ r, E r p.1 (p.2.1 r) (p.2.2 r)}) ↔
      BddBelow ((fun x ↦ g x + ∑ r, lam r * f r x) '' S) := by
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨b, ?_⟩, fun ⟨b, hb⟩ ↦ ⟨b, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hb ⟨(x, fun r ↦ hFwd r x, fun r ↦ f r x), ⟨hx, fun r ↦ (hdom r).fwd_mem x⟩, rfl⟩
  · rintro _ ⟨p, ⟨hpS, hpE⟩, rfl⟩
    exact (hb ⟨p.1, hpS, rfl⟩).trans (multiSurrogate_epigraph_obj_le hlam hdom hpE)

/-- Equivalence of optimality at canonical forward-pass points: under nonnegative weights `lam`,
the canonical forward-pass tuple `(xOpt, hFwd · xOpt, f · xOpt)` minimizes the multi-surrogate
epigraph problem if and only if `xOpt` minimizes `g x + ∑ r, lam r * f r x` over `S`. -/
theorem multiSurrogate_epigraph_isMinOn_iff {S : Set X} {g : X → ℝ} {lam : κ → ℝ}
    {f : κ → X → ℝ} {E : (r : κ) → X → H r → ℝ → Prop} {hFwd : (r : κ) → X → H r}
    (hlam : ∀ r, 0 ≤ lam r) (hdom : ∀ r, IsEpigraphDominated (f r) (E r) (hFwd r)) (xOpt : X) :
    IsMinOn (fun p : X × ((r : κ) → H r) × (κ → ℝ) ↦ g p.1 + ∑ r, lam r * p.2.2 r)
        {p | p.1 ∈ S ∧ ∀ r, E r p.1 (p.2.1 r) (p.2.2 r)}
        (xOpt, fun r ↦ hFwd r xOpt, fun r ↦ f r xOpt) ↔
      IsMinOn (fun x ↦ g x + ∑ r, lam r * f r x) S xOpt :=
  ⟨fun hmin x hx ↦ @hmin (x, fun r ↦ hFwd r x, fun r ↦ f r x) ⟨hx, fun r ↦ (hdom r).fwd_mem x⟩,
    fun hmin p hp ↦ (@hmin p.1 hp.1).trans (multiSurrogate_epigraph_obj_le hlam hdom hp.2)⟩

/-- Tightness of a multi-surrogate epigraph relaxation at every optimal solution under strictly
positive weights `lam r > 0`: at any optimal feasible tuple `(xOpt, hOpt, yOpt)`, every surrogate
output equals its exact forward-pass value (`yOpt r = f r xOpt`), the tightened forward-pass tuple
is also optimal with the same objective value, and `xOpt` minimizes the exact composite objective
over `S`. -/
theorem multiSurrogate_epigraph_tight_at_opt {S : Set X} {g : X → ℝ} {lam : κ → ℝ}
    {f : κ → X → ℝ} {E : (r : κ) → X → H r → ℝ → Prop} {hFwd : (r : κ) → X → H r}
    (hlam : ∀ r, 0 < lam r) (hdom : ∀ r, IsEpigraphDominated (f r) (E r) (hFwd r))
    {xOpt : X} {hOpt : (r : κ) → H r} {yOpt : κ → ℝ}
    (hx : xOpt ∈ S) (hE : ∀ r, E r xOpt (hOpt r) (yOpt r))
    (hmin : IsMinOn (fun p : X × ((r : κ) → H r) × (κ → ℝ) ↦ g p.1 + ∑ r, lam r * p.2.2 r)
      {p | p.1 ∈ S ∧ ∀ r, E r p.1 (p.2.1 r) (p.2.2 r)} (xOpt, hOpt, yOpt)) :
    (∀ r, yOpt r = f r xOpt) ∧
    IsMinOn (fun p : X × ((r : κ) → H r) × (κ → ℝ) ↦ g p.1 + ∑ r, lam r * p.2.2 r)
      {p | p.1 ∈ S ∧ ∀ r, E r p.1 (p.2.1 r) (p.2.2 r)}
      (xOpt, fun r ↦ hFwd r xOpt, fun r ↦ f r xOpt) ∧
    IsMinOn (fun x ↦ g x + ∑ r, lam r * f r x) S xOpt := by
  have hle : g xOpt + ∑ r, lam r * yOpt r ≤ g xOpt + ∑ r, lam r * f r xOpt :=
    @hmin (xOpt, fun r ↦ hFwd r xOpt, fun r ↦ f r xOpt) ⟨hx, fun r ↦ (hdom r).fwd_mem xOpt⟩
  have hterm_nonneg : ∀ r ∈ (Finset.univ : Finset κ), 0 ≤ lam r * (yOpt r - f r xOpt) :=
    fun r _ ↦ mul_nonneg (hlam r).le (sub_nonneg.mpr ((hdom r).le_of_epigraph (hE r)))
  have hsum_nonpos : ∑ r : κ, lam r * (yOpt r - f r xOpt) ≤ 0 := by
    have hsplit : ∑ r : κ, lam r * (yOpt r - f r xOpt) =
        (∑ r : κ, lam r * yOpt r) - ∑ r : κ, lam r * f r xOpt := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hsum_zero : ∑ r : κ, lam r * (yOpt r - f r xOpt) = 0 :=
    le_antisymm hsum_nonpos (Finset.sum_nonneg hterm_nonneg)
  have hy_eq : ∀ r, yOpt r = f r xOpt := fun r ↦ by
    have hr := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero r (Finset.mem_univ r)
    exact (mul_eq_zero.mp hr).resolve_left (ne_of_gt (hlam r)) |> sub_eq_zero.mp
  have hmin_fwd :
      IsMinOn (fun p : X × ((r : κ) → H r) × (κ → ℝ) ↦ g p.1 + ∑ r, lam r * p.2.2 r)
        {p | p.1 ∈ S ∧ ∀ r, E r p.1 (p.2.1 r) (p.2.2 r)}
        (xOpt, fun r ↦ hFwd r xOpt, fun r ↦ f r xOpt) := fun p hp ↦ by
    have hstep : g xOpt + ∑ r, lam r * yOpt r ≤ g p.1 + ∑ r, lam r * p.2.2 r := @hmin p hp
    change g xOpt + ∑ r, lam r * f r xOpt ≤ g p.1 + ∑ r, lam r * p.2.2 r
    simpa only [hy_eq] using hstep
  exact ⟨hy_eq, hmin_fwd,
    (multiSurrogate_epigraph_isMinOn_iff (fun r ↦ (hlam r).le) hdom xOpt).mp hmin_fwd⟩

/-- Unconditional equality of infima between the multi-surrogate epigraph problem and the exact
composite forward-pass problem under nonnegative weights `lam`. -/
theorem multiSurrogate_epigraph_sInf_eq {S : Set X} {g : X → ℝ} {lam : κ → ℝ}
    {f : κ → X → ℝ} {E : (r : κ) → X → H r → ℝ → Prop} {hFwd : (r : κ) → X → H r}
    (hlam : ∀ r, 0 ≤ lam r) (hdom : ∀ r, IsEpigraphDominated (f r) (E r) (hFwd r)) :
    sInf ((fun p : X × ((r : κ) → H r) × (κ → ℝ) ↦ g p.1 + ∑ r, lam r * p.2.2 r) ''
        {p | p.1 ∈ S ∧ ∀ r, E r p.1 (p.2.1 r) (p.2.2 r)}) =
      sInf ((fun x ↦ g x + ∑ r, lam r * f r x) '' S) := by
  let objEpi : X × ((r : κ) → H r) × (κ → ℝ) → ℝ := fun p ↦ g p.1 + ∑ r, lam r * p.2.2 r
  let FEpi : Set (X × ((r : κ) → H r) × (κ → ℝ)) :=
    {p | p.1 ∈ S ∧ ∀ r, E r p.1 (p.2.1 r) (p.2.2 r)}
  let objFwd : X → ℝ := fun x ↦ g x + ∑ r, lam r * f r x
  change sInf (objEpi '' FEpi) = sInf (objFwd '' S)
  by_cases hS : S.Nonempty
  · have hne_fwd : (objFwd '' S).Nonempty := hS.image objFwd
    have hne_epi : (objEpi '' FEpi).Nonempty :=
      ((multiSurrogate_epigraph_nonempty_iff hdom).mpr hS).image objEpi
    by_cases hbdd : BddBelow (objFwd '' S)
    · have hbdd_epi : BddBelow (objEpi '' FEpi) :=
        (multiSurrogate_epigraph_bddBelow_iff hlam hdom).mpr hbdd
      have hsub : objFwd '' S ⊆ objEpi '' FEpi := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨(x, fun r ↦ hFwd r x, fun r ↦ f r x), ⟨hx, fun r ↦ (hdom r).fwd_mem x⟩, rfl⟩
      refine le_antisymm (csInf_le_csInf hbdd_epi hne_fwd hsub) (le_csInf hne_epi ?_)
      rintro _ ⟨p, ⟨hpS, hpE⟩, rfl⟩
      exact (csInf_le hbdd ⟨p.1, hpS, rfl⟩).trans (multiSurrogate_epigraph_obj_le hlam hdom hpE)
    · have hbdd_epi : ¬ BddBelow (objEpi '' FEpi) := fun h ↦
        hbdd ((multiSurrogate_epigraph_bddBelow_iff hlam hdom).mp h)
      rw [Real.sInf_of_not_bddBelow hbdd_epi, Real.sInf_of_not_bddBelow hbdd]
  · have hS_empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    have hF_empty : FEpi = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun hne ↦
        hS ((multiSurrogate_epigraph_nonempty_iff hdom).mp hne)
    rw [hS_empty, hF_empty, Set.image_empty, Set.image_empty]

end MultiSurrogate

section SingleSurrogate

variable {X H : Type*}

/-- Objective monotonicity for a single epigraph-dominated surrogate combined with an analytical
term `g` and nonnegative weight `lam`. -/
theorem singleSurrogate_epigraph_obj_le {g : X → ℝ} {lam : ℝ} {f : X → ℝ}
    {E : X → H → ℝ → Prop} {hFwd : X → H}
    (hlam : 0 ≤ lam) (hdom : IsEpigraphDominated f E hFwd)
    {x : X} {h : H} {y : ℝ} (hE : E x h y) :
    g x + lam * f x ≤ g x + lam * y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (hdom.le_of_epigraph hE) hlam) (g x)

/-- Single-surrogate equivalence of optimality at canonical forward-pass points under a nonnegative
weight `lam`. -/
theorem singleSurrogate_epigraph_isMinOn_iff {S : Set X} {g : X → ℝ} {lam : ℝ}
    {f : X → ℝ} {E : X → H → ℝ → Prop} {hFwd : X → H}
    (hlam : 0 ≤ lam) (hdom : IsEpigraphDominated f E hFwd) (xOpt : X) :
    IsMinOn (fun p : X × H × ℝ ↦ g p.1 + lam * p.2.2) {p | p.1 ∈ S ∧ E p.1 p.2.1 p.2.2}
        (xOpt, hFwd xOpt, f xOpt) ↔
      IsMinOn (fun x ↦ g x + lam * f x) S xOpt :=
  ⟨fun hmin x hx ↦ @hmin (x, hFwd x, f x) ⟨hx, hdom.fwd_mem x⟩,
    fun hmin p hp ↦ (@hmin p.1 hp.1).trans (singleSurrogate_epigraph_obj_le hlam hdom hp.2)⟩

/-- Tightness of a single-surrogate epigraph relaxation at every optimal solution under a strictly
positive weight `lam > 0`. -/
theorem singleSurrogate_epigraph_tight_at_opt {S : Set X} {g : X → ℝ} {lam : ℝ}
    {f : X → ℝ} {E : X → H → ℝ → Prop} {hFwd : X → H}
    (hlam : 0 < lam) (hdom : IsEpigraphDominated f E hFwd)
    {xOpt : X} {hOpt : H} {yOpt : ℝ}
    (hx : xOpt ∈ S) (hE : E xOpt hOpt yOpt)
    (hmin : IsMinOn (fun p : X × H × ℝ ↦ g p.1 + lam * p.2.2)
      {p | p.1 ∈ S ∧ E p.1 p.2.1 p.2.2} (xOpt, hOpt, yOpt)) :
    yOpt = f xOpt ∧
    IsMinOn (fun p : X × H × ℝ ↦ g p.1 + lam * p.2.2)
      {p | p.1 ∈ S ∧ E p.1 p.2.1 p.2.2} (xOpt, hFwd xOpt, f xOpt) ∧
    IsMinOn (fun x ↦ g x + lam * f x) S xOpt := by
  have hle : g xOpt + lam * yOpt ≤ g xOpt + lam * f xOpt :=
    @hmin (xOpt, hFwd xOpt, f xOpt) ⟨hx, hdom.fwd_mem xOpt⟩
  have hy_eq : yOpt = f xOpt :=
    le_antisymm ((mul_le_mul_iff_right₀ hlam).mp (by linarith)) (hdom.le_of_epigraph hE)
  have hmin_fwd : IsMinOn (fun p : X × H × ℝ ↦ g p.1 + lam * p.2.2)
      {p | p.1 ∈ S ∧ E p.1 p.2.1 p.2.2} (xOpt, hFwd xOpt, f xOpt) := fun p hp ↦ by
    have hstep : g xOpt + lam * yOpt ≤ g p.1 + lam * p.2.2 := @hmin p hp
    change g xOpt + lam * f xOpt ≤ g p.1 + lam * p.2.2
    rwa [← hy_eq]
  exact ⟨hy_eq, hmin_fwd, (singleSurrogate_epigraph_isMinOn_iff hlam.le hdom xOpt).mp hmin_fwd⟩

/-- Unconditional equality of infima between a single-surrogate epigraph problem and the exact
composite forward-pass problem under a nonnegative weight `lam`. -/
theorem singleSurrogate_epigraph_sInf_eq {S : Set X} {g : X → ℝ} {lam : ℝ}
    {f : X → ℝ} {E : X → H → ℝ → Prop} {hFwd : X → H}
    (hlam : 0 ≤ lam) (hdom : IsEpigraphDominated f E hFwd) :
    sInf ((fun p : X × H × ℝ ↦ g p.1 + lam * p.2.2) '' {p | p.1 ∈ S ∧ E p.1 p.2.1 p.2.2}) =
      sInf ((fun x ↦ g x + lam * f x) '' S) := by
  have hmulti := multiSurrogate_epigraph_sInf_eq (κ := Unit) (H := fun _ ↦ H) (S := S) (g := g)
    (lam := fun _ ↦ lam) (f := fun _ ↦ f) (E := fun _ ↦ E) (hFwd := fun _ ↦ hFwd)
    (fun _ ↦ hlam) (fun _ ↦ hdom)
  have hlhs :
      ((fun p : X × (Unit → H) × (Unit → ℝ) ↦ g p.1 + ∑ r : Unit, lam * p.2.2 r) ''
        {p | p.1 ∈ S ∧ ∀ r : Unit, E p.1 (p.2.1 r) (p.2.2 r)}) =
      ((fun p : X × H × ℝ ↦ g p.1 + lam * p.2.2) '' {p | p.1 ∈ S ∧ E p.1 p.2.1 p.2.2}) := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.univ_unique, Finset.sum_singleton]
    exact ⟨fun ⟨p, ⟨hpS, hpE⟩, hz⟩ ↦ ⟨(p.1, p.2.1 (), p.2.2 ()), ⟨hpS, hpE ()⟩, hz⟩,
      fun ⟨p, ⟨hpS, hpE⟩, hz⟩ ↦ ⟨(p.1, fun _ ↦ p.2.1, fun _ ↦ p.2.2), ⟨hpS, fun _ ↦ hpE⟩, hz⟩⟩
  have hrhs :
      ((fun x : X ↦ g x + ∑ _ : Unit, lam * f x) '' S) = ((fun x : X ↦ g x + lam * f x) '' S) := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
  rwa [hlhs, hrhs] at hmulti

end SingleSurrogate

end AbstractEpigraph

/-! ### 2. FICNN ReLU LP Epigraph Reformulation and Tightness -/

namespace Ficnn

section EpigraphDefs

variable {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}

/-- Collection of hidden-layer activation vectors across all `k + 1` hidden layers of a `Ficnn`. -/
abbrev HiddenState {k : ℕ} (width : Fin (k + 1) → ℕ) : Type :=
  (l : Fin (k + 1)) → Fin (width l) → ℝ

/-- Affine output layer `W^{(L)} h^{(L-1)} + S^{(L)} x + b^{(L)}` of a `Ficnn` evaluated at an
input `x` and an arbitrary hidden-state tuple `h`. -/
def epigraphOutput (net : Ficnn nIn nOut width) (x : Fin nIn → ℝ) (h : HiddenState width) :
    Fin nOut → ℝ :=
  net.outWeight *ᵥ h (Fin.last k) + net.outSkip *ᵥ x + net.outBias

theorem epigraphOutput_def (net : Ficnn nIn nOut width) (x : Fin nIn → ℝ)
    (h : HiddenState width) :
    net.epigraphOutput x h = net.outWeight *ᵥ h (Fin.last k) + net.outSkip *ᵥ x + net.outBias :=
  rfl

@[simp, grind =]
theorem epigraphOutput_apply (net : Ficnn nIn nOut width) (x : Fin nIn → ℝ)
    (h : HiddenState width) (j : Fin nOut) :
    net.epigraphOutput x h j =
      (net.outWeight *ᵥ h (Fin.last k) + net.outSkip *ᵥ x + net.outBias) j :=
  rfl

/-- Evaluating `epigraphOutput` at `net.evalHidden σ x` recovers `net.eval σ x`. -/
theorem epigraphOutput_evalHidden (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (x : Fin nIn → ℝ) :
    net.epigraphOutput x (net.evalHidden σ x) = net.eval σ x :=
  (net.eval_def σ x).symm

/-- Linear ReLU epigraph feasibility inequalities on the hidden-layer variables `h` of a `Ficnn` at
input `x`: `h^{(1)} ≥ S^{(1)} x + b^{(1)}`,
`h^{(l+2)} ≥ W^{(l+2)} h^{(l+1)} + S^{(l+2)} x + b^{(l+2)}`, and `h^{(l)} ≥ 0`. -/
def IsEpigraphHidden (net : Ficnn nIn nOut width) (x : Fin nIn → ℝ) (h : HiddenState width) :
    Prop :=
  (∀ i, (net.firstSkip *ᵥ x + net.firstBias) i ≤ h 0 i) ∧
  (∀ (l : Fin k) (i : Fin (width l.succ)),
    (net.interWeight l *ᵥ h l.castSucc + net.interSkip l *ᵥ x + net.interBias l) i ≤ h l.succ i) ∧
  (∀ (l : Fin (k + 1)) (i : Fin (width l)), 0 ≤ h l i)

theorem isEpigraphHidden_def (net : Ficnn nIn nOut width) (x : Fin nIn → ℝ)
    (h : HiddenState width) :
    net.IsEpigraphHidden x h =
      ((∀ i, (net.firstSkip *ᵥ x + net.firstBias) i ≤ h 0 i) ∧
        (∀ (l : Fin k) (i : Fin (width l.succ)),
          (net.interWeight l *ᵥ h l.castSucc + net.interSkip l *ᵥ x + net.interBias l) i ≤
            h l.succ i) ∧
        (∀ (l : Fin (k + 1)) (i : Fin (width l)), 0 ≤ h l i)) :=
  rfl

@[simp, grind =]
theorem isEpigraphHidden_iff (net : Ficnn nIn nOut width) (x : Fin nIn → ℝ)
    (h : HiddenState width) :
    net.IsEpigraphHidden x h ↔
      (∀ i, (net.firstSkip *ᵥ x + net.firstBias) i ≤ h 0 i) ∧
      (∀ (l : Fin k) (i : Fin (width l.succ)),
        (net.interWeight l *ᵥ h l.castSucc + net.interSkip l *ᵥ x + net.interBias l) i ≤
          h l.succ i) ∧
      (∀ (l : Fin (k + 1)) (i : Fin (width l)), 0 ≤ h l i) :=
  Iff.rfl

/-- Full LP epigraph feasibility of `(x, h, y)` for a `Ficnn`: hidden variables `h` satisfy
`net.IsEpigraphHidden x h` and `y = net.epigraphOutput x h`. -/
def IsEpigraphFeasible (net : Ficnn nIn nOut width) (x : Fin nIn → ℝ) (h : HiddenState width)
    (y : Fin nOut → ℝ) : Prop :=
  net.IsEpigraphHidden x h ∧ y = net.epigraphOutput x h

theorem isEpigraphFeasible_def (net : Ficnn nIn nOut width) (x : Fin nIn → ℝ)
    (h : HiddenState width) (y : Fin nOut → ℝ) :
    net.IsEpigraphFeasible x h y = (net.IsEpigraphHidden x h ∧ y = net.epigraphOutput x h) :=
  rfl

@[simp, grind =]
theorem isEpigraphFeasible_iff (net : Ficnn nIn nOut width) (x : Fin nIn → ℝ)
    (h : HiddenState width) (y : Fin nOut → ℝ) :
    net.IsEpigraphFeasible x h y ↔ net.IsEpigraphHidden x h ∧ y = net.epigraphOutput x h :=
  Iff.rfl

/-- Exact ReLU activation equalities across every hidden layer of a `Ficnn`:
`h^{(1)} = max(S^{(1)} x + b^{(1)}, 0)` and
`h^{(l+2)} = max(W^{(l+2)} h^{(l+1)} + S^{(l+2)} x + b^{(l+2)}, 0)`. -/
def IsExactReluHidden (net : Ficnn nIn nOut width) (x : Fin nIn → ℝ) (h : HiddenState width) :
    Prop :=
  (∀ i, h 0 i = Real.relu ((net.firstSkip *ᵥ x + net.firstBias) i)) ∧
  (∀ (l : Fin k) (i : Fin (width l.succ)),
    h l.succ i =
      Real.relu ((net.interWeight l *ᵥ h l.castSucc + net.interSkip l *ᵥ x + net.interBias l) i))

theorem isExactReluHidden_def (net : Ficnn nIn nOut width) (x : Fin nIn → ℝ)
    (h : HiddenState width) :
    net.IsExactReluHidden x h =
      ((∀ i, h 0 i = Real.relu ((net.firstSkip *ᵥ x + net.firstBias) i)) ∧
        (∀ (l : Fin k) (i : Fin (width l.succ)),
          h l.succ i =
            Real.relu
              ((net.interWeight l *ᵥ h l.castSucc + net.interSkip l *ᵥ x + net.interBias l) i))) :=
  rfl

@[simp, grind =]
theorem isExactReluHidden_iff (net : Ficnn nIn nOut width) (x : Fin nIn → ℝ)
    (h : HiddenState width) :
    net.IsExactReluHidden x h ↔
      (∀ i, h 0 i = Real.relu ((net.firstSkip *ᵥ x + net.firstBias) i)) ∧
      (∀ (l : Fin k) (i : Fin (width l.succ)),
        h l.succ i =
          Real.relu
            ((net.interWeight l *ᵥ h l.castSucc + net.interSkip l *ᵥ x + net.interBias l) i)) :=
  Iff.rfl

/-- The forward-pass hidden state `net.evalHidden Real.relu x` satisfies `IsExactReluHidden`. -/
theorem isExactReluHidden_evalHidden (net : Ficnn nIn nOut width) (x : Fin nIn → ℝ) :
    net.IsExactReluHidden x (net.evalHidden Real.relu x) :=
  ⟨fun i ↦ by rw [evalHidden_zero], fun l i ↦ by rw [evalHidden_succ]⟩

/-- `h` satisfies `IsExactReluHidden` iff `h = net.evalHidden Real.relu x`. -/
theorem isExactReluHidden_iff_eq_evalHidden (net : Ficnn nIn nOut width) (x : Fin nIn → ℝ)
    (h : HiddenState width) : net.IsExactReluHidden x h ↔ h = net.evalHidden Real.relu x := by
  refine ⟨fun hex ↦ ?_, fun heq ↦ heq ▸ net.isExactReluHidden_evalHidden x⟩
  funext l; induction l using Fin.induction with
  | zero => funext i; rw [hex.1 i, evalHidden_zero]
  | succ l ih => funext i; rw [hex.2 l i, ih, evalHidden_succ]

/-- Forward-pass hidden activations `net.evalHidden Real.relu x` satisfy `IsEpigraphHidden`. -/
theorem isEpigraphHidden_evalHidden (net : Ficnn nIn nOut width) (x : Fin nIn → ℝ) :
    net.IsEpigraphHidden x (net.evalHidden Real.relu x) := by
  refine ⟨fun i ↦ ?_, fun l i ↦ ?_, fun l i ↦ ?_⟩
  · rw [evalHidden_zero]; exact Real.le_relu _
  · rw [evalHidden_succ]; exact Real.le_relu _
  · cases l using Fin.cases with
    | zero => rw [evalHidden_zero]; exact Real.relu_nonneg _
    | succ l => rw [evalHidden_succ]; exact Real.relu_nonneg _

/-- Forward-pass evaluation `(x, net.evalHidden Real.relu x, net.eval Real.relu x)` is
LP-epigraph feasible. -/
theorem isEpigraphFeasible_eval (net : Ficnn nIn nOut width) (x : Fin nIn → ℝ) :
    net.IsEpigraphFeasible x (net.evalHidden Real.relu x) (net.eval Real.relu x) :=
  ⟨net.isEpigraphHidden_evalHidden x, (net.epigraphOutput_evalHidden Real.relu x).symm⟩

private lemma mulVec_add_bias_convexCombo {m d : Type*} [Fintype d]
    (A : Matrix m d ℝ) (b : m → ℝ) {x₁ x₂ : d → ℝ} {a c : ℝ} (hac : a + c = 1) :
    A *ᵥ (a • x₁ + c • x₂) + b = a • (A *ᵥ x₁ + b) + c • (A *ᵥ x₂ + b) := by
  funext i; have hb : b i = a * b i + c * b i := by rw [← add_mul, hac, one_mul]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

private lemma mulVec_add_mulVec_add_bias_convexCombo {m p d : Type*} [Fintype p] [Fintype d]
    (W : Matrix m p ℝ) (S : Matrix m d ℝ) (b : m → ℝ)
    {u₁ u₂ : p → ℝ} {x₁ x₂ : d → ℝ} {a c : ℝ} (hac : a + c = 1) :
    W *ᵥ (a • u₁ + c • u₂) + S *ᵥ (a • x₁ + c • x₂) + b =
      a • (W *ᵥ u₁ + S *ᵥ x₁ + b) + c • (W *ᵥ u₂ + S *ᵥ x₂ + b) := by
  funext i; have hb : b i = a * b i + c * b i := by rw [← add_mul, hac, one_mul]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

private lemma epigraphOutput_convexCombo (net : Ficnn nIn nOut width)
    {x₁ x₂ : Fin nIn → ℝ} {h₁ h₂ : HiddenState width} {a c : ℝ} (hac : a + c = 1) :
    net.epigraphOutput (a • x₁ + c • x₂) (a • h₁ + c • h₂) =
      a • net.epigraphOutput x₁ h₁ + c • net.epigraphOutput x₂ h₂ := by
  rw [epigraphOutput_def, epigraphOutput_def, epigraphOutput_def]
  exact mulVec_add_mulVec_add_bias_convexCombo net.outWeight net.outSkip net.outBias hac

private lemma isEpigraphHidden_convexCombo (net : Ficnn nIn nOut width)
    {x₁ x₂ : Fin nIn → ℝ} {h₁ h₂ : HiddenState width}
    (hh₁ : net.IsEpigraphHidden x₁ h₁) (hh₂ : net.IsEpigraphHidden x₂ h₂)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) :
    net.IsEpigraphHidden (a • x₁ + c • x₂) (a • h₁ + c • h₂) := by
  refine ⟨fun i ↦ ?_, fun l i ↦ ?_, fun l i ↦ ?_⟩
  · rw [mulVec_add_bias_convexCombo net.firstSkip net.firstBias hac]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hh₁.1 i) ha)
      (mul_le_mul_of_nonneg_left (hh₂.1 i) hc)
  · rw [show (a • h₁ + c • h₂) l.castSucc = a • h₁ l.castSucc + c • h₂ l.castSucc from rfl,
      mulVec_add_mulVec_add_bias_convexCombo (net.interWeight l) (net.interSkip l)
        (net.interBias l) hac]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hh₁.2.1 l i) ha)
      (mul_le_mul_of_nonneg_left (hh₂.2.1 l i) hc)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hh₁.2.2 l i)) (mul_nonneg hc (hh₂.2.2 l i))

/-- Convexity of the LP epigraph feasible set of a `Ficnn` over any convex input set `S`. -/
theorem convex_epigraphSet (net : Ficnn nIn nOut width) {S : Set (Fin nIn → ℝ)}
    (hS : Convex ℝ S) :
    Convex ℝ {p : (Fin nIn → ℝ) × HiddenState width × (Fin nOut → ℝ) |
      p.1 ∈ S ∧ net.IsEpigraphFeasible p.1 p.2.1 p.2.2} := by
  intro p₁ hp₁ p₂ hp₂ a c ha hc hac
  refine ⟨hS hp₁.1 hp₂.1 ha hc hac, net.isEpigraphHidden_convexCombo hp₁.2.1 hp₂.2.1 ha hc hac, ?_⟩
  change a • p₁.2.2 + c • p₂.2.2 =
    net.epigraphOutput (a • p₁.1 + c • p₂.1) (a • p₁.2.1 + c • p₂.2.1)
  rw [hp₁.2.2, hp₂.2.2, net.epigraphOutput_convexCombo hac]

end EpigraphDefs

section SlackTightening

variable {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}

/-- Layer-by-layer slack-tightening dominance: under nonnegative inter-layer weights
`net.IsNonnegWeights`, every LP-epigraph-feasible hidden state `h` coordinatewise upper-bounds the
exact ReLU forward pass `net.evalHidden Real.relu x`. -/
theorem evalHidden_le_of_isEpigraphHidden (net : Ficnn nIn nOut width)
    (hW : net.IsNonnegWeights) {x : Fin nIn → ℝ} {h : HiddenState width}
    (hfeas : net.IsEpigraphHidden x h) (l : Fin (k + 1)) (i : Fin (width l)) :
    net.evalHidden Real.relu x l i ≤ h l i := by
  have hW' := (isNonnegWeights_iff net).mp hW
  induction l using Fin.induction with
  | zero =>
    rw [evalHidden_zero]; dsimp only; rw [Real.relu_def]
    exact max_le (hfeas.2.2 0 i) (hfeas.1 i)
  | succ l ih =>
    rw [evalHidden_succ]; dsimp only; rw [Real.relu_def]
    refine max_le (hfeas.2.2 l.succ i) ?_
    have hmul := mulVec_mono_of_nonneg (hW'.1 l) ih i
    have hpre :
        (net.interWeight l *ᵥ net.evalHidden Real.relu x l.castSucc +
            net.interSkip l *ᵥ x + net.interBias l) i ≤
          (net.interWeight l *ᵥ h l.castSucc + net.interSkip l *ᵥ x + net.interBias l) i := by
      simp only [Pi.add_apply]; linarith
    exact hpre.trans (hfeas.2.1 l i)

/-- Output slack-tightening dominance: under `net.IsNonnegWeights`, every LP-epigraph-feasible
output `y` coordinatewise upper-bounds the exact ReLU forward pass `net.eval Real.relu x`. -/
theorem eval_le_of_isEpigraphFeasible (net : Ficnn nIn nOut width)
    (hW : net.IsNonnegWeights) {x : Fin nIn → ℝ} {h : HiddenState width} {y : Fin nOut → ℝ}
    (hfeas : net.IsEpigraphFeasible x h y) (j : Fin nOut) :
    net.eval Real.relu x j ≤ y j := by
  have hW' := (isNonnegWeights_iff net).mp hW
  rw [hfeas.2, eval_apply, epigraphOutput_apply]
  have hmul :=
    mulVec_mono_of_nonneg hW'.2 (net.evalHidden_le_of_isEpigraphHidden hW hfeas.1 (Fin.last k)) j
  simp only [Pi.add_apply]; linarith

/-- A single-output ReLU `Ficnn` with nonnegative weights is epigraph-dominated by its LP epigraph
formulation with canonical forward witness `net.evalHidden Real.relu`. -/
theorem isEpigraphDominated_evalScalar (net : Ficnn nIn 1 width) (hW : net.IsNonnegWeights) :
    IsEpigraphDominated (net.evalScalar Real.relu)
      (fun x h y ↦ net.IsEpigraphHidden x h ∧ y = net.epigraphOutput x h 0)
      (net.evalHidden Real.relu) := by
  refine ⟨fun x ↦ ⟨net.isEpigraphHidden_evalHidden x, ?_⟩, fun x h y ⟨hh, hy⟩ ↦ ?_⟩
  · rw [evalScalar_def, eval_apply, epigraphOutput_apply]
  · rw [evalScalar_def, hy]; exact net.eval_le_of_isEpigraphFeasible hW ⟨hh, rfl⟩ 0

/-- Tightness of the FICNN ReLU LP epigraph reformulation at optimality: for a single-output
`Ficnn` with nonnegative inter-layer and output weights and a positive objective weight `lam > 0`,
every optimal solution `(xOpt, hOpt, yOpt)` attains `yOpt = net.evalScalar Real.relu xOpt`, admits
a tightened optimal solution `(xOpt, net.evalHidden Real.relu xOpt, net.evalScalar Real.relu xOpt)`
whose hidden activations satisfy the exact ReLU equations, and yields an optimal input `xOpt` for
the exact forward-pass objective on `S`. -/
theorem epigraph_lp_tightness (net : Ficnn nIn 1 width) (hW : net.IsNonnegWeights)
    {S : Set (Fin nIn → ℝ)} {lam : ℝ} (hlam : 0 < lam)
    {xOpt : Fin nIn → ℝ} {hOpt : HiddenState width} {yOpt : ℝ}
    (hx : xOpt ∈ S) (hh : net.IsEpigraphHidden xOpt hOpt)
    (hy : yOpt = net.epigraphOutput xOpt hOpt 0)
    (hmin : IsMinOn (fun p : (Fin nIn → ℝ) × HiddenState width × ℝ ↦ lam * p.2.2)
      {p | p.1 ∈ S ∧ net.IsEpigraphHidden p.1 p.2.1 ∧ p.2.2 = net.epigraphOutput p.1 p.2.1 0}
      (xOpt, hOpt, yOpt)) :
    yOpt = net.evalScalar Real.relu xOpt ∧
    net.IsExactReluHidden xOpt (net.evalHidden Real.relu xOpt) ∧
    IsMinOn (fun p : (Fin nIn → ℝ) × HiddenState width × ℝ ↦ lam * p.2.2)
      {p | p.1 ∈ S ∧ net.IsEpigraphHidden p.1 p.2.1 ∧ p.2.2 = net.epigraphOutput p.1 p.2.1 0}
      (xOpt, net.evalHidden Real.relu xOpt, net.evalScalar Real.relu xOpt) ∧
    IsMinOn (fun x ↦ lam * net.evalScalar Real.relu x) S xOpt := by
  have hmin0 : IsMinOn (fun p : (Fin nIn → ℝ) × HiddenState width × ℝ ↦ (0 : ℝ) + lam * p.2.2)
      {p | p.1 ∈ S ∧ net.IsEpigraphHidden p.1 p.2.1 ∧ p.2.2 = net.epigraphOutput p.1 p.2.1 0}
      (xOpt, hOpt, yOpt) := by simpa only [zero_add] using hmin
  obtain ⟨hy_eq, hmin_fwd0, hmin_x0⟩ :=
    singleSurrogate_epigraph_tight_at_opt (g := fun _ ↦ (0 : ℝ)) hlam
      (net.isEpigraphDominated_evalScalar hW) hx ⟨hh, hy⟩ hmin0
  exact ⟨hy_eq, net.isExactReluHidden_evalHidden xOpt,
    by simpa only [zero_add] using hmin_fwd0, by simpa only [zero_add] using hmin_x0⟩

/-- Equivalence of optimality between the FICNN ReLU LP epigraph reformulation at the canonical
forward-pass state and the exact forward-pass minimization problem over `S` for `0 ≤ lam`. -/
theorem epigraph_lp_isMinOn_iff (net : Ficnn nIn 1 width) (hW : net.IsNonnegWeights)
    {S : Set (Fin nIn → ℝ)} {lam : ℝ} (hlam : 0 ≤ lam) (xOpt : Fin nIn → ℝ) :
    IsMinOn (fun p : (Fin nIn → ℝ) × HiddenState width × ℝ ↦ lam * p.2.2)
        {p | p.1 ∈ S ∧ net.IsEpigraphHidden p.1 p.2.1 ∧ p.2.2 = net.epigraphOutput p.1 p.2.1 0}
        (xOpt, net.evalHidden Real.relu xOpt, net.evalScalar Real.relu xOpt) ↔
      IsMinOn (fun x ↦ lam * net.evalScalar Real.relu x) S xOpt := by
  simpa only [zero_add] using
    singleSurrogate_epigraph_isMinOn_iff (S := S) (g := fun _ ↦ (0 : ℝ)) hlam
      (net.isEpigraphDominated_evalScalar hW) xOpt

/-- Unconditional equality of infima between the FICNN ReLU LP epigraph reformulation and the exact
weighted forward-pass objective on `S` for `0 ≤ lam`. -/
theorem epigraph_lp_sInf_eq (net : Ficnn nIn 1 width) (hW : net.IsNonnegWeights)
    {S : Set (Fin nIn → ℝ)} {lam : ℝ} (hlam : 0 ≤ lam) :
    sInf ((fun p : (Fin nIn → ℝ) × HiddenState width × ℝ ↦ lam * p.2.2) ''
        {p | p.1 ∈ S ∧ net.IsEpigraphHidden p.1 p.2.1 ∧ p.2.2 = net.epigraphOutput p.1 p.2.1 0}) =
      sInf ((fun x ↦ lam * net.evalScalar Real.relu x) '' S) := by
  simpa only [zero_add] using
    singleSurrogate_epigraph_sInf_eq (S := S) (g := fun _ ↦ (0 : ℝ)) hlam
      (net.isEpigraphDominated_evalScalar hW)

/-- Multi-surrogate FICNN LP epigraph tightness for a composite objective `g x + ∑ r, lam r * y r`
with an arbitrary analytical term `g` and a finite family of heterogeneous-depth/width single-output
ReLU `Ficnn` surrogates weighted by `lam r > 0`. -/
theorem multiSurrogate_lp_tightness {κ : Type*} [Fintype κ] {depth : κ → ℕ}
    {width : (r : κ) → Fin (depth r + 1) → ℕ}
    (nets : (r : κ) → Ficnn nIn 1 (width r)) (hW : ∀ r, (nets r).IsNonnegWeights)
    {S : Set (Fin nIn → ℝ)} {g : (Fin nIn → ℝ) → ℝ} {lam : κ → ℝ} (hlam : ∀ r, 0 < lam r)
    {xOpt : Fin nIn → ℝ} {hOpt : (r : κ) → HiddenState (width r)} {yOpt : κ → ℝ}
    (hx : xOpt ∈ S)
    (hfeas : ∀ r, (nets r).IsEpigraphHidden xOpt (hOpt r) ∧
      yOpt r = (nets r).epigraphOutput xOpt (hOpt r) 0)
    (hmin : IsMinOn
      (fun p : (Fin nIn → ℝ) × ((r : κ) → HiddenState (width r)) × (κ → ℝ) ↦
        g p.1 + ∑ r, lam r * p.2.2 r)
      {p | p.1 ∈ S ∧ ∀ r,
        (nets r).IsEpigraphHidden p.1 (p.2.1 r) ∧ p.2.2 r = (nets r).epigraphOutput p.1 (p.2.1 r) 0}
      (xOpt, hOpt, yOpt)) :
    (∀ r, yOpt r = (nets r).evalScalar Real.relu xOpt) ∧
    (∀ r, (nets r).IsExactReluHidden xOpt ((nets r).evalHidden Real.relu xOpt)) ∧
    IsMinOn
      (fun p : (Fin nIn → ℝ) × ((r : κ) → HiddenState (width r)) × (κ → ℝ) ↦
        g p.1 + ∑ r, lam r * p.2.2 r)
      {p | p.1 ∈ S ∧ ∀ r,
        (nets r).IsEpigraphHidden p.1 (p.2.1 r) ∧ p.2.2 r = (nets r).epigraphOutput p.1 (p.2.1 r) 0}
      (xOpt, fun r ↦ (nets r).evalHidden Real.relu xOpt,
        fun r ↦ (nets r).evalScalar Real.relu xOpt) ∧
    IsMinOn (fun x ↦ g x + ∑ r, lam r * (nets r).evalScalar Real.relu x) S xOpt := by
  obtain ⟨hy_eq, hmin_fwd, hmin_x⟩ :=
    multiSurrogate_epigraph_tight_at_opt hlam
      (fun r ↦ (nets r).isEpigraphDominated_evalScalar (hW r)) hx hfeas hmin
  exact ⟨hy_eq, fun r ↦ (nets r).isExactReluHidden_evalHidden xOpt, hmin_fwd, hmin_x⟩

/-- Multi-surrogate FICNN optimality equivalence at the canonical forward-pass state under
nonnegative weights `lam`. -/
theorem multiSurrogate_lp_isMinOn_iff {κ : Type*} [Fintype κ] {depth : κ → ℕ}
    {width : (r : κ) → Fin (depth r + 1) → ℕ}
    (nets : (r : κ) → Ficnn nIn 1 (width r)) (hW : ∀ r, (nets r).IsNonnegWeights)
    {S : Set (Fin nIn → ℝ)} {g : (Fin nIn → ℝ) → ℝ} {lam : κ → ℝ} (hlam : ∀ r, 0 ≤ lam r)
    (xOpt : Fin nIn → ℝ) :
    IsMinOn
      (fun p : (Fin nIn → ℝ) × ((r : κ) → HiddenState (width r)) × (κ → ℝ) ↦
        g p.1 + ∑ r, lam r * p.2.2 r)
      {p | p.1 ∈ S ∧ ∀ r,
        (nets r).IsEpigraphHidden p.1 (p.2.1 r) ∧ p.2.2 r = (nets r).epigraphOutput p.1 (p.2.1 r) 0}
      (xOpt, fun r ↦ (nets r).evalHidden Real.relu xOpt,
        fun r ↦ (nets r).evalScalar Real.relu xOpt) ↔
      IsMinOn (fun x ↦ g x + ∑ r, lam r * (nets r).evalScalar Real.relu x) S xOpt :=
  multiSurrogate_epigraph_isMinOn_iff hlam
    (fun r ↦ (nets r).isEpigraphDominated_evalScalar (hW r)) xOpt

end SlackTightening

/-! ### 3. Convex Monotone Output Activation Epigraph and `Real.softplus` Specialization -/

section OutputActivationEpigraph

variable {k nIn : ℕ} {width : Fin (k + 1) → ℕ}

/-- Epigraph feasibility predicate for a single-output ReLU `Ficnn` composed with a scalar output
activation `ψ`: hidden variables satisfy `net.IsEpigraphHidden x h` and the scalar output `y`
satisfies `ψ (net.epigraphOutput x h 0) ≤ y`. -/
def IsActEpigraphFeasible (net : Ficnn nIn 1 width) (ψ : ℝ → ℝ) (x : Fin nIn → ℝ)
    (h : HiddenState width) (y : ℝ) : Prop :=
  net.IsEpigraphHidden x h ∧ ψ (net.epigraphOutput x h 0) ≤ y

theorem isActEpigraphFeasible_def (net : Ficnn nIn 1 width) (ψ : ℝ → ℝ) (x : Fin nIn → ℝ)
    (h : HiddenState width) (y : ℝ) :
    net.IsActEpigraphFeasible ψ x h y =
      (net.IsEpigraphHidden x h ∧ ψ (net.epigraphOutput x h 0) ≤ y) :=
  rfl

@[simp, grind =]
theorem isActEpigraphFeasible_iff (net : Ficnn nIn 1 width) (ψ : ℝ → ℝ) (x : Fin nIn → ℝ)
    (h : HiddenState width) (y : ℝ) :
    net.IsActEpigraphFeasible ψ x h y ↔
      net.IsEpigraphHidden x h ∧ ψ (net.epigraphOutput x h 0) ≤ y :=
  Iff.rfl

/-- Convexity of the relaxed output-activation epigraph feasible set whenever the decision set `S`
is convex and the output activation `ψ` is globally convex on `ℝ`. -/
theorem convex_actEpigraphSet (net : Ficnn nIn 1 width) {S : Set (Fin nIn → ℝ)} {ψ : ℝ → ℝ}
    (hS : Convex ℝ S) (hψ : ConvexOn ℝ Set.univ ψ) :
    Convex ℝ {p : (Fin nIn → ℝ) × HiddenState width × ℝ |
      p.1 ∈ S ∧ net.IsActEpigraphFeasible ψ p.1 p.2.1 p.2.2} := by
  intro p₁ hp₁ p₂ hp₂ a c ha hc hac
  refine ⟨hS hp₁.1 hp₂.1 ha hc hac, net.isEpigraphHidden_convexCombo hp₁.2.1 hp₂.2.1 ha hc hac, ?_⟩
  have hout :
      net.epigraphOutput (a • p₁.1 + c • p₂.1) (a • p₁.2.1 + c • p₂.2.1) 0 =
        a * net.epigraphOutput p₁.1 p₁.2.1 0 + c * net.epigraphOutput p₂.1 p₂.2.1 0 := by
    rw [net.epigraphOutput_convexCombo hac]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change ψ (net.epigraphOutput (a • p₁.1 + c • p₂.1) (a • p₁.2.1 + c • p₂.2.1) 0) ≤
    a * p₁.2.2 + c * p₂.2.2
  rw [hout]
  have hconv := hψ.2 (Set.mem_univ (net.epigraphOutput p₁.1 p₁.2.1 0))
    (Set.mem_univ (net.epigraphOutput p₂.1 p₂.2.1 0)) ha hc hac
  simp only [smul_eq_mul] at hconv
  exact hconv.trans (add_le_add (mul_le_mul_of_nonneg_left hp₁.2.2 ha)
    (mul_le_mul_of_nonneg_left hp₂.2.2 hc))

/-- A single-output ReLU `Ficnn` with nonnegative weights composed with a nondecreasing scalar
output activation `ψ` is epigraph-dominated by `net.IsActEpigraphFeasible ψ`. -/
theorem isEpigraphDominated_act (net : Ficnn nIn 1 width) {ψ : ℝ → ℝ}
    (hW : net.IsNonnegWeights) (hψ : Monotone ψ) :
    IsEpigraphDominated (fun x ↦ ψ (net.evalScalar Real.relu x))
      (net.IsActEpigraphFeasible ψ) (net.evalHidden Real.relu) := by
  refine ⟨fun x ↦ ⟨net.isEpigraphHidden_evalHidden x, ?_⟩, fun x h y ⟨hh, hy⟩ ↦ ?_⟩
  · dsimp only; rw [evalScalar_def, eval_apply, epigraphOutput_apply]
  · have hle : net.evalScalar Real.relu x ≤ net.epigraphOutput x h 0 := by
      rw [evalScalar_def]; exact net.eval_le_of_isEpigraphFeasible hW ⟨hh, rfl⟩ 0
    exact (hψ hle).trans hy

/-- Optimality tightness for a single-output ReLU `Ficnn` with nonnegative weights and a
nondecreasing scalar output activation `ψ`: at any minimizer `(xOpt, hOpt, yOpt)` with `lam > 0`,
the output epigraph inequality is binding (`yOpt = ψ (net.epigraphOutput xOpt hOpt 0)`), `yOpt`
equals the exact forward pass `ψ (net.evalScalar Real.relu xOpt)`, the tightened forward-pass tuple
is optimal with exact ReLU hidden activations, and `xOpt` minimizes
`g x + lam * ψ (net.evalScalar Real.relu x)` over `S`. -/
theorem actEpigraph_tight_at_opt (net : Ficnn nIn 1 width) {ψ : ℝ → ℝ}
    (hW : net.IsNonnegWeights) (hψ : Monotone ψ)
    {S : Set (Fin nIn → ℝ)} {g : (Fin nIn → ℝ) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {xOpt : Fin nIn → ℝ} {hOpt : HiddenState width} {yOpt : ℝ}
    (hx : xOpt ∈ S) (hfeas : net.IsActEpigraphFeasible ψ xOpt hOpt yOpt)
    (hmin : IsMinOn (fun p : (Fin nIn → ℝ) × HiddenState width × ℝ ↦ g p.1 + lam * p.2.2)
      {p | p.1 ∈ S ∧ net.IsActEpigraphFeasible ψ p.1 p.2.1 p.2.2} (xOpt, hOpt, yOpt)) :
    yOpt = ψ (net.evalScalar Real.relu xOpt) ∧
    yOpt = ψ (net.epigraphOutput xOpt hOpt 0) ∧
    net.IsExactReluHidden xOpt (net.evalHidden Real.relu xOpt) ∧
    IsMinOn (fun p : (Fin nIn → ℝ) × HiddenState width × ℝ ↦ g p.1 + lam * p.2.2)
      {p | p.1 ∈ S ∧ net.IsActEpigraphFeasible ψ p.1 p.2.1 p.2.2}
      (xOpt, net.evalHidden Real.relu xOpt, ψ (net.evalScalar Real.relu xOpt)) ∧
    IsMinOn (fun x ↦ g x + lam * ψ (net.evalScalar Real.relu x)) S xOpt := by
  obtain ⟨hy_eq, hmin_fwd, hmin_x⟩ :=
    singleSurrogate_epigraph_tight_at_opt hlam (net.isEpigraphDominated_act hW hψ) hx hfeas hmin
  have hle_out : net.evalScalar Real.relu xOpt ≤ net.epigraphOutput xOpt hOpt 0 := by
    rw [evalScalar_def]; exact net.eval_le_of_isEpigraphFeasible hW ⟨hfeas.1, rfl⟩ 0
  have hbind : yOpt = ψ (net.epigraphOutput xOpt hOpt 0) :=
    le_antisymm (hy_eq.le.trans (hψ hle_out)) hfeas.2
  exact ⟨hy_eq, hbind, net.isExactReluHidden_evalHidden xOpt, hmin_fwd, hmin_x⟩

/-- Convexity of the `Real.softplus` output epigraph feasible set of a scalar `Ficnn` over any
convex input set `S`. -/
theorem softplus_epigraph_convex (net : Ficnn nIn 1 width) {S : Set (Fin nIn → ℝ)}
    (hS : Convex ℝ S) :
    Convex ℝ {p : (Fin nIn → ℝ) × HiddenState width × ℝ |
      p.1 ∈ S ∧ net.IsActEpigraphFeasible Real.softplus p.1 p.2.1 p.2.2} :=
  net.convex_actEpigraphSet hS Real.convexOn_softplus

/-- A single-output ReLU `Ficnn` with nonnegative weights and `Real.softplus` output activation is
epigraph-dominated by `net.IsActEpigraphFeasible Real.softplus`. -/
theorem isEpigraphDominated_softplus (net : Ficnn nIn 1 width) (hW : net.IsNonnegWeights) :
    IsEpigraphDominated (fun x ↦ Real.softplus (net.evalScalar Real.relu x))
      (net.IsActEpigraphFeasible Real.softplus) (net.evalHidden Real.relu) :=
  net.isEpigraphDominated_act hW Real.strictMono_softplus.monotone

/-- Optimality tightness for the `Real.softplus` output epigraph relaxation of a scalar ReLU
`Ficnn`: under `net.IsNonnegWeights` and `lam > 0`, at every optimal solution `(xOpt, hOpt, yOpt)`,
the Softplus inequality is binding (`yOpt = Real.softplus (net.epigraphOutput xOpt hOpt 0)`), the
pre-Softplus affine output equals `net.evalScalar Real.relu xOpt`, `yOpt` equals the exact forward
pass, and the canonical tightened forward-pass tuple is optimal with exact ReLU hidden activations
and exact composite optimality of `xOpt` on `S`. -/
theorem softplus_epigraph_tight_at_opt (net : Ficnn nIn 1 width) (hW : net.IsNonnegWeights)
    {S : Set (Fin nIn → ℝ)} {g : (Fin nIn → ℝ) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {xOpt : Fin nIn → ℝ} {hOpt : HiddenState width} {yOpt : ℝ}
    (hx : xOpt ∈ S) (hfeas : net.IsActEpigraphFeasible Real.softplus xOpt hOpt yOpt)
    (hmin : IsMinOn (fun p : (Fin nIn → ℝ) × HiddenState width × ℝ ↦ g p.1 + lam * p.2.2)
      {p | p.1 ∈ S ∧ net.IsActEpigraphFeasible Real.softplus p.1 p.2.1 p.2.2} (xOpt, hOpt, yOpt)) :
    yOpt = Real.softplus (net.evalScalar Real.relu xOpt) ∧
    yOpt = Real.softplus (net.epigraphOutput xOpt hOpt 0) ∧
    net.epigraphOutput xOpt hOpt 0 = net.evalScalar Real.relu xOpt ∧
    net.IsExactReluHidden xOpt (net.evalHidden Real.relu xOpt) ∧
    IsMinOn (fun p : (Fin nIn → ℝ) × HiddenState width × ℝ ↦ g p.1 + lam * p.2.2)
      {p | p.1 ∈ S ∧ net.IsActEpigraphFeasible Real.softplus p.1 p.2.1 p.2.2}
      (xOpt, net.evalHidden Real.relu xOpt, Real.softplus (net.evalScalar Real.relu xOpt)) ∧
    IsMinOn (fun x ↦ g x + lam * Real.softplus (net.evalScalar Real.relu x)) S xOpt := by
  obtain ⟨hy_eq, hbind, hexact, hmin_fwd, hmin_x⟩ :=
    net.actEpigraph_tight_at_opt hW Real.strictMono_softplus.monotone hlam hx hfeas hmin
  have hpre_eq : net.epigraphOutput xOpt hOpt 0 = net.evalScalar Real.relu xOpt :=
    Real.strictMono_softplus.injective (hbind.symm.trans hy_eq)
  exact ⟨hy_eq, hbind, hpre_eq, hexact, hmin_fwd, hmin_x⟩

end OutputActivationEpigraph

end Ficnn

/-! ### 4. Nontrivial `Fin 2` Witnesses and Sharpness Counterexamples -/

section Witnesses

private def fin2IdentityMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 0

private def fin2UnitRow (c : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then c else 0

private def fin2ShallowFicnn (c : ℝ) : Ficnn (k := 0) 2 1 (fun _ ↦ 2) :=
  { firstSkip := fin2IdentityMatrix, firstBias := 0, interWeight := fun l ↦ Fin.elim0 l,
    interSkip := fun l ↦ Fin.elim0 l, interBias := fun l ↦ Fin.elim0 l,
    outWeight := fin2UnitRow c, outSkip := 0, outBias := 0 }

private lemma fin2ShallowFicnn_isNonnegWeights {c : ℝ} (hc : 0 ≤ c) :
    (fin2ShallowFicnn c).IsNonnegWeights := by
  refine ⟨fun l ↦ Fin.elim0 l, fun i j ↦ ?_⟩
  fin_cases i; fin_cases j <;> simp [fin2ShallowFicnn, fin2UnitRow, hc]

private lemma fin2ShallowFicnn_evalScalar (c : ℝ) (x : Fin 2 → ℝ) :
    (fin2ShallowFicnn c).evalScalar Real.relu x = c * Real.relu (x 0) := by
  rw [Ficnn.evalScalar_def, Ficnn.eval_apply, show Fin.last 0 = (0 : Fin 1) from rfl,
    Ficnn.evalHidden_zero]
  simp [fin2ShallowFicnn, fin2IdentityMatrix, fin2UnitRow, Matrix.mulVec, dotProduct]

private lemma fin2ShallowFicnn_epigraphOutput (c : ℝ) (x : Fin 2 → ℝ)
    (h : Ficnn.HiddenState (k := 0) (fun _ ↦ 2)) :
    (fin2ShallowFicnn c).epigraphOutput x h 0 = c * h 0 0 := by
  rw [Ficnn.epigraphOutput_apply, show Fin.last 0 = (0 : Fin 1) from rfl]
  simp [fin2ShallowFicnn, fin2UnitRow, Matrix.mulVec, dotProduct]

private lemma fin2ShallowFicnn_isEpigraphHidden_mk (c : ℝ) (x : Fin 2 → ℝ) (t : ℝ)
    (ht0 : 0 ≤ t) (htx : x 0 ≤ t) :
    (fin2ShallowFicnn c).IsEpigraphHidden x
      (fun _ i ↦ if i = 0 then t else Real.relu (x 1)) := by
  refine ⟨fun i ↦ ?_, fun l ↦ Fin.elim0 l, fun l i ↦ ?_⟩
  · fin_cases i
    · simpa [fin2ShallowFicnn, fin2IdentityMatrix, Matrix.mulVec, dotProduct] using htx
    · simpa [fin2ShallowFicnn, fin2IdentityMatrix, Matrix.mulVec, dotProduct] using
        Real.le_relu (x 1)
  · fin_cases l; fin_cases i
    · simpa using ht0
    · simpa using Real.relu_nonneg (x 1)

/-- Positive witness for `IsEpigraphDominated` on the nontrivial carrier `Fin 2 → ℝ`. -/
theorem exists_isEpigraphDominated_fin2 :
    ∃ (f : (Fin 2 → ℝ) → ℝ)
      (E : (Fin 2 → ℝ) → Ficnn.HiddenState (k := 0) (fun _ ↦ 2) → ℝ → Prop)
      (hFwd : (Fin 2 → ℝ) → Ficnn.HiddenState (k := 0) (fun _ ↦ 2)),
      IsEpigraphDominated f E hFwd := by
  let net := fin2ShallowFicnn 1
  exact ⟨net.evalScalar Real.relu,
    fun x h y ↦ net.IsEpigraphHidden x h ∧ y = net.epigraphOutput x h 0,
    net.evalHidden Real.relu,
    net.isEpigraphDominated_evalScalar (fin2ShallowFicnn_isNonnegWeights zero_le_one)⟩

/-- Negative witness for `IsEpigraphDominated` on `Fin 2 → ℝ`: an unconstrained relation fails
epigraph dominance. -/
theorem exists_not_isEpigraphDominated_fin2 :
    ∃ (f : (Fin 2 → ℝ) → ℝ) (E : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → Prop)
      (hFwd : (Fin 2 → ℝ) → (Fin 2 → ℝ)), ¬ IsEpigraphDominated f E hFwd := by
  refine ⟨fun x ↦ x 0, fun _ _ _ ↦ True, id, fun hdom ↦ ?_⟩
  have hle := hdom.le_of_epigraph (x := fun _ ↦ (1 : ℝ)) (h := 0) (y := 0) trivial
  norm_num at hle

/-- Positive witness for `Ficnn.IsEpigraphFeasible` and `Ficnn.IsExactReluHidden` on `Fin 2`,
together with a strictly slack feasible hidden state illustrating that the LP epigraph genuinely
enlarges the exact ReLU feasible set. -/
theorem exists_ficnn_isEpigraphFeasible_fin2 :
    ∃ (net : Ficnn (k := 0) 2 1 (fun _ ↦ 2)) (x : Fin 2 → ℝ)
      (hExact hSlack : Ficnn.HiddenState (k := 0) (fun _ ↦ 2)),
      net.IsNonnegWeights ∧ net.IsEpigraphFeasible x hExact (net.eval Real.relu x) ∧
      net.IsExactReluHidden x hExact ∧ net.eval Real.relu x 0 ≠ 0 ∧
      net.IsEpigraphFeasible x hSlack (net.epigraphOutput x hSlack) ∧
      ¬ net.IsExactReluHidden x hSlack := by
  let net := fin2ShallowFicnn 1
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let hSlack : Ficnn.HiddenState (k := 0) (fun _ ↦ 2) :=
    fun _ i ↦ if i = 0 then 2 else Real.relu (x 1)
  have hne : net.eval Real.relu x 0 ≠ 0 := by
    rw [← Ficnn.evalScalar_def, fin2ShallowFicnn_evalScalar]
    simp only [x, Fin.isValue, ↓reduceIte, one_mul]
    rw [Real.relu_of_nonneg zero_le_one]; exact one_ne_zero
  have hslack_feas : net.IsEpigraphFeasible x hSlack (net.epigraphOutput x hSlack) :=
    ⟨fin2ShallowFicnn_isEpigraphHidden_mk 1 x 2 (by norm_num) (by simp [x]), rfl⟩
  have hnot_exact : ¬ net.IsExactReluHidden x hSlack := fun hex ↦ by
    have h0 := hex.1 0
    have hpre : ((net.firstSkip *ᵥ x + net.firstBias) 0) = 1 := by
      simp [net, fin2ShallowFicnn, fin2IdentityMatrix, x, Matrix.mulVec, dotProduct]
    rw [hpre, Real.relu_of_nonneg zero_le_one] at h0
    simp only [hSlack, Fin.isValue, ↓reduceIte] at h0; norm_num at h0
  exact ⟨net, x, net.evalHidden Real.relu x, hSlack, fin2ShallowFicnn_isNonnegWeights zero_le_one,
    net.isEpigraphFeasible_eval x, net.isExactReluHidden_evalHidden x, hne, hslack_feas, hnot_exact⟩

/-- Negative witness for `Ficnn.IsEpigraphHidden` and `Ficnn.IsEpigraphFeasible` on `Fin 2`: a
negative hidden activation violates nonnegativity. -/
theorem exists_ficnn_not_isEpigraphFeasible_fin2 :
    ∃ (net : Ficnn (k := 0) 2 1 (fun _ ↦ 2)) (x : Fin 2 → ℝ)
      (h : Ficnn.HiddenState (k := 0) (fun _ ↦ 2)) (y : Fin 1 → ℝ),
      ¬ net.IsEpigraphHidden x h ∧ ¬ net.IsEpigraphFeasible x h y := by
  let net := fin2ShallowFicnn 1
  let h : Ficnn.HiddenState (k := 0) (fun _ ↦ 2) := fun _ _ ↦ -1
  have hnot : ¬ net.IsEpigraphHidden 0 h := fun hh ↦ by
    have h0 := hh.2.2 0 0; simp only [h] at h0; norm_num at h0
  exact ⟨net, 0, h, 0, hnot, fun hf ↦ hnot hf.1⟩

/-- Positive and negative witnesses for `Ficnn.IsActEpigraphFeasible Real.softplus` on `Fin 2`. -/
theorem exists_ficnn_softplus_epigraph_witnesses_fin2 :
    ∃ (net : Ficnn (k := 0) 2 1 (fun _ ↦ 2)) (x : Fin 2 → ℝ)
      (h : Ficnn.HiddenState (k := 0) (fun _ ↦ 2)),
      net.IsActEpigraphFeasible Real.softplus x h (Real.softplus (net.evalScalar Real.relu x)) ∧
      ¬ net.IsActEpigraphFeasible Real.softplus x h 0 := by
  let net := fin2ShallowFicnn 1
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  refine ⟨net, x, net.evalHidden Real.relu x,
    (net.isEpigraphDominated_softplus (fin2ShallowFicnn_isNonnegWeights zero_le_one)).fwd_mem x,
    fun hfeas ↦ ?_⟩
  linarith [Real.softplus_pos (net.epigraphOutput x (net.evalHidden Real.relu x) 0), hfeas.2]

private lemma fin2ShallowFicnn_exists_slack_gt (c : ℝ) (x : Fin 2 → ℝ) (M : ℝ) :
    ∃ h : Ficnn.HiddenState (k := 0) (fun _ ↦ 2),
      (fin2ShallowFicnn c).IsEpigraphHidden x h ∧
      (fin2ShallowFicnn c).epigraphOutput x h 0 = c * max 0 (max (x 0) (1 - M)) ∧
      1 - M ≤ max 0 (max (x 0) (1 - M)) := by
  let t : ℝ := max 0 (max (x 0) (1 - M))
  let h : Ficnn.HiddenState (k := 0) (fun _ ↦ 2) :=
    fun _ i ↦ if i = 0 then t else Real.relu (x 1)
  refine ⟨h, fin2ShallowFicnn_isEpigraphHidden_mk c x t (le_max_left 0 _)
    ((le_max_left _ _).trans (le_max_right 0 _)), ?_,
    (le_max_right _ _).trans (le_max_right 0 _)⟩
  rw [fin2ShallowFicnn_epigraphOutput]; simp [h, t]

/-- Sharpness of `Ficnn.IsNonnegWeights`: an explicit `Fin 2` single-hidden-layer FICNN with
negative output weight `outWeight 0 0 = -1` has exact forward pass bounded below by `-1` on the
unit cube `[0, 1]²`, yet its LP epigraph relaxation is unbounded below (and has no minimizer). -/
theorem exists_ficnn_epigraph_unbounded_of_neg_weight_fin2 :
    ∃ (net : Ficnn (k := 0) 2 1 (fun _ ↦ 2)),
      ¬ net.IsNonnegWeights ∧
      (∀ x : Fin 2 → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → -1 ≤ net.evalScalar Real.relu x) ∧
      (∀ x : Fin 2 → ℝ, ∀ M : ℝ, ∃ h y, net.IsEpigraphFeasible x h y ∧ y 0 < M) := by
  let net := fin2ShallowFicnn (-1)
  refine ⟨net, ?_, fun x hx ↦ ?_, fun x M ↦ ?_⟩
  · intro hW
    have h00 := ((Ficnn.isNonnegWeights_iff net).mp hW).2 0 0
    simp only [net, fin2ShallowFicnn, fin2UnitRow, Matrix.of_apply, Fin.isValue, ↓reduceIte] at h00
    norm_num at h00
  · rw [fin2ShallowFicnn_evalScalar, Real.relu_of_nonneg (hx 0).1]; linarith [(hx 0).2]
  · obtain ⟨h, hh, hout, htM⟩ := fin2ShallowFicnn_exists_slack_gt (-1) x M
    exact ⟨h, net.epigraphOutput x h, ⟨hh, rfl⟩, by linarith⟩

/-- Sharpness of the positive weight condition `λ > 0`: for a nonnegative-weight `Fin 2` FICNN
with objective coefficient `λ = -1`, the exact weighted forward pass `(-1) * evalScalar` is bounded
below by `-1` on `[0, 1]²`, yet the weighted LP epigraph objective `(-1) * y` is unbounded below. -/
theorem exists_ficnn_epigraph_unbounded_of_neg_coeff_fin2 :
    ∃ (net : Ficnn (k := 0) 2 1 (fun _ ↦ 2)),
      net.IsNonnegWeights ∧
      (∀ x : Fin 2 → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
        -1 ≤ (-1 : ℝ) * net.evalScalar Real.relu x) ∧
      (∀ x : Fin 2 → ℝ, ∀ M : ℝ,
        ∃ h y, net.IsEpigraphHidden x h ∧ y = net.epigraphOutput x h 0 ∧ (-1 : ℝ) * y < M) := by
  let net := fin2ShallowFicnn 1
  refine ⟨net, fin2ShallowFicnn_isNonnegWeights zero_le_one, fun x hx ↦ ?_, fun x M ↦ ?_⟩
  · rw [fin2ShallowFicnn_evalScalar, Real.relu_of_nonneg (hx 0).1]; linarith [(hx 0).2]
  · obtain ⟨h, hh, hout, htM⟩ := fin2ShallowFicnn_exists_slack_gt 1 x M
    exact ⟨h, net.epigraphOutput x h 0, hh, rfl, by linarith⟩

end Witnesses

end Optimization
