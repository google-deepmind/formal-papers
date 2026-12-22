module

public import TauCeti.Combinatorics.DenseGraphLimits.Representability.HomDensity
public import TauCeti.Combinatorics.DenseGraphLimits.Representability.Moebius
public import TauCeti.Combinatorics.DenseGraphLimits.Separation.Inverse

import TauCeti.Combinatorics.DenseGraphLimits.AEEqFun.Basic

/-!
# Induced Subgraph Densities of Graphons

This module develops induced homomorphism densities $t_{\mathrm{ind}}(F, W)$ of finite simple
graphs $F$ in graphons $W$, their Möbius and inclusion--exclusion relationships with ordinary
homomorphism densities $t(F, W)$, complement duality, the sharp two-sided $\binom{|V|}{2}$
counting lemma, quotient descent to `GraphonSpace`, and point separation by induced densities.

## Main declarations

- `TauCeti.DenseGraphLimits.indHomIntegrand`, `TauCeti.DenseGraphLimits.indHomDensity`:
  induced homomorphism integrand and density $t_{\mathrm{ind}}(F, W)$ on an arbitrary finite
  vertex type without decidability typeclasses in their signatures.
- `TauCeti.DenseGraphLimits.indHomIntegrand_le_homDensity_integrand`,
  `TauCeti.DenseGraphLimits.indHomDensity_le_homDensity`,
  `TauCeti.DenseGraphLimits.indHomDensity_bot_of_eq_one_sub`,
  `TauCeti.DenseGraphLimits.indHomDensity_eq_of_iso`,
  `TauCeti.DenseGraphLimits.sum_indHomDensity_eq_one`,
  `TauCeti.DenseGraphLimits.indHomDensity_fin_eq_sampleMass`,
  `TauCeti.DenseGraphLimits.sampleGraph_singleton_eq_indHomDensity`:
  domination by homomorphism density, edgeless-to-complete complement identity, isomorphism
  invariance, partition of unity over `SimpleGraph V`, and exact identification with the
  $W$-random graph sampling law on `Fin n`.
- `TauCeti.DenseGraphLimits.sum_indHomDensity_supergraph_eq_homDensity`,
  `TauCeti.DenseGraphLimits.graphParamMobius_homDensityParam`,
  `TauCeti.DenseGraphLimits.indHomDensity_eq_sum_homDensity`,
  `TauCeti.DenseGraphLimits.indHomDensity_eq_sum_powerset_homDensity`:
  upward zeta sum over supergraphs, Möbius transform identification on `GraphParam`, and
  inclusion--exclusion over supergraphs and subsets of nonedges on arbitrary finite vertex sets.
- `TauCeti.DenseGraphLimits.indHomIntegrand_compl_of_eq_one_sub`,
  `TauCeti.DenseGraphLimits.indHomIntegrand_of_eq_one_sub_eq_compl`,
  `TauCeti.DenseGraphLimits.indHomDensity_compl_of_eq_one_sub`,
  `TauCeti.DenseGraphLimits.indHomDensity_of_eq_one_sub_eq_compl`,
  `TauCeti.DenseGraphLimits.indHomDensity_compl_of_ae_eq_one_sub`,
  `TauCeti.DenseGraphLimits.indHomDensity_compl_eq_of_cutDist_eq_zero`:
  complement equivariance $t_{\mathrm{ind}}(F^{\mathrm{c}}, 1 - W) = t_{\mathrm{ind}}(F, W)$ and
  $t_{\mathrm{ind}}(F, 1 - W) = t_{\mathrm{ind}}(F^{\mathrm{c}}, W)$ under pointwise and
  almost-everywhere complementation, together with complement symmetry on self-complementary
  graphons.
- `TauCeti.DenseGraphLimits.abs_indHomDensity_sub_le_cutNorm`,
  `TauCeti.DenseGraphLimits.indHomDensity_coupling_sub_le`,
  `TauCeti.DenseGraphLimits.abs_indHomDensity_sub_le_cutDist`,
  `TauCeti.DenseGraphLimits.indHomDensityOnSpace`,
  `TauCeti.DenseGraphLimits.indHomDensityOnSpace_def`,
  `TauCeti.DenseGraphLimits.cutDist_eq_zero_iff_forall_indHomDensity_eq_cross`,
  `TauCeti.DenseGraphLimits.graphonSpace_ext_indHomDensity`:
  two-sided induced counting lemmas with sharp constant $\binom{|V|}{2}$, descent to
  `GraphonSpace`, and cross-carrier / quotient separation by induced densities.

## References

* Hao Chen, Jonathan A. Noel, *On Alternating 6-Cycles in Edge-Coloured Graphs*,
  arXiv:2505.09809 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Function MeasureTheory Set SimpleGraph
open scoped ENNReal unitInterval

namespace TauCeti

namespace DenseGraphLimits

/-! ### 1. Induced integrand and induced homomorphism density -/

section Defs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : Type*} [Fintype V]

/-- The **induced homomorphism integrand** of a finite simple graph `F` in a graphon `W` at a
vertex assignment `x : V → Ω`: edges of `F` contribute `edgeFactor W x e` and nonedges in
`(⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset` contribute `1 - edgeFactor W x e`. -/
def indHomIntegrand (F : SimpleGraph V) (W : Graphon Ω μ) (x : V → Ω) : ℝ := by
  classical
  exact (∏ e ∈ F.edgeFinset, edgeFactor W x e) *
    ∏ e ∈ (⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset, (1 - edgeFactor W x e)

/-- The **induced homomorphism density** $t_{\mathrm{ind}}(F, W)$ of a finite simple graph `F` in
a graphon `W`, obtained by integrating `indHomIntegrand F W` against the product measure $\mu^V$. -/
def indHomDensity (F : SimpleGraph V) (W : Graphon Ω μ) : ℝ :=
  ∫ x : V → Ω, indHomIntegrand F W x ∂(Measure.pi fun _ : V ↦ μ)

/-- Explicit edge/nonedge product formula for `indHomIntegrand` under arbitrary decidability
instances on `V` and `F.Adj`. -/
theorem indHomIntegrand_def [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (W : Graphon Ω μ) (x : V → Ω) :
    indHomIntegrand F W x = (∏ e ∈ F.edgeFinset, edgeFactor W x e) *
      ∏ e ∈ (⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset, (1 - edgeFactor W x e) := by
  dsimp only [indHomIntegrand]
  congr 1 <;> congr 1 <;> ext e <;> simp

/-- Defining integral formula for `indHomDensity`. -/
theorem indHomDensity_def (F : SimpleGraph V) (W : Graphon Ω μ) :
    indHomDensity F W = ∫ x : V → Ω, indHomIntegrand F W x ∂(Measure.pi fun _ : V ↦ μ) := (rfl)

/-- The induced homomorphism integrand is measurable in the vertex assignment. -/
theorem measurable_indHomIntegrand (F : SimpleGraph V) (W : Graphon Ω μ) :
    Measurable (indHomIntegrand F W) := by
  classical
  rw [funext (indHomIntegrand_def F W)]
  exact (measurable_prod_edgeFactor F.edgeFinset fun _ ↦ W).mul
    (Finset.measurable_prod _ fun e _ ↦ measurable_const.sub (measurable_edgeFactor W e))

/-- The induced homomorphism integrand is nonnegative at every vertex assignment. -/
theorem indHomIntegrand_nonneg (F : SimpleGraph V) (W : Graphon Ω μ) (x : V → Ω) :
    0 ≤ indHomIntegrand F W x := by
  classical
  rw [indHomIntegrand_def]
  exact mul_nonneg (prod_edgeFactor_nonneg F.edgeFinset (fun _ ↦ W) x)
    (Finset.prod_nonneg fun e _ ↦ by linarith [edgeFactor_le_one W x e])

/-- The induced homomorphism integrand is bounded above by `1` at every vertex assignment. -/
theorem indHomIntegrand_le_one (F : SimpleGraph V) (W : Graphon Ω μ) (x : V → Ω) :
    indHomIntegrand F W x ≤ 1 := by
  classical
  rw [indHomIntegrand_def]
  exact (mul_le_of_le_one_right (prod_edgeFactor_nonneg F.edgeFinset (fun _ ↦ W) x)
    (Finset.prod_le_one₀ (fun e _ ↦ by linarith [edgeFactor_le_one W x e])
      fun e _ ↦ by linarith [edgeFactor_nonneg W x e])).trans
    (prod_edgeFactor_le_one F.edgeFinset (fun _ ↦ W) x)

/-- The induced homomorphism integrand is integrable with respect to the product probability
measure $\mu^V$. -/
theorem integrable_indHomIntegrand (F : SimpleGraph V) (W : Graphon Ω μ) :
    Integrable (indHomIntegrand F W) (Measure.pi fun _ : V ↦ μ) := by
  refine Integrable.mono' (integrable_const 1)
    (measurable_indHomIntegrand F W).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (indHomIntegrand_nonneg F W x)]
  exact indHomIntegrand_le_one F W x

/-- Single-product representation of `indHomIntegrand` over all unordered off-diagonal pairs
`(⊤ : SimpleGraph V).edgeFinset`. -/
theorem indHomIntegrand_eq_prod_edgeFinset_top [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (W : Graphon Ω μ) (x : V → Ω) :
    indHomIntegrand F W x = ∏ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      (if e ∈ F.edgeFinset then edgeFactor W x e else 1 - edgeFactor W x e) := by
  rw [indHomIntegrand_def]
  have hprod := Finset.prod_piecewise (⊤ : SimpleGraph V).edgeFinset F.edgeFinset
    (fun e ↦ edgeFactor W x e) (fun e ↦ 1 - edgeFactor W x e)
  rw [Finset.inter_eq_right.mpr (edgeFinset_mono le_top)] at hprod
  simpa only [Finset.piecewise] using hprod.symm

end Defs

/-! ### 2. Basic properties, isomorphism invariance, partition of unity, and sampling bridge -/

section BasicProperties

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂]

/-- Induced homomorphism densities are nonnegative. -/
theorem indHomDensity_nonneg (F : SimpleGraph V) (W : Graphon Ω μ) : 0 ≤ indHomDensity F W :=
  integral_nonneg fun x ↦ indHomIntegrand_nonneg F W x

/-- Induced homomorphism densities are bounded above by `1`. -/
theorem indHomDensity_le_one (F : SimpleGraph V) (W : Graphon Ω μ) : indHomDensity F W ≤ 1 := by
  simpa [indHomDensity_def] using
    integral_mono (integrable_indHomIntegrand F W) (integrable_const 1)
      (indHomIntegrand_le_one F W)

/-- At every vertex assignment, the induced homomorphism integrand is bounded above by the ordinary
homomorphism integrand. -/
theorem indHomIntegrand_le_homDensity_integrand (F : SimpleGraph V) [DecidableRel F.Adj]
    (W : Graphon Ω μ) (x : V → Ω) :
    indHomIntegrand F W x ≤ ∏ e ∈ F.edgeFinset, edgeFactor W x e := by
  let _ : DecidableEq V := Classical.decEq V
  rw [indHomIntegrand_def]
  exact mul_le_of_le_one_right (prod_edgeFactor_nonneg F.edgeFinset (fun _ ↦ W) x)
    (Finset.prod_le_one₀ (fun e _ ↦ by linarith [edgeFactor_le_one W x e])
      fun e _ ↦ by linarith [edgeFactor_nonneg W x e])

/-- The induced homomorphism density of `F` in `W` is bounded above by the ordinary homomorphism
density `homDensity F W`. -/
theorem indHomDensity_le_homDensity (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon Ω μ) :
    indHomDensity F W ≤ homDensity F W := by
  rw [indHomDensity_def, homDensity_def]
  exact integral_mono (integrable_indHomIntegrand F W) (integrable_homDensity_integrand F W)
    (indHomIntegrand_le_homDensity_integrand F W)

/-- On a subsingleton vertex type, every graph has induced homomorphism density `1`. -/
@[simp]
theorem indHomDensity_subsingleton [Subsingleton V] (F : SimpleGraph V) (W : Graphon Ω μ) :
    indHomDensity F W = 1 := by
  classical
  have htop : (⊤ : SimpleGraph V).edgeFinset = ∅ := by
    rw [edgeFinset_eq_empty]; ext a b; simp [Subsingleton.elim a b]
  have hint : indHomIntegrand F W = fun _ ↦ (1 : ℝ) :=
    funext fun x ↦ by rw [indHomIntegrand_eq_prod_edgeFinset_top, htop, Finset.prod_empty]
  simp [indHomDensity_def, hint]

/-- The induced homomorphism density of the complete graph coincides with its ordinary
homomorphism density. -/
@[simp]
theorem indHomDensity_top [DecidableEq V] (W : Graphon Ω μ) :
    indHomDensity (⊤ : SimpleGraph V) W = homDensity (⊤ : SimpleGraph V) W := by
  rw [indHomDensity_def, homDensity_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by rw [indHomIntegrand_def]; simp)

/-- The induced homomorphism density of the edgeless graph in `W` equals the ordinary homomorphism
density of the complete graph in any pointwise complement graphon `Wc = 1 - W`. -/
theorem indHomDensity_bot_of_eq_one_sub [DecidableEq V] {W Wc : Graphon Ω μ}
    (hWc : ∀ x y, Wc x y = 1 - W x y) :
    indHomDensity (⊥ : SimpleGraph V) W = homDensity (⊤ : SimpleGraph V) Wc := by
  rw [indHomDensity_def, homDensity_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [indHomIntegrand_def (⊥ : SimpleGraph V) W x]
  have hbot : (@edgeFinset V ⊥ (⊥ : SimpleGraph V).fintypeEdgeSet) = ∅ := by
    ext e; rw [@mem_edgeFinset V ⊥ e (⊥ : SimpleGraph V).fintypeEdgeSet, edgeSet_bot]
    exact ⟨False.elim, fun h ↦ (notMem_empty e h).elim⟩
  rw [hbot, Finset.prod_empty, Finset.sdiff_empty, one_mul]
  exact Finset.prod_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ a b => simp [hWc]

/-- In the constant graphon with parameter $p \in [0, 1]$, the induced homomorphism density of $F$
equals $p^{|E(F)|} (1 - p)^{\binom{|V|}{2} - |E(F)|}$. -/
@[simp]
theorem indHomDensity_const (F : SimpleGraph V) [DecidableRel F.Adj] (p : I) :
    indHomDensity F (Graphon.const μ p) =
      (p : ℝ) ^ #F.edgeFinset * (1 - (p : ℝ)) ^ ((Fintype.card V).choose 2 - #F.edgeFinset) := by
  let _ : DecidableEq V := Classical.decEq V
  have hfac (x : V → Ω) (e : Sym2 V) : edgeFactor (Graphon.const μ p) x e = (p : ℝ) := by
    induction e using Sym2.ind with | _ a b => simp
  have hcard : #((⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset) =
      (Fintype.card V).choose 2 - #F.edgeFinset := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (edgeFinset_mono le_top),
      card_edgeFinset_top_eq_card_choose_two]
  have hint : indHomIntegrand F (Graphon.const μ p) = fun _ ↦
      (p : ℝ) ^ #F.edgeFinset * (1 - (p : ℝ)) ^ ((Fintype.card V).choose 2 - #F.edgeFinset) :=
    funext fun x ↦ by
      rw [indHomIntegrand_def]; simp_rw [hfac x]; rw [Finset.prod_const, Finset.prod_const, hcard]
  simp [indHomDensity_def, hint]

/-- Pulling back a graphon along a measurable map pulls back the induced homomorphism integrand by
postcomposition on vertex assignments. -/
@[simp]
theorem indHomIntegrand_comap (F : SimpleGraph V) (W : Graphon Ω μ) {f : Ω' → Ω}
    (hf : Measurable f) (x : V → Ω') :
    indHomIntegrand F (W.comap f hf ν) x = indHomIntegrand F W (f ∘ x) := by
  classical
  rw [indHomIntegrand_eq_prod_edgeFinset_top, indHomIntegrand_eq_prod_edgeFinset_top]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have he : edgeFactor (W.comap f hf ν) x e = edgeFactor W (f ∘ x) e :=
    edgeFactor_comap W hf x e
  split_ifs <;> simp [he]

/-- Induced homomorphism densities are invariant under measure-preserving pullbacks of graphons. -/
@[simp]
theorem indHomDensity_comap (F : SimpleGraph V) (W : Graphon Ω μ) {f : Ω' → Ω}
    (hf : MeasurePreserving f ν μ) :
    indHomDensity F (W.comap f hf.measurable ν) = indHomDensity F W := by
  have hpi : MeasurePreserving (fun (x : V → Ω') (i : V) ↦ f (x i))
      (Measure.pi fun _ : V ↦ ν) (Measure.pi fun _ : V ↦ μ) :=
    measurePreserving_pi _ _ fun _ ↦ hf
  rw [indHomDensity_def, indHomDensity_def, ← hpi.map_eq,
    integral_map hpi.measurable.aemeasurable (measurable_indHomIntegrand F W).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall (indHomIntegrand_comap F W hf.measurable))

/-- Induced homomorphism densities depend on the graphon only up to $(\mu \otimes \mu)$-almost
everywhere equality. -/
theorem indHomDensity_congr_ae (F : SimpleGraph V) {U W : Graphon Ω μ}
    (h : ∀ᵐ p ∂(μ.prod μ), U p.1 p.2 = W p.1 p.2) :
    indHomDensity F U = indHomDensity F W := by
  classical
  have hedge : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, ∀ᵐ x ∂(Measure.pi fun _ : V ↦ μ),
      edgeFactor U x e = edgeFactor W x e := fun e ↦ by
    induction e using Sym2.ind with | _ a b =>
      intro he
      have hab : a ≠ b := (⊤ : SimpleGraph V).ne_of_adj (by simpa using he)
      simpa using
        (TauCeti.measurePreserving_eval_pair (fun _ : V ↦ μ) hab).quasiMeasurePreserving.ae h
  rw [indHomDensity_def, indHomDensity_def]
  refine integral_congr_ae (((Filter.eventually_all_finset _).2 hedge).mono fun x hx ↦ ?_)
  rw [indHomIntegrand_eq_prod_edgeFinset_top, indHomIntegrand_eq_prod_edgeFinset_top]
  exact Finset.prod_congr rfl fun e he ↦ by rw [hx e he]

private def sym2Equiv {α β : Type*} (e : α ≃ β) : Sym2 α ≃ Sym2 β where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv z := by rw [Sym2.map_map, e.symm_comp_self, Sym2.map_id, id_eq]
  right_inv z := by rw [Sym2.map_map, e.self_comp_symm, Sym2.map_id, id_eq]

/-- Relabelling vertices along a graph isomorphism acts on `indHomIntegrand` by precomposing the
vertex assignment. -/
theorem indHomIntegrand_eq_of_iso {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    (φ : F₁ ≃g F₂) (W : Graphon Ω μ) (x : V₂ → Ω) :
    indHomIntegrand F₂ W x = indHomIntegrand F₁ W (x ∘ φ) := by
  classical
  rw [indHomIntegrand_eq_prod_edgeFinset_top, indHomIntegrand_eq_prod_edgeFinset_top]
  refine Finset.prod_equiv (sym2Equiv φ.toEquiv.symm) (fun e ↦ by
      induction e using Sym2.ind with | _ a b => simp [sym2Equiv, φ.toEquiv.symm.injective.eq_iff])
    fun e _ ↦ ?_
  induction e using Sym2.ind with | _ a b =>
    have heval : edgeFactor W (x ∘ φ) s(φ.toEquiv.symm a, φ.toEquiv.symm b) =
        edgeFactor W x s(a, b) := by
      have ha : φ (φ.toEquiv.symm a) = a := φ.toEquiv.apply_symm_apply a
      have hb : φ (φ.toEquiv.symm b) = b := φ.toEquiv.apply_symm_apply b
      simp only [edgeFactor_mk, Function.comp_apply, ha, hb]
    simp only [sym2Equiv, Equiv.coe_fn_mk, Sym2.map_mk, mem_edgeFinset, mem_edgeSet, heval]
    exact if_congr φ.symm.map_adj_iff.symm rfl rfl

/-- **Isomorphism invariance of induced homomorphism density.** Relabelling vertices along a graph
isomorphism preserves $t_{\mathrm{ind}}(\cdot, W)$. -/
theorem indHomDensity_eq_of_iso {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    (φ : F₁ ≃g F₂) (W : Graphon Ω μ) :
    indHomDensity F₂ W = indHomDensity F₁ W := by
  have hmp : MeasurePreserving (MeasurableEquiv.arrowCongr' φ.toEquiv (MeasurableEquiv.refl Ω))
      (Measure.pi fun _ : V₁ ↦ μ) (Measure.pi fun _ : V₂ ↦ μ) :=
    measurePreserving_arrowCongr' (fun _ ↦ μ) (fun _ ↦ μ) φ.toEquiv (MeasurableEquiv.refl Ω)
      fun _ ↦ MeasurePreserving.id μ
  rw [indHomDensity_def, indHomDensity_def, ← hmp.integral_comp' (indHomIntegrand F₂ W)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have harrow :
      (MeasurableEquiv.arrowCongr' φ.toEquiv (MeasurableEquiv.refl Ω)) x = x ∘ ⇑φ.toEquiv.symm :=
    funext fun v ↦ Equiv.arrowCongr'_apply φ.toEquiv (Equiv.refl Ω) x v
  have hcomp : (x ∘ ⇑φ.toEquiv.symm) ∘ ⇑φ = x :=
    funext fun v ↦ congrArg x (φ.toEquiv.symm_apply_apply v)
  rw [harrow, indHomIntegrand_eq_of_iso φ W, hcomp]

/-- On `Fin n`, `indHomIntegrand` agrees identically with `sampleIntegrand`. -/
@[simp]
theorem indHomIntegrand_fin_eq_sampleIntegrand {n : ℕ} (F : SimpleGraph (Fin n))
    (W : Graphon Ω μ) (x : Fin n → Ω) :
    indHomIntegrand F W x = sampleIntegrand W F x := by
  classical
  rw [indHomIntegrand_eq_prod_edgeFinset_top, sampleIntegrand_eq_prod_edgeFinset_top]

/-- On `Fin n`, `indHomDensity` agrees identically with `sampleMass`. -/
@[simp]
theorem indHomDensity_fin_eq_sampleMass {n : ℕ} (F : SimpleGraph (Fin n)) (W : Graphon Ω μ) :
    indHomDensity F W = sampleMass W F := by
  rw [indHomDensity_def, sampleMass_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    indHomIntegrand_fin_eq_sampleIntegrand F W x)

/-- The singleton probability assigned to `F` by the $W$-random graph law `sampleGraph W n` is
`ENNReal.ofReal (indHomDensity F W)`. -/
theorem sampleGraph_singleton_eq_indHomDensity {n : ℕ} (W : Graphon Ω μ)
    (F : SimpleGraph (Fin n)) :
    sampleGraph W n {F} = ENNReal.ofReal (indHomDensity F W) := by
  rw [sampleGraph_singleton, indHomDensity_fin_eq_sampleMass]

/-- **Partition of unity.** Over all simple graphs on a finite vertex set `V`, the induced
homomorphism densities in a graphon `W` sum to `1`. -/
theorem sum_indHomDensity_eq_one [DecidableEq V] (W : Graphon Ω μ) :
    ∑ G : SimpleGraph V, indHomDensity G W = 1 := by
  let e := Fintype.equivFin V
  calc
    ∑ G : SimpleGraph V, indHomDensity G W
      = ∑ H : SimpleGraph (Fin (Fintype.card V)), indHomDensity (e.simpleGraph.symm H) W :=
        (Equiv.sum_comp e.simpleGraph.symm fun G ↦ indHomDensity G W).symm
    _ = ∑ H : SimpleGraph (Fin (Fintype.card V)), sampleMass W H := by
        refine Finset.sum_congr rfl fun H _ ↦ ?_
        have hiso : H.comap e ≃g H := Iso.comap e H
        rw [Equiv.symm_simpleGraph, Equiv.simpleGraph_apply, Equiv.symm_symm,
          ← indHomDensity_eq_of_iso hiso W, indHomDensity_fin_eq_sampleMass]
    _ = 1 := sum_sampleMass_eq_one W

end BasicProperties

/-! ### 3. Upward zeta sum and Möbius / inclusion–exclusion bridges -/

section Mobius

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : Type*} [Fintype V] [DecidableEq V]

/-- **Upward zeta sum.** Summing `indHomDensity G W` over all supergraphs `F ≤ G` on `V` recovers
the ordinary homomorphism density `homDensity F W`. -/
theorem sum_indHomDensity_supergraph_eq_homDensity (F : SimpleGraph V) [DecidableRel F.Adj]
    [DecidablePred (F ≤ ·)] (W : Graphon Ω μ) :
    ∑ G ∈ Finset.univ.filter (F ≤ ·), indHomDensity G W = homDensity F W := by
  classical
  have hfilter : Finset.univ.filter (p := (F ≤ ·)) =
      @Finset.filter (SimpleGraph V) (F ≤ ·) (Classical.decPred _) Finset.univ := by
    ext G; simp
  rw [hfilter]
  let e := Fintype.equivFin V
  let F' : SimpleGraph (Fin (Fintype.card V)) := e.simpleGraph F
  have hisoF : F ≃g F' := (Iso.comap e.symm F).symm
  calc
    ∑ G ∈ @Finset.filter (SimpleGraph V) (F ≤ ·) (Classical.decPred _) Finset.univ,
        indHomDensity G W
      = ∑ H ∈ Finset.univ.filter (F' ≤ ·), indHomDensity (e.simpleGraph.symm H) W := by
        refine Finset.sum_equiv e.simpleGraph (fun G ↦ ?_) fun G _ ↦ by simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F', Equiv.simpleGraph_apply]
        exact ⟨fun h ↦ comap_monotone e.symm.toEmbedding h,
          fun h ↦ by simpa using comap_monotone e.toEmbedding h⟩
    _ = ∑ H ∈ Finset.univ.filter (F' ≤ ·), sampleMass W H := by
        refine Finset.sum_congr rfl fun H _ ↦ ?_
        have hiso : H.comap e ≃g H := Iso.comap e H
        rw [Equiv.symm_simpleGraph, Equiv.simpleGraph_apply, Equiv.symm_symm,
          ← indHomDensity_eq_of_iso hiso W, indHomDensity_fin_eq_sampleMass]
    _ = homDensity F' W := sum_sampleMass_supergraph_eq_homDensity W F'
    _ = homDensity F W := homDensity_eq_of_iso hisoF W

/-- **Möbius transform of `homDensityParam`.** On `Fin n`, the graph-parameter Möbius transform of
`homDensityParam W` equals `indHomDensity · W`. -/
@[simp]
theorem graphParamMobius_homDensityParam (W : Graphon Ω μ) (n : ℕ) (F : SimpleGraph (Fin n)) :
    graphParamMobius (homDensityParam W) n F = indHomDensity F W := by
  classical
  have h := (eq_graphParamMobius_iff (homDensityParam W) fun G : SimpleGraph (Fin n) ↦
    indHomDensity G W).2 fun H ↦
      (sum_indHomDensity_supergraph_eq_homDensity H W).trans (homDensityParam_apply W H).symm
  exact (congrFun h F).symm

/-- **Inclusion–exclusion for induced homomorphism density.** On any finite vertex type `V`,
$t_{\mathrm{ind}}(F, W) = \sum_{G \ge F} (-1)^{|E(G)| - |E(F)|} t(G, W)$. -/
theorem indHomDensity_eq_sum_homDensity (F : SimpleGraph V) (W : Graphon Ω μ)
    [DecidablePred (F ≤ ·)] [∀ G : SimpleGraph V, DecidableRel G.Adj] :
    indHomDensity F W =
      ∑ G ∈ Finset.univ.filter (F ≤ ·),
        (-1 : ℝ) ^ (Nat.card G.edgeSet - Nat.card F.edgeSet) * homDensity G W := by
  classical
  have hfilter : Finset.univ.filter (p := (F ≤ ·)) =
      @Finset.filter (SimpleGraph V) (F ≤ ·) (Classical.decPred _) Finset.univ := by
    ext G; simp
  rw [hfilter]
  let e := Fintype.equivFin V
  let F' : SimpleGraph (Fin (Fintype.card V)) := e.simpleGraph F
  have hcard (G : SimpleGraph V) : Nat.card (e.simpleGraph G).edgeSet = Nat.card G.edgeSet :=
    Nat.card_congr (Iso.comap e.symm G).mapEdgeSet
  have hhom (G : SimpleGraph V) : homDensityParam W (Fintype.card V) (e.simpleGraph G) =
      homDensity G W := by
    rw [Equiv.simpleGraph_apply, homDensityParam_apply]
    exact homDensity_eq_of_iso (Iso.comap e.symm G).symm W
  calc
    indHomDensity F W = indHomDensity F' W :=
      indHomDensity_eq_of_iso (Iso.comap e.symm F) W
    _ = graphParamMobius (homDensityParam W) (Fintype.card V) F' :=
      (graphParamMobius_homDensityParam W (Fintype.card V) F').symm
    _ = ∑ H ∈ Finset.univ.filter (F' ≤ ·),
          (-1 : ℝ) ^ (Nat.card H.edgeSet - Nat.card F'.edgeSet) *
            homDensityParam W (Fintype.card V) H :=
      graphParamMobius_apply (homDensityParam W) (Fintype.card V) F'
    _ = ∑ G ∈ @Finset.filter (SimpleGraph V) (F ≤ ·) (Classical.decPred _) Finset.univ,
          (-1 : ℝ) ^ (Nat.card G.edgeSet - Nat.card F.edgeSet) * homDensity G W := by
      symm
      refine Finset.sum_equiv e.simpleGraph (fun G ↦ ?_) fun G _ ↦ by
        dsimp only [F']; rw [hcard G, hcard F, hhom G]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, F', Equiv.simpleGraph_apply]
      exact ⟨fun h ↦ comap_monotone e.symm.toEmbedding h,
        fun h ↦ by simpa using comap_monotone e.toEmbedding h⟩

/-- **Subset-of-nonedges inclusion–exclusion for induced homomorphism density.** On any finite
vertex type `V`, summing over all subsets `A` of nonedges in
`(⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset` yields
$t_{\mathrm{ind}}(F, W) = \sum_{A \subseteq E(F^{\mathrm{c}})} (-1)^{|A|} t(F \sqcup A, W)$,
where $F \sqcup A$ is the simple graph `F ⊔ fromEdgeSet A`. -/
theorem indHomDensity_eq_sum_powerset_homDensity (F : SimpleGraph V)
    [∀ G : SimpleGraph V, DecidableRel G.Adj] (W : Graphon Ω μ) :
    indHomDensity F W =
      ∑ A ∈ ((⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset).powerset,
        (-1 : ℝ) ^ #A * homDensity (F ⊔ fromEdgeSet (A : Set (Sym2 V))) W := by
  let _ : DecidablePred (F ≤ ·) := Classical.decPred _
  have hrec (G : SimpleGraph V) (hFG : F ≤ G) :
      F ⊔ fromEdgeSet (↑(G.edgeFinset \ F.edgeFinset) : Set (Sym2 V)) = G := by
    apply edgeSet_injective
    rw [edgeSet_sup, Finset.coe_sdiff, coe_edgeFinset, coe_edgeFinset,
      edgeSet_fromEdgeSet_of_subset (G := G) Set.sdiff_subset,
      Set.union_sdiff_cancel (edgeSet_mono hFG)]
  rw [indHomDensity_eq_sum_homDensity F W]
  refine Finset.sum_nbij'
    (fun G ↦ G.edgeFinset \ F.edgeFinset)
    (fun A ↦ F ⊔ fromEdgeSet (A : Set (Sym2 V)))
    (fun G _ ↦ Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff (edgeFinset_mono le_top) Finset.Subset.rfl))
    (fun A _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_sup_left])
    (fun G hG ↦ hrec G (Finset.mem_filter.mp hG).2)
    (fun A hA ↦ ?_) (fun G hG ↦ ?_)
  · have hAsub := Finset.mem_powerset.mp hA
    apply Finset.coe_injective
    rw [Finset.coe_sdiff, coe_edgeFinset, coe_edgeFinset, edgeSet_sup,
      edgeSet_fromEdgeSet_of_subset (G := (⊤ : SimpleGraph V)) fun e he ↦
        mem_edgeFinset.mp (Finset.sdiff_subset (hAsub (Finset.mem_coe.mp he)))]
    ext e
    simp only [Set.mem_sdiff, Set.mem_union, Finset.mem_coe]
    exact ⟨fun h ↦ h.1.resolve_left h.2, fun heA ↦
      ⟨Or.inr heA, fun heF ↦ (Finset.mem_sdiff.mp (hAsub heA)).2 (mem_edgeFinset.mpr heF)⟩⟩
  · have hFG : F ≤ G := (Finset.mem_filter.mp hG).2
    have hcardG : Nat.card G.edgeSet = #G.edgeFinset := by
      rw [Nat.card_eq_fintype_card, card_edgeSet]
    have hcardF : Nat.card F.edgeSet = #F.edgeFinset := by
      rw [Nat.card_eq_fintype_card, card_edgeSet]
    rw [hcardG, hcardF, ← Finset.card_sdiff_of_subset (edgeFinset_mono hFG), hrec G hFG]

end Mobius

/-! ### 4. Complement equivariance and self-complementary symmetry -/

section InternalCompl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private def complGraphon (W : Graphon Ω μ) : Graphon Ω μ where
  toSymmKernel :=
    { toFun := fun x y ↦ 1 - W x y
      symm' := fun x y ↦ by rw [W.symm]
      meas' := measurable_const.sub (f := fun _ : Ω × Ω ↦ (1 : ℝ)) W.measurable
      bdd' := ⟨1, fun x y ↦ abs_le.2 ⟨by linarith [W.le_one x y], by linarith [W.nonneg x y]⟩⟩ }
  mem01' := fun x y ↦ ⟨by linarith [W.le_one x y], by linarith [W.nonneg x y]⟩

@[simp]
private theorem complGraphon_apply (W : Graphon Ω μ) (x y : Ω) :
    complGraphon W x y = 1 - W x y :=
  (rfl)

private theorem edgeFactor_complGraphon {V : Type*} (W : Graphon Ω μ) (x : V → Ω) (e : Sym2 V) :
    edgeFactor (complGraphon W) x e = 1 - edgeFactor W x e := by
  induction e using Sym2.ind with | _ a b => simp

end InternalCompl

section Complement

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : Type*} [Fintype V]

/-- **Complement equivariance of `indHomIntegrand` (involutive form).** If `Wc` satisfies
`Wc x y = 1 - W x y` pointwise, then `indHomIntegrand Fᶜ Wc x = indHomIntegrand F W x`. -/
theorem indHomIntegrand_compl_of_eq_one_sub (F : SimpleGraph V) {W Wc : Graphon Ω μ}
    (hWc : ∀ x y, Wc x y = 1 - W x y) (x : V → Ω) :
    indHomIntegrand Fᶜ Wc x = indHomIntegrand F W x := by
  classical
  have hfac (e : Sym2 V) : edgeFactor Wc x e = 1 - edgeFactor W x e := by
    induction e using Sym2.ind with | _ a b => simp [hWc]
  have h1 : Fᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset := by
    ext e; induction e using Sym2.ind with | _ a b => simp
  have h2 : (⊤ : SimpleGraph V).edgeFinset \ Fᶜ.edgeFinset = F.edgeFinset := by
    ext e; induction e using Sym2.ind with | _ a b =>
      by_cases hab : a = b <;> simp [hab]
  rw [indHomIntegrand_def, indHomIntegrand_def, h2, h1, mul_comm]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun e _ ↦ by rw [hfac e]; ring)
    (Finset.prod_congr rfl fun e _ ↦ hfac e)

/-- **Complement equivariance of `indHomIntegrand` (swapped form).** If `Wc` satisfies
`Wc x y = 1 - W x y` pointwise, then `indHomIntegrand F Wc x = indHomIntegrand Fᶜ W x`. -/
theorem indHomIntegrand_of_eq_one_sub_eq_compl (F : SimpleGraph V) {W Wc : Graphon Ω μ}
    (hWc : ∀ x y, Wc x y = 1 - W x y) (x : V → Ω) :
    indHomIntegrand F Wc x = indHomIntegrand Fᶜ W x := by
  simpa only [compl_compl] using indHomIntegrand_compl_of_eq_one_sub Fᶜ hWc x

/-- **Complement equivariance of `indHomDensity` (involutive form).** Under pointwise graphon
complementation `Wc x y = 1 - W x y`,
$t_{\mathrm{ind}}(F^{\mathrm{c}}, W^{\mathrm{c}}) = t_{\mathrm{ind}}(F, W)$. -/
theorem indHomDensity_compl_of_eq_one_sub (F : SimpleGraph V) {W Wc : Graphon Ω μ}
    (hWc : ∀ x y, Wc x y = 1 - W x y) :
    indHomDensity Fᶜ Wc = indHomDensity F W := by
  rw [indHomDensity_def, indHomDensity_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    indHomIntegrand_compl_of_eq_one_sub F hWc x)

/-- **Complement equivariance of `indHomDensity` (swapped form).** Under pointwise graphon
complementation `Wc x y = 1 - W x y`,
$t_{\mathrm{ind}}(F, W^{\mathrm{c}}) = t_{\mathrm{ind}}(F^{\mathrm{c}}, W)$. -/
theorem indHomDensity_of_eq_one_sub_eq_compl (F : SimpleGraph V) {W Wc : Graphon Ω μ}
    (hWc : ∀ x y, Wc x y = 1 - W x y) :
    indHomDensity F Wc = indHomDensity Fᶜ W := by
  simpa only [compl_compl] using indHomDensity_compl_of_eq_one_sub Fᶜ hWc

/-- **Almost-everywhere complement equivariance of `indHomDensity`.** If `Wc = 1 - W` holds
$(\mu \otimes \mu)$-almost everywhere, then `indHomDensity Fᶜ Wc = indHomDensity F W`. -/
theorem indHomDensity_compl_of_ae_eq_one_sub (F : SimpleGraph V) {W Wc : Graphon Ω μ}
    (hWc : ∀ᵐ p ∂(μ.prod μ), Wc p.1 p.2 = 1 - W p.1 p.2) :
    indHomDensity Fᶜ Wc = indHomDensity F W := by
  have hae : ∀ᵐ p ∂(μ.prod μ), Wc p.1 p.2 = complGraphon W p.1 p.2 := hWc
  rw [indHomDensity_congr_ae Fᶜ hae]
  exact indHomDensity_compl_of_eq_one_sub F fun _ _ ↦ rfl

/-- **Self-complementary graphon symmetry of `indHomDensity`.** If `Wc` satisfies
`Wc x y = 1 - W x y` pointwise and `cutDist W Wc = 0`, then
`indHomDensity F W = indHomDensity Fᶜ W` for every simple graph `F` on `V`. -/
theorem indHomDensity_compl_eq_of_cutDist_eq_zero (F : SimpleGraph V) {W Wc : Graphon Ω μ}
    (hWc : ∀ x y, Wc x y = 1 - W x y) (hzero : cutDist W Wc = 0) :
    indHomDensity F W = indHomDensity Fᶜ W := by
  classical
  have hhom : ∀ G : SimpleGraph V, homDensity G W = homDensity G Wc := fun G ↦ by
    have hbound := abs_homDensity_sub_le_cutDist G W Wc
    rw [hzero, mul_zero] at hbound
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _)))
  have heq : indHomDensity F W = indHomDensity F Wc := by
    rw [indHomDensity_eq_sum_homDensity F W, indHomDensity_eq_sum_homDensity F Wc]
    exact Finset.sum_congr rfl fun G _ ↦ by rw [hhom G]
  exact heq.trans (indHomDensity_of_eq_one_sub_eq_compl F hWc)

end Complement

/-! ### 5. Two-sided induced counting lemma, descent to `GraphonSpace`, and separation -/

section Counting

section SameCarrier

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : Type*} [Fintype V]

private theorem abs_integral_le_cutNorm_of_factors (K : SymmKernel Ω μ) (a b : V)
    [DecidableEq V]
    (f : (V → Ω) → ℝ) (hf : Integrable f (Measure.pi fun _ : V ↦ μ))
    (p q : (V → Ω) → Ω → ℝ) (hpm : ∀ z, Measurable (p z)) (hqm : ∀ z, Measurable (q z))
    (hp1 : ∀ z u, p z u ∈ Icc (0 : ℝ) 1) (hq1 : ∀ z t, q z t ∈ Icc (0 : ℝ) 1)
    (hfac : ∀ z u t, f (update (update z a u) b t) = p z u * q z t * K u t) :
    |∫ x, f x ∂(Measure.pi fun _ : V ↦ μ)| ≤ cutNorm μ K := by
  rw [TauCeti.integral_pi_eq_integral_integral_update (fun _ : V ↦ μ) a b hf]
  have hbound : ∀ z : V → Ω,
      ‖∫ w : Ω × Ω, f (update (update z a w.1) b w.2) ∂μ.prod μ‖ ≤ cutNorm μ K := fun z ↦ by
    have hinner : (∫ w : Ω × Ω, f (update (update z a w.1) b w.2) ∂μ.prod μ)
        = K.testIntegral μ (p z) (q z) := by
      rw [SymmKernel.testIntegral_def]
      exact integral_congr_ae (ae_of_all _ fun w ↦ hfac z w.1 w.2)
    rw [Real.norm_eq_abs, hinner]
    exact abs_testIntegral_le_cutNorm μ K (hpm z) (hqm z) (hp1 z) (hq1 z)
  simpa [Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : V ↦ μ) (ae_of_all _ hbound)

omit [Fintype V] in
private theorem prod_edgeFactor_erase_update_update [DecidableEq V] (E : Finset (Sym2 V))
    (G : Sym2 V → Graphon Ω μ) {a b : V} (hab : a ≠ b) (z : V → Ω) (u t : Ω) :
    (∏ e ∈ E.erase s(a, b), edgeFactor (G e) (update (update z a u) b t) e)
      = (∏ e ∈ (E.erase s(a, b)).filter (fun e ↦ b ∉ e), edgeFactor (G e) (update z a u) e)
        * ∏ e ∈ (E.erase s(a, b)).filter (fun e ↦ ¬ b ∉ e), edgeFactor (G e) (update z b t) e := by
  have hmem_b : ∀ e ∈ (E.erase s(a, b)).filter (fun e ↦ b ∉ e), b ∉ e :=
    fun _ he ↦ (Finset.mem_filter.1 he).2
  have hmem_a : ∀ e ∈ (E.erase s(a, b)).filter (fun e ↦ ¬ b ∉ e), a ∉ e := fun e he ↦ by
    obtain ⟨heE, hb⟩ := Finset.mem_filter.1 he
    rw [not_not] at hb
    exact fun ha ↦ Finset.ne_of_mem_erase heE ((Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩)
  rw [← Finset.prod_filter_mul_prod_filter_not (E.erase s(a, b)) (fun e ↦ b ∉ e)]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e he ↦ ?_)
    (Finset.prod_congr rfl fun e he ↦ ?_)
  · refine edgeFactor_congr (G e) fun v hv ↦ ?_
    have hvb : v ≠ b := by rintro rfl; exact hmem_b e he hv
    exact update_of_ne hvb t (update z a u)
  · refine edgeFactor_congr (G e) fun v hv ↦ ?_
    have hva : v ≠ a := by rintro rfl; exact hmem_a e he hv
    by_cases hvb : v = b
    · subst hvb; rw [update_self, update_self]
    · rw [update_of_ne hvb t (update z a u), update_of_ne hva u z, update_of_ne hvb t z]

private theorem abs_integral_prod_mul_sub_le [DecidableEq V] (E : Finset (Sym2 V))
    (G : Sym2 V → Graphon Ω μ) (U W : Graphon Ω μ) (e₀ : Sym2 V) (he₀ : ¬ e₀.IsDiag) :
    |∫ x, (∏ e ∈ E.erase e₀, edgeFactor (G e) x e)
        * (edgeFactor U x e₀ - edgeFactor W x e₀) ∂(Measure.pi fun _ : V ↦ μ)|
      ≤ cutNorm μ (U.toSymmKernel - W.toSymmKernel) := by
  revert he₀
  induction e₀ using Sym2.ind with
  | _ a b =>
    intro he₀
    have hab : a ≠ b := fun h ↦ he₀ (Sym2.mk_isDiag_iff.2 h)
    simpa only [edgeFactor_mk] using
      abs_integral_le_cutNorm_of_factors (U.toSymmKernel - W.toSymmKernel) a b
        (fun x ↦ (∏ e ∈ E.erase s(a, b), edgeFactor (G e) x e) * (U (x a) (x b) - W (x a) (x b)))
        (by
          have hm : Measurable fun x : V → Ω ↦ U (x a) (x b) - W (x a) (x b) := by
            convert (measurable_edgeFactor U s(a, b)).sub (measurable_edgeFactor W s(a, b)) using 1
            funext x; rw [Pi.sub_apply, edgeFactor_mk, edgeFactor_mk]
          refine (integrable_prod_edgeFactor (E.erase s(a, b)) G).mul_bdd (c := 1)
            hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [U.nonneg (x a) (x b), W.le_one (x a) (x b)],
            by linarith [U.le_one (x a) (x b), W.nonneg (x a) (x b)]⟩)
        (fun z u ↦ ∏ e ∈ (E.erase s(a, b)).filter (fun e ↦ b ∉ e),
          edgeFactor (G e) (update z a u) e)
        (fun z t ↦ ∏ e ∈ (E.erase s(a, b)).filter (fun e ↦ ¬ b ∉ e),
          edgeFactor (G e) (update z b t) e)
        (fun z ↦ (measurable_prod_edgeFactor _ G).comp (measurable_update z))
        (fun z ↦ (measurable_prod_edgeFactor _ G).comp (measurable_update z))
        (fun _ _ ↦ ⟨prod_edgeFactor_nonneg _ G _, prod_edgeFactor_le_one _ G _⟩)
        (fun _ _ ↦ ⟨prod_edgeFactor_nonneg _ G _, prod_edgeFactor_le_one _ G _⟩)
        fun z u t ↦ by
          have hva : update (update z a u) b t a = u := by
            rw [update_of_ne hab t (update z a u), update_self a u z]
          have hvb : update (update z a u) b t b = t := update_self b t (update z a u)
          have hK : (U.toSymmKernel - W.toSymmKernel) u t = U u t - W u t := rfl
          rw [prod_edgeFactor_erase_update_update E G hab z u t, hva, hvb, hK]

private theorem abs_integral_family_hybrid_sub_le [DecidableEq V] (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (GU GW : Sym2 V → Graphon Ω μ) {C : ℝ}
    (hstep : ∀ e ∈ E, cutNorm μ ((GU e).toSymmKernel - (GW e).toSymmKernel) ≤ C)
    (D : Finset (Sym2 V)) : D ⊆ E →
    |(∫ x, ∏ e ∈ E, edgeFactor (if e ∈ D then GU e else GW e) x e ∂(Measure.pi fun _ : V ↦ μ))
        - ∫ x, ∏ e ∈ E, edgeFactor (GW e) x e ∂(Measure.pi fun _ : V ↦ μ)|
      ≤ (D.card : ℝ) * C := by
  induction D using Finset.induction_on with
  | empty => intro _; simp
  | @insert e₀ D' he₀D' ih =>
    intro hsub
    have he₀E : e₀ ∈ E := hsub (Finset.mem_insert_self e₀ D')
    have hD'E : D' ⊆ E := (Finset.subset_insert _ _).trans hsub
    have key (x : V → Ω) :
        (∏ e ∈ E, edgeFactor (if e ∈ insert e₀ D' then GU e else GW e) x e)
          - (∏ e ∈ E, edgeFactor (if e ∈ D' then GU e else GW e) x e)
        = (∏ e ∈ E.erase e₀, edgeFactor (if e ∈ D' then GU e else GW e) x e)
            * (edgeFactor (GU e₀) x e₀ - edgeFactor (GW e₀) x e₀) := by
      rw [← Finset.prod_erase_mul E
          (fun e ↦ edgeFactor (if e ∈ insert e₀ D' then GU e else GW e) x e) he₀E,
        ← Finset.prod_erase_mul E
          (fun e ↦ edgeFactor (if e ∈ D' then GU e else GW e) x e) he₀E]
      have hcongr : ∀ e ∈ E.erase e₀,
          edgeFactor (if e ∈ insert e₀ D' then GU e else GW e) x e
            = edgeFactor (if e ∈ D' then GU e else GW e) x e := fun e he ↦ by
        have hmem : (e ∈ insert e₀ D') ↔ e ∈ D' := by
          simp [Finset.mem_insert, Finset.ne_of_mem_erase he]
        simp only [hmem]
      rw [Finset.prod_congr rfl hcongr]
      have h1 : (if e₀ ∈ insert e₀ D' then GU e₀ else GW e₀) = GU e₀ := by simp
      have h2 : (if e₀ ∈ D' then GU e₀ else GW e₀) = GW e₀ := by simp [he₀D']
      rw [h1, h2]; ring
    have hswap :
        |(∫ x, ∏ e ∈ E, edgeFactor (if e ∈ insert e₀ D' then GU e else GW e) x e
              ∂(Measure.pi fun _ : V ↦ μ))
            - ∫ x, ∏ e ∈ E, edgeFactor (if e ∈ D' then GU e else GW e) x e
              ∂(Measure.pi fun _ : V ↦ μ)| ≤ C := by
      rw [← integral_sub (integrable_prod_edgeFactor E _) (integrable_prod_edgeFactor E _)]
      have hfun : (fun x : V → Ω ↦
            (∏ e ∈ E, edgeFactor (if e ∈ insert e₀ D' then GU e else GW e) x e)
              - ∏ e ∈ E, edgeFactor (if e ∈ D' then GU e else GW e) x e)
          = fun x : V → Ω ↦
              (∏ e ∈ E.erase e₀, edgeFactor (if e ∈ D' then GU e else GW e) x e)
                * (edgeFactor (GU e₀) x e₀ - edgeFactor (GW e₀) x e₀) := funext key
      rw [hfun]
      exact (abs_integral_prod_mul_sub_le E _ (GU e₀) (GW e₀) e₀ (hE e₀ he₀E)).trans
        (hstep e₀ he₀E)
    have htri := abs_sub_le
      (∫ x, ∏ e ∈ E, edgeFactor (if e ∈ insert e₀ D' then GU e else GW e) x e
        ∂(Measure.pi fun _ : V ↦ μ))
      (∫ x, ∏ e ∈ E, edgeFactor (if e ∈ D' then GU e else GW e) x e
        ∂(Measure.pi fun _ : V ↦ μ))
      (∫ x, ∏ e ∈ E, edgeFactor (GW e) x e ∂(Measure.pi fun _ : V ↦ μ))
    have hcard : ((insert e₀ D').card : ℝ) = D'.card + 1 := by
      rw [Finset.card_insert_of_notMem he₀D']; push_cast; ring
    rw [hcard]
    linarith [htri, hswap, ih hD'E]

/-- **Two-sided induced counting lemma (same-carrier cut-norm form).** On any probability space
$(\Omega, \mu)$ and finite vertex type `V`, the induced homomorphism densities of `F` in two
graphons `U` and `W` differ by at most $\binom{|V|}{2} \lVert U - W \rVert_\square$. -/
theorem abs_indHomDensity_sub_le_cutNorm (F : SimpleGraph V) (U W : Graphon Ω μ) :
    |indHomDensity F U - indHomDensity F W| ≤
      ((Fintype.card V).choose 2 : ℝ) * cutNorm μ (U.toSymmKernel - W.toSymmKernel) := by
  classical
  set E₀ : Finset (Sym2 V) := (⊤ : SimpleGraph V).edgeFinset
  let GU : Sym2 V → Graphon Ω μ := fun e ↦ if e ∈ F.edgeFinset then U else complGraphon U
  let GW : Sym2 V → Graphon Ω μ := fun e ↦ if e ∈ F.edgeFinset then W else complGraphon W
  have hE₀ : ∀ e ∈ E₀, ¬ e.IsDiag := fun _ he ↦ not_isDiag_of_mem_edgeFinset he
  have hstep : ∀ e ∈ E₀,
      cutNorm μ ((GU e).toSymmKernel - (GW e).toSymmKernel) ≤
        cutNorm μ (U.toSymmKernel - W.toSymmKernel) := fun e _ ↦ by
    dsimp only [GU, GW]
    split_ifs
    · exact le_rfl
    · have hneg : (complGraphon U).toSymmKernel - (complGraphon W).toSymmKernel =
          -(U.toSymmKernel - W.toSymmKernel) := by
        ext x y
        simp only [SymmKernel.coe_sub, SymmKernel.coe_neg, Graphon.coe_toSymmKernel,
          Pi.sub_apply, Pi.neg_apply, complGraphon_apply]
        ring
      rw [hneg, cutNorm_neg]
  have htel := abs_integral_family_hybrid_sub_le E₀ hE₀ GU GW hstep E₀ Finset.Subset.rfl
  have hintU : (∫ x, ∏ e ∈ E₀, edgeFactor (if e ∈ E₀ then GU e else GW e) x e
        ∂(Measure.pi fun _ : V ↦ μ)) = indHomDensity F U := by
    rw [indHomDensity_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [indHomIntegrand_eq_prod_edgeFinset_top]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    rw [ite_eq_left_iff.mpr fun hne ↦ (hne he).elim]; dsimp only [GU]
    split_ifs with hF <;> [rfl; exact edgeFactor_complGraphon U x e]
  have hintW : (∫ x, ∏ e ∈ E₀, edgeFactor (GW e) x e
        ∂(Measure.pi fun _ : V ↦ μ)) = indHomDensity F W := by
    rw [indHomDensity_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [indHomIntegrand_eq_prod_edgeFinset_top]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    dsimp only [GW]; split_ifs with hF <;> [rfl; exact edgeFactor_complGraphon W x e]
  have hcard : (E₀.card : ℝ) = ((Fintype.card V).choose 2 : ℝ) := by
    dsimp only [E₀]; rw [card_edgeFinset_top_eq_card_choose_two]
  rwa [hintU, hintW, hcard] at htel

end SameCarrier

section CrossCarrier

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
  {V : Type*} [Fintype V]

/-- **Two-sided induced counting lemma (cross-carrier coupling form).** Along any coupling `π` of
`μ₁` and `μ₂`, the induced homomorphism densities of `F` in `U` and `W` differ by at most
$\binom{|V|}{2}$ times the cut norm of `overlayDiff U W π`. -/
theorem indHomDensity_coupling_sub_le (F : SimpleGraph V) (U : Graphon Ω₁ μ₁)
    (W : Graphon Ω₂ μ₂) {π : Measure (Ω₁ × Ω₂)} (hπ : IsCoupling π μ₁ μ₂) :
    |indHomDensity F U - indHomDensity F W| ≤
      ((Fintype.card V).choose 2 : ℝ) * @cutNorm _ _ π hπ.isFiniteMeasure (overlayDiff U W π) := by
  let _ := hπ.isProbabilityMeasure
  have hU : indHomDensity F (U.comap Prod.fst measurable_fst π) = indHomDensity F U :=
    indHomDensity_comap F U hπ.measurePreserving_fst
  have hW : indHomDensity F (W.comap Prod.snd measurable_snd π) = indHomDensity F W :=
    indHomDensity_comap F W hπ.measurePreserving_snd
  have hker : (U.comap Prod.fst measurable_fst π).toSymmKernel -
      (W.comap Prod.snd measurable_snd π).toSymmKernel = overlayDiff U W π := by
    ext p q; simp
  have h := abs_indHomDensity_sub_le_cutNorm F (U.comap Prod.fst measurable_fst π)
    (W.comap Prod.snd measurable_snd π)
  rwa [hU, hW, hker] at h

/-- **Two-sided induced counting lemma (cut-distance form).** Across arbitrary probability
carriers,
$|t_{\mathrm{ind}}(F, U) - t_{\mathrm{ind}}(F, W)| \le \binom{|V|}{2} \delta_\square(U, W)$. -/
theorem abs_indHomDensity_sub_le_cutDist (F : SimpleGraph V) (U : Graphon Ω₁ μ₁)
    (W : Graphon Ω₂ μ₂) :
    |indHomDensity F U - indHomDensity F W| ≤ ((Fintype.card V).choose 2 : ℝ) * cutDist U W := by
  by_cases hV : (Fintype.card V).choose 2 = 0
  · have h := indHomDensity_coupling_sub_le F U W (isCoupling_prod μ₁ μ₂)
    simpa [hV] using h
  · have hcard : 0 < ((Fintype.card V).choose 2 : ℝ) := by positivity
    have hdiv : |indHomDensity F U - indHomDensity F W| / ((Fintype.card V).choose 2 : ℝ) ≤
        cutDist U W :=
      le_cutDist U W fun π hπ ↦ by
        rw [div_le_iff₀ hcard]
        simpa only [mul_comm] using indHomDensity_coupling_sub_le F U W hπ
    calc
      |indHomDensity F U - indHomDensity F W|
          = ((Fintype.card V).choose 2 : ℝ) *
              (|indHomDensity F U - indHomDensity F W| / ((Fintype.card V).choose 2 : ℝ)) := by
                field_simp
      _ ≤ ((Fintype.card V).choose 2 : ℝ) * cutDist U W :=
        mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)

/-- **Cross-carrier separation of graphons by induced homomorphism densities.** Two graphons on
arbitrary probability spaces are at cut distance zero if and only if they have the same induced
homomorphism density for every simple graph on `Fin n` across all `n : ℕ`. -/
theorem cutDist_eq_zero_iff_forall_indHomDensity_eq_cross (U : Graphon Ω₁ μ₁)
    (W : Graphon Ω₂ μ₂) :
    cutDist U W = 0 ↔
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)), indHomDensity F U = indHomDensity F W := by
  constructor
  · intro h n F
    have hbound := abs_indHomDensity_sub_le_cutDist F U W
    rw [h, mul_zero] at hbound
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _)))
  · intro h
    rw [cutDist_eq_zero_iff_forall_homDensity_eq_cross]
    intro n F _
    classical
    rw [← sum_indHomDensity_supergraph_eq_homDensity F U,
      ← sum_indHomDensity_supergraph_eq_homDensity F W]
    exact Finset.sum_congr rfl fun G _ ↦ h n G

end CrossCarrier

section QuotientSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : Type*} [Fintype V]

/-- Induced homomorphism density is Lipschitz with constant $\binom{|V|}{2}$ for the cut-distance
pseudometric on `Graphon Ω μ`. -/
theorem lipschitzWith_indHomDensity (F : SimpleGraph V) :
    LipschitzWith ((Fintype.card V).choose 2 : NNReal) (indHomDensity F : Graphon Ω μ → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun U W ↦ ?_
  rw [Real.dist_eq, NNReal.coe_natCast, Graphon.dist_eq_cutDist]
  exact abs_indHomDensity_sub_le_cutDist F U W

/-- The induced homomorphism density of a finite graph `F`, descended to the metric quotient
`GraphonSpace Ω μ`. -/
def indHomDensityOnSpace (F : SimpleGraph V) : GraphonSpace Ω μ → ℝ :=
  SeparationQuotient.lift (indHomDensity F) fun _ _ h ↦
    (h.map (lipschitzWith_indHomDensity F).continuous).eq

/-- Defining quotient-lift formula for `indHomDensityOnSpace`. -/
theorem indHomDensityOnSpace_def (F : SimpleGraph V) :
    indHomDensityOnSpace (μ := μ) F = SeparationQuotient.lift (indHomDensity F) fun _ _ h ↦
      (h.map (lipschitzWith_indHomDensity F).continuous).eq := (rfl)

/-- Evaluating `indHomDensityOnSpace` on the quotient class of a graphon representative recovers
`indHomDensity`. -/
@[simp]
theorem indHomDensityOnSpace_mk (F : SimpleGraph V) (W : Graphon Ω μ) :
    indHomDensityOnSpace (μ := μ) F (SeparationQuotient.mk W) = indHomDensity F W :=
  SeparationQuotient.lift_mk (fun _ _ h ↦ (h.map (lipschitzWith_indHomDensity F).continuous).eq) W

/-- Induced homomorphism density on `GraphonSpace` is nonnegative. -/
theorem indHomDensityOnSpace_nonneg (F : SimpleGraph V) (W : GraphonSpace Ω μ) :
    0 ≤ indHomDensityOnSpace F W := by
  obtain ⟨U, rfl⟩ := SeparationQuotient.surjective_mk W
  simpa using indHomDensity_nonneg F U

/-- Induced homomorphism density on `GraphonSpace` is bounded above by `1`. -/
theorem indHomDensityOnSpace_le_one (F : SimpleGraph V) (W : GraphonSpace Ω μ) :
    indHomDensityOnSpace F W ≤ 1 := by
  obtain ⟨U, rfl⟩ := SeparationQuotient.surjective_mk W
  simpa using indHomDensity_le_one F U

/-- Induced homomorphism density on `GraphonSpace` is Lipschitz with constant $\binom{|V|}{2}$. -/
theorem lipschitzWith_indHomDensityOnSpace (F : SimpleGraph V) :
    LipschitzWith ((Fintype.card V).choose 2 : NNReal) (indHomDensityOnSpace (μ := μ) F) := by
  refine LipschitzWith.of_dist_le_mul (SeparationQuotient.surjective_mk.forall₂.2 fun U W ↦ ?_)
  rw [indHomDensityOnSpace_mk, indHomDensityOnSpace_mk, SeparationQuotient.dist_mk]
  exact (lipschitzWith_indHomDensity F).dist_le_mul U W

/-- Induced homomorphism density is continuous on `GraphonSpace`. -/
theorem continuous_indHomDensityOnSpace (F : SimpleGraph V) :
    Continuous (indHomDensityOnSpace (μ := μ) F) :=
  (lipschitzWith_indHomDensityOnSpace (μ := μ) F).continuous

/-- Partition of unity for induced homomorphism densities on `GraphonSpace`. -/
theorem sum_indHomDensityOnSpace_eq_one [DecidableEq V] (x : GraphonSpace Ω μ) :
    ∑ G : SimpleGraph V, indHomDensityOnSpace G x = 1 := by
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x
  simp_rw [indHomDensityOnSpace_mk]
  exact sum_indHomDensity_eq_one W

/-- **Point separation on `GraphonSpace` by induced homomorphism densities.** Two points of
`GraphonSpace Ω μ` are equal if and only if they have the same induced homomorphism density for
every finite simple graph on `Fin n`. -/
theorem graphonSpace_ext_indHomDensity (U W : GraphonSpace Ω μ) :
    U = W ↔ ∀ (n : ℕ) (F : SimpleGraph (Fin n)),
      indHomDensityOnSpace F U = indHomDensityOnSpace F W := by
  obtain ⟨U, rfl⟩ := SeparationQuotient.surjective_mk U
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk W
  simp only [graphonSpace_mk_eq_mk_iff, indHomDensityOnSpace_mk]
  exact cutDist_eq_zero_iff_forall_indHomDensity_eq_cross U W

/-- Non-degeneracy witness separating `indHomDensity` from `homDensity` on every probability
carrier `(Ω, μ)`: for the edgeless graph on `Fin 2` and the constant half-density graphon,
$t_{\mathrm{ind}}(\bot, W_{1/2}) = 1/2 \ne 1 = t(\bot, W_{1/2})$. -/
theorem exists_indHomDensity_ne_homDensity :
    ∃ (F : SimpleGraph (Fin 2)) (_ : DecidableRel F.Adj) (W : Graphon Ω μ),
      indHomDensity F W ≠ homDensity F W := by
  let p : I := ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
  refine ⟨⊥, inferInstance, Graphon.const μ p, ?_⟩
  have h1 : indHomDensity (⊥ : SimpleGraph (Fin 2)) (Graphon.const μ p) = 1 / 2 := by
    rw [indHomDensity_bot_of_eq_one_sub (Wc := Graphon.const μ p)
      (fun _ _ ↦ by simp only [Graphon.const_apply, p]; norm_num),
      homDensity_const, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    norm_num [p]
  rw [h1, homDensity_bot]
  norm_num

end QuotientSpace

end Counting

end DenseGraphLimits

end TauCeti
