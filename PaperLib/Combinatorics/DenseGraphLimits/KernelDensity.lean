module

public import PaperLib.Combinatorics.DenseGraphLimits.Operations
public import PaperLib.Combinatorics.DenseGraphLimits.Quasirandom
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Structural
public import TauCeti.Combinatorics.DenseGraphLimits.Kernel.L2

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Symmetric-Kernel Homomorphism Densities, Signed Kernels, and Integral Operators

This module extends homomorphism densities from `[0, 1]`-valued graphons to general bounded
symmetric kernels `K : SymmKernel Ω μ` and develops the signed-kernel expansion and Hilbert–Schmidt
operator toolkit used in extremal and Ramsey graph-limit theory:

1. **Symmetric-kernel edge factors and homomorphism densities**
   (`SymmKernel.edgeFactor`, `kernelHomDensity`): orientation-free edge factors on `Sym2 V` and
   homomorphism densities `t(F, K)` defined on arbitrary finite vertex types without decidability
   typeclasses in the signature, matching `homDensity` on `W.toSymmKernel`, satisfying
   normalization, sign/scalar scaling, isomorphism and embedding invariance, disjoint-union
   multiplicativity, and explicit small-graph formulas for `K₂`, `K₃`, and `C₄`.
2. **Signed kernels and the universal even-subgraph expansion**
   (`Graphon.signedKernel`, `SimpleGraph.evenPosSubgraphs`,
   `two_pow_mul_homDensity_add_compl`, `homDensity_add_compl_eq_sum_evenPosSubgraphs`): passing from
   a graphon `W` to `U = 2 W - 1` maps complementation to negation (`W.compl.signedKernel = -U`),
   canceling all odd-edge subgraphs in the expansion of `t(H, W) + t(H, W.compl)` over spanning
   subgraphs of `H`.
3. **Kernel degrees, Hilbert–Schmidt integral operators, path kernels, and $L^2$-contraction**
   (`SymmKernel.degree`, `SymmKernel.meanDegree`, `SymmKernel.integralOp`, `SymmKernel.pathTwo`,
   `SymmKernel.pathThree`): degree profiles, mean degrees, integral operators `T_K h(x) =
   ∫ K(x, y) h(y) dμ(y)`, bundled two-edge and three-edge path kernels `K^(2)` and `K^(3)`, and
   Hilbert–Schmidt $L^2$-contraction bounds.

## Main declarations

- `TauCeti.DenseGraphLimits.SymmKernel.edgeFactor`, `TauCeti.DenseGraphLimits.kernelHomDensity`:
  edge factors and homomorphism densities for general symmetric kernels.
- `TauCeti.DenseGraphLimits.Graphon.signedKernel`, `SimpleGraph.evenPosSubgraphs`,
  `TauCeti.DenseGraphLimits.two_pow_mul_homDensity_add_compl`,
  `TauCeti.DenseGraphLimits.homDensity_add_compl_eq_sum_evenPosSubgraphs`: signed kernel `2W - 1`
  and the universal even-subgraph expansion for `t(H, W) + t(H, W.compl)`.
- `TauCeti.DenseGraphLimits.SymmKernel.degree`, `TauCeti.DenseGraphLimits.SymmKernel.meanDegree`,
  `TauCeti.DenseGraphLimits.SymmKernel.integralOp`,
  `TauCeti.DenseGraphLimits.SymmKernel.pathTwo`, `TauCeti.DenseGraphLimits.SymmKernel.pathThree`:
  kernel degree, mean degree, integral operator, and bundled path kernels.
- `TauCeti.DenseGraphLimits.SymmKernel.sq_integralOp_le_integral_sq_mul`,
  `TauCeti.DenseGraphLimits.SymmKernel.abs_integralOp_le_sqrt_integral_sq`,
  `TauCeti.DenseGraphLimits.SymmKernel.integral_integralOp_sq_le_l2sq_mul`,
  `TauCeti.DenseGraphLimits.SymmKernel.integral_integralOp_sq_le`,
  `TauCeti.DenseGraphLimits.SymmKernel.sq_meanDegree_le_integral_degree_sq`,
  `TauCeti.DenseGraphLimits.SymmKernel.integral_integralOp_degree_sq_le`,
  `TauCeti.DenseGraphLimits.SymmKernel.l2sq_pathThree_le_l2sq_pathTwo`: Hilbert–Schmidt
  Cauchy–Schwarz and $L^2$-contraction inequalities.
-/

public section

noncomputable section

open MeasureTheory Set

open scoped unitInterval

/-! ### 1. Even-size nonempty spanning subgraphs -/

namespace SimpleGraph

section EvenPosSubgraphs

variable {V : Type*} [Fintype V]

/-- The finset of spanning subgraphs `F ≤ H` having a positive even number of edges. -/
def evenPosSubgraphs (H : SimpleGraph V) [DecidableRel H.Adj] : Finset (SimpleGraph V) := by
  classical
  exact (H.edgeFinset.powerset.filter fun E : Finset (Sym2 V) ↦ 0 < E.card ∧ Even E.card).image
    fun E : Finset (Sym2 V) ↦ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))

private theorem fromEdgeSet_le_of_subset {H : SimpleGraph V} [DecidableRel H.Adj]
    {E : Finset (Sym2 V)} (hE : E ⊆ H.edgeFinset) :
    SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) ≤ H := by
  intro a b hab
  rw [SimpleGraph.fromEdgeSet_adj] at hab
  exact SimpleGraph.mem_edgeFinset.mp (hE hab.1)

private theorem edgeFinset_fromEdgeSet_of_subset {H : SimpleGraph V} [DecidableRel H.Adj]
    {E : Finset (Sym2 V)} (hE : E ⊆ H.edgeFinset)
    (d : Fintype (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet) :
    @SimpleGraph.edgeFinset V (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) d = E := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
  refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
  exact SimpleGraph.not_isDiag_of_mem_edgeSet H (SimpleGraph.mem_edgeFinset.mp (hE he))

/-- A spanning subgraph `F` belongs to `H.evenPosSubgraphs` if and only if `F ≤ H`,
`0 < F.edgeFinset.card`, and `Even F.edgeFinset.card`. -/
@[simp]
theorem mem_evenPosSubgraphs (H : SimpleGraph V) [DecidableRel H.Adj]
    (F : SimpleGraph V) [dF : DecidableRel F.Adj] :
    F ∈ H.evenPosSubgraphs ↔ F ≤ H ∧ 0 < F.edgeFinset.card ∧ Even F.edgeFinset.card := by
  classical
  dsimp only [evenPosSubgraphs]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨E, ⟨hsub, hpos, hev⟩, rfl⟩
    have hedge : @SimpleGraph.edgeFinset V (SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))
        (@SimpleGraph.fintypeEdgeSet V (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) _ dF) = E :=
      edgeFinset_fromEdgeSet_of_subset hsub _
    exact ⟨fromEdgeSet_le_of_subset hsub, by rw [hedge]; exact hpos, by rw [hedge]; exact hev⟩
  · rintro ⟨hle, hpos, hev⟩
    refine ⟨F.edgeFinset, ⟨SimpleGraph.edgeFinset_mono hle, hpos, hev⟩, ?_⟩
    rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]

/-- Summing a function of `F` over `H.evenPosSubgraphs` equals summing the corresponding function
over nonempty even-cardinality subsets of `H.edgeFinset`. -/
theorem sum_evenPosSubgraphs_eq_sum_powerset {β : Type*} [AddCommMonoid β]
    (H : SimpleGraph V) [DecidableRel H.Adj] (f : SimpleGraph V → β) :
    ∑ F ∈ H.evenPosSubgraphs, f F =
      ∑ E ∈ H.edgeFinset.powerset.filter (fun E ↦ 0 < E.card ∧ Even E.card),
        f (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) := by
  classical
  dsimp only [evenPosSubgraphs]
  refine Finset.sum_image fun E₁ hE₁ E₂ hE₂ heq ↦ ?_
  have h1 : E₁ ⊆ H.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hE₁).1
  have h2 : E₂ ⊆ H.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hE₂).1
  have hset : (SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 V))).edgeFinset =
      (SimpleGraph.fromEdgeSet (E₂ : Set (Sym2 V))).edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, heq]
  rw [edgeFinset_fromEdgeSet_of_subset h1, edgeFinset_fromEdgeSet_of_subset h2] at hset
  exact hset

end EvenPosSubgraphs

end SimpleGraph

namespace TauCeti

namespace DenseGraphLimits

/-! ### 2. Symmetric-kernel edge factors and homomorphism densities -/

section KernelEdgeFactor

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Type*}

namespace SymmKernel

/-- The value of a symmetric kernel `K` on an unordered edge `e : Sym2 V` at a vertex assignment
`x : V → Ω`, defined orientation-independently via `Sym2.lift`. -/
def edgeFactor (K : SymmKernel Ω μ) (x : V → Ω) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun a b ↦ K (x a) (x b), fun a b ↦ K.symm (x a) (x b)⟩ e

/-- Definitional formula for `SymmKernel.edgeFactor`. -/
theorem edgeFactor_def (K : SymmKernel Ω μ) (x : V → Ω) (e : Sym2 V) :
    K.edgeFactor x e =
      Sym2.lift ⟨fun a b ↦ K (x a) (x b), fun a b ↦ K.symm (x a) (x b)⟩ e := by rfl

@[simp]
theorem edgeFactor_mk (K : SymmKernel Ω μ) (x : V → Ω) (a b : V) :
    K.edgeFactor x s(a, b) = K (x a) (x b) := by rfl

@[simp]
theorem edgeFactor_toSymmKernel [IsProbabilityMeasure μ] (W : Graphon Ω μ) (x : V → Ω)
    (e : Sym2 V) :
    W.toSymmKernel.edgeFactor x e = DenseGraphLimits.edgeFactor W x e := by
  induction e using Sym2.ind with | _ a b => simp

@[simp]
theorem edgeFactor_neg (K : SymmKernel Ω μ) (x : V → Ω) (e : Sym2 V) :
    (-K).edgeFactor x e = -K.edgeFactor x e := by
  induction e using Sym2.ind with | _ a b => simp

@[simp]
theorem edgeFactor_smul (c : ℝ) (K : SymmKernel Ω μ) (x : V → Ω) (e : Sym2 V) :
    (c • K).edgeFactor x e = c * K.edgeFactor x e := by
  induction e using Sym2.ind with | _ a b => simp

@[simp]
theorem edgeFactor_add (K L : SymmKernel Ω μ) (x : V → Ω) (e : Sym2 V) :
    (K + L).edgeFactor x e = K.edgeFactor x e + L.edgeFactor x e := by
  induction e using Sym2.ind with | _ a b => simp

@[simp]
theorem edgeFactor_map {V' : Type*} (K : SymmKernel Ω μ) (f : V → V') (x : V' → Ω) (e : Sym2 V) :
    K.edgeFactor x (Sym2.map f e) = K.edgeFactor (x ∘ f) e := by
  induction e using Sym2.ind with | _ a b => simp

/-- The edge factor of `K` on `e` depends only on the vertex assignment at endpoints of `e`. -/
theorem edgeFactor_congr (K : SymmKernel Ω μ) {x y : V → Ω} {e : Sym2 V}
    (h : ∀ v ∈ e, x v = y v) : K.edgeFactor x e = K.edgeFactor y e := by
  induction e using Sym2.ind with
  | _ a b => rw [edgeFactor_mk, edgeFactor_mk, h a (by simp), h b (by simp)]

/-- Each symmetric-kernel edge factor depends measurably on the vertex assignment. -/
theorem measurable_edgeFactor (K : SymmKernel Ω μ) (e : Sym2 V) :
    Measurable fun x : V → Ω ↦ K.edgeFactor x e := by
  induction e using Sym2.ind with
  | _ a b =>
    have h : Measurable fun x : V → Ω ↦ (x a, x b) :=
      (measurable_pi_apply a).prodMk (measurable_pi_apply b)
    exact K.measurable.comp h

/-- If `K` is bounded in absolute value by `C`, then so is every edge factor `K.edgeFactor x e`. -/
theorem abs_edgeFactor_le {K : SymmKernel Ω μ} {C : ℝ} (hC : ∀ u v, |K u v| ≤ C)
    (x : V → Ω) (e : Sym2 V) : |K.edgeFactor x e| ≤ C := by
  induction e using Sym2.ind with | _ a b => exact hC (x a) (x b)

/-- A finite product of symmetric-kernel edge factors depends measurably on the vertex
assignment. -/
theorem measurable_prod_edgeFactor (E : Finset (Sym2 V)) (K : Sym2 V → SymmKernel Ω μ) :
    Measurable fun x : V → Ω ↦ ∏ e ∈ E, (K e).edgeFactor x e :=
  Finset.measurable_prod _ fun e _ ↦ (K e).measurable_edgeFactor e

/-- A finite product of symmetric-kernel edge factors is integrable against the product measure on
a finite vertex set whenever `μ` is a probability measure. -/
theorem integrable_prod_edgeFactor [Fintype V] [IsProbabilityMeasure μ] (E : Finset (Sym2 V))
    (K : Sym2 V → SymmKernel Ω μ) :
    Integrable (fun x : V → Ω ↦ ∏ e ∈ E, (K e).edgeFactor x e) (Measure.pi fun _ : V ↦ μ) := by
  have hbdd : ∀ e ∈ E, ∃ C : ℝ, 0 ≤ C ∧ ∀ u v, |(K e) u v| ≤ C := fun e _ ↦ by
    obtain ⟨C, hC⟩ := (K e).exists_bound
    exact ⟨max C 0, le_max_right _ _, fun u v ↦ (hC u v).trans (le_max_left _ _)⟩
  choose C hC0 hC using hbdd
  refine (integrable_const (∏ e ∈ E.attach, C e.val e.property)).mono'
    (measurable_prod_edgeFactor E K).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_attach (s := E)]
  exact Finset.prod_le_prod₀ (fun e _ ↦ abs_nonneg _)
    (fun e _ ↦ abs_edgeFactor_le (hC e.val e.property) x e.val)

end SymmKernel

end KernelEdgeFactor

section KernelHomDensity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂]

private theorem prod_kernelEdgeFactor_sum {F₁ : SimpleGraph V₁} [DecidableRel F₁.Adj]
    {F₂ : SimpleGraph V₂} [DecidableRel F₂.Adj] (K : SymmKernel Ω μ) (z : V₁ ⊕ V₂ → Ω) :
    (∏ d ∈ (F₁ ⊕g F₂).edgeFinset, K.edgeFactor z d) =
      (∏ c ∈ F₁.edgeFinset, K.edgeFactor (z ∘ Sum.inl) c) *
        ∏ c ∈ F₂.edgeFinset, K.edgeFactor (z ∘ Sum.inr) c := by
  have key : ∀ s : F₁.edgeSet ⊕ F₂.edgeSet,
      Sum.elim (fun c : F₁.edgeSet ↦ K.edgeFactor (z ∘ Sum.inl) (c : Sym2 V₁))
        (fun c : F₂.edgeSet ↦ K.edgeFactor (z ∘ Sum.inr) (c : Sym2 V₂)) s =
        K.edgeFactor z ((SimpleGraph.edgeSetSumEquiv.symm s : (F₁ ⊕g F₂).edgeSet) :
          Sym2 (V₁ ⊕ V₂)) := by
    rintro (c | c)
    · rw [SimpleGraph.coe_edgeSetSumEquiv_symm_inl, SymmKernel.edgeFactor_map]; rfl
    · rw [SimpleGraph.coe_edgeSetSumEquiv_symm_inr, SymmKernel.edgeFactor_map]; rfl
  calc ∏ d ∈ (F₁ ⊕g F₂).edgeFinset, K.edgeFactor z d
      = ∏ d : (F₁ ⊕g F₂).edgeSet, K.edgeFactor z (d : Sym2 (V₁ ⊕ V₂)) :=
        Finset.prod_subtype _ (fun _ ↦ SimpleGraph.mem_edgeFinset) _
    _ = ∏ s : F₁.edgeSet ⊕ F₂.edgeSet,
          Sum.elim (fun c : F₁.edgeSet ↦ K.edgeFactor (z ∘ Sum.inl) (c : Sym2 V₁))
            (fun c : F₂.edgeSet ↦ K.edgeFactor (z ∘ Sum.inr) (c : Sym2 V₂)) s :=
        (Fintype.prod_equiv SimpleGraph.edgeSetSumEquiv.symm _ _ key).symm
    _ = (∏ c : F₁.edgeSet, K.edgeFactor (z ∘ Sum.inl) (c : Sym2 V₁)) *
          ∏ c : F₂.edgeSet, K.edgeFactor (z ∘ Sum.inr) (c : Sym2 V₂) :=
        Fintype.prod_sum_type ..
    _ = _ := by
        congr 1 <;> exact (Finset.prod_subtype _ (fun _ ↦ SimpleGraph.mem_edgeFinset) _).symm

private theorem prod_kernelEdgeFactor_cycleGraph_four (K : SymmKernel Ω μ)
    (p : (Ω × Ω) × (Ω × Ω)) :
    ∏ e ∈ (SimpleGraph.cycleGraph 4).edgeFinset, K.edgeFactor ![p.1.1, p.2.1, p.1.2, p.2.2] e =
      K p.1.1 p.2.1 * K p.2.1 p.1.2 * K p.1.2 p.2.2 * K p.2.2 p.1.1 := by
  have hedge : (SimpleGraph.cycleGraph 4).edgeFinset = {s(0, 1), s(0, 3), s(1, 2), s(2, 3)} := by
    decide
  rw [hedge, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [SymmKernel.edgeFactor_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [K.symm p.1.1 p.2.2]
  ring

/-- The **homomorphism density** `t(F, K)` of a finite simple graph `F` in a symmetric kernel `K`
on `(Ω, μ)`, defined without a `[DecidableRel F.Adj]` typeclass in the signature. -/
def kernelHomDensity (F : SimpleGraph V) (K : SymmKernel Ω μ) : ℝ := by
  classical
  exact ∫ x : V → Ω, ∏ e ∈ F.edgeFinset, K.edgeFactor x e ∂(Measure.pi fun _ : V ↦ μ)

/-- Explicit defining integral for `kernelHomDensity` under any `[DecidableRel F.Adj]` instance. -/
theorem kernelHomDensity_def (F : SimpleGraph V) [DecidableRel F.Adj] (K : SymmKernel Ω μ) :
    kernelHomDensity F K =
      ∫ x : V → Ω, ∏ e ∈ F.edgeFinset, K.edgeFactor x e ∂(Measure.pi fun _ : V ↦ μ) := by
  dsimp only [kernelHomDensity]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext e
  simp

/-- Negating the kernel multiplies `kernelHomDensity F K` by `(-1) ^ e(F)`. -/
theorem kernelHomDensity_neg (F : SimpleGraph V) [DecidableRel F.Adj] (K : SymmKernel Ω μ) :
    kernelHomDensity F (-K) = (-1 : ℝ) ^ F.edgeFinset.card * kernelHomDensity F K := by
  rw [kernelHomDensity_def, kernelHomDensity_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [SymmKernel.edgeFactor_neg, Finset.prod_neg]

/-- Scaling the kernel by `c` scales `kernelHomDensity F K` by `c ^ e(F)`. -/
theorem kernelHomDensity_smul (F : SimpleGraph V) [DecidableRel F.Adj] (c : ℝ)
    (K : SymmKernel Ω μ) :
    kernelHomDensity F (c • K) = c ^ F.edgeFinset.card * kernelHomDensity F K := by
  rw [kernelHomDensity_def, kernelHomDensity_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [SymmKernel.edgeFactor_smul, Finset.prod_mul_distrib, Finset.prod_const]

variable [IsProbabilityMeasure μ]

/-- For a graphon `W`, `kernelHomDensity F W.toSymmKernel` agrees with `homDensity F W`. -/
@[simp]
theorem kernelHomDensity_toSymmKernel (F : SimpleGraph V) [DecidableRel F.Adj]
    (W : Graphon Ω μ) :
    kernelHomDensity F W.toSymmKernel = homDensity F W := by
  rw [kernelHomDensity_def, homDensity_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦
    Finset.prod_congr rfl fun e _ ↦ SymmKernel.edgeFactor_toSymmKernel W x e)

/-- The edgeless graph has kernel homomorphism density `1` in every symmetric kernel. -/
@[simp]
theorem kernelHomDensity_bot (K : SymmKernel Ω μ) :
    kernelHomDensity (⊥ : SimpleGraph V) K = 1 := by
  rw [kernelHomDensity_def]
  refine (integral_congr_ae (ae_of_all _ fun _ ↦
    Finset.prod_eq_one fun _ he ↦ by simp at he)).trans ?_
  simp

/-- **Isomorphism invariance of `kernelHomDensity`.** -/
theorem kernelHomDensity_eq_of_iso {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    (φ : F₁ ≃g F₂) (K : SymmKernel Ω μ) :
    kernelHomDensity F₂ K = kernelHomDensity F₁ K := by
  classical
  have hmp : MeasurePreserving (MeasurableEquiv.arrowCongr' φ.toEquiv (MeasurableEquiv.refl Ω))
      (Measure.pi fun _ : V₁ ↦ μ) (Measure.pi fun _ : V₂ ↦ μ) :=
    measurePreserving_arrowCongr' (fun _ ↦ μ) (fun _ ↦ μ) φ.toEquiv (MeasurableEquiv.refl Ω)
      fun _ ↦ MeasurePreserving.id μ
  rw [kernelHomDensity_def, kernelHomDensity_def,
    ← hmp.integral_comp' fun y : V₂ → Ω ↦ ∏ d ∈ F₂.edgeFinset, K.edgeFactor y d]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have harrow :
      (MeasurableEquiv.arrowCongr' φ.toEquiv (MeasurableEquiv.refl Ω)) x = x ∘ ⇑φ.toEquiv.symm :=
    funext fun v ↦ Equiv.arrowCongr'_apply φ.toEquiv (Equiv.refl Ω) x v
  simp only [harrow]
  have hedge :
      (∏ d ∈ F₂.edgeFinset, K.edgeFactor (x ∘ ⇑φ.toEquiv.symm) d) =
        ∏ c ∈ F₁.edgeFinset, K.edgeFactor (x ∘ ⇑φ.toEquiv.symm) (Sym2.map φ c) := by
    rw [Finset.prod_subtype F₂.edgeFinset (fun _ ↦ SimpleGraph.mem_edgeFinset),
      Finset.prod_subtype F₁.edgeFinset (fun _ ↦ SimpleGraph.mem_edgeFinset)]
    exact (Fintype.prod_equiv φ.mapEdgeSet _ _ fun _ ↦ rfl).symm
  rw [hedge]
  have hcomp : (x ∘ ⇑φ.toEquiv.symm) ∘ ⇑φ = x :=
    funext fun v ↦ congrArg x (φ.toEquiv.symm_apply_apply v)
  exact Finset.prod_congr rfl fun c _ ↦ by rw [SymmKernel.edgeFactor_map, hcomp]

/-- Mapping a finite simple graph along an embedding preserves its kernel homomorphism density. -/
@[simp]
theorem kernelHomDensity_map_embedding (K : SymmKernel Ω μ) (F : SimpleGraph V₁) (f : V₁ ↪ V₂) :
    kernelHomDensity (F.map f) K = kernelHomDensity F K := by
  classical
  have hmp : MeasurePreserving (fun x : V₂ → Ω ↦ fun i ↦ x (f i))
      (Measure.pi fun _ : V₂ ↦ μ) (Measure.pi fun _ : V₁ ↦ μ) :=
    measurePreserving_pi_comp_embedding (fun _ : V₂ ↦ μ) f
  rw [kernelHomDensity_def, kernelHomDensity_def, SimpleGraph.edgeFinset_map]
  simp_rw [Finset.prod_map]
  calc
    (∫ x : V₂ → Ω, ∏ e ∈ F.edgeFinset, K.edgeFactor x (Sym2.map f e)
        ∂Measure.pi fun _ : V₂ ↦ μ)
        = ∫ x : V₂ → Ω, (fun y : V₁ → Ω ↦ ∏ e ∈ F.edgeFinset, K.edgeFactor y e)
            (fun i ↦ x (f i)) ∂Measure.pi fun _ : V₂ ↦ μ :=
          integral_congr_ae (ae_of_all _ fun x ↦
            Finset.prod_congr rfl fun e _ ↦ SymmKernel.edgeFactor_map K f x e)
    _ = ∫ y : V₁ → Ω, ∏ e ∈ F.edgeFinset, K.edgeFactor y e ∂Measure.pi fun _ : V₁ ↦ μ := by
          rw [← hmp.map_eq, integral_map hmp.aemeasurable]
          rw [hmp.map_eq]
          exact (SymmKernel.measurable_prod_edgeFactor F.edgeFinset fun _ ↦ K).aestronglyMeasurable

/-- **Multiplicativity of `kernelHomDensity` over disjoint unions.** -/
@[simp]
theorem kernelHomDensity_sum (F₁ : SimpleGraph V₁) (F₂ : SimpleGraph V₂) (K : SymmKernel Ω μ) :
    kernelHomDensity (F₁ ⊕g F₂) K = kernelHomDensity F₁ K * kernelHomDensity F₂ K := by
  classical
  have hmp : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : V₁ ⊕ V₂ ↦ Ω).symm
      ((Measure.pi fun _ : V₁ ↦ μ).prod (Measure.pi fun _ : V₂ ↦ μ))
      (Measure.pi fun _ : V₁ ⊕ V₂ ↦ μ) :=
    measurePreserving_sumPiEquivProdPi_symm fun _ : V₁ ⊕ V₂ ↦ μ
  have hsplit : ∀ p : (V₁ → Ω) × (V₂ → Ω),
      (∏ d ∈ (F₁ ⊕g F₂).edgeFinset,
        K.edgeFactor ((MeasurableEquiv.sumPiEquivProdPi fun _ : V₁ ⊕ V₂ ↦ Ω).symm p) d) =
        (∏ c ∈ F₁.edgeFinset, K.edgeFactor p.1 c) *
          ∏ c ∈ F₂.edgeFinset, K.edgeFactor p.2 c := by
    intro p
    have hleft :
        ((MeasurableEquiv.sumPiEquivProdPi fun _ : V₁ ⊕ V₂ ↦ Ω).symm p) ∘ Sum.inl = p.1 :=
      funext fun v ↦ by
        rw [Function.comp_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
          Equiv.sumPiEquivProdPi_symm_apply]
    have hright :
        ((MeasurableEquiv.sumPiEquivProdPi fun _ : V₁ ⊕ V₂ ↦ Ω).symm p) ∘ Sum.inr = p.2 :=
      funext fun v ↦ by
        rw [Function.comp_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
          Equiv.sumPiEquivProdPi_symm_apply]
    rw [prod_kernelEdgeFactor_sum, hleft, hright]
  rw [kernelHomDensity_def, ← hmp.integral_comp' fun z : (V₁ ⊕ V₂) → Ω ↦
      ∏ d ∈ (F₁ ⊕g F₂).edgeFinset, K.edgeFactor z d]
  simp_rw [hsplit]
  rw [integral_prod_mul (fun y : V₁ → Ω ↦ ∏ c ∈ F₁.edgeFinset, K.edgeFactor y c)
    (fun y : V₂ → Ω ↦ ∏ c ∈ F₂.edgeFinset, K.edgeFactor y c),
    kernelHomDensity_def, kernelHomDensity_def]

/-- Two-vertex coordinate transport for `kernelHomDensity`. -/
theorem kernelHomDensity_fin_two (F : SimpleGraph (Fin 2)) [DecidableRel F.Adj]
    (K : SymmKernel Ω μ) :
    kernelHomDensity F K =
      ∫ p : Ω × Ω, ∏ e ∈ F.edgeFinset, K.edgeFactor ![p.1, p.2] e ∂(μ.prod μ) := by
  rw [kernelHomDensity_def]
  simpa only [MeasurableEquiv.finTwoArrow_symm_apply, Matrix.empty_eq finZeroElim,
    Matrix.Fin.cons_vecEmpty, Matrix.Fin.cons_vecCons] using
    ((measurePreserving_finTwoArrow μ).symm.integral_comp'
      (fun x : Fin 2 → Ω ↦ ∏ e ∈ F.edgeFinset, K.edgeFactor x e)).symm

/-- Three-vertex coordinate transport for `kernelHomDensity`. -/
theorem kernelHomDensity_fin_three (F : SimpleGraph (Fin 3)) [DecidableRel F.Adj]
    (K : SymmKernel Ω μ) :
    kernelHomDensity F K =
      ∫ p : Ω × Ω × Ω, ∏ e ∈ F.edgeFinset, K.edgeFactor ![p.1, p.2.1, p.2.2] e
        ∂(μ.prod (μ.prod μ)) := by
  rw [kernelHomDensity_def]
  simpa only [finThreeArrow_symm_apply] using
    ((measurePreserving_finThreeArrow (fun _ ↦ μ)).symm.integral_comp'
      (fun x : Fin 3 → Ω ↦ ∏ e ∈ F.edgeFinset, K.edgeFactor x e)).symm

/-- Paired four-vertex coordinate transport for `kernelHomDensity`. -/
theorem kernelHomDensity_fin_four (F : SimpleGraph (Fin 4)) [DecidableRel F.Adj]
    (K : SymmKernel Ω μ) :
    kernelHomDensity F K =
      ∫ p : (Ω × Ω) × (Ω × Ω), ∏ e ∈ F.edgeFinset, K.edgeFactor ![p.1.1, p.2.1, p.1.2, p.2.2] e
        ∂((μ.prod μ).prod (μ.prod μ)) := by
  rw [kernelHomDensity_def]
  simpa only [finFourArrowPairPair_symm_apply] using
    ((measurePreserving_finFourArrowPairPair (fun _ ↦ μ)).symm.integral_comp'
      (fun x : Fin 4 → Ω ↦ ∏ e ∈ F.edgeFinset, K.edgeFactor x e)).symm

/-- Edge density `t(K₂, K)` of a symmetric kernel `K`. -/
theorem kernelHomDensity_top_fin_two (K : SymmKernel Ω μ) :
    kernelHomDensity (⊤ : SimpleGraph (Fin 2)) K = ∫ p : Ω × Ω, K p.1 p.2 ∂(μ.prod μ) := by
  rw [kernelHomDensity_fin_two]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  have hedge : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} := by decide
  rw [hedge, Finset.prod_singleton, SymmKernel.edgeFactor_mk]
  simp

/-- Triangle density `t(K₃, K)` of a symmetric kernel `K`. -/
theorem kernelHomDensity_top_fin_three (K : SymmKernel Ω μ) :
    kernelHomDensity (⊤ : SimpleGraph (Fin 3)) K =
      ∫ p : Ω × Ω × Ω, K p.1 p.2.1 * K p.1 p.2.2 * K p.2.1 p.2.2 ∂(μ.prod (μ.prod μ)) := by
  rw [kernelHomDensity_fin_three]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  have hedge : (⊤ : SimpleGraph (Fin 3)).edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by decide
  rw [hedge, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [SymmKernel.edgeFactor_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- Four-cycle density `t(C₄, K)` of a symmetric kernel `K`. -/
theorem kernelHomDensity_cycleGraph_four (K : SymmKernel Ω μ) :
    kernelHomDensity (SimpleGraph.cycleGraph 4) K =
      ∫ p : (Ω × Ω) × (Ω × Ω),
        K p.1.1 p.2.1 * K p.2.1 p.1.2 * K p.1.2 p.2.2 * K p.2.2 p.1.1
          ∂((μ.prod μ).prod (μ.prod μ)) := by
  rw [kernelHomDensity_fin_four]
  exact integral_congr_ae (ae_of_all _ fun p ↦ prod_kernelEdgeFactor_cycleGraph_four K p)

end KernelHomDensity

/-! ### 3. Signed kernel `U = 2W - 1` and the universal even-subgraph expansion -/

section SignedKernel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Graphon

/-- The **signed kernel** `U = 2 W - 1` associated to a graphon `W`, taking values in `[-1, 1]`. -/
def signedKernel (W : Graphon Ω μ) : SymmKernel Ω μ where
  toFun x y := 2 * W x y - 1
  symm' x y := by rw [W.symm]
  meas' := (W.measurable.const_mul 2).sub measurable_const
  bdd' := ⟨1, fun x y ↦ abs_le.2 ⟨by linarith [W.nonneg x y], by linarith [W.le_one x y]⟩⟩

/-- Underlying-function characterization of `Graphon.signedKernel`. -/
theorem signedKernel_def (W : Graphon Ω μ) : ⇑W.signedKernel = fun x y ↦ 2 * W x y - 1 := by rfl

@[simp, grind =]
theorem signedKernel_apply (W : Graphon Ω μ) (x y : Ω) :
    W.signedKernel x y = 2 * W x y - 1 := by rfl

/-- The signed kernel of a graphon takes values in `[-1, 1]`. -/
theorem abs_signedKernel_le_one (W : Graphon Ω μ) (x y : Ω) : |W.signedKernel x y| ≤ 1 := by
  rw [signedKernel_apply]
  exact abs_le.2 ⟨by linarith [W.nonneg x y], by linarith [W.le_one x y]⟩

/-- Complementation negates the signed kernel: `W.compl.signedKernel = -W.signedKernel`. -/
@[simp]
theorem signedKernel_compl (W : Graphon Ω μ) : W.compl.signedKernel = -W.signedKernel := by
  ext x y
  simp only [signedKernel_apply, compl_apply, SymmKernel.coe_neg, Pi.neg_apply]
  ring

/-- The constant half-density graphon has zero signed kernel. -/
theorem signedKernel_const_half :
    (Graphon.const μ ⟨1 / 2, by norm_num, by norm_num⟩).signedKernel = 0 := by
  ext x y
  simp only [signedKernel_apply, const_apply, SymmKernel.coe_zero, Pi.zero_apply]
  norm_num

end Graphon

variable {V : Type*}

/-- Expressing the graphon edge factor in terms of its signed kernel:
`edgeFactor W x e = (1 + W.signedKernel.edgeFactor x e) / 2`. -/
theorem edgeFactor_eq_one_add_signedKernel_div_two (W : Graphon Ω μ) (x : V → Ω) (e : Sym2 V) :
    edgeFactor W x e = (1 + W.signedKernel.edgeFactor x e) / 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [edgeFactor_mk, SymmKernel.edgeFactor_mk, Graphon.signedKernel_apply]
    ring

/-- Expressing the complement edge factor in terms of the signed kernel:
`edgeFactor W.compl x e = (1 - W.signedKernel.edgeFactor x e) / 2`. -/
theorem edgeFactor_compl_eq_one_sub_signedKernel_div_two (W : Graphon Ω μ) (x : V → Ω)
    (e : Sym2 V) :
    edgeFactor W.compl x e = (1 - W.signedKernel.edgeFactor x e) / 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [edgeFactor_mk, Graphon.compl_apply, SymmKernel.edgeFactor_mk,
      Graphon.signedKernel_apply]
    ring

private theorem prod_one_add_add_prod_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (1 + f i)) + (∏ i ∈ s, (1 - f i)) =
      2 * (1 + ∑ t ∈ s.powerset.filter (fun t ↦ 0 < t.card ∧ Even t.card), ∏ i ∈ t, f i) := by
  classical
  have h1 : ∏ i ∈ s, (1 + f i) = ∑ t ∈ s.powerset, ∏ i ∈ t, f i := by
    have hadd : ∀ i, 1 + f i = f i + 1 := fun i ↦ add_comm _ _
    simp_rw [hadd, Finset.prod_add, Finset.prod_const_one, mul_one]
  have h2 : ∏ i ∈ s, (1 - f i) = ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * ∏ i ∈ t, f i := by
    have hsub : ∀ i, 1 - f i = -f i + 1 := fun i ↦ by ring
    simp_rw [hsub, Finset.prod_add, Finset.prod_const_one, mul_one, Finset.prod_neg]
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hsplit :
      (∑ t ∈ s.powerset, ((∏ i ∈ t, f i) + (-1 : ℝ) ^ t.card * ∏ i ∈ t, f i)) =
        ∑ t ∈ s.powerset.filter (fun t ↦ Even t.card), 2 * ∏ i ∈ t, f i := by
    rw [← Finset.sum_filter_add_sum_filter_not s.powerset (fun t ↦ Even t.card)]
    have hodd :
        ∑ t ∈ s.powerset.filter (fun t ↦ ¬ Even t.card),
          ((∏ i ∈ t, f i) + (-1 : ℝ) ^ t.card * ∏ i ∈ t, f i) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hne : Odd t.card := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp ht).2
      rw [hne.neg_one_pow]
      ring
    rw [hodd, add_zero]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [(Finset.mem_filter.mp ht).2.neg_one_pow]
    ring
  rw [hsplit, ← Finset.mul_sum]
  congr 1
  have hmem : (∅ : Finset ι) ∈ s.powerset.filter (fun t ↦ Even t.card) := by simp
  rw [← Finset.add_sum_erase _ _ hmem, Finset.prod_empty]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset, Finset.card_pos,
    ← Finset.ne_empty_iff_nonempty]
  tauto

/-- **Universal even-subgraph expansion (cleared-denominator form):** for every finite simple graph
`H` and graphon `W`,
`2 ^ e(H) * (t(H, W) + t(H, W.compl)) = 2 * (1 + ∑ F ∈ H.evenPosSubgraphs, t(F, 2W - 1))`. -/
theorem two_pow_mul_homDensity_add_compl [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Graphon Ω μ) :
    (2 : ℝ) ^ H.edgeFinset.card * (homDensity H W + homDensity H W.compl) =
      2 * (1 + ∑ F ∈ H.evenPosSubgraphs, kernelHomDensity F W.signedKernel) := by
  classical
  have hpoint : ∀ x : V → Ω,
      (2 : ℝ) ^ H.edgeFinset.card *
          ((∏ e ∈ H.edgeFinset, edgeFactor W x e) + ∏ e ∈ H.edgeFinset, edgeFactor W.compl x e) =
        2 * (1 + ∑ E ∈ H.edgeFinset.powerset.filter (fun E ↦ 0 < E.card ∧ Even E.card),
          ∏ e ∈ E, W.signedKernel.edgeFactor x e) := by
    intro x
    have hw : (2 : ℝ) ^ H.edgeFinset.card * ∏ e ∈ H.edgeFinset, edgeFactor W x e =
        ∏ e ∈ H.edgeFinset, (1 + W.signedKernel.edgeFactor x e) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [edgeFactor_eq_one_add_signedKernel_div_two]
      ring
    have hwc : (2 : ℝ) ^ H.edgeFinset.card * ∏ e ∈ H.edgeFinset, edgeFactor W.compl x e =
        ∏ e ∈ H.edgeFinset, (1 - W.signedKernel.edgeFactor x e) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [edgeFactor_compl_eq_one_sub_signedKernel_div_two]
      ring
    rw [mul_add, hw, hwc, prod_one_add_add_prod_one_sub]
  rw [homDensity_def, homDensity_def, ← integral_add (integrable_homDensity_integrand H W)
    (integrable_homDensity_integrand H W.compl), ← integral_const_mul]
  rw [integral_congr_ae (ae_of_all _ hpoint), integral_const_mul]
  congr 1
  have hint : Integrable
      (fun x : V → Ω ↦ ∑ E ∈ H.edgeFinset.powerset.filter (fun E ↦ 0 < E.card ∧ Even E.card),
        ∏ e ∈ E, W.signedKernel.edgeFactor x e) (Measure.pi fun _ : V ↦ μ) :=
    integrable_finsetSum _ fun E _ ↦
      SymmKernel.integrable_prod_edgeFactor E fun _ ↦ W.signedKernel
  rw [integral_add (integrable_const 1) hint]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  congr 1
  rw [integral_finsetSum _ fun E _ ↦
      SymmKernel.integrable_prod_edgeFactor E fun _ ↦ W.signedKernel,
    SimpleGraph.sum_evenPosSubgraphs_eq_sum_powerset]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  have hsub : E ⊆ H.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
  rw [kernelHomDensity_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext e
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
    Finset.mem_coe]
  exact ⟨fun he ↦ ⟨he, SimpleGraph.not_isDiag_of_mem_edgeSet H (SimpleGraph.mem_edgeFinset.mp
    (hsub he))⟩, fun h ↦ h.1⟩

/-- **Universal even-subgraph expansion:** for every finite simple graph `H` and graphon `W`,
`t(H, W) + t(H, W.compl) = 2 ^ (1 - e(H)) * (1 + ∑ F ∈ H.evenPosSubgraphs, t(F, 2W - 1))`. -/
theorem homDensity_add_compl_eq_sum_evenPosSubgraphs [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (W : Graphon Ω μ) :
    homDensity H W + homDensity H W.compl =
      (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) *
        (1 + ∑ F ∈ H.evenPosSubgraphs, kernelHomDensity F W.signedKernel) := by
  have h2ne : (2 : ℝ) ^ H.edgeFinset.card ≠ 0 := by positivity
  have hz : (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) = 2 / (2 : ℝ) ^ H.edgeFinset.card := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
  rw [hz, div_mul_eq_mul_div, eq_div_iff h2ne, mul_comm, two_pow_mul_homDensity_add_compl]

end SignedKernel

/-! ### 4. Kernel degrees, Hilbert–Schmidt integral operator, and path kernels -/

section KernelOperatorsBase

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace SymmKernel

/-- The **degree profile** `d_K(x) = ∫ y, K x y ∂μ` of a symmetric kernel `K` on `(Ω, μ)`. -/
def degree (K : SymmKernel Ω μ) (x : Ω) : ℝ := ∫ y, K x y ∂μ

/-- Defining integral of `SymmKernel.degree`. -/
theorem degree_def (K : SymmKernel Ω μ) (x : Ω) : K.degree x = ∫ y, K x y ∂μ := by rfl

/-- The **mean degree** `∫ x, K.degree x ∂μ` of a symmetric kernel `K` on `(Ω, μ)`. -/
def meanDegree (K : SymmKernel Ω μ) : ℝ := ∫ x, K.degree x ∂μ

/-- Defining integral of `SymmKernel.meanDegree`. -/
theorem meanDegree_def (K : SymmKernel Ω μ) : K.meanDegree = ∫ x, K.degree x ∂μ := by rfl

/-- The **Hilbert–Schmidt integral operator** `(T_K h)(x) = ∫ y, K x y * h y ∂μ` associated to a
symmetric kernel `K`. -/
def integralOp (K : SymmKernel Ω μ) (h : Ω → ℝ) (x : Ω) : ℝ := ∫ y, K x y * h y ∂μ

/-- Defining integral of `SymmKernel.integralOp`. -/
theorem integralOp_def (K : SymmKernel Ω μ) (h : Ω → ℝ) (x : Ω) :
    K.integralOp h x = ∫ y, K x y * h y ∂μ := by rfl

end SymmKernel

end KernelOperatorsBase

section KernelOperators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace SymmKernel

@[simp]
theorem degree_toSymmKernel (W : Graphon Ω μ) (x : Ω) : W.toSymmKernel.degree x = W.degree x := by
  rw [degree_def, Graphon.degree_def]
  rfl

/-- Every one-variable slice `y ↦ K x y` of a symmetric kernel is integrable on `(Ω, μ)`. -/
theorem integrable_slice (K : SymmKernel Ω μ) (x : Ω) : Integrable (fun y ↦ K x y) μ := by
  obtain ⟨C, hC⟩ := K.exists_bound
  exact (integrable_const (max C 0)).mono'
    (K.measurable.comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le ((hC x y).trans (le_max_left _ _)))

/-- The degree profile of a symmetric kernel is measurable on `Ω`. -/
theorem measurable_degree (K : SymmKernel Ω μ) : Measurable K.degree :=
  K.measurable.stronglyMeasurable.integral_prod_right'.measurable

/-- If `|K x y| ≤ C` everywhere, then `|K.degree x| ≤ C` at every point `x`. -/
theorem abs_degree_le {K : SymmKernel Ω μ} {C : ℝ} (hC : ∀ u v, |K u v| ≤ C) (x : Ω) :
    |K.degree x| ≤ C := by
  rw [degree_def]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono (K.integrable_slice x).abs (integrable_const C) fun y ↦ hC x y).trans_eq
      (by simp))

/-- If `|K x y| ≤ 1` everywhere, then `|K.degree x| ≤ 1` at every point `x`. -/
theorem abs_degree_le_one {K : SymmKernel Ω μ} (hK : ∀ u v, |K u v| ≤ 1) (x : Ω) :
    |K.degree x| ≤ 1 :=
  K.abs_degree_le hK x

/-- The degree profile of a symmetric kernel is integrable on `(Ω, μ)`. -/
theorem integrable_degree (K : SymmKernel Ω μ) : Integrable K.degree μ :=
  K.integrable_uncurry.integral_prod_left

/-- Every natural-number power of `K.degree` is integrable on `(Ω, μ)`. -/
theorem integrable_degree_pow (K : SymmKernel Ω μ) (k : ℕ) :
    Integrable (fun x ↦ K.degree x ^ k) μ := by
  obtain ⟨C, hC⟩ := K.exists_bound
  have hC' : ∀ u v, |K u v| ≤ max C 0 := fun u v ↦ (hC u v).trans (le_max_left _ _)
  refine (integrable_const (max C 0 ^ k)).mono'
    (K.measurable_degree.pow_const k).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (K.abs_degree_le hC' x) k

/-- The squared degree profile `x ↦ K.degree x ^ 2` is integrable on `(Ω, μ)`. -/
theorem integrable_degree_sq (K : SymmKernel Ω μ) : Integrable (fun x ↦ K.degree x ^ 2) μ :=
  K.integrable_degree_pow 2

/-- The degree profile of a bounded symmetric kernel belongs to `L²(μ)`. -/
theorem memLp_degree (K : SymmKernel Ω μ) : MemLp K.degree 2 μ := by
  obtain ⟨C, hC⟩ := K.exists_bound
  exact MemLp.of_bound K.measurable_degree.aestronglyMeasurable (max C 0)
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le
      (K.abs_degree_le (fun u v ↦ (hC u v).trans (le_max_left _ _)) x))

/-- The mean degree of `K` equals its `K₂` homomorphism density `kernelHomDensity ⊤ K`. -/
theorem meanDegree_eq_kernelHomDensity_top_fin_two (K : SymmKernel Ω μ) :
    K.meanDegree = kernelHomDensity (⊤ : SimpleGraph (Fin 2)) K := by
  rw [kernelHomDensity_top_fin_two, integral_prod _ K.integrable_uncurry, meanDegree_def]
  rfl

/-- If `|K x y| ≤ C` everywhere, then `|K.meanDegree| ≤ C`. -/
theorem abs_meanDegree_le {K : SymmKernel Ω μ} {C : ℝ} (hC : ∀ u v, |K u v| ≤ C) :
    |K.meanDegree| ≤ C := by
  rw [meanDegree_def]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono K.integrable_degree.abs (integrable_const C)
      fun x ↦ K.abs_degree_le hC x).trans_eq (by simp))

/-- If `|K x y| ≤ 1` everywhere, then `|K.meanDegree| ≤ 1`. -/
theorem abs_meanDegree_le_one {K : SymmKernel Ω μ} (hK : ∀ u v, |K u v| ≤ 1) :
    |K.meanDegree| ≤ 1 :=
  K.abs_meanDegree_le hK

/-- If `h` is measurable, then `K.integralOp h` is measurable on `Ω`. -/
theorem measurable_integralOp (K : SymmKernel Ω μ) {h : Ω → ℝ} (hh : Measurable h) :
    Measurable (K.integralOp h) :=
  (K.measurable.mul (hh.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

private theorem integrable_kernel_mul_snd (K : SymmKernel Ω μ) {h : Ω → ℝ}
    (hh : Integrable h μ) :
    Integrable (fun p : Ω × Ω ↦ K p.1 p.2 * h p.2) (μ.prod μ) := by
  obtain ⟨C, hC⟩ := K.exists_bound
  have h2 : Integrable (fun p : Ω × Ω ↦ h p.2) (μ.prod μ) :=
    ((integrable_const (1 : ℝ)).mul_prod hh).congr (ae_of_all _ fun p ↦ one_mul _)
  exact h2.bdd_mul (c := max C 0) K.measurable.aestronglyMeasurable
    (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le ((hC p.1 p.2).trans (le_max_left C 0)))

/-- If `h` is integrable on `(Ω, μ)`, then `K.integralOp h` is integrable on `(Ω, μ)`. -/
theorem integrable_integralOp (K : SymmKernel Ω μ) {h : Ω → ℝ} (hh : Integrable h μ) :
    Integrable (K.integralOp h) μ :=
  (K.integrable_kernel_mul_snd hh).integral_prod_left

/-- Pointwise Cauchy–Schwarz bound for `K.integralOp`:
`(T_K h)(x) ^ 2 ≤ (∫ y, K x y ^ 2 ∂μ) * ∫ y, h y ^ 2 ∂μ` for `h ∈ L²(μ)`. -/
theorem sq_integralOp_le_integral_sq_mul (K : SymmKernel Ω μ) {h : Ω → ℝ} (hh : MemLp h 2 μ)
    (x : Ω) :
    K.integralOp h x ^ 2 ≤ (∫ y, K x y ^ 2 ∂μ) * ∫ y, h y ^ 2 ∂μ := by
  obtain ⟨C, hC⟩ := K.exists_bound
  have hKx : MemLp (fun y ↦ K x y) 2 μ :=
    MemLp.of_bound (K.measurable.comp measurable_prodMk_left).aestronglyMeasurable (max C 0)
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le ((hC x y).trans (le_max_left _ _)))
  rw [integralOp_def]
  exact TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hKx hh

private theorem integrable_slice_sq (K : SymmKernel Ω μ) (x : Ω) :
    Integrable (fun y ↦ K x y ^ 2) μ := by
  refine (K.integrable_compSq_slice μ x x).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [K.symm y x, sq]

/-- If `h ∈ L²(μ)`, then `x ↦ K.integralOp h x ^ 2` is integrable on `(Ω, μ)`. -/
theorem integrable_integralOp_sq (K : SymmKernel Ω μ) {h : Ω → ℝ} (hh : MemLp h 2 μ) :
    Integrable (fun x ↦ K.integralOp h x ^ 2) μ := by
  obtain ⟨C, hC⟩ := K.exists_bound
  have hmeas : AEStronglyMeasurable (K.integralOp h) μ :=
    (K.integrable_integralOp (hh.integrable one_le_two)).aestronglyMeasurable
  have hbound : ∀ x, K.integralOp h x ^ 2 ≤ max C 0 ^ 2 * ∫ y, h y ^ 2 ∂μ := by
    intro x
    have hKsq : ∫ y, K x y ^ 2 ∂μ ≤ max C 0 ^ 2 :=
      (integral_mono (K.integrable_slice_sq x) (integrable_const (max C 0 ^ 2)) fun y ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hC x y).trans (le_max_left _ _)) 2).trans_eq
        (by simp)
    exact (K.sq_integralOp_le_integral_sq_mul hh x).trans
      (mul_le_mul_of_nonneg_right hKsq (integral_nonneg fun _ ↦ sq_nonneg _))
  refine (integrable_const (max C 0 ^ 2 * ∫ y, h y ^ 2 ∂μ)).mono'
    (hmeas.pow 2) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hbound x

/-- Pointwise absolute-value bound for `K.integralOp` when `K` and `h` are uniformly bounded. -/
theorem abs_integralOp_le_of_abs_le {K : SymmKernel Ω μ} {h : Ω → ℝ} {CK Ch : ℝ}
    (hCK : 0 ≤ CK) (hK : ∀ u v, |K u v| ≤ CK) (hhm : Measurable h) (hh : ∀ y, |h y| ≤ Ch)
    (x : Ω) :
    |K.integralOp h x| ≤ CK * Ch := by
  have hint : Integrable (fun y ↦ K x y * h y) μ := by
    refine (integrable_const (CK * max Ch 0)).mono'
      ((K.measurable.comp measurable_prodMk_left).mul hhm).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hK x y) ((hh y).trans (le_max_left _ _)) (abs_nonneg _) hCK
  rw [integralOp_def]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono hint.abs (integrable_const (CK * Ch)) fun y ↦ by
      rw [abs_mul]
      exact mul_le_mul (hK x y) (hh y) (abs_nonneg _) hCK).trans_eq (by simp))

/-- If `|K x y| ≤ 1` everywhere, then `|K.integralOp K.degree x| ≤ 1` for every `x`. -/
theorem abs_integralOp_degree_le_one {K : SymmKernel Ω μ} (hK : ∀ u v, |K u v| ≤ 1) (x : Ω) :
    |K.integralOp K.degree x| ≤ 1 := by
  simpa using K.abs_integralOp_le_of_abs_le zero_le_one hK K.measurable_degree
    (K.abs_degree_le_one hK) x

/-- Pointwise `L²` bound on `K.integralOp h`: when `|K| ≤ 1` and `h ∈ L²(μ)`,
`|K.integralOp h x| ≤ √(∫ y, h y ^ 2 ∂μ)`. -/
theorem abs_integralOp_le_sqrt_integral_sq {K : SymmKernel Ω μ} (hK : ∀ u v, |K u v| ≤ 1)
    {h : Ω → ℝ} (hh : MemLp h 2 μ) (x : Ω) :
    |K.integralOp h x| ≤ Real.sqrt (∫ y, h y ^ 2 ∂μ) := by
  have hKsq : ∫ y, K x y ^ 2 ∂μ ≤ 1 :=
    (integral_mono (K.integrable_slice_sq x) (integrable_const (1 : ℝ)) fun y ↦
      (sq_le_one_iff_abs_le_one _).2 (hK x y)).trans_eq (by simp)
  have hsq : K.integralOp h x ^ 2 ≤ ∫ y, h y ^ 2 ∂μ := by
    calc K.integralOp h x ^ 2
        ≤ (∫ y, K x y ^ 2 ∂μ) * ∫ y, h y ^ 2 ∂μ := K.sq_integralOp_le_integral_sq_mul hh x
      _ ≤ 1 * ∫ y, h y ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_right hKsq (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = ∫ y, h y ^ 2 ∂μ := one_mul _
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- **Hilbert–Schmidt $L^2$-operator bound:**
`∫ x, K.integralOp h x ^ 2 ∂μ ≤ l2sq μ K * ∫ y, h y ^ 2 ∂μ` for every `h ∈ L²(μ)`. -/
theorem integral_integralOp_sq_le_l2sq_mul (K : SymmKernel Ω μ) {h : Ω → ℝ} (hh : MemLp h 2 μ) :
    ∫ x, K.integralOp h x ^ 2 ∂μ ≤ l2sq μ K * ∫ y, h y ^ 2 ∂μ := by
  have hintR : Integrable (fun x ↦ (∫ y, K x y ^ 2 ∂μ) * ∫ y, h y ^ 2 ∂μ) μ :=
    (K.integrable_sq μ).integral_prod_left.mul_const _
  calc ∫ x, K.integralOp h x ^ 2 ∂μ
      ≤ ∫ x, (∫ y, K x y ^ 2 ∂μ) * ∫ y, h y ^ 2 ∂μ ∂μ :=
        integral_mono (K.integrable_integralOp_sq hh) hintR
          fun x ↦ K.sq_integralOp_le_integral_sq_mul hh x
    _ = (∫ x, ∫ y, K x y ^ 2 ∂μ ∂μ) * ∫ y, h y ^ 2 ∂μ := integral_mul_const _ _
    _ = l2sq μ K * ∫ y, h y ^ 2 ∂μ := by
        rw [l2sq_def, integral_prod _ (K.integrable_sq μ)]

/-- **$L^2$-contraction for `[-1, 1]`-valued kernels:** if `|K x y| ≤ 1` everywhere and
`h ∈ L²(μ)`, then `∫ x, K.integralOp h x ^ 2 ∂μ ≤ ∫ y, h y ^ 2 ∂μ`. -/
theorem integral_integralOp_sq_le {K : SymmKernel Ω μ} (hK : ∀ u v, |K u v| ≤ 1)
    {h : Ω → ℝ} (hh : MemLp h 2 μ) :
    ∫ x, K.integralOp h x ^ 2 ∂μ ≤ ∫ y, h y ^ 2 ∂μ := by
  calc ∫ x, K.integralOp h x ^ 2 ∂μ
      ≤ l2sq μ K * ∫ y, h y ^ 2 ∂μ := K.integral_integralOp_sq_le_l2sq_mul hh
    _ ≤ 1 * ∫ y, h y ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_right (l2sq_le_one_of_abs_le_one μ K hK)
          (integral_nonneg fun _ ↦ sq_nonneg _)
    _ = ∫ y, h y ^ 2 ∂μ := one_mul _

/-- Cauchy–Schwarz bound on the mean degree: `K.meanDegree ^ 2 ≤ ∫ x, K.degree x ^ 2 ∂μ`. -/
theorem sq_meanDegree_le_integral_degree_sq (K : SymmKernel Ω μ) :
    K.meanDegree ^ 2 ≤ ∫ x, K.degree x ^ 2 ∂μ := by
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq K.memLp_degree h1
  simpa [meanDegree_def] using hcs

/-- If `|K x y| ≤ 1` everywhere, then
`∫ x, K.integralOp K.degree x ^ 2 ∂μ ≤ ∫ x, K.degree x ^ 2 ∂μ`. -/
theorem integral_integralOp_degree_sq_le {K : SymmKernel Ω μ} (hK : ∀ u v, |K u v| ≤ 1) :
    ∫ x, K.integralOp K.degree x ^ 2 ∂μ ≤ ∫ x, K.degree x ^ 2 ∂μ :=
  K.integral_integralOp_sq_le hK K.memLp_degree

/-- Bundled **two-edge path kernel** `K^(2)(x, y) = ∫ z, K x z * K z y ∂μ` (wrapping
`SymmKernel.compSq`). -/
def pathTwo (K : SymmKernel Ω μ) : SymmKernel Ω μ where
  toFun x y := K.compSq μ x y
  symm' x y := K.compSq_comm μ x y
  meas' := K.measurable_compSq μ
  bdd' := by
    obtain ⟨C, hC⟩ := K.exists_bound
    refine ⟨max C 0 ^ 2, fun x y ↦ ?_⟩
    rw [compSq_def]
    refine abs_integral_le_integral_abs.trans
      ((integral_mono (K.integrable_compSq_slice μ x y).abs (integrable_const (max C 0 ^ 2))
        fun z ↦ ?_).trans_eq (by simp))
    rw [abs_mul, sq]
    exact mul_le_mul ((hC x z).trans (le_max_left _ _)) ((hC z y).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)

/-- Underlying-function characterization of `SymmKernel.pathTwo`. -/
theorem pathTwo_def (K : SymmKernel Ω μ) : ⇑K.pathTwo = fun x y ↦ K.compSq μ x y := by rfl

@[simp, grind =]
theorem pathTwo_apply (K : SymmKernel Ω μ) (x y : Ω) : K.pathTwo x y = K.compSq μ x y := by rfl

/-- Explicit integral formula for `K.pathTwo x y`. -/
theorem pathTwo_apply_eq_integral (K : SymmKernel Ω μ) (x y : Ω) :
    K.pathTwo x y = ∫ z, K x z * K z y ∂μ := by
  rw [pathTwo_apply, compSq_def]

/-- If `|K x y| ≤ 1` everywhere, then `|K.pathTwo x y| ≤ 1` everywhere. -/
theorem abs_pathTwo_le_one {K : SymmKernel Ω μ} (hK : ∀ u v, |K u v| ≤ 1) (x y : Ω) :
    |K.pathTwo x y| ≤ 1 := by
  rw [pathTwo_apply_eq_integral]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (K.integrable_compSq_slice μ x y).abs (integrable_const (1 : ℝ))
      fun z ↦ ?_).trans_eq (by simp))
  rw [abs_mul]
  exact (mul_le_mul (hK x z) (hK z y) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Integrating `K.pathTwo x y` in `y` yields `K.integralOp K.degree x`. -/
theorem integral_pathTwo_right (K : SymmKernel Ω μ) (x : Ω) :
    ∫ y, K.pathTwo x y ∂μ = K.integralOp K.degree x := by
  obtain ⟨C, hC⟩ := K.exists_bound
  have hint : Integrable (fun p : Ω × Ω ↦ K x p.2 * K p.2 p.1) (μ.prod μ) := by
    refine (integrable_const (max C 0 ^ 2)).mono'
      (((K.measurable.comp (measurable_const.prodMk measurable_snd)).mul
        (K.measurable.comp (measurable_snd.prodMk measurable_fst)))).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul ((hC x p.2).trans (le_max_left _ _)) ((hC p.2 p.1).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  calc ∫ y, K.pathTwo x y ∂μ
      = ∫ y, ∫ z, K x z * K z y ∂μ ∂μ :=
        integral_congr_ae (ae_of_all _ fun y ↦ K.pathTwo_apply_eq_integral x y)
    _ = ∫ p : Ω × Ω, K x p.2 * K p.2 p.1 ∂(μ.prod μ) := (integral_prod _ hint).symm
    _ = ∫ z, ∫ y, K x z * K z y ∂μ ∂μ := integral_prod_symm _ hint
    _ = ∫ z, K x z * K.degree z ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [integral_const_mul, degree_def]
    _ = K.integralOp K.degree x := rfl

/-- The squared `L²`-norm of `K.pathTwo` equals `boxNormFourPow μ K`. -/
theorem l2sq_pathTwo_eq_boxNormFourPow (K : SymmKernel Ω μ) :
    l2sq μ K.pathTwo = boxNormFourPow μ K := by
  rw [l2sq_def, boxNormFourPow_def]
  rfl

/-- The squared `L²`-norm of `K.pathTwo` equals the four-cycle kernel density `t(C₄, K)`. -/
theorem l2sq_pathTwo_eq_kernelHomDensity_cycleGraph_four (K : SymmKernel Ω μ) :
    l2sq μ K.pathTwo = kernelHomDensity (SimpleGraph.cycleGraph 4) K := by
  have hint_prod : Integrable
      (fun p : (Ω × Ω) × (Ω × Ω) ↦
        ∏ e ∈ (SimpleGraph.cycleGraph 4).edgeFinset,
          K.edgeFactor ![p.1.1, p.2.1, p.1.2, p.2.2] e)
      ((μ.prod μ).prod (μ.prod μ)) := by
    simpa only [Function.comp_def, finFourArrowPairPair_symm_apply] using
      (measurePreserving_finFourArrowPairPair (fun _ ↦ μ)).symm.integrable_comp_of_integrable
        (SymmKernel.integrable_prod_edgeFactor (SimpleGraph.cycleGraph 4).edgeFinset fun _ ↦ K)
  have hint : Integrable
      (fun p : (Ω × Ω) × (Ω × Ω) ↦
        K p.1.1 p.2.1 * K p.2.1 p.1.2 * K p.1.2 p.2.2 * K p.2.2 p.1.1)
      ((μ.prod μ).prod (μ.prod μ)) :=
    hint_prod.congr (ae_of_all _ fun p ↦ prod_kernelEdgeFactor_cycleGraph_four K p)
  symm
  calc kernelHomDensity (SimpleGraph.cycleGraph 4) K
      = ∫ q : Ω × Ω, ∫ r : Ω × Ω,
          (K q.1 r.1 * K r.1 q.2) * (K q.2 r.2 * K r.2 q.1) ∂(μ.prod μ) ∂(μ.prod μ) := by
        rw [kernelHomDensity_cycleGraph_four]
        simpa only [mul_assoc] using integral_prod _ hint
    _ = ∫ q : Ω × Ω, (∫ y, K q.1 y * K y q.2 ∂μ) * (∫ y, K q.2 y * K y q.1 ∂μ) ∂(μ.prod μ) :=
        integral_congr_ae (ae_of_all _ fun q ↦
          integral_prod_mul (fun y : Ω ↦ K q.1 y * K y q.2) (fun y : Ω ↦ K q.2 y * K y q.1))
    _ = ∫ q : Ω × Ω, K.pathTwo q.1 q.2 ^ 2 ∂(μ.prod μ) := by
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        dsimp only
        rw [← K.pathTwo_apply_eq_integral q.1 q.2, ← K.pathTwo_apply_eq_integral q.2 q.1,
          K.pathTwo.symm q.2 q.1, sq]
    _ = l2sq μ K.pathTwo := (l2sq_def μ K.pathTwo).symm

private theorem integrable_pathThree_prod (K : SymmKernel Ω μ) (x y : Ω) :
    Integrable (fun p : Ω × Ω ↦ K x p.1 * K p.1 p.2 * K p.2 y) (μ.prod μ) := by
  obtain ⟨C, hC⟩ := K.exists_bound
  have hM : 0 ≤ max C 0 := le_max_right _ _
  refine (integrable_const (max C 0 ^ 3)).mono'
    ((((K.measurable.comp (measurable_const.prodMk measurable_fst)).mul
      (K.measurable.comp (measurable_fst.prodMk measurable_snd))).mul
      (K.measurable.comp (measurable_snd.prodMk measurable_const)))).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |K x p.1| ≤ max C 0 := (hC x p.1).trans (le_max_left _ _)
  have h2 : |K p.1 p.2| ≤ max C 0 := (hC p.1 p.2).trans (le_max_left _ _)
  have h3 : |K p.2 y| ≤ max C 0 := (hC p.2 y).trans (le_max_left _ _)
  have h12 : |K x p.1| * |K p.1 p.2| ≤ max C 0 * max C 0 :=
    mul_le_mul h1 h2 (abs_nonneg _) hM
  calc |K x p.1| * |K p.1 p.2| * |K p.2 y|
      ≤ (max C 0 * max C 0) * max C 0 := mul_le_mul h12 h3 (abs_nonneg _) (mul_nonneg hM hM)
    _ = max C 0 ^ 3 := by ring

private theorem pathThree_symm_aux (K : SymmKernel Ω μ) (x y : Ω) :
    ∫ z, K x z * K.pathTwo z y ∂μ = ∫ z, K y z * K.pathTwo z x ∂μ := by
  have h1 : ∫ z, K x z * K.pathTwo z y ∂μ =
      ∫ p : Ω × Ω, K x p.1 * K p.1 p.2 * K p.2 y ∂(μ.prod μ) := by
    rw [integral_prod _ (K.integrable_pathThree_prod x y)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [K.pathTwo_apply_eq_integral z y, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by ring)
  have h2 : ∫ z, K y z * K.pathTwo z x ∂μ =
      ∫ p : Ω × Ω, K y p.1 * K p.1 p.2 * K p.2 x ∂(μ.prod μ) := by
    rw [integral_prod _ (K.integrable_pathThree_prod y x)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [K.pathTwo_apply_eq_integral z x, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by ring)
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm (α := Ω) (β := Ω))
      (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  rw [h1, h2, ← hswap.integral_comp'
      (fun p : Ω × Ω ↦ K y p.1 * K p.1 p.2 * K p.2 x)]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  change K x p.1 * K p.1 p.2 * K p.2 y = K y p.2 * K p.2 p.1 * K p.1 x
  rw [K.symm y p.2, K.symm p.2 p.1, K.symm p.1 x]
  ring

/-- Bundled **three-edge path kernel** `K^(3)(x, y) = ∫ z, K x z * K.pathTwo z y ∂μ`. -/
def pathThree (K : SymmKernel Ω μ) : SymmKernel Ω μ where
  toFun x y := ∫ z, K x z * K.pathTwo z y ∂μ
  symm' x y := K.pathThree_symm_aux x y
  meas' :=
    ((K.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (K.pathTwo.measurable.comp (measurable_snd.prodMk
        (measurable_snd.comp measurable_fst)))).stronglyMeasurable.integral_prod_right'.measurable
  bdd' := by
    obtain ⟨C, hC⟩ := K.exists_bound
    obtain ⟨D, hD⟩ := K.pathTwo.exists_bound
    have hM : 0 ≤ max C 0 := le_max_right _ _
    refine ⟨max C 0 * max D 0, fun x y ↦ ?_⟩
    have hint : Integrable (fun z ↦ K x z * K.pathTwo z y) μ := by
      refine (integrable_const (max C 0 * max D 0)).mono'
        (((K.measurable.comp (measurable_const.prodMk measurable_id)).mul
          (K.pathTwo.measurable.comp
            (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hC x z).trans (le_max_left _ _)) ((hD z y).trans (le_max_left _ _))
        (abs_nonneg _) hM
    exact abs_integral_le_integral_abs.trans
      ((integral_mono hint.abs (integrable_const (max C 0 * max D 0)) fun z ↦ by
        rw [abs_mul]
        exact mul_le_mul ((hC x z).trans (le_max_left _ _)) ((hD z y).trans (le_max_left _ _))
          (abs_nonneg _) hM).trans_eq (by simp))

/-- Underlying-function characterization of `SymmKernel.pathThree`. -/
theorem pathThree_def (K : SymmKernel Ω μ) :
    ⇑K.pathThree = fun x y ↦ ∫ z, K x z * K.pathTwo z y ∂μ := by rfl

@[simp, grind =]
theorem pathThree_apply (K : SymmKernel Ω μ) (x y : Ω) :
    K.pathThree x y = ∫ z, K x z * K.pathTwo z y ∂μ := by rfl

/-- Product-integral representation of `K.pathThree x y`. -/
theorem pathThree_eq_integral_prod (K : SymmKernel Ω μ) (x y : Ω) :
    K.pathThree x y = ∫ p : Ω × Ω, K x p.1 * K p.1 p.2 * K p.2 y ∂(μ.prod μ) := by
  rw [pathThree_apply, integral_prod _ (K.integrable_pathThree_prod x y)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [K.pathTwo_apply_eq_integral z y, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun w ↦ by ring)

/-- If `|K x y| ≤ 1` everywhere, then `|K.pathThree x y| ≤ 1` everywhere. -/
theorem abs_pathThree_le_one {K : SymmKernel Ω μ} (hK : ∀ u v, |K u v| ≤ 1) (x y : Ω) :
    |K.pathThree x y| ≤ 1 := by
  rw [pathThree_apply]
  have hint : Integrable (fun z ↦ K x z * K.pathTwo z y) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (((K.measurable.comp (measurable_const.prodMk measurable_id)).mul
        (K.pathTwo.measurable.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hK x z) (K.abs_pathTwo_le_one hK z y) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  refine abs_integral_le_integral_abs.trans
    ((integral_mono hint.abs (integrable_const (1 : ℝ)) fun z ↦ ?_).trans_eq (by simp))
  rw [abs_mul]
  exact (mul_le_mul (hK x z) (K.abs_pathTwo_le_one hK z y) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

/-- Integrating `K.pathThree x y` in `y` yields `K.integralOp (K.integralOp K.degree) x`. -/
theorem integral_pathThree_right (K : SymmKernel Ω μ) (x : Ω) :
    ∫ y, K.pathThree x y ∂μ = K.integralOp (K.integralOp K.degree) x := by
  obtain ⟨C, hC⟩ := K.exists_bound
  obtain ⟨D, hD⟩ := K.pathTwo.exists_bound
  have hM : 0 ≤ max C 0 := le_max_right _ _
  have hint : Integrable (fun p : Ω × Ω ↦ K x p.2 * K.pathTwo p.2 p.1) (μ.prod μ) := by
    refine (integrable_const (max C 0 * max D 0)).mono'
      (((K.measurable.comp (measurable_const.prodMk measurable_snd)).mul
        (K.pathTwo.measurable.comp (measurable_snd.prodMk measurable_fst)))).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hC x p.2).trans (le_max_left _ _)) ((hD p.2 p.1).trans (le_max_left _ _))
      (abs_nonneg _) hM
  calc ∫ y, K.pathThree x y ∂μ
      = ∫ y, ∫ z, K x z * K.pathTwo z y ∂μ ∂μ :=
        integral_congr_ae (ae_of_all _ fun y ↦ K.pathThree_apply x y)
    _ = ∫ p : Ω × Ω, K x p.2 * K.pathTwo p.2 p.1 ∂(μ.prod μ) := (integral_prod _ hint).symm
    _ = ∫ z, ∫ y, K x z * K.pathTwo z y ∂μ ∂μ := integral_prod_symm _ hint
    _ = ∫ z, K x z * K.integralOp K.degree z ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [integral_const_mul, K.integral_pathTwo_right z]
    _ = K.integralOp (K.integralOp K.degree) x := rfl

private theorem integral_mul_integralOp (K : SymmKernel Ω μ) {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hg_bdd : ∃ D, ∀ x, |g x| ≤ D) :
    ∫ x, f x * K.integralOp g x ∂μ = ∫ y, K.integralOp f y * g y ∂μ := by
  obtain ⟨C, hC⟩ := hf_bdd
  obtain ⟨D, hD⟩ := hg_bdd
  obtain ⟨B, hB⟩ := K.exists_bound
  have hM : 0 ≤ max C 0 := le_max_right _ _
  have hN : 0 ≤ max B 0 := le_max_right _ _
  have hint : Integrable (fun p : Ω × Ω ↦ f p.1 * K p.1 p.2 * g p.2) (μ.prod μ) := by
    refine (integrable_const (max C 0 * max B 0 * max D 0)).mono'
      ((((hf.comp measurable_fst).mul K.measurable).mul
        (hg.comp measurable_snd))).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |f p.1| ≤ max C 0 := (hC p.1).trans (le_max_left _ _)
    have h2 : |K p.1 p.2| ≤ max B 0 := (hB p.1 p.2).trans (le_max_left _ _)
    have h3 : |g p.2| ≤ max D 0 := (hD p.2).trans (le_max_left _ _)
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hM) h3 (abs_nonneg _) (mul_nonneg hM hN)
  calc ∫ x, f x * K.integralOp g x ∂μ
      = ∫ x, ∫ y, f x * K x y * g y ∂μ ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [integralOp_def, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    _ = ∫ p : Ω × Ω, f p.1 * K p.1 p.2 * g p.2 ∂(μ.prod μ) := (integral_prod _ hint).symm
    _ = ∫ y, ∫ x, f x * K x y * g y ∂μ ∂μ := integral_prod_symm _ hint
    _ = ∫ y, K.integralOp f y * g y ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [integralOp_def, ← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [K.symm x y]; ring)

/-- Integrating `K.pathThree` over `μ.prod μ` equals
`∫ x, K.degree x * K.integralOp K.degree x ∂μ`. -/
theorem integral_pathThree (K : SymmKernel Ω μ) :
    ∫ p : Ω × Ω, K.pathThree p.1 p.2 ∂(μ.prod μ) =
      ∫ x, K.degree x * K.integralOp K.degree x ∂μ := by
  obtain ⟨C, hC⟩ := K.exists_bound
  have hC' : ∀ u v, |K u v| ≤ max C 0 := fun u v ↦ (hC u v).trans (le_max_left _ _)
  have hself := K.integral_mul_integralOp (f := fun _ ↦ (1 : ℝ)) (g := K.integralOp K.degree)
    measurable_const (K.measurable_integralOp K.measurable_degree)
    ⟨1, fun _ ↦ by norm_num⟩
    ⟨max C 0 * max C 0, fun x ↦
      K.abs_integralOp_le_of_abs_le (le_max_right _ _) hC' K.measurable_degree
        (K.abs_degree_le hC') x⟩
  have h1 : ∀ y, K.integralOp (fun _ ↦ (1 : ℝ)) y = K.degree y := fun y ↦ by
    simp only [integralOp_def, mul_one, degree_def]
  calc ∫ p : Ω × Ω, K.pathThree p.1 p.2 ∂(μ.prod μ)
      = ∫ x, ∫ y, K.pathThree x y ∂μ ∂μ := integral_prod _ K.pathThree.integrable_uncurry
    _ = ∫ x, 1 * K.integralOp (K.integralOp K.degree) x ∂μ := by
        simp_rw [K.integral_pathThree_right, one_mul]
    _ = ∫ y, K.integralOp (fun _ ↦ (1 : ℝ)) y * K.integralOp K.degree y ∂μ := hself
    _ = ∫ x, K.degree x * K.integralOp K.degree x ∂μ := by simp_rw [h1]

/-- Integrating `K.degree p.1 * K.pathThree p.1 p.2` over `μ.prod μ` equals
`∫ x, K.integralOp K.degree x ^ 2 ∂μ`. -/
theorem integral_degree_mul_pathThree_left (K : SymmKernel Ω μ) :
    ∫ p : Ω × Ω, K.degree p.1 * K.pathThree p.1 p.2 ∂(μ.prod μ) =
      ∫ x, K.integralOp K.degree x ^ 2 ∂μ := by
  obtain ⟨C, hC⟩ := K.exists_bound
  obtain ⟨D, hD⟩ := K.pathThree.exists_bound
  have hC' : ∀ u v, |K u v| ≤ max C 0 := fun u v ↦ (hC u v).trans (le_max_left _ _)
  have hM : 0 ≤ max C 0 := le_max_right _ _
  have hint : Integrable (fun p : Ω × Ω ↦ K.degree p.1 * K.pathThree p.1 p.2) (μ.prod μ) := by
    refine (integrable_const (max C 0 * max D 0)).mono'
      ((K.measurable_degree.comp measurable_fst).mul K.pathThree.measurable).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (K.abs_degree_le hC' p.1) ((hD p.1 p.2).trans (le_max_left _ _))
      (abs_nonneg _) hM
  have hself := K.integral_mul_integralOp (f := K.degree) (g := K.integralOp K.degree)
    K.measurable_degree (K.measurable_integralOp K.measurable_degree)
    ⟨max C 0, K.abs_degree_le hC'⟩
    ⟨max C 0 * max C 0, fun x ↦
      K.abs_integralOp_le_of_abs_le hM hC' K.measurable_degree (K.abs_degree_le hC') x⟩
  calc ∫ p : Ω × Ω, K.degree p.1 * K.pathThree p.1 p.2 ∂(μ.prod μ)
      = ∫ x, ∫ y, K.degree x * K.pathThree x y ∂μ ∂μ := integral_prod _ hint
    _ = ∫ x, K.degree x * K.integralOp (K.integralOp K.degree) x ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [integral_const_mul, K.integral_pathThree_right x]
    _ = ∫ y, K.integralOp K.degree y * K.integralOp K.degree y ∂μ := hself
    _ = ∫ x, K.integralOp K.degree x ^ 2 ∂μ := by simp_rw [sq]

/-- Integrating `K.degree p.2 * K.pathThree p.1 p.2` over `μ.prod μ` equals
`∫ x, K.integralOp K.degree x ^ 2 ∂μ`. -/
theorem integral_degree_mul_pathThree_right (K : SymmKernel Ω μ) :
    ∫ p : Ω × Ω, K.degree p.2 * K.pathThree p.1 p.2 ∂(μ.prod μ) =
      ∫ x, K.integralOp K.degree x ^ 2 ∂μ := by
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm (α := Ω) (β := Ω))
      (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  rw [← K.integral_degree_mul_pathThree_left,
    ← hswap.integral_comp' (fun p : Ω × Ω ↦ K.degree p.2 * K.pathThree p.1 p.2)]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  change K.degree p.1 * K.pathThree p.2 p.1 = K.degree p.1 * K.pathThree p.1 p.2
  rw [K.pathThree.symm p.2 p.1]

/-- **Path-kernel $L^2$-contraction:** if `|K x y| ≤ 1` everywhere, then
`l2sq μ K.pathThree ≤ l2sq μ K.pathTwo`. -/
theorem l2sq_pathThree_le_l2sq_pathTwo {K : SymmKernel Ω μ} (hK : ∀ u v, |K u v| ≤ 1) :
    l2sq μ K.pathThree ≤ l2sq μ K.pathTwo := by
  have hmem : ∀ y, MemLp (fun z ↦ K.pathTwo z y) 2 μ := fun y ↦
    MemLp.of_bound
      ((K.pathTwo.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) 1
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (K.abs_pathTwo_le_one hK z y))
  have hslice : ∀ y, ∫ x, K.pathThree x y ^ 2 ∂μ ≤ ∫ z, K.pathTwo z y ^ 2 ∂μ := fun y ↦ by
    simpa only [pathThree_apply, integralOp_def] using
      K.integral_integralOp_sq_le hK (hmem y)
  rw [l2sq_def, l2sq_def, integral_prod_symm _ (K.pathThree.integrable_sq μ),
    integral_prod_symm _ (K.pathTwo.integrable_sq μ)]
  exact integral_mono (K.pathThree.integrable_sq μ).integral_prod_right
    (K.pathTwo.integrable_sq μ).integral_prod_right hslice

end SymmKernel

end KernelOperators

/-! ### 5. Concrete non-vacuity witness on `(Fin 2, uniformOn Set.univ)` -/

section Witnesses

private theorem uniformOn_fin_two_real_singleton (x : Fin 2) :
    (ProbabilityTheory.uniformOn (univ : Set (Fin 2))).real {x} = 1 / 2 := by
  simp [measureReal_def, ProbabilityTheory.uniformOn_univ, ENNReal.toReal_inv]

/-- Pointwise evaluation of the signed kernel of `finiteGraphGraphonOnFin K₂`: `-1` on the
diagonal and `1` off the diagonal. -/
theorem signedKernel_finiteGraphGraphonOnFin_top_two_apply (x y : Fin 2) :
    (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).signedKernel x y =
      if x = y then -1 else 1 := by
  simp only [Graphon.signedKernel_apply, finiteGraphGraphonOnFin_apply]
  fin_cases x <;> fin_cases y <;> norm_num

/-- Non-vacuity witness: the signed kernel of `finiteGraphGraphonOnFin K₂` on
`(Fin 2, uniformOn Set.univ)` is nonzero. -/
theorem signedKernel_finiteGraphGraphonOnFin_top_two_ne_zero :
    (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).signedKernel ≠ 0 := by
  intro h
  have h0 := congrArg (fun K : SymmKernel (Fin 2) _ ↦ K 0 0) h
  rw [signedKernel_finiteGraphGraphonOnFin_top_two_apply] at h0
  norm_num at h0

/-- The signed kernel of `finiteGraphGraphonOnFin K₂` on `(Fin 2, uniformOn Set.univ)` has
squared `L²`-norm `1`. -/
@[simp]
theorem l2sq_signedKernel_finiteGraphGraphonOnFin_top_two :
    l2sq (ProbabilityTheory.uniformOn (univ : Set (Fin 2)))
      (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).signedKernel = 1 := by
  set U := (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).signedKernel
  have hsq : ∀ p : Fin 2 × Fin 2, U p.1 p.2 ^ 2 = 1 := fun p ↦ by
    simp only [U, signedKernel_finiteGraphGraphonOnFin_top_two_apply]
    split_ifs <;> norm_num
  rw [l2sq_def, integral_congr_ae (ae_of_all _ hsq)]
  simp

/-- The signed kernel of `finiteGraphGraphonOnFin K₂` has identically zero degree profile. -/
@[simp]
theorem degree_signedKernel_finiteGraphGraphonOnFin_top_two (x : Fin 2) :
    (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).signedKernel.degree x = 0 := by
  rw [SymmKernel.degree_def, integral_fintype Integrable.of_finite]
  simp only [uniformOn_fin_two_real_singleton, smul_eq_mul,
    signedKernel_finiteGraphGraphonOnFin_top_two_apply]
  fin_cases x <;> simp [Fin.sum_univ_two]

/-- The two-edge path kernel of the signed kernel of `finiteGraphGraphonOnFin K₂` is `1` on the
diagonal and `-1` off the diagonal. -/
theorem pathTwo_signedKernel_finiteGraphGraphonOnFin_top_two_apply (x y : Fin 2) :
    (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).signedKernel.pathTwo x y =
      if x = y then 1 else -1 := by
  rw [SymmKernel.pathTwo_apply_eq_integral, integral_fintype Integrable.of_finite]
  simp only [uniformOn_fin_two_real_singleton, smul_eq_mul,
    signedKernel_finiteGraphGraphonOnFin_top_two_apply]
  fin_cases x <;> fin_cases y <;> simp [Fin.sum_univ_two] <;> norm_num

end Witnesses

end DenseGraphLimits

end TauCeti
