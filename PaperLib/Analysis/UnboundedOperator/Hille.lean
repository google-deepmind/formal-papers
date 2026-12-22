module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Algebra.Module.LinearPMap

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Hille's Theorem for Bochner Integration of Closed Partial Linear Maps

For a closed partial linear map `A : E →ₗ.[𝕜] F` between Banach spaces over `[RCLike 𝕜]`
(covering both `ℝ` and `ℂ`), this module establishes **Hille's theorem** for Bochner integration
with respect to an arbitrary measure `μ`: if `g : α → E` and `h : α → F` are Bochner integrable
and `(g a, h a) ∈ A.graph` for `μ`-almost every `a`, then `(∫ a, g a ∂μ, ∫ a, h a ∂μ) ∈ A.graph`,
hence `∫ a, g a ∂μ ∈ A.domain` and `A ⟨∫ a, g a ∂μ, ...⟩ = ∫ a, h a ∂μ`.

We also provide the everywhere-in-domain and set-integral forms together with genuine
infinite-dimensional witnesses on `ℓ²(ℕ, 𝕜)` and the geometric probability measure on `ℕ`:
* a positive witness for the closed unbounded diagonal operator `(T x)_n = (n + 1) x_n` on
  `ℓ²(ℕ, 𝕜)`, where `g(n) = (n + 1)⁻¹ e_n` produces a non-finitely-supported integral satisfying
  Hille's commutation identity coordinatewise;
* sharpness witnesses showing that neither the Bochner integrability of `A ∘ g` nor the closedness
  of `A` can be omitted, even on a real Hilbert space and a probability space with uniformly
  bounded `g`.

## Main definitions

* `PaperLib.LinearPMap.natSuccSeqMap`, `PaperLib.LinearPMap.natSuccMul`,
  `PaperLib.LinearPMap.geomNatMeasure`: closed unbounded multiplication operator
  `x ↦ ((n + 1) x_n)_n` on `lp (fun _ : ℕ ↦ 𝕜) 2` and geometric probability measure on `ℕ`.

## Main results

* `PaperLib.LinearPMap.IsClosed.integral_mem_graph_ae`,
  `PaperLib.LinearPMap.IsClosed.integral_mem_domain_ae`,
  `PaperLib.LinearPMap.IsClosed.apply_integral_ae`: almost-everywhere form of Hille's theorem for
  closed partial linear maps over `[RCLike 𝕜]`.
* `PaperLib.LinearPMap.IsClosed.hille_integral_mem_domain`,
  `PaperLib.LinearPMap.IsClosed.hille_integral_eq`: everywhere-in-domain form of Hille's theorem.
* `PaperLib.LinearPMap.IsClosed.setIntegral_mem_graph_ae`,
  `PaperLib.LinearPMap.IsClosed.hille_setIntegral_mem_domain`,
  `PaperLib.LinearPMap.IsClosed.hille_setIntegral_eq`: set-integral specializations.
* `PaperLib.LinearPMap.not_forall_isClosed_integral_mem_domain_without_image_integrable`,
  `PaperLib.LinearPMap.not_forall_integral_mem_domain_without_isClosed`: sharpness counterexamples
  showing Bochner integrability of `A ∘ g` and closedness of `A` are both essential.

## References

* J. Diestel and J. Uhl, *Vector Measures*, Mathematical Surveys and Monographs, Vol. 15,
  American Mathematical Society, 1977.
* T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Vol. 1,
  Springer, 2016.
* Tadashi Matsumoto, T. J. Sullivan, *Images of Gaussian and other stochastic processes under
  closed, densely-defined, unbounded linear operators*, arXiv:2305.03594 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PaperLib.LinearPMap

/-! ## Hille's theorem for closed partial linear maps -/

private lemma ae_mem_graph_of_ae_exists_apply {R E F : Type*} [Ring R]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : E →ₗ.[R] F} {g : α → E} {h : α → F}
    (hgh : ∀ᵐ a ∂μ, ∃ hg_mem : g a ∈ A.domain, h a = A ⟨g a, hg_mem⟩) :
    ∀ᵐ a ∂μ, (g a, h a) ∈ A.graph := by
  filter_upwards [hgh] with a ⟨hg_mem, ha⟩
  exact (_root_.LinearPMap.image_iff hg_mem).mp ha

section Hille

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Hille's theorem (almost-everywhere graph form).** If `A : E →ₗ.[𝕜] F` is a closed partial
linear map between Banach spaces over `𝕜` (`ℝ` or `ℂ`), `g : α → E` and `h : α → F` are Bochner
integrable with respect to `μ`, and `(g a, h a) ∈ A.graph` for `μ`-almost every `a`, then
`(∫ a, g a ∂μ, ∫ a, h a ∂μ) ∈ A.graph`. -/
theorem IsClosed.integral_mem_graph_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : E →ₗ.[𝕜] F} (hA : A.IsClosed) {g : α → E} {h : α → F}
    (hg : Integrable g μ) (hh : Integrable h μ)
    (hgh : ∀ᵐ a ∂μ, (g a, h a) ∈ A.graph) :
    (∫ a, g a ∂μ, ∫ a, h a ∂μ) ∈ A.graph := by
  classical
  have hcomplete : CompleteSpace A.graph := hA.completeSpace_coe
  let p : α → A.graph := fun a ↦
    if hp : (g a, h a) ∈ A.graph then ⟨(g a, h a), hp⟩ else 0
  have hp_ae : (fun a ↦ (A.graph.subtypeₗᵢ : A.graph → E × F) (p a)) =ᵐ[μ]
      fun a ↦ (g a, h a) := by
    filter_upwards [hgh] with a ha
    change ((if hp : (g a, h a) ∈ A.graph then ⟨(g a, h a), hp⟩ else (0 : A.graph) :
      A.graph) : E × F) = (g a, h a)
    rw [dite_eq_left ha]
  rw [← integral_pair hg hh, ← integral_congr_ae hp_ae, A.graph.subtypeₗᵢ.integral_comp_comm p]
  exact (∫ a, p a ∂μ).property

/-- **Hille's theorem (almost-everywhere domain membership).** If `A : E →ₗ.[𝕜] F` is closed,
`g` and `h` are Bochner integrable, and for `μ`-almost every `a` we have `g a ∈ A.domain` with
`h a = A (g a)`, then `∫ a, g a ∂μ ∈ A.domain`. -/
theorem IsClosed.integral_mem_domain_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : E →ₗ.[𝕜] F} (hA : A.IsClosed) {g : α → E} {h : α → F}
    (hg : Integrable g μ) (hh : Integrable h μ)
    (hgh : ∀ᵐ a ∂μ, ∃ hg_mem : g a ∈ A.domain, h a = A ⟨g a, hg_mem⟩) :
    (∫ a, g a ∂μ) ∈ A.domain :=
  _root_.LinearPMap.mem_domain_of_mem_graph <|
    IsClosed.integral_mem_graph_ae hA hg hh (ae_mem_graph_of_ae_exists_apply hgh)

/-- **Hille's theorem (almost-everywhere operator-integral commutation).** Under the hypotheses of
`PaperLib.LinearPMap.IsClosed.integral_mem_domain_ae`, `A (∫ a, g a ∂μ) = ∫ a, h a ∂μ`. -/
theorem IsClosed.apply_integral_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : E →ₗ.[𝕜] F} (hA : A.IsClosed) {g : α → E} {h : α → F}
    (hg : Integrable g μ) (hh : Integrable h μ)
    (hgh : ∀ᵐ a ∂μ, ∃ hg_mem : g a ∈ A.domain, h a = A ⟨g a, hg_mem⟩) :
    A ⟨∫ a, g a ∂μ, IsClosed.integral_mem_domain_ae hA hg hh hgh⟩ = ∫ a, h a ∂μ :=
  ((_root_.LinearPMap.image_iff _).2 <|
    IsClosed.integral_mem_graph_ae hA hg hh (ae_mem_graph_of_ae_exists_apply hgh)).symm

/-- **Hille's theorem (everywhere-in-domain membership).** If `A : E →ₗ.[𝕜] F` is closed and
`g : α → E` takes values everywhere in `A.domain` with both `g` and `fun a ↦ A ⟨g a, hg_mem a⟩`
Bochner integrable, then `∫ a, g a ∂μ ∈ A.domain`. -/
theorem IsClosed.hille_integral_mem_domain {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : E →ₗ.[𝕜] F} (hA : A.IsClosed) {g : α → E}
    (hg_mem : ∀ a, g a ∈ A.domain) (hg : Integrable g μ)
    (hAg : Integrable (fun a ↦ A ⟨g a, hg_mem a⟩) μ) :
    (∫ a, g a ∂μ) ∈ A.domain :=
  IsClosed.integral_mem_domain_ae hA hg hAg (.of_forall fun a ↦ ⟨hg_mem a, rfl⟩)

/-- **Hille's theorem (everywhere-in-domain commutation).** Under the hypotheses of
`PaperLib.LinearPMap.IsClosed.hille_integral_mem_domain`, `A` commutes with the Bochner integral:
`A ⟨∫ a, g a ∂μ, ...⟩ = ∫ a, A ⟨g a, hg_mem a⟩ ∂μ`. -/
theorem IsClosed.hille_integral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : E →ₗ.[𝕜] F} (hA : A.IsClosed) {g : α → E}
    (hg_mem : ∀ a, g a ∈ A.domain) (hg : Integrable g μ)
    (hAg : Integrable (fun a ↦ A ⟨g a, hg_mem a⟩) μ) :
    A ⟨∫ a, g a ∂μ, IsClosed.hille_integral_mem_domain hA hg_mem hg hAg⟩ =
      ∫ a, A ⟨g a, hg_mem a⟩ ∂μ :=
  IsClosed.apply_integral_ae hA hg hAg (.of_forall fun a ↦ ⟨hg_mem a, rfl⟩)

/-- **Hille's theorem (set-integral graph form).** If `A : E →ₗ.[𝕜] F` is closed, `g` and `h`
are Bochner integrable on `s`, and `(g a, h a) ∈ A.graph` for `μ.restrict s`-almost every `a`,
then `(∫ a in s, g a ∂μ, ∫ a in s, h a ∂μ) ∈ A.graph`. -/
theorem IsClosed.setIntegral_mem_graph_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {A : E →ₗ.[𝕜] F} (hA : A.IsClosed) {g : α → E} {h : α → F}
    (hg : IntegrableOn g s μ) (hh : IntegrableOn h s μ)
    (hgh : ∀ᵐ a ∂(μ.restrict s), (g a, h a) ∈ A.graph) :
    (∫ a in s, g a ∂μ, ∫ a in s, h a ∂μ) ∈ A.graph :=
  IsClosed.integral_mem_graph_ae hA hg hh hgh

/-- **Hille's theorem (set-integral domain membership).** If `A : E →ₗ.[𝕜] F` is closed and `g`
maps into `A.domain` with `g` and `fun a ↦ A ⟨g a, hg_mem a⟩` integrable on `s`, then
`∫ a in s, g a ∂μ ∈ A.domain`. -/
theorem IsClosed.hille_setIntegral_mem_domain {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {A : E →ₗ.[𝕜] F} (hA : A.IsClosed) {g : α → E}
    (hg_mem : ∀ a, g a ∈ A.domain) (hg : IntegrableOn g s μ)
    (hAg : IntegrableOn (fun a ↦ A ⟨g a, hg_mem a⟩) s μ) :
    (∫ a in s, g a ∂μ) ∈ A.domain :=
  IsClosed.hille_integral_mem_domain hA hg_mem hg hAg

/-- **Hille's theorem (set-integral commutation).** Under the hypotheses of
`PaperLib.LinearPMap.IsClosed.hille_setIntegral_mem_domain`, `A` commutes with the set Bochner
integral. -/
theorem IsClosed.hille_setIntegral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {A : E →ₗ.[𝕜] F} (hA : A.IsClosed) {g : α → E}
    (hg_mem : ∀ a, g a ∈ A.domain) (hg : IntegrableOn g s μ)
    (hAg : IntegrableOn (fun a ↦ A ⟨g a, hg_mem a⟩) s μ) :
    A ⟨∫ a in s, g a ∂μ, IsClosed.hille_setIntegral_mem_domain hA hg_mem hg hAg⟩ =
      ∫ a in s, A ⟨g a, hg_mem a⟩ ∂μ :=
  IsClosed.hille_integral_eq hA hg_mem hg hAg

end Hille

/-! ## Concrete `ℓ²(ℕ, 𝕜)` operator, positive witness, and sharpness counterexamples -/

section Witnesses

/-- Coordinatewise multiplication `x ↦ (n ↦ (n + 1) * x n)` from `lp (fun _ : ℕ ↦ 𝕜) 2` into
`ℕ → 𝕜` as a `𝕜`-linear map. -/
def natSuccSeqMap (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] (ℕ → 𝕜) where
  toFun x n := ((n : 𝕜) + 1) * x n
  map_add' x y := funext fun n ↦ mul_add ((n : 𝕜) + 1) (x n) (y n)
  map_smul' c x := funext fun n ↦ by
    change ((n : 𝕜) + 1) * (c * x n) = c * (((n : 𝕜) + 1) * x n)
    exact mul_left_comm ((n : 𝕜) + 1) c (x n)

/-- Unfolding lemma for `PaperLib.LinearPMap.natSuccSeqMap`. -/
theorem natSuccSeqMap_def (𝕜 : Type*) [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    natSuccSeqMap 𝕜 x = fun n : ℕ ↦ ((n : 𝕜) + 1) * x n := by
  rfl

/-- Pointwise evaluation of `PaperLib.LinearPMap.natSuccSeqMap`. -/
@[simp, grind =]
theorem natSuccSeqMap_apply (𝕜 : Type*) [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) (n : ℕ) :
    natSuccSeqMap 𝕜 x n = ((n : 𝕜) + 1) * x n := by
  rfl

/-- The closed unbounded coordinate-multiplication operator `(T x)_n = (n + 1) * x_n` on
`lp (fun _ : ℕ ↦ 𝕜) 2` for `[RCLike 𝕜]`, with maximal domain
`{ x | Memℓp (fun n ↦ (n + 1) * x n) 2 }`. -/
def natSuccMul (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ.[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 where
  domain := (LinearMap.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))).comap
    (natSuccSeqMap 𝕜)
  toFun :=
    { toFun x := ⟨natSuccSeqMap 𝕜 x.val, by
        rcases x.property with ⟨y, hy⟩
        exact hy ▸ lp.memℓp y⟩
      map_add' x y := lp.ext <| (natSuccSeqMap 𝕜).map_add x.val y.val
      map_smul' c x := lp.ext <| (natSuccSeqMap 𝕜).map_smul c x.val }

/-- Unfolding lemma for `PaperLib.LinearPMap.natSuccMul`. -/
theorem natSuccMul_def (𝕜 : Type*) [RCLike 𝕜] :
    (natSuccMul 𝕜).domain =
      (LinearMap.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))).comap
        (natSuccSeqMap 𝕜) := by
  rfl

/-- Membership characterization for the domain of `PaperLib.LinearPMap.natSuccMul`. -/
@[simp, grind =]
theorem mem_natSuccMul_domain (𝕜 : Type*) [RCLike 𝕜] {x : lp (fun _ : ℕ ↦ 𝕜) 2} :
    x ∈ (natSuccMul 𝕜).domain ↔ Memℓp (fun n : ℕ ↦ ((n : 𝕜) + 1) * x n) 2 := by
  constructor
  · rintro ⟨y, hy⟩
    change (⇑y : ℕ → 𝕜) = fun n : ℕ ↦ ((n : 𝕜) + 1) * x n at hy
    exact hy ▸ lp.memℓp y
  · intro hx
    exact ⟨⟨natSuccSeqMap 𝕜 x, hx⟩, rfl⟩

/-- Evaluation formula for `PaperLib.LinearPMap.natSuccMul`. -/
@[simp, grind =]
theorem natSuccMul_apply (𝕜 : Type*) [RCLike 𝕜] (x : (natSuccMul 𝕜).domain) (n : ℕ) :
    (natSuccMul 𝕜 x) n = ((n : 𝕜) + 1) * (x : lp (fun _ : ℕ ↦ 𝕜) 2) n := by
  rfl

/-- Graph membership characterization for `PaperLib.LinearPMap.natSuccMul`: `(x, y)` belongs to
the graph if and only if `y n = (n + 1) * x n` for every `n : ℕ`. -/
theorem mem_graph_natSuccMul_iff (𝕜 : Type*) [RCLike 𝕜]
    {x y : lp (fun _ : ℕ ↦ 𝕜) 2} :
    (x, y) ∈ (natSuccMul 𝕜).graph ↔ ∀ n : ℕ, y n = ((n : 𝕜) + 1) * x n := by
  constructor
  · intro h n
    rcases (_root_.LinearPMap.mem_graph_iff _).mp h with ⟨z, hzx, hzy⟩
    dsimp only at hzx hzy
    rw [← hzy, natSuccMul_apply, hzx]
  · intro h
    have hx : x ∈ (natSuccMul 𝕜).domain := by
      rw [mem_natSuccMul_domain]
      have hfun : (fun n : ℕ ↦ ((n : 𝕜) + 1) * x n) = ⇑y := funext fun n ↦ (h n).symm
      rw [hfun]
      exact lp.memℓp y
    refine (_root_.LinearPMap.mem_graph_iff _).mpr ⟨⟨x, hx⟩, rfl, ?_⟩
    exact lp.ext (funext fun n ↦ (h n).symm)

/-- `PaperLib.LinearPMap.natSuccMul 𝕜` is a closed partial linear operator on
`lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem isClosed_natSuccMul (𝕜 : Type*) [RCLike 𝕜] : (natSuccMul 𝕜).IsClosed := by
  change _root_.IsClosed ((natSuccMul 𝕜).graph : Set (lp (fun _ : ℕ ↦ 𝕜) 2 × lp (fun _ : ℕ ↦ 𝕜) 2))
  have hgraph : ((natSuccMul 𝕜).graph : Set (lp (fun _ : ℕ ↦ 𝕜) 2 × lp (fun _ : ℕ ↦ 𝕜) 2)) =
      ⋂ n : ℕ, { p | p.2 n = ((n : 𝕜) + 1) * p.1 n } := by
    ext ⟨x, y⟩
    rw [SetLike.mem_coe, mem_graph_natSuccMul_iff, Set.mem_iInter]
    rfl
  rw [hgraph]
  refine isClosed_iInter fun n ↦ ?_
  have heval1 : Continuous (fun p : lp (fun _ : ℕ ↦ 𝕜) 2 × lp (fun _ : ℕ ↦ 𝕜) 2 ↦ p.1 n) :=
    (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n).continuous.comp continuous_fst
  have heval2 : Continuous (fun p : lp (fun _ : ℕ ↦ 𝕜) 2 × lp (fun _ : ℕ ↦ 𝕜) 2 ↦ p.2 n) :=
    (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n).continuous.comp continuous_snd
  exact isClosed_eq heval2 (continuous_const.mul heval1)

/-- Every standard basis vector `lp.single 2 n a` belongs to `(natSuccMul 𝕜).domain`. -/
theorem single_mem_natSuccMul_domain (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (a : 𝕜) :
    lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n a ∈ (natSuccMul 𝕜).domain := by
  rw [mem_natSuccMul_domain]
  have hfun : (fun m : ℕ ↦ ((m : 𝕜) + 1) * lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n a m) =
      ⇑(lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (((n : 𝕜) + 1) * a)) := by
    ext m
    by_cases hm : m = n
    · subst hm
      simp
    · rw [lp.single_apply_ne _ _ _ hm, lp.single_apply_ne _ _ _ hm, mul_zero]
  rw [hfun]
  exact lp.memℓp _

/-- On a basis vector `lp.single 2 n a`, `natSuccMul 𝕜` scales by `n + 1`. -/
theorem natSuccMul_single (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (a : 𝕜) :
    natSuccMul 𝕜 ⟨lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n a,
      single_mem_natSuccMul_domain 𝕜 n a⟩ =
      lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (((n : 𝕜) + 1) * a) := by
  refine lp.ext (funext fun m ↦ ?_)
  rw [natSuccMul_apply]
  by_cases hm : m = n
  · subst hm
    simp
  · change ((m : 𝕜) + 1) * lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n a m =
      lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (((n : 𝕜) + 1) * a) m
    rw [lp.single_apply_ne _ _ _ hm, lp.single_apply_ne _ _ _ hm, mul_zero]

/-- The domain of `natSuccMul 𝕜` is dense in `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem dense_natSuccMul_domain (𝕜 : Type*) [RCLike 𝕜] :
    Dense ((natSuccMul 𝕜).domain : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
  rw [Metric.dense_iff]
  intro x r hr
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hsum : HasSum (fun n : ℕ ↦ lp.single 2 n (x n)) x := lp.hasSum_single hp x
  rw [HasSum, Metric.tendsto_nhds] at hsum
  obtain ⟨s, hs⟩ := (hsum r hr).exists
  refine ⟨∑ n ∈ s, lp.single 2 n (x n), hs, ?_⟩
  exact Submodule.sum_mem _ fun n _ ↦ single_mem_natSuccMul_domain 𝕜 n (x n)

/-- The geometric probability measure on `ℕ` giving mass `2 ^ (-(n + 1))` to each `n : ℕ`. -/
def geomNatMeasure : Measure ℕ :=
  Measure.sum (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) • Measure.dirac n)

/-- Unfolding lemma for `PaperLib.LinearPMap.geomNatMeasure`. -/
theorem geomNatMeasure_def :
    geomNatMeasure =
      Measure.sum (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) • Measure.dirac n) := by
  rfl

private lemma geom_half_succ_nonneg (n : ℕ) : 0 ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
  positivity

private lemma summable_geom_half_succ : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) :=
  (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective Nat.succ_injective

private lemma tsum_geom_half_succ : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) = 1 := by
  have h0 : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n) = 2 := by
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  have h1 : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) = (2 : ℝ)⁻¹ * ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n := by
    simp_rw [pow_succ', tsum_mul_left]
  rw [h1, h0]
  norm_num

/-- `PaperLib.LinearPMap.geomNatMeasure` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_geomNatMeasure : IsProbabilityMeasure geomNatMeasure := by
  refine ⟨?_⟩
  rw [geomNatMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg geom_half_succ_nonneg summable_geom_half_succ,
    tsum_geom_half_succ, ENNReal.ofReal_one]

/-- Integrability with respect to `geomNatMeasure` is summability against `(2 : ℝ)⁻¹ ^ (n + 1)`. -/
theorem integrable_geomNatMeasure_iff {G : Type*} [NormedAddCommGroup G] (f : ℕ → G) :
    Integrable f geomNatMeasure ↔ Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * ‖f n‖) := by
  rw [geomNatMeasure_def,
    integrable_sum_dirac_iff (x := fun n : ℕ ↦ n) (fun _ ↦ ENNReal.ofReal_ne_top)]
  refine summable_congr fun n ↦ ?_
  rw [ENNReal.toReal_ofReal (geom_half_succ_nonneg n)]

/-- The Bochner integral with respect to `geomNatMeasure` equals the geometric series `tsum`. -/
theorem integral_geomNatMeasure_eq_tsum {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {f : ℕ → G} (hf : Integrable f geomNatMeasure) :
    ∫ n, f n ∂geomNatMeasure = ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) • f n := by
  have hsum : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * ‖f n‖) :=
    (integrable_geomNatMeasure_iff f).mp hf
  have hsum' : Summable (fun n : ℕ ↦
      (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1))).toReal * ‖f n‖) := by
    refine hsum.congr fun n ↦ ?_
    rw [ENNReal.toReal_ofReal (geom_half_succ_nonneg n)]
  rw [geomNatMeasure_def,
    integral_sum_dirac_eq_tsum (x := fun n : ℕ ↦ n) (fun _ ↦ ENNReal.ofReal_ne_top) hsum']
  refine tsum_congr fun n ↦ ?_
  rw [ENNReal.toReal_ofReal (geom_half_succ_nonneg n)]

private lemma eval_integral_geomNatMeasure_single (𝕜 : Type*) [RCLike 𝕜] (a : ℕ → 𝕜)
    (ha : Integrable (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (a n)) geomNatMeasure)
    (k : ℕ) :
    (∫ n, lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (a n) ∂geomNatMeasure) k =
      (2 : ℝ)⁻¹ ^ (k + 1) • a k := by
  have heval : (∫ n, lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (a n) ∂geomNatMeasure) k =
      ∫ n, (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 k)
        (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (a n)) ∂geomNatMeasure := by
    change lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 k
      (∫ n, lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (a n) ∂geomNatMeasure) = _
    exact ((lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 k).integral_comp_comm ha).symm
  rw [heval, integral_geomNatMeasure_eq_tsum
    ((lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 k).integrable_comp ha)]
  rw [tsum_eq_single k]
  · change (2 : ℝ)⁻¹ ^ (k + 1) • lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k (a k) k = _
    rw [lp.single_apply_self]
  · intro n hn
    change (2 : ℝ)⁻¹ ^ (n + 1) • lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (a n) k = 0
    rw [lp.single_apply_ne _ _ _ hn.symm, smul_zero]

/-- **Positive infinite-dimensional witness for Hille's theorem.** On `lp (fun _ : ℕ ↦ 𝕜) 2`
with `[RCLike 𝕜]` and the geometric probability measure `geomNatMeasure`, the everywhere-in-domain
sequence `g n = lp.single 2 n (((n : 𝕜) + 1)⁻¹)` satisfies `Integrable g` and `Integrable (T ∘ g)`,
its integral `∫ g` lies in `(natSuccMul 𝕜).domain` with `k`-th coordinate `(2⁻¹)^(k+1) • (k+1)⁻¹`
(non-finitely-supported), and `(natSuccMul 𝕜) (∫ g) = ∫ (natSuccMul 𝕜 ∘ g)` with `k`-th coordinate
`(2⁻¹)^(k+1)`. -/
private theorem hille_natSuccMul_positive_witness (𝕜 : Type*) [RCLike 𝕜] :
    let g : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 :=
      fun n ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (((n : 𝕜) + 1)⁻¹)
    let hg_mem : ∀ n, g n ∈ (natSuccMul 𝕜).domain :=
      fun n ↦ single_mem_natSuccMul_domain 𝕜 n (((n : 𝕜) + 1)⁻¹)
    Integrable g geomNatMeasure ∧
      Integrable (fun n ↦ natSuccMul 𝕜 ⟨g n, hg_mem n⟩) geomNatMeasure ∧
      ∃ h_int : (∫ n, g n ∂geomNatMeasure) ∈ (natSuccMul 𝕜).domain,
        natSuccMul 𝕜 ⟨∫ n, g n ∂geomNatMeasure, h_int⟩ =
          ∫ n, natSuccMul 𝕜 ⟨g n, hg_mem n⟩ ∂geomNatMeasure ∧
        (∀ k : ℕ, (∫ n, g n ∂geomNatMeasure) k = (2 : ℝ)⁻¹ ^ (k + 1) • ((k : 𝕜) + 1)⁻¹) ∧
        (∀ k : ℕ,
          (natSuccMul 𝕜 ⟨∫ n, g n ∂geomNatMeasure, h_int⟩) k =
            (2 : ℝ)⁻¹ ^ (k + 1) • (1 : 𝕜)) := by
  intro g hg_mem
  have hnorm_le : ∀ n : ℕ, ‖g n‖ ≤ 1 := by
    intro n
    rw [lp.norm_single (by norm_num)]
    have hnat : ((n : 𝕜) + 1) = (((n + 1 : ℕ) : ℝ) : 𝕜) := by push_cast; rfl
    rw [norm_inv, hnat, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by norm_cast; omega)
  have hg_int : Integrable g geomNatMeasure := by
    rw [integrable_geomNatMeasure_iff]
    refine summable_geom_half_succ.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    calc
      (2 : ℝ)⁻¹ ^ (n + 1) * ‖g n‖ ≤ (2 : ℝ)⁻¹ ^ (n + 1) * 1 := by
        gcongr
        exact hnorm_le n
      _ = (2 : ℝ)⁻¹ ^ (n + 1) := mul_one _
  have hTg_eq : (fun n ↦ natSuccMul 𝕜 ⟨g n, hg_mem n⟩) =
      fun n ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜) := by
    ext n m
    rw [natSuccMul_single]
    have hne : ((n : 𝕜) + 1) ≠ 0 := by
      have hnat : ((n : 𝕜) + 1) = (((n + 1 : ℕ) : ℝ) : 𝕜) := by push_cast; rfl
      rw [hnat, ne_eq, RCLike.ofReal_eq_zero]
      positivity
    rw [mul_inv_cancel₀ hne]
  have hTg_int : Integrable (fun n ↦ natSuccMul 𝕜 ⟨g n, hg_mem n⟩) geomNatMeasure := by
    rw [hTg_eq, integrable_geomNatMeasure_iff]
    refine summable_geom_half_succ.congr fun n ↦ ?_
    rw [lp.norm_single (by norm_num), norm_one, mul_one]
  have hmem : (∫ n, g n ∂geomNatMeasure) ∈ (natSuccMul 𝕜).domain :=
    IsClosed.hille_integral_mem_domain (isClosed_natSuccMul 𝕜) hg_mem hg_int hTg_int
  have heq : natSuccMul 𝕜 ⟨∫ n, g n ∂geomNatMeasure, hmem⟩ =
      ∫ n, natSuccMul 𝕜 ⟨g n, hg_mem n⟩ ∂geomNatMeasure :=
    IsClosed.hille_integral_eq (isClosed_natSuccMul 𝕜) hg_mem hg_int hTg_int
  refine ⟨hg_int, hTg_int, hmem, heq, ?_, ?_⟩
  · intro k
    exact eval_integral_geomNatMeasure_single 𝕜 (fun n ↦ ((n : 𝕜) + 1)⁻¹) hg_int k
  · intro k
    rw [heq]
    have hTg_int' : Integrable (fun n ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜))
        geomNatMeasure := hTg_eq ▸ hTg_int
    simpa only [hTg_eq] using
      eval_integral_geomNatMeasure_single 𝕜 (fun _ ↦ (1 : 𝕜)) hTg_int' k

/-- **Sharpness witness for integrability of `A ∘ g`.** For `natSuccMul ℝ` on
`lp (fun _ : ℕ ↦ ℝ) 2` and `geomNatMeasure`, the unit-norm sequence
`g n = lp.single 2 (2 ^ n) 1` lies everywhere in `(natSuccMul ℝ).domain` and is Bochner
integrable, yet `(∫ n, g n ∂geomNatMeasure) ∉ (natSuccMul ℝ).domain` and `natSuccMul ℝ ∘ g`
fails to be Bochner integrable. -/
private theorem hille_natSuccMul_sharpness_witness :
    let g : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 (2 ^ n) 1
    let hg_mem : ∀ n, g n ∈ (natSuccMul ℝ).domain :=
      fun n ↦ single_mem_natSuccMul_domain ℝ (2 ^ n) 1
    Integrable g geomNatMeasure ∧
      (∀ n, ‖g n‖ = 1) ∧
      ¬ Integrable (fun n ↦ natSuccMul ℝ ⟨g n, hg_mem n⟩) geomNatMeasure ∧
      (∫ n, g n ∂geomNatMeasure) ∉ (natSuccMul ℝ).domain := by
  intro g hg_mem
  have hg_int : Integrable g geomNatMeasure := by
    rw [integrable_geomNatMeasure_iff]
    refine summable_geom_half_succ.congr fun n ↦ ?_
    rw [lp.norm_single (by norm_num), norm_one, mul_one]
  have hTg_not_int : ¬ Integrable (fun n ↦ natSuccMul ℝ ⟨g n, hg_mem n⟩) geomNatMeasure := by
    rw [integrable_geomNatMeasure_iff]
    intro hs
    have hlim := hs.tendsto_cofinite_zero
    have hge : ∀ n : ℕ, (2 : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ ^ (n + 1) * ‖natSuccMul ℝ ⟨g n, hg_mem n⟩‖ := by
      intro n
      rw [natSuccMul_single, lp.norm_single (by norm_num), mul_one,
        Real.norm_of_nonneg (by positivity), pow_succ', mul_assoc]
      have hpow : 1 ≤ (2 : ℝ)⁻¹ ^ n * ((2 ^ n : ℕ) + 1 : ℝ) := by
        have hmul : (2 : ℝ)⁻¹ ^ n * (2 ^ n : ℕ) = 1 := by
          push_cast
          rw [← mul_pow]
          simp
        linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity]
      calc
        (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ n * ((2 ^ n : ℕ) + 1 : ℝ)) := by gcongr
    have hev : ∀ᶠ n in Filter.cofinite, (2 : ℝ)⁻¹ ^ (n + 1) * ‖natSuccMul ℝ ⟨g n, hg_mem n⟩‖ <
        (2 : ℝ)⁻¹ :=
      hlim.eventually (gt_mem_nhds (by positivity))
    obtain ⟨n, hn⟩ := hev.exists
    linarith [hge n]
  have hpow_inj : Function.Injective (fun n : ℕ ↦ (2 : ℕ) ^ n) :=
    (pow_right_strictMono₀ (by norm_num : 1 < 2)).injective
  have heval_pow : ∀ k : ℕ, (∫ n, g n ∂geomNatMeasure) (2 ^ k) = (2 : ℝ)⁻¹ ^ (k + 1) := by
    intro k
    have heval : (∫ n, g n ∂geomNatMeasure) (2 ^ k) =
        ∫ n, (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (2 ^ k)) (g n) ∂geomNatMeasure := by
      change lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (2 ^ k) (∫ n, g n ∂geomNatMeasure) = _
      exact ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (2 ^ k)).integral_comp_comm hg_int).symm
    rw [heval, integral_geomNatMeasure_eq_tsum
      ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (2 ^ k)).integrable_comp hg_int)]
    rw [tsum_eq_single k]
    · change (2 : ℝ)⁻¹ ^ (k + 1) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 (2 ^ k) (1 : ℝ) (2 ^ k) = _
      rw [lp.single_apply_self, smul_eq_mul, mul_one]
    · intro n hn
      have hne : (2 : ℕ) ^ k ≠ (2 : ℕ) ^ n := hpow_inj.ne hn.symm
      change (2 : ℝ)⁻¹ ^ (n + 1) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 (2 ^ n) (1 : ℝ) (2 ^ k) = 0
      rw [lp.single_apply_ne _ _ _ hne, smul_zero]
  have hnot_dom : (∫ n, g n ∂geomNatMeasure) ∉ (natSuccMul ℝ).domain := by
    rw [mem_natSuccMul_domain, memℓp_gen_iff (by norm_num)]
    intro hs
    have htoReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [htoReal] at hs
    have hcomp : Summable (fun k : ℕ ↦
        ‖(((2 ^ k : ℕ) : ℝ) + 1) * (∫ n, g n ∂geomNatMeasure) (2 ^ k)‖ ^ (2 : ℝ)) :=
      hs.comp_injective hpow_inj
    have hlim := hcomp.tendsto_cofinite_zero
    have hge : ∀ k : ℕ, (2 : ℝ)⁻¹ ^ (2 : ℝ) ≤
        ‖(((2 ^ k : ℕ) : ℝ) + 1) * (∫ n, g n ∂geomNatMeasure) (2 ^ k)‖ ^ (2 : ℝ) := by
      intro k
      rw [heval_pow k]
      have hnonneg : 0 ≤ (((2 ^ k : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
      rw [Real.norm_of_nonneg hnonneg]
      have hhalf : (2 : ℝ)⁻¹ ≤ (((2 ^ k : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1) := by
        rw [pow_succ', ← mul_assoc]
        have hmul : 1 ≤ (((2 ^ k : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k := by
          have hprod : ((2 ^ k : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k = 1 := by
            push_cast
            rw [← mul_pow]
            simp
          linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k by positivity]
        nlinarith
      exact Real.rpow_le_rpow (by positivity) hhalf (by positivity)
    have hev : ∀ᶠ k in Filter.cofinite,
        ‖(((2 ^ k : ℕ) : ℝ) + 1) * (∫ n, g n ∂geomNatMeasure) (2 ^ k)‖ ^ (2 : ℝ) <
          (2 : ℝ)⁻¹ ^ (2 : ℝ) :=
      hlim.eventually (gt_mem_nhds (by positivity))
    obtain ⟨k, hk⟩ := hev.exists
    linarith [hge k]
  refine ⟨hg_int, fun n ↦ ?_, hTg_not_int, hnot_dom⟩
  rw [lp.norm_single (by norm_num), norm_one]

/-- The integrability hypothesis on `A ∘ g` in Hille's theorem cannot be dropped, even for a
closed operator on a real Hilbert space, a probability measure on `ℕ`, and a bounded function `g`
taking values everywhere in `A.domain`. -/
theorem not_forall_isClosed_integral_mem_domain_without_image_integrable :
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (A : E →ₗ.[ℝ] E), A.IsClosed →
        ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
          (g : α → E), (∀ a, g a ∈ A.domain) → Integrable g μ →
          (∫ a, g a ∂μ) ∈ A.domain) := by
  intro hforall
  have hprob := isProbabilityMeasure_geomNatMeasure
  obtain ⟨hg_int, -, -, hnot_dom⟩ := hille_natSuccMul_sharpness_witness
  exact hnot_dom (hforall (lp (fun _ : ℕ ↦ ℝ) 2) (natSuccMul ℝ) (isClosed_natSuccMul ℝ)
    ℕ geomNatMeasure (fun n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 (2 ^ n) 1)
    (fun n ↦ single_mem_natSuccMul_domain ℝ (2 ^ n) 1) hg_int)

/-- The closedness hypothesis `A.IsClosed` in Hille's theorem cannot be dropped, even when `A`
is the identity operator restricted to finitely supported sequences in `ℓ²(ℕ, ℝ)` and both `g`
and `A ∘ g` are Bochner integrable with respect to `geomNatMeasure`. -/
theorem not_forall_integral_mem_domain_without_isClosed :
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (A : E →ₗ.[ℝ] E)
        (α : Type) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
        (g : α → E) (hg_mem : ∀ a, g a ∈ A.domain),
        Integrable g μ → Integrable (fun a ↦ A ⟨g a, hg_mem a⟩) μ →
        (∫ a, g a ∂μ) ∈ A.domain) := by
  intro hforall
  let S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    { carrier := { x | Set.Finite { n : ℕ | x n ≠ 0 } }
      zero_mem' := by simp
      add_mem' {x y} hx hy := by
        refine (hx.union hy).subset fun n hn ↦ ?_
        simp only [Set.mem_union, Set.mem_ofPred_eq, FunLike.coe_add, Pi.add_apply] at hn ⊢
        by_contra hboth
        push Not at hboth
        exact hn (by simp [hboth.1, hboth.2])
      smul_mem' c x hx := by
        refine hx.subset fun n hn ↦ ?_
        simp only [Set.mem_ofPred_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hn ⊢
        exact right_ne_zero_of_mul hn }
  let A : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := LinearMap.id.toPMap S
  let g : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1
  have hg_mem : ∀ n, g n ∈ A.domain := by
    intro n
    change Set.Finite { m : ℕ | lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) m ≠ 0 }
    refine (Set.finite_singleton n).subset fun m hm ↦ ?_
    by_contra hmn
    exact hm (lp.single_apply_ne _ _ _ hmn)
  have hg_int : Integrable g geomNatMeasure := by
    rw [integrable_geomNatMeasure_iff]
    refine summable_geom_half_succ.congr fun n ↦ ?_
    rw [lp.norm_single (by norm_num), norm_one, mul_one]
  have hAg_int : Integrable (fun n ↦ A ⟨g n, hg_mem n⟩) geomNatMeasure := by
    simpa [A] using hg_int
  have hprob := isProbabilityMeasure_geomNatMeasure
  have hint_mem : (∫ n, g n ∂geomNatMeasure) ∈ A.domain :=
    hforall (lp (fun _ : ℕ ↦ ℝ) 2) A ℕ geomNatMeasure g hg_mem hg_int hAg_int
  have hint_fin : Set.Finite { k : ℕ | (∫ n, g n ∂geomNatMeasure) k ≠ 0 } := hint_mem
  have heval : ∀ k : ℕ, (∫ n, g n ∂geomNatMeasure) k = (2 : ℝ)⁻¹ ^ (k + 1) := fun k ↦ by
    simpa [g] using eval_integral_geomNatMeasure_single ℝ (fun _ ↦ (1 : ℝ)) hg_int k
  have huniv : { k : ℕ | (∫ n, g n ∂geomNatMeasure) k ≠ 0 } = Set.univ := by
    ext k
    simp [heval k]
  rw [huniv] at hint_fin
  exact Set.infinite_univ hint_fin

end Witnesses

end PaperLib.LinearPMap

end
