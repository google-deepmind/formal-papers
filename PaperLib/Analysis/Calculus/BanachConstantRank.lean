module

public import PaperLib.Analysis.Calculus.BanachRank
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Extensions of the Infinite-Dimensional Banach Constant-Rank and Lyusternik Theorems

Building directly on `PaperLib.Analysis.Calculus.BanachRank` (`Calculus.complProdEquiv`,
`Calculus.complProjFst`, `Calculus.exists_rank_theorem_charts_of_range_disjoint`, and
`Calculus.lyusternik_tangent_and_distance_of_hasStrictFDerivAt`), this module establishes five
reusable extensions in arbitrary real Banach spaces:

1. **Complemented-splitting generalized inverses** (`Calculus.exists_pseudoInverse_of_isCompl`):
   every continuous linear operator `L : E →L[ℝ] Y` with closed complemented kernel `E = E₁ ⊕ ker L`
   and closed complemented range `Y = range L ⊕ Y₂` admits a continuous linear generalized inverse
   `T : Y →L[ℝ] E` with `L ∘ T ∘ L = L`, `T ∘ L ∘ T = T`, range `E₁`, and kernel `Y₂`.
2. **Blot's continuous-family constant-rank equivalence**
   (`Calculus.eventually_disjoint_range_iff_bijective_restrict_of_continuousAt`):
   extends `Calculus.eventually_restrict_bijective_iff_range_disjoint` from Fréchet derivatives of
   `C^1` maps to arbitrary operator families `A : X → E →L[ℝ] Y` continuous at `x₀`.
3. **Local `C^r` functional dependence from constant rank**
   (`Calculus.exists_functional_dependence_of_constant_rank`):
   under the constant-rank hypotheses, `f` factors locally as `f x = H (complProjFst ... (f x))`
   for a `C^r` map `H : range Df(x₀) → Y` on an open neighborhood of `complProjFst ... (f x₀)`.
4. **Lyusternik feasible-curve theorem** (`Calculus.lyusternik_curve_of_mem_ker`):
   without assuming `ker Df(x₀)` is complemented, every `d ∈ ker Df(x₀)` for a map with surjective
   derivative continuous at `x₀` admits a `o(t)` remainder `r(t)` with `f (x₀ + t • d + r t) = f x₀`
   on `[0, ε)`.
5. **Blot's rank-theorem Lagrange multiplier rule** (`Calculus.blot_lagrange_multiplier`,
   Blot 2020, Theorem 4.1) and an infinite-dimensional nonlinear constant-rank witness on
   `ℓ²(ℕ, ℝ)` (`Calculus.exists_lp_two_constant_rank_witness`).

## Main declarations

- `Calculus.exists_pseudoInverse_of_isCompl`,
  `Calculus.eventually_disjoint_range_iff_bijective_restrict_of_continuousAt`,
  `Calculus.exists_functional_dependence_of_constant_rank`,
  `Calculus.lyusternik_curve_of_mem_ker`,
  `Calculus.blot_lagrange_multiplier`,
  `Calculus.exists_lp_two_constant_rank_witness`.

## References

* Ewa M. Bednarczuk, Krzysztof W. Leśniewski, Krzysztof E. Rutkowski, *Abadie condition for
  infinite programming problems under Relaxed Constant Rank Constraint Qualification Plus*,
  arXiv:2112.07460 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped ContDiff NNReal Topology lp

namespace Calculus

/-! ### Part 1: Complemented-Splitting Pseudo-Inverse and Continuous-Family Equivalence -/

section PseudoInverse

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Complemented-splitting generalized inverse**: if `L : E →L[ℝ] Y` between real Banach spaces
has kernel `ker L` complemented by a closed subspace `E₁` and closed range `range L` complemented
by a closed subspace `Y₂`, then `L` admits a continuous linear generalized inverse `T : Y →L[ℝ] E`
satisfying `L ∘ T ∘ L = L`, `T ∘ L ∘ T = T`, range `E₁`, and kernel `Y₂`. -/
theorem exists_pseudoInverse_of_isCompl (L : E →L[ℝ] Y)
    {E₁ : Submodule ℝ E} (hE : IsCompl E₁ (LinearMap.ker L.toLinearMap))
    (hE₁ : IsClosed (E₁ : Set E))
    {Y₂ : Submodule ℝ Y} (hY : IsCompl (LinearMap.range L.toLinearMap) Y₂)
    (hY₁ : IsClosed ((LinearMap.range L.toLinearMap) : Set Y))
    (hY₂ : IsClosed (Y₂ : Set Y)) :
    ∃ T : Y →L[ℝ] E,
      L ∘L T ∘L L = L ∧ T ∘L L ∘L T = T ∧
      (∀ y : Y, T y ∈ E₁) ∧ (∀ x ∈ E₁, T (L x) = x) ∧
      (∀ y : Y, L (T y) ∈ LinearMap.range L.toLinearMap) ∧
      (∀ y ∈ LinearMap.range L.toLinearMap, L (T y) = y) ∧
      (∀ y ∈ Y₂, T y = 0) ∧
      (∀ y : Y, y - L (T y) ∈ Y₂) := by
  have : CompleteSpace E₁ := hE₁.completeSpace_coe
  have : CompleteSpace (LinearMap.range L.toLinearMap) := hY₁.completeSpace_coe
  let Lres : E₁ →L[ℝ] LinearMap.range L.toLinearMap :=
    (L.comp E₁.subtypeL).codRestrict (LinearMap.range L.toLinearMap) fun x ↦
      LinearMap.mem_range_self L.toLinearMap (x : E)
  have hLres_inj : Injective Lres := by
    intro x₁ x₂ h
    have h0 : L ((x₁ : E) - (x₂ : E)) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val h)
    have hmem : (x₁ : E) - (x₂ : E) ∈ E₁ ⊓ LinearMap.ker L.toLinearMap :=
      ⟨E₁.sub_mem x₁.property x₂.property, h0⟩
    rw [hE.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext (sub_eq_zero.mp hmem)
  have hLres_surj : Surjective Lres := by
    rintro ⟨y, x, rfl⟩
    have hmem : x ∈ E₁ ⊔ LinearMap.ker L.toLinearMap := by rw [hE.sup_eq_top]; trivial
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hmem
    refine ⟨⟨x₁, hx₁⟩, Subtype.ext ?_⟩
    have hLx₂ : L x₂ = 0 := LinearMap.mem_ker.mp hx₂
    change L x₁ = L (x₁ + x₂)
    rw [map_add, hLx₂, add_zero]
  let eL : E₁ ≃L[ℝ] LinearMap.range L.toLinearMap :=
    ContinuousLinearEquiv.ofBijective Lres
      (LinearMap.ker_eq_bot.mpr hLres_inj) (LinearMap.range_eq_top.mpr hLres_surj)
  let πY : Y →L[ℝ] LinearMap.range L.toLinearMap := complProjFst hY hY₁ hY₂
  let T : Y →L[ℝ] E := E₁.subtypeL.comp (eL.symm.toContinuousLinearMap.comp πY)
  have hLT_apply : ∀ y : Y, L (T y) = (πY y : Y) := fun y ↦
    congrArg Subtype.val (eL.apply_symm_apply (πY y))
  have hT_mem : ∀ y : Y, T y ∈ E₁ := fun y ↦ (eL.symm (πY y)).property
  have hTL_eq : ∀ x ∈ E₁, T (L x) = x := fun x hx ↦ by
    have hπ : πY (L x) = eL ⟨x, hx⟩ :=
      complProjFst_coe hY hY₁ hY₂ (eL ⟨x, hx⟩)
    change (eL.symm (πY (L x)) : E) = x
    rw [hπ, eL.symm_apply_apply]
  refine ⟨T, ?_, ?_, hT_mem, hTL_eq,
    fun y ↦ by rw [hLT_apply]; exact (πY y).property,
    fun y hy ↦ by rw [hLT_apply]; exact complProjFst_of_mem hY hY₁ hY₂ hy,
    fun y hy ↦ by
      change (eL.symm (πY y) : E) = 0
      rw [complProjFst_of_mem_snd hY hY₁ hY₂ hy, map_zero, ZeroMemClass.coe_zero],
    fun y ↦ by
      rw [hLT_apply]
      have hsum := complProjFst_add_complProjSnd hY hY₁ hY₂ y
      have hsub : y - (πY y : Y) = (complProjSnd hY hY₁ hY₂ y : Y) := by
        exact sub_eq_of_eq_add' hsum.symm
      rw [hsub]
      exact (complProjSnd hY hY₁ hY₂ y).property⟩
  · ext x
    simp only [ContinuousLinearMap.comp_apply, hLT_apply]
    exact complProjFst_of_mem hY hY₁ hY₂ (LinearMap.mem_range_self L.toLinearMap x)
  · ext y
    simp only [ContinuousLinearMap.comp_apply]
    exact hTL_eq (T y) (hT_mem y)

/-- **Blot's Proposition 1 (general continuous-family form)**: if `A : X → E →L[ℝ] Y` is continuous
at `x₀` and `A x₀` has split kernel `E = E₁ ⊕ ker (A x₀)` and closed split range
`Y = range (A x₀) ⊕ Y₂`, then eventually near `x₀` the transversality condition
`range (A x) ⊓ Y₂ = ⊥` is equivalent to `A x|_{E₁}` mapping `E₁` bijectively onto
`range (A x)`. -/
theorem eventually_disjoint_range_iff_bijective_restrict_of_continuousAt {X : Type*}
    [TopologicalSpace X] {A : X → E →L[ℝ] Y} {x₀ : X} (hA : ContinuousAt A x₀)
    {E₁ : Submodule ℝ E} (hE : IsCompl E₁ (LinearMap.ker (A x₀).toLinearMap))
    (hE₁ : IsClosed (E₁ : Set E))
    {Y₂ : Submodule ℝ Y} (hY : IsCompl (LinearMap.range (A x₀).toLinearMap) Y₂)
    (hY₁ : IsClosed ((LinearMap.range (A x₀).toLinearMap) : Set Y))
    (hY₂ : IsClosed (Y₂ : Set Y)) :
    ∀ᶠ x in 𝓝 x₀,
      (LinearMap.range (A x).toLinearMap ⊓ Y₂ = ⊥) ↔
        (Injective ((A x).comp E₁.subtypeL) ∧
          LinearMap.range ((A x).comp E₁.subtypeL).toLinearMap =
            LinearMap.range (A x).toLinearMap) := by
  obtain ⟨T, -, -, hT_mem, hTL_eq, -, -, hTY₂, hsubY₂⟩ :=
    exists_pseudoInverse_of_isCompl (A x₀) hE hE₁ hY hY₁ hY₂
  have : CompleteSpace E₁ := hE₁.completeSpace_coe
  let P_E : E →L[ℝ] E₁ := complProjFst hE hE₁ (A x₀).isClosed_ker
  let B : X → E₁ →L[ℝ] E₁ := fun x ↦ (P_E.comp T).comp ((A x).comp E₁.subtypeL)
  have hB_cont : ContinuousAt B x₀ :=
    ContinuousAt.clm_comp continuousAt_const (ContinuousAt.clm_comp hA continuousAt_const)
  have hB₀ : B x₀ = ((1 : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁) := by
    ext ⟨e₁, he₁⟩
    change (P_E (T (A x₀ e₁)) : E) = e₁
    rw [hTL_eq e₁ he₁, complProjFst_of_mem hE hE₁ (A x₀).isClosed_ker he₁]
  have hmem_unit : {f : E₁ →L[ℝ] E₁ | IsUnit f} ∈ 𝓝 (B x₀) := by
    rw [hB₀]
    exact Units.nhds (1 : (E₁ →L[ℝ] E₁)ˣ)
  filter_upwards [hB_cont.preimage_mem_nhds hmem_unit] with x hx
  obtain ⟨u, hu⟩ := hx
  have hBx_bij : Bijective (B x) := by
    rw [← hu]
    refine ⟨fun a b h ↦ ?_, fun b ↦ ⟨((u⁻¹ : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁) b, ?_⟩⟩
    · have h1 := congrArg (fun f : E₁ →L[ℝ] E₁ ↦ f a) u.inv_mul
      have h2 := congrArg (fun f : E₁ →L[ℝ] E₁ ↦ f b) u.inv_mul
      have h' := congrArg ((u⁻¹ : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁) h
      change ((u⁻¹ : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁)
        (((u : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁) a) = a at h1
      change ((u⁻¹ : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁)
        (((u : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁) b) = b at h2
      rw [← h1, ← h2, h']
    · exact congrArg (fun f : E₁ →L[ℝ] E₁ ↦ f b) u.mul_inv
  have hAx_inj : Injective ((A x).comp E₁.subtypeL) := fun a b hab ↦
    hBx_bij.1 (by
      change P_E (T (((A x).comp E₁.subtypeL) a)) = P_E (T (((A x).comp E₁.subtypeL) b))
      rw [hab])
  constructor
  · intro hdisj
    refine ⟨hAx_inj, le_antisymm (by rintro y ⟨e₁, rfl⟩; exact ⟨(e₁ : E), rfl⟩) ?_⟩
    rintro y ⟨e, rfl⟩
    obtain ⟨e₁, he₁⟩ := hBx_bij.2 (P_E (T (A x e)))
    have hT_eq : T (A x (e₁ : E)) = T (A x e) := by
      have h1 : (P_E (T (A x (e₁ : E))) : E) = T (A x (e₁ : E)) :=
        complProjFst_of_mem hE hE₁ (A x₀).isClosed_ker (hT_mem _)
      have h2 : (P_E (T (A x e)) : E) = T (A x e) :=
        complProjFst_of_mem hE hE₁ (A x₀).isClosed_ker (hT_mem _)
      rw [← h1, ← h2]
      exact congrArg Subtype.val he₁
    have hdiffY₂ : A x e - A x (e₁ : E) ∈ Y₂ := by
      have h0 : A x₀ (T (A x e - A x (e₁ : E))) = 0 := by
        rw [map_sub, hT_eq, sub_self, map_zero]
      have := hsubY₂ (A x e - A x (e₁ : E))
      rwa [h0, sub_zero] at this
    have hdiff_range : A x e - A x (e₁ : E) ∈ LinearMap.range (A x).toLinearMap :=
      ⟨e - (e₁ : E), map_sub (A x) e (e₁ : E)⟩
    have hmem_bot : A x e - A x (e₁ : E) ∈ LinearMap.range (A x).toLinearMap ⊓ Y₂ :=
      ⟨hdiff_range, hdiffY₂⟩
    rw [hdisj, Submodule.mem_bot] at hmem_bot
    exact ⟨e₁, (sub_eq_zero.mp hmem_bot).symm⟩
  · intro ⟨_, hrange⟩
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_inf] at hy
    rw [← hrange] at hy
    obtain ⟨e₁, he₁⟩ := hy.1
    have he₁' : A x (e₁ : E) = y := he₁
    have hBx0 : B x e₁ = 0 := by
      change P_E (T (A x (e₁ : E))) = 0
      rw [he₁', hTY₂ y hy.2, map_zero]
    have he₁0 : e₁ = 0 := hBx_bij.1 (hBx0.trans (map_zero (B x)).symm)
    rw [← he₁', he₁0, ZeroMemClass.coe_zero, map_zero]

/-! ### Part 2: Local `C^r` Functional Dependence from Constant Rank -/

/-- **Local Functional Dependence from Constant Rank**:
under the hypotheses of the Banach Constant Rank Theorem
(`exists_rank_theorem_charts_of_range_disjoint`), for the canonical projection
`πY₁ := complProjFst hY hY₁ hY₂ : Y →L[ℝ] range Df(x₀)` along `Y₂`, there exist open neighborhoods
`W ⊆ range Df(x₀)` of `πY₁ (f x₀)` and `V ⊆ U` of `x₀` and a `C^n` map `H : range Df(x₀) → Y` on
`W` such that `f x = H (πY₁ (f x))` for all `x ∈ V`. -/
theorem exists_functional_dependence_of_constant_rank {n : WithTop ℕ∞} {f : E → Y} {U : Set E}
    {x₀ : E} (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hn : 1 ≤ n)
    {E₁ : Submodule ℝ E} (hE : IsCompl E₁ (LinearMap.ker (fderiv ℝ f x₀).toLinearMap))
    (hE₁ : IsClosed (E₁ : Set E))
    {Y₂ : Submodule ℝ Y} (hY : IsCompl (LinearMap.range (fderiv ℝ f x₀).toLinearMap) Y₂)
    (hY₁ : IsClosed ((LinearMap.range (fderiv ℝ f x₀).toLinearMap) : Set Y))
    (hY₂ : IsClosed (Y₂ : Set Y))
    (hconst : ∀ᶠ x in 𝓝 x₀,
      LinearMap.range ((fderiv ℝ f x).comp E₁.subtypeL).toLinearMap =
        LinearMap.range (fderiv ℝ f x).toLinearMap) :
    let L := fderiv ℝ f x₀
    let Y₁ := LinearMap.range L.toLinearMap
    let πY₁ : Y →L[ℝ] Y₁ := complProjFst hY hY₁ hY₂
    ∃ (W : Set Y₁) (V : Set E) (H : Y₁ → Y),
      IsOpen W ∧ πY₁ (f x₀) ∈ W ∧ IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      MapsTo (fun x ↦ πY₁ (f x)) V W ∧ ContDiffOn ℝ n H W ∧
      ∀ x ∈ V, f x = H (πY₁ (f x)) := by
  intro L Y₁ πY₁
  have hDf_cont : ContinuousAt (fderiv ℝ f) x₀ :=
    ((hf.of_le hn).continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hx₀)
  have hdisj : ∀ᶠ x in 𝓝 x₀, LinearMap.range (fderiv ℝ f x).toLinearMap ⊓ Y₂ = ⊥ := by
    have hiff := eventually_disjoint_range_iff_bijective_restrict_of_continuousAt
      hDf_cont hE hE₁ hY hY₁ hY₂
    have htriv : ∀ᶠ x in 𝓝 x₀, Injective ((fderiv ℝ f x).comp E₁.subtypeL) := by
      -- Obtain injectivity from the local equivalence applied at `x`
      have hE₂cl := (fderiv ℝ f x₀).isClosed_ker
      have hB_inv : ∀ᶠ x in 𝓝 x₀,
          (LinearMap.range ((fderiv ℝ f x).comp E₁.subtypeL).toLinearMap =
            LinearMap.range (fderiv ℝ f x).toLinearMap) →
          Injective ((fderiv ℝ f x).comp E₁.subtypeL) := by
        obtain ⟨T, -, -, -, hTL_eq, -, -, -, -⟩ :=
          exists_pseudoInverse_of_isCompl L hE hE₁ hY hY₁ hY₂
        have : CompleteSpace E₁ := hE₁.completeSpace_coe
        let P_E : E →L[ℝ] E₁ := complProjFst hE hE₁ hE₂cl
        let B : E → E₁ →L[ℝ] E₁ := fun x ↦ (P_E.comp T).comp ((fderiv ℝ f x).comp E₁.subtypeL)
        have hB_cont : ContinuousAt B x₀ :=
          ContinuousAt.clm_comp continuousAt_const
            (ContinuousAt.clm_comp hDf_cont continuousAt_const)
        have hB₀ : B x₀ = ((1 : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁) := by
          ext ⟨e₁, he₁⟩
          change (P_E (T (L e₁)) : E) = e₁
          rw [hTL_eq e₁ he₁, complProjFst_of_mem hE hE₁ hE₂cl he₁]
        have hmem_unit : {g : E₁ →L[ℝ] E₁ | IsUnit g} ∈ 𝓝 (B x₀) := by
          rw [hB₀]; exact Units.nhds (1 : (E₁ →L[ℝ] E₁)ˣ)
        filter_upwards [hB_cont.preimage_mem_nhds hmem_unit] with x ⟨u, hu⟩ _ a b hab
        have hBa : B x a = B x b := by
          change P_E (T (((fderiv ℝ f x).comp E₁.subtypeL) a)) =
            P_E (T (((fderiv ℝ f x).comp E₁.subtypeL) b))
          rw [hab]
        rw [← hu] at hBa
        have h1 := congrArg (fun g : E₁ →L[ℝ] E₁ ↦ g a) u.inv_mul
        have h2 := congrArg (fun g : E₁ →L[ℝ] E₁ ↦ g b) u.inv_mul
        have h' := congrArg ((u⁻¹ : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁) hBa
        change ((u⁻¹ : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁)
          (((u : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁) a) = a at h1
        change ((u⁻¹ : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁)
          (((u : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁) b) = b at h2
        rw [← h1, ← h2, h']
      filter_upwards [hB_inv, hconst] with x h1 h2
      exact h1 h2
    filter_upwards [hiff, htriv, hconst] with x h1 h2 h3
    exact h1.mpr ⟨h2, h3⟩
  obtain ⟨ψ, -, η, hψ_target, hx₀ψ, -, -, hη_C, hrep, hπ₁, -, -, -, -, -, -, -, -, -,
    ⟨r₁, hr₁, r₂, hr₂, hψ_src⟩, hindep⟩ :=
    exists_rank_theorem_charts_of_range_disjoint hn hU hx₀ hf
      hE hE₁ L.isClosed_ker rfl hY hY₁ hY₂ rfl hdisj
  let w₀ : Y₁ := (ψ.symm x₀).1
  let e₀ : LinearMap.ker L.toLinearMap := (ψ.symm x₀).2
  let W : Set Y₁ := Metric.ball w₀ r₁
  let V : Set E := ψ.target
  let H : Y₁ → Y := fun w ↦ (w : Y) + (η (w, e₀) : Y)
  have hw₀_eq : πY₁ (f x₀) = w₀ := by
    have hp₀ : ψ.symm x₀ ∈ ψ.source := ψ.map_target hx₀ψ
    have h1 := hπ₁ (ψ.symm x₀) hp₀
    rwa [ψ.right_inv hx₀ψ] at h1
  have hH_C : ContDiffOn ℝ n H W := by
    have hη_slice : ContDiffOn ℝ n (fun w : Y₁ ↦ η (w, e₀)) W := by
      refine hη_C.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun w hw ↦ ?_
      rw [hψ_src]
      exact ⟨hw, Metric.mem_ball_self hr₂⟩
    exact Y₁.subtypeL.contDiff.contDiffOn.add (Y₂.subtypeL.contDiff.comp_contDiffOn hη_slice)
  refine ⟨W, V, H, Metric.isOpen_ball, hw₀_eq ▸ Metric.mem_ball_self hr₁, ψ.open_target, hx₀ψ,
    hψ_target, ?_, hH_C, ?_⟩
  · intro x hx
    have hpx : ψ.symm x ∈ ψ.source := ψ.map_target hx
    have h1 := hπ₁ (ψ.symm x) hpx
    rw [ψ.right_inv hx] at h1
    change complProjFst hY hY₁ hY₂ (f x) ∈ W
    rw [h1]
    exact (hψ_src ▸ hpx).1
  · intro x hx
    have hpx : ψ.symm x ∈ ψ.source := ψ.map_target hx
    have h1 : πY₁ (f x) = (ψ.symm x).1 := by
      have h := hπ₁ (ψ.symm x) hpx
      rwa [ψ.right_inv hx] at h
    have h2 := hrep (ψ.symm x) hpx
    rw [ψ.right_inv hx] at h2
    have hpe₀ : ((ψ.symm x).1, e₀) ∈ ψ.source := by
      rw [hψ_src]
      exact ⟨(hψ_src ▸ hpx).1, Metric.mem_ball_self hr₂⟩
    have hη_eq : η (ψ.symm x) = η ((ψ.symm x).1, e₀) :=
      hindep (ψ.symm x).1 (ψ.symm x).2 e₀ hpx hpe₀
    rw [h1, h2, hη_eq]

end PseudoInverse

/-! ### Part 3: Lyusternik Curve Theorem and Blot's Lagrange Multiplier Theorem -/

section LyusternikAndBlot

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Lyusternik Feasible-Curve Theorem**:
if `f : X → Y` between real Banach spaces is Fréchet differentiable on a neighborhood `U` of `x₀`
with derivative continuous at `x₀` and `Surjective (fderiv ℝ f x₀)` (without assuming
`ker (fderiv ℝ f x₀)` is complemented), then for every `d ∈ ker (fderiv ℝ f x₀)` there exist
`ε > 0` and a remainder `r : ℝ → X` (`r 0 = 0`, `‖r t‖ / t → 0` as `t → 0⁺`) such that
`x₀ + t • d + r t ∈ U` and `f (x₀ + t • d + r t) = f x₀` for all `t ∈ Set.Ico 0 ε`. -/
theorem lyusternik_curve_of_mem_ker {f : X → Y} {U : Set X} {x₀ d : X} (hU : U ∈ 𝓝 x₀)
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) (hcont : ContinuousAt (fderiv ℝ f) x₀)
    (hsurj : Surjective (fderiv ℝ f x₀)) (hd : fderiv ℝ f x₀ d = 0) :
    ∃ (ε : ℝ) (r : ℝ → X), 0 < ε ∧ r 0 = 0 ∧
      Tendsto (fun t : ℝ ↦ ‖r t‖ / t) (𝓝[>] 0) (𝓝 0) ∧
      ∀ t ∈ Set.Ico 0 ε, x₀ + t • d + r t ∈ U ∧ f (x₀ + t • d + r t) = f x₀ := by
  obtain ⟨U₀, hU₀U, hU₀_open, hx₀U₀⟩ := mem_nhds_iff.mp hU
  have hstrict : HasStrictFDerivAt f (fderiv ℝ f x₀) x₀ :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (eventually_of_mem hU fun x hx ↦ (hf x hx).hasFDerivAt) hcont
  obtain ⟨-, -, U', K, xFun, hU'_open, hx₀U', -, hK, hcorr⟩ :=
    lyusternik_tangent_and_distance_of_hasStrictFDerivAt hU₀_open hx₀U₀ hstrict hsurj
  have hfd : HasFDerivAt f (fderiv ℝ f x₀) x₀ := (hf x₀ (mem_of_mem_nhds hU)).hasFDerivAt
  have hline : Tendsto (fun t : ℝ ↦ x₀ + t • d) (𝓝 0) (𝓝 x₀) := by
    simpa using tendsto_const_nhds.add ((continuous_id.tendsto (0 : ℝ)).smul_const d)
  have hline_U' : ∀ᶠ t : ℝ in 𝓝 0, x₀ + t • d ∈ U' := hline.eventually (hU'_open.mem_nhds hx₀U')
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hline_U'
  let r : ℝ → X := fun t ↦ if t = 0 then 0 else xFun (x₀ + t • d)
  refine ⟨ε, r, hε, by simp [r], ?_, ?_⟩
  · have hderiv_zero : HasDerivAt (fun t : ℝ ↦ f (x₀ + t • d)) 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ x₀ + t • d) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x₀
      have hfd' : HasFDerivAt f (fderiv ℝ f x₀) (x₀ + (0 : ℝ) • d) := by simpa using hfd
      have h2 := hfd'.comp_hasDerivAt 0 h1
      rwa [hd] at h2
    have hslope : Tendsto (fun t : ℝ ↦ ‖f (x₀ + t • d) - f x₀‖ / t) (𝓝[>] 0) (𝓝 0) := by
      have hle_ne : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
      have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_zero).mono_left hle_ne
      have hnorm : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (f (x₀ + t • d) - f x₀)‖) (𝓝[>] 0) (𝓝 0) := by
        simpa using h0.norm
      refine hnorm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, inv_mul_eq_div]
    have hupper : Tendsto (fun t : ℝ ↦ K * (‖f (x₀ + t • d) - f x₀‖ / t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hslope.const_mul K
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact div_nonneg (norm_nonneg _) ht.le
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε)] with t
        (ht : 0 < t) hball_t
      have hmem := hball (by simpa [Real.dist_eq] using Metric.mem_ball.mp hball_t)
      simp only [r, ht.ne', ↓reduceIte]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hcorr _ hmem).2.2 ht.le
  · intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simpa [r] using mem_of_mem_nhds hU
    · have hdist : dist t 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2
      have hmem := hball hdist
      simp only [r, ht0, ↓reduceIte]
      exact ⟨hU₀U (hcorr _ hmem).1, (hcorr _ hmem).2.1⟩

/-- **Blot's Lagrange Multiplier Theorem (Blot 2020, Theorem 4.1)**:
let `x₀` be a local minimizer of `f₀ : E → ℝ` on `{x ∈ E | G x = 0}` where `f₀` is Fréchet
differentiable at `x₀`, `G : E → F` is `C^1` on an open neighborhood `U` of `x₀` with `G x₀ = 0`,
`ker DG(x₀)` is complemented by a closed subspace `E₁`, `range DG(x₀)` is closed and complemented
by a closed subspace `F₂`, and `range DG(x) ∩ F₂ = {0}` on a neighborhood of `x₀`.
Then there exists `lam ∈ StrongDual ℝ F` such that `fderiv ℝ f₀ x₀ = lam.comp (fderiv ℝ G x₀)`. -/
theorem blot_lagrange_multiplier {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f₀ : E → ℝ} {G : E → F} {U : Set E} {x₀ : E}
    (hx₀G : G x₀ = 0)
    (hmin : IsLocalMinOn f₀ {x : E | G x = 0} x₀)
    (hf₀ : DifferentiableAt ℝ f₀ x₀)
    (hG : ContDiffOn ℝ 1 G U) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    {E₁ : Submodule ℝ E} (hE : IsCompl E₁ (LinearMap.ker (fderiv ℝ G x₀).toLinearMap))
    (hE₁ : IsClosed (E₁ : Set E))
    {F₂ : Submodule ℝ F} (hF : IsCompl (LinearMap.range (fderiv ℝ G x₀).toLinearMap) F₂)
    (hF₁ : IsClosed ((LinearMap.range (fderiv ℝ G x₀).toLinearMap) : Set F))
    (hF₂ : IsClosed (F₂ : Set F))
    (hC : ∀ᶠ x in 𝓝 x₀, LinearMap.range (fderiv ℝ G x).toLinearMap ⊓ F₂ = ⊥) :
    ∃ lam : StrongDual ℝ F, fderiv ℝ f₀ x₀ = lam.comp (fderiv ℝ G x₀) := by
  let L := fderiv ℝ G x₀
  have hE₂cl : IsClosed ((LinearMap.ker L.toLinearMap) : Set E) := L.isClosed_ker
  have hker_sub : ∀ v : E, L v = 0 → fderiv ℝ f₀ x₀ v = 0 := by
    have hge : ∀ w : E, L w = 0 → 0 ≤ fderiv ℝ f₀ x₀ w := by
      intro w hw
      obtain ⟨ε, r, hε, -, hr_lim, hcurve⟩ :=
        exists_levelSet_curve_of_mem_ker le_rfl hU hx₀U hG hE hE₁ hE₂cl rfl hF hF₁ hF₂ rfl hC
          (LinearMap.mem_ker.mpr hw)
      let γ : ℝ → E := fun t ↦ if t = 0 then x₀ else x₀ + t • w + r t
      have hγ_deriv : HasDerivWithinAt γ w (Set.Ioi 0) 0 := by
        rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (by simp)]
        have h0 : Tendsto (fun t : ℝ ↦ w + t⁻¹ • r t) (𝓝[>] (0 : ℝ)) (𝓝 (w + 0)) :=
          tendsto_const_nhds.add hr_lim
        rw [add_zero] at h0
        refine h0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp only [slope_def_module, sub_zero, γ, ↓reduceIte, ht.ne']
        have hsub : x₀ + t • w + r t - x₀ = t • w + r t := by abel
        rw [hsub, smul_add, inv_smul_smul₀ ht.ne']
      have hcomp_deriv : HasDerivWithinAt (f₀ ∘ γ) (fderiv ℝ f₀ x₀ w) (Set.Ioi 0) 0 := by
        have hfd : HasFDerivAt f₀ (fderiv ℝ f₀ x₀) (γ 0) := by
          simp only [γ, ↓reduceIte]; exact hf₀.hasFDerivAt
        exact hfd.comp_hasDerivWithinAt 0 hγ_deriv
      have hslope_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (f₀ (γ t) - f₀ x₀)) (𝓝[>] (0 : ℝ))
          (𝓝 (fderiv ℝ f₀ x₀ w)) := by
        have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hcomp_deriv
        rw [Set.sdiff_singleton_eq_self (by simp)] at h1
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp [slope_def_field, γ, div_eq_inv_mul]
      have hγ_tendsto : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
        have h1 := hγ_deriv.continuousWithinAt.tendsto
        simpa [γ] using h1.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ht)
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
      have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ * (f₀ (γ t) - f₀ x₀) := by
        filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hε,
          hγ_tendsto.eventually hmin] with t (ht : 0 < t) htε hmin_t
        have hGt : G (γ t) = 0 := by
          simp only [γ, ht.ne', ↓reduceIte]
          exact (hcurve t ⟨ht.le, htε.2⟩).2.trans hx₀G
        exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hmin_t hGt))
      exact ge_of_tendsto hslope_lim hnonneg
    intro v hv
    have h1 := hge v hv
    have h2 := hge (-v) (by rw [map_neg, hv, neg_zero])
    rw [map_neg] at h2
    linarith
  obtain ⟨T, hLTL, -, -, -, -, -, -, -⟩ :=
    exists_pseudoInverse_of_isCompl L hE hE₁ hF hF₁ hF₂
  refine ⟨(fderiv ℝ f₀ x₀).comp T, ?_⟩
  ext x
  simp only [ContinuousLinearMap.comp_apply]
  have hker_elem : L (x - T (L x)) = 0 := by
    have hT' : L (T (L x)) = L x := by simpa using congr($hLTL x)
    rw [map_sub, hT', sub_self]
  have h0 := hker_sub (x - T (L x)) hker_elem
  rw [map_sub, sub_eq_zero] at h0
  exact h0

end LyusternikAndBlot

/-! ### Part 4: Infinite-Dimensional Witness on `ℓ²(ℕ, ℝ)` -/

section Witness

/-- Non-degenerate infinite-dimensional witness on `ℓ²(ℕ, ℝ)`: the nonlinear constant-rank map
`f(x) = x - x₀ e₀ + (x₁)^2 e₀` (replacing coordinate `0` by `x₁²` and keeping all `k ≥ 1`) has
infinite-dimensional closed split range, one-dimensional split kernel `ℝ e₀`, and satisfies every
hypothesis of the Banach Constant Rank Theorem at `0`. -/
theorem exists_lp_two_constant_rank_witness :
    ∃ (f : ℓ^2(ℕ, ℝ) → ℓ^2(ℕ, ℝ)) (E₁ F₂ : Submodule ℝ ℓ^2(ℕ, ℝ)),
      ContDiffOn ℝ 1 f Set.univ ∧
      IsCompl E₁ (LinearMap.ker (fderiv ℝ f 0).toLinearMap) ∧ IsClosed (E₁ : Set ℓ^2(ℕ, ℝ)) ∧
      IsCompl (LinearMap.range (fderiv ℝ f 0).toLinearMap) F₂ ∧
      IsClosed ((LinearMap.range (fderiv ℝ f 0).toLinearMap) : Set ℓ^2(ℕ, ℝ)) ∧
      IsClosed (F₂ : Set ℓ^2(ℕ, ℝ)) ∧
      (∀ᶠ x in 𝓝 (0 : ℓ^2(ℕ, ℝ)),
        LinearMap.range ((fderiv ℝ f x).comp E₁.subtypeL).toLinearMap =
          LinearMap.range (fderiv ℝ f x).toLinearMap) := by
  let e₀ : ℓ^2(ℕ, ℝ) := lp.single 2 0 1
  let c₀ : StrongDual ℝ ℓ^2(ℕ, ℝ) := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0
  let c₁ : StrongDual ℝ ℓ^2(ℕ, ℝ) := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 1
  let P : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) := ContinuousLinearMap.id ℝ ℓ^2(ℕ, ℝ) - c₀.smulRight e₀
  let f : ℓ^2(ℕ, ℝ) → ℓ^2(ℕ, ℝ) := fun x ↦ P x + ((c₁ x) ^ 2) • e₀
  have hf_cont : ContDiff ℝ 1 f :=
    P.contDiff.add (((c₁.contDiff).pow 2).smul contDiff_const)
  have hf_deriv : ∀ x : ℓ^2(ℕ, ℝ),
      HasFDerivAt f (P + (2 * c₁ x) • (c₁.smulRight e₀)) x := fun x ↦ by
    have hsq : HasFDerivAt (fun y ↦ (c₁ y) ^ 2) ((2 * c₁ x) • c₁) x := by
      have h1 := c₁.hasFDerivAt (x := x)
      have hmul := h1.mul h1
      have heq : (fun y ↦ (c₁ y) ^ 2) = fun y ↦ c₁ y * c₁ y := funext fun y ↦ sq (c₁ y)
      rw [heq]
      refine hmul.congr_fderiv ?_
      ext v; simp [two_mul, add_mul]
    have hsmul : HasFDerivAt (fun y ↦ ((c₁ y) ^ 2) • e₀) ((2 * c₁ x) • (c₁.smulRight e₀)) x := by
      have := hsq.smul_const e₀
      refine this.congr_fderiv ?_
      ext v; simp [smul_smul]
    exact P.hasFDerivAt.add hsmul
  have hf_fderiv0 : fderiv ℝ f 0 = P := by
    have h := (hf_deriv 0).fderiv
    have hc₁0 : c₁ 0 = 0 := map_zero c₁
    rw [hc₁0, mul_zero, zero_smul ℝ, add_zero] at h
    exact h
  have hP_e₀ : P e₀ = 0 := by
    ext k
    change (e₀ - e₀ 0 • e₀) k = 0
    rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp [e₀, lp.single_apply]
  have hc0P : ∀ x : ℓ^2(ℕ, ℝ), c₀ (P x) = 0 := fun x ↦ by
    change (x - x 0 • e₀) 0 = 0
    rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp [e₀, lp.single_apply]
  have hP_idem : ∀ x : ℓ^2(ℕ, ℝ), P (P x) = P x := fun x ↦ by
    change P x - c₀ (P x) • e₀ = P x
    rw [hc0P x, zero_smul, sub_zero]
  let E₁ : Submodule ℝ ℓ^2(ℕ, ℝ) := LinearMap.ker c₀.toLinearMap
  let F₂ : Submodule ℝ ℓ^2(ℕ, ℝ) := LinearMap.ker P.toLinearMap
  have hrangeP : LinearMap.range P.toLinearMap = E₁ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact hc0P y
    · intro hx
      refine ⟨x, ?_⟩
      change x - c₀ x • e₀ = x
      rw [show c₀ x = 0 from hx, zero_smul, sub_zero]
  have hcompl : IsCompl E₁ F₂ := by
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x ⟨hx₁, hx₂⟩
      have hPx : P x = x := by
        change x - c₀ x • e₀ = x
        rw [show c₀ x = 0 from hx₁, zero_smul, sub_zero]
      have hP0 : P x = 0 := hx₂
      exact hPx.symm.trans hP0
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro x
      rw [Submodule.mem_sup]
      refine ⟨P x, ?_, c₀ x • e₀, ?_, ?_⟩
      · rw [← hrangeP]; exact ⟨x, rfl⟩
      · change P (c₀ x • e₀) = 0; rw [map_smul, hP_e₀, smul_zero]
      · change (x - c₀ x • e₀) + c₀ x • e₀ = x; abel
  refine ⟨f, E₁, F₂, hf_cont.contDiffOn, ?_, c₀.isClosed_ker, ?_, ?_, P.isClosed_ker, ?_⟩
  · rwa [hf_fderiv0]
  · rwa [hf_fderiv0, hrangeP]
  · rw [hf_fderiv0, hrangeP]; exact c₀.isClosed_ker
  · refine Eventually.of_forall fun x ↦ ?_
    rw [(hf_deriv x).fderiv]
    refine le_antisymm (by rintro y ⟨e, rfl⟩; exact ⟨(e : ℓ^2(ℕ, ℝ)), rfl⟩) ?_
    rintro y ⟨v, rfl⟩
    refine ⟨⟨P v, hrangeP ▸ ⟨v, rfl⟩⟩, ?_⟩
    change P (P v) + (2 * c₁ x) • (c₁ (P v) • e₀) = P v + (2 * c₁ x) • (c₁ v • e₀)
    have hc1P : c₁ (P v) = c₁ v := by
      change (v - v 0 • e₀) 1 = v 1
      rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      simp [e₀, lp.single_apply]
    rw [hP_idem, hc1P]

end Witness

end Calculus
