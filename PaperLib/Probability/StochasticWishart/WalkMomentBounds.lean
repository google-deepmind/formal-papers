module

public import PaperLib.Probability.StochasticWishart.WalkAction
public import PaperLib.Probability.StochasticWishart.WishartEnsemble

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration

/-!
# Multilinear Walk Expansions and Graph Component Bounds for Truncated Wishart Moments

This module provides reusable multilinear walk-product expansion identities, unique-edge vanishing
lemmas, independent-edge moment factorization bounds, shifted bipartite Euler vertex/excess
bounds, and fiberwise walk-family counting bounds used to prove truncation and recentering
stability in `Truncation`.

## Main declarations

- `ProbabilityTheory.list_ofFn_prod_add`, `ProbabilityTheory.list_ofFn_prod_add_sub`:
  multilinear expansion of products of sums over finite index sets.
- `ProbabilityTheory.walkStep`, `ProbabilityTheory.wishartTraceStat_submatrixArray_eq_walk_sum`:
  signed bipartite walk-step representation of `wishartTraceStat`.
- `ProbabilityTheory.integral_prod_dysonRe_eq_zero_of_unique_edge`,
  `ProbabilityTheory.abs_integral_prod_dysonRe_le`: vanishing for products containing a
  mean-zero edge of multiplicity `1`, and independent-edge factorization bounds.
- `ProbabilityTheory.walk_family_euler_shifted_bound`,
  `ProbabilityTheory.sum_walkFamily_le_of_bound`: shifted bipartite graph Euler vertex/excess
  bounds and fiberwise walk-family summation bounds.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

private noncomputable def finsetFinSuccEquiv (N : ℕ) :
    Finset (Fin (N + 1)) ≃ Bool × Finset (Fin N) where
  toFun S := (0 ∈ S, S.preimage Fin.succ (Function.Injective.injOn (Fin.succ_injective (n := N))))
  invFun p := if p.1 then insert 0 (p.2.map (Fin.succEmb N)) else p.2.map (Fin.succEmb N)
  left_inv S := by
    ext k
    refine Fin.cases ?_ ?_ k <;>
      by_cases h0 : (0 : Fin (N + 1)) ∈ S <;> simp [h0, Fin.succ_ne_zero]
  right_inv p := by
    rcases p with ⟨b, T⟩
    cases b <;> ext <;> simp [Fin.succ_ne_zero]

theorem list_ofFn_prod_add {R : Type*} [Ring R] {N : ℕ} (f g : Fin N → R) :
    (List.ofFn fun k : Fin N ↦ f k + g k).prod =
      ∑ S : Finset (Fin N), (List.ofFn fun k : Fin N ↦ if k ∈ S then g k else f k).prod := by
  induction N with
  | zero =>
    rw [show (Finset.univ : Finset (Finset (Fin 0))) = {∅} by
      ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim S ∅]
    simp
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun k ↦ f k.succ) (fun k ↦ g k.succ),
      ← Equiv.sum_comp (finsetFinSuccEquiv N).symm, Fintype.sum_prod_type, Fintype.sum_bool,
      add_mul, Finset.mul_sum, Finset.mul_sum, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun T _ ↦ ?_
    · rw [List.ofFn_succ, List.prod_cons]
      simp [finsetFinSuccEquiv, Fin.succ_ne_zero]
    · rw [List.ofFn_succ, List.prod_cons]
      simp [finsetFinSuccEquiv]

theorem list_ofFn_prod_add_sub {R : Type*} [Ring R] {N : ℕ} (f g : Fin N → R) :
    (List.ofFn fun k : Fin N ↦ f k + g k).prod - (List.ofFn f).prod =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
        (List.ofFn fun k : Fin N ↦ if k ∈ S then g k else f k).prod := by
  rw [list_ofFn_prod_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
  simp

/-- Signed walk step applying `star` on even (`true`) steps and identity on odd (`false`) steps. -/
def walkStep {𝔽 : Type*} [Star 𝔽] (s : Bool) (z : 𝔽) : 𝔽 :=
  if s then star z else z

theorem walkStep_def {𝔽 : Type*} [Star 𝔽] (s : Bool) (z : 𝔽) :
    walkStep s z = if s then star z else z := rfl

@[simp]
theorem walkStep_true {𝔽 : Type*} [Star 𝔽] (z : 𝔽) : walkStep true z = star z := rfl

@[simp]
theorem walkStep_false {𝔽 : Type*} [Star 𝔽] (z : 𝔽) : walkStep false z = z := rfl

theorem norm_walkStep {𝔽 : Type*} [DysonDivisionAlgebra 𝔽] (s : Bool) (z : 𝔽) :
    ‖walkStep s z‖ = ‖z‖ := by
  cases s <;> simp [walkStep, norm_star_eq]

theorem walkStep_add {𝔽 : Type*} [DysonDivisionAlgebra 𝔽] (s : Bool) (x y : 𝔽) :
    walkStep s (x + y) = walkStep s x + walkStep s y := by
  cases s <;> simp [walkStep, star_add]

theorem measurable_walkStep {Ω 𝔽 : Type*} [MeasurableSpace Ω] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] (s : Bool) {f : Ω → 𝔽} (hf : Measurable f) :
    Measurable (fun ω ↦ walkStep s (f ω)) := by
  cases s
  · exact hf
  · exact measurable_star_dyson hf

theorem wishartTraceStat_submatrixArray_eq_walk_sum {m n : ℕ} {Ω 𝔽 : Type*}
    [DysonDivisionAlgebra 𝔽] (A : ℕ → ℕ → Ω → 𝔽) (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ)
    (L : ℝ) {p : ℕ} (hp : 0 < p) (ω : Ω) :
    wishartTraceStat L (submatrixArray A ρ γ ω) p =
      L⁻¹ ^ p * ∑ w : BipartiteClosedWalk (Fin m) (Fin n) p,
        dysonRe (List.ofFn fun k : Fin (2 * p) ↦
          walkStep (decide (k.val % 2 = 0))
            (A (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω)).prod := by
  rw [wishartTraceStat_def, dysonRe_trace_wishartMatrix_pow_walk L (submatrixArray A ρ γ ω) hp]
  congr 1
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (bipartiteClosedWalkEquivProd (Fin m) (Fin n) p) _ _ fun w ↦ ?_).symm
  congr 1; apply congrArg List.prod; apply List.ofFn_inj.mpr; ext k
  have hk : k.val / 2 < p := Nat.div_lt_of_lt_mul k.isLt
  by_cases hpar : k.val % 2 = 0
  · simp [walkStep, hpar, BipartiteClosedWalk.edgeAt_def, BipartiteClosedWalk.evenEdge_apply,
      submatrixArray_apply]
  · have hnext : (⟨(k.val / 2 + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = nextIdx ⟨k.val / 2, hk⟩ := by
      ext; rfl
    simp [walkStep, hpar, BipartiteClosedWalk.edgeAt_def, BipartiteClosedWalk.oddEdge_apply,
      hnext, submatrixArray_apply]

theorem integrable_finset_prod_of_pow {Ω ι₀ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι₀] {M : ℕ} (hcard : Fintype.card ι₀ ≤ M)
    {g : ι₀ → Ω → ℝ} (hg_meas : ∀ k, Measurable (g k))
    (hg_pow : ∀ k, Integrable (fun ω ↦ ‖g k ω‖ ^ M) P) (T : Finset ι₀) :
    Integrable (fun ω ↦ ∏ k ∈ T, g k ω) P := by
  have hmeas : Measurable (fun ω ↦ ∏ k ∈ T, g k ω) := Finset.measurable_prod T fun k _ ↦ hg_meas k
  refine ((integrable_const (1 : ℝ)).add
    (integrable_finsetSum T fun k _ ↦ hg_pow k)).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, Finset.abs_prod]
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp
  · obtain ⟨k₀, hk₀T, hk₀⟩ := Finset.exists_max_image T (fun k ↦ |g k ω|) hTne
    by_cases h1 : |g k₀ ω| ≤ 1
    · calc
        ∏ k ∈ T, |g k ω| ≤ ∏ _k ∈ T, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k hk ↦ (hk₀ k hk).trans h1
        _ = 1 := Finset.prod_const_one
        _ ≤ 1 + ∑ k ∈ T, ‖g k ω‖ ^ M :=
            le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
    · push Not at h1
      calc
        ∏ k ∈ T, |g k ω| ≤ ∏ _k ∈ T, |g k₀ ω| :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k hk ↦ hk₀ k hk
        _ = |g k₀ ω| ^ T.card := by rw [Finset.prod_const]
        _ ≤ |g k₀ ω| ^ M := pow_le_pow_right₀ h1.le ((Finset.card_le_univ T).trans hcard)
        _ = ‖g k₀ ω‖ ^ M := by simp [Real.norm_eq_abs]
        _ ≤ ∑ k ∈ T, ‖g k ω‖ ^ M :=
            Finset.single_le_sum (f := fun k ↦ ‖g k ω‖ ^ M)
              (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) hk₀T
        _ ≤ 1 + ∑ k ∈ T, ‖g k ω‖ ^ M := le_add_of_nonneg_left zero_le_one

private lemma prod_sigma_fiberwise_e {q N : ℕ} {α : Type*} [CommMonoid α]
    (U : Fin q → Finset (Fin N)) (e : Fin q → Fin N → ℕ × ℕ)
    (g : ℕ × ℕ → (Σ _ : Fin q, Fin N) → α) :
    (∏ i : Fin q, ∏ k ∈ U i, g (e i k) ⟨i, k⟩) =
      ∏ ab ∈ (Finset.univ.sigma U).image (fun x ↦ e x.1 x.2),
        ∏ x ∈ (Finset.univ.sigma U).filter (fun x ↦ e x.1 x.2 = ab), g ab x := by
  let idxSet := Finset.univ.sigma U
  let E_all := idxSet.image fun x ↦ e x.1 x.2
  rw [Finset.prod_sigma' Finset.univ U (fun i k ↦ g (e i k) ⟨i, k⟩)]
  rw [← Finset.prod_fiberwise_of_maps_to (s := idxSet) (t := E_all)
    (g := fun x ↦ e x.1 x.2) (fun x hx ↦ Finset.mem_image_of_mem _ hx)]
  exact Finset.prod_congr rfl fun ab _ ↦ Finset.prod_congr rfl fun x hx ↦ by
    rw [(Finset.mem_filter.mp hx).2]

private lemma prod_dysonRe_walkStep_eq_sum {q N : ℕ} {Ω 𝔽 : Type*}
    [DysonDivisionAlgebra 𝔽] (X : ℕ × ℕ → Ω → 𝔽)
    (s : Fin q → Fin N → Bool) (e : Fin q → Fin N → ℕ × ℕ) (U : Fin q → Finset (Fin N))
    (c : Fin q → Fin N → 𝔽) (ω : Ω) :
    (∏ i : Fin q, dysonRe (List.ofFn fun k : Fin N ↦
      walkStep (s i k) (if k ∈ U i then X (e i k) ω else c i k)).prod) =
      ∑ u : Fin q → Fin N → Fin (dysonDim 𝔽),
        (∏ i : Fin q, (∏ k ∈ (U i)ᶜ, dysonBasis.repr (c i k) (u i k)) *
          dysonRe (List.ofFn fun k : Fin N ↦
            if s i k then star (dysonBasis (u i k)) else dysonBasis (u i k)).prod) *
          ∏ i : Fin q, ∏ k ∈ U i, dysonBasis.repr (X (e i k) ω) (u i k) := by
  let z : Fin q → Fin N → 𝔽 := fun i k ↦ if k ∈ U i then X (e i k) ω else c i k
  let coeff : Fin q → (Fin N → Fin (dysonDim 𝔽)) → ℝ := fun i v ↦
    (∏ k ∈ (U i)ᶜ, dysonBasis.repr (c i k) (v k)) *
      dysonRe (List.ofFn fun k : Fin N ↦
        if s i k then star (dysonBasis (v k)) else dysonBasis (v k)).prod
  have hF_eq : ∀ i : Fin q, dysonRe (List.ofFn fun k : Fin N ↦ walkStep (s i k) (z i k)).prod =
      ∑ v : Fin N → Fin (dysonDim 𝔽),
        coeff i v * ∏ k ∈ U i, dysonBasis.repr (X (e i k) ω) (v k) := by
    intro i
    have hre := dysonRe_signed_ofFn_prod_eq_sum (z i) (s i)
    simp_rw [walkStep] at hre ⊢
    rw [hre]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hsp : (∏ k : Fin N, dysonBasis.repr (z i k) (v k)) =
        (∏ k ∈ (U i)ᶜ, dysonBasis.repr (c i k) (v k)) *
          ∏ k ∈ U i, dysonBasis.repr (X (e i k) ω) (v k) := by
      rw [← Finset.prod_compl_mul_prod (U i) (fun k ↦ dysonBasis.repr (z i k) (v k))]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k hk ↦ ?_)
        (Finset.prod_congr rfl fun k hk ↦ ?_)
      · simp only [Finset.mem_compl] at hk; simp [z, hk]
      · simp [z, hk]
    rw [hsp]
    dsimp [coeff]
    ring
  calc
    (∏ i : Fin q, dysonRe (List.ofFn fun k : Fin N ↦
        walkStep (s i k) (if k ∈ U i then X (e i k) ω else c i k)).prod)
        = ∏ i : Fin q, dysonRe (List.ofFn fun k : Fin N ↦ walkStep (s i k) (z i k)).prod := rfl
    _ = ∏ i : Fin q, ∑ v : Fin N → Fin (dysonDim 𝔽),
          coeff i v * ∏ k ∈ U i, dysonBasis.repr (X (e i k) ω) (v k) :=
        Finset.prod_congr rfl fun i _ ↦ hF_eq i
    _ = ∑ u : Fin q → Fin N → Fin (dysonDim 𝔽),
          ∏ i : Fin q, (coeff i (u i) * ∏ k ∈ U i, dysonBasis.repr (X (e i k) ω) (u i k)) :=
        Fintype.prod_sum fun i v ↦ coeff i v * ∏ k ∈ U i, dysonBasis.repr (X (e i k) ω) (v k)
    _ = ∑ u : Fin q → Fin N → Fin (dysonDim 𝔽), (∏ i : Fin q, coeff i (u i)) *
          ∏ i : Fin q, ∏ k ∈ U i, dysonBasis.repr (X (e i k) ω) (u i k) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib

private lemma integral_prod_dysonBasis_repr_eq_zero {q N : ℕ} {Ω 𝔽 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    [BorelSpace 𝔽] {X : ℕ × ℕ → Ω → 𝔽}
    (hX_ind : IsIndependentDysonArray (fun a b ω ↦ X (a, b) ω) P)
    (hX_int : ∀ ab, Integrable (X ab) P)
    (e : Fin q → Fin N → ℕ × ℕ) (U : Fin q → Finset (Fin N))
    {i₀ : Fin q} {k₀ : Fin N} (hk₀U : k₀ ∈ U i₀)
    (huniq_k : ∀ i k, k ∈ U i → e i k = e i₀ k₀ → i = i₀ ∧ k = k₀)
    (hzero : ∫ ω, X (e i₀ k₀) ω ∂P = 0)
    (u : Fin q → Fin N → Fin (dysonDim 𝔽)) :
    ∫ ω, ∏ i : Fin q, ∏ k ∈ U i, dysonBasis.repr (X (e i k) ω) (u i k) ∂P = 0 := by
  have _ := hX_ind.1
  let _ := completeSpace_dyson 𝔽
  let idxSet := Finset.univ.sigma U
  let E_all := idxSet.image fun x ↦ e x.1 x.2
  let f : E_all → 𝔽 → ℝ := fun ab y ↦
    ∏ x ∈ idxSet.filter (fun x ↦ e x.1 x.2 = ab.val), dysonBasis.repr y (u x.1 x.2)
  have hterm_eq : (fun ω ↦ ∏ i : Fin q, ∏ k ∈ U i, dysonBasis.repr (X (e i k) ω) (u i k)) =
      fun ω ↦ ∏ ab : E_all, f ab (X ab.val ω) := by
    ext1 ω
    rw [prod_sigma_fiberwise_e U e (fun ab x ↦ dysonBasis.repr (X ab ω) (u x.1 x.2)),
      ← Finset.prod_coe_sort E_all]
  have hf_meas (ab : E_all) : Measurable (f ab) :=
    Finset.measurable_prod _ fun x _ ↦
      ((PiLp.continuous_apply 2 _ (u x.1 x.2)).comp dysonBasis.repr.continuous).measurable
  have hind_sub : iIndepFun (fun (ab : E_all) ω ↦ X ab.val ω) P :=
    hX_ind.2.2.precomp (g := fun (ab : E_all) ↦ ab.val) (fun _ _ h ↦ Subtype.ext h)
  have hmem_E : e i₀ k₀ ∈ E_all :=
    Finset.mem_image.mpr ⟨⟨i₀, k₀⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hk₀U⟩, rfl⟩
  rw [hterm_eq, hind_sub.integral_fun_prod_comp (f := f)
    (fun ab ↦ (hX_ind.2.1 ab.val.1 ab.val.2).aemeasurable)
    (fun ab ↦ (hf_meas ab).aestronglyMeasurable)]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨e i₀ k₀, hmem_E⟩ : E_all)) ?_
  have hfilt : idxSet.filter (fun x ↦ e x.1 x.2 = e i₀ k₀) = {⟨i₀, k₀⟩} := by
    ext ⟨i, k⟩
    simp only [idxSet, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hk, he⟩
      obtain ⟨rfl, rfl⟩ := huniq_k i k hk he
      rfl
    · rintro h
      obtain ⟨rfl, hk⟩ := Sigma.ext_iff.mp h
      cases hk
      exact ⟨hk₀U, rfl⟩
  have hpt : (fun ω ↦ f ⟨e i₀ k₀, hmem_E⟩ (X (e i₀ k₀) ω)) =
      fun ω ↦ dysonBasis.repr (X (e i₀ k₀) ω) (u i₀ k₀) := by
    ext1 ω
    dsimp [f]
    rw [hfilt, Finset.prod_singleton]
  rw [hpt]
  let Lmap : 𝔽 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (u i₀ k₀)).comp
      (dysonBasis (𝔽 := 𝔽)).repr.toContinuousLinearEquiv.toContinuousLinearMap
  change ∫ ω, Lmap (X (e i₀ k₀) ω) ∂P = 0
  rw [Lmap.integral_comp_comm (hX_int (e i₀ k₀)), hzero, map_zero]

theorem integral_prod_dysonRe_eq_zero_of_unique_edge {q N : ℕ} {Ω 𝔽 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    [BorelSpace 𝔽] {X : ℕ × ℕ → Ω → 𝔽}
    (hX_ind : IsIndependentDysonArray (fun a b ω ↦ X (a, b) ω) P)
    (hX_int : ∀ ab, Integrable (X ab) P)
    (hX_pow : ∀ ab, Integrable (fun ω ↦ ‖X ab ω‖ ^ (q * N)) P)
    (s : Fin q → Fin N → Bool) (e : Fin q → Fin N → ℕ × ℕ) (U : Fin q → Finset (Fin N))
    (c : Fin q → Fin N → 𝔽)
    (huniq : ∃ i₀ : Fin q, ∃ k₀ ∈ U i₀,
      (∀ i k, k ∈ U i → e i k = e i₀ k₀ → i = i₀ ∧ k = k₀) ∧ ∫ ω, X (e i₀ k₀) ω ∂P = 0) :
    ∫ ω, ∏ i : Fin q, dysonRe (List.ofFn fun k : Fin N ↦
        walkStep (s i k) (if k ∈ U i then X (e i k) ω else c i k)).prod ∂P = 0 := by
  have _ := hX_ind.1
  rcases huniq with ⟨i₀, k₀, hk₀U, huniq_k, hzero⟩
  let idxSet := Finset.univ.sigma U
  have hint_prod (u : Fin q → Fin N → Fin (dysonDim 𝔽)) :
      Integrable (fun ω ↦ ∏ i : Fin q, ∏ k ∈ U i, dysonBasis.repr (X (e i k) ω) (u i k)) P := by
    have heq : (fun ω ↦ ∏ i : Fin q, ∏ k ∈ U i, dysonBasis.repr (X (e i k) ω) (u i k)) =
        fun ω ↦ ∏ x ∈ idxSet, dysonBasis.repr (X (e x.1 x.2) ω) (u x.1 x.2) := by
      ext1 ω
      exact Finset.prod_sigma' Finset.univ U (fun i k ↦ dysonBasis.repr (X (e i k) ω) (u i k))
    rw [heq]
    have hcard : Fintype.card (Σ _ : Fin q, Fin N) ≤ q * N := by simp
    refine integrable_finset_prod_of_pow hcard (fun x ↦ ?_) (fun x ↦ ?_) idxSet
    · exact ((PiLp.continuous_apply 2 _ _).comp dysonBasis.repr.continuous).measurable.comp
        (hX_ind.2.1 _ _)
    · have hle : ∀ ω, ‖dysonBasis.repr (X (e x.1 x.2) ω) (u x.1 x.2)‖ ^ (q * N) ≤
          ‖X (e x.1 x.2) ω‖ ^ (q * N) := fun ω ↦ pow_le_pow_left₀ (norm_nonneg _)
        ((PiLp.norm_apply_le (dysonBasis.repr (X (e x.1 x.2) ω)) (u x.1 x.2)).trans_eq
          (dysonBasis.repr.norm_map _)) (q * N)
      have hm : Measurable (fun ω ↦ ‖dysonBasis.repr (X (e x.1 x.2) ω) (u x.1 x.2)‖ ^ (q * N)) :=
        (continuous_norm.pow _).measurable.comp
          (((PiLp.continuous_apply 2 _ _).comp dysonBasis.repr.continuous).measurable.comp
            (hX_ind.2.1 _ _))
      exact (hX_pow _).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hle ω)
  have hprod_fun : (fun ω ↦ ∏ i : Fin q, dysonRe (List.ofFn fun k : Fin N ↦
      walkStep (s i k) (if k ∈ U i then X (e i k) ω else c i k)).prod) =
      fun ω ↦ ∑ u : Fin q → Fin N → Fin (dysonDim 𝔽),
        (∏ i : Fin q, (∏ k ∈ (U i)ᶜ, dysonBasis.repr (c i k) (u i k)) *
          dysonRe (List.ofFn fun k : Fin N ↦
            if s i k then star (dysonBasis (u i k)) else dysonBasis (u i k)).prod) *
          ∏ i : Fin q, ∏ k ∈ U i, dysonBasis.repr (X (e i k) ω) (u i k) :=
    funext (prod_dysonRe_walkStep_eq_sum X s e U c)
  rw [hprod_fun, integral_finsetSum _ fun u _ ↦ (hint_prod u).const_mul _]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [integral_const_mul,
    integral_prod_dysonBasis_repr_eq_zero hX_ind hX_int e U hk₀U huniq_k hzero u, mul_zero]

theorem abs_integral_prod_dysonRe_le {q N : ℕ} {Ω 𝔽 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    [BorelSpace 𝔽] {X : ℕ × ℕ → Ω → 𝔽}
    (hX_ind : IsIndependentDysonArray (fun a b ω ↦ X (a, b) ω) P)
    (hX_pow : ∀ ab, Integrable (fun ω ↦ ‖X ab ω‖ ^ (q * N)) P)
    (s : Fin q → Fin N → Bool) (e : Fin q → Fin N → ℕ × ℕ) (U : Fin q → Finset (Fin N))
    (c : Fin q → Fin N → 𝔽) :
    |∫ ω, ∏ i : Fin q, dysonRe (List.ofFn fun k : Fin N ↦
        walkStep (s i k) (if k ∈ U i then X (e i k) ω else c i k)).prod ∂P| ≤
      (∏ i : Fin q, ∏ k ∈ (U i)ᶜ, ‖c i k‖) *
        ∏ ab ∈ (Finset.univ.sigma U).image (fun x ↦ e x.1 x.2),
          ∫ ω, ‖X ab ω‖ ^ ((Finset.univ.sigma U).filter fun x ↦ e x.1 x.2 = ab).card ∂P := by
  have _ := hX_ind.1
  let idxSet := Finset.univ.sigma U
  let E_all := idxSet.image fun x ↦ e x.1 x.2
  let mult : ℕ × ℕ → ℕ := fun ab ↦ (idxSet.filter fun x ↦ e x.1 x.2 = ab).card
  let z : Fin q → Ω → Fin N → 𝔽 := fun i ω k ↦ if k ∈ U i then X (e i k) ω else c i k
  have hmeas_F : Measurable (fun ω ↦ ∏ i : Fin q,
      dysonRe (List.ofFn fun k : Fin N ↦ walkStep (s i k) (z i ω k)).prod) := by
    refine Finset.measurable_prod _ fun i _ ↦ continuous_dysonRe.measurable.comp
      (measurable_list_ofFn_prod_dyson fun k ↦ measurable_walkStep (s i k) ?_)
    by_cases hk : k ∈ U i
    · simpa [z, hk] using hX_ind.2.1 (e i k).1 (e i k).2
    · simp [z, hk]
  have hpt : ∀ ω, |∏ i : Fin q,
      dysonRe (List.ofFn fun k : Fin N ↦ walkStep (s i k) (z i ω k)).prod| ≤
      (∏ i : Fin q, ∏ k ∈ (U i)ᶜ, ‖c i k‖) * ∏ ab ∈ E_all, ‖X ab ω‖ ^ mult ab := fun ω ↦ by
    rw [Finset.abs_prod]
    have hi_le (i : Fin q) : |dysonRe (List.ofFn fun k : Fin N ↦
        walkStep (s i k) (z i ω k)).prod| ≤
        (∏ k ∈ (U i)ᶜ, ‖c i k‖) * ∏ k ∈ U i, ‖X (e i k) ω‖ := by
      refine (abs_dysonRe_list_prod_le _).trans ?_
      simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def, norm_walkStep]
      rw [← Finset.prod_compl_mul_prod (U i) (fun k ↦ ‖z i ω k‖)]
      exact le_of_eq (congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun k hk ↦ by simp only [Finset.mem_compl] at hk; simp [z, hk])
        (Finset.prod_congr rfl fun k hk ↦ by simp [z, hk]))
    calc
      ∏ i : Fin q, |dysonRe (List.ofFn fun k : Fin N ↦ walkStep (s i k) (z i ω k)).prod|
          ≤ ∏ i : Fin q, ((∏ k ∈ (U i)ᶜ, ‖c i k‖) * ∏ k ∈ U i, ‖X (e i k) ω‖) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hi_le i
      _ = (∏ i : Fin q, ∏ k ∈ (U i)ᶜ, ‖c i k‖) * ∏ i : Fin q, ∏ k ∈ U i, ‖X (e i k) ω‖ :=
            Finset.prod_mul_distrib
      _ = (∏ i : Fin q, ∏ k ∈ (U i)ᶜ, ‖c i k‖) * ∏ ab ∈ E_all, ‖X ab ω‖ ^ mult ab := by
            congr 1
            rw [prod_sigma_fiberwise_e U e (fun ab _ ↦ ‖X ab ω‖)]
            exact Finset.prod_congr rfl fun ab _ ↦ Finset.prod_const _
  have hint_rhs : Integrable (fun ω ↦ ∏ ab ∈ E_all, ‖X ab ω‖ ^ mult ab) P := by
    have heq : (fun ω ↦ ∏ ab ∈ E_all, ‖X ab ω‖ ^ mult ab) =
        fun ω ↦ ∏ x ∈ idxSet, ‖X (e x.1 x.2) ω‖ := by
      ext1 ω
      calc
        ∏ ab ∈ E_all, ‖X ab ω‖ ^ mult ab
            = ∏ ab ∈ E_all, ∏ _x ∈ idxSet.filter (fun x ↦ e x.1 x.2 = ab), ‖X ab ω‖ :=
              Finset.prod_congr rfl fun ab _ ↦ (Finset.prod_const _).symm
        _ = ∏ i : Fin q, ∏ k ∈ U i, ‖X (e i k) ω‖ :=
              (prod_sigma_fiberwise_e U e (fun ab _ ↦ ‖X ab ω‖)).symm
        _ = ∏ x ∈ idxSet, ‖X (e x.1 x.2) ω‖ :=
              Finset.prod_sigma' Finset.univ U (fun i k ↦ ‖X (e i k) ω‖)
    rw [heq]
    have hcard : Fintype.card (Σ _ : Fin q, Fin N) ≤ q * N := by simp
    refine integrable_finset_prod_of_pow hcard
      (fun x ↦ continuous_norm.measurable.comp (hX_ind.2.1 _ _)) (fun x ↦ ?_) idxSet
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hX_pow (e x.1 x.2)
  have hint_lhs : Integrable (fun ω ↦ ∏ i : Fin q,
      dysonRe (List.ofFn fun k : Fin N ↦ walkStep (s i k) (z i ω k)).prod) P :=
    (hint_rhs.const_mul _).mono' hmeas_F.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hpt ω)
  have hind_sub : iIndepFun (fun (ab : E_all) ω ↦ X ab.val ω) P :=
    hX_ind.2.2.precomp (g := fun (ab : E_all) ↦ ab.val) (fun _ _ h ↦ Subtype.ext h)
  calc
    |∫ ω, ∏ i : Fin q, dysonRe (List.ofFn fun k : Fin N ↦ walkStep (s i k) (z i ω k)).prod ∂P|
        ≤ ∫ ω, |∏ i : Fin q,
            dysonRe (List.ofFn fun k : Fin N ↦ walkStep (s i k) (z i ω k)).prod| ∂P :=
          abs_integral_le_integral_abs
    _ ≤ ∫ ω, (∏ i : Fin q, ∏ k ∈ (U i)ᶜ, ‖c i k‖) * ∏ ab ∈ E_all, ‖X ab ω‖ ^ mult ab ∂P :=
        integral_mono hint_lhs.abs (hint_rhs.const_mul _) hpt
    _ = (∏ i : Fin q, ∏ k ∈ (U i)ᶜ, ‖c i k‖) *
          ∫ ω, ∏ ab : E_all, (fun (ab : E_all) (y : 𝔽) ↦ ‖y‖ ^ mult ab.val) ab (X ab.val ω) ∂P := by
        rw [integral_const_mul]; congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        exact (Finset.prod_coe_sort E_all _).symm
    _ = (∏ i : Fin q, ∏ k ∈ (U i)ᶜ, ‖c i k‖) * ∏ ab ∈ E_all, ∫ ω, ‖X ab ω‖ ^ mult ab ∂P := by
        rw [hind_sub.integral_fun_prod_comp (f := fun (ab : E_all) (y : 𝔽) ↦ ‖y‖ ^ mult ab.val)
          (fun ab ↦ (hX_ind.2.1 ab.val.1 ab.val.2).aemeasurable)
          (fun ab ↦ (continuous_norm.pow (mult ab.val)).measurable.aestronglyMeasurable),
          Finset.prod_coe_sort E_all (fun ab ↦ ∫ ω, ‖X ab ω‖ ^ mult ab ∂P)]

private lemma reachable_insert_edge_bipartite {R C : Type*} [DecidableEq R] [DecidableEq C]
    (e₀ : R × C) (E : Finset (R × C)) {y z : R ⊕ C}
    (h : (bipartiteEdgeGraph (insert e₀ E)).Reachable y z) :
    (bipartiteEdgeGraph E).Reachable y z ∨
      (((bipartiteEdgeGraph E).Reachable y (Sum.inl e₀.1) ∨
        (bipartiteEdgeGraph E).Reachable y (Sum.inr e₀.2)) ∧
       ((bipartiteEdgeGraph E).Reachable (Sum.inl e₀.1) z ∨
        (bipartiteEdgeGraph E).Reachable (Sum.inr e₀.2) z)) := by
  rcases h with ⟨q⟩
  induction q with
  | nil => exact Or.inl SimpleGraph.Reachable.rfl
  | @cons a b c hadj _ ih =>
    rcases hadj with ⟨r, c', hmem, hpair⟩
    rcases Finset.mem_insert.mp hmem with heq | hE
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
      have ha : a = Sum.inl e₀.1 ∨ a = Sum.inr e₀.2 := by
        rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have hb : b = Sum.inl e₀.1 ∨ b = Sum.inr e₀.2 := by
        rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      refine Or.inr ⟨?_, ?_⟩
      · rcases ha with rfl | rfl
        · exact Or.inl SimpleGraph.Reachable.rfl
        · exact Or.inr SimpleGraph.Reachable.rfl
      · rcases ih with hbc | ⟨_, hright⟩
        · rcases hb with rfl | rfl <;> [exact Or.inl hbc; exact Or.inr hbc]
        · exact hright
    · have hadjE : (bipartiteEdgeGraph E).Adj a b := ⟨r, c', hE, hpair⟩
      rcases ih with hbc | ⟨hleft, hright⟩
      · exact Or.inl (hadjE.reachable.trans hbc)
      · refine Or.inr ⟨?_, hright⟩
        rcases hleft with hbu | hbv
        · exact Or.inl (hadjE.reachable.trans hbu)
        · exact Or.inr (hadjE.reachable.trans hbv)

private lemma card_le_card_add_of_reachable_bipartiteEdgeGraph {R C : Type*}
    (V A : Finset (R ⊕ C)) (E : Finset (R × C))
    (hcover : ∀ v ∈ V, ∃ a ∈ A, (bipartiteEdgeGraph E).Reachable a v) :
    V.card ≤ E.card + A.card := by
  classical
  induction E using Finset.induction_on generalizing A with
  | empty =>
    have hVA : V ⊆ A := fun v hv ↦ by
      rcases hcover v hv with ⟨a, haA, ⟨q⟩⟩
      cases q with
      | nil => exact haA
      | cons hadj _ => rcases hadj with ⟨r, c, hr, _⟩; simp at hr
    exact (Finset.card_le_card hVA).trans (by simp)
  | @insert e₀ E he₀ ih =>
    let u : R ⊕ C := Sum.inl e₀.1
    let v : R ⊕ C := Sum.inr e₀.2
    rw [Finset.card_insert_of_notMem he₀]
    by_cases hu : ∃ a ∈ A, (bipartiteEdgeGraph E).Reachable a u
    · by_cases hv : ∃ b ∈ A, (bipartiteEdgeGraph E).Reachable b v
      · rcases hu with ⟨au, hau, hrau⟩
        rcases hv with ⟨bv, hbv, hrbv⟩
        have hcov' : ∀ x ∈ V, ∃ a ∈ A, (bipartiteEdgeGraph E).Reachable a x := fun x hx ↦ by
          rcases hcover x hx with ⟨a, haA, hreach⟩
          rcases reachable_insert_edge_bipartite e₀ E hreach with hE | ⟨_, hux | hvx⟩
          · exact ⟨a, haA, hE⟩
          · exact ⟨au, hau, hrau.trans hux⟩
          · exact ⟨bv, hbv, hrbv.trans hvx⟩
        exact (ih A hcov').trans (by omega)
      · have hcov' : ∀ x ∈ V, ∃ a ∈ insert v A, (bipartiteEdgeGraph E).Reachable a x :=
          fun x hx ↦ by
            rcases hcover x hx with ⟨a, haA, hreach⟩
            rcases reachable_insert_edge_bipartite e₀ E hreach with
              hE | ⟨(hau | hav), (hux | hvx)⟩
            · exact ⟨a, Finset.mem_insert_of_mem haA, hE⟩
            · exact ⟨a, Finset.mem_insert_of_mem haA, hau.trans hux⟩
            · exact ⟨v, Finset.mem_insert_self v A, hvx⟩
            · exact absurd ⟨a, haA, hav⟩ hv
            · exact absurd ⟨a, haA, hav⟩ hv
        have := ih (insert v A) hcov'
        have := Finset.card_insert_le v A
        omega
    · have hcov' : ∀ x ∈ V, ∃ a ∈ insert u A, (bipartiteEdgeGraph E).Reachable a x :=
        fun x hx ↦ by
          rcases hcover x hx with ⟨a, haA, hreach⟩
          rcases reachable_insert_edge_bipartite e₀ E hreach with
            hE | ⟨(hau | hav), (hux | hvx)⟩
          · exact ⟨a, Finset.mem_insert_of_mem haA, hE⟩
          · exact absurd ⟨a, haA, hau⟩ hu
          · exact absurd ⟨a, haA, hau⟩ hu
          · exact ⟨u, Finset.mem_insert_self u A, hux⟩
          · exact ⟨a, Finset.mem_insert_of_mem haA, hav.trans hvx⟩
      have := ih (insert u A) hcov'
      have := Finset.card_insert_le u A
      omega

private def walkVert {R C : Type*} {p : ℕ} (w : BipartiteClosedWalk R C p)
    (j : Fin (2 * p)) : R ⊕ C :=
  let t : Fin p := ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩
  if j.val % 2 = 0 then Sum.inr (w.col t) else Sum.inl (w.row t)

private lemma adj_walkVert_edgeAt {R C : Type*} {p : ℕ} (hp : 0 < p)
    (w : BipartiteClosedWalk R C p) (E : Finset (R × C)) (k : Fin (2 * p))
    (hk : w.edgeAt k ∈ E) :
    (bipartiteEdgeGraph E).Adj (walkVert w k)
      (walkVert w ⟨(k.val + 1) % (2 * p), Nat.mod_lt _ (by omega)⟩) := by
  let t : Fin p := ⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩
  by_cases hpar : k.val % 2 = 0
  · have hpar1 : (k.val + 1) % (2 * p) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _ ⟨p, rfl⟩]; omega
    have hdiv1 : (k.val + 1) % (2 * p) / 2 = t.val := by
      rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * p)]; dsimp [t]; omega
    have hv1 : walkVert w k = Sum.inr (w.col t) := by simp [walkVert, hpar, t]
    have hv2 : walkVert w ⟨(k.val + 1) % (2 * p), Nat.mod_lt _ (by omega)⟩ = Sum.inl (w.row t) := by
      have ht : (⟨(k.val + 1) % (2 * p) / 2, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))⟩ :
          Fin p) = t := Fin.ext hdiv1
      simp [walkVert, hpar1, ht]
    rw [hv1, hv2, bipartiteEdgeGraph_adj_inr_inl]
    simpa [BipartiteClosedWalk.edgeAt_def, hpar, BipartiteClosedWalk.evenEdge_apply, t] using hk
  · have hpar1 : (k.val + 1) % (2 * p) % 2 = 0 := by
      rw [Nat.mod_mod_of_dvd _ ⟨p, rfl⟩]; omega
    have hdiv1 : (k.val + 1) % (2 * p) / 2 = (nextIdx t).val := by
      rw [Nat.mod_mul_right_div_self, val_nextIdx]
      rw [show k.val + 1 = 2 * (k.val / 2 + 1) by omega, Nat.mul_div_right _ zero_lt_two]
    have hv1 : walkVert w k = Sum.inl (w.row t) := by simp [walkVert, hpar, t]
    have hv2 : walkVert w ⟨(k.val + 1) % (2 * p), Nat.mod_lt _ (by omega)⟩ =
        Sum.inr (w.col (nextIdx t)) := by
      have ht : (⟨(k.val + 1) % (2 * p) / 2, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))⟩ :
          Fin p) = nextIdx t := Fin.ext hdiv1
      simp [walkVert, hpar1, ht]
    rw [hv1, hv2, bipartiteEdgeGraph_adj_inl_inr]
    simpa [BipartiteClosedWalk.edgeAt_def, hpar, BipartiteClosedWalk.oddEdge_apply, t] using hk

private lemma reachable_walkVert_of_nonempty_shift {R C : Type*} [DecidableEq R] [DecidableEq C]
    {p : ℕ} (hp : 0 < p) (w : BipartiteClosedWalk R C p) {S : Finset (Fin (2 * p))}
    (hS : S.Nonempty) {E : Finset (R × C)} (hE : Sᶜ.image w.edgeAt ⊆ E) :
    let A := S.image fun k : Fin (2 * p) ↦
      walkVert w ⟨(k.val + 1) % (2 * p), Nat.mod_lt _ (by omega)⟩
    ∀ v ∈ w.vertexFinset, ∃ a ∈ A, (bipartiteEdgeGraph E).Reachable a v := by
  intro A v hv
  have hvj : ∃ j : Fin (2 * p), walkVert w j = v := by
    rw [BipartiteClosedWalk.mem_vertexFinset] at hv
    rcases hv with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · refine ⟨⟨2 * t.val + 1, by omega⟩, ?_⟩
      simp [walkVert, show (⟨(2 * t.val + 1) / 2, by omega⟩ : Fin p) = t by ext; dsimp; omega]
    · refine ⟨⟨2 * t.val, by omega⟩, ?_⟩
      simp [walkVert]
  rcases hvj with ⟨j, rfl⟩
  rcases hS with ⟨k₀, hk₀⟩
  let s₀ : ℕ := (k₀.val + 1) % (2 * p)
  have hreach : ∀ d : ℕ, ∀ j : Fin (2 * p), (j.val + (2 * p - s₀)) % (2 * p) = d →
      ∃ a ∈ A, (bipartiteEdgeGraph E).Reachable a (walkVert w j) := by
    intro d
    induction d with
    | zero =>
      intro j hd
      have hs : s₀ < 2 * p := Nat.mod_lt _ (by omega)
      have hpos : 0 < j.val + (2 * p - s₀) := by omega
      have hsub : j.val + (2 * p - s₀) < 4 * p := by omega
      rcases Nat.dvd_of_mod_eq_zero hd with ⟨q, hq⟩
      have hq_pos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have hq_lt : q < 2 := by nlinarith
      have hq1 : q = 1 := by omega
      rw [hq1, mul_one] at hq
      have hjeq : j.val = s₀ := by omega
      refine ⟨walkVert w j, Finset.mem_image.mpr ⟨k₀, hk₀, ?_⟩, SimpleGraph.Reachable.rfl⟩
      congr 1; exact Fin.ext hjeq.symm
    | succ d ih =>
      intro j hd
      let pj : Fin (2 * p) := ⟨(j.val + (2 * p - 1)) % (2 * p), Nat.mod_lt _ (by omega)⟩
      have hsucc : (⟨(pj.val + 1) % (2 * p), Nat.mod_lt _ (by omega)⟩ : Fin (2 * p)) = j := by
        ext; dsimp [pj]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show j.val + (2 * p - 1) + 1 = j.val + 2 * p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.isLt]
      by_cases hpj : pj ∈ S
      · refine ⟨walkVert w j, Finset.mem_image.mpr ⟨pj, hpj, ?_⟩, SimpleGraph.Reachable.rfl⟩
        rw [hsucc]
      · have heE : w.edgeAt pj ∈ E :=
          hE (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hpj))
        have hadj := adj_walkVert_edgeAt hp w E pj heE
        rw [hsucc] at hadj
        have hdist : (pj.val + (2 * p - s₀)) % (2 * p) = d := by
          have hpj_eq : (pj.val + 1) % (2 * p) = j.val := congrArg Fin.val hsucc
          have h1 : ((pj.val + (2 * p - s₀)) % (2 * p) + 1) % (2 * p) = d + 1 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show pj.val + (2 * p - s₀) + 1 = (pj.val + 1) + (2 * p - s₀) by omega,
              Nat.add_mod (pj.val + 1), hpj_eq, Nat.add_mod_mod, hd]
          set x := (pj.val + (2 * p - s₀)) % (2 * p)
          have hlt : d + 1 < 2 * p := hd ▸ Nat.mod_lt _ (by omega)
          have hx : x < 2 * p := Nat.mod_lt _ (by omega)
          by_cases hx1 : x + 1 < 2 * p
          · rw [Nat.mod_eq_of_lt hx1] at h1; omega
          · have : x + 1 = 2 * p := by omega
            rw [this, Nat.mod_self] at h1; omega
        rcases ih pj hdist with ⟨a, haA, hreach⟩
        exact ⟨a, haA, hreach.trans hadj.reachable⟩
  exact hreach ((j.val + (2 * p - s₀)) % (2 * p)) j rfl

theorem walk_family_euler_shifted_bound {q R C : Type*} [Fintype q]
    [DecidableEq R] [DecidableEq C] {p_val : ℕ} (hp : 0 < p_val)
    (w : q → BipartiteClosedWalk R C p_val) (S : q → Finset (Fin (2 * p_val)))
    (hS : ∀ i, (S i).Nonempty)
    (hmult : ∀ e ∈ (Finset.univ.biUnion fun i ↦ (S i)ᶜ.image (w i).edgeAt),
      2 ≤ ((Finset.univ.sigma fun i ↦ (S i)ᶜ).filter fun x ↦ (w x.1).edgeAt x.2 = e).card) :
    let V := Finset.univ.biUnion fun i ↦ (w i).vertexFinset
    let E_U := Finset.univ.biUnion fun i ↦ (S i)ᶜ.image (w i).edgeAt
    let K := ∑ i, (S i).card
    let m_U := fun e ↦ ((Finset.univ.sigma fun i ↦ (S i)ᶜ).filter fun x ↦
      (w x.1).edgeAt x.2 = e).card
    2 * V.card ≤ 2 * (Fintype.card q * p_val) + K ∧
      ∑ e ∈ E_U, (m_U e - 4) + 2 * V.card ≤ 2 * (Fintype.card q * p_val) + K := by
  classical
  intro V E_U K m_U
  let A_i : q → Finset (R ⊕ C) := fun i ↦
    (S i).image fun k ↦ walkVert (w i) ⟨(k.val + 1) % (2 * p_val), Nat.mod_lt _ (by omega)⟩
  let A := Finset.univ.biUnion A_i
  have hA_card : A.card ≤ K :=
    (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun i _ ↦ Finset.card_image_le)
  have hcov : ∀ v ∈ V, ∃ a ∈ A, (bipartiteEdgeGraph E_U).Reachable a v := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
    have hsub : (S i)ᶜ.image (w i).edgeAt ⊆ E_U :=
      Finset.subset_biUnion_of_mem (u := fun j ↦ (S j)ᶜ.image (w j).edgeAt) (Finset.mem_univ i)
    rcases reachable_walkVert_of_nonempty_shift hp (w i) (hS i) hsub v hvi with ⟨a, ha, hr⟩
    exact ⟨a, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩, hr⟩
  have hVE : V.card ≤ E_U.card + A.card :=
    card_le_card_add_of_reachable_bipartiteEdgeGraph V A E_U hcov
  have hsum_m : ∑ e ∈ E_U, m_U e + K = 2 * (Fintype.card q * p_val) := by
    let idxSet := Finset.univ.sigma fun i ↦ (S i)ᶜ
    have hE_eq : E_U = idxSet.image fun x ↦ (w x.1).edgeAt x.2 := by
      ext e; simp [E_U, idxSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sigma]
    have hfib : ∑ e ∈ E_U, m_U e = idxSet.card := by
      have h1 : ∑ e ∈ E_U, m_U e = (idxSet.filter fun x ↦ (w x.1).edgeAt x.2 ∈ E_U).card := by
        dsimp only [m_U]
        exact Finset.sum_card_fiberwise_eq_card_filter idxSet E_U fun x ↦ (w x.1).edgeAt x.2
      rw [h1, Finset.filter_true_of_mem fun x hx ↦ hE_eq ▸ Finset.mem_image_of_mem _ hx]
    have hidx : idxSet.card + K = 2 * (Fintype.card q * p_val) := by
      rw [Finset.card_sigma, show K = ∑ i, (S i).card from rfl, ← Finset.sum_add_distrib]
      calc
        ∑ i : q, ((S i)ᶜ.card + (S i).card) = ∑ _i : q, 2 * p_val :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Finset.card_compl_add_card, Fintype.card_fin]
        _ = 2 * (Fintype.card q * p_val) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
    rw [hfib, hidx]
  have h2E : 2 * E_U.card ≤ ∑ e ∈ E_U, m_U e := by
    calc
      2 * E_U.card = ∑ _e ∈ E_U, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ E_U, m_U e := Finset.sum_le_sum fun e he ↦ hmult e he
  have hexcess : ∑ e ∈ E_U, (m_U e - 4) + 2 * E_U.card ≤ ∑ e ∈ E_U, m_U e := by
    calc
      ∑ e ∈ E_U, (m_U e - 4) + 2 * E_U.card = ∑ e ∈ E_U, ((m_U e - 4) + 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ E_U, m_U e := Finset.sum_le_sum fun e he ↦ by
            have he2 : 2 ≤ m_U e := hmult e he; omega
  have harith : ∀ nv nE nA nK nm nex P : ℕ, nA ≤ nK → nv ≤ nE + nA → nm + nK = 2 * P →
      2 * nE ≤ nm → nex + 2 * nE ≤ nm → 2 * nv ≤ 2 * P + nK ∧ nex + 2 * nv ≤ 2 * P + nK := by
    intros; omega
  exact harith V.card E_U.card A.card K (∑ e ∈ E_U, m_U e) (∑ e ∈ E_U, (m_U e - 4))
    (Fintype.card q * p_val) hA_card hVE hsum_m h2E hexcess

private lemma card_walkFamily_fiber_le (q p m n : ℕ) (rv cv : Fin (q * p + 1)) :
    (Finset.univ.filter fun w : Fin q → BipartiteClosedWalk (Fin m) (Fin n) p ↦
      (Finset.univ.biUnion fun i ↦ (w i).rowFinset).card = rv.val ∧
      (Finset.univ.biUnion fun i ↦ (w i).colFinset).card = cv.val).card ≤
      (q * p) ^ (2 * q * p) * m ^ rv.val * n ^ cv.val := by
  classical
  let F := Finset.univ.filter fun w : Fin q → BipartiteClosedWalk (Fin m) (Fin n) p ↦
    (Finset.univ.biUnion fun i ↦ (w i).rowFinset).card = rv.val ∧
    (Finset.univ.biUnion fun i ↦ (w i).colFinset).card = cv.val
  let T := (Fin q → Fin p → Fin rv.val) × (Fin q → Fin p → Fin cv.val) ×
    (Fin rv.val → Fin m) × (Fin cv.val → Fin n)
  let φ : F → T := fun ⟨w, hw⟩ ↦
    let eR := (Finset.univ.biUnion fun i ↦ (w i).rowFinset).orderIsoOfFin
      (Finset.mem_filter.mp hw).2.1
    let eC := (Finset.univ.biUnion fun i ↦ (w i).colFinset).orderIsoOfFin
      (Finset.mem_filter.mp hw).2.2
    (fun i t ↦ eR.symm ⟨(w i).row t, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      (BipartiteClosedWalk.mem_rowFinset _ _).mpr ⟨t, rfl⟩⟩⟩,
     fun i t ↦ eC.symm ⟨(w i).col t, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      (BipartiteClosedWalk.mem_colFinset _ _).mpr ⟨t, rfl⟩⟩⟩,
     fun a ↦ (eR a).val, fun b ↦ (eC b).val)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun x : T ↦ x.2.1) heq
    have h3 := congrArg (fun x : T ↦ x.2.2.1) heq
    have h4 := congrArg (fun x : T ↦ x.2.2.2) heq
    apply Subtype.ext; funext i; ext t
    · let eR₁ := (Finset.univ.biUnion fun i ↦ (w₁ i).rowFinset).orderIsoOfFin
        (Finset.mem_filter.mp hw₁).2.1
      let eR₂ := (Finset.univ.biUnion fun i ↦ (w₂ i).rowFinset).orderIsoOfFin
        (Finset.mem_filter.mp hw₂).2.1
      have ha1 : eR₁.symm ⟨(w₁ i).row t, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          (BipartiteClosedWalk.mem_rowFinset _ _).mpr ⟨t, rfl⟩⟩⟩ =
          eR₂.symm ⟨(w₂ i).row t, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          (BipartiteClosedWalk.mem_rowFinset _ _).mpr ⟨t, rfl⟩⟩⟩ :=
        congrFun (congrFun h1 i) t
      have ha3 : ∀ a, (eR₁ a).val = (eR₂ a).val := congrFun h3
      have hrt₁ : (w₁ i).row t = (eR₁ (eR₁.symm ⟨(w₁ i).row t, Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, (BipartiteClosedWalk.mem_rowFinset _ _).mpr ⟨t, rfl⟩⟩⟩)).val := by
        simp
      have hrt₂ : (w₂ i).row t = (eR₂ (eR₂.symm ⟨(w₂ i).row t, Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, (BipartiteClosedWalk.mem_rowFinset _ _).mpr ⟨t, rfl⟩⟩⟩)).val := by
        simp
      rw [hrt₁, congrArg (fun a ↦ (eR₁ a).val) ha1, ha3 _, ← hrt₂]
    · let eC₁ := (Finset.univ.biUnion fun i ↦ (w₁ i).colFinset).orderIsoOfFin
        (Finset.mem_filter.mp hw₁).2.2
      let eC₂ := (Finset.univ.biUnion fun i ↦ (w₂ i).colFinset).orderIsoOfFin
        (Finset.mem_filter.mp hw₂).2.2
      have hb1 : eC₁.symm ⟨(w₁ i).col t, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          (BipartiteClosedWalk.mem_colFinset _ _).mpr ⟨t, rfl⟩⟩⟩ =
          eC₂.symm ⟨(w₂ i).col t, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          (BipartiteClosedWalk.mem_colFinset _ _).mpr ⟨t, rfl⟩⟩⟩ :=
        congrFun (congrFun h2 i) t
      have hb4 : ∀ b, (eC₁ b).val = (eC₂ b).val := congrFun h4
      have hct₁ : (w₁ i).col t = (eC₁ (eC₁.symm ⟨(w₁ i).col t, Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, (BipartiteClosedWalk.mem_colFinset _ _).mpr ⟨t, rfl⟩⟩⟩)).val := by
        simp
      have hct₂ : (w₂ i).col t = (eC₂ (eC₂.symm ⟨(w₂ i).col t, Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, (BipartiteClosedWalk.mem_colFinset _ _).mpr ⟨t, rfl⟩⟩⟩)).val := by
        simp
      rw [hct₁, congrArg (fun b ↦ (eC₁ b).val) hb1, hb4 _, ← hct₂]
  have hT_card :
      Fintype.card T = rv.val ^ (q * p) * cv.val ^ (q * p) * m ^ rv.val * n ^ cv.val := by
    simp only [T, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]
    ring
  have hrp : rv.val ^ (q * p) * cv.val ^ (q * p) ≤ (q * p) ^ (2 * q * p) := by
    rw [show 2 * q * p = q * p + q * p by ring, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.lt_succ_iff.mp rv.isLt) _)
      (Nat.pow_le_pow_left (Nat.lt_succ_iff.mp cv.isLt) _)
  calc
    F.card ≤ Fintype.card T := by
        rw [← Fintype.card_coe F]; exact Fintype.card_le_of_injective φ hφ_inj
    _ = rv.val ^ (q * p) * cv.val ^ (q * p) * m ^ rv.val * n ^ cv.val := hT_card
    _ ≤ (q * p) ^ (2 * q * p) * m ^ rv.val * n ^ cv.val :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrp)

private lemma card_vertUnion_eq_row_add_col {q p m n : ℕ}
    (w : Fin q → BipartiteClosedWalk (Fin m) (Fin n) p) :
    (Finset.univ.biUnion fun i ↦ (w i).vertexFinset).card =
      (Finset.univ.biUnion fun i ↦ (w i).rowFinset).card +
      (Finset.univ.biUnion fun i ↦ (w i).colFinset).card := by
  have heq : (Finset.univ.biUnion fun i ↦ (w i).vertexFinset) =
      (Finset.univ.biUnion fun i ↦ (w i).rowFinset).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ.biUnion fun i ↦ (w i).colFinset).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map, Function.Embedding.coeFn_mk, BipartiteClosedWalk.mem_vertexFinset,
      BipartiteClosedWalk.mem_rowFinset, BipartiteClosedWalk.mem_colFinset]
    constructor
    · rintro ⟨i, ⟨t, rfl⟩ | ⟨t, rfl⟩⟩
      · exact Or.inl ⟨(w i).row t, ⟨i, t, rfl⟩, rfl⟩
      · exact Or.inr ⟨(w i).col t, ⟨i, t, rfl⟩, rfl⟩
    · rintro (⟨r, ⟨i, t, rfl⟩, rfl⟩ | ⟨c, ⟨i, t, rfl⟩, rfl⟩)
      · exact ⟨i, Or.inl ⟨t, rfl⟩⟩
      · exact ⟨i, Or.inr ⟨t, rfl⟩⟩
  rw [heq, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]
    intro _ hv1 hv2
    rcases Finset.mem_map.mp hv1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hv2 with ⟨_, _, h⟩
    cases h

theorem sum_walkFamily_le_of_bound {q p m n : ℕ}
    (f : (Fin q → BipartiteClosedWalk (Fin m) (Fin n) p) → ℝ)
    (B : ℕ → ℝ) (hB0 : ∀ v, 0 ≤ B v)
    (hB : ∀ w, f w ≤ B (Finset.univ.biUnion fun i ↦ (w i).vertexFinset).card) :
    ∑ w : Fin q → BipartiteClosedWalk (Fin m) (Fin n) p, f w ≤
      ∑ rv : Fin (q * p + 1), ∑ cv : Fin (q * p + 1),
        ((q * p : ℝ) ^ (2 * q * p) * (m : ℝ) ^ rv.val * (n : ℝ) ^ cv.val) *
          B (rv.val + cv.val) := by
  classical
  let fiber : Fin (q * p + 1) × Fin (q * p + 1) →
      Finset (Fin q → BipartiteClosedWalk (Fin m) (Fin n) p) := fun rc ↦
    Finset.univ.filter fun w ↦
      (Finset.univ.biUnion fun i ↦ (w i).rowFinset).card = rc.1.val ∧
      (Finset.univ.biUnion fun i ↦ (w i).colFinset).card = rc.2.val
  have hpart : (Finset.univ : Finset (Fin q → BipartiteClosedWalk (Fin m) (Fin n) p)) =
      Finset.univ.biUnion fiber := by
    ext w
    rw [Finset.mem_biUnion]
    refine ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩
    have hr : (Finset.univ.biUnion fun i ↦ (w i).rowFinset).card < q * p + 1 :=
      lt_of_le_of_lt ((Finset.card_biUnion_le).trans
        ((Finset.sum_le_sum fun i _ ↦ (Finset.card_image_le).trans_eq (Fintype.card_fin p)).trans_eq
          (by simp))) (Nat.lt_succ_self _)
    have hc : (Finset.univ.biUnion fun i ↦ (w i).colFinset).card < q * p + 1 :=
      lt_of_le_of_lt ((Finset.card_biUnion_le).trans
        ((Finset.sum_le_sum fun i _ ↦ (Finset.card_image_le).trans_eq (Fintype.card_fin p)).trans_eq
          (by simp))) (Nat.lt_succ_self _)
    exact ⟨⟨⟨_, hr⟩, ⟨_, hc⟩⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (q * p + 1) × Fin (q * p + 1)))
      fiber := by
    intro rc₁ _ rc₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    exact hne (Prod.ext (Fin.ext (hw1.1.symm.trans hw2.1)) (Fin.ext (hw1.2.symm.trans hw2.2)))
  rw [hpart, Finset.sum_biUnion hdisj, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun rv _ ↦ Finset.sum_le_sum fun cv _ ↦ ?_
  have hfib_le :
      ∑ w ∈ fiber (rv, cv), f w ≤ ((fiber (rv, cv)).card : ℝ) * B (rv.val + cv.val) := by
    calc
      ∑ w ∈ fiber (rv, cv), f w ≤ (fiber (rv, cv)).card • B (rv.val + cv.val) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun w hw ↦ ?_
          have hv := hB w
          rwa [card_vertUnion_eq_row_add_col, (Finset.mem_filter.mp hw).2.1,
            (Finset.mem_filter.mp hw).2.2] at hv
      _ = ((fiber (rv, cv)).card : ℝ) * B (rv.val + cv.val) := nsmul_eq_mul _ _
  refine hfib_le.trans (mul_le_mul_of_nonneg_right ?_ (hB0 _))
  exact_mod_cast card_walkFamily_fiber_le q p m n rv cv

end ProbabilityTheory
