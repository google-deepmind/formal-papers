module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Carleman Quasi-Analytic Classes and the Denjoy–Carleman Theorem

One-dimensional Carleman classes $\mathcal{C}\{M_n\}$, the sharp constant-$e$ Carleman
inequality (`ProbabilityTheory.sum_geom_mean_le_exp_mul_sum`), the Denjoy–Carleman
characterization of quasi-analyticity for log-convex weight sequences via Bang's 2D-grid
sufficiency and iterated running-average necessity
(`ProbabilityTheory.isQuasianalyticCarleman_carlemanClass_iff`), and the Hankel-moment
specialization on commutative $\mathbb{R}$-algebras
(`ProbabilityTheory.isQuasianalyticCarleman_sqrt_linearMap_pow_iff`).
-/

@[expose] public section

open Filter Set Topology

namespace ProbabilityTheory

/-! ### Section 1: Carleman Classes, Quasi-Analyticity, and Log-Convex Sequences -/

section CarlemanClassDefs

/-- The Carleman class $\mathcal{C}\{M_n\}$ of smooth functions $f : \mathbb{R} \to \mathbb{R}$
admitting constants $\beta, B > 0$ with $|f^{(n)}(x)| \le \beta B^n M_n$ for all $n, x$. -/
def CarlemanClass (M : ℕ → ℝ) : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f ∧
    ∃ β B : ℝ, 0 < β ∧ 0 < B ∧ ∀ n : ℕ, ∀ x : ℝ, |iteratedDeriv n f x| ≤ β * B ^ n * M n}

/-- Definitional unfolding of `ProbabilityTheory.CarlemanClass`. -/
lemma carlemanClass_def (M : ℕ → ℝ) :
    CarlemanClass M = {f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∃ β B : ℝ, 0 < β ∧ 0 < B ∧ ∀ n : ℕ, ∀ x : ℝ, |iteratedDeriv n f x| ≤ β * B ^ n * M n} :=
  rfl

@[simp, grind =]
lemma mem_carlemanClass_iff {M : ℕ → ℝ} {f : ℝ → ℝ} :
    f ∈ CarlemanClass M ↔ ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∃ β B : ℝ, 0 < β ∧ 0 < B ∧ ∀ n : ℕ, ∀ x : ℝ, |iteratedDeriv n f x| ≤ β * B ^ n * M n :=
  Iff.rfl

/-- Single-constant characterization of `CarlemanClass M`: $\beta B^n M_n \iff C^{n+1} M_n$. -/
theorem mem_carlemanClass_iff_exists_pow {M : ℕ → ℝ} {f : ℝ → ℝ} :
    f ∈ CarlemanClass M ↔ ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ x : ℝ, |iteratedDeriv n f x| ≤ C ^ (n + 1) * M n := by
  refine ⟨fun ⟨hf, β, B, hβ, hB, hb⟩ ↦ ⟨hf, max β B, lt_max_of_lt_left hβ, fun n x ↦ ?_⟩,
    fun ⟨hf, C, hC, hb⟩ ↦ ⟨hf, C, C, hC, hC, fun n x ↦ by simpa [pow_succ'] using hb n x⟩⟩
  have hMn : 0 ≤ M n :=
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hb n 0)) (mul_pos hβ (pow_pos hB n))
  refine (hb n x).trans ?_; rw [pow_succ']; gcongr
  · exact le_max_left β B
  · exact le_max_right β B

lemma zero_mem_carlemanClass {M : ℕ → ℝ} (hM : ∀ n : ℕ, 0 ≤ M n) :
    (0 : ℝ → ℝ) ∈ CarlemanClass M :=
  ⟨contDiff_const, 1, 1, one_pos, one_pos, fun n _ ↦ by simp [iteratedDeriv_const_zero, hM n]⟩

lemma carlemanClass_mono {M N : ℕ → ℝ} (hMN : ∀ n : ℕ, M n ≤ N n) :
    CarlemanClass M ⊆ CarlemanClass N := fun _ ⟨hf, β, B, hβ, hB, hb⟩ ↦
  ⟨hf, β, B, hβ, hB, fun n x ↦ (hb n x).trans
    (mul_le_mul_of_nonneg_left (hMN n) (mul_pos hβ (pow_pos hB n)).le)⟩

lemma carlemanClass_smul {M : ℕ → ℝ} {c : ℝ} (hc : 0 < c) :
    CarlemanClass (fun n ↦ c * M n) = CarlemanClass M := by
  ext f; simp only [mem_carlemanClass_iff]
  refine ⟨fun ⟨hf, β, B, hβ, hB, hb⟩ ↦ ⟨hf, β * c, B, mul_pos hβ hc, hB, fun n x ↦ by
      linarith [hb n x, show β * B ^ n * (c * M n) = β * c * B ^ n * M n by ring]⟩,
    fun ⟨hf, β, B, hβ, hB, hb⟩ ↦ ⟨hf, β / c, B, div_pos hβ hc, hB, fun n x ↦ by
      have : β / c * B ^ n * (c * M n) = β * B ^ n * M n := by field_simp
      linarith [hb n x]⟩⟩

lemma carlemanClass_mul_pow {M : ℕ → ℝ} {r : ℝ} (hr : 0 < r) :
    CarlemanClass (fun n ↦ r ^ n * M n) = CarlemanClass M := by
  ext f; simp only [mem_carlemanClass_iff]
  refine ⟨fun ⟨hf, β, B, hβ, hB, hb⟩ ↦ ⟨hf, β, B * r, hβ, mul_pos hB hr, fun n x ↦ by
      have : β * (B * r) ^ n * M n = β * B ^ n * (r ^ n * M n) := by rw [mul_pow]; ring
      linarith [hb n x]⟩,
    fun ⟨hf, β, B, hβ, hB, hb⟩ ↦ ⟨hf, β, B / r, hβ, div_pos hB hr, fun n x ↦ by
      have : β * (B / r) ^ n * (r ^ n * M n) = β * B ^ n * M n := by rw [div_pow]; field_simp
      linarith [hb n x]⟩⟩

private lemma iteratedDeriv_comp_add (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    iteratedDeriv n (fun x ↦ f (x + x₀)) = fun x ↦ iteratedDeriv n f (x + x₀) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    exact deriv_comp_add_const _ x₀ x

private lemma iteratedDeriv_comp_mul (f : ℝ → ℝ) (c : ℝ) (n : ℕ) :
    iteratedDeriv n (fun x ↦ f (c * x)) = fun x ↦ c ^ n * iteratedDeriv n f (c * x) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_succ, ih, deriv_const_mul_field]
    have hd : deriv (fun x ↦ iteratedDeriv n f (c * x)) x =
        c * deriv (iteratedDeriv n f) (c * x) := by
      simpa [smul_eq_mul] using deriv_comp_mul_left (f := iteratedDeriv n f) (c := c) (x := x)
    rw [hd, pow_succ]; ring

lemma comp_add_mem_carlemanClass {M : ℕ → ℝ} {f : ℝ → ℝ} (hf : f ∈ CarlemanClass M) (x₀ : ℝ) :
    (fun x ↦ f (x + x₀)) ∈ CarlemanClass M := by
  rcases hf with ⟨hdiff, β, B, hβ, hB, hb⟩
  exact ⟨hdiff.comp (contDiff_id.add contDiff_const), β, B, hβ, hB, fun n x ↦ by
    rw [iteratedDeriv_comp_add]; exact hb n (x + x₀)⟩

lemma comp_mul_mem_carlemanClass {M : ℕ → ℝ} {f : ℝ → ℝ} (hf : f ∈ CarlemanClass M) (c : ℝ) :
    (fun x ↦ f (c * x)) ∈ CarlemanClass M := by
  rcases hf with ⟨hdiff, β, B, hβ, hB, hb⟩
  refine ⟨hdiff.comp (contDiff_const.mul contDiff_id), β, B * max |c| 1, hβ,
    mul_pos hB (lt_max_of_lt_right one_pos), fun n x ↦ ?_⟩
  rw [iteratedDeriv_comp_mul, abs_mul, abs_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg c) (le_max_left |c| 1) n) (hb n (c * x))
    (abs_nonneg _) (pow_nonneg (le_trans (abs_nonneg c) (le_max_left _ _)) n)).trans_eq
    (by rw [mul_pow]; ring)

/-- A class $\mathcal{C}$ of functions $\mathbb{R} \to \mathbb{R}$ is *quasi-analytic* in the
sense of Carleman if $f \in \mathcal{C}$ with $f^{(n)}(0) = 0$ for all $n$ implies $f = 0$. -/
def IsQuasianalyticCarleman (𝒞 : Set (ℝ → ℝ)) : Prop :=
  ∀ f ∈ 𝒞, (∀ n : ℕ, iteratedDeriv n f 0 = 0) → f = 0

/-- Definitional unfolding of `ProbabilityTheory.IsQuasianalyticCarleman`. -/
lemma isQuasianalyticCarleman_def (𝒞 : Set (ℝ → ℝ)) :
    IsQuasianalyticCarleman 𝒞 = (∀ f ∈ 𝒞, (∀ n : ℕ, iteratedDeriv n f 0 = 0) → f = 0) := rfl

@[simp, grind =]
lemma isQuasianalyticCarleman_iff {𝒞 : Set (ℝ → ℝ)} :
    IsQuasianalyticCarleman 𝒞 ↔ ∀ f ∈ 𝒞, (∀ n : ℕ, iteratedDeriv n f 0 = 0) → f = 0 := Iff.rfl

lemma IsQuasianalyticCarleman.anti {𝒞₁ 𝒞₂ : Set (ℝ → ℝ)} (hsub : 𝒞₁ ⊆ 𝒞₂)
    (h₂ : IsQuasianalyticCarleman 𝒞₂) : IsQuasianalyticCarleman 𝒞₁ :=
  fun f hf h0 ↦ h₂ f (hsub hf) h0

/-- Translation invariance of `CarlemanClass M` implies that vanishing of all derivatives at $0$
characterizes quasi-analyticity at every base point $x_0 \in \mathbb{R}$. -/
theorem isQuasianalyticCarleman_carlemanClass_iff_forall_point {M : ℕ → ℝ} :
    IsQuasianalyticCarleman (CarlemanClass M) ↔
      ∀ f ∈ CarlemanClass M, ∀ x₀ : ℝ, (∀ n : ℕ, iteratedDeriv n f x₀ = 0) → f = 0 := by
  refine ⟨fun hqa f hf x₀ h0 ↦ ?_, fun h f hf h0 ↦ h f hf 0 h0⟩
  have hshift := hqa (fun x ↦ f (x + x₀)) (comp_add_mem_carlemanClass hf x₀) fun n ↦ by
    rw [iteratedDeriv_comp_add]; simpa using h0 n
  ext x; simpa using congr_fun hshift (x - x₀)

/-- Carleman's divergence condition for $M : \mathbb{N} \to \mathbb{R}$: either some $M_{n+1} \le 0$
or $\sum_{n=0}^\infty M_{n+1}^{-1/(n+1)}$ diverges, guarding against totalized `0 ^ (-1/(n+1))`. -/
def SatisfiesCarlemanSeries (M : ℕ → ℝ) : Prop :=
  (∃ n : ℕ, M (n + 1) ≤ 0) ∨ ¬ Summable (fun n : ℕ ↦ (M (n + 1)) ^ (-(1 : ℝ) / ((n : ℝ) + 1)))

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesCarlemanSeries`. -/
lemma satisfiesCarlemanSeries_def (M : ℕ → ℝ) :
    SatisfiesCarlemanSeries M = ((∃ n : ℕ, M (n + 1) ≤ 0) ∨
      ¬ Summable (fun n : ℕ ↦ (M (n + 1)) ^ (-(1 : ℝ) / ((n : ℝ) + 1)))) := rfl

@[simp, grind =]
lemma satisfiesCarlemanSeries_iff {M : ℕ → ℝ} :
    SatisfiesCarlemanSeries M ↔ (∃ n : ℕ, M (n + 1) ≤ 0) ∨
      ¬ Summable (fun n : ℕ ↦ (M (n + 1)) ^ (-(1 : ℝ) / ((n : ℝ) + 1))) := Iff.rfl

lemma satisfiesCarlemanSeries_of_exists_nonpos {M : ℕ → ℝ} (h : ∃ n : ℕ, M (n + 1) ≤ 0) :
    SatisfiesCarlemanSeries M := Or.inl h

lemma satisfiesCarlemanSeries_iff_not_summable {M : ℕ → ℝ} (hM : ∀ n : ℕ, 0 < M (n + 1)) :
    SatisfiesCarlemanSeries M ↔
      ¬ Summable (fun n : ℕ ↦ (M (n + 1)) ^ (-(1 : ℝ) / ((n : ℝ) + 1))) := by
  simp only [satisfiesCarlemanSeries_iff, or_iff_right_iff_imp]
  rintro ⟨n, hn⟩; exact absurd (hM n) (not_lt_of_ge hn)

/-- A nonnegative sequence $M : \mathbb{N} \to \mathbb{R}$ is *log-convex* if
$M_{n+1}^2 \le M_n M_{n+2}$ for all $n \in \mathbb{N}$. -/
def IsLogConvexSeq (M : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ M n) ∧ ∀ n : ℕ, M (n + 1) ^ 2 ≤ M n * M (n + 2)

/-- Definitional unfolding of `ProbabilityTheory.IsLogConvexSeq`. -/
lemma isLogConvexSeq_def (M : ℕ → ℝ) :
    IsLogConvexSeq M = ((∀ n : ℕ, 0 ≤ M n) ∧ ∀ n : ℕ, M (n + 1) ^ 2 ≤ M n * M (n + 2)) := rfl

@[simp, grind =]
lemma isLogConvexSeq_iff {M : ℕ → ℝ} :
    IsLogConvexSeq M ↔ (∀ n : ℕ, 0 ≤ M n) ∧ ∀ n : ℕ, M (n + 1) ^ 2 ≤ M n * M (n + 2) := Iff.rfl

lemma IsLogConvexSeq.pos_of_forall_succ_pos {M : ℕ → ℝ} (hlog : IsLogConvexSeq M)
    (hpos : ∀ n : ℕ, 0 < M (n + 1)) : ∀ n : ℕ, 0 < M n
  | 0 => by
    by_contra h0; have hsq := hlog.2 0; rw [le_antisymm (not_lt.mp h0) (hlog.1 0), zero_mul] at hsq
    exact (hpos 0).ne' (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  | n + 1 => hpos n

lemma IsLogConvexSeq.antitone_ratio {M : ℕ → ℝ} (hlog : IsLogConvexSeq M)
    (hpos : ∀ n : ℕ, 0 < M n) : Antitone (fun n : ℕ ↦ M n / M (n + 1)) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [div_le_div_iff₀ (hpos (n + 2)) (hpos (n + 1))]; simpa [sq, mul_comm] using hlog.2 n

end CarlemanClassDefs

/-! ### Section 2: Carleman's Inequality and Log-Convex Series Equivalence -/

section CarlemanInequality

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Carleman's inequality** with the sharp constant $e$: for any nonnegative sequence $x$,
$\sum_{n=0}^{N-1} (\prod_{k=0}^{n} x_k)^{1/(n+1)} \le e \sum_{k=0}^{N-1} x_k$. -/
theorem sum_geom_mean_le_exp_mul_sum {x : ℕ → ℝ} (hx : ∀ k : ℕ, 0 ≤ x k) (N : ℕ) :
    ∑ n ∈ Finset.range N, (∏ k ∈ Finset.range (n + 1), x k) ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤
      Real.exp 1 * ∑ k ∈ Finset.range N, x k := by
  let B : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ k
  have hB : ∀ k, 0 < B k := fun k ↦ pow_pos (by positivity) k
  let c : ℕ → ℝ := fun k ↦ B (k + 1) / B k
  have hc : ∀ k, 0 < c k := fun k ↦ div_pos (hB (k + 1)) (hB k)
  have hprod_c : ∀ n, ∏ k ∈ Finset.range (n + 1), c k = ((n : ℝ) + 2) ^ (n + 1) := by
    intro n; induction n with
    | zero => simp [c, B]; norm_num
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, show ((n : ℝ) + 2) ^ (n + 1) = B (n + 1) by simp [B]; ring]
      dsimp only [c]; rw [mul_div_cancel₀ _ (hB (n + 1)).ne']
      simp only [B, Nat.cast_add, Nat.cast_one]; ring
  have hterm : ∀ n, (∏ k ∈ Finset.range (n + 1), x k) ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * ∑ k ∈ Finset.range (n + 1), c k * x k := fun n ↦ by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have ham := Real.geom_mean_le_arith_mean_weighted (Finset.range (n + 1))
      (fun _ ↦ (1 : ℝ) / ((n : ℝ) + 1)) (fun k ↦ c k * x k)
      (fun _ _ ↦ by positivity) (by simp [Finset.sum_const, hn1.ne'])
      (fun k _ ↦ mul_nonneg (hc k).le (hx k))
    rw [← finset_prod_rpow_eq _ _ _ (fun k _ ↦ mul_nonneg (hc k).le (hx k)),
      Finset.prod_mul_distrib, Real.mul_rpow (Finset.prod_nonneg fun k _ ↦ (hc k).le)
        (Finset.prod_nonneg fun k _ ↦ hx k), hprod_c n, ← Real.rpow_natCast,
      ← Real.rpow_mul hn2.le, show ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 by
        push_cast; field_simp, Real.rpow_one, ← Finset.mul_sum] at ham
    exact ((le_div_iff₀' hn2).mpr ham).trans_eq (by field_simp)
  have hswap : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
        (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (c k * x k) =
      ∑ k ∈ Finset.range N,
        (c k * ∑ n ∈ Finset.Ico k N, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) * x k := by
    trans ∑ p ∈ (Finset.range N).sigma (fun n ↦ Finset.range (n + 1)),
        (1 / (((p.1 : ℝ) + 1) * ((p.1 : ℝ) + 2))) * (c p.2 * x p.2)
    · exact (Finset.sum_sigma (Finset.range N) (fun n ↦ Finset.range (n + 1))
        (fun p ↦ (1 / (((p.1 : ℝ) + 1) * ((p.1 : ℝ) + 2))) * (c p.2 * x p.2))).symm
    trans ∑ p ∈ (Finset.range N).sigma (fun k ↦ Finset.Ico k N),
        (1 / (((p.2 : ℝ) + 1) * ((p.2 : ℝ) + 2))) * (c p.1 * x p.1)
    · refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩)
        (fun ⟨n, k⟩ hp ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢; omega)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
        (fun ⟨k, n⟩ hp ↦ by
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp
          exact ⟨⟨n, k⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
            ⟨Finset.mem_range.mpr hp.2.2, Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2.1)⟩), rfl⟩)
        (fun _ _ ↦ rfl)
    · rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htele : ∀ k < N, ∑ n ∈ Finset.Ico k N, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) ≤
      1 / ((k : ℝ) + 1) := fun k hk ↦ by
    simp_rw [show ∀ n : ℕ, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
      -(1 / (((n + 1 : ℕ) : ℝ) + 1) - 1 / ((n : ℝ) + 1)) by intro n; push_cast; field_simp; ring]
    rw [Finset.sum_neg_distrib, Finset.sum_Ico_sub (f := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) hk.le]
    linarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity]
  have hck : ∀ k : ℕ, c k * (1 / ((k : ℝ) + 1)) ≤ Real.exp 1 := fun k ↦ by
    rw [show c k * (1 / ((k : ℝ) + 1)) = (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) by
      dsimp only [c, B]
      rw [show (1 : ℝ) + 1 / ((k : ℝ) + 1) = ((k : ℝ) + 2) / ((k : ℝ) + 1) by field_simp; ring,
        div_pow, Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
        pow_succ ((k : ℝ) + 1) k]; field_simp]
    calc (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1)
        ≤ (Real.exp (1 / ((k : ℝ) + 1))) ^ (k + 1) := by
          gcongr; linarith [Real.add_one_le_exp (1 / ((k : ℝ) + 1))]
      _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; field_simp
  calc ∑ n ∈ Finset.range N, (∏ k ∈ Finset.range (n + 1), x k) ^ ((1 : ℝ) / ((n : ℝ) + 1))
      ≤ ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
          (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (c k * x k) :=
        Finset.sum_le_sum fun n _ ↦ by rw [← Finset.mul_sum]; exact hterm n
    _ = ∑ k ∈ Finset.range N,
          (c k * ∑ n ∈ Finset.Ico k N, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) * x k := hswap
    _ ≤ ∑ k ∈ Finset.range N, Real.exp 1 * x k := Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (htele k (Finset.mem_range.mp hk))
          (hc k).le).trans (hck k)) (hx k)
    _ = Real.exp 1 * ∑ k ∈ Finset.range N, x k := by rw [Finset.mul_sum]

/-- For a strictly positive log-convex sequence $M$, the Carleman root series
$\sum M_{n+1}^{-1/(n+1)}$ diverges iff the ratio series $\sum M_n / M_{n+1}$ diverges. -/
theorem satisfiesCarlemanSeries_iff_not_summable_ratio {M : ℕ → ℝ} (hlog : IsLogConvexSeq M)
    (hpos : ∀ n : ℕ, 0 < M n) :
    SatisfiesCarlemanSeries M ↔ ¬ Summable (fun n : ℕ ↦ M n / M (n + 1)) := by
  rw [satisfiesCarlemanSeries_iff_not_summable (fun n ↦ hpos (n + 1)), not_iff_not]
  let a : ℕ → ℝ := fun n ↦ M n / M (n + 1)
  have ha : ∀ n, 0 < a n := fun n ↦ div_pos (hpos n) (hpos (n + 1))
  have hprod : ∀ n, ∏ k ∈ Finset.range (n + 1), a k = M 0 / M (n + 1) := by
    intro n; induction n with
    | zero => simp [a]
    | succ n ih => rw [Finset.prod_range_succ, ih]; dsimp only [a]; field_simp [(hpos _).ne']
  have hroot : ∀ n, (∏ k ∈ Finset.range (n + 1), a k) ^ ((1 : ℝ) / ((n : ℝ) + 1)) =
      (M 0) ^ ((1 : ℝ) / ((n : ℝ) + 1)) * (M (n + 1)) ^ (-(1 : ℝ) / ((n : ℝ) + 1)) := fun n ↦ by
    rw [hprod n, Real.div_rpow (hpos 0).le (hpos (n + 1)).le, div_eq_mul_inv,
      ← Real.rpow_neg (hpos (n + 1)).le, neg_div]
  refine ⟨fun hsum_r ↦ Summable.of_nonneg_of_le (fun n ↦ (ha n).le) (fun n ↦ ?_)
      (hsum_r.mul_left (max (M 0) 1)),
    fun hsum_a ↦ ?_⟩
  · have hpow : a n ^ (n + 1) ≤ ∏ k ∈ Finset.range (n + 1), a k := by
      rw [show a n ^ (n + 1) = ∏ _k ∈ Finset.range (n + 1), a n by simp]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ (ha n).le)
        fun k hk ↦ hlog.antitone_ratio hpos (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    have hle := Real.rpow_le_rpow (z := (1 : ℝ) / ((n : ℝ) + 1))
      (pow_nonneg (ha n).le (n + 1)) hpow (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha n).le,
      show ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 by push_cast; field_simp,
      Real.rpow_one, hroot n] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow (hpos 0).le (le_max_left _ _) (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le (le_max_right _ _)
          (div_le_one_of_le₀ (by linarith) (by positivity))).trans_eq (Real.rpow_one _)))
      (Real.rpow_nonneg (hpos (n + 1)).le _))
  · have hsum_gm : Summable (fun n : ℕ ↦
        (∏ k ∈ Finset.range (n + 1), a k) ^ ((1 : ℝ) / ((n : ℝ) + 1))) :=
      summable_of_sum_range_le (fun _ ↦ Real.rpow_nonneg
        (Finset.prod_nonneg fun k _ ↦ (ha k).le) _) (c := Real.exp 1 * ∑' k, a k) fun N ↦
        (sum_geom_mean_le_exp_mul_sum (fun k ↦ (ha k).le) N).trans (mul_le_mul_of_nonneg_left
          (hsum_a.sum_le_tsum (Finset.range N) (fun k _ ↦ (ha k).le)) (Real.exp_pos 1).le)
    have hmin : 0 < min (M 0) 1 := lt_min (hpos 0) one_pos
    refine Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (hpos (n + 1)).le _) (fun n ↦ ?_)
      (hsum_gm.mul_left (min (M 0) 1)⁻¹)
    rw [hroot n, inv_mul_eq_div, le_div_iff₀' hmin]
    exact mul_le_mul_of_nonneg_right (((Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hmin (min_le_right _ _)
        (div_le_one_of_le₀ (by linarith) (by positivity)))).trans
      (Real.rpow_le_rpow hmin.le (min_le_left _ _) (by positivity)))
      (Real.rpow_nonneg (hpos (n + 1)).le _)

end CarlemanInequality

/-! ### Section 3: Denjoy–Carleman Sufficiency (Bang's 2D-Grid Proof) -/

section DenjoyCarlemanSufficiency

private lemma eq_zero_of_iteratedDeriv_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h0 : ∀ k : ℕ, iteratedDeriv k f 0 = 0) : ∀ m : ℕ, iteratedDeriv m f = 0 → f = 0 := by
  intro m; induction m with
  | zero => intro h; simpa [iteratedDeriv_zero] using h
  | succ m ih =>
    intro hm; apply ih; ext x
    rw [is_const_of_deriv_eq_zero
      (hf.differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m)))
      (fun y ↦ by rw [← iteratedDeriv_succ]; exact congr_fun hm y) x 0, h0 m, Pi.zero_apply]

private lemma bang_vanish_on_nonneg {M : ℕ → ℝ} (hlog : IsLogConvexSeq M)
    (hpos : ∀ n : ℕ, 0 < M n) (hdiv : ¬ Summable (fun n : ℕ ↦ M n / M (n + 1)))
    {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (h0 : ∀ k : ℕ, iteratedDeriv k g 0 = 0)
    (hbound : ∀ k : ℕ, ∀ x : ℝ, |iteratedDeriv k g x| ≤ M k) : ∀ T : ℝ, 0 < T → g T = 0 := by
  intro T hT
  let r : ℕ → ℝ := fun k ↦ M k / M (k + 1)
  have hr : ∀ k, 0 < r k := fun k ↦ div_pos (hpos k) (hpos (k + 1))
  let E : ℕ → ℝ → ℝ := fun k x ↦ sSup ((fun t ↦ |iteratedDeriv k g t| / M k) '' Set.Icc 0 x)
  have hbdd : ∀ k x, BddAbove ((fun t ↦ |iteratedDeriv k g t| / M k) '' Set.Icc 0 x) :=
    fun k _ ↦ ⟨1, by rintro _ ⟨t, _, rfl⟩; exact (div_le_one (hpos k)).mpr (hbound k t)⟩
  have hE1 : ∀ k x, 0 ≤ x → E k x ≤ 1 := fun k x hx ↦
    csSup_le ⟨|iteratedDeriv k g 0| / M k, 0, ⟨le_rfl, hx⟩, rfl⟩
      (by rintro _ ⟨t, _, rfl⟩; exact (div_le_one (hpos k)).mpr (hbound k t))
  have hE0 : ∀ k x, 0 ≤ x → 0 ≤ E k x := fun k x hx ↦
    (div_nonneg (abs_nonneg _) (hpos k).le).trans (le_csSup (hbdd k x) ⟨0, ⟨le_rfl, hx⟩, rfl⟩)
  have hE_step : ∀ k a b, 0 ≤ a → a ≤ b → E k b ≤ E k a + ((b - a) / r k) * E (k + 1) b := by
    intro k a b ha hab; have hb := ha.trans hab
    refine csSup_le ⟨|iteratedDeriv k g 0| / M k, 0, ⟨le_rfl, hb⟩, rfl⟩ ?_
    rintro _ ⟨t, ⟨ht0, htb⟩, rfl⟩
    by_cases hta : t ≤ a
    · exact (le_csSup (hbdd k a) ⟨t, ⟨ht0, hta⟩, rfl⟩).trans (le_add_of_nonneg_right
        (mul_nonneg (div_nonneg (sub_nonneg.mpr hab) (hr k).le) (hE0 (k + 1) b hb)))
    · push Not at hta
      have hdk := hg.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k))
      obtain ⟨c, ⟨hac, hct⟩, hc⟩ := exists_deriv_eq_slope (iteratedDeriv k g) hta
        hdk.continuous.continuousOn hdk.differentiableOn
      have hsl : iteratedDeriv k g t - iteratedDeriv k g a =
          (t - a) * iteratedDeriv (k + 1) g c := by
        rw [iteratedDeriv_succ, hc, mul_div_cancel₀ _ (sub_pos.mpr hta).ne']
      have habs : |iteratedDeriv k g t| ≤
          |iteratedDeriv k g a| + (b - a) * |iteratedDeriv (k + 1) g c| := by
        have h1 : |iteratedDeriv k g t| ≤
            |iteratedDeriv k g a| + |iteratedDeriv k g t - iteratedDeriv k g a| := by
          simpa using abs_add_le (iteratedDeriv k g a) (iteratedDeriv k g t - iteratedDeriv k g a)
        rw [hsl, abs_mul, abs_of_pos (sub_pos.mpr hta)] at h1; exact h1.trans (by gcongr)
      calc |iteratedDeriv k g t| / M k
          ≤ (|iteratedDeriv k g a| + (b - a) * |iteratedDeriv (k + 1) g c|) / M k :=
            div_le_div_of_nonneg_right habs (hpos k).le
        _ = |iteratedDeriv k g a| / M k +
              ((b - a) / r k) * (|iteratedDeriv (k + 1) g c| / M (k + 1)) := by
            dsimp only [r]; field_simp [(hpos k).ne', (hpos (k + 1)).ne']
        _ ≤ E k a + ((b - a) / r k) * E (k + 1) b := by
            gcongr
            · exact le_csSup (hbdd k a) ⟨a, ⟨ha, le_rfl⟩, rfl⟩
            · exact div_nonneg (sub_nonneg.mpr hab) (hr k).le
            · exact le_csSup (hbdd (k + 1) b) ⟨c, ⟨ha.trans hac.le, hct.le.trans htb⟩, rfl⟩
  have hpow : ∀ m : ℕ, |g T| / M 0 ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
    have hdiv_s : ¬ Summable (fun j : ℕ ↦ (1 / 4 : ℝ) * r (j + m)) := fun hsum ↦ hdiv
      ((summable_nat_add_iff m).mp (by simpa using hsum.mul_left (4 : ℝ)))
    obtain ⟨N, hSN⟩ : ∃ N : ℕ, T ≤ ∑ j ∈ Finset.range N, (1 / 4 : ℝ) * r (j + m) := by
      by_contra hlt; push Not at hlt
      exact hdiv_s (summable_of_sum_range_le
        (fun j ↦ mul_nonneg (by norm_num) (hr (j + m)).le) fun N ↦ (hlt N).le)
    let S : ℝ := ∑ j ∈ Finset.range N, (1 / 4 : ℝ) * r (j + m)
    have hS : 0 < S := hT.trans_le hSN
    let h : ℕ → ℝ := fun j ↦ (T / S) * ((1 / 4 : ℝ) * r (j + m))
    have hh0 : ∀ j, 0 ≤ h j := fun j ↦
      mul_nonneg (div_nonneg hT.le hS.le) (mul_nonneg (by norm_num) (hr (j + m)).le)
    let x : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.Ico j N, h i
    have hx0 : ∀ j, 0 ≤ x j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hh0 i
    have hgrid : ∀ d j, j ≤ N → N - j = d → ∀ s k, k + s = j + m → E k (x j) ≤ (1 / 2 : ℝ) ^ s := by
      intro d; induction d with
      | zero => intro j hj hd s k _; rw [show j = N by omega]; simp [x, E, h0 k]
      | succ d ih_d =>
        intro j hj hd s; have hjlt : j < N := by omega
        induction s with
        | zero => intro k _; simpa using hE1 k (x j) (hx0 j)
        | succ s ih_s =>
          intro k hks
          have hxs : x j - x (j + 1) = h j := by
            dsimp only [x]; rw [Finset.sum_eq_sum_Ico_succ_bot hjlt]; ring
          have hst := hE_step k (x (j + 1)) (x j) (hx0 (j + 1)) (by linarith [hxs, hh0 j])
          rw [hxs] at hst
          have hrat : h j / r k ≤ 1 / 4 := (div_le_iff₀ (hr k)).mpr
            ((mul_le_of_le_one_left (mul_nonneg (by norm_num) (hr (j + m)).le)
              ((div_le_one hS).mpr hSN)).trans
              (mul_le_mul_of_nonneg_left (hlog.antitone_ratio hpos (by omega)) (by norm_num)))
          calc E k (x j) ≤ E k (x (j + 1)) + (h j / r k) * E (k + 1) (x j) := hst
            _ ≤ (1 / 2 : ℝ) ^ (s + 2) + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ s := by
                gcongr
                · exact ih_d (j + 1) (by omega) (by omega) (s + 2) k (by omega)
                · exact hE0 (k + 1) (x j) (hx0 j)
                · exact ih_s (k + 1) (by omega)
            _ = (1 / 2 : ℝ) ^ (s + 1) := by ring
    have hE0T := hgrid N 0 (Nat.zero_le N) (Nat.sub_zero N) m 0 rfl
    rw [show x 0 = T by
      dsimp only [x]; rw [Nat.Ico_zero_eq_range]; simp_rw [h]; rw [← Finset.mul_sum]
      exact div_mul_cancel₀ T hS.ne'] at hE0T
    exact (le_csSup (hbdd 0 T) ⟨T, ⟨hT.le, le_rfl⟩, rfl⟩).trans hE0T
  have hle0 : |g T| / M 0 ≤ 0 := ge_of_tendsto
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) (Eventually.of_forall hpow)
  exact abs_eq_zero.mp (le_antisymm ((div_nonpos_iff.mp hle0).elim
    (fun h ↦ absurd (hpos 0) (not_lt.mpr h.2)) fun h ↦ h.1) (abs_nonneg _))

/-- **Denjoy–Carleman theorem (sufficiency)**: if $M$ is log-convex and satisfies
`SatisfiesCarlemanSeries M`, then $\mathcal{C}\{M_n\}$ is quasi-analytic. -/
theorem isQuasianalyticCarleman_of_satisfiesCarlemanSeries {M : ℕ → ℝ} (hlog : IsLogConvexSeq M)
    (hcarl : SatisfiesCarlemanSeries M) : IsQuasianalyticCarleman (CarlemanClass M) := by
  by_cases hzero : ∃ n : ℕ, M (n + 1) = 0
  · obtain ⟨n, hn⟩ := hzero; intro f ⟨hdiff, _, _, _, _, hb⟩ h0
    refine eq_zero_of_iteratedDeriv_eq_zero hdiff h0 (n + 1) ?_
    ext x; have h := hb (n + 1) x; rw [hn, mul_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  · push Not at hzero
    have hpos : ∀ n, 0 < M n :=
      hlog.pos_of_forall_succ_pos fun n ↦ lt_of_le_of_ne (hlog.1 (n + 1)) (hzero n).symm
    have hdiv := (satisfiesCarlemanSeries_iff_not_summable_ratio hlog hpos).mp hcarl
    intro f ⟨hdiff, β, B, hβ, hB, hb⟩ h0
    let g : ℝ → ℝ := fun x ↦ β⁻¹ * f (B⁻¹ * x)
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
      contDiff_const.mul (hdiff.comp (contDiff_const.mul contDiff_id))
    have hg_it : ∀ k x, iteratedDeriv k g x = β⁻¹ * (B⁻¹) ^ k * iteratedDeriv k f (B⁻¹ * x) :=
      fun k x ↦ by dsimp only [g]; rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_mul]; ring
    have hg0 : ∀ k, iteratedDeriv k g 0 = 0 := fun k ↦ by rw [hg_it, mul_zero, h0 k, mul_zero]
    have hg_b : ∀ k x, |iteratedDeriv k g x| ≤ M k := fun k x ↦ by
      rw [hg_it, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hβ),
        abs_of_pos (pow_pos (inv_pos.mpr hB) k)]
      exact (mul_le_mul_of_nonneg_left (hb k (B⁻¹ * x)) (by positivity)).trans_eq
        (by rw [inv_pow]; field_simp [hβ.ne', (pow_pos hB k).ne'])
    have hpos_v := bang_vanish_on_nonneg hlog hpos hdiv hg_cd hg0 hg_b
    have hneg_v : ∀ x, 0 < x → g (-x) = 0 := by
      have hit : ∀ k x, iteratedDeriv k (fun t ↦ g (-t)) x = (-1) ^ k * iteratedDeriv k g (-x) :=
        fun k x ↦ by
          rw [show (fun t : ℝ ↦ g (-t)) = fun t ↦ g ((-1 : ℝ) * t) by ext t; simp,
            iteratedDeriv_comp_mul]; simp
      exact bang_vanish_on_nonneg hlog hpos hdiv (hg_cd.comp contDiff_neg)
        (fun k ↦ by rw [hit, neg_zero, hg0 k, mul_zero])
        (fun k x ↦ by
          rw [hit, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hg_b k (-x))
    ext x
    have hx : g (B * x) = 0 := by
      rcases lt_trichotomy (B * x) 0 with h | h | h
      · simpa using hneg_v (-(B * x)) (neg_pos.mpr h)
      · rw [h]; simpa [iteratedDeriv_zero] using hg0 0
      · exact hpos_v (B * x) h
    dsimp only [g] at hx; rw [inv_mul_cancel_left₀ hB.ne'] at hx
    exact (mul_eq_zero.mp hx).resolve_left (inv_ne_zero hβ.ne')

end DenjoyCarlemanSufficiency

/-! ### Section 4: Denjoy–Carleman Necessity (Iterated Running Averages) -/

section DenjoyCarlemanNecessity

private noncomputable def avgOp (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  h⁻¹ * ∫ t in (x - h)..x, u t

private lemma intervalIntegral_eq_zero_of_forall {a b : ℝ} {u : ℝ → ℝ}
    (hu : ∀ t ∈ Set.uIoc a b, u t = 0) : ∫ t in a..b, u t = 0 :=
  (intervalIntegral.integral_congr_ae (Eventually.of_forall hu)).trans
    intervalIntegral.integral_zero

private lemma tendsto_intervalIntegral_of_tendstoUniformly {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hF : TendstoUniformly F g atTop) {a b : ℝ}
    (hFi : ∀ᶠ n in atTop, IntervalIntegrable (F n) MeasureTheory.volume a b)
    (hgi : IntervalIntegrable g MeasureTheory.volume a b) :
    Tendsto (fun n ↦ ∫ t in a..b, F n t) atTop (𝓝 (∫ t in a..b, g t)) := by
  rw [Metric.tendsto_nhds]; intro ε hε; rw [Metric.tendstoUniformly_iff] at hF
  have hlen : 0 < |b - a| + 1 := by positivity
  filter_upwards [hF (ε / (|b - a| + 1)) (div_pos hε hlen), hFi] with n hn hni
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hni hgi]
  have hle : |∫ t in a..b, (F n t - g t)| ≤ (ε / (|b - a| + 1)) * |b - a| := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t ↦ F n t - g t)
      (a := a) (b := b) (C := ε / (|b - a| + 1)) fun t _ ↦ by
        have h := hn t; rw [Real.dist_eq, abs_sub_comm] at h; exact h.le
    rwa [Real.norm_eq_abs] at hnorm
  exact hle.trans_lt ((mul_lt_mul_of_pos_left (by linarith) (div_pos hε hlen)).trans_eq
    (div_mul_cancel₀ ε hlen.ne'))

private lemma hasDerivAt_avgOp (h : ℝ) {u : ℝ → ℝ} (hu : Continuous u) (x : ℝ) :
    HasDerivAt (avgOp h u) ((u x - u (x - h)) / h) x := by
  have h1 := intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 x)
    (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt
  have h2 : HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..(y - h), u t) (u (x - h)) x := by
    simpa [Function.comp_def] using (intervalIntegral.integral_hasDerivAt_right
      (hu.intervalIntegrable 0 (x - h)) (hu.stronglyMeasurableAtFilter _ _)
      hu.continuousAt).comp x ((hasDerivAt_id x).sub_const h)
  have h3 : HasDerivAt (fun y : ℝ ↦ h⁻¹ * ((∫ t in (0 : ℝ)..y, u t) -
      ∫ t in (0 : ℝ)..(y - h), u t)) ((u x - u (x - h)) / h) x := by
    simpa [div_eq_inv_mul] using (h1.sub h2).const_mul h⁻¹
  have heq : (fun y : ℝ ↦ h⁻¹ * ((∫ t in (0 : ℝ)..y, u t) - ∫ t in (0 : ℝ)..(y - h), u t)) =
      avgOp h u := by
    ext y; dsimp only [avgOp]; congr 1
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hu.intervalIntegrable (μ := MeasureTheory.volume) 0 (y - h))
      (hu.intervalIntegrable (μ := MeasureTheory.volume) (y - h) y)]
  rwa [heq] at h3

private lemma abs_avgOp_le {h C : ℝ} (hh : 0 < h) {u : ℝ → ℝ} (hC : ∀ t, |u t| ≤ C) (x : ℝ) :
    |avgOp h u x| ≤ C := by
  dsimp only [avgOp]; rw [abs_mul, abs_of_pos (inv_pos.mpr hh)]
  have hle : |∫ t in (x - h)..x, u t| ≤ C * h := by
    simpa [Real.norm_eq_abs, sub_sub_cancel, abs_of_pos hh] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := u) (a := x - h) (b := x) (C := C)
        fun t _ ↦ by simpa [Real.norm_eq_abs] using hC t
  exact (mul_le_mul_of_nonneg_left hle (inv_pos.mpr hh).le).trans_eq (by field_simp [hh.ne'])

private lemma abs_avgOp_sub_le {h C : ℝ} (hh : 0 < h) {u u' : ℝ → ℝ}
    (hderiv : ∀ x, HasDerivAt u (u' x) x) (hC : ∀ t, |u' t| ≤ C) (x : ℝ) :
    |avgOp h u x - u x| ≤ h * C := by
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun y ↦ (hderiv y).continuousAt
  rw [show avgOp h u x - u x = h⁻¹ * ∫ t in (x - h)..x, (u t - u x) by
    dsimp only [avgOp]
    rw [intervalIntegral.integral_sub (hu.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel]; field_simp [hh.ne'],
    abs_mul, abs_of_pos (inv_pos.mpr hh)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t ↦ u t - u x)
    (a := x - h) (b := x) (C := h * C) fun t ht ↦ by
      rw [Set.uIoc_of_le (by linarith)] at ht
      have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (fun y _ ↦ (hderiv y).differentiableAt)
        (fun y _ ↦ by rw [(hderiv y).deriv]; simpa [Real.norm_eq_abs] using hC y)
        convex_univ (Set.mem_univ x) (Set.mem_univ t)
      have hCnn : 0 ≤ C := (abs_nonneg (u' 0)).trans (hC 0)
      calc ‖u t - u x‖ ≤ C * |t - x| := by simpa [Real.norm_eq_abs] using hlip
        _ ≤ C * h := mul_le_mul_of_nonneg_left
            (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) hCnn
        _ = h * C := mul_comm C h
  rw [Real.norm_eq_abs, sub_sub_cancel, abs_of_pos hh] at hle
  exact (mul_le_mul_of_nonneg_left hle (inv_pos.mpr hh).le).trans_eq (by field_simp [hh.ne'])

private lemma integral_avgOp_eq {h R : ℝ} (hh : 0 < h) {u : ℝ → ℝ}
    (hu : Continuous u) (hu0 : ∀ t ≤ 0, u t = 0) (huR : ∀ t, R ≤ t → u t = 0) :
    ∫ x in (0 : ℝ)..(R + h), avgOp h u x = ∫ x in (0 : ℝ)..R, u x := by
  let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, u t
  have hFc : Continuous F :=
    intervalIntegral.continuous_primitive (fun a b ↦ hu.intervalIntegrable a b) 0
  have hF_shift : Continuous (fun x : ℝ ↦ F (x - h)) :=
    hFc.comp (continuous_id.sub continuous_const)
  have hF0 : ∀ x ≤ 0, F x = 0 := fun x hx ↦ intervalIntegral_eq_zero_of_forall fun t ht ↦ by
    rw [Set.uIoc_of_ge hx] at ht; exact hu0 t ht.2
  have hFR : ∀ x, R ≤ x → F x = F R := fun x hx ↦ by
    have htail : ∫ t in R..x, u t = 0 := intervalIntegral_eq_zero_of_forall fun t ht ↦ by
      rw [Set.uIoc_of_le hx] at ht; exact huR t ht.1.le
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hu.intervalIntegrable (μ := MeasureTheory.volume) 0 R)
      (hu.intervalIntegrable (μ := MeasureTheory.volume) R x)]
  have hneg0 : ∫ x in (-h)..(0 : ℝ), F x = 0 := intervalIntegral_eq_zero_of_forall fun t ht ↦ by
    rw [Set.uIoc_of_le (by linarith)] at ht; exact hF0 t ht.2
  have htailR : ∫ x in R..(R + h), F x = h * F R :=
    (intervalIntegral.integral_congr (g := fun _ ↦ F R) fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht; exact hFR t ht.1).trans
      (by rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left])
  simp_rw [show ∀ x, avgOp h u x = h⁻¹ * (F x - F (x - h)) from fun x ↦ by
    dsimp only [avgOp, F]; congr 1
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hu.intervalIntegrable (μ := MeasureTheory.volume) 0 (x - h))
      (hu.intervalIntegrable (μ := MeasureTheory.volume) (x - h) x)]]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (hFc.intervalIntegrable 0 (R + h)) (hF_shift.intervalIntegrable 0 (R + h)),
    show ∫ x in (0 : ℝ)..(R + h), F (x - h) = ∫ x in (-h)..R, F x by
      rw [intervalIntegral.integral_comp_sub_right]; simp,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hFc.intervalIntegrable 0 R) (hFc.intervalIntegrable R (R + h)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hFc.intervalIntegrable (-h) 0) (hFc.intervalIntegrable 0 R), hneg0, htailR]
  change h⁻¹ * ((∫ x in (0 : ℝ)..R, F x) + h * F R - (0 + ∫ x in (0 : ℝ)..R, F x)) = F R
  field_simp [hh.ne']; ring

private lemma avgOp_iteratedDeriv_step (h : ℝ) :
    ∀ k : ℕ, ∀ u : ℝ → ℝ, ContDiff ℝ (k : ℕ∞) u →
      ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (avgOp h u) ∧
      (∀ j ≤ k, iteratedDeriv j (avgOp h u) = avgOp h (iteratedDeriv j u)) ∧
      (∀ x, iteratedDeriv (k + 1) (avgOp h u) x =
        (iteratedDeriv k u x - iteratedDeriv k u (x - h)) / h) := by
  intro k; induction k with
  | zero =>
    intro u hu
    have hd := hasDerivAt_avgOp h hu.continuous
    have hde : deriv (avgOp h u) = fun x ↦ (u x - u (x - h)) / h := funext fun x ↦ (hd x).deriv
    have hcd1 : ContDiff ℝ (1 : ℕ∞) (avgOp h u) :=
      contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt, hde ▸
        ((hu.continuous.sub
          (hu.continuous.comp (continuous_id.sub continuous_const))).div_const h)⟩
    refine ⟨by simpa using hcd1,
      fun j hj ↦ by obtain rfl := Nat.eq_zero_of_le_zero hj; simp [iteratedDeriv_zero],
      fun x ↦ by rw [iteratedDeriv_succ, iteratedDeriv_zero, iteratedDeriv_zero, hde]⟩
  | succ k ih =>
    intro u hu
    have hdu : ContDiff ℝ (k : ℕ∞) (deriv u) :=
      ((contDiff_succ_iff_deriv (n := (k : ℕ∞))).mp (by simpa using hu)).2.2
    have hda : deriv (avgOp h u) = avgOp h (deriv u) := funext fun x ↦ by
      have hftc : ∫ t in (x - h)..x, deriv u t = u x - u (x - h) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ ↦ (hu.differentiable (by norm_cast) y).hasDerivAt)
          (hdu.continuous.intervalIntegrable _ _)
      have hda_at : HasDerivAt (avgOp h u) (avgOp h (deriv u) x) x := by
        simpa [avgOp, hftc, div_eq_inv_mul] using hasDerivAt_avgOp h hu.continuous x
      exact hda_at.deriv
    obtain ⟨hcd_d, hit_d, htop_d⟩ := ih (deriv u) hdu
    have hcd_s : ContDiff ℝ (((k + 1 : ℕ) : ℕ∞) + 1) (avgOp h u) :=
      contDiff_succ_iff_deriv.mpr
        ⟨fun x ↦ (hasDerivAt_avgOp h hu.continuous x).differentiableAt, by simp, hda ▸ hcd_d⟩
    refine ⟨by simpa [Nat.cast_add] using hcd_s,
      fun j hj ↦ ?_, fun x ↦ by rw [iteratedDeriv_succ', hda, htop_d x, iteratedDeriv_succ']⟩
    cases j with
    | zero => simp [iteratedDeriv_zero]
    | succ j =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ', hda]
      exact hit_d j (Nat.le_of_succ_le_succ hj)

private def tentFn (x : ℝ) : ℝ := max 0 (1 - |x - 1|)

private lemma integral_tentFn : ∫ x in (0 : ℝ)..2, tentFn x = 1 := by
  have hct : Continuous tentFn := by unfold tentFn; fun_prop
  have hid : IntervalIntegrable (fun x : ℝ ↦ x) MeasureTheory.volume 1 2 :=
    continuous_id.intervalIntegrable 1 2
  have hid01 : IntervalIntegrable (fun x : ℝ ↦ x) MeasureTheory.volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hct.intervalIntegrable 0 1) (hct.intervalIntegrable 1 2),
    intervalIntegral.integral_congr fun x hx ↦ show tentFn x = x by
      rw [Set.uIcc_of_le zero_le_one] at hx; unfold tentFn
      rw [abs_of_nonpos (by linarith [hx.2]), max_eq_right (by linarith [hx.1])]; ring,
    intervalIntegral.integral_congr fun x hx ↦ show tentFn x = 2 - x by
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx; unfold tentFn
      rw [abs_of_nonneg (by linarith [hx.1]), max_eq_right (by linarith [hx.2])]; ring,
    intervalIntegral.integral_sub intervalIntegrable_const hid,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ x * x / 2)
      (fun x _ ↦ by
        have h := ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2
        simpa [show (1 * x + x * 1) / 2 = x by ring] using h) hid01,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ x * x / 2)
      (fun x _ ↦ by
        have h := ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2
        simpa [show (1 * x + x * 1) / 2 = x by ring] using h) hid]
  simp; norm_num

private noncomputable def smoothSeq (a : ℕ → ℝ) : ℕ → (ℝ → ℝ)
  | 0 => tentFn
  | n + 1 => avgOp (a n) (smoothSeq a n)

private lemma uniform_limit_of_summable_step {F : ℕ → ℝ → ℝ} {b : ℕ → ℝ} (hb_nn : ∀ n, 0 ≤ b n)
    (hb_sum : Summable b) (k₀ : ℕ) (hstep : ∀ n ≥ k₀, ∀ x, |F (n + 1) x - F n x| ≤ b n) :
    ∃ g : ℝ → ℝ, TendstoUniformly F g atTop := by
  have huc : UniformCauchySeqOn F atTop Set.univ := by
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hb_sum.tendsto_sum_tsum_nat.cauchySeq ε hε
    refine ⟨max N₀ k₀, fun m hm n hn x _ ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hsum_step : ∀ d : ℕ, |F (m + d) x - F m x| ≤ ∑ j ∈ Finset.Ico m (m + d), b j := by
      intro d; induction d with
      | zero => simp
      | succ d ih =>
        exact ((abs_sub_le _ _ _).trans (add_le_add (hstep (m + d) (by omega) x) ih)).trans_eq
          (by rw [show m + (d + 1) = (m + d) + 1 by omega,
                Finset.sum_Ico_succ_top (by omega), add_comm])
    have hdist : dist (F m x) (F n x) ≤ ∑ j ∈ Finset.Ico m n, b j := by
      rw [Real.dist_eq, abs_sub_comm]
      have hsub := hsum_step (n - m); rwa [Nat.add_sub_of_le hmn] at hsub
    exact hdist.trans_lt ((show ∑ j ∈ Finset.Ico m n, b j =
      dist (∑ j ∈ Finset.range n, b j) (∑ j ∈ Finset.range m, b j) by
        rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hmn,
          abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hb_nn j)]) ▸
      hN₀ n ((le_max_left _ _).trans hn) m ((le_max_left _ _).trans hm))
  choose g hg using fun x : ℝ ↦ CompleteSpace.complete (huc.cauchySeq (Set.mem_univ x))
  exact ⟨g, tendstoUniformlyOn_univ.mp (huc.tendstoUniformlyOn_of_tendsto fun x _ ↦ hg x)⟩

private lemma smoothSeq_props {M : ℕ → ℝ} (hpos : ∀ n, 0 < M n)
    (hsum : Summable (fun n ↦ M n / M (n + 1))) :
    let a : ℕ → ℝ := fun n ↦ M n / M (n + 1)
    let f := smoothSeq a
    (∀ n : ℕ, ContDiff ℝ (n : ℕ∞) (f n)) ∧
    (∀ n k, k ≤ n → iteratedDeriv k (f (n + 1)) = avgOp (a n) (iteratedDeriv k (f n))) ∧
    (∀ k n, k ≤ n → ∀ x, |iteratedDeriv k (f n) x| ≤ (M 0)⁻¹ * 2 ^ k * M k) ∧
    (∀ k n, k ≤ n → iteratedDeriv k (f n) 0 = 0) ∧
    (∀ n, ∫ x in (0 : ℝ)..(2 + ∑' j, a j), f n x = 1) := by
  intro a f
  have ha : ∀ n, 0 < a n := fun n ↦ div_pos (hpos n) (hpos (n + 1))
  have hcd : ∀ n : ℕ, ContDiff ℝ (n : ℕ∞) (f n) := by
    intro n; induction n with
    | zero => exact contDiff_zero.mpr (by unfold f smoothSeq tentFn; fun_prop)
    | succ n ih => exact (avgOp_iteratedDeriv_step (a n) n (f n) ih).1
  have hstep : ∀ n k, k ≤ n → iteratedDeriv k (f (n + 1)) = avgOp (a n) (iteratedDeriv k (f n)) :=
    fun n k hk ↦ (avgOp_iteratedDeriv_step (a n) n (f n) (hcd n)).2.1 k hk
  have hdiag : ∀ k x, |iteratedDeriv k (f k) x| ≤ (M 0)⁻¹ * 2 ^ k * M k := fun k ↦ by
    induction k with
    | zero =>
      intro x; simp only [iteratedDeriv_zero, pow_zero, mul_one, f, smoothSeq]
      rw [inv_mul_cancel₀ (hpos 0).ne']; unfold tentFn
      rw [abs_of_nonneg (le_max_left _ _), max_le_iff]
      exact ⟨zero_le_one, by linarith [abs_nonneg (x - 1)]⟩
    | succ k ih =>
      intro x
      change |iteratedDeriv (k + 1) (avgOp (a k) (f k)) x| ≤ (M 0)⁻¹ * 2 ^ (k + 1) * M (k + 1)
      rw [(avgOp_iteratedDeriv_step (a k) k (f k) (hcd k)).2.2 x, abs_div, abs_of_pos (ha k)]
      have hnum : |iteratedDeriv k (f k) x - iteratedDeriv k (f k) (x - a k)| ≤
          2 * ((M 0)⁻¹ * 2 ^ k * M k) :=
        (abs_sub _ _).trans (by linarith [ih x, ih (x - a k)])
      exact (div_le_div_of_nonneg_right hnum (ha k).le).trans_eq (by
        dsimp only [a]; rw [pow_succ]; field_simp [(hpos k).ne', (hpos (k + 1)).ne'])
  have hbd : ∀ k n, k ≤ n → ∀ x, |iteratedDeriv k (f n) x| ≤ (M 0)⁻¹ * 2 ^ k * M k := fun k n ↦ by
    induction n with
    | zero => intro hkn; obtain rfl := Nat.eq_zero_of_le_zero hkn; exact hdiag 0
    | succ n ih =>
      intro hkn; rcases eq_or_lt_of_le hkn with rfl | hlt
      · exact hdiag (n + 1)
      · intro x; rw [hstep n k (Nat.lt_succ_iff.mp hlt)]
        exact abs_avgOp_le (ha n) (ih (Nat.lt_succ_iff.mp hlt)) x
  have hnp : ∀ n x, x ≤ 0 → f n x = 0 := fun n ↦ by
    induction n with
    | zero =>
      intro x hx; unfold f smoothSeq tentFn
      rw [max_eq_left_iff, abs_of_nonpos (by linarith)]; linarith
    | succ n ih =>
      intro x hx; dsimp only [f, smoothSeq, avgOp]
      rw [intervalIntegral_eq_zero_of_forall fun t ht ↦ by
        rw [Set.uIoc_of_le (by linarith [ha n])] at ht; exact ih t (ht.2.trans hx), mul_zero]
  have hzero : ∀ k n, k ≤ n → iteratedDeriv k (f n) 0 = 0 := fun k n hkn ↦ by
    have ht : Tendsto (fun m : ℕ ↦ iteratedDeriv k (f n) (-((m : ℝ) + 1)⁻¹)) atTop
        (𝓝 (iteratedDeriv k (f n) 0)) :=
      ((hcd n).continuous_iteratedDeriv k (by norm_cast)).continuousAt.tendsto.comp
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg)
    have hseq : (fun m : ℕ ↦ iteratedDeriv k (f n) (-((m : ℝ) + 1)⁻¹)) = fun _ ↦ 0 :=
      funext fun m ↦ by
        have hev : f n =ᶠ[𝓝 (-((m : ℝ) + 1)⁻¹)] 0 :=
          Filter.eventually_of_mem (Iio_mem_nhds (neg_lt_zero.mpr (by positivity))) fun y hy ↦
            hnp n y hy.le
        rw [hev.iteratedDeriv_eq k]; simp [iteratedDeriv_const_zero]
    rw [hseq] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds
  have hsupp : ∀ n x, 2 + ∑ j ∈ Finset.range n, a j ≤ x → f n x = 0 := fun n ↦ by
    induction n with
    | zero =>
      intro x hx; simp only [Finset.range_zero, Finset.sum_empty, add_zero] at hx
      unfold f smoothSeq tentFn; rw [max_eq_left_iff, abs_of_nonneg (by linarith)]; linarith
    | succ n ih =>
      intro x hx; rw [Finset.sum_range_succ, ← add_assoc] at hx; dsimp only [f, smoothSeq, avgOp]
      rw [intervalIntegral_eq_zero_of_forall fun t ht ↦ by
        rw [Set.uIoc_of_le (by linarith [ha n])] at ht; exact ih t (by linarith [ht.1]), mul_zero]
  have hpart : ∀ n, ∫ x in (0 : ℝ)..(2 + ∑ j ∈ Finset.range n, a j), f n x = 1 := fun n ↦ by
    induction n with
    | zero => simpa [f, smoothSeq] using integral_tentFn
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      exact (integral_avgOp_eq (ha n) (hcd n).continuous (hnp n) (hsupp n)).trans ih
  refine ⟨hcd, hstep, hbd, hzero, fun n ↦ ?_⟩
  let R := 2 + ∑ j ∈ Finset.range n, a j
  have hR : R ≤ 2 + ∑' j, a j := by
    linarith [hsum.sum_le_tsum (Finset.range n) (fun j _ ↦ (ha j).le)]
  rw [← intervalIntegral.integral_add_adjacent_intervals ((hcd n).continuous.intervalIntegrable 0 R)
      ((hcd n).continuous.intervalIntegrable R (2 + ∑' j, a j)), hpart n,
    intervalIntegral_eq_zero_of_forall fun t ht ↦ by
      rw [Set.uIoc_of_le hR] at ht; exact hsupp n t ht.1.le, add_zero]

/-- **Denjoy–Carleman theorem (necessity)**: if $M$ is log-convex and $\mathcal{C}\{M_n\}$ is
quasi-analytic, then $M$ satisfies `SatisfiesCarlemanSeries M`. -/
theorem satisfiesCarlemanSeries_of_isQuasianalyticCarleman {M : ℕ → ℝ} (hlog : IsLogConvexSeq M)
    (hqa : IsQuasianalyticCarleman (CarlemanClass M)) : SatisfiesCarlemanSeries M := by
  by_contra hnot; rw [satisfiesCarlemanSeries_iff] at hnot; push Not at hnot
  have hpos := hlog.pos_of_forall_succ_pos hnot.1
  have hsum_a : Summable (fun n ↦ M n / M (n + 1)) := by
    by_contra hdiv
    exact ((satisfiesCarlemanSeries_iff_not_summable hnot.1).mp
      ((satisfiesCarlemanSeries_iff_not_summable_ratio hlog hpos).mpr hdiv)) hnot.2
  let a : ℕ → ℝ := fun n ↦ M n / M (n + 1)
  have ha : ∀ n, 0 < a n := fun n ↦ div_pos (hpos n) (hpos (n + 1))
  let f := smoothSeq a
  obtain ⟨hf_cd, hf_step, hf_bound, hf_zero, hf_int⟩ := smoothSeq_props hpos hsum_a
  have hex_lim : ∀ k : ℕ, ∃ g : ℝ → ℝ, TendstoUniformly (fun n ↦ iteratedDeriv k (f n)) g atTop :=
    fun k ↦ by
      let C := (M 0)⁻¹ * 2 ^ (k + 1) * M (k + 1)
      have hC_nn : 0 ≤ C :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr (hpos 0).le) (by positivity)) (hpos (k + 1)).le
      refine uniform_limit_of_summable_step (fun n ↦ mul_nonneg (ha n).le hC_nn)
        (hsum_a.mul_right C) (k + 1) fun n hn x ↦ ?_
      rw [hf_step n k (Nat.le_of_succ_le hn)]
      exact abs_avgOp_sub_le (ha n) (fun y ↦ by
        rw [iteratedDeriv_succ]
        exact ((hf_cd n).differentiable_iteratedDeriv k (by exact_mod_cast hn) y).hasDerivAt)
        (hf_bound (k + 1) n hn) x
  choose g hg using hex_lim
  have hg_cont : ∀ k, Continuous (g k) := fun k ↦ (hg k).continuous
    ((eventually_ge_atTop k).mono fun n hn ↦
      (hf_cd n).continuous_iteratedDeriv k (by norm_cast)).frequently
  have hg_deriv : ∀ k x, HasDerivAt (g k) (g (k + 1) x) x := fun k x ↦ by
    have hftc : ∀ y : ℝ, g k y - g k 0 = ∫ t in (0 : ℝ)..y, g (k + 1) t := fun y ↦
      tendsto_nhds_unique ((((hg k).tendsto_at y).sub ((hg k).tendsto_at 0)).congr'
        ((eventually_ge_atTop (k + 1)).mono fun n hn ↦
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ ↦ by
              rw [iteratedDeriv_succ]
              exact ((hf_cd n).differentiable_iteratedDeriv k
                (by exact_mod_cast hn) t).hasDerivAt)
            (((hf_cd n).continuous_iteratedDeriv (k + 1)
              (by norm_cast)).intervalIntegrable 0 y)).symm))
        (tendsto_intervalIntegral_of_tendstoUniformly (hg (k + 1))
          ((eventually_ge_atTop (k + 1)).mono fun n hn ↦
            ((hf_cd n).continuous_iteratedDeriv (k + 1) (by norm_cast)).intervalIntegrable 0 y)
          ((hg_cont (k + 1)).intervalIntegrable 0 y))
    rw [show g k = fun y ↦ g k 0 + ∫ t in (0 : ℝ)..y, g (k + 1) t from
      funext fun y ↦ by linarith [hftc y]]
    simpa using (intervalIntegral.integral_hasDerivAt_right
      ((hg_cont (k + 1)).intervalIntegrable 0 x)
      ((hg_cont (k + 1)).stronglyMeasurableAtFilter _ _)
      (hg_cont (k + 1)).continuousAt).const_add (g k 0)
  have hg_iter : ∀ k, iteratedDeriv k (g 0) = g k := fun k ↦ by
    induction k with
    | zero => simp [iteratedDeriv_zero]
    | succ k ih => rw [iteratedDeriv_succ, ih]; exact funext fun x ↦ (hg_deriv k x).deriv
  have hg_cd : ∀ n k : ℕ, ContDiff ℝ (n : ℕ∞) (g k) := fun n ↦ by
    induction n with
    | zero => intro k; exact contDiff_zero.mpr (hg_cont k)
    | succ n ih =>
      intro k
      have hsucc : ContDiff ℝ ((n : ℕ∞) + 1) (g k) := contDiff_succ_iff_deriv.mpr
        ⟨fun x ↦ (hg_deriv k x).differentiableAt, by simp,
          (show deriv (g k) = g (k + 1) from funext fun x ↦ (hg_deriv k x).deriv) ▸ ih (k + 1)⟩
      simpa [Nat.cast_add] using hsucc
  have hg0 : g 0 = 0 := hqa (g 0)
    ⟨contDiff_infty.mpr fun n ↦ hg_cd n 0, (M 0)⁻¹, 2, inv_pos.mpr (hpos 0), two_pos,
      fun k x ↦ hg_iter k ▸ le_of_tendsto ((hg k).tendsto_at x).abs
        ((eventually_ge_atTop k).mono fun n hn ↦ hf_bound k n hn x)⟩
    fun k ↦ hg_iter k ▸ tendsto_nhds_unique ((hg k).tendsto_at 0)
      (tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun n hn ↦ (hf_zero k n hn).symm))
  have hlim : Tendsto (fun n ↦ ∫ x in (0 : ℝ)..(2 + ∑' j, a j), f n x) atTop (𝓝 (0 : ℝ)) := by
    have h0 : ∫ x in (0 : ℝ)..(2 + ∑' j, a j), g 0 x = 0 := by simp [hg0]
    simpa [h0, iteratedDeriv_zero] using tendsto_intervalIntegral_of_tendstoUniformly (hg 0)
      (Eventually.of_forall fun n ↦ by
        simpa [iteratedDeriv_zero] using (hf_cd n).continuous.intervalIntegrable 0 (2 + ∑' j, a j))
      ((hg_cont 0).intervalIntegrable 0 (2 + ∑' j, a j))
  have hconst : Tendsto (fun n ↦ ∫ x in (0 : ℝ)..(2 + ∑' j, a j), f n x) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr fun n ↦ (hf_int n).symm
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hconst hlim
  norm_num at h10

end DenjoyCarlemanNecessity

/-! ### Section 5: Denjoy–Carleman Equivalence, Hankel-Moment Corollary, and Witnesses -/

section DenjoyCarlemanEquiv

/-- **Denjoy–Carleman theorem**: for any log-convex sequence $M$, $\mathcal{C}\{M_n\}$ is
quasi-analytic iff `SatisfiesCarlemanSeries M`. -/
theorem isQuasianalyticCarleman_carlemanClass_iff {M : ℕ → ℝ} (hlog : IsLogConvexSeq M) :
    IsQuasianalyticCarleman (CarlemanClass M) ↔ SatisfiesCarlemanSeries M :=
  ⟨satisfiesCarlemanSeries_of_isQuasianalyticCarleman hlog,
    isQuasianalyticCarleman_of_satisfiesCarlemanSeries hlog⟩

/-- Cauchy–Schwarz for a square-positive linear functional: $L(x y)^2 \le L(x^2) L(y^2)$. -/
theorem sq_linearMap_mul_le_mul_sq {A : Type*} [CommRing A] [Algebra ℝ A]
    {L : A →ₗ[ℝ] ℝ} (hL : ∀ x : A, 0 ≤ L (x ^ 2)) (x y : A) :
    L (x * y) ^ 2 ≤ L (x ^ 2) * L (y ^ 2) := by
  have hq : ∀ t : ℝ, 0 ≤ L (x ^ 2) * (t * t) + (2 * L (x * y)) * t + L (y ^ 2) := fun t ↦ by
    have h := hL (t • x + y)
    have hexp : (t • x + y) ^ 2 = (t * t) • (x ^ 2) + (2 * t) • (x * y) + y ^ 2 := by
      have h1 : (t • x) * (t • x) = (t * t) • (x ^ 2) := by rw [smul_mul_smul_comm, sq]
      have h2 : (t • x) * y + y * (t • x) = (2 * t) • (x * y) := by
        rw [smul_mul_assoc, mul_smul_comm, mul_comm y x, two_mul, add_smul]
      calc (t • x + y) ^ 2 = (t • x) * (t • x) + ((t • x) * y + y * (t • x)) + y ^ 2 := by ring
        _ = (t * t) • (x ^ 2) + (2 * t) • (x * y) + y ^ 2 := by rw [h1, h2]
    rw [hexp, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h; linarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd; linarith

/-- Under a square-positive linear functional $L$, $n \mapsto \sqrt{L(b^{2n})}$ is log-convex. -/
theorem isLogConvexSeq_sqrt_linearMap_pow {A : Type*} [CommRing A] [Algebra ℝ A]
    {L : A →ₗ[ℝ] ℝ} (hL : ∀ x : A, 0 ≤ L (x ^ 2)) (b : A) :
    IsLogConvexSeq (fun n : ℕ ↦ Real.sqrt (L (b ^ (2 * n)))) := by
  refine ⟨fun _ ↦ Real.sqrt_nonneg _, fun n ↦ ?_⟩
  have hev : ∀ k, 0 ≤ L (b ^ (2 * k)) := fun k ↦ by rw [mul_comm, pow_mul]; exact hL (b ^ k)
  rw [Real.sq_sqrt (hev (n + 1)), ← Real.sqrt_mul (hev n)]
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := sq_linearMap_mul_le_mul_sq hL (b ^ n) (b ^ (n + 2))
  rwa [show b ^ n * b ^ (n + 2) = b ^ (2 * (n + 1)) by rw [← pow_add]; congr 1; omega,
    show (b ^ n) ^ 2 = b ^ (2 * n) by rw [← pow_mul, mul_comm],
    show (b ^ (n + 2)) ^ 2 = b ^ (2 * (n + 2)) by rw [← pow_mul, mul_comm]] at hcs

/-- Denjoy–Carleman equivalence for the square-root even-moment sequence of $b \in A$. -/
theorem isQuasianalyticCarleman_sqrt_linearMap_pow_iff {A : Type*} [CommRing A] [Algebra ℝ A]
    {L : A →ₗ[ℝ] ℝ} (hL : ∀ x : A, 0 ≤ L (x ^ 2)) (b : A) :
    IsQuasianalyticCarleman (CarlemanClass (fun n : ℕ ↦ Real.sqrt (L (b ^ (2 * n))))) ↔
      SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (L (b ^ (2 * n)))) :=
  isQuasianalyticCarleman_carlemanClass_iff (isLogConvexSeq_sqrt_linearMap_pow hL b)

/-- Geometric growth bound $L(b^{2(n+1)}) \le C^{2(n+1)}$ implies Carleman quasi-analyticity. -/
theorem isQuasianalyticCarleman_of_even_moment_pow_le {A : Type*} [CommRing A] [Algebra ℝ A]
    {L : A →ₗ[ℝ] ℝ} (hL : ∀ x : A, 0 ≤ L (x ^ 2)) {b : A} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ, L (b ^ (2 * (n + 1))) ≤ C ^ (2 * (n + 1))) :
    IsQuasianalyticCarleman (CarlemanClass (fun n : ℕ ↦ Real.sqrt (L (b ^ (2 * n))))) := by
  rw [isQuasianalyticCarleman_sqrt_linearMap_pow_iff hL b]
  by_cases hzero : ∃ n : ℕ, Real.sqrt (L (b ^ (2 * (n + 1)))) ≤ 0
  · exact Or.inl hzero
  · push Not at hzero; refine Or.inr fun hsum ↦ ?_
    have hCp : 0 < C := lt_of_le_of_ne hC fun h0 ↦ by
      have hb0 := hbound 0; rw [← h0, zero_pow (by norm_num)] at hb0
      exact absurd (Real.sqrt_eq_zero_of_nonpos hb0 ▸ hzero 0) (lt_irrefl 0)
    refine (inv_pos.mpr hCp).not_ge (ge_of_tendsto hsum.tendsto_atTop_zero
      (Eventually.of_forall fun n ↦ ?_))
    rw [show C⁻¹ = (C ^ (n + 1)) ^ (-(1 : ℝ) / ((n : ℝ) + 1)) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC, ← Real.rpow_neg_one]
      congr 1; push_cast; field_simp]
    exact Real.rpow_le_rpow_of_nonpos (hzero n) (Real.sqrt_le_iff.mpr ⟨pow_nonneg hC _,
      (hbound n).trans_eq (by rw [← pow_mul, mul_comm])⟩)
      (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))

/-- Positive witness: the constant weight sequence $M_n = 1$ defines a quasi-analytic class. -/
theorem isQuasianalyticCarleman_const_one :
    IsQuasianalyticCarleman (CarlemanClass (fun _ : ℕ ↦ (1 : ℝ))) := by
  refine isQuasianalyticCarleman_of_satisfiesCarlemanSeries
    ⟨fun _ ↦ zero_le_one, fun _ ↦ by norm_num⟩ (Or.inr fun hsum ↦ ?_)
  rw [show (fun n : ℕ ↦ (1 : ℝ) ^ (-(1 : ℝ) / ((n : ℝ) + 1))) = fun _ ↦ 1 from
    funext fun _ ↦ Real.one_rpow _] at hsum
  have h10 := ge_of_tendsto hsum.tendsto_atTop_zero (Eventually.of_forall fun _ ↦ le_rfl)
  norm_num at h10

/-- Negative witness: the super-factorial sequence $M_n = (n + 1)^{2n}$ is not quasi-analytic. -/
theorem not_isQuasianalyticCarleman_pow_two_mul :
    ¬ IsQuasianalyticCarleman (CarlemanClass (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (2 * n))) := by
  let N : ℕ → ℝ := fun n ↦ (n.factorial : ℝ) ^ 2
  have hlog : IsLogConvexSeq N := ⟨fun _ ↦ sq_nonneg _, fun n ↦ by
    dsimp only [N]
    have h1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h2 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hfac : ((n + 1).factorial : ℝ) ^ 2 ≤ (n.factorial : ℝ) * ((n + 2).factorial : ℝ) := by
      rw [h1, h2]; nlinarith [sq_nonneg (n.factorial : ℝ)]
    nlinarith [sq_nonneg ((n + 1).factorial : ℝ)]⟩
  have hpos : ∀ n, 0 < N n := fun n ↦ pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) 2
  have hsum : Summable (fun n : ℕ ↦ N n / N (n + 1)) := by
    rw [show (fun n : ℕ ↦ N n / N (n + 1)) = fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2 by
      ext n; dsimp only [N]; rw [Nat.factorial_succ]; push_cast; rw [mul_pow]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]]
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hle : ∀ n : ℕ, N n ≤ ((n : ℝ) + 1) ^ (2 * n) := fun n ↦ by
    have hnat : n.factorial ≤ (n + 1) ^ n := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Nat.factorial_succ, pow_succ']
        exact Nat.mul_le_mul (Nat.le_succ _) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ _) k))
    have hle' : (n.factorial : ℝ) ≤ ((n : ℝ) + 1) ^ n := by exact_mod_cast hnat
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hle' 2).trans_eq (by rw [← pow_mul, mul_comm])
  exact fun hqa ↦ ((satisfiesCarlemanSeries_iff_not_summable_ratio hlog hpos).mp
    (satisfiesCarlemanSeries_of_isQuasianalyticCarleman hlog
      (hqa.anti (carlemanClass_mono hle)))) hsum

end DenjoyCarlemanEquiv

end ProbabilityTheory
