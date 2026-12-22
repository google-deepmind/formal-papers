module

public import PaperLib.Analysis.ODE.FormalAdjoint
public import PaperLib.Analysis.Variational.NullLagrangian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Higher-Order Euler–Lagrange Operators, Null Lagrangians, and Hojman's Theorem

Higher-order variational calculus on `ℝ × (Fin (n + 1) → ℝ)` (Courant–Hilbert 1975, Vol. I,
Ch. IV; Ince 1956, Ch. V): `jetVec`, `jetPartial`, `eulerLagrangeOrder`, bridge to
`TauCeti.eulerLagrange1D`, `totalJetDeriv` and null-Lagrangian / gauge invariance, `chainJet` /
`pullbackJetLagrangian` covariance, and Hojman's linear-operator Lagrangian theorem.

## Main declarations
* `jetVec`, `contDiffAt_jetVec`, `jetPartial`, `jetPartial_eq_fderiv`: `n`-jet evaluation vector
  and coordinate jet partial derivatives.
* `eulerLagrangeOrder`, `eulerLagrangeOrder_one_eq_neg_eulerLagrange1D`: `n`-th order
  Euler–Lagrange operator, linearity/congruence, and bridge to `TauCeti.eulerLagrange1D`.
* `totalJetDeriv`, `eulerLagrangeOrder_totalJetDeriv_eq_zero`,
  `eulerLagrangeOrder_sub_totalJetDeriv`: total jet derivative, null-Lagrangian theorem, and gauge
  invariance.
* `chainJet`, `chainJet_eq_iteratedDeriv`, `deriv_chainJet_eq`, `pullbackJetLagrangian`,
  `eulerLagrangeOrder_comp_dependent`: recursive chain-rule jet polynomials and dependent-variable
  point-transformation covariance.
* `linearOpLagrangian`, `eulerLagrangeOrder_linearOpLagrangian`,
  `eulerLagrangeOrder_linearOpLagrangian_of_isSelfAdjoint`, witness theorems: Hojman's
  linear-operator Lagrangian theorem and concrete gauge/point-transformation witnesses.

## References

* Pranab Sarkar, Pratik Majhi, Madan Mohan Panja, Benoy Talukdar, *Inverse variational problem
  for equations in the Riccati chain*, arXiv:2406.17529 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

namespace CalculusOfVariations

/-! ### Private Smoothness, Jet-Slice, and Binomial Helpers -/

private noncomputable def finProj (n : ℕ) (k : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) k

private lemma contDiffAt_iteratedDeriv_le {N k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ N f x) (hk : k ≤ N) : ContDiffAt ℝ (N - k : ℕ) (iteratedDeriv k f) x := by
  induction k generalizing N f with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ', show (N - (k + 1) : ℕ) = (N - 1) - k by omega]
                 exact ih (hf.derivWithin (by norm_cast; omega)) (by omega)

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {N k : ℕ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ N f t) (hk : k < N) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]; exact ((contDiffAt_iteratedDeriv_le hf hk.le).of_le
    (by exact_mod_cast (show 1 ≤ N - k by omega))).differentiableAt_one.hasDerivAt

private lemma hasDerivAt_update_apply {n : ℕ} (v : Fin n → ℝ) (i k : Fin n) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ Function.update v i s k) (if k = i then 1 else 0) s₀ :=
  if h : k = i then by subst h; simpa using hasDerivAt_id' s₀
  else by simpa [h] using hasDerivAt_const s₀ (v k)

private lemma hasDerivAt_update {n : ℕ} (v : Fin n → ℝ) (i : Fin n) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ Function.update v i s) (Pi.single i (1 : ℝ)) s₀ :=
  hasDerivAt_pi.mpr fun j ↦ by
    simpa [Pi.single_apply, eq_comm] using hasDerivAt_update_apply v i j s₀

private lemma hasDerivAt_castSucc_update {m : ℕ} (v : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    HasDerivAt (fun s (j : Fin m) ↦ Function.update v i s j.castSucc)
      (if hi : (i : ℕ) < m then Pi.single ⟨i, hi⟩ (1 : ℝ) else 0) (v i) := by
  by_cases hi : (i : ℕ) < m <;> simp only [hi, ↓reduceDIte] <;> refine hasDerivAt_pi.mpr fun j ↦ ?_
  · simpa [Pi.single_apply, Fin.ext_iff] using hasDerivAt_update_apply v i j.castSucc (v i)
  · have hne : j.castSucc ≠ i := Fin.ne_of_val_ne (by have := j.isLt; simp; omega)
    simpa [hne] using hasDerivAt_update_apply v i j.castSucc (v i)

private lemma pi_eq_sum_smul_single {n : ℕ} (z : Fin n → ℝ) :
    z = ∑ j : Fin n, z j • Pi.single j (1 : ℝ) := by ext k; simp [Finset.sum_apply, Pi.single_apply]

private lemma deriv_slice_eq_fderiv {n : ℕ} {g : (Fin n → ℝ) → ℝ} {v : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g v) (i : Fin n) :
    deriv (fun s ↦ g (Function.update v i s)) (v i) = fderiv ℝ g v (Pi.single i 1) :=
  ((by simpa [Function.update_eq_self] using hg.hasFDerivAt : HasFDerivAt g (fderiv ℝ g v)
    (Function.update v i (v i))).comp_hasDerivAt (v i) (hasDerivAt_update v i (v i))).deriv

private lemma hasDerivAt_prod_snd_slice {n : ℕ} {F : ℝ × (Fin n → ℝ) → ℝ} {t : ℝ} {u : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F (t, u)) (j : Fin n) : HasDerivAt
      (fun s ↦ F (t, Function.update u j s)) (fderiv ℝ F (t, u) (0, Pi.single j 1)) (u j) :=
  (by simpa [Function.update_eq_self] using hF.hasFDerivAt : HasFDerivAt F (fderiv ℝ F (t, u))
    (t, Function.update u j (u j))).comp_hasDerivAt (u j)
    ((hasDerivAt_const (u j) t).prodMk (hasDerivAt_update u j (u j)))

private lemma hasDerivAt_fderiv_comp_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {π ψ : ℝ → E} {π' ψ' : E} {s₀ : ℝ} (hG : ContDiffAt ℝ 2 G (π s₀))
    (hπ : HasDerivAt π π' s₀) (hψ : HasDerivAt ψ ψ' s₀) : HasDerivAt (fun s ↦ fderiv ℝ G (π s)
      (ψ s)) (fderiv ℝ (fderiv ℝ G) (π s₀) π' (ψ s₀) + fderiv ℝ G (π s₀) ψ') s₀ :=
  ((((hG.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt s₀ hπ).clm_apply hψ)

private lemma sndFDeriv_apply_eq_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {u : ℝ → E} {u' v : E} {g : ℝ → ℝ} {x : ℝ} (hF : ContDiffAt ℝ 2 F (u x))
    (hu : HasDerivAt u u' x) (hg : g =ᶠ[𝓝 x] fun τ ↦ fderiv ℝ F (u τ) v) :
    fderiv ℝ (fderiv ℝ F) (u x) v u' = deriv g x := by
  have hcomp := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (u x)
    ((hF.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      one_ne_zero).hasFDerivAt).comp_hasDerivAt x hu
  rw [(hF.isSymmSndFDerivAt (by simp)).eq v u']; exact (hcomp.congr_of_eventuallyEq hg).deriv.symm

private lemma fderiv_pi_apply_eq {n : ℕ} {g : (Fin n → ℝ) → ℝ} {u : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g u) (z : Fin n → ℝ) : fderiv ℝ g u z =
      ∑ j : Fin n, deriv (fun s ↦ g (Function.update u j s)) (u j) * z j := by
  conv_lhs => rw [pi_eq_sum_smul_single z, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, smul_eq_mul, ← deriv_slice_eq_fderiv hg j, mul_comm]

private lemma succ_eq_indicator_eq {n : ℕ} (i : Fin (n + 1)) :
    (fun j : Fin n ↦ if j.succ = i then (1 : ℝ) else 0) =
      if h0 : 0 < (i : ℕ) then Pi.single ⟨(i : ℕ) - 1, by omega⟩ (1 : ℝ) else 0 := by
  cases i using Fin.cases with
  | zero => ext j; simp [Fin.succ_ne_zero]
  | succ k => ext j; simp [Fin.succ_inj, Pi.single_apply, eq_comm]

private lemma sum_range_succ_eq_sum_fin {n k : ℕ} (hk : k ≤ n) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.range (k + 1), f m = ∑ m : Fin (n + 1), if (m : ℕ) ≤ k then f (m : ℕ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ if m ≤ k then f m else 0) (n + 1), ← Finset.sum_filter]
  congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega

private lemma alternating_choose_sum_signed {n : ℕ} (k r : Fin (n + 1)) :
    (∑ i : Fin (n + 1), if (r : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (k : ℕ) then (-1 : ℝ) ^ (i : ℕ) *
      (((k : ℕ).choose (i : ℕ) * (i : ℕ).choose (r : ℕ)) : ℝ) else 0) =
      if k = r then (-1 : ℝ) ^ (k : ℕ) else 0 := by
  by_cases hrk : (r : ℕ) ≤ (k : ℕ)
  · have hf : (Finset.range (n + 1)).filter (fun i ↦ (r : ℕ) ≤ i ∧ i ≤ (k : ℕ)) =
        (Finset.range ((k : ℕ) - (r : ℕ) + 1)).image ((r : ℕ) + ·) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨i - (r : ℕ), by omega, by omega⟩,
        fun ⟨m, _, him⟩ ↦ by subst him; have := k.isLt; omega⟩
    have halt := congrArg (Int.cast (R := ℝ))
      (Int.alternating_sum_range_choose (n := (k : ℕ) - (r : ℕ)))
    push_cast at halt
    have hsum : ∑ m ∈ Finset.range ((k : ℕ) - (r : ℕ) + 1), (-1 : ℝ) ^ ((r : ℕ) + m) *
          (((k : ℕ).choose ((r : ℕ) + m) : ℝ) * (((r : ℕ) + m).choose (r : ℕ) : ℝ)) =
        (-1 : ℝ) ^ (r : ℕ) * ((k : ℕ).choose (r : ℕ) : ℝ) * ∑ m ∈ Finset.range
          ((k : ℕ) - (r : ℕ) + 1), (-1 : ℝ) ^ m * (((k : ℕ) - (r : ℕ)).choose m : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hch' := Nat.choose_mul (n := (k : ℕ)) (k := (r : ℕ) + m) (s := (r : ℕ))
        (Nat.le_add_right _ _); rw [Nat.add_sub_cancel_left] at hch'
      have hch : ((k : ℕ).choose ((r : ℕ) + m) : ℝ) * (((r : ℕ) + m).choose (r : ℕ) : ℝ) =
          ((k : ℕ).choose (r : ℕ) : ℝ) * (((k : ℕ) - (r : ℕ)).choose m : ℝ) := by
        exact_mod_cast hch'
      rw [hch, pow_add]; ring
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if (r : ℕ) ≤ i ∧ i ≤ (k : ℕ) then (-1 : ℝ) ^ i *
          (((k : ℕ).choose i * i.choose (r : ℕ)) : ℝ) else 0) (n + 1), ← Finset.sum_filter, hf,
      Finset.sum_image (fun _ _ _ _ h ↦ by omega), hsum, halt]
    by_cases hkr : k = r; · subst hkr; simp
    · simp [show (k : ℕ) - (r : ℕ) ≠ 0 from fun h0 ↦ hkr (Fin.ext (by omega)), hkr]
  · simp only [show k ≠ r from fun h ↦ hrk (h ▸ le_rfl), ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

/-! ### 1. Jet Evaluations, Partial Derivatives, and `n`-th Order Euler–Lagrange Operator -/

/-- The **`n`-jet evaluation vector** `(y(x), y'(x), …, y^{(n)}(x))` of `y : ℝ → ℝ` at `x`. -/
noncomputable def jetVec (n : ℕ) (y : ℝ → ℝ) (x : ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦ iteratedDeriv (i : ℕ) y x

theorem jetVec_def (n : ℕ) (y : ℝ → ℝ) :
    jetVec n y = fun x (i : Fin (n + 1)) ↦ iteratedDeriv (i : ℕ) y x := rfl

@[simp, grind =] theorem jetVec_apply (n : ℕ) (y : ℝ → ℝ) (x : ℝ) (i : Fin (n + 1)) :
    jetVec n y x i = iteratedDeriv (i : ℕ) y x := rfl

/-- Jet evaluation vector of the zero function vanishes everywhere. -/
theorem jetVec_zero_fun (n : ℕ) (x : ℝ) : jetVec n 0 x = 0 := by ext i; simp [jetVec_apply]

/-- Scalar multiplication commutes with `jetVec`. -/
theorem jetVec_const_smul (n : ℕ) (c : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    jetVec n (c • y) x = c • jetVec n y x := by ext i; simp [jetVec_apply, smul_eq_mul]

/-- Pointwise additivity of `jetVec` for `C^n` functions at `x`. -/
theorem jetVec_add {n : ℕ} {y₁ y₂ : ℝ → ℝ} {x : ℝ} (hy₁ : ContDiffAt ℝ n y₁ x)
    (hy₂ : ContDiffAt ℝ n y₂ x) : jetVec n (y₁ + y₂) x = jetVec n y₁ x + jetVec n y₂ x := by
  ext i; have hi : ((i : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  simp [jetVec_apply, iteratedDeriv_add (hy₁.of_le hi) (hy₂.of_le hi)]

/-- Local neighborhood agreement of `y₁` and `y₂` preserves `jetVec n _ x`. -/
theorem jetVec_congr_nhds {n : ℕ} {y₁ y₂ : ℝ → ℝ} {x : ℝ} (hy : y₁ =ᶠ[𝓝 x] y₂) :
    jetVec n y₁ x = jetVec n y₂ x := by ext i; simp [jetVec_apply, hy.iteratedDeriv_eq]

/-- If `y` is `C^(n + k)` at `x`, then `jetVec n y` is `C^k` at `x`. -/
theorem contDiffAt_jetVec {n k : ℕ} {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ (n + k : ℕ) y x) :
    ContDiffAt ℝ k (jetVec n y) x := jetVec_def n y ▸ contDiffAt_pi.mpr fun i ↦
  (contDiffAt_iteratedDeriv_le hy (by omega : (i : ℕ) ≤ n + k)).of_le
    (by exact_mod_cast (by omega : k ≤ n + k - (i : ℕ)))

/-- Coordinate **`i`-th jet partial derivative** `∂L/∂v_i (x, v)` of `L`. -/
noncomputable def jetPartial (n : ℕ) (L : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (i : Fin (n + 1)) (x : ℝ) (v : Fin (n + 1) → ℝ) : ℝ :=
  deriv (fun s ↦ L x (Function.update v i s)) (v i)

theorem jetPartial_def (n : ℕ) (L : ℝ → (Fin (n + 1) → ℝ) → ℝ) (i : Fin (n + 1)) :
    jetPartial n L i = fun x v ↦ deriv (fun s ↦ L x (Function.update v i s)) (v i) := rfl

@[simp, grind =] theorem jetPartial_apply (n : ℕ) (L : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (i : Fin (n + 1)) (x : ℝ) (v : Fin (n + 1) → ℝ) :
    jetPartial n L i x v = deriv (fun s ↦ L x (Function.update v i s)) (v i) := rfl

/-- When `L x` is Fréchet differentiable at `v`,
`jetPartial` equals `fderiv ℝ (L x) v (Pi.single i 1)`. -/
theorem jetPartial_eq_fderiv {n : ℕ} {L : ℝ → (Fin (n + 1) → ℝ) → ℝ} {x : ℝ} {v : Fin (n + 1) → ℝ}
    (hL : DifferentiableAt ℝ (L x) v) (i : Fin (n + 1)) :
    jetPartial n L i x v = fderiv ℝ (L x) v (Pi.single i 1) := deriv_slice_eq_fderiv hL i

/-- Jet partial derivatives of the zero Lagrangian vanish. -/
theorem jetPartial_zero (n : ℕ) (i : Fin (n + 1)) (x : ℝ) (v : Fin (n + 1) → ℝ) :
    jetPartial n 0 i x v = 0 := by simp [jetPartial_apply]

/-- Jet partial derivatives of a constant Lagrangian vanish. -/
theorem jetPartial_const (n : ℕ) (c : ℝ) (i : Fin (n + 1)) (x : ℝ) (v : Fin (n + 1) → ℝ) :
    jetPartial n (fun _ _ ↦ c) i x v = 0 := by simp [jetPartial_apply]

/-- Negation commutes with `jetPartial`. -/
theorem jetPartial_neg (n : ℕ) (L : ℝ → (Fin (n + 1) → ℝ) → ℝ) (i : Fin (n + 1))
    (x : ℝ) (v : Fin (n + 1) → ℝ) : jetPartial n (fun t w ↦ -L t w) i x v = -jetPartial n L i x v :=
  deriv.neg (f := fun s ↦ L x (Function.update v i s)) (x := v i)

/-- Constant scalar multiplication commutes with `jetPartial`. -/
theorem jetPartial_const_smul (n : ℕ) (c : ℝ) (L : ℝ → (Fin (n + 1) → ℝ) → ℝ) (i : Fin (n + 1))
    (x : ℝ) (v : Fin (n + 1) → ℝ) :
    jetPartial n (fun t w ↦ c * L t w) i x v = c * jetPartial n L i x v := deriv_const_mul_field c

/-- Additivity of `jetPartial` under slice differentiability. -/
theorem jetPartial_add {n : ℕ} {L₁ L₂ : ℝ → (Fin (n + 1) → ℝ) → ℝ} {i : Fin (n + 1)} {x : ℝ}
    {v : Fin (n + 1) → ℝ} (hL₁ : DifferentiableAt ℝ (fun s ↦ L₁ x (Function.update v i s)) (v i))
    (hL₂ : DifferentiableAt ℝ (fun s ↦ L₂ x (Function.update v i s)) (v i)) :
    jetPartial n (fun t w ↦ L₁ t w + L₂ t w) i x v =
      jetPartial n L₁ i x v + jetPartial n L₂ i x v := deriv_fun_add hL₁ hL₂

/-- Subtractivity of `jetPartial` under slice differentiability. -/
theorem jetPartial_sub {n : ℕ} {L₁ L₂ : ℝ → (Fin (n + 1) → ℝ) → ℝ} {i : Fin (n + 1)} {x : ℝ}
    {v : Fin (n + 1) → ℝ} (hL₁ : DifferentiableAt ℝ (fun s ↦ L₁ x (Function.update v i s)) (v i))
    (hL₂ : DifferentiableAt ℝ (fun s ↦ L₂ x (Function.update v i s)) (v i)) :
    jetPartial n (fun t w ↦ L₁ t w - L₂ t w) i x v =
      jetPartial n L₁ i x v - jetPartial n L₂ i x v := deriv_fun_sub hL₁ hL₂

/-- Local germ agreement of `L₁` and `L₂` near `(x, v)` preserves `jetPartial`. -/
theorem jetPartial_congr_nhds {n : ℕ} {L₁ L₂ : ℝ → (Fin (n + 1) → ℝ) → ℝ} {i : Fin (n + 1)}
    {x : ℝ} {v : Fin (n + 1) → ℝ} (hL : Function.uncurry L₁ =ᶠ[𝓝 (x, v)] Function.uncurry L₂) :
    jetPartial n L₁ i x v = jetPartial n L₂ i x v :=
  ((by simpa [Function.update_eq_self] using hL : Function.uncurry L₁ =ᶠ[𝓝 (x,
    Function.update v i (v i))] Function.uncurry L₂).comp_tendsto
    (continuousAt_const.prodMk (hasDerivAt_update v i (v i)).continuousAt).tendsto).deriv_eq

/-- The **`n`-th order Euler–Lagrange operator** applied to `L` along `y` at `x`. -/
noncomputable def eulerLagrangeOrder (n : ℕ) (L : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (y : ℝ → ℝ) (x : ℝ) : ℝ := ∑ i : Fin (n + 1),
  (-1 : ℝ) ^ (i : ℕ) * iteratedDeriv (i : ℕ) (fun t ↦ jetPartial n L i t (jetVec n y t)) x

theorem eulerLagrangeOrder_def (n : ℕ) (L : ℝ → (Fin (n + 1) → ℝ) → ℝ) (y : ℝ → ℝ) :
    eulerLagrangeOrder n L y = fun x ↦ ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) *
      iteratedDeriv (i : ℕ) (fun t ↦ jetPartial n L i t (jetVec n y t)) x := rfl

@[simp, grind =] theorem eulerLagrangeOrder_apply (n : ℕ) (L : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (y : ℝ → ℝ) (x : ℝ) : eulerLagrangeOrder n L y x = ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) *
      iteratedDeriv (i : ℕ) (fun t ↦ jetPartial n L i t (jetVec n y t)) x := rfl

/-- Zeroth-order specialization `eulerLagrangeOrder 0 L y x = ∂L/∂v_0 (x, j^0 y x)`. -/
theorem eulerLagrangeOrder_zero_order (L : ℝ → (Fin 1 → ℝ) → ℝ) (y : ℝ → ℝ) (x : ℝ) :
    eulerLagrangeOrder 0 L y x = jetPartial 0 L 0 x (jetVec 0 y x) := by simp

/-- First-order specialization `eulerLagrangeOrder 1 L y x = ∂L/∂v_0 - d/dt (∂L/∂v_1)`. -/
theorem eulerLagrangeOrder_one (L : ℝ → (Fin 2 → ℝ) → ℝ) (y : ℝ → ℝ) (x : ℝ) :
    eulerLagrangeOrder 1 L y x = jetPartial 1 L 0 x (jetVec 1 y x) -
      deriv (fun t ↦ jetPartial 1 L 1 t (jetVec 1 y t)) x := by
  rw [eulerLagrangeOrder_apply, Fin.sum_univ_two]; simp [sub_eq_add_neg]

/-- `eulerLagrangeOrder` vanishes on the zero Lagrangian. -/
theorem eulerLagrangeOrder_zero (n : ℕ) (y : ℝ → ℝ) (x : ℝ) :
    eulerLagrangeOrder n 0 y x = 0 := by simp

/-- `eulerLagrangeOrder` vanishes on any constant Lagrangian. -/
theorem eulerLagrangeOrder_const (n : ℕ) (c : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    eulerLagrangeOrder n (fun _ _ ↦ c) y x = 0 := by simp

/-- Negation commutes with `eulerLagrangeOrder`. -/
theorem eulerLagrangeOrder_neg (n : ℕ) (L : ℝ → (Fin (n + 1) → ℝ) → ℝ) (y : ℝ → ℝ) (x : ℝ) :
    eulerLagrangeOrder n (fun t w ↦ -L t w) y x = -eulerLagrangeOrder n L y x := by
  simp only [eulerLagrangeOrder_apply, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl
    fun i _ ↦ ?_; rw [show (fun t ↦ jetPartial n (fun t w ↦ -L t w) i t (jetVec n y t)) =
      -fun t ↦ jetPartial n L i t (jetVec n y t) from funext fun t ↦ jetPartial_neg n L i t _,
    iteratedDeriv_neg]; ring

/-- Constant scalar multiplication commutes with `eulerLagrangeOrder`. -/
theorem eulerLagrangeOrder_const_smul (n : ℕ) (c : ℝ) (L : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (y : ℝ → ℝ) (x : ℝ) :
    eulerLagrangeOrder n (fun t w ↦ c * L t w) y x = c * eulerLagrangeOrder n L y x := by
  simp only [eulerLagrangeOrder_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun t ↦ jetPartial n (fun t w ↦ c * L t w) i t (jetVec n y t)) = fun t ↦ c *
      jetPartial n L i t (jetVec n y t) from funext fun t ↦ jetPartial_const_smul n c L i t _,
    iteratedDeriv_const_mul_field]; ring

/-- Additivity of `eulerLagrangeOrder` under local slice differentiability and `C^i` partials. -/
theorem eulerLagrangeOrder_add {n : ℕ} {L₁ L₂ : ℝ → (Fin (n + 1) → ℝ) → ℝ} {y : ℝ → ℝ} {x : ℝ}
    (hd₁ : ∀ᶠ t in 𝓝 x, ∀ i : Fin (n + 1), DifferentiableAt ℝ
      (fun s ↦ L₁ t (Function.update (jetVec n y t) i s)) (iteratedDeriv (i : ℕ) y t))
    (hd₂ : ∀ᶠ t in 𝓝 x, ∀ i : Fin (n + 1), DifferentiableAt ℝ
      (fun s ↦ L₂ t (Function.update (jetVec n y t) i s)) (iteratedDeriv (i : ℕ) y t))
    (hp₁ : ∀ i : Fin (n + 1), ContDiffAt ℝ (i : ℕ) (fun t ↦ jetPartial n L₁ i t (jetVec n y t)) x)
    (hp₂ : ∀ i : Fin (n + 1), ContDiffAt ℝ (i : ℕ) (fun t ↦ jetPartial n L₂ i t (jetVec n y t)) x) :
    eulerLagrangeOrder n (fun t w ↦ L₁ t w + L₂ t w) y x =
      eulerLagrangeOrder n L₁ y x + eulerLagrangeOrder n L₂ y x := by
  simp only [eulerLagrangeOrder_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : (fun t ↦ jetPartial n (fun t w ↦ L₁ t w + L₂ t w) i t (jetVec n y t)) =ᶠ[𝓝 x]
      (fun t ↦ jetPartial n L₁ i t (jetVec n y t)) +
        fun t ↦ jetPartial n L₂ i t (jetVec n y t) :=
    (hd₁.and hd₂).mono fun t ⟨h1, h2⟩ ↦ jetPartial_add (h1 i) (h2 i)
  rw [hev.iteratedDeriv_eq, iteratedDeriv_add (hp₁ i) (hp₂ i), mul_add]

/-- Subtractivity of `eulerLagrangeOrder` under local slice differentiability and `C^i` partials. -/
theorem eulerLagrangeOrder_sub {n : ℕ} {L₁ L₂ : ℝ → (Fin (n + 1) → ℝ) → ℝ} {y : ℝ → ℝ} {x : ℝ}
    (hd₁ : ∀ᶠ t in 𝓝 x, ∀ i : Fin (n + 1), DifferentiableAt ℝ
      (fun s ↦ L₁ t (Function.update (jetVec n y t) i s)) (iteratedDeriv (i : ℕ) y t))
    (hd₂ : ∀ᶠ t in 𝓝 x, ∀ i : Fin (n + 1), DifferentiableAt ℝ
      (fun s ↦ L₂ t (Function.update (jetVec n y t) i s)) (iteratedDeriv (i : ℕ) y t))
    (hp₁ : ∀ i : Fin (n + 1), ContDiffAt ℝ (i : ℕ) (fun t ↦ jetPartial n L₁ i t (jetVec n y t)) x)
    (hp₂ : ∀ i : Fin (n + 1), ContDiffAt ℝ (i : ℕ) (fun t ↦ jetPartial n L₂ i t (jetVec n y t)) x) :
    eulerLagrangeOrder n (fun t w ↦ L₁ t w - L₂ t w) y x =
      eulerLagrangeOrder n L₁ y x - eulerLagrangeOrder n L₂ y x := by
  rw [show (fun t w ↦ L₁ t w - L₂ t w) = fun t w ↦ L₁ t w + (-L₂ t w) by ext t w; ring,
    eulerLagrangeOrder_add hd₁ (hd₂.mono fun t ht i ↦ (ht i).neg) hp₁ fun i ↦ by
      simpa only [jetPartial_neg] using (hp₂ i).neg, eulerLagrangeOrder_neg, sub_eq_add_neg]

/-- Local neighborhood congruence of `eulerLagrangeOrder` when `jetVec n y₁` is continuous. -/
theorem eulerLagrangeOrder_congr_nhds {n : ℕ} {L₁ L₂ : ℝ → (Fin (n + 1) → ℝ) → ℝ} {y₁ y₂ : ℝ → ℝ}
    {x : ℝ} (hL : Function.uncurry L₁ =ᶠ[𝓝 (x, jetVec n y₁ x)] Function.uncurry L₂)
    (hy : y₁ =ᶠ[𝓝 x] y₂) (hcy : ContinuousAt (jetVec n y₁) x) :
    eulerLagrangeOrder n L₁ y₁ x = eulerLagrangeOrder n L₂ y₂ x := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (t, jetVec n y₁ t)) x := continuousAt_id.prodMk hcy
  have hL_ev := hcont.tendsto.eventually hL.eventually_nhds
  simp only [eulerLagrangeOrder_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : (fun t ↦ jetPartial n L₁ i t (jetVec n y₁ t)) =ᶠ[𝓝 x] fun t ↦
      jetPartial n L₂ i t (jetVec n y₂ t) :=
    (hL_ev.and hy.eventually_nhds).mono fun t ⟨htL, hty⟩ ↦ by
      dsimp only; rw [jetPartial_congr_nhds htL, jetVec_congr_nhds hty]
  rw [heq.iteratedDeriv_eq]

/-! ### 2. Bridge to `TauCeti.eulerLagrange1D` -/

/-- Unconditional bridge identifying `eulerLagrangeOrder 1` with `-TauCeti.eulerLagrange1D`. -/
theorem eulerLagrangeOrder_one_eq_neg_eulerLagrange1D (L₁ : ℝ × ℝ × ℝ → ℝ) (y : ℝ → ℝ) (x : ℝ) :
    eulerLagrangeOrder 1 (fun t v ↦ L₁ (v 1, v 0, t)) y x = -TauCeti.eulerLagrange1D L₁ y x := by
  rw [eulerLagrangeOrder_one, show jetPartial 1 (fun s v ↦ L₁ (v 1, v 0, s)) 0 x (jetVec 1 y x) =
      TauCeti.lagrangianPosDeriv L₁ (deriv y x) (y x) x from by
        rw [jetPartial_apply, TauCeti.lagrangianPosDeriv_def]
        simp [jetVec_apply, iteratedDeriv_zero, iteratedDeriv_one],
    show (fun t ↦ jetPartial 1 (fun s v ↦ L₁ (v 1, v 0, s)) 1 t (jetVec 1 y t)) =
      TauCeti.lagrangianMomentum L₁ y from funext fun t ↦ by
        rw [jetPartial_apply, TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
        simp [jetVec_apply, iteratedDeriv_one, iteratedDeriv_zero],
    TauCeti.eulerLagrange1D_def]; ring

/-! ### 3. Total Jet Derivative, Null-Lagrangian Theorem, and Gauge Invariance -/

/-- The **total jet derivative** of order `n` of `Φ : ℝ → (Fin n → ℝ) → ℝ`. -/
noncomputable def totalJetDeriv (n : ℕ) (Φ : ℝ → (Fin n → ℝ) → ℝ)
    (x : ℝ) (v : Fin (n + 1) → ℝ) : ℝ :=
  deriv (fun t ↦ Φ t (fun j ↦ v j.castSucc)) x + ∑ j : Fin n,
    deriv (fun s ↦ Φ x (Function.update (fun m ↦ v m.castSucc) j s)) (v j.castSucc) * v j.succ

theorem totalJetDeriv_def (n : ℕ) (Φ : ℝ → (Fin n → ℝ) → ℝ) :
    totalJetDeriv n Φ = fun x v ↦ deriv (fun t ↦ Φ t (fun j ↦ v j.castSucc)) x + ∑ j : Fin n,
      deriv (fun s ↦ Φ x (Function.update (fun m ↦ v m.castSucc) j s)) (v j.castSucc) *
        v j.succ := rfl

@[simp, grind =] theorem totalJetDeriv_apply (n : ℕ) (Φ : ℝ → (Fin n → ℝ) → ℝ)
    (x : ℝ) (v : Fin (n + 1) → ℝ) : totalJetDeriv n Φ x v =
      deriv (fun t ↦ Φ t (fun j ↦ v j.castSucc)) x + ∑ j : Fin n, deriv (fun s ↦
        Φ x (Function.update (fun m ↦ v m.castSucc) j s)) (v j.castSucc) * v j.succ := rfl

/-- Total jet derivative of the zero potential vanishes. -/
theorem totalJetDeriv_zero (n : ℕ) (x : ℝ) (v : Fin (n + 1) → ℝ) :
    totalJetDeriv n 0 x v = 0 := by simp

/-- Total jet derivative of a constant potential vanishes. -/
theorem totalJetDeriv_const (n : ℕ) (c : ℝ) (x : ℝ) (v : Fin (n + 1) → ℝ) :
    totalJetDeriv n (fun _ _ ↦ c) x v = 0 := by simp

/-- Negation commutes with `totalJetDeriv`. -/
theorem totalJetDeriv_neg (n : ℕ) (Φ : ℝ → (Fin n → ℝ) → ℝ) (x : ℝ) (v : Fin (n + 1) → ℝ) :
    totalJetDeriv n (fun t u ↦ -Φ t u) x v = -totalJetDeriv n Φ x v := by
  simp only [totalJetDeriv_apply, show ∀ f : ℝ → ℝ, (fun s ↦ -f s) = -f from fun _ ↦ rfl,
    deriv.neg, neg_mul, Finset.sum_neg_distrib]; ring

/-- Constant scalar multiplication commutes with `totalJetDeriv`. -/
theorem totalJetDeriv_const_smul (n : ℕ) (c : ℝ) (Φ : ℝ → (Fin n → ℝ) → ℝ)
    (x : ℝ) (v : Fin (n + 1) → ℝ) :
    totalJetDeriv n (fun t u ↦ c * Φ t u) x v = c * totalJetDeriv n Φ x v := by
  simp only [totalJetDeriv_apply, deriv_const_mul_field]; simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

private lemma totalJetDeriv_eq_fderiv_prod {n : ℕ} {Φ : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ}
    {v : Fin (n + 1) → ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry Φ) (t, fun j : Fin n ↦ v j.castSucc)) :
    totalJetDeriv n Φ t v = fderiv ℝ (Function.uncurry Φ)
      (t, fun j : Fin n ↦ v j.castSucc) (1, fun j ↦ v j.succ) := by
  let u : Fin n → ℝ := fun j ↦ v j.castSucc
  have hdec : ((1 : ℝ), fun j : Fin n ↦ v j.succ) = ((1 : ℝ), (0 : Fin n → ℝ)) +
      ∑ j : Fin n, v j.succ • ((0 : ℝ), Pi.single j (1 : ℝ)) := Prod.ext
    (by simp [Prod.fst_sum]) (by ext k; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply])
  have h1 : HasDerivAt (fun τ ↦ Φ τ u) (fderiv ℝ (Function.uncurry Φ) (t, u) (1, 0)) t := by
    simpa [Function.comp_def] using
      hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t u))
  conv_rhs => rw [hdec, map_add, map_sum, ← h1.deriv]
  rw [totalJetDeriv_apply]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, smul_eq_mul, ← (hasDerivAt_prod_snd_slice hF j).deriv, mul_comm]; rfl

/-- Chain rule along `t ↦ Φ t (y(t), …, y^{(n - 1)}(t))`. -/
theorem hasDerivAt_comp_totalJetDeriv {n : ℕ} {Φ : ℝ → (Fin n → ℝ) → ℝ} {y : ℝ → ℝ} {x : ℝ}
    (hΦ : ContDiffAt ℝ 1 (Function.uncurry Φ) (x, fun j : Fin n ↦ iteratedDeriv (j : ℕ) y x))
    (hy : ContDiffAt ℝ n y x) : HasDerivAt (fun t ↦ Φ t (fun j : Fin n ↦ iteratedDeriv (j : ℕ) y t))
      (totalJetDeriv n Φ x (jetVec n y x)) x := by
  let u : ℝ → Fin n → ℝ := fun t j ↦ iteratedDeriv (j : ℕ) y t
  have hu : HasDerivAt u (fun j : Fin n ↦ iteratedDeriv ((j : ℕ) + 1) y x) x :=
    hasDerivAt_pi.mpr fun j ↦ hasDerivAt_iteratedDeriv_of_contDiffAt hy j.isLt
  have hF := hΦ.differentiableAt one_ne_zero
  have hcomp : HasDerivAt (fun t ↦ Φ t (u t))
      (fderiv ℝ (Function.uncurry Φ) (x, u x) (1, fun j ↦ iteratedDeriv ((j : ℕ) + 1) y x)) x := by
    simpa [Function.comp_def] using hF.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk hu)
  exact hcomp.congr_deriv (totalJetDeriv_eq_fderiv_prod (v := jetVec n y x) hF).symm

private lemma hasDerivAt_totalJetDeriv_slice {n : ℕ} {Φ : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ}
    {v : Fin (n + 1) → ℝ}
    (hF2 : ContDiffAt ℝ 2 (Function.uncurry Φ) (t, fun j : Fin n ↦ v j.castSucc))
    (hF_ev : ∀ᶠ q in 𝓝 (t, fun j : Fin n ↦ v j.castSucc),
      DifferentiableAt ℝ (Function.uncurry Φ) q) (i : Fin (n + 1)) :
    HasDerivAt (fun s ↦ totalJetDeriv n Φ t (Function.update v i s))
      (((fderiv ℝ (fderiv ℝ (Function.uncurry Φ)) (t, fun j : Fin n ↦ v j.castSucc))
          (0, if hi : (i : ℕ) < n then Pi.single ⟨i, hi⟩ (1 : ℝ) else 0)) (1, fun j ↦ v j.succ) +
        fderiv ℝ (Function.uncurry Φ) (t, fun j : Fin n ↦ v j.castSucc)
          (0, fun j ↦ if j.succ = i then 1 else 0)) (v i) := by
  let π : (Fin (n + 1) → ℝ) → Fin n → ℝ := fun w j ↦ w j.castSucc
  have hπ : HasDerivAt (fun s ↦ (t, π (Function.update v i s)))
      (0, if hi : (i : ℕ) < n then Pi.single ⟨i, hi⟩ (1 : ℝ) else 0) (v i) :=
    (hasDerivAt_const (v i) t).prodMk (hasDerivAt_castSucc_update v i)
  have hb : (t, π (Function.update v i (v i))) = (t, π v) := by simp [π, Function.update_eq_self]
  exact ((hasDerivAt_fderiv_comp_update (G := Function.uncurry Φ)
    (π := fun s ↦ (t, π (Function.update v i s)))
    (ψ := fun s ↦ ((1 : ℝ), fun j : Fin n ↦ Function.update v i s j.succ)) (hb ▸ hF2) hπ
    ((hasDerivAt_const (v i) (1 : ℝ)).prodMk (hasDerivAt_pi.mpr fun j ↦
      hasDerivAt_update_apply v i j.succ (v i)))).congr_deriv
    (by simp only [π, Function.update_eq_self])).congr_of_eventuallyEq
    ((hπ.continuousAt.tendsto.eventually (hb ▸ hF_ev)).mono fun _ hs ↦
      totalJetDeriv_eq_fderiv_prod hs)

private lemma jetPartial_totalJetDeriv_near {n : ℕ} {Φ : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {y : ℝ → ℝ}
    (hF2 : ContDiffAt ℝ 2 (Function.uncurry Φ) (t, fun j : Fin n ↦ iteratedDeriv (j : ℕ) y t))
    (hF_ev : ∀ᶠ q in 𝓝 (t, fun j : Fin n ↦ iteratedDeriv (j : ℕ) y t),
      DifferentiableAt ℝ (Function.uncurry Φ) q) (hy : ContDiffAt ℝ n y t) (i : Fin (n + 1)) :
    jetPartial n (totalJetDeriv n Φ) i t (jetVec n y t) =
      (if hi : (i : ℕ) < n then deriv (fun τ ↦ deriv (fun s ↦ Φ τ (Function.update
        (fun m : Fin n ↦ iteratedDeriv (m : ℕ) y τ) ⟨i, hi⟩ s))
        (iteratedDeriv (i : ℕ) y τ)) t else 0) +
      if h0 : 0 < (i : ℕ) then deriv (fun s ↦ Φ t (Function.update
        (fun m : Fin n ↦ iteratedDeriv (m : ℕ) y t) ⟨(i : ℕ) - 1, by omega⟩ s))
        (iteratedDeriv ((i : ℕ) - 1) y t) else 0 := by
  let u : ℝ → Fin n → ℝ := fun τ j ↦ iteratedDeriv (j : ℕ) y τ
  rw [jetPartial_apply, (hasDerivAt_totalJetDeriv_slice (v := jetVec n y t) hF2 hF_ev i).deriv,
    show (fun j : Fin n ↦ jetVec n y t j.castSucc) = u t from rfl]; congr 1
  · by_cases hi : (i : ℕ) < n
    · simp only [hi, ↓reduceDIte]
      have hu : HasDerivAt u (fun j : Fin n ↦ jetVec n y t j.succ) t :=
        hasDerivAt_pi.mpr fun j ↦ hasDerivAt_iteratedDeriv_of_contDiffAt hy j.isLt
      exact sndFDeriv_apply_eq_deriv hF2 ((hasDerivAt_id' t).prodMk hu : HasDerivAt
          (fun τ ↦ (τ, u τ)) (1, fun j : Fin n ↦ jetVec n y t j.succ) t)
        (((continuousAt_id.prodMk hu.continuousAt).tendsto.eventually hF_ev).mono
          fun _ hτ ↦ (hasDerivAt_prod_snd_slice hτ ⟨i, hi⟩).deriv)
    · simp [hi, show ((0 : ℝ), (0 : Fin n → ℝ)) = 0 from rfl]
  · rw [succ_eq_indicator_eq i]; by_cases h0 : 0 < (i : ℕ)
    · simp only [h0, ↓reduceDIte]
      exact (hasDerivAt_prod_snd_slice (hF2.differentiableAt two_ne_zero)
        ⟨(i : ℕ) - 1, by omega⟩).deriv.symm
    · simp only [dite_eq_right_iff.mpr fun h ↦ absurd h h0,
        show ((0 : ℝ), (0 : Fin n → ℝ)) = 0 from rfl, ContinuousLinearMap.map_zero]

private lemma totalJetDeriv_partial_data {n : ℕ} {Φ : ℝ → (Fin n → ℝ) → ℝ} {y : ℝ → ℝ} {x : ℝ}
    (hΦ : ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry Φ)
      (x, fun j : Fin n ↦ iteratedDeriv (j : ℕ) y x))
    (hy : ContDiffAt ℝ ((2 * n : ℕ) : WithTop ℕ∞) y x) :
    let u : ℝ → Fin n → ℝ := fun τ j ↦ iteratedDeriv (j : ℕ) y τ
    let g : Fin n → ℝ → ℝ := fun j τ ↦
      deriv (fun s ↦ Φ τ (Function.update (u τ) j s)) (iteratedDeriv (j : ℕ) y τ)
    (∀ i : Fin (n + 1), (fun t ↦ jetPartial n (totalJetDeriv n Φ) i t (jetVec n y t)) =ᶠ[𝓝 x]
        (fun t ↦ if hi : (i : ℕ) < n then deriv (g ⟨i, hi⟩) t else 0) +
          (fun t ↦ if h0 : 0 < (i : ℕ) then g ⟨(i : ℕ) - 1, by omega⟩ t else 0)) ∧
      (∀ i : Fin (n + 1), ContDiffAt ℝ (i : ℕ)
        (fun t ↦ if hi : (i : ℕ) < n then deriv (g ⟨i, hi⟩) t else 0) x) ∧
      (∀ i : Fin (n + 1), ContDiffAt ℝ (i : ℕ)
        (fun t ↦ if h0 : 0 < (i : ℕ) then g ⟨(i : ℕ) - 1, by omega⟩ t else 0) x) := by
  intro u g
  have htu : ContinuousAt (fun τ ↦ (τ, u τ)) x := continuousAt_id.prodMk (continuousAt_pi.mpr
    fun j ↦ (contDiffAt_iteratedDeriv_le hy (by omega : (j : ℕ) ≤ 2 * n)).continuousAt)
  have hF2 : ∀ᶠ q in 𝓝 (x, u x), ContDiffAt ℝ 2 (Function.uncurry Φ) q :=
    (hΦ.of_le (by exact_mod_cast (by omega : 2 ≤ n + 2))).eventually (by simp)
  have hF_ev := hF2.mono fun _ hq ↦ hq.differentiableAt two_ne_zero
  have hy_ev : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ n y t :=
    (hy.of_le (by exact_mod_cast (by omega : n ≤ 2 * n))).eventually (by simp)
  have hg_cd : ∀ j : Fin n, ContDiffAt ℝ n (g j) x := fun j ↦ by
    have hcomp : ContDiffAt ℝ (n + 1 : ℕ)
        ((fun q ↦ fderiv ℝ (Function.uncurry Φ) q (0, Pi.single j 1)) ∘ fun τ ↦ (τ, u τ)) x :=
      ((hΦ.fderiv_right (by exact_mod_cast (by omega : (n + 1) + 1 ≤ n + 2))).clm_apply
        contDiffAt_const).comp x (contDiffAt_id.prodMk (contDiffAt_pi.mpr fun m ↦ by
          have := m.isLt; exact (contDiffAt_iteratedDeriv_le hy (by omega :
            (m : ℕ) ≤ 2 * n)).of_le (by exact_mod_cast (by omega : n + 1 ≤ 2 * n - (m : ℕ)))))
    exact (hcomp.of_le (by exact_mod_cast Nat.le_succ n)).congr_of_eventuallyEq
      ((htu.tendsto.eventually hF_ev).mono fun τ hτ ↦ (hasDerivAt_prod_snd_slice hτ j).deriv)
  refine ⟨fun i ↦ (htu.tendsto.eventually hF2 |>.and (htu.tendsto.eventually hF_ev.eventually_nhds)
      |>.and hy_ev).mono fun t ⟨⟨ht2, ht_ev⟩, hty⟩ ↦ jetPartial_totalJetDeriv_near ht2 ht_ev hty i,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : (i : ℕ) < n
    · simp only [hi, ↓reduceDIte]
      have hg_d : ContDiffAt ℝ (n - 1 : ℕ) (deriv (g ⟨i, hi⟩)) x := by
        simpa using (hg_cd ⟨i, hi⟩).derivWithin (m := (n - 1 : ℕ))
          (by exact_mod_cast (by omega : n - 1 + 1 ≤ n))
      exact hg_d.of_le (by exact_mod_cast (by omega : (i : ℕ) ≤ n - 1))
    · simp only [hi, ↓reduceDIte]; exact contDiffAt_const
  · by_cases h0 : 0 < (i : ℕ)
    · simp only [h0, ↓reduceDIte]; exact (hg_cd ⟨(i : ℕ) - 1, by omega⟩).of_le
        (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
    · simp only [h0, ↓reduceDIte]; exact contDiffAt_const

/-- **Higher-order null-Lagrangian theorem**: if `Φ` is `C^(n + 2)` near
`(x, y(x), …, y^{(n - 1)}(x))` and `y` is `C^(2 * n)` at `x`, then
`eulerLagrangeOrder n (totalJetDeriv n Φ) y x = 0`. -/
theorem eulerLagrangeOrder_totalJetDeriv_eq_zero {n : ℕ} {Φ : ℝ → (Fin n → ℝ) → ℝ}
    {y : ℝ → ℝ} {x : ℝ} (hΦ : ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry Φ)
      (x, fun j : Fin n ↦ iteratedDeriv (j : ℕ) y x))
    (hy : ContDiffAt ℝ ((2 * n : ℕ) : WithTop ℕ∞) y x) :
    eulerLagrangeOrder n (totalJetDeriv n Φ) y x = 0 := by
  let g : Fin n → ℝ → ℝ := fun j τ ↦ deriv (fun s ↦
    Φ τ (Function.update (fun m ↦ iteratedDeriv (m : ℕ) y τ) j s)) (iteratedDeriv (j : ℕ) y τ)
  obtain ⟨hev_p, hcd_a, hcd_b⟩ := totalJetDeriv_partial_data hΦ hy
  let S : ℕ → ℝ := fun k ↦
    if hk : k < n then (-1 : ℝ) ^ k * iteratedDeriv (k + 1) (g ⟨k, hk⟩) x else 0
  let T : ℕ → ℝ := fun k ↦ if k = 0 then 0 else S (k - 1)
  have hEL : ∀ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * iteratedDeriv (i : ℕ)
      (fun t ↦ jetPartial n (totalJetDeriv n Φ) i t (jetVec n y t)) x =
      T ((i : ℕ) + 1) - T (i : ℕ) := fun i ↦ by
    rw [(hev_p i).iteratedDeriv_eq, iteratedDeriv_add (hcd_a i) (hcd_b i), mul_add]
    have hA : (-1 : ℝ) ^ (i : ℕ) * iteratedDeriv (i : ℕ)
        (fun t ↦ if hi : (i : ℕ) < n then deriv (g ⟨i, hi⟩) t else 0) x = T ((i : ℕ) + 1) := by
      dsimp only [T, S]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]; by_cases hi : (i : ℕ) < n <;> simp [hi, ← iteratedDeriv_succ']
    have hB : (-1 : ℝ) ^ (i : ℕ) * iteratedDeriv (i : ℕ) (fun t ↦
        if h0 : 0 < (i : ℕ) then g ⟨(i : ℕ) - 1, by omega⟩ t else 0) x = -T (i : ℕ) := by
      dsimp only [T, S]; by_cases h0 : 0 < (i : ℕ)
      · have hlt : (i : ℕ) - 1 < n := by omega
        simp only [h0, ↓reduceDIte, h0.ne', ↓reduceIte, hlt]
        rw [show (-1 : ℝ) ^ (i : ℕ) = -(-1 : ℝ) ^ ((i : ℕ) - 1) from by
            conv_lhs => rw [← Nat.sub_add_cancel h0, pow_succ', neg_one_mul],
          show iteratedDeriv (i : ℕ) (g ⟨(i : ℕ) - 1, hlt⟩) x =
            iteratedDeriv ((i : ℕ) - 1 + 1) (g ⟨(i : ℕ) - 1, hlt⟩) x by congr 1; omega]; ring
      · simp [show (i : ℕ) = 0 by omega]
    rw [hA, hB, sub_eq_add_neg]
  rw [eulerLagrangeOrder_apply]; simp_rw [hEL]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ T (k + 1) - T k) (n + 1), Finset.sum_range_sub T (n + 1)]
  simp [T, S]

/-- **Gauge invariance of `eulerLagrangeOrder`**: subtracting `totalJetDeriv n Φ` leaves the
`n`-th order Euler–Lagrange operator unchanged. -/
theorem eulerLagrangeOrder_sub_totalJetDeriv {n : ℕ} {L : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {Φ : ℝ → (Fin n → ℝ) → ℝ} {y : ℝ → ℝ} {x : ℝ}
    (hL_diff : ∀ᶠ t in 𝓝 x, ∀ i : Fin (n + 1), DifferentiableAt ℝ
      (fun s ↦ L t (Function.update (jetVec n y t) i s)) (iteratedDeriv (i : ℕ) y t))
    (hLp : ∀ i : Fin (n + 1), ContDiffAt ℝ (i : ℕ) (fun t ↦ jetPartial n L i t (jetVec n y t)) x)
    (hΦ : ContDiff ℝ ∞ (Function.uncurry Φ))
    (hy : ContDiffAt ℝ ((2 * n : ℕ) : WithTop ℕ∞) y x) :
    eulerLagrangeOrder n (fun t v ↦ L t v - totalJetDeriv n Φ t v) y x =
      eulerLagrangeOrder n L y x := by
  have hΦ_at : ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry Φ)
      (x, fun j : Fin n ↦ iteratedDeriv (j : ℕ) y x) := hΦ.contDiffAt.of_le (by simp)
  obtain ⟨hev_p, hcd_a, hcd_b⟩ := totalJetDeriv_partial_data hΦ_at hy
  rw [eulerLagrangeOrder_sub hL_diff (Eventually.of_forall fun t i ↦
        (hasDerivAt_totalJetDeriv_slice (hΦ.contDiffAt.of_le (by simp))
          (Eventually.of_forall fun q ↦ hΦ.differentiable (by simp) q) i).differentiableAt)
      hLp (fun i ↦ ((hcd_a i).add (hcd_b i)).congr_of_eventuallyEq (hev_p i)),
    eulerLagrangeOrder_totalJetDeriv_eq_zero hΦ_at hy, sub_zero]

/-! ### 4. Dependent-Variable Point-Transformation Chain Rule -/

/-- Recursive jet polynomial expressing `(φ ∘ W)^{(k)}` in terms of `(W, W', …, W^{(k)})`. -/
noncomputable def chainJet (φ : ℝ → ℝ) : (k : ℕ) → (Fin (k + 1) → ℝ) → ℝ
  | 0, w => φ (w 0)
  | k + 1, w => ∑ j : Fin (k + 1), deriv
      (fun s ↦ chainJet φ k (Function.update (fun i ↦ w i.castSucc) j s)) (w j.castSucc) * w j.succ

@[simp, grind =] theorem chainJet_zero (φ : ℝ → ℝ) (w : Fin 1 → ℝ) :
    chainJet φ 0 w = φ (w 0) := rfl

/-- Recursive step defining `chainJet φ (k + 1) w` via coordinate derivatives of `chainJet φ k`. -/
theorem chainJet_succ (φ : ℝ → ℝ) (k : ℕ) (w : Fin (k + 2) → ℝ) : chainJet φ (k + 1) w =
    ∑ j : Fin (k + 1), deriv (fun s ↦ chainJet φ k
      (Function.update (fun i ↦ w i.castSucc) j s)) (w j.castSucc) * w j.succ := rfl

/-- Smoothness of `chainJet φ k` when `φ` is `C^∞`. -/
theorem contDiff_chainJet {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (k : ℕ) :
    ContDiff ℝ ∞ (chainJet φ k) := by
  induction k with
  | zero => exact hφ.comp (finProj 1 0).contDiff
  | succ k ih =>
    let π : (Fin (k + 2) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
      ContinuousLinearMap.pi fun i ↦ finProj (k + 2) i.castSucc
    rw [show chainJet φ (k + 1) = fun w ↦ ∑ j : Fin (k + 1),
        fderiv ℝ (chainJet φ k) (π w) (Pi.single j 1) * w j.succ from funext fun w ↦ by
      rw [chainJet_succ]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← deriv_slice_eq_fderiv (ih.differentiable (by simp) (π w)) j]; rfl]
    exact ContDiff.sum fun j _ ↦ (((ih.fderiv_right (m := ∞) (by simp)).comp
      π.contDiff).clm_apply contDiff_const).mul (finProj (k + 2) j.succ).contDiff

/-- Along any `C^k` trajectory `W` at `x`, `chainJet φ k` evaluates to `(φ ∘ W)^{(k)}(x)`. -/
theorem chainJet_eq_iteratedDeriv {φ W : ℝ → ℝ} {k : ℕ} {x : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hW : ContDiffAt ℝ k W x) :
    chainJet φ k (fun i ↦ iteratedDeriv (i : ℕ) W x) = iteratedDeriv k (φ ∘ W) x := by
  induction k generalizing x with
  | zero => simp [chainJet_zero]
  | succ k ih =>
    let u : ℝ → Fin (k + 1) → ℝ := fun τ j ↦ iteratedDeriv (j : ℕ) W τ
    have hu : HasDerivAt u (fun j : Fin (k + 1) ↦ iteratedDeriv ((j : ℕ) + 1) W x) x :=
      hasDerivAt_pi.mpr fun j ↦ hasDerivAt_iteratedDeriv_of_contDiffAt hW j.isLt
    have hck := contDiff_chainJet hφ k
    have hcomp : HasDerivAt (fun τ ↦ chainJet φ k (u τ)) (fderiv ℝ (chainJet φ k) (u x)
        (fun j ↦ iteratedDeriv ((j : ℕ) + 1) W x)) x := by simpa [Function.comp_def] using
      (hck.differentiable (by simp) (u x)).hasFDerivAt.comp_hasDerivAt x hu
    have hev : (fun τ ↦ chainJet φ k (u τ)) =ᶠ[𝓝 x] iteratedDeriv k (φ ∘ W) :=
      ((hW.of_le (by exact_mod_cast Nat.le_succ k)).eventually (by simp)).mono fun _ hτ ↦ ih hτ
    change ∑ j : Fin (k + 1), deriv (fun s ↦ chainJet φ k (Function.update (u x) j s)) (u x j) *
      iteratedDeriv ((j : ℕ) + 1) W x = _
    rw [← fderiv_pi_apply_eq (hck.differentiable (by simp) (u x)), ← hcomp.deriv,
      hev.deriv_eq, iteratedDeriv_succ]

/-- Partial derivative formula `∂(chainJet φ k)/∂w_i = C(k, i) (φ' ∘ W)^{(k - i)}`. -/
theorem deriv_chainJet_eq {φ W : ℝ → ℝ} {k : ℕ} {x : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hW : ContDiffAt ℝ k W x) (i : Fin (k + 1)) :
    deriv (fun s ↦ chainJet φ k (Function.update (fun j ↦ iteratedDeriv (j : ℕ) W x) i s))
        (iteratedDeriv (i : ℕ) W x) =
      (k.choose (i : ℕ) : ℝ) * iteratedDeriv (k - (i : ℕ)) (deriv φ ∘ W) x := by
  induction k generalizing x with
  | zero => have hi : i = 0 := Fin.ext (by omega); subst hi; simp [chainJet_zero]
  | succ k ih =>
    let u : ℝ → Fin (k + 1) → ℝ := fun τ j ↦ iteratedDeriv (j : ℕ) W τ
    let v : Fin (k + 2) → ℝ := fun j ↦ iteratedDeriv (j : ℕ) W x
    have hck := contDiff_chainJet hφ k
    let π : (Fin (k + 2) → ℝ) → Fin (k + 1) → ℝ := fun w j ↦ w j.castSucc
    have hchain (w : Fin (k + 2) → ℝ) : chainJet φ (k + 1) w =
        fderiv ℝ (chainJet φ k) (π w) (fun j ↦ w j.succ) := by
      rw [chainJet_succ, fderiv_pi_apply_eq (hck.differentiable (by simp) (π w))]
    have htot := (hasDerivAt_fderiv_comp_update (G := chainJet φ k)
      (π := fun s ↦ π (Function.update v i s)) (ψ := fun s (j : Fin (k + 1)) ↦
        Function.update v i s j.succ) (hck.contDiffAt.of_le (by simp))
      (hasDerivAt_castSucc_update v i) (hasDerivAt_pi.mpr fun j ↦
        hasDerivAt_update_apply v i j.succ (v i))).deriv
    simp only [π, Function.update_eq_self] at htot; simp_rw [hchain]
    rw [htot, succ_eq_indicator_eq i]
    have hP (τ : ℝ) (j : Fin (k + 1)) (hτ : ContDiffAt ℝ k W τ) : fderiv ℝ (chainJet φ k) (u τ)
        (Pi.single j 1) = (k.choose (j : ℕ) : ℝ) * iteratedDeriv (k - (j : ℕ)) (deriv φ ∘ W) τ :=
      (deriv_slice_eq_fderiv (hck.differentiable (by simp) (u τ)) j).symm.trans (ih hτ j)
    have hterm1 : ((fderiv ℝ (fderiv ℝ (chainJet φ k)) (u x)) (if hi : (i : ℕ) < k + 1 then
        Pi.single ⟨i, hi⟩ (1 : ℝ) else 0)) (fun j ↦ v j.succ) = if (i : ℕ) < k + 1 then
          (k.choose (i : ℕ) : ℝ) * iteratedDeriv (k - (i : ℕ) + 1) (deriv φ ∘ W) x else 0 := by
      by_cases hi : (i : ℕ) < k + 1
      · simp only [hi, ↓reduceDIte, ↓reduceIte]
        simpa [deriv_const_mul_field, ← iteratedDeriv_succ] using sndFDeriv_apply_eq_deriv
          ((hck.contDiffAt (x := u x)).of_le (by simp)) (hasDerivAt_pi.mpr fun j ↦
            hasDerivAt_iteratedDeriv_of_contDiffAt hW j.isLt : HasDerivAt u (fun j ↦ v j.succ) x)
          (((hW.of_le (by exact_mod_cast Nat.le_succ k)).eventually (by simp)).mono
            fun τ hτ ↦ (hP τ ⟨i, hi⟩ hτ).symm)
      · simp [hi]
    rw [show (fun j : Fin (k + 1) ↦ iteratedDeriv (↑j.castSucc) W x) = u x from rfl, hterm1]
    by_cases hi : (i : ℕ) < k + 1
    · by_cases h0 : 0 < (i : ℕ)
      · simp only [hi, ↓reduceIte, h0, ↓reduceDIte,
          hP x ⟨(i : ℕ) - 1, by omega⟩ (hW.of_le (by exact_mod_cast Nat.le_succ k))]
        rw [show k - (i : ℕ) + 1 = k + 1 - (i : ℕ) by omega,
          show k - ((i : ℕ) - 1) = k + 1 - (i : ℕ) by omega, ← add_mul]
        congr 1; rw [← Nat.sub_add_cancel h0, Nat.choose_succ_succ]; push_cast; ring
      · simp [show (i : ℕ) = 0 by omega]
    · simp only [hi, ↓reduceIte, show 0 < (i : ℕ) by omega, ↓reduceDIte, show (⟨(i : ℕ) - 1,
        by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ from Fin.ext (by dsimp; omega),
        hP x ⟨k, Nat.lt_succ_self k⟩ (hW.of_le (by exact_mod_cast Nat.le_succ k))]
      simp [show (i : ℕ) = k + 1 by omega]

/-- Pullback of a jet Lagrangian `L` along a dependent-variable point transformation `y = φ ∘ W`. -/
noncomputable def pullbackJetLagrangian (n : ℕ) (φ : ℝ → ℝ) (L : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (x : ℝ) (w : Fin (n + 1) → ℝ) : ℝ :=
  L x (fun k : Fin (n + 1) ↦ chainJet φ k.val (fun j : Fin (k.val + 1) ↦ w ⟨j.val, by omega⟩))

theorem pullbackJetLagrangian_def (n : ℕ) (φ : ℝ → ℝ) (L : ℝ → (Fin (n + 1) → ℝ) → ℝ) :
    pullbackJetLagrangian n φ L = fun x w ↦ L x (fun k : Fin (n + 1) ↦
      chainJet φ k.val (fun j : Fin (k.val + 1) ↦ w ⟨j.val, by omega⟩)) := rfl

@[simp, grind =] theorem pullbackJetLagrangian_apply (n : ℕ) (φ : ℝ → ℝ)
    (L : ℝ → (Fin (n + 1) → ℝ) → ℝ) (x : ℝ) (w : Fin (n + 1) → ℝ) :
    pullbackJetLagrangian n φ L x w = L x (fun k : Fin (n + 1) ↦
      chainJet φ k.val (fun j : Fin (k.val + 1) ↦ w ⟨j.val, by omega⟩)) := rfl

/-- **Dependent-variable point-transformation covariance** of `eulerLagrangeOrder`:
`E_n(pullbackJetLagrangian n φ L)[W](x) = φ'(W(x)) * E_n(L)[φ ∘ W](x)`. -/
theorem eulerLagrangeOrder_comp_dependent {n : ℕ} {φ : ℝ → ℝ} {L : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {W : ℝ → ℝ} {x : ℝ} (hφ : ContDiff ℝ ∞ φ) (hW : ContDiffAt ℝ n W x)
    (hLdiff : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ (L t) (jetVec n (φ ∘ W) t))
    (hLp : ∀ k : Fin (n + 1),
      ContDiffAt ℝ (k : ℕ) (fun t ↦ jetPartial n L k t (jetVec n (φ ∘ W) t)) x) :
    eulerLagrangeOrder n (pullbackJetLagrangian n φ L) W x =
      deriv φ (W x) * eulerLagrangeOrder n L (φ ∘ W) x := by
  let Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun w k ↦
    chainJet φ k.val (fun j : Fin (k.val + 1) ↦ w ⟨j.val, by omega⟩)
  have hΨ_cd : ContDiff ℝ ∞ Ψ := contDiff_pi.mpr fun k ↦ (contDiff_chainJet hφ k.val).comp
    (ContinuousLinearMap.pi fun j : Fin (k.val + 1) ↦ finProj (n + 1) ⟨j.val, by omega⟩).contDiff
  have hΨ_diff : ∀ w, DifferentiableAt ℝ Ψ w := fun w ↦ hΨ_cd.differentiable (by simp) w
  let p : Fin (n + 1) → ℝ → ℝ := fun k t ↦ jetPartial n L k t (jetVec n (φ ∘ W) t)
  let q : ℕ → ℝ → ℝ := fun m t ↦ iteratedDeriv m (deriv φ ∘ W) t
  have hpart : ∀ i : Fin (n + 1), (fun t ↦ jetPartial n (pullbackJetLagrangian n φ L) i t
      (jetVec n W t)) =ᶠ[𝓝 x] fun t ↦ ∑ k : Fin (n + 1), if (i : ℕ) ≤ (k : ℕ) then
        ((k : ℕ).choose (i : ℕ) : ℝ) * (p k t * q ((k : ℕ) - (i : ℕ)) t) else 0 := fun i ↦ by
    filter_upwards [hW.eventually (by simp), hLdiff] with t htW htL
    have hΨ_eq : Ψ (jetVec n W t) = jetVec n (φ ∘ W) t := funext fun k ↦
      chainJet_eq_iteratedDeriv hφ (htW.of_le (by exact_mod_cast Nat.le_of_lt_succ k.isLt))
    have hL_fd : DifferentiableAt ℝ (L t) (Ψ (jetVec n W t)) := by rwa [hΨ_eq]
    rw [jetPartial_apply, show (fun s ↦ pullbackJetLagrangian n φ L t
        (Function.update (jetVec n W t) i s)) = fun s ↦ (L t ∘ Ψ)
        (Function.update (jetVec n W t) i s) from rfl, deriv_slice_eq_fderiv (hL_fd.comp
        (jetVec n W t) (hΨ_diff _)) i, (hL_fd.hasFDerivAt.comp (jetVec n W t)
        (hΨ_diff _).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
      pi_eq_sum_smul_single (fderiv ℝ Ψ (jetVec n W t) (Pi.single i 1)), map_sum]
    simp_rw [map_smul, smul_eq_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hder_k : fderiv ℝ Ψ (jetVec n W t) (Pi.single i 1) k =
        deriv (fun s ↦ Ψ (Function.update (jetVec n W t) i s) k) (jetVec n W t i) := by
      have hF' : HasFDerivAt Ψ (fderiv ℝ Ψ (jetVec n W t)) (Function.update (jetVec n W t) i
          (jetVec n W t i)) := by rw [Function.update_eq_self]; exact (hΨ_diff _).hasFDerivAt
      exact (hasDerivAt_pi.mp (hF'.comp_hasDerivAt (jetVec n W t i)
        (hasDerivAt_update (jetVec n W t) i (jetVec n W t i))) k).deriv.symm
    rw [← jetPartial_eq_fderiv hL_fd k, hΨ_eq, hder_k]
    by_cases hik : (i : ℕ) ≤ (k : ℕ)
    · simp only [hik, ↓reduceIte]; let i' : Fin (k.val + 1) := ⟨i.val, Nat.lt_succ_of_le hik⟩
      rw [show (fun s ↦ Ψ (Function.update (jetVec n W t) i s) k) = fun s ↦ chainJet φ k.val
          (Function.update (fun j : Fin (k.val + 1) ↦ iteratedDeriv (j : ℕ) W t) i' s) from
          funext fun s ↦ by
            dsimp only [Ψ]; congr 1; ext j
            simp only [Function.update_apply, Fin.ext_iff, i', jetVec_apply],
        show jetVec n W t i = iteratedDeriv (i' : ℕ) W t from rfl,
        deriv_chainJet_eq hφ (htW.of_le (by exact_mod_cast Nat.le_of_lt_succ k.isLt)) i']
      change ((k : ℕ).choose (i : ℕ) : ℝ) * q ((k : ℕ) - (i : ℕ)) t * p k t = _; ring
    · simp only [hik, ↓reduceIte]; rw [show (fun s ↦ Ψ (Function.update (jetVec n W t) i s) k) =
          fun _ ↦ Ψ (jetVec n W t) k from funext fun s ↦ by
            dsimp only [Ψ]; congr 1; ext j; have := j.isLt
            rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))], deriv_const, zero_mul]
  have hq_cd : ContDiffAt ℝ n (deriv φ ∘ W) x :=
    (((hφ.of_le (by simp) : ContDiff ℝ (∞ + 1) φ).deriv').contDiffAt.of_le (by simp)).comp x hW
  have hcd (i k : Fin (n + 1)) (hik : (i : ℕ) ≤ (k : ℕ)) :
      ContDiffAt ℝ (i : ℕ) (p k) x ∧ ContDiffAt ℝ (i : ℕ) (q ((k : ℕ) - (i : ℕ))) x :=
    ⟨(hLp k).of_le (by exact_mod_cast hik), (contDiffAt_iteratedDeriv_le hq_cd (by omega :
      (k : ℕ) - (i : ℕ) ≤ n)).of_le (by exact_mod_cast (by omega : (i : ℕ) ≤ n - ((k : ℕ) - i)))⟩
  have hterm : ∀ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * iteratedDeriv (i : ℕ)
        (fun t ↦ jetPartial n (pullbackJetLagrangian n φ L) i t (jetVec n W t)) x =
      ∑ k : Fin (n + 1), ∑ r : Fin (n + 1), (if (r : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (k : ℕ) then
          (-1 : ℝ) ^ (i : ℕ) * (((k : ℕ).choose (i : ℕ) * (i : ℕ).choose (r : ℕ)) : ℝ) else 0) *
        (iteratedDeriv (r : ℕ) (p k) x * q ((k : ℕ) - (r : ℕ)) x) := fun i ↦ by
    rw [(hpart i).iteratedDeriv_eq, iteratedDeriv_fun_sum fun k _ ↦ by
        by_cases hik : (i : ℕ) ≤ (k : ℕ)
        · simpa only [hik, ↓reduceIte] using
            contDiffAt_const.mul ((hcd i k hik).1.mul (hcd i k hik).2)
        · simp only [hik, ↓reduceIte]; exact contDiffAt_const, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hik : (i : ℕ) ≤ (k : ℕ)
    · simp only [hik, ↓reduceIte, and_true, iteratedDeriv_const_mul_field]
      rw [show (fun t ↦ p k t * q ((k : ℕ) - (i : ℕ)) t) = p k * q ((k : ℕ) - (i : ℕ)) from rfl,
        iteratedDeriv_mul (hcd i k hik).1 (hcd i k hik).2, Finset.mul_sum, Finset.mul_sum,
        sum_range_succ_eq_sum_fin (Nat.le_of_lt_succ i.isLt)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; by_cases hri : (r : ℕ) ≤ (i : ℕ)
      · simp only [hri, ↓reduceIte, show iteratedDeriv ((i : ℕ) - (r : ℕ))
            (q ((k : ℕ) - (i : ℕ))) x = q ((k : ℕ) - (r : ℕ)) x from by
          dsimp only [q]; simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
          rw [show (i : ℕ) - (r : ℕ) + ((k : ℕ) - (i : ℕ)) = (k : ℕ) - (r : ℕ) by omega]]; ring
      · simp [hri]
    · simp [hik]
  rw [eulerLagrangeOrder_apply]; simp_rw [hterm]; rw [Finset.sum_comm]
  have houter (k : Fin (n + 1)) : (∑ i : Fin (n + 1), ∑ r : Fin (n + 1),
      (if (r : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (k : ℕ) then (-1 : ℝ) ^ (i : ℕ) *
        (((k : ℕ).choose (i : ℕ) * (i : ℕ).choose (r : ℕ)) : ℝ) else 0) *
        (iteratedDeriv (r : ℕ) (p k) x * q ((k : ℕ) - (r : ℕ)) x)) =
      (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv (k : ℕ) (p k) x * deriv φ (W x) := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, alternating_choose_sum_signed k]
    simp [q]; ring
  simp_rw [houter]; rw [eulerLagrangeOrder_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [p]; ring

/-! ### 5. Hojman Linear-Operator Lagrangian Theorem and Concrete Witnesses -/

/-- The **Hojman linear-operator Lagrangian** `L_a(x, v) = v_0 * ∑ k, a_k(x) v_k`. -/
noncomputable def linearOpLagrangian (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ)
    (x : ℝ) (v : Fin (n + 1) → ℝ) : ℝ := v 0 * ∑ k : Fin (n + 1), a k x * v k

theorem linearOpLagrangian_def (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) :
    linearOpLagrangian n a = fun x v ↦ v 0 * ∑ k : Fin (n + 1), a k x * v k := rfl

@[simp, grind =] theorem linearOpLagrangian_apply (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (x : ℝ)
    (v : Fin (n + 1) → ℝ) : linearOpLagrangian n a x v = v 0 * ∑ k, a k x * v k := rfl

private lemma hasDerivAt_linearOpLagrangian_slice (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) (x : ℝ) (v : Fin (n + 1) → ℝ) :
    HasDerivAt (fun s ↦ linearOpLagrangian n a x (Function.update v i s))
      ((if 0 = i then 1 else 0) * (∑ k : Fin (n + 1), a k x * v k) + v 0 * a i x) (v i) := by
  have hsum : HasDerivAt (fun s ↦ ∑ k : Fin (n + 1), a k x * Function.update v i s k)
      (a i x) (v i) := by simpa using HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    (hasDerivAt_update_apply v i k (v i)).const_mul (a k x)
  simpa [linearOpLagrangian_apply, Function.update_eq_self] using
    (hasDerivAt_update_apply v i 0 (v i)).fun_mul hsum

/-- Zeroth jet partial derivative of the Hojman linear-operator Lagrangian. -/
theorem jetPartial_linearOpLagrangian_zero (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (x : ℝ)
    (v : Fin (n + 1) → ℝ) : jetPartial n (linearOpLagrangian n a) 0 x v =
      a 0 x * v 0 + ∑ k : Fin (n + 1), a k x * v k := by
  rw [jetPartial_apply, (hasDerivAt_linearOpLagrangian_slice n a 0 x v).deriv]; simp; ring

/-- Positive-index (`i ≠ 0`) jet partial derivative of the Hojman linear-operator Lagrangian. -/
theorem jetPartial_linearOpLagrangian_ne {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ) {i : Fin (n + 1)}
    (hi : i ≠ 0) (x : ℝ) (v : Fin (n + 1) → ℝ) :
    jetPartial n (linearOpLagrangian n a) i x v = a i x * v 0 := by
  rw [jetPartial_apply, (hasDerivAt_linearOpLagrangian_slice n a i x v).deriv]
  simp [hi.symm, mul_comm]

/-- **Hojman linear-operator Lagrangian theorem**: unconditionally for all `n`, `a`, `y`, `x`,
`eulerLagrangeOrder n (linearOpLagrangian n a) y x =
ODE.nthOrderLinearOp n a y x + ODE.nthOrderFormalAdjoint n a y x`. -/
theorem eulerLagrangeOrder_linearOpLagrangian (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ)
    (y : ℝ → ℝ) (x : ℝ) : eulerLagrangeOrder n (linearOpLagrangian n a) y x =
      ODE.nthOrderLinearOp n a y x + ODE.nthOrderFormalAdjoint n a y x := by
  rw [eulerLagrangeOrder_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))),
    show (fun t ↦ jetPartial n (linearOpLagrangian n a) 0 t (jetVec n y t)) = fun t ↦ a 0 t * y t +
      ODE.nthOrderLinearOp n a y t from funext fun t ↦ by
        rw [jetPartial_linearOpLagrangian_zero, ODE.nthOrderLinearOp_apply]; simp [jetVec_apply],
    Finset.sum_congr rfl fun i hi ↦ by
      rw [show (fun t ↦ jetPartial n (linearOpLagrangian n a) i t (jetVec n y t)) = fun t ↦
        a i t * y t from funext fun t ↦ by
          rw [jetPartial_linearOpLagrangian_ne a (Finset.mem_erase.mp hi).1]; simp [jetVec_apply]],
    ODE.nthOrderFormalAdjoint_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
  simp only [Fin.val_zero, pow_zero, one_mul, iteratedDeriv_zero]; ring

/-- Self-adjoint specialization of `eulerLagrangeOrder_linearOpLagrangian` on `S`. -/
theorem eulerLagrangeOrder_linearOpLagrangian_of_isSelfAdjoint {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ}
    {S : Set ℝ} (ha : ODE.IsSelfAdjointLinearOpOn n a S) {y : ℝ → ℝ} {x : ℝ} (hx : x ∈ S)
    (hy : ContDiffAt ℝ n y x) :
    eulerLagrangeOrder n (linearOpLagrangian n a) y x = 2 * ODE.nthOrderLinearOp n a y x := by
  rw [eulerLagrangeOrder_linearOpLagrangian, ha.2 y x hx hy, two_mul]

/-- Global specialization of `eulerLagrangeOrder_linearOpLagrangian_of_isSelfAdjoint` on `ℝ`. -/
theorem eulerLagrangeOrder_linearOpLagrangian_of_isSelfAdjoint_univ {n : ℕ}
    {a : Fin (n + 1) → ℝ → ℝ} (ha : ODE.IsSelfAdjointLinearOp n a) {y : ℝ → ℝ} {x : ℝ}
    (hy : ContDiffAt ℝ n y x) :
    eulerLagrangeOrder n (linearOpLagrangian n a) y x = 2 * ODE.nthOrderLinearOp n a y x :=
  eulerLagrangeOrder_linearOpLagrangian_of_isSelfAdjoint (ha.on Set.univ) (Set.mem_univ x) hy

private lemma totalJetDeriv_mul_proj {n : ℕ} {j₀ j₁ : Fin n} (hne : j₀ ≠ j₁) (t : ℝ)
    (v : Fin (n + 1) → ℝ) : totalJetDeriv n (fun _ u ↦ u j₀ * u j₁) t v =
      v j₁.castSucc * v j₀.succ + v j₀.castSucc * v j₁.succ := by
  rw [totalJetDeriv_apply, deriv_const, zero_add]
  have hterm (j : Fin n) : deriv (fun s ↦ Function.update (fun m ↦ v m.castSucc) j s j₀ *
        Function.update (fun m ↦ v m.castSucc) j s j₁) (v j.castSucc) * v j.succ =
      (if j = j₀ then v j₁.castSucc * v j₀.succ else 0) +
        if j = j₁ then v j₀.castSucc * v j₁.succ else 0 := by
    have hd := ((hasDerivAt_update_apply (fun m ↦ v m.castSucc) j j₀ (v j.castSucc)).fun_mul
      (hasDerivAt_update_apply (fun m ↦ v m.castSucc) j j₁ (v j.castSucc))).deriv
    simp only [Function.update_eq_self] at hd; rw [hd]
    by_cases h0 : j = j₀; · subst h0; simp [hne, hne.symm, mul_comm]
    · by_cases h1 : j = j₁; · subst h1; simp [hne, hne.symm]
      · simp [h0, h1, Ne.symm h0, Ne.symm h1]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma witness_selfAdjoint_gauge {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ}
    {L₀ : ℝ → (Fin (n + 1) → ℝ) → ℝ} (j₀ j₁ : Fin n) (x : ℝ)
    (ha : ∀ k : Fin (n + 1), ContDiffAt ℝ n (a k) x) (hsa : ODE.IsSelfAdjointLinearOp n a)
    (hgauge : ∀ t v,
      linearOpLagrangian n a t v - totalJetDeriv n (fun _ u ↦ u j₀ * u j₁) t v = L₀ t v) :
    (∀ v : Fin (n + 1) → ℝ,
      linearOpLagrangian n a x v - totalJetDeriv n (fun _ u ↦ u j₀ * u j₁) x v = L₀ x v) ∧
    (∀ y : ℝ → ℝ, ContDiffAt ℝ (2 * n : ℕ) y x →
      eulerLagrangeOrder n L₀ y x = 2 * ODE.nthOrderLinearOp n a y x) := by
  refine ⟨hgauge x, fun y hy ↦ ?_⟩
  have hp (i : Fin (n + 1)) : ContDiffAt ℝ (i : ℕ)
      (fun t ↦ jetPartial n (linearOpLagrangian n a) i t (jetVec n y t)) x := by
    by_cases hi : i = 0
    · subst hi; rw [show (fun t ↦ jetPartial n (linearOpLagrangian n a) 0 t (jetVec n y t)) =
        fun t ↦ a 0 t * y t + ∑ k : Fin (n + 1), a k t * iteratedDeriv (k : ℕ) y t from
        funext fun t ↦ by rw [jetPartial_linearOpLagrangian_zero]; simp [jetVec_apply]]
      exact (((ha 0).of_le (by simp)).mul (hy.of_le (by simp))).add (ContDiffAt.sum fun k _ ↦
        ((ha k).of_le (by simp)).mul ((contDiffAt_iteratedDeriv_le hy (by omega :
          (k : ℕ) ≤ 2 * n)).of_le (by simp)))
    · rw [show (fun t ↦ jetPartial n (linearOpLagrangian n a) i t (jetVec n y t)) = fun t ↦
        a i t * y t from funext fun t ↦ by
          rw [jetPartial_linearOpLagrangian_ne a hi]; simp [jetVec_apply]]
      exact ((ha i).of_le (by exact_mod_cast Nat.le_of_lt_succ i.isLt)).mul
        (hy.of_le (by exact_mod_cast (by omega : (i : ℕ) ≤ 2 * n)))
  rw [show L₀ = fun t v ↦ linearOpLagrangian n a t v - totalJetDeriv n (fun _ u ↦ u j₀ * u j₁)
      t v from funext fun t ↦ funext fun v ↦ (hgauge t v).symm,
    eulerLagrangeOrder_sub_totalJetDeriv (Eventually.of_forall fun t i ↦
      (hasDerivAt_linearOpLagrangian_slice n a i t _).differentiableAt) hp
      (((finProj n j₀).contDiff.comp contDiff_snd).mul ((finProj n j₁).contDiff.comp
        contDiff_snd)) hy, eulerLagrangeOrder_linearOpLagrangian, (hsa.on Set.univ).2 y x
      (Set.mem_univ x) (hy.of_le (by exact_mod_cast (by omega : n ≤ 2 * n))), two_mul]

/-- Non-degenerate harmonic oscillator witness (`y'' + y`): gauge reduction and `Real.sin`. -/
theorem harmonic_gauge_reduction_witness (x : ℝ) :
    (∀ v : Fin 3 → ℝ, linearOpLagrangian 2 ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1] x v -
        totalJetDeriv 2 (fun _ u ↦ u 0 * u 1) x v = v 0 ^ 2 - v 1 ^ 2) ∧
    (∀ y : ℝ → ℝ, ContDiffAt ℝ 4 y x → eulerLagrangeOrder 2 (fun _ v ↦ v 0 ^ 2 - v 1 ^ 2) y x =
        2 * ODE.nthOrderLinearOp 2 ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1] y x) ∧
    (eulerLagrangeOrder 2 (fun _ v ↦ v 0 ^ 2 - v 1 ^ 2) Real.sin x = 0 ∧ Real.sin ≠ 0) := by
  obtain ⟨h1, h2⟩ := witness_selfAdjoint_gauge 0 1 x
    (fun k ↦ by fin_cases k <;> exact contDiffAt_const) ODE.isSelfAdjointLinearOp_harmonic
    (L₀ := fun _ v ↦ v 0 ^ 2 - v 1 ^ 2) fun t v ↦ by
      rw [linearOpLagrangian_apply, Fin.sum_univ_three, totalJetDeriv_mul_proj (by decide)]
      dsimp; ring
  refine ⟨h1, h2, ?_, fun h ↦ absurd (congrFun h (Real.pi / 2)) (by norm_num)⟩
  rw [h2 Real.sin (Real.contDiff_sin.contDiffAt), ODE.nthOrderLinearOp_apply, Fin.sum_univ_three]
  dsimp; rw [show iteratedDeriv 2 Real.sin x = -Real.sin x from by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin]; exact Real.deriv_cos]
  simp [iteratedDeriv_zero]

/-- Non-degenerate fourth-order beam witness (`y'''' + y`): gauge reduction and `Real.exp`. -/
theorem fourth_harmonic_gauge_reduction_witness (x : ℝ) :
    (∀ v : Fin 5 → ℝ,
      linearOpLagrangian 4 ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1] x v -
        totalJetDeriv 4 (fun _ u ↦ u 0 * u 3) x v = v 0 ^ 2 - v 1 * v 3) ∧
    (∀ y : ℝ → ℝ, ContDiffAt ℝ 8 y x → eulerLagrangeOrder 4 (fun _ v ↦ v 0 ^ 2 - v 1 * v 3) y x =
        2 * ODE.nthOrderLinearOp 4
          ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1] y x) ∧
    eulerLagrangeOrder 4 (fun _ v ↦ v 0 ^ 2 - v 1 * v 3) Real.exp x = 4 * Real.exp x := by
  obtain ⟨h1, h2⟩ := witness_selfAdjoint_gauge 0 3 x
    (fun k ↦ by fin_cases k <;> exact contDiffAt_const) ODE.isSelfAdjointLinearOp_fourth_harmonic
    (L₀ := fun _ v ↦ v 0 ^ 2 - v 1 * v 3) fun t v ↦ by
      rw [linearOpLagrangian_apply, Fin.sum_univ_five, totalJetDeriv_mul_proj (by decide)]
      dsimp; ring
  refine ⟨h1, h2, ?_⟩
  rw [h2 Real.exp (Real.contDiff_exp.contDiffAt), ODE.nthOrderLinearOp_apply, Fin.sum_univ_five]
  dsimp; simp only [(fun k ↦ by simpa using congrFun (iteratedDeriv_exp_const_mul k 1) x :
    ∀ k : ℕ, iteratedDeriv k Real.exp x = Real.exp x)]; ring

/-- Non-degenerate dependent point-transformation witness (`φ = Real.exp`, `W t = 2 * t`). -/
theorem exp_point_transform_witness (x : ℝ) :
    eulerLagrangeOrder 2 (pullbackJetLagrangian 2 Real.exp (fun _ v ↦ v 0 ^ 2 - v 1 ^ 2))
        (fun t ↦ 2 * t) x = Real.exp (2 * x) * eulerLagrangeOrder 2
        (fun _ v ↦ v 0 ^ 2 - v 1 ^ 2) (Real.exp ∘ fun t ↦ 2 * t) x ∧
    eulerLagrangeOrder 2 (pullbackJetLagrangian 2 Real.exp (fun _ v ↦ v 0 ^ 2 - v 1 ^ 2))
        (fun t ↦ 2 * t) x = 10 * Real.exp (4 * x) := by
  let L₀ : (Fin 3 → ℝ) → ℝ := fun v ↦ v 0 ^ 2 - v 1 ^ 2; let W : ℝ → ℝ := fun t ↦ 2 * t
  have hW_cd : ContDiff ℝ ∞ W := contDiff_const.mul contDiff_id
  have hL_cd : ContDiff ℝ ∞ L₀ := ((finProj 3 0).contDiff.pow 2).sub ((finProj 3 1).contDiff.pow 2)
  have hcomp := eulerLagrangeOrder_comp_dependent Real.contDiff_exp (hW_cd.contDiffAt.of_le
      (by simp)) (Eventually.of_forall fun _ ↦ hL_cd.differentiable (by simp) _) fun k ↦ by
    rw [show (fun t ↦ jetPartial 2 (fun _ ↦ L₀) k t (jetVec 2 (Real.exp ∘ W) t)) =
        fun t ↦ fderiv ℝ L₀ (jetVec 2 (Real.exp ∘ W) t) (Pi.single k 1) from
      funext fun t ↦ jetPartial_eq_fderiv (hL_cd.differentiable (by simp) _) k]
    exact (((((hL_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).contDiffAt.of_le
      (by simp)).comp x (contDiffAt_jetVec ((Real.contDiff_exp.comp hW_cd).contDiffAt.of_le
      (by simp))))).of_le (by exact_mod_cast Nat.le_of_lt_succ k.isLt)
  rw [show deriv Real.exp (W x) = Real.exp (2 * x) by simp [W]] at hcomp; refine ⟨hcomp, ?_⟩
  rw [hcomp, (harmonic_gauge_reduction_witness x).2.1 (Real.exp ∘ W)
      ((Real.contDiff_exp.comp hW_cd).contDiffAt.of_le (by simp)), ODE.nthOrderLinearOp_apply,
    Fin.sum_univ_three]
  dsimp; simp only [iteratedDeriv_zero, show (Real.exp ∘ W) = fun t ↦ Real.exp (2 * t) from rfl,
    congrFun (iteratedDeriv_exp_const_mul 2 2) x, show Real.exp (4 * x) =
      Real.exp (2 * x) * Real.exp (2 * x) by rw [← Real.exp_add]; ring_nf]; norm_num; ring

end CalculusOfVariations
end
