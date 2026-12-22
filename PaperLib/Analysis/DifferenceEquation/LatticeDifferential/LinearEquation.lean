module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linear Lattice Differential Equations

General theory of linear finite-range lattice differential equations on `ℤ` and `ℕ` over rings,
modules, and `[RCLike 𝕜]`: discrete Laplacian and shift-convolution operators, exponential and
polynomial-growth uniqueness, parity preservation under even kernels, superposition principles,
and Duhamel's formula.

## Main declarations

* `PaperLib.Lattice.discreteLaplacian`, `PaperLib.Lattice.discreteLaplacian_def`,
  `PaperLib.Lattice.discreteLaplacian_zero`, `PaperLib.Lattice.discreteLaplacian_add`,
  `PaperLib.Lattice.discreteLaplacian_sub`, `PaperLib.Lattice.discreteLaplacian_neg`,
  `PaperLib.Lattice.discreteLaplacian_smul`, `PaperLib.Lattice.discreteLaplacian_const`,
  `PaperLib.Lattice.discreteLaplacian_reflect`, `PaperLib.Lattice.discreteLaplacian_eq_zero_iff`,
  `PaperLib.Lattice.exists_discreteLaplacian_ne_zero`: 1D discrete Laplacian and algebraic API.
* `PaperLib.Lattice.shiftConv`, `PaperLib.Lattice.shiftConv_def`,
  `PaperLib.Lattice.shiftConv_zero_fun`, `PaperLib.Lattice.shiftConv_add`,
  `PaperLib.Lattice.shiftConv_sub`, `PaperLib.Lattice.shiftConv_neg`,
  `PaperLib.Lattice.shiftConv_smul`, `PaperLib.Lattice.shiftConv_one_laplacian`,
  `PaperLib.Lattice.shiftConv_reflect_of_even`:
  finite-range shift convolution, Laplacian specialization, and reflection equivariance.
* `PaperLib.Lattice.uniqueness_halfLine_exp`, `PaperLib.Lattice.uniqueness_halfLine_poly`,
  `PaperLib.Lattice.uniqueness_wholeLine_exp`, `PaperLib.Lattice.uniqueness_wholeLine_bounded`:
  uniqueness under exponential, polynomial, or bounded spatial growth.
* `PaperLib.Lattice.symmetry_odd_wholeLine`, `PaperLib.Lattice.symmetry_odd_wholeLine_zero`,
  `PaperLib.Lattice.symmetry_even_wholeLine`: parity preservation for even kernels.
* `PaperLib.Lattice.superposition_halfLine`, `PaperLib.Lattice.superposition_wholeLine`:
  superposition principles and exponential Grönwall bounds on `ℕ × [0, T]` and `ℤ × [0, T]`.
* `PaperLib.Lattice.fundamentalSolution_uniform_l1_bound`, `PaperLib.Lattice.duhamel_wholeLine`,
  `PaperLib.Lattice.duhamel_wholeLine_unique`:
  uniform `ℓ¹` fundamental-solution bound and Duhamel's formula.

## References

* G. Teschl, *Jacobi Operators and Completely Integrable Nonlinear Lattices*, Mathematical
  Surveys and Monographs, American Mathematical Society (1999), DOI `10.1090/surv/072`.
* W. Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge University Press (2000),
  DOI `10.1017/cbo9780511470967`.
* A. Grigor'yan, *Introduction to Analysis on Graphs*, University Lecture Series, American
  Mathematical Society (2018), DOI `10.1090/ulect/071`.
* B. Nica, *A Brief Introduction to Spectral Graph Theory*, EMS Textbooks in Mathematics,
  EMS Press (2018), DOI `10.4171/188`.
* X. Chen and J.-S. Guo, *Uniqueness and existence of traveling waves for discrete quasilinear
  monostable dynamics*, Mathematische Annalen (2003), DOI `10.1007/s00208-003-0414-0`.
* W. Arendt, C. J. K. Batty, M. Hieber, and F. Neubrander, *Vector-valued Laplace Transforms
  and Cauchy Problems*, Springer Basel (2001), DOI `10.1007/978-3-0348-5075-9`.
* Edagardo Álvarez, Marina Murillo-Arcila, Rodrigo Ponce, Juan C. Pozo, *Logarithmic Bramson
  correction for Fisher--KPP equations on homogeneous trees*, arXiv:2609.33805 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Lattice

/-! ### Discrete Laplacian and Shift Convolution -/

section DiscreteLaplacian

variable {E : Type*} [AddCommGroup E]

/-- One-dimensional discrete Laplacian `(Δ u)(x) = u(x + 1) - 2 • u(x) + u(x - 1)` on `ℤ`. -/
def discreteLaplacian (u : ℤ → E) (x : ℤ) : E := u (x + 1) - (2 : ℤ) • u x + u (x - 1)

/-- Unfolds `PaperLib.Lattice.discreteLaplacian`. -/
theorem discreteLaplacian_def (u : ℤ → E) (x : ℤ) :
    discreteLaplacian u x = u (x + 1) - (2 : ℤ) • u x + u (x - 1) := by rfl

@[simp, grind =] theorem discreteLaplacian_zero (x : ℤ) :
    discreteLaplacian (0 : ℤ → E) x = 0 := by simp [discreteLaplacian]

@[simp, grind =] theorem discreteLaplacian_add (u v : ℤ → E) (x : ℤ) :
    discreteLaplacian (u + v) x = discreteLaplacian u x + discreteLaplacian v x := by
  simp only [discreteLaplacian, Pi.add_apply, smul_add]; abel

@[simp, grind =] theorem discreteLaplacian_sub (u v : ℤ → E) (x : ℤ) :
    discreteLaplacian (u - v) x = discreteLaplacian u x - discreteLaplacian v x := by
  simp only [discreteLaplacian, Pi.sub_apply, smul_sub]; abel

@[simp, grind =] theorem discreteLaplacian_neg (u : ℤ → E) (x : ℤ) :
    discreteLaplacian (-u) x = -discreteLaplacian u x := by
  simp only [discreteLaplacian, Pi.neg_apply, smul_neg]; abel

@[simp, grind =] theorem discreteLaplacian_smul {R : Type*} [Ring R] [Module R E]
    (c : R) (u : ℤ → E) (x : ℤ) : discreteLaplacian (c • u) x = c • discreteLaplacian u x := by
  simp only [discreteLaplacian, Pi.smul_apply, smul_add, smul_sub, smul_comm c (2 : ℤ)]

@[simp] theorem discreteLaplacian_const (c : E) (x : ℤ) :
    discreteLaplacian (fun _ ↦ c) x = 0 := by simp only [discreteLaplacian, two_zsmul]; abel

/-- Reflection equivariance of the discrete Laplacian. -/
theorem discreteLaplacian_reflect (u : ℤ → E) (x : ℤ) :
    discreteLaplacian (fun y ↦ u (-y)) x = discreteLaplacian u (-x) := by
  simp only [discreteLaplacian, neg_add, sub_eq_add_neg]; abel_nf

/-- Discrete harmonic functions on `ℤ` are precisely the affine functions
`x ↦ u 0 + x • (u 1 - u 0)`. -/
theorem discreteLaplacian_eq_zero_iff (u : ℤ → E) :
    (∀ x, discreteLaplacian u x = 0) ↔ ∀ x, u x = u 0 + x • (u 1 - u 0) := by
  refine ⟨fun h ↦ ?_, fun h x ↦ by
    rw [discreteLaplacian, h (x + 1), h x, h (x - 1), add_zsmul, sub_zsmul, one_zsmul, two_zsmul]
    abel⟩
  have hstep : ∀ x : ℤ, u (x + 1) - u x = u x - u (x - 1) := fun x ↦ by
    have hx := h x; simp only [discreteLaplacian, two_zsmul] at hx
    calc u (x + 1) - u x = (u (x + 1) - (u x + u x) + u (x - 1)) + (u x - u (x - 1)) := by abel
      _ = u x - u (x - 1) := by rw [hx, zero_add]
  have hdiff : ∀ x : ℤ, u (x + 1) - u x = u 1 - u 0 := fun x ↦ by
    induction x using Int.induction_on with
    | zero => simp
    | succ n ih => rw [hstep (n + 1)]; simpa [add_sub_cancel_right] using ih
    | pred n ih => rw [sub_add_cancel]; exact (hstep (-(n : ℤ))).symm.trans ih
  intro x; induction x using Int.induction_on with
  | zero => simp
  | succ n ih =>
    calc u ((n : ℤ) + 1) = (u ((n : ℤ) + 1) - u n) + u n := by abel
      _ = u 0 + ((n : ℤ) + 1) • (u 1 - u 0) := by rw [hdiff n, ih, add_zsmul, one_zsmul]; abel
  | pred n ih =>
    have hd := hdiff (-(n : ℤ) - 1); rw [sub_add_cancel] at hd
    calc u (-(n : ℤ) - 1) = u (-(n : ℤ)) - (u (-(n : ℤ)) - u (-(n : ℤ) - 1)) := by abel
      _ = u 0 + (-(n : ℤ) - 1) • (u 1 - u 0) := by rw [hd, ih, sub_zsmul, one_zsmul]; abel

/-- Nontriviality witness: over any nontrivial group, `discreteLaplacian` is not identically
zero. -/
theorem exists_discreteLaplacian_ne_zero [Nontrivial E] :
    ∃ (u : ℤ → E) (x : ℤ), discreteLaplacian u x ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  exact ⟨fun y ↦ if y = 0 then a else 0, 1, by simp [discreteLaplacian, ha]⟩

end DiscreteLaplacian

section ShiftConv

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- Finite-range discrete shift convolution `(L u)(x) = ∑_{i=-m}^{m} a_i • u(x - i)` on `ℤ`. -/
def shiftConv (m : ℕ) (a : ℤ → R) (u : ℤ → E) (x : ℤ) : E :=
  ∑ i ∈ Finset.Icc (-(m : ℤ)) m, a i • u (x - i)

/-- Unfolds `PaperLib.Lattice.shiftConv`. -/
theorem shiftConv_def (m : ℕ) (a : ℤ → R) (u : ℤ → E) (x : ℤ) :
    shiftConv m a u x = ∑ i ∈ Finset.Icc (-(m : ℤ)) m, a i • u (x - i) := by rfl

@[simp, grind =] theorem shiftConv_zero_fun (m : ℕ) (a : ℤ → R) (x : ℤ) :
    shiftConv m a (0 : ℤ → E) x = 0 := by simp [shiftConv]

@[simp, grind =] theorem shiftConv_add (m : ℕ) (a : ℤ → R) (u v : ℤ → E) (x : ℤ) :
    shiftConv m a (u + v) x = shiftConv m a u x + shiftConv m a v x := by
  simp [shiftConv, smul_add, Finset.sum_add_distrib]

@[simp, grind =] theorem shiftConv_sub (m : ℕ) (a : ℤ → R) (u v : ℤ → E) (x : ℤ) :
    shiftConv m a (u - v) x = shiftConv m a u x - shiftConv m a v x := by
  simp [shiftConv, smul_sub, Finset.sum_sub_distrib]

@[simp, grind =] theorem shiftConv_neg (m : ℕ) (a : ℤ → R) (u : ℤ → E) (x : ℤ) :
    shiftConv m a (-u) x = -shiftConv m a u x := by simp [shiftConv]

/-- For `m = 1` and `(a(-1), a(0), a(1)) = (c, -2c, c)`, `shiftConv` equals
`c • discreteLaplacian`. -/
theorem shiftConv_one_laplacian {a : ℤ → R} {c : R}
    (hm1 : a (-1) = c) (h0 : a 0 = -(2 : R) * c) (h1 : a 1 = c) (u : ℤ → E) (x : ℤ) :
    shiftConv 1 a u x = c • discreteLaplacian u x := by
  have hIcc : Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} := by decide
  rw [shiftConv, Nat.cast_one, hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, hm1, h0, h1, sub_neg_eq_add, sub_zero, discreteLaplacian, smul_add,
    smul_sub, neg_mul, neg_smul,
    show ((2 : R) * c) • u x = c • (2 : ℤ) • u x by rw [mul_smul, two_smul, two_zsmul, smul_add]]
  abel

/-- Reflection equivariance of finite-range shift convolution with an even coefficient kernel. -/
theorem shiftConv_reflect_of_even {m : ℕ} {a : ℤ → R}
    (ha : ∀ i ∈ Finset.Icc (-(m : ℤ)) m, a (-i) = a i) (u : ℤ → E) (x : ℤ) :
    shiftConv m a (fun y ↦ u (-y)) x = shiftConv m a u (-x) := by
  refine Finset.sum_nbij (fun i ↦ -i) (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
    (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun i hi ↦ ⟨-i, by simp only [Finset.mem_coe, Finset.mem_Icc] at hi ⊢; omega, neg_neg i⟩)
    (fun i hi ↦ by rw [ha i hi, show -x - -i = -(x - i) by ring])

end ShiftConv

@[simp, grind =] theorem shiftConv_smul {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    (m : ℕ) (a : ℤ → R) (c : R) (u : ℤ → E) (x : ℤ) :
    shiftConv m a (c • u) x = c • shiftConv m a u x := by
  simp only [shiftConv, Pi.smul_apply, Finset.smul_sum, smul_comm c]

section Analytic

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Private Calculus, Picard–Grönwall, and Series Helpers -/

private lemma norm_shiftConv_le {m : ℕ} (a u : ℤ → 𝕜) (x : ℤ) :
    ‖shiftConv m a u x‖ ≤ ∑ i ∈ Finset.Icc (-(m : ℤ)) m, ‖a i‖ * ‖u (x - i)‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [smul_eq_mul, norm_mul])

private lemma continuousOn_shiftConv {m : ℕ} {a : ℤ → 𝕜} {u : ℤ → ℝ → 𝕜} {s : Set ℝ} {x : ℤ}
    (hu : ∀ i ∈ Finset.Icc (-(m : ℤ)) m, ContinuousOn (u (x - i)) s) :
    ContinuousOn (fun t ↦ shiftConv m a (fun y ↦ u y t) x) s :=
  continuousOn_finsetSum _ fun i hi ↦ (hu i hi).const_smul (a i)

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {f f' : ℝ → 𝕜} {T a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (hf' : ContinuousOn f' (Icc 0 T)) : ∫ s in a..b, f' s = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht ↦ (hderiv t (Icc_subset_Icc ha hb ht)).continuousWithinAt.mono (Icc_subset_Icc ha hb))
    (fun t ht ↦ (hderiv t ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩).hasDerivAt
      (Icc_mem_nhds (ha.trans_lt ht.1) (ht.2.trans_le hb)))
    ((hf'.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab)

private lemma hasDerivWithinAt_intervalIntegral_Icc {g : ℝ → 𝕜} {T t : ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (g t) (Icc 0 T) t := by
  have hint : IntervalIntegrable g volume 0 t :=
    (hg.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  rcases ht.1.eq_or_lt with rfl | ht0
  · rcases ht.2.eq_or_lt with rfl | hT0
    · rw [Icc_self, hasDerivWithinAt_iff_tendsto_slope]; simp
    · exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici 0) (t := Ioi 0) hint
        ((hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc 0).filter_mono
          (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hT0)))
        ((hg 0 ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hT0))).mono Icc_subset_Ici_self
  · rcases ht.2.eq_or_lt with rfl | htT
    · exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Iic t) (t := Iic t) hint
        ((hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
          (nhdsWithin_le_of_mem (Icc_mem_nhdsLE ht0)))
        ((hg t ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE ht0))).mono Icc_subset_Iic_self
    · have hmem : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht0 htT
      exact (intervalIntegral.integral_hasDerivAt_right hint
        (by rw [← nhdsWithin_eq_nhds.mpr hmem]
            exact hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        ((hg t ht).continuousAt hmem)).hasDerivWithinAt

/-- Unified weighted Picard–Grönwall estimate on a domain `P` with interior `Q`: yields both
exponential-growth uniqueness (`A = 0`) and finite-sum Grönwall estimates (`w = ρ = 1`). -/
private lemma weighted_picard_bound {m : ℕ} {T A B : ℝ} {a : ℤ → 𝕜} {u : ℤ → ℝ → 𝕜}
    {P Q : ℤ → Prop} {w ρ : ℤ → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hshift : ∀ x, Q x → ∀ i ∈ Finset.Icc (-(m : ℤ)) m, P (x - i))
    (hw_nn : ∀ x, P x → 0 ≤ w x) (hρ_nn : ∀ i, 0 ≤ ρ i)
    (hw_shift : ∀ x, Q x → ∀ i ∈ Finset.Icc (-(m : ℤ)) m, w x ≤ ρ i * w (x - i))
    (hderiv : ∀ x, Q x → ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (u x) (shiftConv m a (fun y ↦ u y t) x) (Icc 0 T) t)
    (hcont_bdry : ∀ x, P x → ¬ Q x → ContinuousOn (u x) (Icc 0 T))
    (hinit : ∀ x, Q x → ‖u x 0‖ * w x ≤ A)
    (hbdry : ∀ x, P x → ¬ Q x → ∀ t ∈ Icc 0 T, ‖u x t‖ * w x ≤ A)
    (hbdd : ∀ x, P x → ∀ t ∈ Icc 0 T, ‖u x t‖ * w x ≤ B) :
    ∀ x, P x → ∀ t ∈ Icc 0 T,
      ‖u x t‖ * w x ≤ A * Real.exp ((∑ i ∈ Finset.Icc (-(m : ℤ)) m, ‖a i‖ * ρ i) * t) := by
  classical
  set K : ℝ := ∑ i ∈ Finset.Icc (-(m : ℤ)) m, ‖a i‖ * ρ i
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (hρ_nn i)
  have hcont_conv : ∀ x, Q x → ContinuousOn (fun t ↦ shiftConv m a (fun y ↦ u y t) x) (Icc 0 T) :=
    fun x hqx ↦ continuousOn_shiftConv fun i hi ↦ by
      by_cases hq : Q (x - i)
      · exact fun t ht ↦ (hderiv (x - i) hq t ht).continuousWithinAt
      · exact hcont_bdry (x - i) (hshift x hqx i hi) hq
  have hiter : ∀ n : ℕ, ∀ x, P x → ∀ t ∈ Icc 0 T,
      ‖u x t‖ * w x ≤ A * (∑ k ∈ Finset.range n, (K * t) ^ k / (k.factorial : ℝ)) +
        B * (K * t) ^ n / (n.factorial : ℝ) := fun n ↦ by
    induction n with
    | zero => intro x hx t ht; simpa using hbdd x hx t ht
    | succ n ih =>
      intro x hx t ht; by_cases hqx : Q x
      · have hftc : u x t = u x 0 + ∫ s in (0 : ℝ)..t, shiftConv m a (fun y ↦ u y s) x :=
          eq_add_of_sub_eq' (integral_eq_sub_of_hasDerivWithinAt_Icc le_rfl ht.1 ht.2
            (hderiv x hqx) (hcont_conv x hqx)).symm
        let Pn : ℝ → ℝ := fun s ↦ A * (∑ k ∈ Finset.range n, (K * s) ^ k / (k.factorial : ℝ)) +
          B * (K * s) ^ n / (n.factorial : ℝ)
        let G : ℝ → ℝ := fun s ↦ A * (∑ k ∈ Finset.range n, (K * s) ^ (k + 1) /
          ((k + 1).factorial : ℝ)) + B * ((K * s) ^ (n + 1) / ((n + 1).factorial : ℝ))
        have hlin : Continuous fun s : ℝ ↦ K * s := continuous_const.mul continuous_id
        have hg_cont : Continuous fun s ↦ K * Pn s := continuous_const.mul
          ((continuous_const.mul (continuous_finsetSum _ fun k _ ↦ (hlin.pow k).div_const _)).add
            ((continuous_const.mul (hlin.pow n)).div_const _))
        have hdpow : ∀ (k : ℕ) (s : ℝ),
            HasDerivAt (fun r ↦ (K * r) ^ (k + 1) / ((k + 1).factorial : ℝ))
              (K * ((K * s) ^ k / (k.factorial : ℝ))) s := fun k s ↦ by
          convert (((hasDerivAt_id' s).const_mul K).pow (k + 1)).div_const
            ((k + 1).factorial : ℝ) using 1
          rw [Nat.factorial_succ]; push_cast; field_simp
        have hg_int : ∫ s in (0 : ℝ)..t, K * Pn s = G t :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ by
            have h1 := ((HasDerivAt.sum fun k (_ : k ∈ Finset.range n) ↦
              hdpow k s).const_mul A).add ((hdpow n s).const_mul B)
            rw [show (fun y ↦ A * (∑ k ∈ Finset.range n, fun r ↦ (K * r) ^ (k + 1) /
              ((k + 1).factorial : ℝ)) y) + (fun y ↦ B * ((K * y) ^ (n + 1) /
              ((n + 1).factorial : ℝ))) = G from funext fun r ↦ by simp [G]] at h1
            refine h1.congr_deriv ?_; simp only [Pn, mul_add, Finset.mul_sum]
            exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring))
            (hg_cont.intervalIntegrable 0 t)).trans (by simp [G])
        have hle_int : (∫ s in (0 : ℝ)..t, ‖shiftConv m a (fun y ↦ u y s) x‖) * w x ≤ G t := by
          rw [← hg_int, ← intervalIntegral.integral_mul_const]
          refine intervalIntegral.integral_mono_on ht.1
            ((((hcont_conv x hqx).norm.mul continuousOn_const).mono
              (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
            (hg_cont.intervalIntegrable 0 t) fun s hs ↦ ?_
          calc ‖shiftConv m a (fun y ↦ u y s) x‖ * w x
              ≤ ∑ i ∈ Finset.Icc (-(m : ℤ)) m, ‖a i‖ * (‖u (x - i) s‖ * w x) := by
                rw [← Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _, ← Finset.sum_mul]
                exact mul_le_mul_of_nonneg_right (norm_shiftConv_le a _ x) (hw_nn x hx)
            _ ≤ ∑ i ∈ Finset.Icc (-(m : ℤ)) m, ‖a i‖ * (ρ i * Pn s) := Finset.sum_le_sum fun i hi ↦
                mul_le_mul_of_nonneg_left (((by
                  have := mul_le_mul_of_nonneg_left (hw_shift x hqx i hi)
                    (norm_nonneg (u (x - i) s))
                  linarith : ‖u (x - i) s‖ * w x ≤ ρ i * (‖u (x - i) s‖ * w (x - i)))).trans
                  (mul_le_mul_of_nonneg_left
                    (ih (x - i) (hshift x hqx i hi) s ⟨hs.1, hs.2.trans ht.2⟩) (hρ_nn i)))
                  (norm_nonneg _)
            _ = K * Pn s := by
                simp only [K, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        calc ‖u x t‖ * w x ≤ A + G t := by
              have h1 := mul_le_mul_of_nonneg_right (hftc ▸ norm_add_le _ _) (hw_nn x hx)
              rw [add_mul] at h1
              exact h1.trans ((add_le_add (hinit x hqx) (mul_le_mul_of_nonneg_right
                (intervalIntegral.norm_integral_le_integral_norm ht.1) (hw_nn x hx))).trans
                (add_le_add_right hle_int A))
          _ = _ := by
              simp only [G, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one,
                div_one]; ring
      · have ht0 := ht.1
        have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), (K * t) ^ k / (k.factorial : ℝ) := by
          rw [Finset.sum_range_succ']; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one,
            div_one, le_add_iff_nonneg_left]
          exact Finset.sum_nonneg fun _ _ ↦ by positivity
        have h2 : 0 ≤ B * (K * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by positivity
        nlinarith [hbdry x hx hqx t ht]
  intro x hx t ht
  have hsum : HasSum (fun k : ℕ ↦ (K * t) ^ k / (k.factorial : ℝ)) (Real.exp (K * t)) := by
    simpa [Real.exp_eq_exp_ℝ, smul_eq_mul, inv_mul_eq_div] using
      NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (K * t)
  exact ge_of_tendsto (by simpa only [mul_div_assoc, mul_zero, add_zero] using
    (hsum.tendsto_sum_nat.const_mul A).add (hsum.summable.tendsto_atTop_zero.const_mul B))
    (Eventually.of_forall fun n ↦ hiter n x hx t ht)

private lemma summable_norm_mul_of_finset_sum_bound {c u : ℕ → 𝕜} {M L : ℝ} (hc : ∀ k, ‖c k‖ ≤ M)
    (hbound : ∀ d : ℕ → 𝕜, (∀ k, ‖d k‖ ≤ M) → ∀ N : ℕ, ‖∑ k ∈ Finset.range N, d k * u k‖ ≤ L) :
    Summable (fun k ↦ ‖c k * u k‖) ∧ ∑' k, ‖c k * u k‖ ≤ L := by
  have hex : ∀ k, ∃ d : 𝕜, ‖d‖ ≤ ‖c k‖ ∧ d * u k = ((‖c k‖ * ‖u k‖ : ℝ) : 𝕜) := fun k ↦ by
    by_cases hz : u k = 0
    · exact ⟨0, by simp, by simp [hz]⟩
    · have hzn : 0 < ‖u k‖ := norm_pos_iff.mpr hz
      refine ⟨((‖c k‖ / ‖u k‖ : ℝ) : 𝕜) * star (u k), by
        rw [norm_mul, RCLike.norm_ofReal, norm_star, abs_of_nonneg (by positivity),
          div_mul_cancel₀ _ hzn.ne'], by
        rw [mul_assoc, show star (u k) * u k = ((‖u k‖ ^ 2 : ℝ) : 𝕜) by
            rw [RCLike.star_def, mul_comm, RCLike.mul_conj, ← map_pow],
          ← map_mul, div_mul_eq_mul_div, sq, mul_div_assoc, mul_div_cancel_left₀ _ hzn.ne']⟩
  choose d hd_norm hd_eq using hex
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖c k * u k‖ ≤ L := fun N ↦ by
    have hle := hbound d (fun k ↦ (hd_norm k).trans (hc k)) N
    rw [show ∑ k ∈ Finset.range N, d k * u k = ((∑ k ∈ Finset.range N, ‖c k * u k‖ : ℝ) : 𝕜) by
      simp only [hd_eq, norm_mul, map_sum], RCLike.norm_ofReal,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hle; exact hle
  exact ⟨summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hsum,
    Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) hsum⟩

private lemma norm_sum_mul_le_tsum {d v : ℕ → 𝕜} {M α : ℝ} (hM : 0 ≤ M) (hd : ∀ k, ‖d k‖ ≤ M)
    (hv : Summable (fun k ↦ ‖v k‖)) (hle : ∑' k, ‖v k‖ ≤ α) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, d k * v k‖ ≤ α * M := by
  have h1 : ‖∑ k ∈ Finset.range N, d k * v k‖ ≤ M * ∑ k ∈ Finset.range N, ‖v k‖ := by
    rw [Finset.mul_sum]; exact ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul])).trans
      (Finset.sum_le_sum fun k _ ↦ by gcongr; exact hd k)
  have h2 := (hv.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _).trans hle; nlinarith

/-- Shared superposition core on a domain `P` with interior `Q`. -/
private lemma superposition_core {m : ℕ} {T β γ M : ℝ}
    {a : ℤ → 𝕜} {u : ℕ → ℤ → ℝ → 𝕜} {c : ℕ → 𝕜} {P Q : ℤ → Prop}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hQ0 : ∃ x₀, Q x₀) (hPQ : ∀ x, Q x → P x)
    (hshift : ∀ x, Q x → ∀ i ∈ Finset.Icc (-(m : ℤ)) m, P (x - i))
    (hderiv : ∀ k : ℕ, ∀ x, Q x → ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (u k x) (shiftConv m a (fun y ↦ u k y t) x) (Icc 0 T) t)
    (hbdd : ∀ k : ℕ, ∃ B : ℝ, ∀ x, P x → ∀ t ∈ Icc 0 T, ‖u k x t‖ ≤ B)
    (hcont_bdry : ∀ k : ℕ, ∀ x, P x → ¬ Q x → ContinuousOn (u k x) (Icc 0 T))
    (hinit_summ : ∀ x, Q x → Summable (fun k ↦ ‖u k x 0‖))
    (hinit_le : ∀ x, Q x → ∑' k, ‖u k x 0‖ ≤ β)
    (hbdry_summ : ∀ x, P x → ¬ Q x → ∀ t ∈ Icc 0 T, Summable (fun k ↦ ‖u k x t‖))
    (hbdry_le : ∀ x, P x → ¬ Q x → ∀ t ∈ Icc 0 T, ∑' k, ‖u k x t‖ ≤ γ) (hc : ∀ k : ℕ, ‖c k‖ ≤ M)
    (hU_cont_bdry : ∀ x, P x → ¬ Q x → ContinuousOn (fun t ↦ ∑' k, c k * u k x t) (Icc 0 T)) :
    let C := ∑ i ∈ Finset.Icc (-(m : ℤ)) m, ‖a i‖
    let U : ℤ → ℝ → 𝕜 := fun x t ↦ ∑' k, c k * u k x t
    (∀ x, P x → ∀ t ∈ Icc 0 T, Summable (fun k ↦ c k * u k x t) ∧
      ‖U x t‖ ≤ (β + γ) * M * Real.exp (C * t)) ∧
    (∀ x, Q x → ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (U x) (shiftConv m a (fun y ↦ U y t) x) (Icc 0 T) t) := by
  classical
  intro C U; obtain ⟨x₀, hqx₀⟩ := hQ0
  have _hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hβ : 0 ≤ β := (tsum_nonneg fun _ ↦ norm_nonneg _).trans (hinit_le x₀ hqx₀)
  have hM : 0 ≤ M := (norm_nonneg (c 0)).trans (hc 0)
  have hcont_conv_u : ∀ k : ℕ, ∀ x, Q x →
      ContinuousOn (fun t ↦ shiftConv m a (fun y ↦ u k y t) x) (Icc 0 T) := fun k x hqx ↦
    continuousOn_shiftConv fun i hi ↦ by
      by_cases hq : Q (x - i)
      · exact fun t ht ↦ (hderiv k (x - i) hq t ht).continuousWithinAt
      · exact hcont_bdry k (x - i) (hshift x hqx i hi) hq
  choose Bk hBk using hbdd
  have hU_abs : ∀ x, P x → ∀ t ∈ Icc 0 T, Summable (fun k ↦ ‖c k * u k x t‖) ∧
      ∑' k, ‖c k * u k x t‖ ≤ (β + γ) * M * Real.exp (C * t) := fun x hx t ht ↦
    summable_norm_mul_of_finset_sum_bound hc fun d hd N ↦ by
      let v : ℤ → ℝ → 𝕜 := fun y r ↦ ∑ k ∈ Finset.range N, d k * u k y r
      simpa only [mul_one] using weighted_picard_bound (m := m) (T := T) (A := (β + γ) * M)
        (B := ∑ k ∈ Finset.range N, M * max (Bk k) 0) (a := a) (u := v) (P := P) (Q := Q)
        (w := fun _ ↦ 1) (ρ := fun _ ↦ 1) (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ by positivity) hshift (fun _ _ ↦ zero_le_one)
        (fun _ ↦ zero_le_one) (fun _ _ _ _ ↦ by simp)
        (fun y hqy r hr ↦ by
          have h1 := HasDerivWithinAt.sum fun k (_ : k ∈ Finset.range N) ↦
            (hderiv k y hqy r hr).const_mul (d k)
          rw [show ∑ k ∈ Finset.range N, d k * shiftConv m a (fun z ↦ u k z r) y =
            shiftConv m a (fun z ↦ v z r) y by
            simp only [shiftConv, v, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring] at h1
          simpa only [Finset.sum_fn] using h1)
        (fun y hy hqy ↦ continuousOn_finsetSum _ fun k _ ↦
          continuousOn_const.mul (hcont_bdry k y hy hqy))
        (fun y hqy ↦ by
          have := norm_sum_mul_le_tsum hM hd (hinit_summ y hqy) (hinit_le y hqy) N
          rw [mul_one]; linarith [mul_nonneg hγ hM])
        (fun y hy hqy r hr ↦ by
          have := norm_sum_mul_le_tsum hM hd (hbdry_summ y hy hqy r hr) (hbdry_le y hy hqy r hr) N
          rw [mul_one]; linarith [mul_nonneg hβ hM])
        (fun y hy r hr ↦ by
          rw [mul_one]; exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
            rw [norm_mul])).trans (Finset.sum_le_sum fun k _ ↦ mul_le_mul (hd k)
              ((hBk k y hy r hr).trans (le_max_left _ _)) (norm_nonneg _) hM)) x hx t ht
  have hpart1 : ∀ x, P x → ∀ t ∈ Icc 0 T, Summable (fun k ↦ c k * u k x t) ∧
      ‖U x t‖ ≤ (β + γ) * M * Real.exp (C * t) := fun x hx t ht ↦
    ⟨(hU_abs x hx t ht).1.of_norm,
      (norm_tsum_le_tsum_norm (hU_abs x hx t ht).1).trans (hU_abs x hx t ht).2⟩
  have hg_hasSum : ∀ x, Q x → ∀ s ∈ Icc 0 T,
      HasSum (fun k ↦ c k * shiftConv m a (fun y ↦ u k y s) x)
        (shiftConv m a (fun y ↦ U y s) x) := fun x hqx s hs ↦
    (hasSum_sum fun i (hi : i ∈ Finset.Icc (-(m : ℤ)) m) ↦
      ((hpart1 (x - i) (hshift x hqx i hi) s hs).1.hasSum).mul_left (a i)).congr_fun fun k ↦ by
      simp only [shiftConv, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let Bmax : ℝ := C * ((β + γ) * M * Real.exp (C * T))
  have hU_int_eq : ∀ x, Q x → ∀ t ∈ Icc 0 T,
      U x t = U x 0 + ∫ s in (0 : ℝ)..t, shiftConv m a (fun y ↦ U y s) x := fun x hqx t ht ↦ by
    let g : ℕ → ℝ → 𝕜 := fun k s ↦ c k * shiftConv m a (fun y ↦ u k y s) x
    have hlim_int : Tendsto (fun N ↦ ∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range N, g k s)
        atTop (𝓝 (∫ s in (0 : ℝ)..t, shiftConv m a (fun y ↦ U y s) x)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Bmax)
        (Eventually.of_forall fun N ↦ by
          rw [uIoc_of_le ht.1]
          exact ((continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul (hcont_conv_u k x hqx)
            ).mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
            measurableSet_Ioc)
        (Eventually.of_forall fun N ↦ ae_of_all _ fun s hs ↦ by
          rw [uIoc_of_le ht.1] at hs; have hs_m : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
          calc ‖∑ k ∈ Finset.range N, g k s‖
              ≤ ∑ i ∈ Finset.Icc (-(m : ℤ)) m,
                  ‖a i‖ * ∑ k ∈ Finset.range N, ‖c k * u k (x - i) s‖ := by
                rw [← Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm, Finset.sum_comm]
                exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
                  simp only [g, shiftConv, smul_eq_mul, Finset.mul_sum]
                  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
                    rw [show c k * (a i * u k (x - i) s) = a i * (c k * u k (x - i) s) by ring,
                      norm_mul]))
            _ ≤ Bmax := (Finset.sum_le_sum fun i hi ↦ by
                have h1 := (hU_abs (x - i) (hshift x hqx i hi) s hs_m).1.sum_le_tsum
                  (Finset.range N) fun _ _ ↦ norm_nonneg _
                gcongr; exact h1.trans ((hU_abs (x - i) (hshift x hqx i hi) s hs_m).2.trans
                  (by gcongr; exact hs_m.2))).trans_eq (Finset.sum_mul ..).symm)
        intervalIntegrable_const (ae_of_all _ fun s hs ↦ by
          rw [uIoc_of_le ht.1] at hs
          exact (hg_hasSum x hqx s ⟨hs.1.le, hs.2.trans ht.2⟩).tendsto_sum_nat)
    have hlim_diff : Tendsto (fun N ↦ ∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range N, g k s)
        atTop (𝓝 (U x t - U x 0)) := by
      simp_rw [show ∀ N : ℕ, ∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range N, g k s =
          ∑ k ∈ Finset.range N, (c k * u k x t - c k * u k x 0) from fun N ↦ by
        rw [intervalIntegral.integral_finsetSum (s := Finset.range N) (f := g) fun k _ ↦
          ((continuousOn_const.mul (hcont_conv_u k x hqx)).mono
            (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivWithinAt_Icc le_rfl
            ht.1 ht.2 (hderiv k x hqx) (hcont_conv_u k x hqx), mul_sub]]
      exact ((hpart1 x (hPQ x hqx) t ht).1.hasSum.sub
        (hpart1 x (hPQ x hqx) 0 ⟨le_rfl, hT⟩).1.hasSum).tendsto_sum_nat
    exact eq_add_of_sub_eq' (tendsto_nhds_unique hlim_int hlim_diff).symm
  have hU_cont : ∀ x, P x → ContinuousOn (U x) (Icc 0 T) := fun x hx ↦ by
    by_cases hqx : Q x
    · have hint_T : IntegrableOn (fun s ↦ shiftConv m a (fun y ↦ U y s) x) (uIcc 0 T) := by
        rw [uIcc_of_le hT]
        refine IntegrableOn.of_bound measure_Icc_lt_top (aestronglyMeasurable_of_tendsto_ae
          (μ := volume.restrict (Icc 0 T)) atTop
          (fun N ↦ (continuousOn_finsetSum _ fun k _ ↦
            continuousOn_const.mul (hcont_conv_u k x hqx)).aestronglyMeasurable measurableSet_Icc)
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
            (hg_hasSum x hqx s hs).tendsto_sum_nat)) Bmax ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact (norm_shiftConv_le a _ x).trans ((Finset.sum_le_sum fun i hi ↦ by
          gcongr; exact (hpart1 (x - i) (hshift x hqx i hi) s hs).2.trans
            (by gcongr; exact hs.2)).trans_eq (Finset.sum_mul ..).symm)
      have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint_T
      rw [uIcc_of_le hT] at hprim
      exact (continuousOn_const.add hprim).congr fun t ht ↦ hU_int_eq x hqx t ht
    · exact hU_cont_bdry x hx hqx
  exact ⟨hpart1, fun x hqx t ht ↦
    ((hasDerivWithinAt_intervalIntegral_Icc
      (continuousOn_shiftConv (a := a) fun i hi ↦ hU_cont (x - i) (hshift x hqx i hi))
      ht).const_add (U x 0)).congr (fun r hr ↦ hU_int_eq x hqx r hr) (hU_int_eq x hqx t ht)⟩

/-! ### Exponential and Polynomial Growth Uniqueness -/

/-- **Half-line exponential-growth uniqueness**: any solution on `{x : ℕ | m ≤ x} × [0, T]` with
zero initial/boundary data and `‖u x t‖ ≤ C exp(α x)` vanishes on `ℕ × [0, T]`. -/
theorem uniqueness_halfLine_exp {m : ℕ} {T : ℝ} {a : ℤ → 𝕜} {u : ℤ → ℝ → 𝕜}
    (hderiv : ∀ x : ℕ, m ≤ x → ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (u x) (shiftConv m a (fun y ↦ u y t) x) (Icc 0 T) t)
    (hinit : ∀ x : ℕ, m ≤ x → u x 0 = 0) (hbdry : ∀ x : ℕ, x < m → ∀ t ∈ Icc 0 T, u x t = 0)
    (hgrowth : ∃ C α : ℝ, 0 ≤ C ∧ 0 ≤ α ∧
      ∀ x : ℕ, ∀ t ∈ Icc 0 T, ‖u x t‖ ≤ C * Real.exp (α * x)) :
    ∀ x : ℕ, ∀ t ∈ Icc 0 T, u x t = 0 := by
  obtain ⟨C, α, hC, hα, hbound⟩ := hgrowth
  have hQ : ∀ x : ℤ, (m : ℤ) ≤ x → (x.toNat : ℤ) = x := fun x hx ↦
    Int.toNat_of_nonneg ((Nat.cast_nonneg m).trans hx)
  have hall := weighted_picard_bound (m := m) (T := T) (A := 0) (B := C) (a := a) (u := u)
    (P := fun x : ℤ ↦ 0 ≤ x) (Q := fun x : ℤ ↦ (m : ℤ) ≤ x)
    (w := fun x : ℤ ↦ Real.exp (-α * (x : ℝ))) (ρ := fun i : ℤ ↦ Real.exp (α * |(i : ℝ)|))
    le_rfl hC (fun _ hx i hi ↦ by simp only [Finset.mem_Icc] at hi; omega)
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
    (fun x _ i _ ↦ by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have : -(i : ℝ) ≤ |(i : ℝ)| := neg_le_abs _; push_cast; nlinarith)
    (fun x hx t ht ↦ by rw [← hQ x hx]; exact hderiv x.toNat (by omega) t ht)
    (fun x hx _ ↦ (continuousOn_const (c := (0 : 𝕜))).congr fun t ht ↦ by
      rw [← Int.toNat_of_nonneg hx]; exact hbdry x.toNat (by omega) t ht)
    (fun x hx ↦ by rw [← hQ x hx, hinit x.toNat (by omega)]; simp)
    (fun x hx _ t ht ↦ by rw [← Int.toNat_of_nonneg hx, hbdry x.toNat (by omega) t ht]; simp)
    (fun x hx t ht ↦ by
      have hkx : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx
      have hb := hbound x.toNat t ht
      rw [hkx, show (x.toNat : ℝ) = (x : ℝ) by exact_mod_cast hkx] at hb
      exact (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans_eq (by
        rw [mul_assoc, ← Real.exp_add]; simp))
  intro x t ht
  have hle := hall (x : ℤ) (Nat.cast_nonneg x) t ht; rw [zero_mul] at hle; push_cast at hle
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (u x t), Real.exp_pos (-α * (x : ℝ))])

/-- **Half-line polynomial-growth uniqueness**: any solution on `{x : ℕ | m ≤ x} × [0, T]` with
zero initial/boundary data and `‖u x t‖ ≤ C * x ^ M` vanishes on `ℕ × [0, T]`. -/
theorem uniqueness_halfLine_poly {m : ℕ} {T : ℝ} {a : ℤ → 𝕜} {u : ℤ → ℝ → 𝕜}
    (hderiv : ∀ x : ℕ, m ≤ x → ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (u x) (shiftConv m a (fun y ↦ u y t) x) (Icc 0 T) t)
    (hinit : ∀ x : ℕ, m ≤ x → u x 0 = 0) (hbdry : ∀ x : ℕ, x < m → ∀ t ∈ Icc 0 T, u x t = 0)
    (hpoly : ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧
      ∀ x : ℕ, m ≤ x → ∀ t ∈ Icc 0 T, ‖u x t‖ ≤ C * (x : ℝ) ^ M) :
    ∀ x : ℕ, ∀ t ∈ Icc 0 T, u x t = 0 := by
  obtain ⟨C, M, hC, hM, hbound⟩ := hpoly
  refine uniqueness_halfLine_exp hderiv hinit hbdry ⟨C * (⌈M⌉₊.factorial : ℝ), 1,
    by positivity, zero_le_one, fun x t ht ↦ ?_⟩
  by_cases hx : m ≤ x
  · have hpow : (x : ℝ) ^ M ≤ (⌈M⌉₊.factorial : ℝ) * Real.exp (x : ℝ) := by
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · simp only [Nat.cast_zero, Real.exp_zero, mul_one]
        rcases hM.eq_or_lt with rfl | hMpos
        · simp only [Real.rpow_zero]
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
        · rw [Real.zero_rpow hMpos.ne']; positivity
      · have hle1 : (x : ℝ) ^ M ≤ (x : ℝ) ^ ⌈M⌉₊ := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hxpos) (Nat.le_ceil M)
        exact hle1.trans (((div_le_iff₀ (by positivity)).mp
          (Real.pow_div_factorial_le_exp (x : ℝ) (Nat.cast_nonneg x) ⌈M⌉₊)).trans_eq (mul_comm _ _))
    exact ((hbound x hx t ht).trans (mul_le_mul_of_nonneg_left hpow hC)).trans_eq
      (by rw [one_mul]; ring)
  · rw [hbdry x (by omega) t ht, norm_zero]; positivity

/-- **Whole-line exponential-growth uniqueness**: any solution on `ℤ × [0, T]` with zero initial
data and `‖u x t‖ ≤ C exp(α |x|)` vanishes identically on `ℤ × [0, T]`. -/
theorem uniqueness_wholeLine_exp {m : ℕ} {T : ℝ} {a : ℤ → 𝕜} {u : ℤ → ℝ → 𝕜}
    (hderiv : ∀ x : ℤ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (u x) (shiftConv m a (fun y ↦ u y t) x) (Icc 0 T) t)
    (hinit : ∀ x : ℤ, u x 0 = 0)
    (hgrowth : ∃ C α : ℝ, 0 ≤ C ∧ 0 ≤ α ∧
      ∀ x : ℤ, ∀ t ∈ Icc 0 T, ‖u x t‖ ≤ C * Real.exp (α * |(x : ℝ)|)) :
    ∀ x : ℤ, ∀ t ∈ Icc 0 T, u x t = 0 := by
  obtain ⟨C, α, hC, hα, hbound⟩ := hgrowth
  have hall := weighted_picard_bound (m := m) (T := T) (A := 0) (B := C) (a := a) (u := u)
    (P := fun _ : ℤ ↦ True) (Q := fun _ : ℤ ↦ True)
    (w := fun x : ℤ ↦ Real.exp (-α * |(x : ℝ)|)) (ρ := fun i : ℤ ↦ Real.exp (α * |(i : ℝ)|))
    le_rfl hC (fun _ _ _ _ ↦ trivial)
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
    (fun x _ i _ ↦ by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have : |((x - i : ℤ) : ℝ)| ≤ |(x : ℝ)| + |(i : ℝ)| := by push_cast; exact abs_sub _ _
      nlinarith)
    (fun x _ ↦ hderiv x) (fun _ _ h ↦ (h trivial).elim)
    (fun x _ ↦ by simp [hinit x]) (fun _ _ h ↦ (h trivial).elim)
    (fun x _ t ht ↦ (mul_le_mul_of_nonneg_right (hbound x t ht) (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; simp))
  intro x t ht; have hle := hall x trivial t ht; rw [zero_mul] at hle
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (u x t), Real.exp_pos (-α * |(x : ℝ)|)])

/-- **Whole-line bounded uniqueness**: any bounded solution on `ℤ × [0, T]` with zero initial data
vanishes identically. -/
theorem uniqueness_wholeLine_bounded {m : ℕ} {T : ℝ} {a : ℤ → 𝕜} {u : ℤ → ℝ → 𝕜}
    (hderiv : ∀ x : ℤ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (u x) (shiftConv m a (fun y ↦ u y t) x) (Icc 0 T) t)
    (hinit : ∀ x : ℤ, u x 0 = 0) (hbdd : ∃ B : ℝ, ∀ x : ℤ, ∀ t ∈ Icc 0 T, ‖u x t‖ ≤ B) :
    ∀ x : ℤ, ∀ t ∈ Icc 0 T, u x t = 0 := by
  obtain ⟨B, hB⟩ := hbdd
  exact uniqueness_wholeLine_exp hderiv hinit ⟨max B 0, 0, le_max_right _ _, le_rfl,
    fun x t ht ↦ by simpa using (hB x t ht).trans (le_max_left B 0)⟩

/-! ### Symmetry Preservation -/

private lemma symmetry_sign_wholeLine {m : ℕ} {T : ℝ} {ε : 𝕜} {a : ℤ → 𝕜} {u f : ℤ → ℝ → 𝕜}
    (ha : ∀ i ∈ Finset.Icc (-(m : ℤ)) m, a (-i) = a i)
    (hderiv : ∀ x : ℤ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (u x) (shiftConv m a (fun y ↦ u y t) x + f x t) (Icc 0 T) t)
    (hf : ∀ x : ℤ, ∀ t ∈ Icc 0 T, f (-x) t = ε * f x t) (hinit : ∀ x : ℤ, u (-x) 0 = ε * u x 0)
    (hbdd : ∃ B : ℝ, ∀ x : ℤ, ∀ t ∈ Icc 0 T, ‖u x t‖ ≤ B) :
    ∀ x : ℤ, ∀ t ∈ Icc 0 T, u (-x) t = ε * u x t := by
  obtain ⟨B, hB⟩ := hbdd
  have hz : ∀ x : ℤ, ∀ t ∈ Icc 0 T, (fun x t ↦ u (-x) t - ε * u x t) x t = 0 := by
    refine uniqueness_wholeLine_bounded (a := a) (m := m) (fun x t ht ↦ ?_)
      (fun x ↦ by simp [hinit x]) ⟨(1 + ‖ε‖) * B, fun x t ht ↦ by
        have := mul_le_mul_of_nonneg_left (hB x t ht) (norm_nonneg ε)
        rw [← norm_mul] at this
        linarith [norm_sub_le (u (-x) t) (ε * u x t), hB (-x) t ht]⟩
    rw [show shiftConv m a (fun y ↦ u (-y) t - ε * u y t) x =
        shiftConv m a (fun y ↦ u y t) (-x) + f (-x) t -
          ε * (shiftConv m a (fun y ↦ u y t) x + f x t) by
      rw [hf x t ht, ← shiftConv_reflect_of_even ha (fun y ↦ u y t) x,
        show shiftConv m a (fun y ↦ u (-y) t) x + ε * f x t -
          ε * (shiftConv m a (fun y ↦ u y t) x + f x t) =
          shiftConv m a (fun y ↦ u (-y) t) x - ε • shiftConv m a (fun y ↦ u y t) x by
            rw [smul_eq_mul]; ring, ← shiftConv_smul, ← shiftConv_sub]; rfl]
    exact (hderiv (-x) t ht).sub ((hderiv x t ht).const_mul ε)
  exact fun x t ht ↦ sub_eq_zero.mp (hz x t ht)

/-- **Antisymmetry preservation**: an even kernel, odd forcing, and odd
initial data preserve oddness for any bounded solution on `ℤ × [0, T]`. -/
theorem symmetry_odd_wholeLine {m : ℕ} {T : ℝ} {a : ℤ → 𝕜} {u f : ℤ → ℝ → 𝕜}
    (ha : ∀ i ∈ Finset.Icc (-(m : ℤ)) m, a (-i) = a i)
    (hderiv : ∀ x : ℤ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (u x) (shiftConv m a (fun y ↦ u y t) x + f x t) (Icc 0 T) t)
    (hf : ∀ x : ℤ, ∀ t ∈ Icc 0 T, f (-x) t = -f x t) (hinit : ∀ x : ℤ, u (-x) 0 = -u x 0)
    (hbdd : ∃ B : ℝ, ∀ x : ℤ, ∀ t ∈ Icc 0 T, ‖u x t‖ ≤ B) :
    ∀ x : ℤ, ∀ t ∈ Icc 0 T, u (-x) t = -u x t := by
  simpa using symmetry_sign_wholeLine (ε := (-1 : 𝕜)) ha hderiv
    (fun x t ht ↦ by simpa using hf x t ht) (fun x ↦ by simpa using hinit x) hbdd

/-- Under the hypotheses of `symmetry_odd_wholeLine`, the solution vanishes at `x = 0`. -/
theorem symmetry_odd_wholeLine_zero {m : ℕ} {T : ℝ} {a : ℤ → 𝕜} {u f : ℤ → ℝ → 𝕜}
    (ha : ∀ i ∈ Finset.Icc (-(m : ℤ)) m, a (-i) = a i)
    (hderiv : ∀ x : ℤ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (u x) (shiftConv m a (fun y ↦ u y t) x + f x t) (Icc 0 T) t)
    (hf : ∀ x : ℤ, ∀ t ∈ Icc 0 T, f (-x) t = -f x t) (hinit : ∀ x : ℤ, u (-x) 0 = -u x 0)
    (hbdd : ∃ B : ℝ, ∀ x : ℤ, ∀ t ∈ Icc 0 T, ‖u x t‖ ≤ B) :
    ∀ t ∈ Icc 0 T, u 0 t = 0 := fun t ht ↦ by
  have h := symmetry_odd_wholeLine ha hderiv hf hinit hbdd 0 t ht; rw [neg_zero] at h
  have h2 : (2 : 𝕜) * u 0 t = 0 := by rw [two_mul]; nth_rw 2 [h]; exact add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Even-symmetry preservation**: an even kernel, even forcing, and even
initial data preserve evenness for any bounded solution on `ℤ × [0, T]`. -/
theorem symmetry_even_wholeLine {m : ℕ} {T : ℝ} {a : ℤ → 𝕜} {u f : ℤ → ℝ → 𝕜}
    (ha : ∀ i ∈ Finset.Icc (-(m : ℤ)) m, a (-i) = a i)
    (hderiv : ∀ x : ℤ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (u x) (shiftConv m a (fun y ↦ u y t) x + f x t) (Icc 0 T) t)
    (hf : ∀ x : ℤ, ∀ t ∈ Icc 0 T, f (-x) t = f x t) (hinit : ∀ x : ℤ, u (-x) 0 = u x 0)
    (hbdd : ∃ B : ℝ, ∀ x : ℤ, ∀ t ∈ Icc 0 T, ‖u x t‖ ≤ B) :
    ∀ x : ℤ, ∀ t ∈ Icc 0 T, u (-x) t = u x t := by
  simpa using symmetry_sign_wholeLine (ε := (1 : 𝕜)) ha hderiv
    (fun x t ht ↦ by simpa using hf x t ht) (fun x ↦ by simpa using hinit x) hbdd

/-! ### Superposition Principles -/

/-- **Half-line superposition principle**: bounded solutions `u k` on `{x : ℕ | m ≤ x} × [0, T]`
with `ℓ¹`-bounded initial (`≤ β`) and boundary (`≤ γ`) data and bounded `c` (`‖c k‖ ≤ M`) with
continuous boundary sums yield a solution `U x t = ∑' k, c k * u k x t` with
`‖U x t‖ ≤ (β + γ) * M * exp ((∑ i, ‖a i‖) * t)`. -/
theorem superposition_halfLine {m : ℕ} {T β γ M : ℝ} {a : ℤ → 𝕜} {u : ℕ → ℤ → ℝ → 𝕜} {c : ℕ → 𝕜}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ)
    (hderiv : ∀ k : ℕ, ∀ x : ℕ, m ≤ x → ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (u k x) (shiftConv m a (fun y ↦ u k y t) x) (Icc 0 T) t)
    (hbdd : ∀ k : ℕ, ∃ B : ℝ, ∀ x : ℕ, ∀ t ∈ Icc 0 T, ‖u k x t‖ ≤ B)
    (hcont_bdry : ∀ k : ℕ, ∀ x : ℕ, x < m → ContinuousOn (u k x) (Icc 0 T))
    (hinit_summ : ∀ x : ℕ, m ≤ x → Summable (fun k ↦ ‖u k x 0‖))
    (hinit_le : ∀ x : ℕ, m ≤ x → ∑' k, ‖u k x 0‖ ≤ β)
    (hbdry_summ : ∀ x : ℕ, x < m → ∀ t ∈ Icc 0 T, Summable (fun k ↦ ‖u k x t‖))
    (hbdry_le : ∀ x : ℕ, x < m → ∀ t ∈ Icc 0 T, ∑' k, ‖u k x t‖ ≤ γ) (hc : ∀ k : ℕ, ‖c k‖ ≤ M)
    (hU_cont_bdry : ∀ x : ℕ, x < m → ContinuousOn (fun t ↦ ∑' k, c k * u k x t) (Icc 0 T)) :
    let C := ∑ i ∈ Finset.Icc (-(m : ℤ)) m, ‖a i‖
    let U : ℤ → ℝ → 𝕜 := fun x t ↦ ∑' k, c k * u k x t
    (∀ x : ℕ, ∀ t ∈ Icc 0 T, Summable (fun k ↦ c k * u k x t) ∧
      ‖U x t‖ ≤ (β + γ) * M * Real.exp (C * t)) ∧
    (∀ x : ℕ, m ≤ x → ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (U x) (shiftConv m a (fun y ↦ U y t) x) (Icc 0 T) t) := by
  have hQ : ∀ x : ℤ, (m : ℤ) ≤ x → (x.toNat : ℤ) = x := fun x hx ↦
    Int.toNat_of_nonneg ((Nat.cast_nonneg m).trans hx)
  have hcore := superposition_core (m := m) (P := fun x : ℤ ↦ 0 ≤ x) (Q := fun x : ℤ ↦ (m : ℤ) ≤ x)
    (a := a) (u := u) (c := c) hT hγ ⟨(m : ℤ), le_rfl⟩ (fun _ h ↦ (Nat.cast_nonneg m).trans h)
    (fun _ hx i hi ↦ by simp only [Finset.mem_Icc] at hi; omega)
    (fun k x hx t ht ↦ by rw [← hQ x hx]; exact hderiv k x.toNat (by omega) t ht)
    (fun k ↦ let ⟨B, hB⟩ := hbdd k; ⟨B, fun x hx t ht ↦ by
      rw [← Int.toNat_of_nonneg hx]; exact hB x.toNat t ht⟩)
    (fun k x hx _ ↦ by rw [← Int.toNat_of_nonneg hx]; exact hcont_bdry k x.toNat (by omega))
    (fun x hx ↦ by rw [← hQ x hx]; exact hinit_summ x.toNat (by omega))
    (fun x hx ↦ by rw [← hQ x hx]; exact hinit_le x.toNat (by omega))
    (fun x hx _ t ht ↦ by rw [← Int.toNat_of_nonneg hx]; exact hbdry_summ x.toNat (by omega) t ht)
    (fun x hx _ t ht ↦ by rw [← Int.toNat_of_nonneg hx]; exact hbdry_le x.toNat (by omega) t ht)
    hc (fun x hx _ ↦ by rw [← Int.toNat_of_nonneg hx]; exact hU_cont_bdry x.toNat (by omega))
  exact ⟨fun x t ht ↦ hcore.1 x (Nat.cast_nonneg x) t ht,
    fun x hx t ht ↦ hcore.2 x (by exact_mod_cast hx) t ht⟩

/-- **Whole-line superposition principle**: bounded solutions `u k` on `ℤ × [0, T]` with
`ℓ¹`-bounded initial data (`≤ β`) and bounded `c` (`‖c k‖ ≤ M`) yield a solution
`U x t = ∑' k, c k * u k x t` with `‖U x t‖ ≤ β * M * exp ((∑ i, ‖a i‖) * t)`. -/
theorem superposition_wholeLine {m : ℕ} {T β M : ℝ} {a : ℤ → 𝕜} {u : ℕ → ℤ → ℝ → 𝕜} {c : ℕ → 𝕜}
    (hT : 0 ≤ T)
    (hderiv : ∀ k : ℕ, ∀ x : ℤ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (u k x) (shiftConv m a (fun y ↦ u k y t) x) (Icc 0 T) t)
    (hbdd : ∀ k : ℕ, ∃ B : ℝ, ∀ x : ℤ, ∀ t ∈ Icc 0 T, ‖u k x t‖ ≤ B)
    (hinit_summ : ∀ x : ℤ, Summable (fun k ↦ ‖u k x 0‖))
    (hinit_le : ∀ x : ℤ, ∑' k, ‖u k x 0‖ ≤ β) (hc : ∀ k : ℕ, ‖c k‖ ≤ M) :
    let C := ∑ i ∈ Finset.Icc (-(m : ℤ)) m, ‖a i‖
    let U : ℤ → ℝ → 𝕜 := fun x t ↦ ∑' k, c k * u k x t
    (∀ x : ℤ, ∀ t ∈ Icc 0 T, Summable (fun k ↦ c k * u k x t) ∧
      ‖U x t‖ ≤ β * M * Real.exp (C * t)) ∧
    (∀ x : ℤ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (U x) (shiftConv m a (fun y ↦ U y t) x) (Icc 0 T) t) := by
  have hcore := superposition_core (m := m) (P := fun _ : ℤ ↦ True) (Q := fun _ : ℤ ↦ True)
    (γ := 0) (a := a) (u := u) (c := c) hT le_rfl ⟨0, trivial⟩ (fun _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) (fun k x _ ↦ hderiv k x)
    (fun k ↦ let ⟨B, hB⟩ := hbdd k; ⟨B, fun x _ ↦ hB x⟩) (fun _ _ _ h ↦ (h trivial).elim)
    (fun x _ ↦ hinit_summ x) (fun x _ ↦ hinit_le x) (fun _ _ h ↦ (h trivial).elim)
    (fun _ _ h ↦ (h trivial).elim) hc (fun _ _ h ↦ (h trivial).elim)
  simpa only [add_zero] using
    (And.intro (fun x t ht ↦ hcore.1 x trivial t ht) (fun x t ht ↦ hcore.2 x trivial t ht))

/-! ### Duhamel's Formula -/

/-- **Uniform-in-time `ℓ¹` bound for fundamental solutions**: if `G` solves
`∂_t G = shiftConv m a G` with `G x 0 = δ_{x, 0}` and `∑' x, ‖G x r‖ ≤ exp (C * r)`, then
`B j = sSup ((‖G j ·‖) '' Icc 0 T)` is summable over `ℤ` with `∑' j, B j ≤ exp (C * T)`. -/
theorem fundamentalSolution_uniform_l1_bound {m : ℕ} {T : ℝ} {a : ℤ → 𝕜} {G : ℤ → ℝ → 𝕜}
    (hT : 0 ≤ T)
    (hG_deriv : ∀ x : ℤ, ∀ r ∈ Icc 0 T,
      HasDerivWithinAt (G x) (shiftConv m a (fun y ↦ G y r) x) (Icc 0 T) r)
    (hG_init : ∀ x : ℤ, G x 0 = if x = 0 then 1 else 0)
    (hG_summ : ∀ r ∈ Icc 0 T, Summable (fun x : ℤ ↦ ‖G x r‖))
    (hG_l1 : ∀ r ∈ Icc 0 T,
      ∑' x : ℤ, ‖G x r‖ ≤ Real.exp ((∑ i ∈ Finset.Icc (-(m : ℤ)) m, ‖a i‖) * r)) :
    let C := ∑ i ∈ Finset.Icc (-(m : ℤ)) m, ‖a i‖
    let B : ℤ → ℝ := fun j ↦ sSup ((fun r ↦ ‖G j r‖) '' Icc 0 T)
    Summable B ∧ (∀ j : ℤ, ∀ r ∈ Icc 0 T, ‖G j r‖ ≤ B j) ∧ ∑' j : ℤ, B j ≤ Real.exp (C * T) := by
  intro C B
  have hG_cont : ∀ j : ℤ, ContinuousOn (G j) (Icc 0 T) := fun j r hr ↦
    (hG_deriv j r hr).continuousWithinAt
  have hG_conv : ∀ j : ℤ, ContinuousOn (fun r ↦ shiftConv m a (fun y ↦ G y r) j) (Icc 0 T) :=
    fun j ↦ continuousOn_shiftConv fun i _ ↦ hG_cont (j - i)
  have hle_B : ∀ j : ℤ, ∀ r ∈ Icc 0 T, ‖G j r‖ ≤ B j := fun j r hr ↦
    le_csSup (isCompact_Icc.image_of_continuousOn (hG_cont j).norm).bddAbove ⟨r, hr, rfl⟩
  have hB_nn : ∀ j : ℤ, 0 ≤ B j := fun j ↦ (norm_nonneg (G j 0)).trans (hle_B j 0 ⟨le_rfl, hT⟩)
  have hcsum : ∀ j : ℤ, ContinuousOn
      (fun s ↦ ∑ i ∈ Finset.Icc (-(m : ℤ)) m, ‖a i‖ * ‖G (j - i) s‖) (Icc 0 T) := fun j ↦
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul (hG_cont (j - i)).norm
  have hB_int : ∀ j : ℤ, B j ≤ (if j = 0 then (1 : ℝ) else 0) +
      ∫ s in (0 : ℝ)..T, ∑ i ∈ Finset.Icc (-(m : ℤ)) m, ‖a i‖ * ‖G (j - i) s‖ := fun j ↦
    csSup_le (Nonempty.image _ ⟨0, le_rfl, hT⟩) <| by
      rintro _ ⟨r, hr, rfl⟩
      have hftc : G j r = G j 0 + ∫ s in (0 : ℝ)..r, shiftConv m a (fun y ↦ G y s) j :=
        eq_add_of_sub_eq' (integral_eq_sub_of_hasDerivWithinAt_Icc le_rfl hr.1 hr.2
          (hG_deriv j) (hG_conv j)).symm
      have hinit : ‖G j 0‖ = if j = 0 then 1 else 0 := by rw [hG_init j]; split_ifs <;> simp
      refine ((hftc ▸ norm_add_le _ _).trans (add_le_add hinit.le
        ((intervalIntegral.norm_integral_le_integral_norm hr.1).trans
          (intervalIntegral.integral_mono_on hr.1
            (((hG_conv j).norm.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
            (((hcsum j).mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
            fun _ _ ↦ norm_shiftConv_le a _ j)))).trans ?_
      gcongr; exact intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
        ((hcsum j).intervalIntegrable_of_Icc hT)
  have hfin_sum : ∀ S : Finset ℤ, ∑ j ∈ S, B j ≤ Real.exp (C * T) := fun S ↦ by
    have hsum1 : ∑ j ∈ S, (if j = 0 then (1 : ℝ) else 0) ≤ 1 := by
      by_cases h0 : (0 : ℤ) ∈ S <;> simp [h0]
    have hcont_exp : Continuous fun s : ℝ ↦ C * Real.exp (C * s) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    calc ∑ j ∈ S, B j
        ≤ (∑ j ∈ S, if j = 0 then (1 : ℝ) else 0) +
            ∫ s in (0 : ℝ)..T, ∑ j ∈ S, ∑ i ∈ Finset.Icc (-(m : ℤ)) m, ‖a i‖ * ‖G (j - i) s‖ := by
          rw [intervalIntegral.integral_finsetSum fun j _ ↦
            (hcsum j).intervalIntegrable_of_Icc hT, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ ↦ hB_int j
      _ ≤ 1 + ∫ s in (0 : ℝ)..T, C * Real.exp (C * s) := by
          gcongr; refine intervalIntegral.integral_mono_on hT
            ((continuousOn_finsetSum S fun j _ ↦ hcsum j).intervalIntegrable_of_Icc hT)
            (hcont_exp.intervalIntegrable 0 T) fun s hs ↦ ?_
          rw [Finset.sum_comm]
          exact ((Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm).trans_le
            (Finset.sum_le_sum fun i _ ↦ by
              have hle1 : ∑ j ∈ S, ‖G (j - i) s‖ ≤ ∑' k : ℤ, ‖G k s‖ := by
                rw [← Finset.sum_image (f := fun k ↦ ‖G k s‖) fun _ _ _ _ h ↦ sub_left_injective h]
                exact (hG_summ s hs).sum_le_tsum _ fun _ _ ↦ norm_nonneg _
              gcongr; exact hle1.trans (hG_l1 s hs))).trans_eq (Finset.sum_mul ..).symm
      _ = Real.exp (C * T) := by
          have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦ Real.exp (C * r))
            (fun s _ ↦ by simpa [mul_comm] using ((hasDerivAt_id' s).const_mul C).exp)
            (hcont_exp.intervalIntegrable 0 T)
          simp only [mul_zero, Real.exp_zero] at this; linarith
  exact ⟨summable_of_sum_le hB_nn hfin_sum, hle_B, Real.tsum_le_of_sum_le hB_nn hfin_sum⟩

/-- Fubini swap on the triangle `{ (s, r) | 0 ≤ s ≤ r ≤ t }` for a bounded continuous function. -/
private lemma triangular_fubini {H : ℝ × ℝ → 𝕜} {T M t : ℝ} (hM : 0 ≤ M)
    (hH_cont : ContinuousOn H { p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T })
    (hH_bdd : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ p.2 → p.2 ≤ T → ‖H p‖ ≤ M) (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..t, (∫ r in s..t, H (s, r)) = ∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, H (s, r)) ∧
    IntervalIntegrable (fun s ↦ ∫ r in s..t, H (s, r)) volume 0 t ∧
    IntervalIntegrable (fun r ↦ ∫ s in (0 : ℝ)..r, H (s, r)) volume 0 t := by
  let μt : Measure ℝ := volume.restrict (Ioc 0 t)
  let tri : Set (ℝ × ℝ) := { p | p.1 ≤ p.2 }
  let K : ℝ × ℝ → 𝕜 := tri.indicator H
  have htri : MeasurableSet tri := (isClosed_le continuous_fst continuous_snd).measurableSet
  have hK_int : Integrable K (μt.prod μt) := by
    have : IsFiniteMeasure μt :=
      ⟨by simp only [μt, Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound (by
      rw [aestronglyMeasurable_indicator_iff htri, Measure.prod_restrict,
        Measure.restrict_restrict htri]
      exact (hH_cont.mono fun ⟨s, r⟩ ⟨hsr, hs, hr⟩ ↦
        ⟨hs.1.le, hsr, hr.2.trans ht.2⟩).aestronglyMeasurable
        (htri.inter (measurableSet_Ioc.prod measurableSet_Ioc))) M ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    by_cases hle : p.1 ≤ p.2
    · rw [show K p = H p from Set.indicator_of_mem hle H]
      exact hH_bdd p hp.1.1.le hle (hp.2.2.trans ht.2)
    · rw [show K p = 0 from Set.indicator_of_notMem hle H, norm_zero]; exact hM
  have hK_left : ∀ s ∈ Ioc 0 t, ∫ r, K (s, r) ∂μt = ∫ r in s..t, H (s, r) := fun s hs ↦ by
    rw [intervalIntegral.integral_of_le hs.2]
    calc ∫ r in Ioc 0 t, K (s, r) = ∫ r in Ioc 0 t, (Ici s).indicator (fun r ↦ H (s, r)) r :=
          setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
            by_cases h : s ≤ r <;> simp [K, tri, h]
      _ = ∫ r in Icc s t, H (s, r) := by
          rw [setIntegral_indicator measurableSet_Ici, show Ioc 0 t ∩ Ici s = Icc s t by
            ext r; exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hs.1.trans_le h.1, h.2⟩, h.1⟩⟩]
      _ = ∫ r in Ioc s t, H (s, r) := integral_Icc_eq_integral_Ioc
  have hK_right : ∀ r ∈ Ioc 0 t, ∫ s, K (s, r) ∂μt = ∫ s in (0 : ℝ)..r, H (s, r) := fun r hr ↦ by
    rw [intervalIntegral.integral_of_le hr.1.le]
    calc ∫ s in Ioc 0 t, K (s, r) = ∫ s in Ioc 0 t, (Iic r).indicator (fun s ↦ H (s, r)) s :=
          setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
            by_cases h : s ≤ r <;> simp [K, tri, h]
      _ = ∫ s in Ioc 0 r, H (s, r) := by
          rw [setIntegral_indicator measurableSet_Iic, show Ioc 0 t ∩ Iic r = Ioc 0 r by
            ext s; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hr.2⟩, h.2⟩⟩]
  exact ⟨(by rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      ← setIntegral_congr_fun measurableSet_Ioc hK_left,
      ← setIntegral_congr_fun measurableSet_Ioc hK_right]; exact integral_integral_swap hK_int),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (hK_int.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioc).mono hK_left)),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (hK_int.integral_prod_right.congr ((ae_restrict_mem measurableSet_Ioc).mono hK_right))⟩

/-- Pointwise integral identity for the Duhamel integrand `H x (s, t)`. -/
private lemma duhamel_integrand_decomp {m : ℕ} {T M : ℝ} {a : ℤ → 𝕜} {G f : ℤ → ℝ → 𝕜} {B : ℤ → ℝ}
    (hM : 0 ≤ M)
    (hG_deriv : ∀ x : ℤ, ∀ r ∈ Icc 0 T,
      HasDerivWithinAt (G x) (shiftConv m a (fun y ↦ G y r) x) (Icc 0 T) r)
    (hG_init : ∀ x : ℤ, G x 0 = if x = 0 then 1 else 0) (hB_summ : Summable B)
    (hle_B : ∀ j : ℤ, ∀ r ∈ Icc 0 T, ‖G j r‖ ≤ B j)
    (hf_bdd : ∀ x : ℤ, ∀ s ∈ Icc 0 T, ‖f x s‖ ≤ M)
    {x : ℤ} {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 t) :
    ∑' k : ℤ, f k s * G (x - k) (t - s) = f x s +
      ∑ i ∈ Finset.Icc (-(m : ℤ)) m,
        a i * ∫ r in s..t, ∑' k : ℤ, f k s * G (x - i - k) (r - s) := by
  have hG_cont : ∀ j : ℤ, ContinuousOn (G j) (Icc 0 T) := fun j r hr ↦
    (hG_deriv j r hr).continuousWithinAt
  have hG_sub : ∀ j : ℤ, ContinuousOn (fun r ↦ G j (r - s)) (Icc s t) := fun j ↦
    (hG_cont j).comp (s := Icc s t) (continuous_id.sub continuous_const).continuousOn
      fun r hr ↦ ⟨sub_nonneg.mpr hr.1, by linarith [hs.1, hr.2, ht.2]⟩
  have hG_step : ∀ k : ℤ, f k s * G (x - k) (t - s) = (if k = x then f x s else 0) +
      ∑ i ∈ Finset.Icc (-(m : ℤ)) m, a i * ∫ r in s..t, f k s * G (x - i - k) (r - s) := fun k ↦ by
    have hftc : G (x - k) (t - s) = G (x - k) 0 +
        ∫ r in s..t, shiftConv m a (fun y ↦ G y (r - s)) (x - k) := by
      have h1 := eq_add_of_sub_eq' (integral_eq_sub_of_hasDerivWithinAt_Icc le_rfl
        (sub_nonneg.mpr hs.2) (by linarith [hs.1, ht.2]) (hG_deriv (x - k))
        (continuousOn_shiftConv fun i _ ↦ hG_cont (x - k - i))).symm
      have h2 := (intervalIntegral.integral_comp_sub_right
        (fun u ↦ shiftConv m a (fun y ↦ G y u) (x - k)) s (a := s) (b := t)).symm
      rw [sub_self] at h2; rw [h1, h2]
    rw [hftc, hG_init (x - k), mul_add,
      show f k s * (if x - k = 0 then (1 : 𝕜) else 0) = if k = x then f x s else 0 by
        by_cases hkx : k = x <;> simp [hkx, sub_ne_zero, Ne.symm]]
    congr 1; simp only [shiftConv, smul_eq_mul]
    rw [intervalIntegral.integral_finsetSum (f := fun i r ↦ a i * G (x - k - i) (r - s))
      (fun i _ ↦ (continuousOn_const.mul (hG_sub (x - k - i))).intervalIntegrable_of_Icc hs.2),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        show x - k - i = x - i - k by ring]; ring
  have hterm_summ : ∀ i ∈ Finset.Icc (-(m : ℤ)) m,
      HasSum (fun k : ℤ ↦ a i * ∫ r in s..t, f k s * G (x - i - k) (r - s))
        (a i * ∫ r in s..t, ∑' k : ℤ, f k s * G (x - i - k) (r - s)) := fun i _ ↦ by
    refine HasSum.mul_left (a i) ?_
    have hF_int : ∀ k : ℤ, Integrable (fun r ↦ f k s * G (x - i - k) (r - s))
        (volume.restrict (Ioc s t)) := fun k ↦
      ((continuousOn_const.mul (hG_sub (x - i - k))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    simpa only [intervalIntegral.integral_of_le hs.2] using
      hasSum_integral_of_summable_integral_norm hF_int
        (((((Equiv.subLeft (x - i)).summable_iff.mpr hB_summ).mul_left M).mul_left
          (t - s)).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ by
            simp only [Function.comp_apply, Equiv.subLeft_apply]
            rw [← show ∫ _ in Ioc s t, M * B (x - i - k) = (t - s) * (M * B (x - i - k)) by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2)]]
            refine setIntegral_mono_on (hF_int k).norm (integrableOn_const (by simp))
              measurableSet_Ioc fun r hr ↦ ?_
            rw [norm_mul]; exact mul_le_mul (hf_bdd k s ⟨hs.1, hs.2.trans ht.2⟩)
              (hle_B (x - i - k) (r - s) ⟨sub_nonneg.mpr hr.1.le, by linarith [hs.1, hr.2, ht.2]⟩)
              (norm_nonneg _) hM)
  exact (((hasSum_ite_eq x (f x s)).add (hasSum_sum hterm_summ)).congr_fun hG_step).tsum_eq

/-- **Duhamel's formula on `ℤ`**: given a fundamental solution `G` with
`∑' x, ‖G x r‖ ≤ exp (C * r)` and continuous bounded forcing `f` (`‖f x s‖ ≤ M`),
`v x t = ∫ s in 0..t, ∑' k, f k s * G (x - k) (t - s)` solves `∂_t v = shiftConv m a v + f`
with `v x 0 = 0` and `‖v x t‖ ≤ M * T * exp (C * T)`. -/
theorem duhamel_wholeLine {m : ℕ} {T M : ℝ} {a : ℤ → 𝕜} {G f : ℤ → ℝ → 𝕜}
    (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hG_deriv : ∀ x : ℤ, ∀ r ∈ Icc 0 T,
      HasDerivWithinAt (G x) (shiftConv m a (fun y ↦ G y r) x) (Icc 0 T) r)
    (hG_init : ∀ x : ℤ, G x 0 = if x = 0 then 1 else 0)
    (hG_summ : ∀ r ∈ Icc 0 T, Summable (fun x : ℤ ↦ ‖G x r‖))
    (hG_l1 : ∀ r ∈ Icc 0 T,
      ∑' x : ℤ, ‖G x r‖ ≤ Real.exp ((∑ i ∈ Finset.Icc (-(m : ℤ)) m, ‖a i‖) * r))
    (hf_cont : ∀ x : ℤ, ContinuousOn (f x) (Icc 0 T))
    (hf_bdd : ∀ x : ℤ, ∀ s ∈ Icc 0 T, ‖f x s‖ ≤ M) :
    let C := ∑ i ∈ Finset.Icc (-(m : ℤ)) m, ‖a i‖
    let B : ℤ → ℝ := fun j ↦ sSup ((fun r ↦ ‖G j r‖) '' Icc 0 T)
    let v : ℤ → ℝ → 𝕜 := fun x t ↦ ∫ s in (0 : ℝ)..t, ∑' k : ℤ, f k s * G (x - k) (t - s)
    (Summable B ∧ (∀ j : ℤ, ∀ r ∈ Icc 0 T, ‖G j r‖ ≤ B j) ∧ ∑' j : ℤ, B j ≤ Real.exp (C * T)) ∧
    (∀ x : ℤ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (v x) (shiftConv m a (fun y ↦ v y t) x + f x t) (Icc 0 T) t) ∧
    (∀ x : ℤ, v x 0 = 0) ∧
    (∀ x : ℤ, ∀ t ∈ Icc 0 T, ‖v x t‖ ≤ M * T * Real.exp (C * T)) := by
  intro C B v
  obtain ⟨hB_summ, hle_B, hB_tsum⟩ :=
    fundamentalSolution_uniform_l1_bound hT hG_deriv hG_init hG_summ hG_l1
  let H : ℤ → ℝ × ℝ → 𝕜 := fun y p ↦ ∑' k : ℤ, f k p.1 * G (y - k) (p.2 - p.1)
  let D : Set (ℝ × ℝ) := { p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T }
  have hG_cont : ∀ j : ℤ, ContinuousOn (G j) (Icc 0 T) := fun j r hr ↦
    (hG_deriv j r hr).continuousWithinAt
  have hB_shift : ∀ y : ℤ, Summable (fun k : ℤ ↦ M * B (y - k)) := fun y ↦
    ((Equiv.subLeft y).summable_iff.mpr hB_summ).mul_left M
  have hterm : ∀ y : ℤ, ∀ p ∈ D, ∀ k : ℤ, ‖f k p.1 * G (y - k) (p.2 - p.1)‖ ≤ M * B (y - k) :=
    fun y p hp k ↦ by
      rw [norm_mul]; exact mul_le_mul (hf_bdd k p.1 ⟨hp.1, hp.2.1.trans hp.2.2⟩)
        (hle_B (y - k) (p.2 - p.1) ⟨sub_nonneg.mpr hp.2.1, by linarith [hp.1, hp.2.2]⟩)
        (norm_nonneg _) hM
  have hH_cont : ∀ y : ℤ, ContinuousOn (H y) D := fun y ↦
    continuousOn_tsum (u := fun k ↦ M * B (y - k)) (fun k ↦
      ((hf_cont k).comp (s := D) continuous_fst.continuousOn
        fun p hp ↦ ⟨hp.1, hp.2.1.trans hp.2.2⟩).mul
      ((hG_cont (y - k)).comp (s := D) (continuous_snd.sub continuous_fst).continuousOn
        fun p hp ↦ ⟨sub_nonneg.mpr hp.2.1, by linarith [hp.1, hp.2.2]⟩))
      (hB_shift y) (fun k p hp ↦ hterm y p hp k)
  have hH_bound : ∀ y : ℤ, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ p.2 → p.2 ≤ T →
      ‖H y p‖ ≤ M * Real.exp (C * T) := fun y p h1 h2 h3 ↦ by
    have hs := (hB_shift y).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm y p ⟨h1, h2, h3⟩)
    have htsum : ∑' k : ℤ, M * B (y - k) ≤ M * Real.exp (C * T) := by
      have heq : ∑' k : ℤ, B (y - k) = ∑' j : ℤ, B j := (Equiv.subLeft y).tsum_eq B
      rw [tsum_mul_left, heq]; gcongr
    exact (norm_tsum_le_tsum_norm hs).trans
      ((hs.tsum_le_tsum (hterm y p ⟨h1, h2, h3⟩) (hB_shift y)).trans htsum)
  have hFub : ∀ y : ℤ, ∀ t ∈ Icc 0 T,
      (∫ s in (0 : ℝ)..t, (∫ r in s..t, H y (s, r)) = ∫ r in (0 : ℝ)..t, v y r) ∧
      IntervalIntegrable (fun s ↦ ∫ r in s..t, H y (s, r)) volume 0 t ∧
      IntervalIntegrable (v y) volume 0 t := fun y t ht ↦
    triangular_fubini (by positivity) (hH_cont y) (hH_bound y) ht
  have hsum_R : ∀ x : ℤ, ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r ↦ shiftConv m a (fun y ↦ v y r) x) volume 0 t := fun x t ht ↦ by
    simpa only [shiftConv, smul_eq_mul, Finset.sum_fn] using IntervalIntegrable.sum
      (Finset.Icc (-(m : ℤ)) m) fun i _ ↦ (hFub (x - i) t ht).2.2.const_mul (a i)
  have hv_int_eq : ∀ x : ℤ, ∀ t ∈ Icc 0 T,
      v x t = ∫ r in (0 : ℝ)..t, (shiftConv m a (fun y ↦ v y r) x + f x r) := fun x t ht ↦ by
    have hf_int : IntervalIntegrable (f x) volume 0 t :=
      ((hf_cont x).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hsum_L : IntervalIntegrable
        (fun s ↦ ∑ i ∈ Finset.Icc (-(m : ℤ)) m, a i * ∫ r in s..t, H (x - i) (s, r))
        volume 0 t := by
      simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Finset.Icc (-(m : ℤ)) m)
        fun i _ ↦ (hFub (x - i) t ht).2.1.const_mul (a i)
    calc v x t = ∫ s in (0 : ℝ)..t,
            (f x s + ∑ i ∈ Finset.Icc (-(m : ℤ)) m, a i * ∫ r in s..t, H (x - i) (s, r)) :=
          intervalIntegral.integral_congr fun s hs ↦ duhamel_integrand_decomp hM hG_deriv hG_init
            hB_summ hle_B hf_bdd ht (by rwa [uIcc_of_le ht.1] at hs)
      _ = (∫ r in (0 : ℝ)..t, f x r) +
            ∑ i ∈ Finset.Icc (-(m : ℤ)) m, a i * ∫ r in (0 : ℝ)..t, v (x - i) r := by
          rw [intervalIntegral.integral_add hf_int hsum_L,
            intervalIntegral.integral_finsetSum fun i _ ↦ (hFub (x - i) t ht).2.1.const_mul (a i)]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [intervalIntegral.integral_const_mul, (hFub (x - i) t ht).1]
      _ = ∫ r in (0 : ℝ)..t, (shiftConv m a (fun y ↦ v y r) x + f x r) := by
          rw [intervalIntegral.integral_add (hsum_R x t ht) hf_int, add_comm]; congr 1
          simp only [shiftConv, smul_eq_mul]
          rw [intervalIntegral.integral_finsetSum
            fun i _ ↦ (hFub (x - i) t ht).2.2.const_mul (a i)]
          exact Finset.sum_congr rfl fun _ _ ↦ (intervalIntegral.integral_const_mul _ _).symm
  have hv_cont : ∀ x : ℤ, ContinuousOn (v x) (Icc 0 T) := fun x ↦ by
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      ((hsum_R x T ⟨hT, le_rfl⟩).add ((hf_cont x).intervalIntegrable_of_Icc hT))
      (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
    rw [uIcc_of_le hT] at hprim; exact hprim.congr fun t ht ↦ hv_int_eq x t ht
  refine ⟨⟨hB_summ, hle_B, hB_tsum⟩, fun x t ht ↦
    (hasDerivWithinAt_intervalIntegral_Icc
      ((continuousOn_shiftConv fun i _ ↦ hv_cont (x - i)).add (hf_cont x)) ht).congr
      (fun r hr ↦ hv_int_eq x r hr) (hv_int_eq x t ht),
    fun x ↦ by simp [v], fun x t ht ↦ ?_⟩
  calc ‖v x t‖ ≤ (M * Real.exp (C * T)) * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
          rw [uIoc_of_le ht.1] at hs; exact hH_bound x (s, t) hs.1.le hs.2 ht.2
    _ = M * t * Real.exp (C * T) := by rw [sub_zero, abs_of_nonneg ht.1]; ring
    _ ≤ M * T * Real.exp (C * T) := by gcongr; exact ht.2

/-- Uniqueness companion to `duhamel_wholeLine`: any bounded solution `w` of
`∂_t w = shiftConv m a w + f` on `ℤ × [0, T]` with `w x 0 = 0` equals the Duhamel integral. -/
theorem duhamel_wholeLine_unique {m : ℕ} {T M : ℝ} {a : ℤ → 𝕜} {G f w : ℤ → ℝ → 𝕜}
    (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hG_deriv : ∀ x : ℤ, ∀ r ∈ Icc 0 T,
      HasDerivWithinAt (G x) (shiftConv m a (fun y ↦ G y r) x) (Icc 0 T) r)
    (hG_init : ∀ x : ℤ, G x 0 = if x = 0 then 1 else 0)
    (hG_summ : ∀ r ∈ Icc 0 T, Summable (fun x : ℤ ↦ ‖G x r‖))
    (hG_l1 : ∀ r ∈ Icc 0 T,
      ∑' x : ℤ, ‖G x r‖ ≤ Real.exp ((∑ i ∈ Finset.Icc (-(m : ℤ)) m, ‖a i‖) * r))
    (hf_cont : ∀ x : ℤ, ContinuousOn (f x) (Icc 0 T))
    (hf_bdd : ∀ x : ℤ, ∀ s ∈ Icc 0 T, ‖f x s‖ ≤ M)
    (hw_deriv : ∀ x : ℤ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (w x) (shiftConv m a (fun y ↦ w y t) x + f x t) (Icc 0 T) t)
    (hw_init : ∀ x : ℤ, w x 0 = 0) (hw_bdd : ∃ B : ℝ, ∀ x : ℤ, ∀ t ∈ Icc 0 T, ‖w x t‖ ≤ B) :
    ∀ x : ℤ, ∀ t ∈ Icc 0 T, w x t = ∫ s in (0 : ℝ)..t, ∑' k : ℤ, f k s * G (x - k) (t - s) := by
  obtain ⟨_, hv_deriv, _, hv_bdd⟩ :=
    duhamel_wholeLine hT hM hG_deriv hG_init hG_summ hG_l1 hf_cont hf_bdd
  obtain ⟨B, hB⟩ := hw_bdd
  let v : ℤ → ℝ → 𝕜 := fun x t ↦ ∫ s in (0 : ℝ)..t, ∑' k : ℤ, f k s * G (x - k) (t - s)
  exact fun x t ht ↦ sub_eq_zero.mp (uniqueness_wholeLine_bounded (a := a) (m := m)
    (u := fun y r ↦ w y r - v y r) (fun y r hr ↦ by
      rw [show shiftConv m a (fun z ↦ w z r - v z r) y = shiftConv m a (fun z ↦ w z r) y + f y r -
        (shiftConv m a (fun z ↦ v z r) y + f y r) by
          rw [add_sub_add_right_eq_sub, ← shiftConv_sub]; rfl]
      exact (hw_deriv y r hr).sub (hv_deriv y r hr))
    (fun y ↦ by simp [v, hw_init y])
    ⟨B + M * T * Real.exp ((∑ i ∈ Finset.Icc (-(m : ℤ)) m, ‖a i‖) * T), fun y r hr ↦
      (norm_sub_le _ _).trans (add_le_add (hB y r hr) (hv_bdd y r hr))⟩ x t ht)

end Analytic

end PaperLib.Lattice
