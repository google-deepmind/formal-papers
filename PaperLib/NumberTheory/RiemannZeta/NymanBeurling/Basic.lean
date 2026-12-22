/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Beurling

/-!
# Power Dilations and Noor's Weighted Composition Semigroup on $H^2(\mathbb{D})$

Operator-theoretic foundations of the Nyman–Beurling–Báez-Duarte–Noor Hardy-space theory on
`TauCeti.HardySpace` ($H^2(\mathbb{T}) \cong H^2(\mathbb{D})$):

* Isometric power dilation operators `PaperLib.HardySpace.powerDilation` ($T_n f(z) = f(z^n)$ for
  $n \in \mathbb{N}_+$), their Hilbert-basis and disc-function actions, multiplicative semigroup
  law, injectivity, and Hilbert-space adjoints.
* Noor's weighted composition semigroup `PaperLib.HardySpace.noorOp`
  ($W_n f(z) = \frac{1 - z^n}{1 - z} f(z^n)$ for $n \in \mathbb{N}_+$), Euclidean-division Taylor
  coefficient action $\widehat{W_n f}(k) = \widehat{f}(\lfloor k / n \rfloor)$, norm and inner
  product scaling $\|W_n f\| = \sqrt{n}\,\|f\|$ and $W_n^* W_n = n I$, block-summation adjoint,
  multiplicative semigroup law, shift semiconjugacy $T_n(I - S) = (I - S)W_n$, and cyclicity of
  the constant unit vector `hardyBasis 0`.
* The linear polynomial vector `PaperLib.HardySpace.oneSubShiftVec` ($1 - z = e_0 - e_1$), its
  origin-derivative inner product formula, orthogonality $\langle 1 - z, W_n(1 - z) \rangle = 0$
  for $n \ge 2$, completeness of $\{W_n(1 - z) : n \in \mathbb{N}_+\}$ in $H^2$, and finite linear
  independence of $\{W_1 f, \dots, W_N f\}$ for every nonzero $f \in H^2$.

## Main declarations

* `PaperLib.HardySpace.powerDilation`: isometric power dilation $T_n : H^2 \to H^2$.
* `PaperLib.HardySpace.noorOp`: Noor's weighted composition operator $W_n : H^2 \to H^2$.
* `PaperLib.HardySpace.powerDilation_comp_one_sub_hardyShift`: $T_n(I - S) = (I - S)W_n$.
* `PaperLib.HardySpace.topologicalClosure_span_noorOp_hardyBasis_zero`: cyclicity of $1$
  under $\{W_n\}$.
* `PaperLib.HardySpace.oneSubShiftVec`: the boundary Hardy vector $e_0 - e_1$ ($1 - z$).
* `PaperLib.HardySpace.topologicalClosure_span_noorOp_oneSubShiftVec`: cyclicity of $1 - z$
  under $\{W_n\}$.
* `PaperLib.HardySpace.linearIndependent_noorOp_of_ne_zero`: finite linear independence of
  $\{W_1 f, \dots, W_N f\}$ for $f \ne 0$.

## References

* B. Nyman, *On the one-dimensional translation group and semi-group in certain function spaces*,
  Ph.D. thesis, Uppsala University, 1950.
* A. Beurling, *A closure problem related to the Riemann zeta-function*, Proc. Nat. Acad. Sci.
  U.S.A. **41** (1955), 312–314.
* L. Báez-Duarte, *A strengthening of the Nyman-Beurling criterion for the Riemann hypothesis*,
  Atti Accad. Naz. Lincei Cl. Sci. Fis. Mat. Natur. Rend. Lincei (9) Mat. Appl. **14** (2003),
  5–11.
* B. Bagchi, *On Nyman, Beurling and Baez-Duarte's Hilbert space reformulation of the Riemann
  hypothesis*, Proc. Indian Acad. Sci. Math. Sci. **116** (2006), 137–146.
* S. Waleed Noor, *A Hardy space analysis of the Báez-Duarte criterion for the RH*, Adv. Math.
  **350** (2019), 242–255.
* Christopher Felder, *Forward operator monoids*, arXiv:2409.16489 (2024) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule TauCeti Topology
open TauCeti.HardySpace
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.HardySpace

/-! ### Private sequence, division, and basis-extensionality helpers -/

section Helpers

private lemma clm_ext_hardyBasis {S T : HardySpace →L[ℂ] HardySpace}
    (h : ∀ m : ℕ, S (hardyBasis m) = T (hardyBasis m)) : S = T := by
  have hker : ∀ f : HardySpace, (S - T) f = 0 :=
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr hardyBasis.dense_span).induction
      (fun x hx ↦ by
        induction hx using Submodule.span_induction with
        | mem _ hy =>
          obtain ⟨m, rfl⟩ := hy
          simp [h m]
        | zero => simp
        | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
        | smul c _ _ hx => rw [map_smul, hx, smul_zero])
      (isClosed_eq (S - T).continuous continuous_const)
  exact ContinuousLinearMap.ext fun f ↦ sub_eq_zero.mp (hker f)

private def divModEquiv (n : ℕ+) : ℕ × Fin (n : ℕ) ≃ ℕ where
  toFun p := (n : ℕ) * p.1 + (p.2 : ℕ)
  invFun k := (k / (n : ℕ), ⟨k % (n : ℕ), Nat.mod_lt k n.pos⟩)
  left_inv p := by
    ext
    · dsimp only
      rw [Nat.mul_add_div n.pos, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := Nat.div_add_mod k (n : ℕ)

private lemma divModEquiv_apply (n : ℕ+) (p : ℕ × Fin (n : ℕ)) :
    divModEquiv n p = (n : ℕ) * p.1 + (p.2 : ℕ) := (rfl)

private lemma hasSum_prod_fin {E : Type*} [NormedAddCommGroup E] (m : ℕ)
    {F : ℕ → Fin m → E} {S : Fin m → E}
    (hF : ∀ r : Fin m, HasSum (fun q : ℕ ↦ F q r) (S r)) :
    HasSum (fun p : ℕ × Fin m ↦ F p.1 p.2) (∑ r : Fin m, S r) := by
  have hsingle : ∀ r : Fin m,
      HasSum (fun p : ℕ × Fin m ↦ if p.2 = r then F p.1 r else 0) (S r) := fun r ↦ by
    have hinj : Function.Injective (fun q : ℕ ↦ (q, r)) := fun _ _ h ↦ (Prod.mk.inj h).1
    have hcomp : HasSum ((fun p : ℕ × Fin m ↦ if p.2 = r then F p.1 r else 0) ∘ fun q ↦ (q, r))
        (S r) := (hF r).congr_fun fun q ↦ by simp [Function.comp_apply]
    refine (hinj.hasSum_iff ?_).mp hcomp
    intro p hp
    exact ite_eq_right fun hpr ↦ hp ⟨p.1, Prod.ext rfl hpr.symm⟩
  have hsum : HasSum (fun p : ℕ × Fin m ↦ ∑ r : Fin m, if p.2 = r then F p.1 r else 0)
      (∑ r : Fin m, S r) :=
    hasSum_sum fun r _ ↦ hsingle r
  exact hsum.congr_fun fun p ↦ by simp

private lemma hasSum_div_nat {E : Type*} [NormedAddCommGroup E] {h : ℕ → E} {s : E}
    (n : ℕ+) (hh : HasSum h s) :
    HasSum (fun k : ℕ ↦ h (k / (n : ℕ))) ((n : ℕ) • s) := by
  have hprod : HasSum (fun p : ℕ × Fin (n : ℕ) ↦ h p.1) ((n : ℕ) • s) := by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
      hasSum_prod_fin (n : ℕ) (F := fun q _ ↦ h q) (S := fun _ ↦ s) fun _ ↦ hh
  refine ((divModEquiv n).hasSum_iff.mp ?_)
  refine hprod.congr_fun fun p ↦ ?_
  rw [Function.comp_apply, divModEquiv_apply, Nat.mul_add_div n.pos,
    Nat.div_eq_of_lt p.2.isLt, add_zero]

private lemma hardyBasis_repr_hardyShift (g : HardySpace) (k : ℕ) :
    hardyBasis.repr (hardyShift g) k = if k = 0 then 0 else hardyBasis.repr g (k - 1) := by
  rw [hardyBasis_repr, coe_hardyShift_apply, fourierCoeff_fourierLp_smul]
  rcases k with _ | m
  · simp only [ ↓reduceIte, Nat.cast_zero, zero_sub]
    exact TauCeti.HardySpace.fourierCoeff_eq_zero g (by omega)
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← hardyBasis_repr]

end Helpers

/-! ### Power dilation operators -/

section PowerDilation

private lemma hasSum_powerDilation_norm_sq (n : ℕ+) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun k : ℕ ↦ ‖if (n : ℕ) ∣ k then x (k / (n : ℕ)) else 0‖ ^ (2 : ℝ))
      (‖x‖ ^ (2 : ℝ)) := by
  have hx : HasSum (fun m : ℕ ↦ ‖x m‖ ^ (2 : ℝ)) (‖x‖ ^ (2 : ℝ)) := by
    have hsum := (lp.memℓp x).summable (by norm_num)
    have hnorm := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
    simp only [ENNReal.toReal_ofNat] at hsum hnorm
    rw [hnorm]
    exact hsum.hasSum
  have hinj : Function.Injective (fun m : ℕ ↦ (n : ℕ) * m) := mul_right_injective₀ n.ne_zero
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro k hk
    have hndvd : ¬ ((n : ℕ) ∣ k) := fun ⟨m, hm⟩ ↦ hk ⟨m, hm.symm⟩
    simp [hndvd]
  · refine hx.congr_fun fun m ↦ ?_
    simp [Function.comp_apply, Nat.mul_div_right _ n.pos]

private def powerDilationLp (n : ℕ+) : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x := ⟨fun k ↦ if (n : ℕ) ∣ k then x (k / (n : ℕ)) else 0,
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat] using
      (hasSum_powerDilation_norm_sq n x).summable)⟩
  map_add' x y := by
    ext k
    simp only [FunLike.coe_add, Pi.add_apply, lp.coe_mk]
    split_ifs <;> simp
  map_smul' c x := by
    ext k
    simp only [FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, lp.coe_mk]
    split_ifs <;> simp
  norm_map' x := by
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      ⟨fun k ↦ if (n : ℕ) ∣ k then x (k / (n : ℕ)) else 0,
        memℓp_gen (by simpa only [ENNReal.toReal_ofNat] using
          (hasSum_powerDilation_norm_sq n x).summable)⟩
    simp only [ENNReal.toReal_ofNat, lp.coe_mk] at h1
    rw [(hasSum_powerDilation_norm_sq n x).tsum_eq] at h1
    exact Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) (by norm_num : (2 : ℝ) ≠ 0) |>.mp h1

private def powerDilationLI (n : ℕ+) : HardySpace →ₗᵢ[ℂ] HardySpace :=
  hardyBasis.repr.symm.toLinearIsometry.comp
    ((powerDilationLp n).comp hardyBasis.repr.toLinearIsometry)

/-- The $n$-th power dilation operator $T_n : H^2(\mathbb{D}) \to H^2(\mathbb{D})$ ($n \in
\mathbb{N}_+$), acting on Hardy basis coordinates by inserting $(k / n)$-th Fourier coefficients at
multiples of $n$ and $0$ elsewhere. -/
def powerDilation (n : ℕ+) : HardySpace →L[ℂ] HardySpace :=
  (powerDilationLI n).toContinuousLinearMap

/-- Coordinate action of `PaperLib.HardySpace.powerDilation` in the Hardy Hilbert basis. -/
@[simp, grind =] theorem hardyBasis_repr_powerDilation (n : ℕ+) (f : HardySpace) (k : ℕ) :
    hardyBasis.repr (powerDilation n f) k =
      if (n : ℕ) ∣ k then hardyBasis.repr f (k / (n : ℕ)) else 0 := by
  simp [powerDilation, powerDilationLI, powerDilationLp]

/-- `PaperLib.HardySpace.powerDilation` maps the $m$-th Hardy basis vector to the $(nm)$-th. -/
@[simp, grind =] theorem powerDilation_hardyBasis (n : ℕ+) (m : ℕ) :
    powerDilation n (hardyBasis m) = hardyBasis ((n : ℕ) * m) := by
  apply hardyBasis.repr.injective
  ext k
  rw [hardyBasis_repr_powerDilation, HilbertBasis.repr_self, HilbertBasis.repr_self,
    lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  by_cases hdvd : (n : ℕ) ∣ k
  · obtain ⟨q, rfl⟩ := hdvd
    rw [ite_eq_left ⟨q, rfl⟩, Nat.mul_div_right q n.pos]
    by_cases hqm : q = m <;> simp [hqm, n.ne_zero]
  · rw [ite_eq_right hdvd, ite_eq_right fun h ↦ hdvd ⟨m, h⟩]

/-- Series expansion of `PaperLib.HardySpace.powerDilation` along `hardyBasis`. -/
theorem powerDilation_def (n : ℕ+) (f : HardySpace) :
    powerDilation n f = ∑' m : ℕ, hardyBasis.repr f m • hardyBasis ((n : ℕ) * m) := by
  have h := (hardyBasis.hasSum_repr f).mapL (powerDilation n)
  simp only [map_smul, powerDilation_hardyBasis] at h
  exact h.tsum_eq.symm

/-- Every power dilation operator preserves the Hardy-space norm. -/
theorem norm_powerDilation_apply (n : ℕ+) (f : HardySpace) :
    ‖powerDilation n f‖ = ‖f‖ :=
  (powerDilationLI n).norm_map f

/-- Every power dilation operator is an isometry of `TauCeti.HardySpace`. -/
theorem isometry_powerDilation (n : ℕ+) : Isometry (powerDilation n) :=
  (powerDilationLI n).isometry

/-- At $n = 1$, `PaperLib.HardySpace.powerDilation` is the identity operator. -/
@[simp, grind =] theorem powerDilation_one :
    powerDilation 1 = ContinuousLinearMap.id ℂ HardySpace :=
  clm_ext_hardyBasis fun m ↦ by simp

/-- Multiplicative semigroup law $T_{mn} = T_m \circ T_n$ for power dilations. -/
theorem powerDilation_mul (m n : ℕ+) :
    powerDilation (m * n) = (powerDilation m).comp (powerDilation n) :=
  clm_ext_hardyBasis fun q ↦ by simp [mul_assoc]

/-- Power dilation operators commute: $T_m \circ T_n = T_n \circ T_m$. -/
theorem powerDilation_comm (m n : ℕ+) :
    (powerDilation m).comp (powerDilation n) = (powerDilation n).comp (powerDilation m) := by
  rw [← powerDilation_mul, mul_comm, powerDilation_mul]

/-- The semigroup homomorphism $n \mapsto T_n$ is injective on $\mathbb{N}_+$. -/
theorem powerDilation_injective : Function.Injective powerDilation := by
  intro m n hmn
  have h1 := congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦
    hardyBasis.repr (T (hardyBasis 1)) (m : ℕ)) hmn
  simp only [powerDilation_hardyBasis, mul_one, HilbertBasis.repr_self, lp.single_apply,
    Pi.single_eq_same] at h1
  by_contra hne
  have hne' : (m : ℕ) ≠ (n : ℕ) := fun h ↦ hne (PNat.eq h)
  rw [Pi.single_apply, ite_eq_right hne'] at h1
  exact one_ne_zero h1

/-- On the open unit disc, $T_n f$ acts by composition with $z \mapsto z^n$. -/
theorem diskFunction_powerDilation (n : ℕ+) (f : HardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    (powerDilation n f).diskFunction z = f.diskFunction (z ^ (n : ℕ)) := by
  have hzn : ‖z ^ (n : ℕ)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz n.ne_zero
  have hf_sum := f.hasSum_diskFunction hzn
  have hinj : Function.Injective (fun m : ℕ ↦ (n : ℕ) * m) := mul_right_injective₀ n.ne_zero
  have hcomp : HasSum (fun m : ℕ ↦
      AddCircle.fourierCoeff ((powerDilation n f : HardySpace) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (((n : ℕ) * m : ℕ) : ℤ) * z ^ ((n : ℕ) * m))
      (f.diskFunction (z ^ (n : ℕ))) := by
    refine hf_sum.congr_fun fun m ↦ ?_
    rw [← hardyBasis_repr, hardyBasis_repr_powerDilation, ite_eq_left (Nat.dvd_mul_right _ _),
      Nat.mul_div_right _ n.pos, hardyBasis_repr, pow_mul]
  refine ((powerDilation n f).hasSum_diskFunction hz).unique ((hinj.hasSum_iff ?_).mp hcomp)
  intro k hk
  have hndvd : ¬ ((n : ℕ) ∣ k) := fun ⟨m, hm⟩ ↦ hk ⟨m, hm.symm⟩
  rw [← hardyBasis_repr, hardyBasis_repr_powerDilation, ite_eq_right hndvd, zero_mul]

/-- The Hilbert-space adjoint $T_n^*$ extracts every $n$-th Taylor coefficient. -/
theorem hardyBasis_repr_adjoint_powerDilation (n : ℕ+) (g : HardySpace) (m : ℕ) :
    hardyBasis.repr ((powerDilation n).adjoint g) m = hardyBasis.repr g ((n : ℕ) * m) := by
  rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    powerDilation_hardyBasis, ← HilbertBasis.repr_apply_apply]

end PowerDilation

/-! ### Noor's weighted composition semigroup -/

section NoorOp

private lemma hasSum_noorOp_norm_sq (n : ℕ+) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun k : ℕ ↦ ‖x (k / (n : ℕ))‖ ^ (2 : ℝ)) ((n : ℝ) * ‖x‖ ^ (2 : ℝ)) := by
  have hx : HasSum (fun q : ℕ ↦ ‖x q‖ ^ (2 : ℝ)) (‖x‖ ^ (2 : ℝ)) := by
    have hsum := (lp.memℓp x).summable (by norm_num)
    have hnorm := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
    simp only [ENNReal.toReal_ofNat] at hsum hnorm
    rw [hnorm]
    exact hsum.hasSum
  simpa [nsmul_eq_mul] using hasSum_div_nat n hx

private def noorOpLp (n : ℕ+) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ x (k / (n : ℕ)),
        memℓp_gen (by simpa only [ENNReal.toReal_ofNat] using
          (hasSum_noorOp_norm_sq n x).summable)⟩
      map_add' := fun x y ↦ by ext k; simp only [FunLike.coe_add, Pi.add_apply, lp.coe_mk]
      map_smul' := fun c x ↦ by
        ext k
        simp only [FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, lp.coe_mk] }
    (Real.sqrt (n : ℝ)) fun x ↦ by
      let y : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun k ↦ x (k / (n : ℕ)),
        memℓp_gen (by simpa only [ENNReal.toReal_ofNat] using
          (hasSum_noorOp_norm_sq n x).summable)⟩
      change ‖y‖ ≤ Real.sqrt (n : ℝ) * ‖x‖
      have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) y
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, y, lp.coe_mk] at h1
      have h2 := (hasSum_noorOp_norm_sq n x).tsum_eq
      simp only [Real.rpow_two] at h2
      have hsq : ‖y‖ ^ 2 = (Real.sqrt (n : ℝ) * ‖x‖) ^ 2 := by
        rw [h1, h2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have : 0 ≤ ‖y‖ := norm_nonneg y
      have hrhs : 0 ≤ Real.sqrt (n : ℝ) * ‖x‖ := by positivity
      nlinarith [hsq]

/-- Noor's weighted composition operator $W_n : H^2(\mathbb{D}) \to H^2(\mathbb{D})$ ($n \in
\mathbb{N}_+$), sending $f$ to the Hardy vector with $k$-th Taylor coefficient
$\widehat{f}(\lfloor k / n \rfloor)$. -/
def noorOp (n : ℕ+) : HardySpace →L[ℂ] HardySpace :=
  hardyBasis.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((noorOpLp n).comp hardyBasis.repr.toLinearIsometry.toContinuousLinearMap)

/-- Coordinate formula for `PaperLib.HardySpace.noorOp` in the Hardy Hilbert basis. -/
@[simp, grind =] theorem hardyBasis_repr_noorOp (n : ℕ+) (f : HardySpace) (k : ℕ) :
    hardyBasis.repr (noorOp n f) k = hardyBasis.repr f (k / (n : ℕ)) := by
  simp [noorOp, noorOpLp]

/-- Action of `PaperLib.HardySpace.noorOp` on Hardy basis vectors by blocks of length $n$. -/
theorem noorOp_hardyBasis (n : ℕ+) (m : ℕ) :
    noorOp n (hardyBasis m) = ∑ r ∈ Finset.range (n : ℕ), hardyBasis ((n : ℕ) * m + r) := by
  apply hardyBasis.repr.injective
  ext k
  rw [hardyBasis_repr_noorOp, map_sum, FunLike.coe_sum, Finset.sum_apply,
    HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
  have hsum : (∑ r ∈ Finset.range (n : ℕ), hardyBasis.repr (hardyBasis ((n : ℕ) * m + r)) k) =
      ∑ r ∈ Finset.range (n : ℕ), if (n : ℕ) * m + r = k then (1 : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
    simp [eq_comm]
  rw [hsum]
  by_cases hqm : k / (n : ℕ) = m
  · rw [ite_eq_left hqm, Finset.sum_eq_single (k % (n : ℕ))]
    · refine (ite_eq_left ?_).symm
      rw [← hqm]
      exact Nat.div_add_mod k (n : ℕ)
    · intro r hr hne
      refine ite_eq_right fun heq ↦ hne ?_
      have hmod := congrArg (· % (n : ℕ)) heq
      rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)] at hmod
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.mod_lt k n.pos)) hmem
  · rw [ite_eq_right hqm]
    symm
    refine Finset.sum_eq_zero fun r hr ↦ ite_eq_right fun heq ↦ hqm ?_
    rw [← heq, Nat.mul_add_div n.pos, Nat.div_eq_of_lt (Finset.mem_range.mp hr), add_zero]

/-- Series expansion of `PaperLib.HardySpace.noorOp` along `hardyBasis`. -/
theorem noorOp_def (n : ℕ+) (f : HardySpace) :
    noorOp n f =
      ∑' m : ℕ, hardyBasis.repr f m • ∑ r ∈ Finset.range (n : ℕ), hardyBasis ((n : ℕ) * m + r) := by
  have h := (hardyBasis.hasSum_repr f).mapL (noorOp n)
  simp only [map_smul, noorOp_hardyBasis] at h
  exact h.tsum_eq.symm

/-- Squared-norm scaling identity $\|W_n f\|^2 = n \|f\|^2$. -/
theorem norm_sq_noorOp_apply (n : ℕ+) (f : HardySpace) :
    ‖noorOp n f‖ ^ 2 = (n : ℝ) * ‖f‖ ^ 2 := by
  rw [← hardyBasis.repr.norm_map (noorOp n f), ← hardyBasis.repr.norm_map f]
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (hardyBasis.repr (noorOp n f))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, hardyBasis_repr_noorOp] at h1
  have h2 := (hasSum_noorOp_norm_sq n (hardyBasis.repr f)).tsum_eq
  simp only [Real.rpow_two] at h2
  exact h1.trans h2

/-- Norm scaling identity $\|W_n f\| = \sqrt{n}\,\|f\|$. -/
theorem norm_noorOp_apply (n : ℕ+) (f : HardySpace) :
    ‖noorOp n f‖ = Real.sqrt (n : ℝ) * ‖f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (noorOp n f)), norm_sq_noorOp_apply,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg f)]

/-- Inner-product scaling identity $\langle W_n f, W_n g \rangle = n \langle f, g \rangle$. -/
theorem inner_noorOp_noorOp (n : ℕ+) (f g : HardySpace) :
    ⟪noorOp n f, noorOp n g⟫_ℂ = (n : ℂ) * ⟪f, g⟫_ℂ := by
  rw [← hardyBasis.repr.inner_map_map (noorOp n f) (noorOp n g),
    ← hardyBasis.repr.inner_map_map f g, lp.inner_eq_tsum]
  have hfg : HasSum (fun q : ℕ ↦ inner ℂ (hardyBasis.repr f q) (hardyBasis.repr g q))
      ⟪hardyBasis.repr f, hardyBasis.repr g⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    exact (lp.summable_inner (hardyBasis.repr f) (hardyBasis.repr g)).hasSum
  have hdiv := hasSum_div_nat n hfg
  simp only [hardyBasis_repr_noorOp]
  rw [hdiv.tsum_eq, nsmul_eq_mul]

/-- Scaled isometry relation $W_n^* W_n = n I$ on `TauCeti.HardySpace`. -/
theorem adjoint_comp_noorOp (n : ℕ+) :
    (noorOp n).adjoint.comp (noorOp n) = (n : ℂ) • ContinuousLinearMap.id ℂ HardySpace :=
  ContinuousLinearMap.ext fun f ↦ ext_inner_right ℂ fun g ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, inner_noorOp_noorOp,
      smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, Complex.conj_natCast]

/-- The Hilbert-space adjoint $W_n^*$ sums Taylor coefficients in blocks of length $n$. -/
theorem hardyBasis_repr_adjoint_noorOp (n : ℕ+) (g : HardySpace) (q : ℕ) :
    hardyBasis.repr ((noorOp n).adjoint g) q =
      ∑ r ∈ Finset.range (n : ℕ), hardyBasis.repr g ((n : ℕ) * q + r) := by
  rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, noorOp_hardyBasis,
    sum_inner]
  simp only [HilbertBasis.repr_apply_apply]

/-- At $n = 1$, `PaperLib.HardySpace.noorOp` is the identity operator. -/
@[simp, grind =] theorem noorOp_one : noorOp 1 = ContinuousLinearMap.id ℂ HardySpace :=
  ContinuousLinearMap.ext fun f ↦ hardyBasis.repr.injective <| by ext k; simp

/-- Multiplicative semigroup law $W_{mn} = W_m \circ W_n$ for Noor's operators. -/
theorem noorOp_mul (m n : ℕ+) : noorOp (m * n) = (noorOp m).comp (noorOp n) :=
  ContinuousLinearMap.ext fun f ↦ hardyBasis.repr.injective <| by
    ext k
    simp [Nat.div_div_eq_div_mul]

/-- Noor's operators commute: $W_m \circ W_n = W_n \circ W_m$. -/
theorem noorOp_comm (m n : ℕ+) : (noorOp m).comp (noorOp n) = (noorOp n).comp (noorOp m) := by
  rw [← noorOp_mul, mul_comm, noorOp_mul]

/-- The semigroup map $n \mapsto W_n$ is injective on $\mathbb{N}_+$. -/
theorem noorOp_injective : Function.Injective noorOp := by
  intro m n hmn
  have h1 := congrArg (fun W : HardySpace →L[ℂ] HardySpace ↦ ‖W (hardyBasis 0)‖ ^ 2) hmn
  simp only [norm_sq_noorOp_apply, hardyBasis.orthonormal.1 0, one_pow, mul_one,
    Nat.cast_inj] at h1
  exact PNat.eq h1

/-- Weighted composition formula $(W_n f)(z) = \frac{1 - z^n}{1 - z} f(z^n)$ on the unit disc. -/
theorem diskFunction_noorOp (n : ℕ+) (f : HardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    (noorOp n f).diskFunction z = ((1 - z ^ (n : ℕ)) / (1 - z)) * f.diskFunction (z ^ (n : ℕ)) := by
  have hzn : ‖z ^ (n : ℕ)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz n.ne_zero
  have hz_ne : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hz
    exact lt_irrefl 1 hz
  have hgeom : (∑ r : Fin (n : ℕ), z ^ (r : ℕ)) = (1 - z ^ (n : ℕ)) / (1 - z) := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ z ^ r) (n : ℕ),
      geom_sum_eq (Ne.symm (sub_ne_zero.mp hz_ne)), ← neg_div_neg_eq, neg_sub, neg_sub]
  refine ((noorOp n f).hasSum_diskFunction hz).unique ?_
  refine (divModEquiv n).hasSum_iff.mp ?_
  have hprod : HasSum (fun p : ℕ × Fin (n : ℕ) ↦
      (hardyBasis.repr f p.1 * (z ^ (n : ℕ)) ^ p.1) * z ^ (p.2 : ℕ))
      (((1 - z ^ (n : ℕ)) / (1 - z)) * f.diskFunction (z ^ (n : ℕ))) := by
    have h1 := hasSum_prod_fin (n : ℕ)
      (F := fun q r ↦ (hardyBasis.repr f q * (z ^ (n : ℕ)) ^ q) * z ^ (r : ℕ))
      (S := fun r ↦ f.diskFunction (z ^ (n : ℕ)) * z ^ (r : ℕ))
      fun r ↦ by
        simpa [← hardyBasis_repr] using (f.hasSum_diskFunction hzn).mul_right (z ^ (r : ℕ))
    have hsum_eq : (∑ r : Fin (n : ℕ), f.diskFunction (z ^ (n : ℕ)) * z ^ (r : ℕ)) =
        ((1 - z ^ (n : ℕ)) / (1 - z)) * f.diskFunction (z ^ (n : ℕ)) := by
      rw [← Finset.mul_sum, hgeom, mul_comm]
    rwa [hsum_eq] at h1
  refine hprod.congr_fun fun p ↦ ?_
  rw [Function.comp_apply, divModEquiv_apply, ← hardyBasis_repr, hardyBasis_repr_noorOp,
    Nat.mul_add_div n.pos, Nat.div_eq_of_lt p.2.isLt, add_zero, pow_add, pow_mul, mul_assoc]

/-- Shift semiconjugacy $T_n (I - S) = (I - S) W_n$ relating power dilations and Noor's
semigroup. -/
theorem powerDilation_comp_one_sub_hardyShift (n : ℕ+) :
    (powerDilation n).comp (ContinuousLinearMap.id ℂ HardySpace - hardyShift) =
      (ContinuousLinearMap.id ℂ HardySpace - hardyShift).comp (noorOp n) :=
  clm_ext_hardyBasis fun m ↦ by
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      hardyShift_hardyBasis, map_sub, powerDilation_hardyBasis, noorOp_hardyBasis, map_sum,
      mul_add, mul_one]
    have htel := Finset.sum_range_sub' (fun r ↦ hardyBasis ((n : ℕ) * m + r)) (n : ℕ)
    simpa [add_zero, add_assoc] using htel.symm

/-- Pairing identity $\langle 1, W_n 1 \rangle = 1$ for the constant unit vector `hardyBasis 0`. -/
theorem inner_hardyBasis_zero_noorOp_hardyBasis_zero (n : ℕ+) :
    ⟪hardyBasis 0, noorOp n (hardyBasis 0)⟫_ℂ = 1 := by
  rw [← HilbertBasis.repr_apply_apply, hardyBasis_repr_noorOp, Nat.zero_div,
    HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_same]

/-- Completeness ($\mathcal{W}$-cyclicity) of the constant unit vector `hardyBasis 0` under Noor's
semigroup. -/
theorem topologicalClosure_span_noorOp_hardyBasis_zero :
    (Submodule.span ℂ (Set.range fun n : ℕ+ ↦ noorOp n (hardyBasis 0))).topologicalClosure = ⊤ := by
  set S := Submodule.span ℂ (Set.range fun n : ℕ+ ↦ noorOp n (hardyBasis 0))
  have hbasis : Set.range hardyBasis ⊆ (S : Set HardySpace) := by
    rintro _ ⟨m, rfl⟩
    rcases m with _ | k
    · have h0 : hardyBasis 0 = noorOp 1 (hardyBasis 0) := by simp
      rw [h0]
      exact Submodule.subset_span ⟨1, rfl⟩
    · let n₂ : ℕ+ := ⟨k + 2, Nat.succ_pos _⟩
      let n₁ : ℕ+ := ⟨k + 1, Nat.succ_pos _⟩
      have hk2 : noorOp n₂ (hardyBasis 0) - noorOp n₁ (hardyBasis 0) = hardyBasis (k + 1) := by
        rw [noorOp_hardyBasis, noorOp_hardyBasis]
        simp [n₂, n₁, Finset.sum_range_succ]
      rw [← hk2]
      exact S.sub_mem (Submodule.subset_span ⟨n₂, rfl⟩) (Submodule.subset_span ⟨n₁, rfl⟩)
  exact top_unique <| hardyBasis.dense_span ▸
    Submodule.topologicalClosure_mono (Submodule.span_le.mpr hbasis)

end NoorOp

/-! ### The vector $1 - z$, derivative pairing, orthogonality, completeness, and independence -/

section OneSubShiftVec

/-- The boundary Hardy vector $e_0 - e_1$, representing the polynomial $1 - z$ on $\mathbb{D}$. -/
def oneSubShiftVec : HardySpace := hardyBasis 0 - hardyBasis 1

/-- Explicit basis expansion of `PaperLib.HardySpace.oneSubShiftVec`. -/
theorem oneSubShiftVec_def : oneSubShiftVec = hardyBasis 0 - hardyBasis 1 := (rfl)

/-- The vector $1 - z$ is nonzero in `TauCeti.HardySpace`. -/
theorem oneSubShiftVec_ne_zero : oneSubShiftVec ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : HardySpace ↦ hardyBasis.repr v 0) h
  simp [oneSubShiftVec_def, HilbertBasis.repr_self, lp.single_apply] at h0

/-- The squared Hardy norm of $1 - z$ equals $2$. -/
theorem norm_sq_oneSubShiftVec : ‖oneSubShiftVec‖ ^ 2 = 2 := by
  have horth : ⟪hardyBasis 0, hardyBasis 1⟫_ℂ = 0 := by
    simpa using orthonormal_iff_ite.mp hardyBasis.orthonormal 0 1
  rw [oneSubShiftVec_def, @norm_sub_sq ℂ, hardyBasis.orthonormal.1 0, hardyBasis.orthonormal.1 1,
    horth]
  norm_num

/-- The Hardy norm of $1 - z$ equals $\sqrt{2}$. -/
theorem norm_oneSubShiftVec : ‖oneSubShiftVec‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_oneSubShiftVec]

/-- On the open unit disc, the disc function of `oneSubShiftVec` is $1 - z$. -/
theorem diskFunction_oneSubShiftVec {z : ℂ} (hz : ‖z‖ < 1) :
    oneSubShiftVec.diskFunction z = 1 - z := by
  rw [show oneSubShiftVec = hardyBasis 0 + (-1 : ℂ) • hardyBasis 1 by
      rw [oneSubShiftVec_def, sub_eq_add_neg, ← neg_one_smul ℂ],
    diskFunction_add _ _ hz, diskFunction_smul, diskFunction_hardyBasis, diskFunction_hardyBasis]
  ring

/-- Evaluating the disc function at the origin recovers the $0$-th Hardy coordinate. -/
theorem diskFunction_zero_eq_repr (f : HardySpace) :
    f.diskFunction 0 = hardyBasis.repr f 0 := by
  rw [diskFunction_apply_zero, hardyBasis_repr, Nat.cast_zero]

/-- The complex derivative of the disc function at the origin equals the $1$-st Hardy coordinate. -/
theorem deriv_diskFunction_zero (f : HardySpace) :
    deriv f.diskFunction 0 = hardyBasis.repr f 1 := by
  rw [f.hasFPowerSeriesOnBall_diskFunction.hasFPowerSeriesAt.deriv]
  simp [FormalMultilinearSeries.ofScalars, hardyBasis_repr]

/-- Left inner product with $1 - z$ evaluates $F_f(0) - F_f'(0)$. -/
theorem inner_oneSubShiftVec_left (f : HardySpace) :
    ⟪oneSubShiftVec, f⟫_ℂ = f.diskFunction 0 - deriv f.diskFunction 0 := by
  rw [oneSubShiftVec_def, inner_sub_left, ← HilbertBasis.repr_apply_apply,
    ← HilbertBasis.repr_apply_apply, diskFunction_zero_eq_repr, deriv_diskFunction_zero]

/-- Right inner product with $1 - z$ evaluates $\overline{F_f(0) - F_f'(0)}$. -/
theorem inner_oneSubShiftVec_right (f : HardySpace) :
    ⟪f, oneSubShiftVec⟫_ℂ = star (f.diskFunction 0 - deriv f.diskFunction 0) := by
  rw [← inner_conj_symm, inner_oneSubShiftVec_left]
  rfl

/-- Orthogonality $\langle 1 - z, W_n(1 - z) \rangle = 0$ for every $n \ne 1$. -/
theorem inner_oneSubShiftVec_noorOp_oneSubShiftVec_of_ne_one {n : ℕ+} (hn : n ≠ 1) :
    ⟪oneSubShiftVec, noorOp n oneSubShiftVec⟫_ℂ = 0 := by
  have hn1 : 1 < (n : ℕ) := by
    have hpos := n.pos
    have hne : (n : ℕ) ≠ 1 := fun h ↦ hn (PNat.eq h)
    omega
  rw [oneSubShiftVec_def, inner_sub_left, ← HilbertBasis.repr_apply_apply,
    ← HilbertBasis.repr_apply_apply, hardyBasis_repr_noorOp, hardyBasis_repr_noorOp,
    Nat.zero_div, Nat.div_eq_of_lt hn1, sub_self]

private lemma sum_range_two_mul_add {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ m : ℕ, ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) = ∑ t ∈ Finset.range (2 * m), f t
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_two_mul_add f m,
      show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      add_assoc]

private lemma dyadic_sum_eq_of_two_mul (c : ℕ → ℂ)
    (h2 : ∀ k : ℕ, 1 ≤ k → 2 * c k = c (2 * k) + c (2 * k + 1)) {k : ℕ} (hk : 1 ≤ k) :
    ∀ r : ℕ, (2 : ℂ) ^ r * c k = ∑ j ∈ Finset.range (2 ^ r), c (2 ^ r * k + j)
  | 0 => by simp
  | r + 1 => by
    rw [pow_succ', mul_assoc, dyadic_sum_eq_of_two_mul c h2 hk r, Finset.mul_sum]
    have hstep : ∑ j ∈ Finset.range (2 ^ r), 2 * c (2 ^ r * k + j) =
        ∑ j ∈ Finset.range (2 ^ r),
          (c (2 ^ (r + 1) * k + 2 * j) + c (2 ^ (r + 1) * k + (2 * j + 1))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpos : 1 ≤ 2 ^ r * k + j := by
        have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
        nlinarith
      rw [h2 _ hpos]
      congr 1 <;> ring_nf
    rw [hstep, sum_range_two_mul_add (fun t ↦ c (2 ^ (r + 1) * k + t)) (2 ^ r), pow_succ']

private lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (a : α → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ s.card * ∑ i ∈ s, a i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2) =
      2 * ((s.card : ℝ) * ∑ i ∈ s, a i ^ 2 - (∑ i ∈ s, a i) ^ 2) := by
    simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Completeness ($\mathcal{W}$-cyclicity) of $1 - z$ under Noor's semigroup:
$\overline{\mathrm{span}}\{W_n(1 - z) : n \in \mathbb{N}_+\} = H^2(\mathbb{D})$. -/
theorem topologicalClosure_span_noorOp_oneSubShiftVec :
    (Submodule.span ℂ (Set.range fun n : ℕ+ ↦ noorOp n oneSubShiftVec)).topologicalClosure = ⊤ := by
  set S := (Submodule.span ℂ (Set.range fun n : ℕ+ ↦ noorOp n oneSubShiftVec)).topologicalClosure
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  suffices h_orth : Sᗮ = ⊥ by
    ext x
    simp only [Submodule.mem_top, iff_true]
    have hs := Submodule.starProjection_add_starProjection_orthogonal (K := S) x
    have h0 : Sᗮ.starProjection x = 0 := by
      have hm : Sᗮ.starProjection x ∈ (⊥ : Submodule ℂ HardySpace) :=
        h_orth ▸ Submodule.starProjection_apply_mem Sᗮ x
      exact (Submodule.mem_bot ℂ).mp hm
    rw [h0, add_zero] at hs
    exact hs ▸ Submodule.starProjection_apply_mem S x
  refine eq_bot_iff.mpr fun g hg ↦ (Submodule.mem_bot ℂ).mpr ?_
  let c : ℕ → ℂ := fun m ↦ hardyBasis.repr g m
  have hblock : ∀ k : ℕ, 1 ≤ k → ∑ m ∈ Finset.range k, c m = ∑ m ∈ Finset.Ico k (2 * k), c m := by
    intro k hk
    let nk : ℕ+ := ⟨k, hk⟩
    have hmem : noorOp nk oneSubShiftVec ∈ S :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨nk, rfl⟩)
    have hip : ⟪noorOp nk oneSubShiftVec, g⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal S g).mp hg _ hmem
    rw [oneSubShiftVec_def, map_sub, noorOp_hardyBasis, noorOp_hardyBasis, inner_sub_left,
      sum_inner, sum_inner] at hip
    simp only [nk, PNat.mk_coe, mul_zero, zero_add, mul_one,
      ← HilbertBasis.repr_apply_apply] at hip
    have hico : ∑ r ∈ Finset.range k, c (k + r) = ∑ m ∈ Finset.Ico k (2 * k), c m := by
      rw [Finset.sum_Ico_eq_sum_range, show 2 * k - k = k by omega]
    exact sub_eq_zero.mp (hico ▸ hip)
  have hc01 : c 0 = c 1 := by
    simpa using hblock 1 le_rfl
  have h2 : ∀ k : ℕ, 1 ≤ k → 2 * c k = c (2 * k) + c (2 * k + 1) := by
    intro k hk
    have hk1 := hblock k hk
    have hk2 := hblock (k + 1) (by omega)
    rw [Finset.sum_range_succ] at hk2
    have hsplit1 : ∑ m ∈ Finset.Ico k (2 * k + 2), c m =
        c k + ∑ m ∈ Finset.Ico (k + 1) (2 * (k + 1)), c m := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega,
        ← Finset.sum_eq_sum_Ico_succ_bot (by omega : k < 2 * k + 2)]
    have hsplit2 : ∑ m ∈ Finset.Ico k (2 * k + 2), c m =
        (∑ m ∈ Finset.Ico k (2 * k), c m) + c (2 * k) + c (2 * k + 1) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : k ≤ 2 * k + 1),
        Finset.sum_Ico_succ_top (by omega : k ≤ 2 * k), add_assoc]
    have heq := hsplit1.symm.trans hsplit2
    rw [← hk2, ← hk1] at heq
    linear_combination heq
  have hck_zero : ∀ k : ℕ, 1 ≤ k → c k = 0 := by
    intro k hk
    have hsum_g : Summable (fun m : ℕ ↦ ‖c m‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, c] using
        (lp.memℓp (hardyBasis.repr g)).summable (by norm_num)
    have htsum_g : (∑' m : ℕ, ‖c m‖ ^ 2) = ‖g‖ ^ 2 := by
      have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (hardyBasis.repr g)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h1
      exact h1.symm
    have hbound : ∀ r : ℕ, ‖c k‖ ^ 2 ≤ ‖g‖ ^ 2 * (1 / 2 : ℝ) ^ r := by
      intro r
      have hdyad := congrArg norm (dyadic_sum_eq_of_two_mul c h2 hk r)
      rw [norm_mul, norm_pow, Complex.norm_ofNat] at hdyad
      have htri : (2 : ℝ) ^ r * ‖c k‖ ≤ ∑ j ∈ Finset.range (2 ^ r), ‖c (2 ^ r * k + j)‖ :=
        hdyad.trans_le (norm_sum_le _ _)
      have hcs : (∑ j ∈ Finset.range (2 ^ r), ‖c (2 ^ r * k + j)‖) ^ 2 ≤
          (2 : ℝ) ^ r * ∑ j ∈ Finset.range (2 ^ r), ‖c (2 ^ r * k + j)‖ ^ 2 := by
        simpa [Finset.card_range] using
          sq_sum_le_card_mul_sum_sq_real (Finset.range (2 ^ r)) (fun j ↦ ‖c (2 ^ r * k + j)‖)
      have htail : ∑ j ∈ Finset.range (2 ^ r), ‖c (2 ^ r * k + j)‖ ^ 2 ≤ ‖g‖ ^ 2 := by
        rw [← htsum_g]
        let emb : ℕ ↪ ℕ := ⟨fun j ↦ 2 ^ r * k + j, add_right_injective _⟩
        have hmap : (∑ m ∈ (Finset.range (2 ^ r)).map emb, ‖c m‖ ^ 2) =
            ∑ j ∈ Finset.range (2 ^ r), ‖c (2 ^ r * k + j)‖ ^ 2 :=
          Finset.sum_map (Finset.range (2 ^ r)) emb (fun m ↦ ‖c m‖ ^ 2)
        rw [← hmap]
        exact hsum_g.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
      have hsq1 : ((2 : ℝ) ^ r * ‖c k‖) ^ 2 ≤ (2 : ℝ) ^ r * ‖g‖ ^ 2 :=
        (pow_le_pow_left₀ (by positivity) htri 2).trans
          (hcs.trans (mul_le_mul_of_nonneg_left htail (by positivity)))
      have hpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      rw [mul_pow, sq ((2 : ℝ) ^ r), mul_assoc] at hsq1
      have hdiv : (2 : ℝ) ^ r * ‖c k‖ ^ 2 ≤ ‖g‖ ^ 2 := le_of_mul_le_mul_left hsq1 hpos
      rw [one_div, inv_pow, le_mul_inv_iff₀ hpos, mul_comm]
      exact hdiv
    have hlim : Tendsto (fun r : ℕ ↦ ‖g‖ ^ 2 * (1 / 2 : ℝ) ^ r) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
          |>.const_mul (‖g‖ ^ 2)
    have hle0 : ‖c k‖ ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hbound)
    have hnorm0 : ‖c k‖ = 0 := by nlinarith [norm_nonneg (c k)]
    exact norm_eq_zero.mp hnorm0
  apply hardyBasis.repr.injective
  ext m
  rw [map_zero, FunLike.coe_zero, Pi.zero_apply]
  rcases m with _ | k
  · exact hc01.trans (hck_zero 1 le_rfl)
  · exact hck_zero (k + 1) (by omega)

/-- Finite linear independence of $\{W_1 f, \dots, W_N f\}$ in `TauCeti.HardySpace` for every
nonzero $f \in H^2(\mathbb{D})$. -/
theorem linearIndependent_noorOp_of_ne_zero {f : HardySpace} (hf : f ≠ 0) (N : ℕ) :
    LinearIndependent ℂ (fun j : Fin N ↦ noorOp ⟨j.val + 1, Nat.succ_pos _⟩ f) := by
  classical
  let p : Fin N → ℕ+ := fun j ↦ ⟨j.val + 1, Nat.succ_pos _⟩
  change LinearIndependent ℂ (fun j : Fin N ↦ noorOp (p j) f)
  rw [Fintype.linearIndependent_iff]
  intro c hc j_wit
  by_contra hcwit
  let D : HardySpace →L[ℂ] HardySpace := ContinuousLinearMap.id ℂ HardySpace - hardyShift
  let F : HardySpace := D f
  have hDF : ∑ j : Fin N, c j • powerDilation (p j) F = 0 := by
    have h0 := congrArg D hc
    rw [map_zero, map_sum] at h0
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h0
    rw [map_smul]
    congr 1
    dsimp only [F, D]
    have hsemi := congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T f)
      (powerDilation_comp_one_sub_hardyShift (p j))
    exact hsemi
  have hex_m : ∃ m : ℕ, 1 ≤ m ∧ hardyBasis.repr F m ≠ 0 := by
    by_contra! hall
    have hconst : ∀ q : ℕ, hardyBasis.repr f q = hardyBasis.repr f 0 := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        have hF0 := hall (q + 1) (by omega)
        dsimp only [F, D] at hF0
        rw [sub_apply, ContinuousLinearMap.id_apply, map_sub,
          FunLike.coe_sub, Pi.sub_apply, hardyBasis_repr_hardyShift,
          ite_eq_right (Nat.succ_ne_zero q), Nat.add_sub_cancel, sub_eq_zero] at hF0
        exact hF0.trans ih
    have hsum : Summable (fun q : ℕ ↦ ‖hardyBasis.repr f q‖ ^ (2 : ℝ)) := by
      simpa only [ENNReal.toReal_ofNat] using (lp.memℓp (hardyBasis.repr f)).summable (by norm_num)
    have hlim0 := hsum.tendsto_atTop_zero
    simp_rw [hconst] at hlim0
    have ha0 : ‖hardyBasis.repr f 0‖ ^ (2 : ℝ) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hlim0
    have hf0 : hardyBasis.repr f 0 = 0 := by
      rw [Real.rpow_two, sq_eq_zero_iff, norm_eq_zero] at ha0
      exact ha0
    exact hf <| hardyBasis.repr.injective <| by
      ext q
      rw [map_zero, FunLike.coe_zero, Pi.zero_apply, hconst q, hf0]
  let m₁ : ℕ := Nat.find hex_m
  have hm₁_spec : 1 ≤ m₁ ∧ hardyBasis.repr F m₁ ≠ 0 := Nat.find_spec hex_m
  have hm₁_min : ∀ m < m₁, 1 ≤ m → hardyBasis.repr F m = 0 := fun m hm h1 ↦ by
    have hnot := Nat.find_min hex_m hm
    push Not at hnot
    exact hnot h1
  have hex_j : ∃ j : ℕ, ∃ hj : j < N, c ⟨j, hj⟩ ≠ 0 := ⟨j_wit.val, j_wit.isLt, hcwit⟩
  let j₀ : ℕ := Nat.find hex_j
  obtain ⟨hj₀, hcj₀⟩ := Nat.find_spec hex_j
  have hj₀_min : ∀ (j : ℕ) (hj : j < N), j < j₀ → c ⟨j, hj⟩ = 0 := fun j hj hlt ↦ by
    have hnot := Nat.find_min hex_j hlt
    push Not at hnot
    exact hnot hj
  let k₀ : ℕ := j₀ + 1
  have hp_coe : ∀ j : Fin N, ((p j : ℕ+) : ℕ) = j.val + 1 := fun _ ↦ rfl
  have hcoord := congrArg (fun v : HardySpace ↦ hardyBasis.repr v (k₀ * m₁)) hDF
  rw [map_zero, FunLike.coe_zero, Pi.zero_apply, map_sum, FunLike.coe_sum,
    Finset.sum_apply] at hcoord
  rw [Finset.sum_eq_single ⟨j₀, hj₀⟩] at hcoord
  · simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      hardyBasis_repr_powerDilation, hp_coe] at hcoord
    have hk₀_pos : 0 < k₀ := Nat.succ_pos j₀
    change c ⟨j₀, hj₀⟩ * (if k₀ ∣ k₀ * m₁ then hardyBasis.repr F ((k₀ * m₁) / k₀) else 0) = 0
      at hcoord
    rw [ite_eq_left (Nat.dvd_mul_right k₀ m₁), Nat.mul_div_right m₁ hk₀_pos] at hcoord
    exact mul_ne_zero hcj₀ hm₁_spec.2 hcoord
  · intro j _ hjne
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      hardyBasis_repr_powerDilation, hp_coe]
    rcases lt_trichotomy j.val j₀ with hlt | heq | hgt
    · rw [show j = ⟨j.val, j.isLt⟩ from rfl, hj₀_min j.val j.isLt hlt, zero_mul]
    · exact absurd (Fin.ext heq) hjne
    · split_ifs with hdvd
      · obtain ⟨q, hq⟩ := hdvd
        have hq_eq : (k₀ * m₁) / (j.val + 1) = q := by
          rw [hq, Nat.mul_div_right q (Nat.succ_pos _)]
        have hq_pos : 1 ≤ q := by
          by_contra hq0
          have hq0' : q = 0 := by omega
          rw [hq0', mul_zero] at hq
          have : 0 < k₀ * m₁ := Nat.mul_pos (Nat.succ_pos j₀) hm₁_spec.1
          omega
        have hq_lt : q < m₁ := by
          by_contra hle
          have : k₀ * m₁ < (j.val + 1) * q := by
            have hklt : k₀ < j.val + 1 := by dsimp [k₀]; omega
            nlinarith
          omega
        rw [hq_eq, hm₁_min q hq_lt hq_pos, mul_zero]
      · exact mul_zero _
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

end OneSubShiftVec

end PaperLib.HardySpace
