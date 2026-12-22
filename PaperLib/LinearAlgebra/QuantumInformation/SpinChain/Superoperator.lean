module

public import PaperLib.LinearAlgebra.QuantumInformation.SpinChain.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Partial-Trace Twirling Channels and Support Projection Superoperators

This module defines the partial-trace channel `partialTraceChannel` ($\Phi_\omega$) and
complementary support projection superoperator `projSuperop` ($\mathcal{P}_\omega = \mathrm{id} -
\Phi_\omega$) for any site subset $\omega \subseteq \mathrm{Fin}\,N$ on an $N$-site $d$-state
spin chain.

## Main definitions

- `PaperLib.QuantumInformation.partialTraceChannel`,
  `PaperLib.QuantumInformation.partialTraceCLM`: partial-trace channel $\Phi_\omega$ tracing out
  sites in $\omega$.
- `PaperLib.QuantumInformation.projSuperop`, `PaperLib.QuantumInformation.projCLM`: complementary
  support projection superoperator $\mathcal{P}_\omega(A) = A - \Phi_\omega(A)$ isolating terms
  acting non-trivially inside $\omega$.

## Main results

- `PaperLib.QuantumInformation.partialTraceChannel_eq_weylTwirl`: representation of
  $\Phi_\omega(A)$ as the uniform average over the discrete Weyl–Heisenberg unitary group on
  $\omega$.
- `PaperLib.QuantumInformation.norm_partialTraceChannel_le`,
  `PaperLib.QuantumInformation.norm_projSuperop_le`: operator-norm bounds
  $\lVert \Phi_\omega(A) \rVert \le \lVert A \rVert$ and
  $\lVert \mathcal{P}_\omega(A) \rVert \le 2\lVert A \rVert$.
- `PaperLib.QuantumInformation.isSupportedOn_partialTraceChannel`,
  `PaperLib.QuantumInformation.projSuperop_eq_zero_of_disjoint`,
  `PaperLib.QuantumInformation.lie_projSuperop_of_subset`,
  `PaperLib.QuantumInformation.projSuperop_projSuperop_of_subset`: algebraic and support properties
  of $\Phi_\omega$ and $\mathcal{P}_\omega$.
- `PaperLib.QuantumInformation.projSuperop_unitary_conj`,
  `PaperLib.QuantumInformation.norm_projSuperop_unitary_conj`,
  `PaperLib.QuantumInformation.projSuperop_prod_unitary_conj`,
  `PaperLib.QuantumInformation.norm_projSuperop_prod_unitary_conj`: invariance of
  $\mathcal{P}_\omega$ and $\lVert \mathcal{P}_\omega(\cdot) \rVert$ under local unitary
  transformations supported on $\omega$ or $\omega^c$.

## References

- S. Bravyi, M. B. Hastings, and F. Verstraete, *Lieb–Robinson bounds and the generation of
  correlations and topological quantum order*, Phys. Rev. Lett. **97** (2006), 050401.
  DOI: `10.1103/physrevlett.97.050401`.
- B. Nachtergaele and R. Sims, *Lieb–Robinson bounds and the exponential clustering theorem*,
  Comm. Math. Phys. **265** (2006), 119–130. DOI: `10.1007/s00220-006-1556-1`.
* Christopher L. Baldwin, *Sub-ballistic operator growth in spin chains with heavy-tailed random
  fields*, arXiv:2409.17242 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace

namespace PaperLib.QuantumInformation

section PartialTraceAndProj

/-- Splices a local configuration $y : \omega \to \mathrm{Fin}\,d$ into a global configuration
$x : \mathrm{Fin}\,N \to \mathrm{Fin}\,d$ on sites $i \in \omega$. -/
@[expose] def spliceSubset {N d : ℕ} (ω : Finset (Fin N)) (y : ω → Fin d) (x : Fin N → Fin d) :
    Fin N → Fin d :=
  fun i ↦ if h : i ∈ ω then y ⟨i, h⟩ else x i

@[simp, grind =]
lemma spliceSubset_of_mem {N d : ℕ} (ω : Finset (Fin N)) (y : ω → Fin d) (x : Fin N → Fin d)
    {i : Fin N} (hi : i ∈ ω) : spliceSubset ω y x i = y ⟨i, hi⟩ :=
  dite_eq_left hi

@[simp, grind =]
lemma spliceSubset_of_notMem {N d : ℕ} (ω : Finset (Fin N)) (y : ω → Fin d) (x : Fin N → Fin d)
    {i : Fin N} (hi : i ∉ ω) : spliceSubset ω y x i = x i :=
  dite_eq_right hi

@[simp]
lemma spliceSubset_self {N d : ℕ} (ω : Finset (Fin N)) (x : Fin N → Fin d) :
    spliceSubset ω (fun i : ω ↦ x i.val) x = x := by
  funext i
  by_cases hi : i ∈ ω <;> simp [hi]

@[simp]
lemma spliceSubset_spliceSubset {N d : ℕ} (ω : Finset (Fin N)) (y y' : ω → Fin d)
    (x : Fin N → Fin d) :
    spliceSubset ω y (spliceSubset ω y' x) = spliceSubset ω y x := by
  funext i
  by_cases hi : i ∈ ω <;> simp [hi]

/-- Partial-trace channel $\Phi_\omega : \mathrm{SpinChainOp}\,N\,d \to \mathrm{SpinChainOp}\,N\,d$
tracing out sites in $\omega \subseteq \mathrm{Fin}\,N$ and tensoring with the maximally mixed
state on $\omega$. -/
noncomputable def partialTraceChannel {N d : ℕ} (ω : Finset (Fin N))
    (A : SpinChainOp N d) : SpinChainOp N d :=
  mkBoundedOp
    (fun ψ ↦ WithLp.toLp 2 fun x ↦
      ∑ z : Fin N → Fin d,
        (if ∀ i ∈ ω, x i = z i then
          ((d : ℂ) ^ ω.card)⁻¹ *
            ∑ y : ω → Fin d,
              ⟪chainKet (spliceSubset ω y x), A (chainKet (spliceSubset ω y z))⟫_ℂ
        else 0) * ψ.ofLp z)
    (fun ψ φ ↦ by
      ext x
      simp [mul_add, Finset.sum_add_distrib])
    (fun c ψ ↦ by
      ext x
      simp [Finset.mul_sum, mul_left_comm])

/-- Matrix element of `partialTraceChannel ω A` between computational basis kets $|x\rangle$ and
$|z\rangle$. -/
@[grind =]
lemma matrixElem_partialTraceChannel {N d : ℕ} (ω : Finset (Fin N))
    (A : SpinChainOp N d) (x z : Fin N → Fin d) :
    ⟪chainKet x, partialTraceChannel ω A (chainKet z)⟫_ℂ =
      if ∀ i ∈ ω, x i = z i then
        ((d : ℂ) ^ ω.card)⁻¹ *
          ∑ y : ω → Fin d,
            ⟪chainKet (spliceSubset ω y x), A (chainKet (spliceSubset ω y z))⟫_ℂ
      else 0 := by
  classical
  rw [inner_chainKet_left]
  simp only [partialTraceChannel, mkBoundedOp_apply, chainKet_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single z]
  · simp
  · intro w _ hw
    simp [hw]
  · intro hmem
    exact (hmem (Finset.mem_univ z)).elim

@[simp]
lemma partialTraceChannel_empty {N d : ℕ} (A : SpinChainOp N d) :
    partialTraceChannel (∅ : Finset (Fin N)) A = A := by
  apply ext_chainKet
  intro x z
  rw [matrixElem_partialTraceChannel,
    ite_eq_left (fun i hi ↦ (Finset.notMem_empty i hi).elim)]
  have hsub : Subsingleton (↥(∅ : Finset (Fin N)) → Fin d) :=
    ⟨fun a b ↦ funext fun i ↦ (Finset.notMem_empty i.val i.property).elim⟩
  have hdef : ∀ y : ↥(∅ : Finset (Fin N)) → Fin d, spliceSubset ∅ y x = x :=
    fun y ↦ funext fun i ↦ spliceSubset_of_notMem ∅ y x (Finset.notMem_empty i)
  have hdefz : ∀ y : ↥(∅ : Finset (Fin N)) → Fin d, spliceSubset ∅ y z = z :=
    fun y ↦ funext fun i ↦ spliceSubset_of_notMem ∅ y z (Finset.notMem_empty i)
  rw [Fintype.sum_subsingleton _ default]
  simp [hdef, hdefz]

@[simp]
lemma partialTraceChannel_zero {N d : ℕ} (ω : Finset (Fin N)) :
    partialTraceChannel ω (0 : SpinChainOp N d) = 0 := by
  apply ext_chainKet
  intro x z
  rw [matrixElem_partialTraceChannel]
  split_ifs <;> simp

@[simp]
lemma partialTraceChannel_add {N d : ℕ} (ω : Finset (Fin N)) (A B : SpinChainOp N d) :
    partialTraceChannel ω (A + B) = partialTraceChannel ω A + partialTraceChannel ω B := by
  apply ext_chainKet
  intro x z
  rw [add_apply, inner_add_right, matrixElem_partialTraceChannel, matrixElem_partialTraceChannel,
    matrixElem_partialTraceChannel]
  split_ifs
  · simp [inner_add_right, Finset.sum_add_distrib, mul_add]
  · simp

@[simp]
lemma partialTraceChannel_neg {N d : ℕ} (ω : Finset (Fin N)) (A : SpinChainOp N d) :
    partialTraceChannel ω (-A) = -partialTraceChannel ω A := by
  apply ext_chainKet
  intro x z
  rw [neg_apply, inner_neg_right, matrixElem_partialTraceChannel, matrixElem_partialTraceChannel]
  split_ifs <;> simp

@[simp]
lemma partialTraceChannel_sub {N d : ℕ} (ω : Finset (Fin N)) (A B : SpinChainOp N d) :
    partialTraceChannel ω (A - B) = partialTraceChannel ω A - partialTraceChannel ω B := by
  rw [sub_eq_add_neg, partialTraceChannel_add, partialTraceChannel_neg, ← sub_eq_add_neg]

@[simp]
lemma partialTraceChannel_smul {N d : ℕ} (ω : Finset (Fin N)) (c : ℂ) (A : SpinChainOp N d) :
    partialTraceChannel ω (c • A) = c • partialTraceChannel ω A := by
  apply ext_chainKet
  intro x z
  rw [smul_apply, inner_smul_right, matrixElem_partialTraceChannel, matrixElem_partialTraceChannel]
  split_ifs
  · simp only [smul_apply, inner_smul_right, ← Finset.mul_sum]
    ring
  · simp

/-- `partialTraceChannel ω` promoted to a continuous $\mathbb{C}$-linear superoperator. -/
@[expose] noncomputable def partialTraceCLM {N d : ℕ} (ω : Finset (Fin N)) :
    SpinChainOp N d →L[ℂ] SpinChainOp N d :=
  let L : SpinChainOp N d →ₗ[ℂ] SpinChainOp N d :=
    { toFun := partialTraceChannel ω
      map_add' := partialTraceChannel_add ω
      map_smul' := partialTraceChannel_smul ω }
  { L with cont := L.continuous_of_finiteDimensional }

@[simp, grind =]
lemma partialTraceCLM_apply {N d : ℕ} (ω : Finset (Fin N)) (A : SpinChainOp N d) :
    partialTraceCLM ω A = partialTraceChannel ω A :=
  rfl

/-- Complementary region projection superoperator $\mathcal{P}_\omega(A) := A - \Phi_\omega(A)$,
retaining precisely those terms of $A$ acting non-trivially inside $\omega$. -/
@[expose] noncomputable def projSuperop {N d : ℕ} (ω : Finset (Fin N))
    (A : SpinChainOp N d) : SpinChainOp N d :=
  A - partialTraceChannel ω A

lemma projSuperop_def {N d : ℕ} (ω : Finset (Fin N)) (A : SpinChainOp N d) :
    projSuperop ω A = A - partialTraceChannel ω A :=
  rfl

@[simp]
lemma projSuperop_zero {N d : ℕ} (ω : Finset (Fin N)) :
    projSuperop ω (0 : SpinChainOp N d) = 0 := by
  simp [projSuperop]

@[simp]
lemma projSuperop_add {N d : ℕ} (ω : Finset (Fin N)) (A B : SpinChainOp N d) :
    projSuperop ω (A + B) = projSuperop ω A + projSuperop ω B := by
  simp only [projSuperop, partialTraceChannel_add]
  abel

@[simp]
lemma projSuperop_neg {N d : ℕ} (ω : Finset (Fin N)) (A : SpinChainOp N d) :
    projSuperop ω (-A) = -projSuperop ω A := by
  simp only [projSuperop, partialTraceChannel_neg]
  abel

@[simp]
lemma projSuperop_sub {N d : ℕ} (ω : Finset (Fin N)) (A B : SpinChainOp N d) :
    projSuperop ω (A - B) = projSuperop ω A - projSuperop ω B := by
  simp only [projSuperop, partialTraceChannel_sub]
  abel

@[simp]
lemma projSuperop_smul {N d : ℕ} (ω : Finset (Fin N)) (c : ℂ) (A : SpinChainOp N d) :
    projSuperop ω (c • A) = c • projSuperop ω A := by
  simp only [projSuperop, partialTraceChannel_smul, smul_sub]

/-- `projSuperop ω` promoted to a continuous $\mathbb{C}$-linear superoperator. -/
@[expose] noncomputable def projCLM {N d : ℕ} (ω : Finset (Fin N)) :
    SpinChainOp N d →L[ℂ] SpinChainOp N d :=
  let L : SpinChainOp N d →ₗ[ℂ] SpinChainOp N d :=
    { toFun := projSuperop ω
      map_add' := projSuperop_add ω
      map_smul' := projSuperop_smul ω }
  { L with cont := L.continuous_of_finiteDimensional }

@[simp, grind =]
lemma projCLM_apply {N d : ℕ} (ω : Finset (Fin N)) (A : SpinChainOp N d) :
    projCLM ω A = projSuperop ω A :=
  rfl

section TwirlAndNorm

private lemma rootOfUnity_sum_eq {d : ℕ} [NeZero d] (a b : Fin d) :
    (∑ k : ZMod d,
      Complex.exp (2 * Real.pi * Complex.I *
        (((k.val * a.val : ℕ) : ℝ) / (d : ℝ))) *
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I *
        (((k.val * b.val : ℕ) : ℝ) / (d : ℝ))))) =
      if a = b then (d : ℂ) else 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  let m : ℤ := (a.val : ℤ) - (b.val : ℤ)
  let r : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / (d : ℝ)))
  have hterm : ∀ k : ZMod d,
      Complex.exp (2 * Real.pi * Complex.I * (((k.val * a.val : ℕ) : ℝ) / (d : ℝ))) *
        starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I *
          (((k.val * b.val : ℕ) : ℝ) / (d : ℝ)))) = r ^ k.val := by
    intro k
    have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I *
        (((k.val * b.val : ℕ) : ℝ) / (d : ℝ)))) =
        Complex.exp (- (2 * Real.pi * Complex.I *
          (((k.val * b.val : ℕ) : ℝ) / (d : ℝ)))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal, map_ofNat]
    rw [hconj, ← Complex.exp_add, ← Complex.exp_natCast_mul]
    congr 1
    simp only [m]
    push_cast
    ring
  simp_rw [hterm]
  rw [← (Fintype.sum_equiv (ZMod.finEquiv d) (fun k : Fin d ↦ r ^ (k : ℕ))
    (fun k : ZMod d ↦ r ^ k.val) (fun k ↦ by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
      rfl))]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ r ^ k)]
  by_cases hab : a = b
  · subst hab
    have hm0 : m = 0 := sub_self _
    have hr1 : r = 1 := by simp [r, hm0]
    rw [ite_eq_left rfl, hr1]
    simp
  · rw [ite_eq_right hab]
    have hr_ne : r ≠ 1 := by
      intro hr1
      rw [Complex.exp_eq_one_iff] at hr1
      obtain ⟨n, hn⟩ := hr1
      have hre := congr_arg Complex.im hn
      have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
      have hdiv : (m : ℝ) / (d : ℝ) = (n : ℝ) := by
        have hre' : (2 : ℝ) * Real.pi * ((m : ℝ) / (d : ℝ)) = (n : ℝ) * (2 * Real.pi) := by
          simpa [r, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im] using hre
        exact mul_left_cancel₀ hpi (hre'.trans (mul_comm (n : ℝ) _))
      have hint : m = n * (d : ℤ) := by
        have h2 : (m : ℝ) = ((n * (d : ℤ) : ℤ) : ℝ) := by
          push_cast
          exact (div_eq_iff hd_ne).1 hdiv
        exact Int.cast_injective h2
      have hlt1 : -(d : ℤ) < m := by simp only [m]; omega
      have hlt2 : m < (d : ℤ) := by simp only [m]; omega
      have hn0 : n = 0 := by nlinarith
      rw [hn0, zero_mul] at hint
      exact hab (Fin.ext (by simp only [m] at hint; omega))
    rw [geom_sum_eq hr_ne]
    have hrd : r ^ d = 1 := by
      rw [← Complex.exp_natCast_mul]
      have hexp : (d : ℂ) * (2 * Real.pi * Complex.I * ((m : ℝ) / (d : ℝ))) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        have hd_c : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
        push_cast
        field_simp [hd_c]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [hrd, sub_self, zero_div]

private lemma weylPhase_sum_eq {N d : ℕ} [NeZero d] (ω : Finset (Fin N)) (x z : Fin N → Fin d) :
    (∑ v : ω → ZMod d, weylPhase ω v x * starRingEnd ℂ (weylPhase ω v z)) =
      if ∀ i ∈ ω, x i = z i then (d : ℂ) ^ ω.card else 0 := by
  have hfactor : ∀ v : ω → ZMod d,
      weylPhase ω v x * starRingEnd ℂ (weylPhase ω v z) =
        ∏ i : ω,
          Complex.exp (2 * Real.pi * Complex.I *
            ((((v i).val * (x i.val).val : ℕ) : ℝ) / (d : ℝ))) *
          starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I *
            ((((v i).val * (z i.val).val : ℕ) : ℝ) / (d : ℝ)))) := by
    intro v
    rw [weylPhase_def, weylPhase_def]
    rw [← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I *
        (((∑ i : ω, (v i).val * (z i.val).val : ℕ) : ℝ) / (d : ℝ))) =
        2 * Real.pi * Complex.I *
          (-(((∑ i : ω, (v i).val * (z i.val).val : ℕ) : ℝ) / (d : ℝ))) := by
      simp [Complex.conj_ofReal, map_ofNat]
    rw [hconj, ← Complex.exp_add]
    have hexp_prod :
        Complex.exp (2 * Real.pi * Complex.I *
          (((∑ i : ω, (v i).val * (x i.val).val : ℕ) : ℝ) / (d : ℝ)) +
          2 * Real.pi * Complex.I *
          (-(((∑ i : ω, (v i).val * (z i.val).val : ℕ) : ℝ) / (d : ℝ)))) =
        ∏ i : ω,
          Complex.exp (2 * Real.pi * Complex.I *
            ((((v i).val * (x i.val).val : ℕ) : ℝ) / (d : ℝ)) +
            (-(2 * Real.pi * Complex.I *
            ((((v i).val * (z i.val).val : ℕ) : ℝ) / (d : ℝ))))) := by
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      simp only [Finset.sum_div, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        mul_neg]
    rw [hexp_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.exp_add, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_ofReal, map_ofNat]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun (i : ω) (c : ZMod d) ↦
    Complex.exp (2 * Real.pi * Complex.I * (((c.val * (x i.val).val : ℕ) : ℝ) / (d : ℝ))) *
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I *
        (((c.val * (z i.val).val : ℕ) : ℝ) / (d : ℝ)))))]
  simp_rw [rootOfUnity_sum_eq]
  by_cases hxz : ∀ i ∈ ω, x i = z i
  · rw [ite_eq_left hxz]
    have heq : ∀ i : ω, (if x i.val = z i.val then (d : ℂ) else 0) = (d : ℂ) :=
      fun i ↦ ite_eq_left (hxz i.val i.property)
    rw [Finset.prod_congr rfl fun i _ ↦ heq i, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
  · rw [ite_eq_right hxz]
    push Not at hxz
    obtain ⟨i₀, hi₀, hne⟩ := hxz
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨i₀, hi₀⟩ : ω)) (ite_eq_right hne)

/-- Representation of the partial-trace channel $\Phi_\omega(A)$ as the uniform twirl over the
discrete Weyl–Heisenberg unitary group on $\omega$ when `d ≠ 0`. -/
theorem partialTraceChannel_eq_weylTwirl {N d : ℕ} [NeZero d] (ω : Finset (Fin N))
    (A : SpinChainOp N d) :
    partialTraceChannel ω A =
      (((d : ℂ) ^ ω.card) ^ 2)⁻¹ •
        ∑ u : ω → ZMod d, ∑ v : ω → ZMod d,
          weylUnitary ω u v * A * (weylUnitary ω u v).adjoint := by
  have hd_ne : ((d : ℂ) ^ ω.card) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne d))
  apply ext_chainKet
  intro x z
  rw [matrixElem_partialTraceChannel, smul_apply, inner_smul_right]
  simp only [sum_apply, inner_sum]
  have hterm : ∀ u v : ω → ZMod d,
      ⟪chainKet x, (weylUnitary ω u v * A * (weylUnitary ω u v).adjoint) (chainKet z)⟫_ℂ =
        (weylPhase ω v x * starRingEnd ℂ (weylPhase ω v z)) *
          ⟪chainKet (weylShift ω u x), A (chainKet (weylShift ω u z))⟫_ℂ := by
    intro u v
    rw [mul_assoc, matrixElem_mul]
    rw [Finset.sum_eq_single (weylShift ω u x)]
    · rw [matrixElem_weylUnitary, ite_eq_left rfl, matrixElem_mul]
      rw [Finset.sum_eq_single (weylShift ω u z)]
      · rw [matrixElem_adjoint, matrixElem_weylUnitary, ite_eq_left rfl]
        ring
      · intro w' _ hw'
        rw [matrixElem_adjoint, matrixElem_weylUnitary, ite_eq_right (Ne.symm hw'), map_zero,
          mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro w _ hw
      rw [matrixElem_weylUnitary, ite_eq_right (Ne.symm hw), zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hterm]
  have hsum_v : ∀ u : ω → ZMod d,
      (∑ v : ω → ZMod d, (weylPhase ω v x * starRingEnd ℂ (weylPhase ω v z)) *
        ⟪chainKet (weylShift ω u x), A (chainKet (weylShift ω u z))⟫_ℂ) =
        (if ∀ i ∈ ω, x i = z i then (d : ℂ) ^ ω.card else 0) *
          ⟪chainKet (weylShift ω u x), A (chainKet (weylShift ω u z))⟫_ℂ := by
    intro u
    rw [← Finset.sum_mul, weylPhase_sum_eq]
  rw [Finset.sum_congr rfl fun u _ ↦ hsum_v u]
  by_cases hxz : ∀ i ∈ ω, x i = z i
  · rw [ite_eq_left hxz, ite_eq_left hxz, ← Finset.mul_sum]
    let e : (ω → ZMod d) ≃ (ω → Fin d) :=
      { toFun := fun u i ↦ weylShift ω u x i.val
        invFun := fun y i ↦ (y i : ZMod d) - (x i.val : ZMod d)
        left_inv := fun u ↦ by
          funext i
          simp [ZMod.natCast_val, ZMod.cast_id']
        right_inv := fun y ↦ by
          funext i
          apply Fin.ext
          simp [Nat.mod_eq_of_lt (y i).isLt] }
    have hshift_eq : ∀ u : ω → ZMod d,
        weylShift ω u x = spliceSubset ω (e u) x := by
      intro u
      funext i
      by_cases hi : i ∈ ω
      · simp [e, hi]
      · simp [hi]
    have hshift_eq_z : ∀ u : ω → ZMod d,
        weylShift ω u z = spliceSubset ω (e u) z := by
      intro u
      funext i
      by_cases hi : i ∈ ω
      · rw [weylShift_apply_of_mem ω u z hi, spliceSubset_of_mem ω (e u) z hi]
        apply Fin.ext
        simp [e, hxz i hi]
      · simp [hi]
    have hsum_y :
        (∑ u : ω → ZMod d,
          ⟪chainKet (weylShift ω u x), A (chainKet (weylShift ω u z))⟫_ℂ) =
        ∑ y : ω → Fin d,
          ⟪chainKet (spliceSubset ω y x), A (chainKet (spliceSubset ω y z))⟫_ℂ := by
      rw [Fintype.sum_equiv e
        (fun u ↦ ⟪chainKet (weylShift ω u x), A (chainKet (weylShift ω u z))⟫_ℂ)
        (fun y ↦ ⟪chainKet (spliceSubset ω y x), A (chainKet (spliceSubset ω y z))⟫_ℂ)]
      intro u
      rw [hshift_eq u, hshift_eq_z u]
    rw [hsum_y]
    field_simp [hd_ne]
  · rw [ite_eq_right hxz, ite_eq_right hxz]
    simp

/-- Helper bound: conjugating by a unitary operator preserves the operator norm. -/
lemma opNorm_unitary_conj {N d : ℕ} {U A : SpinChainOp N d}
    (h1 : U.adjoint * U = 1) (h2 : U * U.adjoint = 1) :
    ‖U * A * U.adjoint‖ = ‖A‖ := by
  have hsq_re : ∀ ψ : SpinChainSpace N d, (‖ψ‖ ^ 2 : ℂ) = ⟪ψ, ψ⟫_ℂ :=
    fun ψ ↦ (@inner_self_eq_norm_sq_to_K ℂ _ _ _ _ ψ).symm
  have hU_le : ‖U‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
    have hsq : ‖U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      have hc : (‖U ψ‖ ^ 2 : ℂ) = (‖ψ‖ ^ 2 : ℂ) := by
        rw [hsq_re, hsq_re, ← ContinuousLinearMap.adjoint_inner_left,
          ← mul_apply_eq_comp, h1, one_apply_eq_self]
      exact_mod_cast hc
    rw [one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq |>.le
  have hUa_le : ‖U.adjoint‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
    have hsq : ‖U.adjoint ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      have hc : (‖U.adjoint ψ‖ ^ 2 : ℂ) = (‖ψ‖ ^ 2 : ℂ) := by
        rw [hsq_re, hsq_re, ← ContinuousLinearMap.adjoint_inner_left,
          ContinuousLinearMap.adjoint_adjoint, ← mul_apply_eq_comp, h2,
          one_apply_eq_self]
      exact_mod_cast hc
    rw [one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq |>.le
  refine le_antisymm ?_ ?_
  · calc ‖U * A * U.adjoint‖
        ≤ ‖U * A‖ * ‖U.adjoint‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖A‖) * 1 := mul_le_mul (norm_mul_le _ _) hUa_le (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖A‖) * 1 := by gcongr
      _ = ‖A‖ := by ring
  · have hA : A = U.adjoint * (U * A * U.adjoint) * U := by
      calc A = (U.adjoint * U) * A * (U.adjoint * U) := by rw [h1, one_mul, mul_one]
        _ = U.adjoint * (U * A * U.adjoint) * U := by noncomm_ring
    conv_lhs => rw [hA]
    calc ‖U.adjoint * (U * A * U.adjoint) * U‖
        ≤ ‖U.adjoint * (U * A * U.adjoint)‖ * ‖U‖ := norm_mul_le _ _
      _ ≤ (‖U.adjoint‖ * ‖U * A * U.adjoint‖) * 1 :=
          mul_le_mul (norm_mul_le _ _) hU_le (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖U * A * U.adjoint‖) * 1 := by gcongr
      _ = ‖U * A * U.adjoint‖ := by ring

/-- Operator-norm contractivity of the partial-trace channel: `‖partialTraceChannel ω A‖ ≤ ‖A‖`. -/
theorem norm_partialTraceChannel_le {N d : ℕ} (ω : Finset (Fin N)) (A : SpinChainOp N d) :
    ‖partialTraceChannel ω A‖ ≤ ‖A‖ := by
  by_cases hd : d = 0
  · subst hd
    by_cases hω : ω = ∅
    · subst hω
      simp
    · obtain ⟨i₀, _⟩ := Finset.ne_empty_iff_nonempty.1 hω
      have hzero : partialTraceChannel ω A = 0 := by
        apply ext_chainKet
        intro x
        exact (x i₀).elim0
      rw [hzero, norm_zero]
      exact norm_nonneg A
  · have : NeZero d := ⟨hd⟩
    rw [partialTraceChannel_eq_weylTwirl, norm_smul, norm_inv, norm_pow, norm_pow,
      Complex.norm_natCast]
    have hsum : ‖∑ u : ω → ZMod d, ∑ v : ω → ZMod d,
        weylUnitary ω u v * A * (weylUnitary ω u v).adjoint‖ ≤
        ((d : ℝ) ^ ω.card) ^ 2 * ‖A‖ := by
      calc ‖∑ u : ω → ZMod d, ∑ v : ω → ZMod d,
            weylUnitary ω u v * A * (weylUnitary ω u v).adjoint‖
          ≤ ∑ u : ω → ZMod d, ‖∑ v : ω → ZMod d,
              weylUnitary ω u v * A * (weylUnitary ω u v).adjoint‖ := norm_sum_le _ _
        _ ≤ ∑ u : ω → ZMod d, ∑ v : ω → ZMod d,
              ‖weylUnitary ω u v * A * (weylUnitary ω u v).adjoint‖ :=
            Finset.sum_le_sum fun u _ ↦ norm_sum_le _ _
        _ = ∑ _u : ω → ZMod d, ∑ _v : ω → ZMod d, ‖A‖ := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            exact opNorm_unitary_conj (weylUnitary_adjoint_mul_self ω u v)
              (weylUnitary_mul_adjoint_self ω u v)
        _ = ((d : ℝ) ^ ω.card) ^ 2 * ‖A‖ := by
            simp [ZMod.card, sq, mul_assoc]
    have hd_pos : 0 < ((d : ℝ) ^ ω.card) ^ 2 := by positivity
    calc (((d : ℝ) ^ ω.card) ^ 2)⁻¹ * ‖∑ u : ω → ZMod d, ∑ v : ω → ZMod d,
            weylUnitary ω u v * A * (weylUnitary ω u v).adjoint‖
        ≤ (((d : ℝ) ^ ω.card) ^ 2)⁻¹ * (((d : ℝ) ^ ω.card) ^ 2 * ‖A‖) := by gcongr
      _ = ‖A‖ := inv_mul_cancel_left₀ hd_pos.ne' ‖A‖

/-- Operator-norm bound for the support projection superoperator: `‖projSuperop ω A‖ ≤ 2 * ‖A‖`. -/
theorem norm_projSuperop_le {N d : ℕ} (ω : Finset (Fin N)) (A : SpinChainOp N d) :
    ‖projSuperop ω A‖ ≤ 2 * ‖A‖ := by
  calc ‖projSuperop ω A‖ = ‖A - partialTraceChannel ω A‖ := rfl
    _ ≤ ‖A‖ + ‖partialTraceChannel ω A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ + ‖A‖ := add_le_add le_rfl (norm_partialTraceChannel_le ω A)
    _ = 2 * ‖A‖ := two_mul ‖A‖ |>.symm

end TwirlAndNorm

section SupportAlgebra

/-- The partial-trace channel $\Phi_\omega(A)$ is supported on the complement $\omega^c$. -/
theorem isSupportedOn_partialTraceChannel {N d : ℕ} (ω : Finset (Fin N)) (A : SpinChainOp N d) :
    IsSupportedOn (Finset.univ \ ω) (partialTraceChannel ω A) := by
  refine ⟨fun x z h ↦ ?_, fun x z x' z' hx hz hxz hx'z' ↦ ?_⟩
  · rw [matrixElem_partialTraceChannel, ite_eq_right]
    intro hall
    refine h fun i hi ↦ hall i ?_
    by_contra hiω
    exact hi (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hiω⟩)
  · have hxz' : ∀ i ∈ ω, x i = z i :=
      fun i hi ↦ hxz i (fun hm ↦ (Finset.mem_sdiff.1 hm).2 hi)
    have hx'z'' : ∀ i ∈ ω, x' i = z' i :=
      fun i hi ↦ hx'z' i (fun hm ↦ (Finset.mem_sdiff.1 hm).2 hi)
    rw [matrixElem_partialTraceChannel, matrixElem_partialTraceChannel, ite_eq_left hx'z'',
      ite_eq_left hxz']
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hx_eq : spliceSubset ω y x' = spliceSubset ω y x := by
      funext i
      by_cases hi : i ∈ ω
      · simp [hi]
      · simp [hi, hx i (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩)]
    have hz_eq : spliceSubset ω y z' = spliceSubset ω y z := by
      funext i
      by_cases hi : i ∈ ω
      · simp [hi]
      · simp [hi, hz i (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩)]
    rw [hx_eq, hz_eq]

/-- If $A$ is supported on $S$ and $S$ is disjoint from $\omega$, then $\Phi_\omega(A) = A$. -/
theorem partialTraceChannel_eq_self_of_disjoint {N d : ℕ} {ω S : Finset (Fin N)}
    (hdisj : Disjoint ω S) {A : SpinChainOp N d} (hA : IsSupportedOn S A) :
    partialTraceChannel ω A = A := by
  apply ext_chainKet
  intro x z
  rw [matrixElem_partialTraceChannel]
  by_cases hS : ∀ i ∉ S, x i = z i
  · have hxz : ∀ i ∈ ω, x i = z i :=
      fun i hi ↦ hS i (Finset.disjoint_left.1 hdisj hi)
    rw [ite_eq_left hxz]
    by_cases hd : d = 0
    · subst hd
      by_cases hω : ω = ∅
      · subst hω
        have hx : spliceSubset ∅ (default : ↥(∅ : Finset (Fin N)) → Fin 0) x = x :=
          funext fun i ↦ (x i).elim0
        have hz : spliceSubset ∅ (default : ↥(∅ : Finset (Fin N)) → Fin 0) z = z :=
          funext fun i ↦ (z i).elim0
        simp [hx, hz]
      · obtain ⟨i₀, _⟩ := Finset.ne_empty_iff_nonempty.1 hω
        exact (x i₀).elim0
    · have : NeZero d := ⟨hd⟩
      have hterm : ∀ y : ω → Fin d,
          ⟪chainKet (spliceSubset ω y x), A (chainKet (spliceSubset ω y z))⟫_ℂ =
            ⟪chainKet x, A (chainKet z)⟫_ℂ := by
        intro y
        refine hA.2 x z (spliceSubset ω y x) (spliceSubset ω y z) ?_ ?_ hS ?_
        · intro i hi
          exact spliceSubset_of_notMem ω y x (Finset.disjoint_right.1 hdisj hi)
        · intro i hi
          exact spliceSubset_of_notMem ω y z (Finset.disjoint_right.1 hdisj hi)
        · intro i hi
          by_cases hiω : i ∈ ω
          · simp [hiω]
          · simp [hiω, hS i hi]
      simp_rw [hterm]
      have hd_ne : ((d : ℂ) ^ ω.card) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr hd)
      simp [hd_ne]
  · rw [hA.1 x z hS]
    split_ifs with hxz
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ ↦ hA.1 _ _ ?_)
      intro hall
      apply hS
      intro i hi
      by_cases hiω : i ∈ ω
      · exact hxz i hiω
      · simpa [hiω] using hall i hi
    · rfl

/-- If $A$ is supported on $S$ and $\omega \cap S = \emptyset$, then $\mathcal{P}_\omega(A) = 0$. -/
theorem projSuperop_eq_zero_of_disjoint {N d : ℕ} {ω S : Finset (Fin N)}
    (hdisj : Disjoint ω S) {A : SpinChainOp N d} (hA : IsSupportedOn S A) :
    projSuperop ω A = 0 := by
  rw [projSuperop, partialTraceChannel_eq_self_of_disjoint hdisj hA, sub_self]

/-- If $B$ is supported on $S \subseteq \omega$, then $\mathcal{P}_\omega$ commutes with taking the
commutator with $B$: `⁅B, projSuperop ω A⁆ = ⁅B, A⁆`. -/
theorem lie_projSuperop_of_subset {N d : ℕ} {ω S : Finset (Fin N)} (hSω : S ⊆ ω)
    {B : SpinChainOp N d} (hB : IsSupportedOn S B) (A : SpinChainOp N d) :
    ⁅B, projSuperop ω A⁆ = ⁅B, A⁆ := by
  have hdisj : Disjoint S (Finset.univ \ ω) :=
    disjoint_sdiff_self_right.mono_left hSω
  have hzero : ⁅B, partialTraceChannel ω A⁆ = 0 :=
    hB.lie_eq_zero_of_disjoint hdisj (isSupportedOn_partialTraceChannel ω A)
  change B * (A - partialTraceChannel ω A) - (A - partialTraceChannel ω A) * B = B * A - A * B
  have hzero' : B * partialTraceChannel ω A - partialTraceChannel ω A * B = 0 := hzero
  rw [mul_sub, sub_mul]
  calc B * A - B * partialTraceChannel ω A - (A * B - partialTraceChannel ω A * B)
      = (B * A - A * B) - (B * partialTraceChannel ω A - partialTraceChannel ω A * B) := by
        noncomm_ring
    _ = B * A - A * B := by rw [hzero', sub_zero]

/-- If $B$ is supported on $S \subseteq \omega$, then `⁅projSuperop ω A, B⁆ = ⁅A, B⁆`. -/
theorem projSuperop_lie_of_subset {N d : ℕ} {ω S : Finset (Fin N)} (hSω : S ⊆ ω)
    {B : SpinChainOp N d} (hB : IsSupportedOn S B) (A : SpinChainOp N d) :
    ⁅projSuperop ω A, B⁆ = ⁅A, B⁆ := by
  have h := lie_projSuperop_of_subset hSω hB A
  change projSuperop ω A * B - B * projSuperop ω A = A * B - B * A
  have h' : B * projSuperop ω A - projSuperop ω A * B = B * A - A * B := h
  calc projSuperop ω A * B - B * projSuperop ω A
      = -(B * projSuperop ω A - projSuperop ω A * B) := by noncomm_ring
    _ = -(B * A - A * B) := by rw [h']
    _ = A * B - B * A := by noncomm_ring

/-- If $\omega \subseteq \omega'$, then $\Phi_\omega(\Phi_{\omega'}(A)) = \Phi_{\omega'}(A)$. -/
theorem partialTraceChannel_partialTraceChannel_of_subset {N d : ℕ} {ω ω' : Finset (Fin N)}
    (hω : ω ⊆ ω') (A : SpinChainOp N d) :
    partialTraceChannel ω (partialTraceChannel ω' A) = partialTraceChannel ω' A := by
  have hdisj : Disjoint ω (Finset.univ \ ω') :=
    disjoint_sdiff_self_right.mono_left hω
  exact partialTraceChannel_eq_self_of_disjoint hdisj (isSupportedOn_partialTraceChannel ω' A)

/-- If $\omega \subseteq \omega'$, then
$\mathcal{P}_\omega(\mathcal{P}_{\omega'}(A)) = \mathcal{P}_\omega(A)$. -/
theorem projSuperop_projSuperop_of_subset {N d : ℕ} {ω ω' : Finset (Fin N)}
    (hω : ω ⊆ ω') (A : SpinChainOp N d) :
    projSuperop ω (projSuperop ω' A) = projSuperop ω A := by
  rw [projSuperop_def ω' A, projSuperop_sub, projSuperop_def ω (partialTraceChannel ω' A),
    partialTraceChannel_partialTraceChannel_of_subset hω A, sub_self, sub_zero]

@[simp]
lemma partialTraceChannel_one {N d : ℕ} (ω : Finset (Fin N)) :
    partialTraceChannel ω (1 : SpinChainOp N d) = 1 :=
  partialTraceChannel_eq_self_of_disjoint (Finset.disjoint_empty_right ω) (isSupportedOn_one ∅)

@[simp]
lemma projSuperop_one {N d : ℕ} (ω : Finset (Fin N)) :
    projSuperop ω (1 : SpinChainOp N d) = 0 := by
  rw [projSuperop_def, partialTraceChannel_one, sub_self]

@[simp]
lemma projSuperop_idem {N d : ℕ} (ω : Finset (Fin N)) (A : SpinChainOp N d) :
    projSuperop ω (projSuperop ω A) = projSuperop ω A :=
  projSuperop_projSuperop_of_subset Finset.Subset.rfl A

private def spliceSubsetEquiv {N d : ℕ} (ω : Finset (Fin N)) :
    (Fin N → Fin d) ≃ (ω → Fin d) × ({i : Fin N // i ∉ ω} → Fin d) where
  toFun w := (fun i ↦ w i.val, fun i ↦ w i.val)
  invFun p i := if h : i ∈ ω then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv w := by
    ext i
    by_cases hi : i ∈ ω <;> simp [hi]
  right_inv p := by
    ext ⟨i, hi⟩ <;> simp [hi]

private lemma spliceSubsetEquiv_symm_eq_spliceSubset {N d : ℕ} (ω : Finset (Fin N))
    (y : ω → Fin d) (x : Fin N → Fin d) :
    (spliceSubsetEquiv ω).symm (y, fun i : {i : Fin N // i ∉ ω} ↦ x i.val) =
      spliceSubset ω y x := by
  funext i
  by_cases hi : i ∈ ω <;> simp [spliceSubsetEquiv, hi]

private lemma partialTraceChannel_unitary_conj_of_disjoint {N d : ℕ} {ω S : Finset (Fin N)}
    (hdisj : Disjoint S ω) {U : SpinChainOp N d} (hU : IsSupportedOn S U)
    (A : SpinChainOp N d) :
    partialTraceChannel ω (U * A * U.adjoint) = U * partialTraceChannel ω A * U.adjoint := by
  by_cases hd : d = 0
  · subst hd
    by_cases hω : ω = ∅
    · subst hω
      simp
    · obtain ⟨i₀, _⟩ := Finset.ne_empty_iff_nonempty.1 hω
      apply ext_chainKet
      intro x
      exact (x i₀).elim0
  · have : NeZero d := ⟨hd⟩
    rw [partialTraceChannel_eq_weylTwirl ω (U * A * U.adjoint),
      partialTraceChannel_eq_weylTwirl ω A, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hW : IsSupportedOn ω (weylUnitary ω u v) := isSupportedOn_weylUnitary ω u v
    have hcomm1 : weylUnitary ω u v * U = U * weylUnitary ω u v :=
      hW.commute_of_disjoint hdisj.symm hU
    have hcomm2 : U.adjoint * (weylUnitary ω u v).adjoint =
        (weylUnitary ω u v).adjoint * U.adjoint :=
      hU.adjoint.commute_of_disjoint hdisj hW.adjoint
    calc weylUnitary ω u v * (U * A * U.adjoint) * (weylUnitary ω u v).adjoint
        = (weylUnitary ω u v * U) * A * (U.adjoint * (weylUnitary ω u v).adjoint) := by
          noncomm_ring
      _ = (U * weylUnitary ω u v) * A * ((weylUnitary ω u v).adjoint * U.adjoint) := by
          rw [hcomm1, hcomm2]
      _ = U * (weylUnitary ω u v * A * (weylUnitary ω u v).adjoint) * U.adjoint := by
          noncomm_ring

private lemma partialTraceChannel_unitary_conj_of_subset {N d : ℕ} {ω S : Finset (Fin N)}
    (hSω : S ⊆ ω) {U : SpinChainOp N d} (hU : IsSupportedOn S U)
    (h1 : U.adjoint * U = 1) (h2 : U * U.adjoint = 1) (A : SpinChainOp N d) :
    partialTraceChannel ω (U * A * U.adjoint) = U * partialTraceChannel ω A * U.adjoint := by
  have hUω : IsSupportedOn ω U := hU.mono hSω
  have hUaω : IsSupportedOn ω U.adjoint := hUω.adjoint
  have htrace : partialTraceChannel ω (U * A * U.adjoint) = partialTraceChannel ω A := by
    apply ext_chainKet
    intro x z
    rw [matrixElem_partialTraceChannel, matrixElem_partialTraceChannel]
    by_cases hxz : ∀ i ∈ ω, x i = z i
    · rw [ite_eq_left hxz, ite_eq_left hxz]
      congr 1
      have hterm : ∀ y : ω → Fin d,
          ⟪chainKet (spliceSubset ω y x),
            (U * A * U.adjoint) (chainKet (spliceSubset ω y z))⟫_ℂ =
          ∑ y₁ : ω → Fin d, ∑ y₂ : ω → Fin d,
            ⟪chainKet (spliceSubset ω y₁ x), A (chainKet (spliceSubset ω y₂ z))⟫_ℂ *
              (⟪chainKet (spliceSubset ω y₂ z), U.adjoint (chainKet (spliceSubset ω y z))⟫_ℂ *
                ⟪chainKet (spliceSubset ω y x), U (chainKet (spliceSubset ω y₁ x))⟫_ℂ) := by
        intro y
        rw [mul_assoc, matrixElem_mul,
          Fintype.sum_equiv (spliceSubsetEquiv ω) _
            (fun p : (ω → Fin d) × ({i : Fin N // i ∉ ω} → Fin d) ↦
              ⟪chainKet (spliceSubset ω y x), U (chainKet ((spliceSubsetEquiv ω).symm p))⟫_ℂ *
                ⟪chainKet ((spliceSubsetEquiv ω).symm p),
                  (A * U.adjoint) (chainKet (spliceSubset ω y z))⟫_ℂ)
            (fun _ ↦ by simp),
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        rw [Finset.sum_eq_single (fun i : {i : Fin N // i ∉ ω} ↦ x i.val)]
        · rw [spliceSubsetEquiv_symm_eq_spliceSubset, matrixElem_mul,
            Fintype.sum_equiv (spliceSubsetEquiv ω) _
              (fun p : (ω → Fin d) × ({i : Fin N // i ∉ ω} → Fin d) ↦
                ⟪chainKet (spliceSubset ω y₁ x),
                  A (chainKet ((spliceSubsetEquiv ω).symm p))⟫_ℂ *
                ⟪chainKet ((spliceSubsetEquiv ω).symm p),
                  U.adjoint (chainKet (spliceSubset ω y z))⟫_ℂ)
              (fun _ ↦ by simp),
            Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
          rw [Finset.sum_eq_single (fun i : {i : Fin N // i ∉ ω} ↦ z i.val)]
          · rw [spliceSubsetEquiv_symm_eq_spliceSubset]
            ring
          · intro u₂ _ hu₂
            have hne : ¬ (∀ i ∉ ω, (spliceSubsetEquiv ω).symm (y₂, u₂) i =
                spliceSubset ω y z i) := by
              intro hall
              apply hu₂
              funext ⟨i, hi⟩
              have hval := hall i hi
              simpa [spliceSubsetEquiv, hi] using hval
            rw [hUaω.1 _ _ hne, mul_zero]
          · intro hmem
            exact (hmem (Finset.mem_univ _)).elim
        · intro u₁ _ hu₁
          have hne : ¬ (∀ i ∉ ω, spliceSubset ω y x i =
              (spliceSubsetEquiv ω).symm (y₁, u₁) i) := by
            intro hall
            apply hu₁
            funext ⟨i, hi⟩
            have hval := hall i hi
            simpa [spliceSubsetEquiv, hi] using hval.symm
          rw [hUω.1 _ _ hne, zero_mul]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hcomm2 :
          (∑ y₁ : ω → Fin d, ∑ y : ω → Fin d, ∑ y₂ : ω → Fin d,
            ⟪chainKet (spliceSubset ω y₁ x), A (chainKet (spliceSubset ω y₂ z))⟫_ℂ *
              (⟪chainKet (spliceSubset ω y₂ z), U.adjoint (chainKet (spliceSubset ω y z))⟫_ℂ *
                ⟪chainKet (spliceSubset ω y x), U (chainKet (spliceSubset ω y₁ x))⟫_ℂ)) =
          ∑ y₁ : ω → Fin d, ∑ y₂ : ω → Fin d,
            ⟪chainKet (spliceSubset ω y₁ x), A (chainKet (spliceSubset ω y₂ z))⟫_ℂ *
              ∑ y : ω → Fin d,
                ⟪chainKet (spliceSubset ω y₂ z), U.adjoint (chainKet (spliceSubset ω y z))⟫_ℂ *
                  ⟪chainKet (spliceSubset ω y x), U (chainKet (spliceSubset ω y₁ x))⟫_ℂ := by
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hcomm2]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [Finset.sum_eq_single y₁]
      · have hunit :
            (∑ y : ω → Fin d,
              ⟪chainKet (spliceSubset ω y₁ z), U.adjoint (chainKet (spliceSubset ω y z))⟫_ℂ *
                ⟪chainKet (spliceSubset ω y x), U (chainKet (spliceSubset ω y₁ x))⟫_ℂ) = 1 := by
          have hin : ∀ y : ω → Fin d,
              ⟪chainKet (spliceSubset ω y₁ z), U.adjoint (chainKet (spliceSubset ω y z))⟫_ℂ =
              ⟪chainKet (spliceSubset ω y₁ x), U.adjoint (chainKet (spliceSubset ω y x))⟫_ℂ := by
            intro y
            refine hUaω.2 (spliceSubset ω y₁ x) (spliceSubset ω y x)
              (spliceSubset ω y₁ z) (spliceSubset ω y z) ?_ ?_ ?_ ?_
            · intro i hi; simp [hi]
            · intro i hi; simp [hi]
            · intro i hi; simp [hi]
            · intro i hi; simp [hi]
          simp_rw [hin]
          have hfull :
              (∑ y : ω → Fin d,
                ⟪chainKet (spliceSubset ω y₁ x), U.adjoint (chainKet (spliceSubset ω y x))⟫_ℂ *
                  ⟪chainKet (spliceSubset ω y x), U (chainKet (spliceSubset ω y₁ x))⟫_ℂ) =
              ∑ w : Fin N → Fin d,
                ⟪chainKet (spliceSubset ω y₁ x), U.adjoint (chainKet w)⟫_ℂ *
                  ⟪chainKet w, U (chainKet (spliceSubset ω y₁ x))⟫_ℂ := by
            symm
            rw [Fintype.sum_equiv (spliceSubsetEquiv ω) _
              (fun p : (ω → Fin d) × ({i : Fin N // i ∉ ω} → Fin d) ↦
                ⟪chainKet (spliceSubset ω y₁ x),
                  U.adjoint (chainKet ((spliceSubsetEquiv ω).symm p))⟫_ℂ *
                ⟪chainKet ((spliceSubsetEquiv ω).symm p),
                  U (chainKet (spliceSubset ω y₁ x))⟫_ℂ)
              (fun _ ↦ by simp), Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_eq_single (fun i : {i : Fin N // i ∉ ω} ↦ x i.val)]
            · rw [spliceSubsetEquiv_symm_eq_spliceSubset]
            · intro u _ hu
              have hne : ¬ (∀ i ∉ ω, spliceSubset ω y₁ x i =
                  (spliceSubsetEquiv ω).symm (y, u) i) := by
                intro hall
                apply hu
                funext ⟨i, hi⟩
                simpa [spliceSubsetEquiv, hi] using (hall i hi).symm
              rw [hUaω.1 _ _ hne, zero_mul]
            · intro hmem
              exact (hmem (Finset.mem_univ _)).elim
          rw [hfull, ← matrixElem_mul, h1, one_apply_eq_self, inner_chainKet_chainKet,
            ite_eq_left rfl]
        rw [hunit, mul_one]
      · intro y₂ _ hy₂
        have hzero :
            (∑ y : ω → Fin d,
              ⟪chainKet (spliceSubset ω y₂ z), U.adjoint (chainKet (spliceSubset ω y z))⟫_ℂ *
                ⟪chainKet (spliceSubset ω y x), U (chainKet (spliceSubset ω y₁ x))⟫_ℂ) = 0 := by
          have hin : ∀ y : ω → Fin d,
              ⟪chainKet (spliceSubset ω y₂ z), U.adjoint (chainKet (spliceSubset ω y z))⟫_ℂ =
              ⟪chainKet (spliceSubset ω y₂ x), U.adjoint (chainKet (spliceSubset ω y x))⟫_ℂ := by
            intro y
            refine hUaω.2 (spliceSubset ω y₂ x) (spliceSubset ω y x)
              (spliceSubset ω y₂ z) (spliceSubset ω y z) ?_ ?_ ?_ ?_
            · intro i hi; simp [hi]
            · intro i hi; simp [hi]
            · intro i hi; simp [hi]
            · intro i hi; simp [hi]
          simp_rw [hin]
          have hfull :
              (∑ y : ω → Fin d,
                ⟪chainKet (spliceSubset ω y₂ x), U.adjoint (chainKet (spliceSubset ω y x))⟫_ℂ *
                  ⟪chainKet (spliceSubset ω y x), U (chainKet (spliceSubset ω y₁ x))⟫_ℂ) =
              ∑ w : Fin N → Fin d,
                ⟪chainKet (spliceSubset ω y₂ x), U.adjoint (chainKet w)⟫_ℂ *
                  ⟪chainKet w, U (chainKet (spliceSubset ω y₁ x))⟫_ℂ := by
            symm
            rw [Fintype.sum_equiv (spliceSubsetEquiv ω) _
              (fun p : (ω → Fin d) × ({i : Fin N // i ∉ ω} → Fin d) ↦
                ⟪chainKet (spliceSubset ω y₂ x),
                  U.adjoint (chainKet ((spliceSubsetEquiv ω).symm p))⟫_ℂ *
                ⟪chainKet ((spliceSubsetEquiv ω).symm p),
                  U (chainKet (spliceSubset ω y₁ x))⟫_ℂ)
              (fun _ ↦ by simp), Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_eq_single (fun i : {i : Fin N // i ∉ ω} ↦ x i.val)]
            · rw [spliceSubsetEquiv_symm_eq_spliceSubset]
            · intro u _ hu
              have hne : ¬ (∀ i ∉ ω, spliceSubset ω y₂ x i =
                  (spliceSubsetEquiv ω).symm (y, u) i) := by
                intro hall
                apply hu
                funext ⟨i, hi⟩
                simpa [spliceSubsetEquiv, hi] using (hall i hi).symm
              rw [hUaω.1 _ _ hne, zero_mul]
            · intro hmem
              exact (hmem (Finset.mem_univ _)).elim
          have hcfg_ne : spliceSubset ω y₂ x ≠ spliceSubset ω y₁ x := by
            intro heq
            apply hy₂
            funext ⟨i, hi⟩
            simpa [hi] using congr_fun heq i
          rw [hfull, ← matrixElem_mul, h1, one_apply_eq_self, inner_chainKet_chainKet,
            ite_eq_right hcfg_ne]
        rw [hzero, mul_zero]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · rw [ite_eq_right hxz, ite_eq_right hxz]
  have hcomm : U * partialTraceChannel ω A = partialTraceChannel ω A * U :=
    hUω.commute_of_disjoint disjoint_sdiff_self_right (isSupportedOn_partialTraceChannel ω A)
  rw [htrace, hcomm, mul_assoc, h2, mul_one]

/-- Conjugation by a unitary $U$ supported either inside $\omega$ ($S \subseteq \omega$) or
outside $\omega$ ($S \cap \omega = \emptyset$) commutes with $\mathcal{P}_\omega$. -/
theorem projSuperop_unitary_conj {N d : ℕ} {ω S : Finset (Fin N)}
    (hω : S ⊆ ω ∨ Disjoint S ω) {U : SpinChainOp N d} (hU : IsSupportedOn S U)
    (h1 : U.adjoint * U = 1) (h2 : U * U.adjoint = 1) (A : SpinChainOp N d) :
    projSuperop ω (U * A * U.adjoint) = U * projSuperop ω A * U.adjoint := by
  have hphi : partialTraceChannel ω (U * A * U.adjoint) =
      U * partialTraceChannel ω A * U.adjoint := by
    rcases hω with hSω | hdisj
    · exact partialTraceChannel_unitary_conj_of_subset hSω hU h1 h2 A
    · exact partialTraceChannel_unitary_conj_of_disjoint hdisj hU A
  rw [projSuperop_def, hphi, projSuperop_def]
  noncomm_ring

/-- Operator-norm invariance of $\mathcal{P}_\omega$ under unitary conjugation supported inside
$\omega$ or outside $\omega$. -/
theorem norm_projSuperop_unitary_conj {N d : ℕ} {ω S : Finset (Fin N)}
    (hω : S ⊆ ω ∨ Disjoint S ω) {U : SpinChainOp N d} (hU : IsSupportedOn S U)
    (h1 : U.adjoint * U = 1) (h2 : U * U.adjoint = 1) (A : SpinChainOp N d) :
    ‖projSuperop ω (U * A * U.adjoint)‖ = ‖projSuperop ω A‖ := by
  rw [projSuperop_unitary_conj hω hU h1 h2 A, opNorm_unitary_conj h1 h2]

/-- Conjugation by any finite product of unitaries $V = \prod_{r=1}^m U_r$, each supported either
inside $\omega$ or outside $\omega$, commutes with $\mathcal{P}_\omega$. -/
theorem projSuperop_prod_unitary_conj {N d : ℕ} (ω : Finset (Fin N))
    (L : List (SpinChainOp N d))
    (hL : ∀ U ∈ L, ∃ S : Finset (Fin N),
      (S ⊆ ω ∨ Disjoint S ω) ∧ IsSupportedOn S U ∧ U.adjoint * U = 1 ∧ U * U.adjoint = 1)
    (A : SpinChainOp N d) :
    projSuperop ω (L.prod * A * L.prod.adjoint) = L.prod * projSuperop ω A * L.prod.adjoint := by
  induction L with
  | nil =>
    have hone : (1 : SpinChainOp N d).adjoint = 1 := ContinuousLinearMap.adjoint_id
    simp [hone]
  | cons U L ih =>
    rcases hL U List.mem_cons_self with ⟨S, hω, hU, h1, h2⟩
    have hL' : ∀ V ∈ L, ∃ S' : Finset (Fin N),
        (S' ⊆ ω ∨ Disjoint S' ω) ∧ IsSupportedOn S' V ∧ V.adjoint * V = 1 ∧ V * V.adjoint = 1 :=
      fun V hV ↦ hL V (List.mem_cons_of_mem U hV)
    have hadj : (U :: L).prod.adjoint = L.prod.adjoint * U.adjoint := by
      rw [List.prod_cons]
      exact ContinuousLinearMap.adjoint_comp U L.prod
    rw [hadj, List.prod_cons]
    have hmul : (U * L.prod) * A * (L.prod.adjoint * U.adjoint) =
        U * (L.prod * A * L.prod.adjoint) * U.adjoint := by
      noncomm_ring
    have hmul2 : (U * L.prod) * projSuperop ω A * (L.prod.adjoint * U.adjoint) =
        U * (L.prod * projSuperop ω A * L.prod.adjoint) * U.adjoint := by
      noncomm_ring
    rw [hmul, hmul2, projSuperop_unitary_conj hω hU h1 h2, ih hL']

/-- Operator-norm invariance of $\mathcal{P}_\omega$ under any finite product of unitaries, each
supported either inside $\omega$ or outside $\omega$. -/
theorem norm_projSuperop_prod_unitary_conj {N d : ℕ} (ω : Finset (Fin N))
    (L : List (SpinChainOp N d))
    (hL : ∀ U ∈ L, ∃ S : Finset (Fin N),
      (S ⊆ ω ∨ Disjoint S ω) ∧ IsSupportedOn S U ∧ U.adjoint * U = 1 ∧ U * U.adjoint = 1)
    (A : SpinChainOp N d) :
    ‖projSuperop ω (L.prod * A * L.prod.adjoint)‖ = ‖projSuperop ω A‖ := by
  rw [projSuperop_prod_unitary_conj ω L hL A]
  induction L with
  | nil =>
    have hone : (1 : SpinChainOp N d).adjoint = 1 := ContinuousLinearMap.adjoint_id
    simp [hone]
  | cons U L ih =>
    rcases hL U List.mem_cons_self with ⟨_, _, _, h1, h2⟩
    have hL' : ∀ V ∈ L, ∃ S' : Finset (Fin N),
        (S' ⊆ ω ∨ Disjoint S' ω) ∧ IsSupportedOn S' V ∧ V.adjoint * V = 1 ∧ V * V.adjoint = 1 :=
      fun V hV ↦ hL V (List.mem_cons_of_mem U hV)
    have hadj : (U :: L).prod.adjoint = L.prod.adjoint * U.adjoint := by
      rw [List.prod_cons]
      exact ContinuousLinearMap.adjoint_comp U L.prod
    rw [hadj, List.prod_cons]
    have hmul : (U * L.prod) * projSuperop ω A * (L.prod.adjoint * U.adjoint) =
        U * (L.prod * projSuperop ω A * L.prod.adjoint) * U.adjoint := by
      noncomm_ring
    rw [hmul, opNorm_unitary_conj h1 h2, ih hL']

/-- Support on $S$ is preserved by differentiation along real time paths. -/
lemma IsSupportedOn.hasDerivAt {N d : ℕ} {S : Finset (Fin N)} {F : ℝ → SpinChainOp N d}
    {F' : SpinChainOp N d} {t : ℝ} (hd : HasDerivAt F F' t)
    (hF : ∀ s : ℝ, IsSupportedOn S (F s)) : IsSupportedOn S F' := by
  have htend : Filter.Tendsto (fun h : ℝ ↦ (h⁻¹ : ℂ) • (F (t + h) - F t))
      (nhdsWithin 0 {0}ᶜ) (nhds F') := by
    have h1 : Filter.Tendsto (fun h : ℝ ↦ h⁻¹ • (F (t + h) - F t))
        (nhdsWithin 0 {0}ᶜ) (nhds F') := by
      simpa [slope, sub_add_cancel_left] using hasDerivAt_iff_tendsto_slope_zero.1 hd
    refine h1.congr fun h ↦ ?_
    rw [← Complex.coe_smul]
    simp
  refine (isClosed_isSupportedOn S).mem_of_tendsto htend (Filter.Eventually.of_forall fun h ↦ ?_)
  exact ((hF (t + h)).sub (hF t)).smul (h⁻¹ : ℂ)

/-- Support on $S$ is preserved by interval integration of continuous operator paths. -/
lemma IsSupportedOn.intervalIntegral {N d : ℕ} {S : Finset (Fin N)}
    {F : ℝ → SpinChainOp N d} (hcont : Continuous F)
    (hF : ∀ s : ℝ, IsSupportedOn S (F s)) (a b : ℝ) :
    IsSupportedOn S (∫ s in a..b, F s) := by
  have hint : IntervalIntegrable F MeasureTheory.volume a b := hcont.intervalIntegrable a b
  let elem : (Fin N → Fin d) → (Fin N → Fin d) → SpinChainOp N d →L[ℝ] ℂ :=
    fun x z ↦
      { toFun := fun A ↦ ⟪chainKet x, A (chainKet z)⟫_ℂ
        map_add' := fun A B ↦ by simp [inner_add_right]
        map_smul' := fun r A ↦ by
          change ⟪chainKet x, (r • A) (chainKet z)⟫_ℂ = r • ⟪chainKet x, A (chainKet z)⟫_ℂ
          rw [FunLike.coe_smul, Pi.smul_apply, ← Complex.coe_smul, inner_smul_right,
            Complex.real_smul]
        cont := continuous_const.inner ((ContinuousLinearMap.apply ℂ _ (chainKet z)).continuous) }
  have helem : ∀ x z, ⟪chainKet x, (∫ s in a..b, F s) (chainKet z)⟫_ℂ =
      ∫ s in a..b, ⟪chainKet x, F s (chainKet z)⟫_ℂ :=
    fun x z ↦ ((elem x z).intervalIntegral_comp_comm hint).symm
  refine ⟨fun x z h ↦ ?_, fun x z x' z' hx hz hxz hx'z' ↦ ?_⟩
  · rw [helem x z]
    have hzero : (fun s ↦ ⟪chainKet x, F s (chainKet z)⟫_ℂ) = fun _ ↦ 0 :=
      funext fun s ↦ (hF s).1 x z h
    rw [hzero, intervalIntegral.integral_zero]
  · rw [helem x' z', helem x z]
    have hfun : (fun s ↦ ⟪chainKet x', F s (chainKet z')⟫_ℂ) =
        fun s ↦ ⟪chainKet x, F s (chainKet z)⟫_ℂ :=
      funext fun s ↦ (hF s).2 x z x' z' hx hz hxz hx'z'
    rw [hfun]

end SupportAlgebra

end PartialTraceAndProj

end PaperLib.QuantumInformation

