/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import PaperLib.Dynamics.Flow.GraphlikeEmbedding
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Veronese Polynomial Embeddings and Polynomial Taming of Submanifolds

Finite-dimensional Veronese / symmetric-tensor polynomial embeddings
$\Delta^m \colon \mathbb{R}^d \hookrightarrow P^m((\mathbb{R}^d)^*)$ and the polynomial-taming
criterion for graphlike embeddings and global super-linearization of smooth flows.

Given dimensions $d, m \in \mathbb{N}$, the space $P^m((\mathbb{R}^d)^*) \cong
\bigoplus_{r=0}^m \mathrm{Sym}^r(\mathbb{R}^d)$ is modeled in the symmetric-tensor basis indexed
by multi-indices $\alpha \in \mathbb{N}^d$ with $\sum_i \alpha_i \le m$. The Veronese map
$\Delta^m(v)_\alpha = \prod_i v_i^{\alpha_i}$ for $1 \le |\alpha| \le m$ (and $0$ for
$\alpha = 0$) is a $C^\infty$ smooth embedding whenever $1 \le m$, and intertwines every linear
flow $e^{tA}$ on $\mathbb{R}^d$ with the linear flow $e^{t\, d\rho_m(A)}$ induced by the
polynomial Lie derivative on $P^m((\mathbb{R}^d)^*)$. A map $f \colon U \to \mathbb{R}^d$ on an
open subset $U \subseteq \mathbb{R}^k$ has a Veronese lift $\Delta^m \circ f$ admitting a
transverse linear slice if and only if $f$ is polynomially tamed in degree $m$; when $p \circ f$
is a global bijection and local diffeomorphism, $f$ lifts to a global super-linearizing embedding
of a smoothly conjugate flow.

## Main definitions

* `Dynamics.Flow.MultiIndexDegLE`: multi-indices `α : Fin d → ℕ` with total degree `∑ i, α i ≤ m`.
* `Dynamics.Flow.SymPolySpace`: real coordinate space `P^m((ℝ^d)^*)` indexed by
  `MultiIndexDegLE d m`.
* `Dynamics.Flow.veroneseDelta`: the polynomial Veronese map
  `Δ^m : (Fin d → ℝ) → SymPolySpace d m`.
* `Dynamics.Flow.polyLieDeriv`, `Dynamics.Flow.polyLieDerivSubmodule`: the infinitesimal Lie
  derivative on `MvPolynomial (Fin d) ℝ` induced by a linear generator `A` and its restriction to
  polynomials of total degree `≤ m`.
* `Dynamics.Flow.veroneseGenerator`: the induced linear infinitesimal generator `dρ_m(A)` on
  `SymPolySpace d m`.
* `Dynamics.Flow.evalPolyTuple`, `Dynamics.Flow.IsPolynomiallyTamed`: evaluation of a `k`-tuple
  of multivariate polynomials and the polynomial-taming predicate in degree `m`.

## Main results

* `Dynamics.Flow.contDiff_veroneseDelta`, `Dynamics.Flow.isSmoothEmbedding_veroneseDelta`:
  `veroneseDelta d m` is `C^∞` for all `d, m`, and is a `C^∞` smooth embedding whenever `1 ≤ m`.
* `Dynamics.Flow.polyLieDeriv_mem_restrictTotalDegree`: `polyLieDeriv A` preserves the subspace
  of polynomials of total degree `≤ m`.
* `Dynamics.Flow.isEquivariantFlow_veroneseDelta`: `veroneseDelta d m` is equivariant from
  `linearFlow A` to `linearFlow (veroneseGenerator A m)`.
* `Dynamics.Flow.isPolynomiallyTamed_iff_exists_transverseLinearSlice_veroneseDelta`: equivalence
  between polynomial taming of `f` in degree `m` and existence of a transverse linear slice for
  `veroneseDelta d m ∘ f`.
* `Dynamics.Flow.exists_globalSmoothConjugacy_globalSuperLinearizing_of_isPolynomiallyTamed`:
  global super-linearization of a smoothly conjugate flow on `ℝ^k` from a bijective
  polynomial-taming tuple.

## References

* Y. Lan and I. Mezić, *Linearization in the large of nonlinear systems and Koopman operator
  spectrum*, Physica D: Nonlinear Phenomena **242** (2013), no. 1, 42–53.
  DOI: `10.1016/j.physd.2012.08.017`.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics, vol. 218,
  Springer, New York, 2012. DOI: `10.1007/978-1-4419-9982-5`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, Cambridge,
  2012. DOI: `10.1017/cbo9781139020411`.
* Philip Arathoon, Matthew D. Kvalheim, *Koopman Embedding and Super-Linearization
  Counterexamples with Isolated Equilibria*, arXiv:2306.15126 (2023) (source licensed under CC
  BY 4.0).

## Tags

Veronese embedding, polynomial taming, Koopman linearization, super-linearizing embedding,
transverse linear slice, smooth flow
-/

public section

open Filter Set Topology
open scoped Manifold ContDiff BigOperators

namespace Dynamics.Flow

/-! ### 1. Multi-indices of bounded degree and the symmetric-tensor polynomial space -/

section VeroneseSpace

/-- Multi-indices `α : Fin d → ℕ` of total degree `∑ i, α i ≤ m`. -/
abbrev MultiIndexDegLE (d m : ℕ) : Type :=
  {α : Fin d → ℕ // ∑ i : Fin d, α i ≤ m}

/-- Equivalence between `MultiIndexDegLE d m` and bounded-coordinate tuples in `Fin (m + 1)`. -/
def multiIndexDegLEEquivFin (d m : ℕ) :
    MultiIndexDegLE d m ≃ {α : Fin d → Fin (m + 1) // ∑ i : Fin d, (α i).val ≤ m} where
  toFun α :=
    ⟨fun i ↦ ⟨α.val i, Nat.lt_succ_of_le (le_trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) α.property)⟩, α.property⟩
  invFun β := ⟨fun i ↦ (β.val i).val, β.property⟩
  left_inv α := by ext i; rfl
  right_inv β := by ext i; rfl

noncomputable instance instFintypeMultiIndexDegLE (d m : ℕ) :
    Fintype (MultiIndexDegLE d m) :=
  Fintype.ofEquiv _ (multiIndexDegLEEquivFin d m).symm

/-- Real vector space `P^m((ℝ^d)^*) ≅ ⨁_{r=0}^m Sym^r(ℝ^d)` in the symmetric-tensor basis
indexed by `MultiIndexDegLE d m` (dimension `(d + m).choose m`). -/
abbrev SymPolySpace (d m : ℕ) : Type :=
  Fin (Fintype.card (MultiIndexDegLE d m)) → ℝ

/-- Decode a basis coordinate index `j` of `SymPolySpace d m` into its multi-index. -/
@[expose] noncomputable def idxToMulti {d m : ℕ}
    (j : Fin (Fintype.card (MultiIndexDegLE d m))) : MultiIndexDegLE d m :=
  (Fintype.equivFin (MultiIndexDegLE d m)).symm j

/-- Encode a multi-index of degree `≤ m` into its basis coordinate index in `SymPolySpace d m`. -/
@[expose] noncomputable def multiToIdx {d m : ℕ}
    (α : MultiIndexDegLE d m) : Fin (Fintype.card (MultiIndexDegLE d m)) :=
  Fintype.equivFin (MultiIndexDegLE d m) α

/-- The polynomial Veronese embedding `Δ^m : (Fin d → ℝ) → SymPolySpace d m` sending `v` to the
symmetric tensor `v + v^{⊙ 2} + ⋯ + v^{⊙ m}` (vanishing at the constant-degree index `α = 0`). -/
@[expose] noncomputable def veroneseDelta (d m : ℕ) (v : Fin d → ℝ) : SymPolySpace d m :=
  fun j ↦
    let α := idxToMulti j
    if ∑ i : Fin d, α.val i = 0 then 0 else ∏ i : Fin d, v i ^ α.val i

@[simp]
theorem veroneseDelta_apply (d m : ℕ) (v : Fin d → ℝ)
    (j : Fin (Fintype.card (MultiIndexDegLE d m))) :
    veroneseDelta d m v j =
      if ∑ i : Fin d, (idxToMulti j).val i = 0 then 0
      else ∏ i : Fin d, v i ^ (idxToMulti j).val i :=
  rfl

@[simp]
theorem veroneseDelta_zero (d m : ℕ) : veroneseDelta d m 0 = 0 := by
  ext j
  simp only [veroneseDelta_apply, Pi.zero_apply]
  split_ifs with h0
  · rfl
  · have hex : ∃ i : Fin d, (idxToMulti j).val i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h0 (Finset.sum_eq_zero fun i _ ↦ hall i)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)

/-- `veroneseDelta d m` is `C^∞` for all `d, m : ℕ`. -/
theorem contDiff_veroneseDelta (d m : ℕ) : ContDiff ℝ ∞ (veroneseDelta d m) := by
  refine contDiff_pi.mpr fun j ↦ ?_
  dsimp only [veroneseDelta]
  by_cases h0 : ∑ i : Fin d, (idxToMulti j).val i = 0
  · simp only [h0, ↓reduceIte]
    exact contDiff_const
  · simp only [h0, ↓reduceIte]
    refine contDiff_prod fun i _ ↦ ?_
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).contDiff.pow
      ((idxToMulti j).val i)

private def unitMultiIndex (d m : ℕ) (hm : 1 ≤ m) (i : Fin d) : MultiIndexDegLE d m :=
  ⟨Pi.single i 1, by simp [hm]⟩

private noncomputable def veroneseLinearProj {d m : ℕ} (hm : 1 ≤ m) :
    SymPolySpace d m →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w i ↦ w (multiToIdx (unitMultiIndex d m hm i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma veroneseLinearProj_veroneseDelta {d m : ℕ} (hm : 1 ≤ m) (v : Fin d → ℝ) :
    veroneseLinearProj hm (veroneseDelta d m v) = v := by
  ext i
  have hidx : idxToMulti (multiToIdx (unitMultiIndex d m hm i)) = unitMultiIndex d m hm i :=
    Equiv.symm_apply_apply _ _
  have hsum : ∑ j : Fin d, (unitMultiIndex d m hm i).val j = 1 := by
    simp [unitMultiIndex]
  simp only [veroneseLinearProj, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, veroneseDelta_apply, hidx, hsum, one_ne_zero, ↓reduceIte]
  simp only [unitMultiIndex]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- For `1 ≤ m`, `veroneseDelta d m : (Fin d → ℝ) → SymPolySpace d m` is a `C^∞` smooth
embedding. -/
theorem isSmoothEmbedding_veroneseDelta {d m : ℕ} (hm : 1 ≤ m) :
    IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, SymPolySpace d m) (veroneseDelta d m) := by
  refine isSmoothEmbedding_of_contDiff (contDiff_veroneseDelta d m)
    (fun v w₁ w₂ hw ↦ ?_)
    (Topology.IsEmbedding.of_leftInverse (veroneseLinearProj_veroneseDelta hm)
      (veroneseLinearProj hm).continuous (contDiff_veroneseDelta d m).continuous)
  have hcomp : fderiv ℝ ((veroneseLinearProj hm) ∘ veroneseDelta d m) v =
      ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
    have hfun : ((veroneseLinearProj hm) ∘ veroneseDelta d m) = id :=
      funext (veroneseLinearProj_veroneseDelta hm)
    rw [hfun]
    exact fderiv_id
  have hchain := fderiv_comp v (veroneseLinearProj hm).differentiableAt
    ((contDiff_veroneseDelta d m).differentiable (by simp)).differentiableAt
  rw [(veroneseLinearProj hm).fderiv] at hchain
  have hid : ∀ w, ((veroneseLinearProj hm).comp (fderiv ℝ (veroneseDelta d m) v)) w = w :=
    fun w ↦ by rw [← hchain, hcomp, ContinuousLinearMap.id_apply]
  rw [← hid w₁, ← hid w₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hw]

end VeroneseSpace

/-! ### 2. Equivariance of `veroneseDelta` under linear flows -/

section VeroneseEquivariance

private lemma clm_apply_eq_sum_single {n k : ℕ} (L : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ))
    (v : Fin n → ℝ) (i : Fin k) :
    L v i = ∑ j : Fin n, L (Pi.single j 1) i * v j := by
  have hv : v = ∑ j : Fin n, v j • Pi.single j 1 := by
    ext r
    simp [Pi.single_apply]
  conv_lhs => rw [hv, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [map_smul, mul_comm]

/-- Infinitesimal Lie derivative operator on polynomials induced by a linear generator `A` on
`Fin d → ℝ`. -/
@[expose] noncomputable def polyLieDeriv {d : ℕ} (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d,
    (LinearMap.mulLeft ℝ
      (∑ j : Fin d, MvPolynomial.C (A (Pi.single j 1) i) * MvPolynomial.X j)).comp
      (MvPolynomial.pderiv i).toLinearMap

private lemma eval_polyLieDeriv {d : ℕ} (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (p : MvPolynomial (Fin d) ℝ) (v : Fin d → ℝ) :
    MvPolynomial.eval v (polyLieDeriv A p) =
      ∑ i : Fin d, A v i * MvPolynomial.eval v (MvPolynomial.pderiv i p) := by
  simp only [polyLieDeriv, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Derivation.coeFn_coe, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [clm_apply_eq_sum_single A v i]

private lemma hasDerivAt_eval_linearFlow {d : ℕ} (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (v : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ) (s : ℝ) :
    HasDerivAt (fun t ↦ MvPolynomial.eval (linearFlow A t v) p)
      (MvPolynomial.eval (linearFlow A s v) (polyLieDeriv A p)) s := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, polyLieDeriv, LinearMap.sum_apply, LinearMap.comp_apply,
      Derivation.coeFn_coe, MvPolynomial.pderiv_C, map_zero, Finset.sum_const_zero]
    exact hasDerivAt_const s a
  | add p q ihp ihq =>
    simp only [map_add]
    exact ihp.add ihq
  | mul_X p n ihp =>
    have hxn : HasDerivAt (fun t ↦ linearFlow A t v n) (A (linearFlow A s v) n) s := by
      have hfd : HasFDerivAt (fun x (i : Fin d) ↦ linearFlow A x v i)
          (ContinuousLinearMap.pi fun i ↦
            ContinuousLinearMap.toSpanSingleton ℝ (A (linearFlow A s v) i)) s := by
        convert (hasDerivAt_linearFlow A v s).hasFDerivAt using 1
        ext j
        simp
      simpa using (hasFDerivAt_pi.mp hfd n).hasDerivAt
    have hmul : HasDerivAt (fun t ↦ MvPolynomial.eval (linearFlow A t v) (p * MvPolynomial.X n))
        (MvPolynomial.eval (linearFlow A s v) (polyLieDeriv A p) * linearFlow A s v n +
          MvPolynomial.eval (linearFlow A s v) p * A (linearFlow A s v) n) s := by
      have hprod := ihp.mul hxn
      convert hprod using 1
      funext t
      simp [map_mul, MvPolynomial.eval_X]
    convert hmul using 1
    rw [eval_polyLieDeriv, eval_polyLieDeriv]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
      MvPolynomial.eval_X, Pi.single_apply, apply_ite (MvPolynomial.eval (linearFlow A s v)),
      map_one, map_zero, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [Finset.sum_eq_single n]
      · simp [mul_comm]
      · intro i _ hin
        simp [hin.symm]
      · intro hn
        exact absurd (Finset.mem_univ n) hn

private lemma finsupp_degree_eq_sum {d : ℕ} (s : Fin d →₀ ℕ) :
    s.degree = ∑ i : Fin d, s i :=
  Finset.sum_subset (Finset.subset_univ s.support)
    (fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi)

/-- `polyLieDeriv A` preserves the subspace of polynomials of total degree `≤ m`. -/
lemma polyLieDeriv_mem_restrictTotalDegree {d m : ℕ}
    (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m) :
    polyLieDeriv A p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m := by
  rw [MvPolynomial.restrictTotalDegree_eq_span] at hp ⊢
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hp
  rintro _ ⟨s, hs, rfl⟩
  simp only [polyLieDeriv, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Derivation.coeFn_coe, MvPolynomial.pderiv_monomial, one_mul]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hsi : s i = 0
  · simp [hsi]
  · simp only [Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    let s' : Fin d →₀ ℕ := s - Finsupp.single i 1 + Finsupp.single j 1
    have hmon : MvPolynomial.C (A (Pi.single j 1) i) * MvPolynomial.X j *
        MvPolynomial.monomial (s - Finsupp.single i 1) (s i : ℝ) =
        (A (Pi.single j 1) i * (s i : ℝ)) • MvPolynomial.monomial s' 1 := by
      change MvPolynomial.monomial 0 (A (Pi.single j 1) i) *
        MvPolynomial.monomial (Finsupp.single j 1) 1 *
        MvPolynomial.monomial (s - Finsupp.single i 1) (s i : ℝ) = _
      rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.smul_monomial, smul_eq_mul]
      simp [s', add_comm]
    rw [hmon]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨s', ?_, rfl⟩)
    change s'.degree ≤ m
    have hs' : s.degree ≤ m := hs
    rw [finsupp_degree_eq_sum] at hs' ⊢
    let s₁ : Fin d →₀ ℕ := s - Finsupp.single i 1
    have hsub_add : ∑ k : Fin d, s₁ k + 1 = ∑ k : Fin d, s k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ k ∈ Finset.univ.erase i, s₁ k = ∑ k ∈ Finset.univ.erase i, s k :=
        Finset.sum_congr rfl fun k hk ↦ by
          simp [s₁, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hk).1]
      rw [hrest]
      simp only [s₁, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    have hs'_eq : ∑ k : Fin d, s' k = ∑ k : Fin d, s k := by
      calc ∑ k : Fin d, s' k
          = ∑ k : Fin d, (s₁ k + Finsupp.single j 1 k) :=
            Finset.sum_congr rfl fun k _ ↦ rfl
        _ = ∑ k : Fin d, s₁ k + ∑ k : Fin d, Finsupp.single j 1 k :=
            Finset.sum_add_distrib
        _ = ∑ k : Fin d, s₁ k + 1 := by simp
        _ = ∑ k : Fin d, s k := hsub_add
    rw [hs'_eq]
    exact hs'

private lemma coeff_zero_polyLieDeriv {d : ℕ} (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (p : MvPolynomial (Fin d) ℝ) :
    (polyLieDeriv A p).coeff 0 = 0 := by
  simp only [polyLieDeriv, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Derivation.coeFn_coe, MvPolynomial.coeff_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have h0 : (MvPolynomial.X j * MvPolynomial.pderiv i p).coeff 0 = 0 := by
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have ha : x.1 = 0 := (add_eq_zero.mp (Finset.mem_antidiagonal.mp hx)).1
    rw [ha, MvPolynomial.coeff_X, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm,
      zero_mul]
  rw [mul_assoc, MvPolynomial.coeff_C_mul, h0, mul_zero]

/-- Restriction of `polyLieDeriv A` to polynomials of total degree `≤ m`. -/
@[expose] noncomputable def polyLieDerivSubmodule {d : ℕ} (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (m : ℕ) : MvPolynomial.restrictTotalDegree (Fin d) ℝ m →ₗ[ℝ]
      MvPolynomial.restrictTotalDegree (Fin d) ℝ m where
  toFun p := ⟨polyLieDeriv A p.val, polyLieDeriv_mem_restrictTotalDegree A p.property⟩
  map_add' p q := Subtype.ext (map_add _ p.val q.val)
  map_smul' c p := Subtype.ext (map_smul _ c p.val)

/-- Convert a bounded multi-index in `MultiIndexDegLE d m` to a bounded `Finsupp`. -/
noncomputable def multiIndexToFinsupp {d m : ℕ} (α : MultiIndexDegLE d m) :
    {s : Fin d →₀ ℕ // s.degree ≤ m} :=
  ⟨Finsupp.equivFunOnFinite.symm α.val, by
    rw [finsupp_degree_eq_sum]
    exact α.property⟩

/-- Convert a bounded `Finsupp` of degree `≤ m` to a multi-index in `MultiIndexDegLE d m`. -/
noncomputable def finsuppToMultiIndex {d m : ℕ} (s : {s : Fin d →₀ ℕ // s.degree ≤ m}) :
    MultiIndexDegLE d m :=
  ⟨Finsupp.equivFunOnFinite s.val, by
    change ∑ i : Fin d, s.val i ≤ m
    rw [← finsupp_degree_eq_sum]
    exact s.property⟩

/-- Equivalence between `{s : Fin d →₀ ℕ // s.degree ≤ m}` and `MultiIndexDegLE d m`. -/
noncomputable def degreeLeEquivMultiIndex (d m : ℕ) :
    {s : Fin d →₀ ℕ // s.degree ≤ m} ≃ MultiIndexDegLE d m where
  toFun := finsuppToMultiIndex
  invFun := multiIndexToFinsupp
  left_inv s := by ext i; rfl
  right_inv α := by ext i; rfl

private lemma multiIndexToFinsupp_finsuppToMultiIndex {d m : ℕ}
    (s : {s : Fin d →₀ ℕ // s.degree ≤ m}) :
    multiIndexToFinsupp (finsuppToMultiIndex s) = s :=
  (degreeLeEquivMultiIndex d m).left_inv s

private lemma multiIndexToFinsupp_apply {d m : ℕ} (α : MultiIndexDegLE d m) (i : Fin d) :
    (multiIndexToFinsupp α).val i = α.val i :=
  rfl

private lemma multiIndexToFinsupp_eq_zero_of_sum_eq_zero {d m : ℕ} {α : MultiIndexDegLE d m}
    (h0 : ∑ i : Fin d, α.val i = 0) :
    (multiIndexToFinsupp α).val = 0 := by
  ext i
  have hi0 : α.val i = 0 := Nat.eq_zero_of_le_zero
    (h0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  rw [multiIndexToFinsupp_apply, hi0, zero_apply]

private lemma eval_monomial_multiIndexToFinsupp {d m : ℕ} (v : Fin d → ℝ)
    (α : MultiIndexDegLE d m) (c : ℝ) :
    MvPolynomial.eval v (MvPolynomial.monomial (multiIndexToFinsupp α).val c) =
      c * ∏ i : Fin d, v i ^ α.val i := by
  rw [MvPolynomial.eval_monomial,
    Finsupp.prod_fintype (multiIndexToFinsupp α).val (fun i e ↦ v i ^ e) (fun _ ↦ pow_zero _)]
  rfl

private noncomputable instance instFintypeDegreeLe (d m : ℕ) :
    Fintype {s : Fin d →₀ ℕ // s.degree ≤ m} :=
  Fintype.ofEquiv (MultiIndexDegLE d m) (degreeLeEquivMultiIndex d m).symm

private lemma eq_sum_monomial_idxToMulti {d m : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m) :
    p = ∑ r : Fin (Fintype.card (MultiIndexDegLE d m)),
      MvPolynomial.monomial (multiIndexToFinsupp (idxToMulti r)).val
        (p.coeff (multiIndexToFinsupp (idxToMulti r)).val) := by
  let b := MvPolynomial.basisRestrictTotalDegree (Fin d) ℝ m
  have h1 : (⟨p, hp⟩ : MvPolynomial.restrictTotalDegree (Fin d) ℝ m) =
      ∑ s : {s : Fin d →₀ ℕ // s.degree ≤ m}, b.repr ⟨p, hp⟩ s • b s :=
    (b.sum_repr ⟨p, hp⟩).symm
  have hcoe : p = (∑ s : {s : Fin d →₀ ℕ // s.degree ≤ m}, b.repr ⟨p, hp⟩ s • b s).val :=
    congr_arg Subtype.val h1
  have h2 : p = ∑ s : {s : Fin d →₀ ℕ // s.degree ≤ m},
      MvPolynomial.monomial s.val (p.coeff s.val) := by
    conv_lhs => rw [hcoe]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change (b.repr ⟨p, hp⟩ s) • (b s : MvPolynomial (Fin d) ℝ) = _
    rw [MvPolynomial.coe_basisRestrictTotalDegree, MvPolynomial.smul_monomial,
      MvPolynomial.basisRestrictTotalDegree_repr_apply, smul_eq_mul, mul_one]
  let e : {s : Fin d →₀ ℕ // s.degree ≤ m} ≃ Fin (Fintype.card (MultiIndexDegLE d m)) :=
    (degreeLeEquivMultiIndex d m).trans (Fintype.equivFin (MultiIndexDegLE d m))
  rw [h2]
  refine Fintype.sum_equiv e _ _ fun s ↦ ?_
  have hinv : multiIndexToFinsupp (idxToMulti (e s)) = s := by
    change multiIndexToFinsupp ((Fintype.equivFin (MultiIndexDegLE d m)).symm
      (Fintype.equivFin (MultiIndexDegLE d m) (finsuppToMultiIndex s))) = s
    rw [Equiv.symm_apply_apply]
    exact multiIndexToFinsupp_finsuppToMultiIndex s
  rw [hinv, ← h2]

/-- The induced linear infinitesimal generator `dρ_m(A)` on `SymPolySpace d m` corresponding to a
linear generator `A` on `Fin d → ℝ`. -/
@[expose] noncomputable def veroneseGenerator {d : ℕ} (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (m : ℕ) :
    SymPolySpace d m →L[ℝ] SymPolySpace d m :=
  let b := MvPolynomial.basisRestrictTotalDegree (Fin d) ℝ m
  LinearMap.toContinuousLinearMap
    { toFun := fun w j ↦
        let α := idxToMulti j
        if ∑ i : Fin d, α.val i = 0 then 0 else
          ∑ r : Fin (Fintype.card (MultiIndexDegLE d m)),
            (b.repr (polyLieDerivSubmodule A m (b (multiIndexToFinsupp α)))
              (multiIndexToFinsupp (idxToMulti r))) * w r
      map_add' := fun w₁ w₂ ↦ by
        ext j
        simp only [Pi.add_apply]
        split_ifs with h0
        · simp
        · simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs with h0
        · simp
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring }

private lemma veroneseGenerator_veroneseDelta {d : ℕ} (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (m : ℕ) (u : Fin d → ℝ) :
    veroneseGenerator A m (veroneseDelta d m u) =
      fun j ↦ if ∑ i : Fin d, (idxToMulti j).val i = 0 then 0 else
        MvPolynomial.eval u (polyLieDeriv A
          (MvPolynomial.monomial (multiIndexToFinsupp (idxToMulti j)).val 1)) := by
  ext j
  dsimp only [veroneseGenerator, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  split_ifs with h0
  · rfl
  · let b := MvPolynomial.basisRestrictTotalDegree (Fin d) ℝ m
    let q := polyLieDerivSubmodule A m (b (multiIndexToFinsupp (idxToMulti j)))
    have hq_coe : (q : MvPolynomial (Fin d) ℝ) =
        polyLieDeriv A (MvPolynomial.monomial (multiIndexToFinsupp (idxToMulti j)).val 1) := by
      simp [q, polyLieDerivSubmodule, b, MvPolynomial.coe_basisRestrictTotalDegree]
    have hcoeff0 : (q : MvPolynomial (Fin d) ℝ).coeff 0 = 0 := by
      rw [hq_coe]
      exact coeff_zero_polyLieDeriv A _
    rw [← hq_coe, eq_sum_monomial_idxToMulti q.property, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [MvPolynomial.basisRestrictTotalDegree_repr_apply, eval_monomial_multiIndexToFinsupp,
      veroneseDelta_apply]
    by_cases hr0 : ∑ i : Fin d, (idxToMulti r).val i = 0
    · have hs0 : (multiIndexToFinsupp (idxToMulti r)).val = 0 :=
        multiIndexToFinsupp_eq_zero_of_sum_eq_zero hr0
      simp only [hr0, ↓reduceIte, mul_zero, hs0, hcoeff0, zero_mul]
    · simp only [hr0, ↓reduceIte]
      rfl

private lemma hasDerivAt_exp_smul_const {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (B : W →L[ℝ] W) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B)) (NormedSpace.exp (u • B) * B) u := by
  have h1 := hasDerivAt_exp_smul_const' B u
  convert h1 using 1
  exact ((Commute.refl B).smul_left u).exp_left.eq

/-- `veroneseDelta d m` is equivariant from `linearFlow A` on `Fin d → ℝ` to
`linearFlow (veroneseGenerator A m)` on `SymPolySpace d m`. -/
theorem isEquivariantFlow_veroneseDelta {d : ℕ} (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (m : ℕ) :
    IsEquivariantFlow (linearFlow A) (linearFlow (veroneseGenerator A m)) (veroneseDelta d m) := by
  intro t v
  let B := veroneseGenerator A m
  let γ : ℝ → SymPolySpace d m := fun s ↦ veroneseDelta d m (linearFlow A s v)
  -- Step 1: verify that `γ(s) = Δ^m(e^{sA} v)` satisfies the linear ODE `γ'(s) = B (γ s)`.
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (B (γ s)) s := by
    intro s
    have hpi : HasDerivAt (fun r j ↦ γ r j)
        ((ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.toSpanSingleton ℝ (B (γ s) j)) 1) s :=
      (hasFDerivAt_pi (φ := fun j r ↦ γ r j)
        (φ' := fun j ↦ ContinuousLinearMap.toSpanSingleton ℝ (B (γ s) j)).mpr fun j ↦ ?_).hasDerivAt
    · convert hpi using 1
      ext j
      simp
    · by_cases h0 : ∑ i : Fin d, (idxToMulti j).val i = 0
      · have hconst : (fun r ↦ γ r j) = fun _ ↦ (0 : ℝ) := by
          funext r
          simp only [γ, veroneseDelta_apply, h0, ↓reduceIte]
        have hB0 : B (γ s) j = 0 := by
          dsimp only [B, veroneseGenerator, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
            AddHom.coe_mk]
          simp only [h0, ↓reduceIte]
        rw [hconst, hB0]
        exact (hasDerivAt_const s 0).hasFDerivAt
      · have hfn : (fun r ↦ γ r j) = fun r ↦
            MvPolynomial.eval (linearFlow A r v)
              (MvPolynomial.monomial (multiIndexToFinsupp (idxToMulti j)).val 1) := by
          funext r
          simp only [γ, veroneseDelta_apply, h0, ↓reduceIte, eval_monomial_multiIndexToFinsupp,
            one_mul]
        have hBj : B (γ s) j = MvPolynomial.eval (linearFlow A s v)
            (polyLieDeriv A (MvPolynomial.monomial (multiIndexToFinsupp
                (idxToMulti j)).val 1)) := by
          have h := congr_fun (veroneseGenerator_veroneseDelta A m (linearFlow A s v)) j
          simpa [B, γ, h0] using h
        rw [hfn, hBj]
        exact (hasDerivAt_eval_linearFlow A v _ s).hasFDerivAt
  -- Step 2: differentiate `δ(s) = e^{(t - s) B} (γ s)` to conclude `δ(t) = δ(0)`.
  let δ : ℝ → SymPolySpace d m := fun s ↦ NormedSpace.exp ((t - s) • B) (γ s)
  have hδ_deriv : ∀ s : ℝ, HasDerivAt δ 0 s := by
    intro s
    have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hleft : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • B))
        (-(NormedSpace.exp ((t - s) • B) * B)) s := by
      have h1 := HasDerivAt.scomp (g₁ := fun u ↦ NormedSpace.exp (u • B))
        (h := fun u ↦ t - u) s (hasDerivAt_exp_smul_const B (t - s)) hsub
      convert h1 using 1
      · rfl
      · rw [neg_one_smul]
    have hfull := hleft.clm_apply (hγ_deriv s)
    convert hfull using 1
    simp only [neg_apply, mul_apply_eq_comp]
    abel
  have hδ0 : δ t = δ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hδ_deriv s).differentiableAt)
      (fun s ↦ (hδ_deriv s).deriv) t 0
  simp only [δ, sub_self, sub_zero, zero_smul, NormedSpace.exp_zero,
    one_apply_eq_self, γ, linearFlow_apply] at hδ0
  rw [linearFlow_apply, linearFlow_apply]
  exact hδ0.symm

end VeroneseEquivariance

/-! ### 3. Polynomial taming criterion and global super-linearization -/

section PolynomialTamingCriterion

/-- Evaluation of a `k`-tuple of multivariate polynomials `p : Fin k → MvPolynomial (Fin d) ℝ`
at a point `v : Fin d → ℝ`. -/
@[expose] noncomputable def evalPolyTuple {k d : ℕ} (p : Fin k → MvPolynomial (Fin d) ℝ)
    (v : Fin d → ℝ) : Fin k → ℝ :=
  fun j ↦ MvPolynomial.eval v (p j)

/-- A map `f : U → (Fin d → ℝ)` on an open subset `U ⊆ Fin k → ℝ` is **polynomially tamed** in
degree `m` if there exist `k` polynomials `p_0, ..., p_{k-1}` of total degree `≤ m` on `Fin d → ℝ`
such that `p ∘ f` is injective and a `C^∞` local diffeomorphism. When `f` is an injective smooth
immersion, this means each fiber of `p` meets `Im(f)` transversely in at most one point. -/
@[expose] def IsPolynomiallyTamed {k d : ℕ} (U : TopologicalSpace.Opens (Fin k → ℝ))
    (f : U → (Fin d → ℝ)) (m : ℕ) : Prop :=
  ∃ p : Fin k → MvPolynomial (Fin d) ℝ,
    (∀ j : Fin k, (p j).totalDegree ≤ m) ∧
    Function.Injective (evalPolyTuple p ∘ f) ∧
    IsLocalDiffeomorph 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ (evalPolyTuple p ∘ f)

private noncomputable def linearSliceOfPolyTuple {k d : ℕ} (m : ℕ)
    (p : Fin k → MvPolynomial (Fin d) ℝ) :
    SymPolySpace d m →L[ℝ] (Fin k → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w j ↦ ∑ r : Fin (Fintype.card (MultiIndexDegLE d m)),
        if ∑ i : Fin d, (idxToMulti r).val i = 0 then 0 else
          (p j).coeff (multiIndexToFinsupp (idxToMulti r)).val * w r
      map_add' := fun w₁ w₂ ↦ by
        ext j
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs <;> ring
      map_smul' := fun c w ↦ by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs <;> ring }

private lemma linearSliceOfPolyTuple_veroneseDelta {k d m : ℕ}
    {p : Fin k → MvPolynomial (Fin d) ℝ} (hp : ∀ j : Fin k, (p j).totalDegree ≤ m)
    (v : Fin d → ℝ) :
    linearSliceOfPolyTuple m p (veroneseDelta d m v) =
      fun j ↦ MvPolynomial.eval v (p j) - (p j).coeff 0 := by
  ext j
  dsimp only [linearSliceOfPolyTuple, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  have hmem : p j ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hp j)
  have heval : MvPolynomial.eval v (p j) =
      ∑ r : Fin (Fintype.card (MultiIndexDegLE d m)),
        (p j).coeff (multiIndexToFinsupp (idxToMulti r)).val *
          ∏ i : Fin d, v i ^ (idxToMulti r).val i := by
    conv_lhs => rw [eq_sum_monomial_idxToMulti hmem]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact eval_monomial_multiIndexToFinsupp v (idxToMulti r) _
  rw [heval]
  let α₀ : MultiIndexDegLE d m := ⟨0, by simp⟩
  let r₀ : Fin (Fintype.card (MultiIndexDegLE d m)) := multiToIdx α₀
  have hr₀_multi : idxToMulti r₀ = α₀ := Equiv.symm_apply_apply _ _
  have hr₀_sum : ∑ i : Fin d, (idxToMulti r₀).val i = 0 := by simp [hr₀_multi, α₀]
  have hr₀_uniq : ∀ r : Fin (Fintype.card (MultiIndexDegLE d m)),
      ∑ i : Fin d, (idxToMulti r).val i = 0 ↔ r = r₀ := by
    intro r
    constructor
    · intro h0
      have hα : idxToMulti r = α₀ := by
        ext i
        exact Nat.eq_zero_of_le_zero
          (h0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      exact (Fintype.equivFin (MultiIndexDegLE d m)).symm.injective (hα.trans hr₀_multi.symm)
    · rintro rfl; exact hr₀_sum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
  have hterm0_lhs : (if ∑ i : Fin d, (idxToMulti r₀).val i = 0 then (0 : ℝ) else
      (p j).coeff (multiIndexToFinsupp (idxToMulti r₀)).val * veroneseDelta d m v r₀) = 0 := by
    simp [hr₀_sum]
  have hterm0_rhs : (p j).coeff (multiIndexToFinsupp (idxToMulti r₀)).val *
      ∏ i : Fin d, v i ^ (idxToMulti r₀).val i = (p j).coeff 0 := by
    rw [multiIndexToFinsupp_eq_zero_of_sum_eq_zero hr₀_sum]
    simp [hr₀_multi, α₀]
  rw [hterm0_lhs, hterm0_rhs, zero_add, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hne : ∑ i : Fin d, (idxToMulti r).val i ≠ 0 := by
    rw [ne_eq, hr₀_uniq]
    exact (Finset.mem_erase.mp hr).1
  rw [veroneseDelta_apply]
  simp only [hne, ↓reduceIte]

private def translationDiffeomorph {k : ℕ} (c : Fin k → ℝ) :
    Diffeomorph 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) (Fin k → ℝ) (Fin k → ℝ) ∞ where
  toFun y := fun j ↦ y j - c j
  invFun y := fun j ↦ y j + c j
  left_inv y := by ext j; simp
  right_inv y := by ext j; simp
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_id.sub contDiff_const
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_id.add contDiff_const

private lemma linearSliceOfPolyTuple_comp_veroneseDelta {α : Type*} {k d m : ℕ}
    {p : Fin k → MvPolynomial (Fin d) ℝ} (hp : ∀ j : Fin k, (p j).totalDegree ≤ m)
    (f : α → (Fin d → ℝ)) :
    linearSliceOfPolyTuple m p ∘ (veroneseDelta d m ∘ f) =
      translationDiffeomorph (fun j ↦ (p j).coeff 0) ∘ (evalPolyTuple p ∘ f) :=
  funext fun x ↦ linearSliceOfPolyTuple_veroneseDelta hp (f x)

/-- For a map `f : U → (Fin d → ℝ)` on an open subset `U ⊆ Fin k → ℝ`, the Veronese lift
`veroneseDelta d m ∘ f : U → SymPolySpace d m` admits a transverse linear slice if and only if `f`
is polynomially tamed in degree `m`. -/
theorem isPolynomiallyTamed_iff_exists_transverseLinearSlice_veroneseDelta {k d m : ℕ}
    (U : TopologicalSpace.Opens (Fin k → ℝ)) (f : U → (Fin d → ℝ)) :
    IsPolynomiallyTamed U f m ↔
      ∃ π : SymPolySpace d m →L[ℝ] (Fin k → ℝ),
        IsTransverseLinearSlice U (veroneseDelta d m ∘ f) π := by
  constructor
  · rintro ⟨p, hp_deg, hp_inj, hp_loc⟩
    let π := linearSliceOfPolyTuple m p
    let τ := translationDiffeomorph (fun j ↦ (p j).coeff 0)
    have hcomp : π ∘ (veroneseDelta d m ∘ f) = τ ∘ (evalPolyTuple p ∘ f) :=
      linearSliceOfPolyTuple_comp_veroneseDelta hp_deg f
    refine ⟨π, ?_, ?_⟩
    · rw [hcomp]
      exact τ.injective.comp hp_inj
    · rw [hcomp]
      intro x
      exact (hp_loc x).comp (P := Fin k → ℝ) (K := 𝓘(ℝ, Fin k → ℝ))
        (τ.isLocalDiffeomorph ((evalPolyTuple p ∘ f) x))
  · rintro ⟨π, hπ_inj, hπ_loc⟩
    let p : Fin k → MvPolynomial (Fin d) ℝ := fun j ↦
      ∑ r : Fin (Fintype.card (MultiIndexDegLE d m)),
        if ∑ i : Fin d, (idxToMulti r).val i = 0 then 0 else
          MvPolynomial.monomial (multiIndexToFinsupp (idxToMulti r)).val (π (Pi.single r 1) j)
    have hcomp : evalPolyTuple p ∘ f = π ∘ (veroneseDelta d m ∘ f) := by
      funext x j
      simp only [Function.comp_apply, evalPolyTuple, p, map_sum]
      rw [clm_apply_eq_sum_single π (veroneseDelta d m (f x)) j]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [veroneseDelta_apply]
      split_ifs with h0
      · simp only [map_zero, mul_zero]
      · exact eval_monomial_multiIndexToFinsupp (f x) (idxToMulti r) _
    refine ⟨p, ?_, ?_, ?_⟩
    · intro j
      rw [← MvPolynomial.mem_restrictTotalDegree]
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      split_ifs
      · exact Submodule.zero_mem _
      · exact MvPolynomial.monomial_mem_restrictTotalDegree
          (multiIndexToFinsupp (idxToMulti r)).property _
    · rw [hcomp]
      exact hπ_inj
    · rw [hcomp]
      exact hπ_loc

/-- **Global super-linearization via polynomial taming**: if `f : (Fin k → ℝ) → (Fin d → ℝ)` is a
linearizing embedding of `(ℝ^k, Φ)` into `(ℝ^d, linearFlow A)`, `1 ≤ m`, and `p` is a `k`-tuple
of polynomials of total degree `≤ m` on `ℝ^d` such that `evalPolyTuple p ∘ f` is bijective and a
`C^∞` local diffeomorphism, then there exist a global `C^∞` diffeomorphism `h` of `Fin k → ℝ` and
a linear equivalence `T : SymPolySpace d m ≃L[ℝ] (Fin (k + r) → ℝ)` (where
`r = Fintype.card (MultiIndexDegLE d m) - k`) such that
`(T ∘ veroneseDelta d m ∘ f) ∘ h.symm` is a **global super-linearizing embedding** of
`(ℝ^k, h.conjSmoothFlow Φ)` into `Fin (k + r) → ℝ`. -/
theorem exists_globalSmoothConjugacy_globalSuperLinearizing_of_isPolynomiallyTamed
    {k d m : ℕ} (hm : 1 ≤ m) {Φ : _root_.Flow ℝ (Fin k → ℝ)}
    {A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {f : (Fin k → ℝ) → (Fin d → ℝ)}
    (hf : IsLinearizingEmbeddingIn 𝓘(ℝ, Fin k → ℝ) Φ A f)
    {p : Fin k → MvPolynomial (Fin d) ℝ}
    (hp_deg : ∀ j : Fin k, (p j).totalDegree ≤ m)
    (hp_bij : Function.Bijective (evalPolyTuple p ∘ f))
    (hp_loc : IsLocalDiffeomorph 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ (evalPolyTuple p ∘ f)) :
    ∃ (h : Diffeomorph 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) (Fin k → ℝ) (Fin k → ℝ) ∞)
      (T : SymPolySpace d m ≃L[ℝ] (Fin (k + (Fintype.card (MultiIndexDegLE d m) - k)) → ℝ)),
      IsGlobalSuperLinearizingEmbedding (h.conjSmoothFlow Φ)
        ((T ∘ veroneseDelta d m ∘ f) ∘ h.symm) := by
  -- Step 1: convert the polynomial tuple `p` into a bijective transverse linear slice `π`.
  let π := linearSliceOfPolyTuple m p
  let τ := translationDiffeomorph (fun j ↦ (p j).coeff 0)
  have hcomp : π ∘ (veroneseDelta d m ∘ f) = τ ∘ (evalPolyTuple p ∘ f) :=
    linearSliceOfPolyTuple_comp_veroneseDelta hp_deg f
  have hπ_bij : Function.Bijective (π ∘ (veroneseDelta d m ∘ f)) := by
    rw [hcomp]
    exact τ.bijective.comp hp_bij
  have hπ_loc : IsLocalDiffeomorph 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞
      (π ∘ (veroneseDelta d m ∘ f)) := by
    rw [hcomp]
    intro x
    exact (hp_loc x).comp (P := Fin k → ℝ) (K := 𝓘(ℝ, Fin k → ℝ))
      (τ.isLocalDiffeomorph ((evalPolyTuple p ∘ f) x))
  -- Step 2: identify `SymPolySpace d m ≃L[ℝ] (Fin (k + r) → ℝ)` using surjectivity of `π`.
  have hsurj : Function.Surjective π := fun y ↦
    let ⟨x, hx⟩ := hπ_bij.2 y
    ⟨veroneseDelta d m (f x), hx⟩
  have hcard_le : k ≤ Fintype.card (MultiIndexDegLE d m) := by
    have h1 := LinearMap.finrank_range_le (π : SymPolySpace d m →ₗ[ℝ] (Fin k → ℝ))
    have hr : LinearMap.range (π : SymPolySpace d m →ₗ[ℝ] (Fin k → ℝ)) = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    rw [hr, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin,
      Fintype.card_fin] at h1
    exact h1
  let r := Fintype.card (MultiIndexDegLE d m) - k
  have hdim_eq : Fintype.card (MultiIndexDegLE d m) = k + r := (Nat.add_sub_of_le hcard_le).symm
  let E : SymPolySpace d m ≃L[ℝ] (Fin (k + r) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdim_eq).symm).toContinuousLinearEquiv
  -- Step 3: transport the Veronese linearizing embedding and apply the transverse-slice theorem.
  let A_ver := veroneseGenerator A m
  let A_fin : (Fin (k + r) → ℝ) →L[ℝ] (Fin (k + r) → ℝ) :=
    (E.toContinuousLinearMap.comp A_ver).comp E.symm.toContinuousLinearMap
  have hlin_fin : IsLinearizingEmbeddingIn 𝓘(ℝ, Fin k → ℝ) Φ A_fin
      (E ∘ veroneseDelta d m ∘ f) := by
    refine ⟨E.toDiffeomorph.isSmoothEmbedding.comp
      ((isSmoothEmbedding_veroneseDelta hm).comp hf.1), ?_⟩
    have h1 : IsEquivariantFlow Φ (linearFlow A_ver) (veroneseDelta d m ∘ f) :=
      (isEquivariantFlow_veroneseDelta A m).comp hf.2
    exact (continuousLinearEquiv_isEquivariantFlow_linearFlow E A_ver).comp h1
  let π_fin : (Fin (k + r) → ℝ) →L[ℝ] (Fin k → ℝ) := π.comp E.symm.toContinuousLinearMap
  have hπ_fin_eq : π_fin ∘ (E ∘ veroneseDelta d m ∘ f) = π ∘ (veroneseDelta d m ∘ f) := by
    funext x
    simp [π_fin]
  obtain ⟨h, T_fin, hglob_fin⟩ :=
    exists_globalSmoothConjugacy_globalSuperLinearizing_of_transverseLinearSlice
      (π := π_fin) hlin_fin (hπ_fin_eq ▸ hπ_bij) (hπ_fin_eq ▸ hπ_loc)
  refine ⟨h, E.trans T_fin, ?_⟩
  convert hglob_fin using 1
  funext u
  simp [Function.comp_apply]

end PolynomialTamingCriterion

end Dynamics.Flow
