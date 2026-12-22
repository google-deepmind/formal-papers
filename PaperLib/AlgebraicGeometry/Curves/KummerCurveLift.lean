module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.HenselLift
public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import PaperLib.AlgebraicGeometry.Variety.GeometricallyIntegral
public import TauCeti.AlgebraicGeometry.Curves.Category

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.EffectiveBertini
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.SliceMoments
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import TauCeti.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.Algebra.Polynomial.Bivariate.Evaluation
import TauCeti.Algebra.Polynomial.Bivariate.PowerGraphs
import TauCeti.Algebra.Polynomial.Bivariate.SchwartzZippel
import TauCeti.Algebra.Polynomial.Bivariate.Specialization
import TauCeti.Algebra.Polynomial.Bivariate.Vanishing
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Regular
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Different.Separating
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Eisenstein Kummer Curve Covers and Multivariate Bertini Point Lifting

Over a field $K$ of characteristic zero and an algebraic extension $L / K$ that is not algebraically
closed, if every geometrically integral regular proper curve over $K$ admits an $L$-rational point,
then every absolutely irreducible hypersurface $V(g) \subseteq \mathbb{A}^{m+1}_K$ monic in $X_0$
with nonzero partial derivative $\partial_{X_0} g \neq 0$ together with a polynomial $g_b$ not
divisible by $g$ possesses an $L$-rational point in the principal open locus $D(g_b)$ (Fried and
Jarden, *Field Arithmetic*, 3rd ed., Springer, 2008, Proposition 11.1.1 and Lemma 11.2.1).

The proof proceeds in three stages:
1. Over any infinite ground field $K \subseteq \Omega$, nonzero multivariate polynomials over
   $\Omega$ fail to vanish at some $K$-point, and when $L / K$ is algebraic and $L$ is not
   algebraically closed, Galois normal closure and the primitive element theorem produce a monic
   irreducible polynomial $h_0 \in K[T]$ with no root in $L$.
2. For an absolutely irreducible plane curve $q(Y, X) = 0$ monic in $Y$ with $q \nmid q_b$, one
   selects an unramified rational place $q_0$ of $F = \mathrm{Frac}(K[Y, X]/(q))$ and forms a
   rational function $w \in F$ with simple pole $\mathrm{ord}_{q_0}(w) = -1$ whose remaining poles
   force $x \in \{a_0, a_1\}$ away from the zeros of a clearing polynomial $B(X)$ for $q_b^{-1}$.
   By Eisenstein's criterion on the reciprocal polynomial of $h_0(Z) - w$, any irreducible factor
   $G(Z) \mid h_0(Z) - w$ cuts out a totally ramified extension $F' = F[Z]/(G)$ at $q_0$, hence
   $F' / K$ remains a regular function field. Applying the curve hypothesis to the two-chart regular
   proper model of $F'$ and testing that $h_0$ has no root in $L$ prevents poles of $w$ and yields
   an $L$-point of $V(q) \cap D(q_b)$.
3. For a monic separable absolutely irreducible $g \in K[X_0, \ldots, X_m]$ with $g \nmid g_b$,
   effective Bertini plane-slicing cuts out an absolutely irreducible monic bivariate section
   preserving non-divisibility and lifts the resulting $L$-rational point back to $L^{m+1}$.

## Main results

- `PaperLib.AlgebraicGeometry.exists_eval_algebraMap_ne_zero_of_infinite`: non-vanishing of nonzero
  multivariate polynomials on $K^n$ for an infinite subfield $K \subseteq \Omega$.
- `PaperLib.AlgebraicGeometry.exists_monic_irreducible_no_root_of_not_isAlgClosed`: existence of a
  monic irreducible polynomial over $K$ without roots in a non-algebraically-closed algebraic
  extension $L / K$ in characteristic zero.
- `PaperLib.AlgebraicGeometry.isRegularExtension_fractionRing_quotient_span`: regularity of the
  function field $\mathrm{Frac}(K[X]/(q))$ of an absolutely irreducible polynomial $q$.
- `PaperLib.AlgebraicGeometry.exists_bivariate_eval_of_forall_curve`: $L$-rational points in
  principal open subsets of absolutely irreducible monic plane curves via Kummer covers.
- `PaperLib.AlgebraicGeometry.exists_eval_of_monic_pderiv_ne_zero`: $L$-rational points in
  principal open subsets of monic separable absolutely irreducible affine hypersurfaces over $K$.

## References

- [FJ08] M. D. Fried and M. Jarden, *Field Arithmetic*, 3rd ed., Ergebnisse der Mathematik und
  ihrer Grenzgebiete 3. Folge, Vol. 11, Springer, 2008.
* Sara Checcoli, Arno Fehm, *On Widmer's criteria for the Northcott property*, arXiv:2401.03730
  (2024) (source licensed under CC BY 4.0).

## Tags

pseudo-algebraically closed field, Kummer cover, Eisenstein criterion, Bertini theorem, plane curve
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Non-vanishing over infinite fields and non-split ground polynomials -/

section LayerOneHelpers

/-- Over an infinite field `K` embedded in a field `Ω`, every nonzero multivariate polynomial
`p ∈ Ω[X_0, …, X_{n-1}]` evaluates to a nonzero element at some tuple in the image of `K^n`. -/
theorem exists_eval_algebraMap_ne_zero_of_infinite {K Ω : Type*} [Field K] [Infinite K]
    [Field Ω] [Algebra K Ω] :
    ∀ {n : ℕ} {p : MvPolynomial (Fin n) Ω}, p ≠ 0 →
      ∃ u : Fin n → K, MvPolynomial.eval (algebraMap K Ω ∘ u) p ≠ 0 := by
  classical
  intro n p hp
  have hinf : (Set.range (algebraMap K Ω)).Infinite :=
    Set.infinite_range_of_injective (algebraMap K Ω).injective
  have hne : ∃ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ Set.range (algebraMap K Ω)),
      MvPolynomial.eval x p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp (MvPolynomial.funext_set (fun _ ↦ Set.range (algebraMap K Ω)) (fun _ ↦ hinf)
      fun x hx ↦ by simpa using hall x hx)
  obtain ⟨x, hx, hpx⟩ := hne
  choose u hu using fun i ↦ hx i (Set.mem_univ i)
  exact ⟨u, by simpa [Function.comp_def, hu] using hpx⟩

/-- If `L` is a non-algebraically-closed algebraic field extension of a characteristic-zero field
`K`, there exists a monic irreducible polynomial `h₀ ∈ K[X]` admitting no root in `L`. -/
theorem exists_monic_irreducible_no_root_of_not_isAlgClosed
    {K L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (hnot : ¬ IsAlgClosed L) :
    ∃ h₀ : Polynomial K, h₀.Monic ∧ Irreducible h₀ ∧ ∀ a : L, Polynomial.aeval a h₀ ≠ 0 := by
  classical
  have hex_g : ∃ g : Polynomial L, g.Monic ∧ Irreducible g ∧ ∀ a : L, g.eval a ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hnot (IsAlgClosed.of_exists_root L fun p hp_monic hp_irr ↦ ?_)
    obtain ⟨a, ha⟩ := hall p hp_monic hp_irr
    exact ⟨a, ha⟩
  obtain ⟨g, _, hg_irr, hg_no⟩ := hex_g
  let Lbar := AlgebraicClosure L
  have : Algebra.IsAlgebraic K Lbar := Algebra.IsAlgebraic.trans K L Lbar
  have hg_deg : (g.map (algebraMap L Lbar)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap L Lbar).injective]
    exact Polynomial.degree_ne_of_natDegree_ne hg_irr.natDegree_pos.ne'
  obtain ⟨γ, hγ_root⟩ := IsAlgClosed.exists_root (g.map (algebraMap L Lbar)) hg_deg
  have hγ_not_mem : γ ∉ Set.range (algebraMap L Lbar) := by
    rintro ⟨a, rfl⟩
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_at_apply,
      map_eq_zero_iff _ (algebraMap L Lbar).injective] at hγ_root
    exact hg_no a hγ_root
  let pγ : Polynomial K := minpoly K γ
  have hpγ_monic : pγ.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral γ)
  let E₀ := pγ.SplittingField
  have hsp : (pγ.map (algebraMap K E₀)).Splits := Polynomial.SplittingField.splits pγ
  obtain ⟨m, hm⟩ := Polynomial.splits_iff_exists_multiset'.mp hsp
  rw [(hpγ_monic.map (algebraMap K E₀)).leadingCoeff, map_one, one_mul] at hm
  have : Algebra.IsSeparable K E₀ := inferInstance
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element K E₀
  let h₀ : Polynomial K := minpoly K θ
  have hh₀_monic : h₀.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral θ)
  have hh₀_irr : Irreducible h₀ := minpoly.irreducible (Algebra.IsIntegral.isIntegral θ)
  refine ⟨h₀, hh₀_monic, hh₀_irr, fun a ha ↦ ?_⟩
  let φ_adj : AdjoinRoot h₀ →ₐ[K] L := AdjoinRoot.liftAlgHom h₀ (Algebra.ofId K L) a ha
  let ψ_adj : AdjoinRoot h₀ ≃ₐ[K] IntermediateField.adjoin K ({θ} : Set E₀) :=
    IntermediateField.adjoinRootEquivAdjoin K (Algebra.IsIntegral.isIntegral θ)
  let e_top : IntermediateField.adjoin K ({θ} : Set E₀) ≃ₐ[K] E₀ :=
    (IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv
  let σ : E₀ →ₐ[K] L := φ_adj.comp (ψ_adj.symm.toAlgHom.comp e_top.symm.toAlgHom)
  let σ_bar : E₀ →ₐ[K] Lbar := (IsScalarTower.toAlgHom K L Lbar).comp σ
  have hmap_bar : pγ.map (algebraMap K Lbar) = (pγ.map (algebraMap K E₀)).map σ_bar.toRingHom := by
    rw [Polynomial.map_map]
    congr 1
    exact (AlgHom.comp_algebraMap σ_bar).symm
  have heval_γ : Polynomial.eval γ (pγ.map (algebraMap K Lbar)) = 0 := by
    rw [Polynomial.eval_map_algebraMap]
    exact minpoly.aeval K γ
  rw [hmap_bar, hm, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod] at heval_γ
  have hmem0 := Multiset.prod_eq_zero_iff.mp heval_γ
  obtain ⟨f, hf_mem, hval0⟩ := Multiset.mem_map.mp hmem0
  obtain ⟨g₀, hg_mem, rfl⟩ := Multiset.mem_map.mp hf_mem
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hg_mem
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hval0
  have hγ_eq : γ = algebraMap L Lbar (-σ r) := by
    rw [map_neg, eq_neg_iff_add_eq_zero]
    exact hval0
  exact hγ_not_mem ⟨-σ r, hγ_eq.symm⟩

end LayerOneHelpers

/-! ### 2. Bivariate curve criterion via Eisenstein Kummer covers and two-chart models -/

section LayerTwoBivariate

open scoped IntermediateField TensorProduct

/-- For an absolutely irreducible polynomial `q ∈ K[X_i]`, the fraction field of the coordinate
quotient `K[X_i] / (q)` is a regular field extension of `K`. -/
theorem isRegularExtension_fractionRing_quotient_span {K σ : Type*} [Field K]
    {q : MvPolynomial σ K} (hq : q.IsAbsolutelyIrreducible)
    [IsDomain (MvPolynomial σ K ⧸ Ideal.span {q})] :
    Algebra.IsRegularExtension K (FractionRing (MvPolynomial σ K ⧸ Ideal.span {q})) := by
  let Ω := AlgebraicClosure K
  let A_q := MvPolynomial σ K ⧸ Ideal.span {q}
  let e1 := Algebra.TensorProduct.quotientTensorEquiv (R := K) K Ω (MvPolynomial σ K)
    (Ideal.span {q})
  let φ : MvPolynomial σ K ⊗[K] Ω ≃ₐ[K] MvPolynomial σ Ω :=
    (Algebra.TensorProduct.comm K (MvPolynomial σ K) Ω).trans
      ((MvPolynomial.algebraTensorAlgEquiv K Ω).restrictScalars K)
  have hmap : Ideal.span {q.map (algebraMap K Ω)} =
      ((Ideal.span {q}).map (algebraMap (MvPolynomial σ K) (MvPolynomial σ K ⊗[K] Ω))).map
        (φ.toRingEquiv : MvPolynomial σ K ⊗[K] Ω →+* MvPolynomial σ Ω) := by
    rw [Ideal.map_map, Ideal.map_span, Set.image_singleton]
    congr 1
    ext d
    simp [φ, MvPolynomial.algebraTensorAlgEquiv_tmul]
  let eqv : A_q ⊗[K] Ω ≃+* MvPolynomial σ Ω ⧸ Ideal.span {q.map (algebraMap K Ω)} :=
    e1.toRingEquiv.trans (Ideal.quotientEquiv _ _ φ.toRingEquiv hmap)
  have hqΩ_ne : q.map (algebraMap K Ω) ≠ 0 := hq.irreducible_map_algebraicClosure.ne_zero
  have hdom_quot : IsDomain (MvPolynomial σ Ω ⧸ Ideal.span {q.map (algebraMap K Ω)}) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr
        ((Ideal.span_singleton_prime hqΩ_ne).mpr hq.irreducible_map_algebraicClosure.prime)
  have : IsDomain (A_q ⊗[K] Ω) := eqv.toMulEquiv.isDomain _
  have : IsDomain (FractionRing A_q ⊗[K] Ω) :=
    TauCeti.isDomain_tensorProduct_of_isLocalization (nonZeroDivisors A_q) le_rfl
      (FractionRing A_q) Ω
  exact (Algebra.isRegularExtension_iff_isDomain_tensorProduct_algebraicClosure K
    (FractionRing A_q)).mpr this

private theorem isFunctionField_fractionRing_bivariate {K : Type*} [Field K]
    {q : MvPolynomial (Fin 2) K} (hq_irr : Irreducible q)
    (hQ_monic : (MvPolynomial.mvToBivX K q).Monic)
    [IsDomain (MvPolynomial (Fin 2) K ⧸ Ideal.span {q})] :
    let A_q := MvPolynomial (Fin 2) K ⧸ Ideal.span {q}
    let F := FractionRing A_q
    let mkQ : MvPolynomial (Fin 2) K →ₐ[K] F :=
      (IsScalarTower.toAlgHom K A_q F).comp (Ideal.Quotient.mkₐ K (Ideal.span {q}))
    let x : F := mkQ (MvPolynomial.X 1)
    let y : F := mkQ (MvPolynomial.X 0)
    Transcendental K x ∧ _root_.IsIntegral K⟮x⟯ y ∧ K⟮x⟯⟮y⟯ = ⊤ := by
  intro A_q F mkQ x y
  let Q := MvPolynomial.mvToBivX K q
  have hQ_pos : 0 < Q.natDegree := by
    by_contra hle
    have h0 : Q.natDegree = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hle)
    have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic h0
    have hq1 : q = 1 := (MvPolynomial.mvToBivX K).injective (by simp [Q, hQ1])
    exact hq_irr.not_isUnit (hq1 ▸ isUnit_one)
  have hx_trans : Transcendental K x := by
    rw [transcendental_iff]
    intro r hr_ev
    by_contra hr_ne
    have haev_eq : Polynomial.aeval x r = mkQ (Polynomial.aeval (MvPolynomial.X 1) r) :=
      Polynomial.aeval_algHom_apply mkQ (MvPolynomial.X 1) r
    rw [haev_eq] at hr_ev
    have hmk0 : Ideal.Quotient.mk (Ideal.span {q}) (Polynomial.aeval (MvPolynomial.X 1) r) = 0 := by
      change algebraMap A_q F
        (Ideal.Quotient.mk (Ideal.span {q}) (Polynomial.aeval (MvPolynomial.X 1) r)) = 0 at hr_ev
      exact IsFractionRing.injective A_q F (hr_ev.trans (map_zero _).symm)
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
    have hC_eq : ∀ p : Polynomial K,
        MvPolynomial.mvToBivX K (Polynomial.aeval (MvPolynomial.X 1) p) = Polynomial.C p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂, Polynomial.C_add]
      | monomial n a =>
        rw [Polynomial.aeval_monomial, map_mul, map_pow,
          ← MvPolynomial.C_eq_algebraMap, MvPolynomial.mvToBivX_C, MvPolynomial.mvToBivX_X_one,
          ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
    have hdvd : Q ∣ Polynomial.C r := ⟨MvPolynomial.mvToBivX K s, by rw [← hC_eq r, hs, map_mul]⟩
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.C_ne_zero.mpr hr_ne)
    rw [Polynomial.natDegree_C] at hdeg
    omega
  have hy_int : _root_.IsIntegral K⟮x⟯ y := by
    let φ_in : Polynomial K →ₐ[K] K⟮x⟯ :=
      Polynomial.aeval (IntermediateField.AdjoinSimple.gen K x)
    refine ⟨Q.map φ_in.toRingHom, hQ_monic.map φ_in.toRingHom, ?_⟩
    let ψ_biv : Polynomial (Polynomial K) →+* F :=
      Polynomial.eval₂RingHom (Polynomial.aeval (R := K) x).toRingHom y
    have hcomp : ψ_biv.comp (MvPolynomial.mvToBivX K).toRingHom = mkQ.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [ψ_biv, mkQ]
      · intro i
        fin_cases i
        · simp [ψ_biv, y]
        · simp [ψ_biv, x]
    have hψQ : ψ_biv Q = 0 := by
      rw [show ψ_biv Q = mkQ q from DFunLike.congr_fun hcomp q]
      change algebraMap A_q F (Ideal.Quotient.mk (Ideal.span {q}) q) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self q), map_zero]
    have hring : (algebraMap K⟮x⟯ F).comp φ_in.toRingHom =
        (Polynomial.aeval (R := K) x).toRingHom := by
      apply Polynomial.ringHom_ext'
      · ext c
        simp [φ_in]
      · simp [φ_in]
    change Polynomial.eval₂ (algebraMap K⟮x⟯ F) y (Q.map φ_in.toRingHom) = 0
    rw [Polynomial.eval₂_map, hring]
    exact hψQ
  have htop : K⟮x⟯⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hmem_Aq : ∀ a : A_q, algebraMap A_q F a ∈ K⟮x⟯⟮y⟯ := by
      intro a
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      change mkQ p ∈ K⟮x⟯⟮y⟯
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
        exact (K⟮x⟯⟮y⟯.restrictScalars K).algebraMap_mem c
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add]
        exact add_mem hp₁ hp₂
      | mul_X p₁ i hp₁ =>
        rw [map_mul]
        refine mul_mem hp₁ ?_
        fin_cases i
        · exact IntermediateField.mem_adjoin_simple_self K⟮x⟯ y
        · exact IntermediateField.algebraMap_mem K⟮x⟯⟮y⟯
            ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
    obtain ⟨num, den, _, hfrac⟩ := IsFractionRing.div_surjective (A := A_q) z
    rw [← hfrac]
    exact div_mem (hmem_Aq num) (hmem_Aq den)
  exact ⟨hx_trans, hy_int, htop⟩

private theorem exists_monic_mul_inv_eq_aeval_quotient {K : Type*} [Field K]
    {q q_b : MvPolynomial (Fin 2) K} (hq_irr : Irreducible q)
    (hQ_monic : (MvPolynomial.mvToBivX K q).Monic) (hq_ndvd : ¬ q ∣ q_b)
    [IsDomain (MvPolynomial (Fin 2) K ⧸ Ideal.span {q})] :
    ∃ (B_poly : Polynomial K) (p_inv : MvPolynomial (Fin 2) K ⧸ Ideal.span {q}),
      B_poly.Monic ∧
        p_inv * Ideal.Quotient.mk (Ideal.span {q}) q_b =
          Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {q}) (MvPolynomial.X 1)) B_poly := by
  classical
  let A_q := MvPolynomial (Fin 2) K ⧸ Ideal.span {q}
  let F := FractionRing A_q
  let mkQ : MvPolynomial (Fin 2) K →ₐ[K] F :=
    (IsScalarTower.toAlgHom K A_q F).comp (Ideal.Quotient.mkₐ K (Ideal.span {q}))
  let x : F := mkQ (MvPolynomial.X 1)
  let y : F := mkQ (MvPolynomial.X 0)
  obtain ⟨hx_trans, hy_int, htop⟩ := isFunctionField_fractionRing_bivariate hq_irr hQ_monic
  change Transcendental K x at hx_trans
  change _root_.IsIntegral K⟮x⟯ y at hy_int
  change K⟮x⟯⟮y⟯ = ⊤ at htop
  let β_A : A_q := Ideal.Quotient.mk (Ideal.span {q}) q_b
  have hβ_A_ne : β_A ≠ 0 := fun h0 ↦
    hq_ndvd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  let β : F := algebraMap A_q F β_A
  have hβ_ne : β ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A_q F)).mpr hβ_A_ne
  have hmem_adj : β⁻¹ ∈ Algebra.adjoin K⟮x⟯ ({y} : Set F) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hy_int.isAlgebraic), htop]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem_adj
  obtain ⟨R_poly, hR_poly⟩ := hmem_adj
  change Polynomial.aeval y R_poly = β⁻¹ at hR_poly
  let e_rf : RatFunc K ≃ₐ[K] K⟮x⟯ := RatFunc.algEquivOfTranscendental x hx_trans
  have he_poly : ∀ p : Polynomial K,
      algebraMap K⟮x⟯ F (e_rf (algebraMap (Polynomial K) (RatFunc K) p)) =
        Polynomial.aeval x p := by
    have hhom : (K⟮x⟯.val.comp e_rf.toAlgHom).comp
        (IsScalarTower.toAlgHom K (Polynomial K) (RatFunc K)) = Polynomial.aeval x := by
      apply Polynomial.algHom_ext
      simp [e_rf]
    exact fun p ↦ DFunLike.congr_fun hhom p
  let S_idx := Finset.range (R_poly.natDegree + 1)
  let B_poly : Polynomial K := ∏ i ∈ S_idx, (e_rf.symm (R_poly.coeff i)).denom
  have hB_monic : B_poly.Monic :=
    Polynomial.monic_prod_of_monic S_idx _ fun i _ ↦ RatFunc.monic_denom _
  have hterm : ∀ i ∈ S_idx, ∃ a_i : A_q,
      algebraMap A_q F a_i =
        Polynomial.aeval x B_poly * algebraMap K⟮x⟯ F (R_poly.coeff i) * y ^ i := by
    intro i hi
    let r_i : RatFunc K := e_rf.symm (R_poly.coeff i)
    obtain ⟨Q_i, hQ_i⟩ := Finset.dvd_prod_of_mem (fun j ↦ (e_rf.symm (R_poly.coeff j)).denom) hi
    change B_poly = r_i.denom * Q_i at hQ_i
    let x_A : A_q := Ideal.Quotient.mk (Ideal.span {q}) (MvPolynomial.X 1)
    let y_A : A_q := Ideal.Quotient.mk (Ideal.span {q}) (MvPolynomial.X 0)
    refine ⟨Polynomial.aeval x_A (r_i.num * Q_i) * y_A ^ i, ?_⟩
    have hr_coeff : algebraMap K⟮x⟯ F (R_poly.coeff i) =
        Polynomial.aeval x r_i.num / Polynomial.aeval x r_i.denom := by
      have he : R_poly.coeff i = e_rf r_i := (e_rf.apply_symm_apply _).symm
      have hrf : r_i = algebraMap (Polynomial K) (RatFunc K) r_i.num /
          algebraMap (Polynomial K) (RatFunc K) r_i.denom := (RatFunc.num_div_denom r_i).symm
      conv_lhs => rw [he, hrf, map_div₀, map_div₀, he_poly, he_poly]
    have hden_ne : Polynomial.aeval x r_i.denom ≠ 0 := fun h0 ↦
      r_i.denom_ne_zero (transcendental_iff.mp hx_trans r_i.denom h0)
    have haev_xA : algebraMap A_q F (Polynomial.aeval x_A (r_i.num * Q_i)) =
        Polynomial.aeval x (r_i.num * Q_i) :=
      (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K A_q F) x_A (r_i.num * Q_i)).symm
    rw [map_mul, map_pow, show algebraMap A_q F y_A = y from rfl, haev_xA, map_mul, hr_coeff,
      hQ_i, map_mul]
    field_simp [hden_ne]
  choose a_fn ha_fn using hterm
  let p_inv : A_q := ∑ i ∈ S_idx.attach, a_fn i.val i.property
  refine ⟨B_poly, p_inv, hB_monic, IsFractionRing.injective A_q F ?_⟩
  have hsum_F : algebraMap A_q F p_inv = Polynomial.aeval x B_poly * β⁻¹ := by
    calc algebraMap A_q F p_inv
        = ∑ i ∈ S_idx.attach, algebraMap A_q F (a_fn i.val i.property) := map_sum _ _ _
      _ = ∑ i ∈ S_idx.attach,
            Polynomial.aeval x B_poly * algebraMap K⟮x⟯ F (R_poly.coeff i.val) * y ^ i.val :=
          Finset.sum_congr rfl fun i _ ↦ ha_fn i.val i.property
      _ = ∑ i ∈ S_idx,
            Polynomial.aeval x B_poly * (algebraMap K⟮x⟯ F (R_poly.coeff i) * y ^ i) := by
          rw [Finset.sum_attach S_idx (fun i ↦
            Polynomial.aeval x B_poly * algebraMap K⟮x⟯ F (R_poly.coeff i) * y ^ i)]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      _ = Polynomial.aeval x B_poly *
            ∑ i ∈ S_idx, algebraMap K⟮x⟯ F (R_poly.coeff i) * y ^ i :=
          (Finset.mul_sum _ _ _).symm
      _ = Polynomial.aeval x B_poly * β⁻¹ := by
          congr 1
          rw [← hR_poly, Polynomial.aeval_eq_sum_range]
          exact Finset.sum_congr rfl fun _ _ ↦ (Algebra.smul_def _ _).symm
  have haev_B : algebraMap A_q F
      (Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {q}) (MvPolynomial.X 1)) B_poly) =
      Polynomial.aeval x B_poly :=
    (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K A_q F)
      (Ideal.Quotient.mk (Ideal.span {q}) (MvPolynomial.X 1)) B_poly).symm
  rw [map_mul, hsum_F, haev_B]
  change Polynomial.aeval x B_poly * β⁻¹ * β = Polynomial.aeval x B_poly
  exact inv_mul_cancel_right₀ hβ_ne _

private theorem exists_unramified_pair_and_place {K F : Type*} [Field K] [CharZero K] [Field F]
    [Algebra K F] (hF : TauCeti.IsFunctionField K F) {x : F} (hx : Transcendental K x)
    {B_poly : Polynomial K} (hB_monic : B_poly.Monic) :
    ∃ (a₀ a₁ : K) (q₀ : TauCeti.Place K F),
      B_poly.eval a₀ ≠ 0 ∧ B_poly.eval a₁ ≠ 0 ∧
        q₀.ord (Polynomial.aeval x B_poly /
          ((x - algebraMap K F a₀) * (x - algebraMap K F a₁) ^ (B_poly.natDegree + 1))) = -1 := by
  classical
  have : FiniteDimensional K⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have : CharZero K⟮x⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮x⟯).injective
  let _ := TauCeti.ratFuncAlgebraOfTranscendental hx
  let _ := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ := TauCeti.isFunctionField_iff_functionField.mp hF
  let _ := TauCeti.isSeparable_ratFuncAlgebraOfTranscendental hx
  have hX : algebraMap (RatFunc K) F RatFunc.X = x :=
    TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X hx
  choose P hP using fun a : K ↦
    TauCeti.Place.restrict_surjective (k := K) (F := RatFunc K) hF
      (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a))
  replace hP (a : K) :
      (P a).restrict K (RatFunc K) =
        TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) := hP a
  have hinj_P : Function.Injective P := fun a b hab ↦
    TauCeti.Place.adicOfIrreducible_X_sub_C_injective (by
      simp only
      rw [← hP a, ← hP b, hab])
  let bad_ram : Set K := P ⁻¹' {Q : TauCeti.Place K F |
    TauCeti.Place.ramificationIdx (RatFunc K) Q ≠ 1}
  have hfin_ram : bad_ram.Finite :=
    (TauCeti.Place.finite_setOf_ramificationIdx_ne_one (k' := K) (F' := F) K (RatFunc K)
      (TauCeti.IsFunctionField.ratFunc K)).preimage hinj_P.injOn
  let bad_B : Set K := (B_poly.roots.toFinset : Set K)
  have hgood_inf : (Set.univ \ (bad_ram ∪ bad_B)).Infinite :=
    Set.Infinite.sdiff Set.infinite_univ (hfin_ram.union B_poly.roots.toFinset.finite_toSet)
  obtain ⟨a₀, ha₀⟩ := hgood_inf.nonempty
  obtain ⟨a₁, ha₁⟩ := (hgood_inf.sdiff (Set.finite_singleton a₀)).nonempty
  have ha_ne : a₀ ≠ a₁ := fun hEq ↦ ha₁.2 (hEq ▸ Set.mem_singleton a₀)
  have ha₀_B : B_poly.eval a₀ ≠ 0 := fun h0 ↦
    ha₀.2 (Or.inr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hB_monic.ne_zero).mpr h0)))
  have ha₁_B : B_poly.eval a₁ ≠ 0 := fun h0 ↦
    ha₁.1.2 (Or.inr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hB_monic.ne_zero).mpr h0)))
  have he₀ : TauCeti.Place.ramificationIdx (RatFunc K) (P a₀) = 1 :=
    not_not.mp fun hne ↦ ha₀.2 (Or.inl hne)
  let q₀ := P a₀
  have hq₀_res : q₀.restrict K (RatFunc K) =
      TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a₀) := hP a₀
  have hord_x0 : q₀.ord (x - algebraMap K F a₀) = 1 := by
    rw [← hX, IsScalarTower.algebraMap_apply K (RatFunc K) F, RatFunc.algebraMap_eq_C, ← map_sub,
      TauCeti.Place.ord_algebraMap_restrict K (RatFunc K) q₀, hq₀_res,
      TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self, he₀, Nat.cast_one, mul_one]
  have hord_x1 : q₀.ord (x - algebraMap K F a₁) = 0 := by
    have hnot_assoc : ¬ Associated (Polynomial.X - Polynomial.C a₀)
        (Polynomial.X - Polynomial.C a₁) := fun hassoc ↦ ha_ne <| by
      have hEq := Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C a₀)
        (Polynomial.monic_X_sub_C a₁) hassoc
      exact sub_eq_zero.mp (by simpa using (congrArg (Polynomial.eval a₀) hEq).symm)
    rw [← hX, IsScalarTower.algebraMap_apply K (RatFunc K) F, RatFunc.algebraMap_eq_C, ← map_sub,
      TauCeti.Place.ord_algebraMap_restrict K (RatFunc K) q₀, hq₀_res,
      TauCeti.Place.ord_adicOfIrreducible_X_sub_C_of_not_associated _ hnot_assoc, mul_zero]
  have hord_B : q₀.ord (Polynomial.aeval x B_poly) = 0 := by
    have hndvd : ¬ (Polynomial.X - Polynomial.C a₀) ∣ B_poly := by
      rw [Polynomial.dvd_iff_isRoot]
      exact ha₀_B
    rw [← hX, Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap,
      TauCeti.Place.ord_algebraMap_restrict K (RatFunc K) q₀, hq₀_res,
      TauCeti.Place.ord_adicOfIrreducible_algebraMap (Polynomial.irreducible_X_sub_C a₀),
      multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero, mul_zero]
  have hB_x_ne : Polynomial.aeval x B_poly ≠ 0 :=
    fun h0 ↦ (transcendental_iff.mp hx) B_poly h0 |> hB_monic.ne_zero
  have hx0_ne : x - algebraMap K F a₀ ≠ 0 := fun h0 ↦
    hx (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a₀)
  have hx1_ne : x - algebraMap K F a₁ ≠ 0 := fun h0 ↦
    hx (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a₁)
  refine ⟨a₀, a₁, q₀, ha₀_B, ha₁_B, ?_⟩
  rw [q₀.ord_div hB_x_ne (mul_ne_zero hx0_ne (pow_ne_zero _ hx1_ne)),
    q₀.ord_mul hx0_ne (pow_ne_zero _ hx1_ne), q₀.ord_pow, hord_B, hord_x0, hord_x1]
  omega

private theorem kummer_factor_regular_extension {K L F : Type u} [Field K] [CharZero K] [Field L]
    [Algebra K L] [Field F] [Algebra K F] [Algebra.IsRegularExtension K F]
    (hF : TauCeti.IsFunctionField K F) {q₀ : TauCeti.Place K F} {w : F} (hord_w : q₀.ord w = -1)
    {h₀ : Polynomial K} (hh₀_monic : h₀.Monic) (hh₀_irr : Irreducible h₀)
    (hh₀_no : ∀ a : L, Polynomial.aeval a h₀ ≠ 0)
    {G : Polynomial F} [Fact (Irreducible G)]
    (hG_dvd : G ∣ h₀.map (algebraMap K F) - Polynomial.C w) :
    TauCeti.IsFunctionField K (AdjoinRoot G) ∧
      Algebra.IsRegularExtension K (AdjoinRoot G) ∧
      Transcendental K (AdjoinRoot.root G) := by
  classical
  let m := h₀.natDegree
  have hm_ge2 : 2 ≤ m := by
    have hm_pos : 1 ≤ m := hh₀_irr.natDegree_pos
    by_contra hlt
    have hm1 : h₀.natDegree = 1 := by omega
    have hh₀_lin : h₀ = Polynomial.X + Polynomial.C (h₀.coeff 0) := by
      conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hm1.le,
        show h₀.coeff 1 = h₀.leadingCoeff by rw [Polynomial.leadingCoeff, hm1],
        hh₀_monic.leadingCoeff, map_one, one_mul]
    refine hh₀_no (-(algebraMap K L (h₀.coeff 0))) ?_
    rw [hh₀_lin]
    simp
  let P_w : Polynomial F := h₀.map (algebraMap K F) - Polynomial.C w
  have hPw_deg : P_w.natDegree = m := by
    refine (Polynomial.natDegree_sub_eq_left_of_natDegree_lt ?_).trans
      (hh₀_monic.natDegree_map (algebraMap K F))
    rw [hh₀_monic.natDegree_map, Polynomial.natDegree_C]
    omega
  have hG_irr : Irreducible G := Fact.out
  let F' := AdjoinRoot G
  have : FiniteDimensional F F' := PowerBasis.finite (AdjoinRoot.powerBasis hG_irr.ne_zero)
  have hfinrank : Module.finrank F F' = G.natDegree :=
    PowerBasis.finrank (AdjoinRoot.powerBasis hG_irr.ne_zero)
  have hF' : TauCeti.IsFunctionField K F' := hF.finite_extension
  let z₀ : F' := AdjoinRoot.root G
  have hz₀_Pw : Polynomial.aeval z₀ P_w = 0 := by
    change G ∣ P_w at hG_dvd
    obtain ⟨H, hH⟩ := hG_dvd
    rw [hH, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hz₀_h₀ : Polynomial.aeval z₀ h₀ = algebraMap F F' w := by
    have h1 : Polynomial.aeval z₀ (h₀.map (algebraMap K F)) - algebraMap F F' w = 0 := by
      simpa [P_w] using hz₀_Pw
    rw [Polynomial.aeval_map_algebraMap] at h1
    exact sub_eq_zero.mp h1
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    rw [hw0, q₀.ord_zero] at hord_w
    omega
  have hz₀_ne : z₀ ≠ 0 := fun hz0 ↦ by
    have h0 := hz₀_h₀
    rw [hz0, Polynomial.aeval_def, Polynomial.eval₂_at_zero,
      IsScalarTower.algebraMap_apply K F F'] at h0
    have hw_eq : w = algebraMap K F (h₀.coeff 0) := (algebraMap F F').injective h0.symm
    rw [hw_eq, q₀.ord_algebraMap] at hord_w
    omega
  let ϖ : F := w⁻¹
  have hϖ_ne : ϖ ≠ 0 := inv_ne_zero hw_ne
  have hord_ϖ : q₀.ord ϖ = 1 := by rw [q₀.ord_inv, hord_w, neg_neg]
  have hval_ϖ : q₀.valuation ϖ < 1 := (q₀.valuation_lt_one_iff_ord_pos hϖ_ne).mpr (by omega)
  have hval_ϖ_mul : ∀ c : K, q₀.valuation (ϖ * algebraMap K F c) < 1 := fun c ↦ by
    by_cases hc : c = 0
    · simp [hc]
    · rw [map_mul, Valuation.IsTrivialOn.eq_one _ hc, mul_one]
      exact hval_ϖ
  let φ : Polynomial F :=
    Polynomial.C (1 - ϖ * algebraMap K F (h₀.coeff 0)) * Polynomial.X ^ m -
      (∑ j ∈ Finset.Ico 1 m, Polynomial.C (ϖ * algebraMap K F (h₀.coeff j)) *
        Polynomial.X ^ (m - j)) -
      Polynomial.C ϖ
  have hval_lead : q₀.valuation (1 - ϖ * algebraMap K F (h₀.coeff 0)) = 1 := by
    have hlt : q₀.valuation (ϖ * algebraMap K F (h₀.coeff 0)) < q₀.valuation 1 := by
      simpa using hval_ϖ_mul (h₀.coeff 0)
    rw [← Valuation.map_neg, neg_sub]
    simpa using q₀.valuation.map_sub_eq_of_lt_right hlt
  have hlead_ne : 1 - ϖ * algebraMap K F (h₀.coeff 0) ≠ 0 :=
    (q₀.valuation.ne_zero_iff).mp (hval_lead.symm ▸ one_ne_zero)
  have hφ_coeff : ∀ k : ℕ, φ.coeff k =
      (if k = m then 1 - ϖ * algebraMap K F (h₀.coeff 0) else 0) -
        (∑ j ∈ Finset.Ico 1 m,
          if k = m - j then ϖ * algebraMap K F (h₀.coeff j) else 0) -
        (if k = 0 then ϖ else 0) := fun k ↦ by
    simp only [φ, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C]
  have hφ_coeff_gt : ∀ k : ℕ, m < k → φ.coeff k = 0 := fun k hk ↦ by
    rw [hφ_coeff k, ite_eq_right (by omega), ite_eq_right (by omega), Finset.sum_eq_zero]
    · simp
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact ite_eq_right (by omega)
  have hφ_coeff_m : φ.coeff m = 1 - ϖ * algebraMap K F (h₀.coeff 0) := by
    rw [hφ_coeff m, ite_eq_left rfl, ite_eq_right (by omega), Finset.sum_eq_zero]
    · simp
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact ite_eq_right (by omega)
  have hφ_coeff_0 : φ.coeff 0 = -ϖ := by
    rw [hφ_coeff 0, ite_eq_right (by omega), ite_eq_left rfl, Finset.sum_eq_zero]
    · simp
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact ite_eq_right (by omega)
  have hφ_deg : φ.natDegree = m :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hφ_coeff_gt)
      (hφ_coeff_m ▸ hlead_ne)
  have hφ_eis : q₀.IsEisensteinAt φ := by
    refine ⟨?_, fun i hi ↦ ?_, ?_⟩
    · rw [Polynomial.leadingCoeff, hφ_deg, hφ_coeff_m,
        q₀.ord_eq_iff_valuation_eq_exp_neg hlead_ne, hval_lead]
      simp
    · rw [hφ_deg] at hi
      by_cases hi0 : i = 0
      · rw [hi0, hφ_coeff_0, Valuation.map_neg]
        exact hval_ϖ
      · have hci : φ.coeff i = -(ϖ * algebraMap K F (h₀.coeff (m - i))) := by
          rw [hφ_coeff i, ite_eq_right (by omega), ite_eq_right hi0, zero_sub, sub_zero,
            Finset.sum_eq_single (m - i)]
          · rw [ite_eq_left (by omega)]
          · intro j hj hne
            rw [Finset.mem_Ico] at hj
            exact ite_eq_right (by omega)
          · intro hnot
            exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hnot
        rw [hci, Valuation.map_neg]
        exact hval_ϖ_mul (h₀.coeff (m - i))
    · rw [hφ_coeff_0, q₀.ord_eq_iff_valuation_eq_exp_neg (neg_ne_zero.mpr hϖ_ne),
        Valuation.map_neg, q₀.valuation_eq_exp_neg_ord hϖ_ne, hord_ϖ]
  let y₀ : F' := z₀⁻¹
  have hy₀_φ : Polynomial.aeval y₀ φ = 0 := by
    have hmul_ne : algebraMap F F' w * z₀ ^ m ≠ 0 :=
      mul_ne_zero ((map_ne_zero_iff _ (algebraMap F F').injective).mpr hw_ne)
        (pow_ne_zero m hz₀_ne)
    refine (mul_eq_zero.mp ?_).resolve_left hmul_ne
    have hwϖ : algebraMap F F' w * algebraMap F F' ϖ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hw_ne, map_one]
    have hzy_m : z₀ ^ m * y₀ ^ m = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hz₀_ne, one_pow]
    have hterm1 : algebraMap F F' w * z₀ ^ m *
        (algebraMap F F' (1 - ϖ * algebraMap K F (h₀.coeff 0)) * y₀ ^ m) =
          algebraMap F F' w - algebraMap K F' (h₀.coeff 0) := by
      rw [map_sub, map_one, map_mul, ← IsScalarTower.algebraMap_apply K F F']
      calc algebraMap F F' w * z₀ ^ m *
            ((1 - algebraMap F F' ϖ * algebraMap K F' (h₀.coeff 0)) * y₀ ^ m)
          = (algebraMap F F' w -
              (algebraMap F F' w * algebraMap F F' ϖ) * algebraMap K F' (h₀.coeff 0)) *
              (z₀ ^ m * y₀ ^ m) := by ring
        _ = algebraMap F F' w - algebraMap K F' (h₀.coeff 0) := by rw [hwϖ, hzy_m, one_mul, mul_one]
    have hterm_sum : algebraMap F F' w * z₀ ^ m *
        (∑ j ∈ Finset.Ico 1 m,
          algebraMap F F' (ϖ * algebraMap K F (h₀.coeff j)) * y₀ ^ (m - j)) =
          ∑ j ∈ Finset.Ico 1 m, algebraMap K F' (h₀.coeff j) * z₀ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hpow_j : z₀ ^ m * y₀ ^ (m - j) = z₀ ^ j := by
        have hsplit : z₀ ^ m = z₀ ^ j * z₀ ^ (m - j) := by
          rw [← pow_add, Nat.add_sub_of_le hj.2.le]
        rw [hsplit, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz₀_ne, one_pow, mul_one]
      rw [map_mul, ← IsScalarTower.algebraMap_apply K F F']
      calc algebraMap F F' w * z₀ ^ m *
            (algebraMap F F' ϖ * algebraMap K F' (h₀.coeff j) * y₀ ^ (m - j))
          = (algebraMap F F' w * algebraMap F F' ϖ) * algebraMap K F' (h₀.coeff j) *
              (z₀ ^ m * y₀ ^ (m - j)) := by ring
        _ = algebraMap K F' (h₀.coeff j) * z₀ ^ j := by rw [hwϖ, one_mul, hpow_j]
    have hterm3 : algebraMap F F' w * z₀ ^ m * algebraMap F F' ϖ = z₀ ^ m := by
      calc algebraMap F F' w * z₀ ^ m * algebraMap F F' ϖ
          = (algebraMap F F' w * algebraMap F F' ϖ) * z₀ ^ m := by ring
        _ = z₀ ^ m := by rw [hwϖ, one_mul]
    have haev_φ : Polynomial.aeval y₀ φ =
        algebraMap F F' (1 - ϖ * algebraMap K F (h₀.coeff 0)) * y₀ ^ m -
          (∑ j ∈ Finset.Ico 1 m,
            algebraMap F F' (ϖ * algebraMap K F (h₀.coeff j)) * y₀ ^ (m - j)) -
          algebraMap F F' ϖ := by
      simp [φ, map_sub, map_mul, map_pow, map_sum]
    have haev_h₀ : Polynomial.aeval z₀ h₀ =
        algebraMap K F' (h₀.coeff 0) +
          (∑ j ∈ Finset.Ico 1 m, algebraMap K F' (h₀.coeff j) * z₀ ^ j) + z₀ ^ m := by
      rw [Polynomial.aeval_eq_sum_range, show h₀.natDegree = m from rfl,
        Finset.sum_range_succ, show h₀.coeff m = h₀.leadingCoeff from Polynomial.coeff_natDegree,
        hh₀_monic.leadingCoeff, one_smul, Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ m),
        ← Finset.range_eq_Ico, Finset.range_one, Finset.sum_singleton, pow_zero]
      simp only [Algebra.smul_def, mul_one]
    rw [haev_φ, mul_sub, mul_sub, hterm1, hterm_sum, hterm3, ← hz₀_h₀, haev_h₀]
    ring
  obtain ⟨Q', hQ'⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hF hF' q₀
  replace hQ' : Q'.restrict K F = q₀ := hQ'
  rw [← hQ'] at hφ_eis
  have hram_eq := TauCeti.Place.natDegree_mul_ord_eq_ramificationIdx K F (P' := Q') hφ_eis hy₀_φ
  rw [hφ_deg] at hram_eq
  have hram_pos : 0 < TauCeti.Place.ramificationIdx F Q' := TauCeti.Place.ramificationIdx_pos F Q'
  have hram_le : TauCeti.Place.ramificationIdx F Q' ≤ Module.finrank F F' :=
    TauCeti.Place.ramificationIdx_le_finrank F Q'
  have hG_deg_le : G.natDegree ≤ m := by
    have hle := Polynomial.natDegree_le_of_dvd hG_dvd (by
      intro h0
      change P_w = 0 at h0
      rw [h0, Polynomial.natDegree_zero] at hPw_deg
      omega)
    exact hle.trans hPw_deg.le
  have hord_y₀_pos : 1 ≤ Q'.ord y₀ := by
    by_contra hle
    have hnonpos : Q'.ord y₀ ≤ 0 := by omega
    have hprod_nonpos : (m : ℤ) * Q'.ord y₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos
    omega
  have htot : Q'.IsTotallyRamified F := by
    rw [TauCeti.Place.isTotallyRamified_iff]
    have h1 : (m : ℤ) ≤ (TauCeti.Place.ramificationIdx F Q' : ℤ) := by nlinarith
    have h2 : TauCeti.Place.ramificationIdx F Q' ≤ G.natDegree := hfinrank ▸ hram_le
    omega
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hic_F' : IsIntegrallyClosedIn K F' :=
    TauCeti.isIntegrallyClosedIn_of_isTotallyRamified
      (Algebra.IsRegularExtension.isIntegrallyClosedIn (k := K) (F := F)) htot
  have hreg_F' : Algebra.IsRegularExtension K F' :=
    (Algebra.isRegularExtension_iff_isIntegrallyClosedIn_of_perfectField K F').mpr hic_F'
  have hz₀_trans : Transcendental K z₀ := by
    intro hz₀_alg
    have hw_trans : Transcendental K (algebraMap F F' w) := by
      rw [transcendental_algebraMap_iff (algebraMap F F').injective]
      exact q₀.transcendental_of_ord_ne_zero (by omega)
    have hz_mem : z₀ ∈ (algebraicClosure K F').toSubalgebra :=
      mem_algebraicClosure_iff.mpr hz₀_alg
    have hw_mem : Polynomial.aeval z₀ h₀ ∈ (algebraicClosure K F').toSubalgebra := by
      rw [Polynomial.aeval_eq_sum_range]
      exact sum_mem fun i _ ↦ Subalgebra.smul_mem _ (pow_mem hz_mem i) _
    exact hw_trans (mem_algebraicClosure_iff.mp (hz₀_h₀ ▸ hw_mem))
  exact ⟨hF', hreg_F', hz₀_trans⟩

private theorem exists_algHom_quotient_of_kummer_point {K L F' : Type u} [Field K] [Field L]
    [Algebra K L] [Field F'] [Algebra K F'] (hF' : TauCeti.IsFunctionField K F')
    {h₀ B_poly : Polynomial K} (hh₀_monic : h₀.Monic) (hh₀_irr : Irreducible h₀)
    (hh₀_no : ∀ a : L, Polynomial.aeval a h₀ ≠ 0) (hB_monic : B_poly.Monic)
    {a₀ a₁ : K} (ha₀_B : B_poly.eval a₀ ≠ 0) (ha₁_B : B_poly.eval a₁ ≠ 0)
    {q : MvPolynomial (Fin 2) K} (hQ_monic : (MvPolynomial.mvToBivX K q).Monic)
    {x' y' w' z₀ : F'} (hz₀_ne : z₀ ≠ 0) (hw'_ne : w' ≠ 0)
    (hz₀_h₀ : Polynomial.aeval z₀ h₀ = w')
    (hq_xy : MvPolynomial.aeval ![y', x'] q = 0)
    (hx'_eq : (x' - algebraMap K F' a₀) * (x' - algebraMap K F' a₁) ^ (B_poly.natDegree + 1) =
      w'⁻¹ * Polynomial.aeval x' B_poly)
    (pt : (TauCeti.AlgebraicGeometry.twoChartModel hF' hz₀_ne ↘ Spec (.of K)).RationalPoint L) :
    ∃ ψ_Aq : (MvPolynomial (Fin 2) K ⧸ Ideal.span {q}) →ₐ[K] L,
      Polynomial.aeval
        (ψ_Aq (Ideal.Quotient.mk (Ideal.span {q}) (MvPolynomial.X 1))) B_poly ≠ 0 := by
  classical
  let A_q := MvPolynomial (Fin 2) K ⧸ Ideal.span {q}
  let D := B_poly.natDegree
  have hx'_mem_of_winv : ∀ P : TauCeti.Place K F', w'⁻¹ ∈ P.integers → x' ∈ P.integers := by
    intro P hwP
    refine P.mem_integers_of_isIntegral (R := P.integers) (fun r ↦ r.property) ?_
    let p_lead : Polynomial P.integers :=
      (Polynomial.X - Polynomial.C (algebraMap K P.integers a₀)) *
        (Polynomial.X - Polynomial.C (algebraMap K P.integers a₁)) ^ (D + 1)
    let p_tail : Polynomial P.integers :=
      Polynomial.C ⟨w'⁻¹, hwP⟩ * B_poly.map (algebraMap K P.integers)
    have hlead_monic : p_lead.Monic :=
      (Polynomial.monic_X_sub_C _).mul ((Polynomial.monic_X_sub_C _).pow (D + 1))
    have hlead_deg : p_lead.natDegree = D + 2 := by
      rw [(Polynomial.monic_X_sub_C _).natDegree_mul ((Polynomial.monic_X_sub_C _).pow (D + 1)),
        Polynomial.natDegree_X_sub_C, (Polynomial.monic_X_sub_C _).natDegree_pow (D + 1),
        Polynomial.natDegree_X_sub_C]
      omega
    have htail_deg : p_tail.degree < p_lead.degree := by
      rw [Polynomial.degree_eq_natDegree hlead_monic.ne_zero, hlead_deg]
      refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      refine (add_le_add Polynomial.degree_C_le Polynomial.degree_map_le).trans_lt ?_
      rw [zero_add, Polynomial.degree_eq_natDegree hB_monic.ne_zero]
      exact_mod_cast (by omega : D < D + 2)
    refine ⟨p_lead - p_tail, hlead_monic.sub_of_left htail_deg, ?_⟩
    have hval_lead : Polynomial.eval₂ (algebraMap P.integers F') x' p_lead =
        (x' - algebraMap K F' a₀) * (x' - algebraMap K F' a₁) ^ (D + 1) := by
      simp [p_lead, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        ← IsScalarTower.algebraMap_apply K P.integers F']
    have hval_tail : Polynomial.eval₂ (algebraMap P.integers F') x' p_tail =
        w'⁻¹ * Polynomial.aeval x' B_poly := by
      simp only [p_tail, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map]
      congr 1
    rw [Polynomial.eval₂_sub, hval_lead, hval_tail, hx'_eq, sub_self]
  have hy'_mem_of_x' : ∀ P : TauCeti.Place K F', x' ∈ P.integers → y' ∈ P.integers := by
    intro P hxP
    refine P.mem_integers_of_isIntegral (R := P.integers) (fun r ↦ r.property) ?_
    let Q := MvPolynomial.mvToBivX K q
    let ev_xP : Polynomial K →+* P.integers :=
      Polynomial.eval₂RingHom (algebraMap K P.integers) ⟨x', hxP⟩
    refine ⟨Q.map ev_xP, hQ_monic.map ev_xP, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp_in : (algebraMap P.integers F').comp ev_xP =
        (Polynomial.aeval (R := K) x').toRingHom := by
      apply Polynomial.ringHom_ext'
      · ext c
        simp [ev_xP]
      · simp [ev_xP]
    rw [hcomp_in]
    let ψ_biv' : Polynomial (Polynomial K) →+* F' :=
      Polynomial.eval₂RingHom (Polynomial.aeval (R := K) x').toRingHom y'
    have hcomp_mv : ψ_biv'.comp (MvPolynomial.mvToBivX K).toRingHom =
        (MvPolynomial.aeval (R := K) ![y', x']).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [ψ_biv']
      · intro i
        fin_cases i
        · simp [ψ_biv']
        · simp [ψ_biv']
    exact (DFunLike.congr_fun hcomp_mv q).trans hq_xy
  have hAq_to_holo : ∀ (T : Set (TauCeti.Place K F')),
      (∀ P ∈ T, w'⁻¹ ∈ P.integers) →
      ∃ j_T : A_q →ₐ[K] TauCeti.holomorphyRing T,
        (j_T (Ideal.Quotient.mk (Ideal.span {q}) (MvPolynomial.X 1)) : F') = x' := by
    intro T hT_winv
    have hxT : x' ∈ TauCeti.holomorphyRing T :=
      TauCeti.mem_holomorphyRing_iff.mpr fun P hP ↦ hx'_mem_of_winv P (hT_winv P hP)
    have hyT : y' ∈ TauCeti.holomorphyRing T :=
      TauCeti.mem_holomorphyRing_iff.mpr fun P hP ↦
        hy'_mem_of_x' P (hx'_mem_of_winv P (hT_winv P hP))
    let ev_T : MvPolynomial (Fin 2) K →ₐ[K] TauCeti.holomorphyRing T :=
      MvPolynomial.aeval ![⟨y', hyT⟩, ⟨x', hxT⟩]
    have hker : ∀ r ∈ Ideal.span {q}, ev_T r = 0 := by
      intro r hr
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
      rw [map_mul]
      suffices hq0 : ev_T q = 0 by rw [hq0, zero_mul]
      apply Subtype.ext
      change (TauCeti.holomorphyRing T).val (ev_T q) = 0
      have hcomp_val : (TauCeti.holomorphyRing T).val.comp ev_T =
          MvPolynomial.aeval ![y', x'] := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        · simp [ev_T]
        · simp [ev_T]
      exact (DFunLike.congr_fun hcomp_val q).trans hq_xy
    refine ⟨Ideal.Quotient.liftₐ (Ideal.span {q}) ev_T hker, ?_⟩
    change (ev_T (MvPolynomial.X 1) : F') = x'
    simp [ev_T]
  let S₁ : Set (TauCeti.Place K F') := {P | z₀ ∈ P.integers}
  let S₂ : Set (TauCeti.Place K F') := {P | z₀⁻¹ ∈ P.integers}
  have h_from_S₁ : ∀ φ₁ : TauCeti.holomorphyRing S₁ →ₐ[K] L,
      ∃ ψ_Aq : A_q →ₐ[K] L,
        Polynomial.aeval
          (ψ_Aq (Ideal.Quotient.mk (Ideal.span {q}) (MvPolynomial.X 1))) B_poly ≠ 0 := by
    intro φ₁
    let z_S₁ : TauCeti.holomorphyRing S₁ := ⟨z₀, TauCeti.mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩
    let w_S₁ : TauCeti.holomorphyRing S₁ := Polynomial.aeval z_S₁ h₀
    have hw_S₁_coe : (w_S₁ : F') = w' := by
      change (TauCeti.holomorphyRing S₁).val w_S₁ = w'
      exact (Polynomial.aeval_algHom_apply
        (TauCeti.holomorphyRing S₁).val z_S₁ h₀).symm.trans hz₀_h₀
    have hφ₁_w_ne : φ₁ w_S₁ ≠ 0 := by
      rw [show φ₁ w_S₁ = Polynomial.aeval (φ₁ z_S₁) h₀ from
        (Polynomial.aeval_algHom_apply φ₁ z_S₁ h₀).symm]
      exact hh₀_no (φ₁ z_S₁)
    let T₁ : Set (TauCeti.Place K F') := S₁ ∩ {P | (w_S₁ : F')⁻¹ ∈ P.integers}
    let ι₁ : TauCeti.holomorphyRing S₁ →ₐ[K] TauCeti.holomorphyRing T₁ :=
      Subalgebra.inclusion (TauCeti.holomorphyRing_antitone Set.inter_subset_left)
    let _ : Algebra (TauCeti.holomorphyRing S₁) (TauCeti.holomorphyRing T₁) :=
      ι₁.toRingHom.toAlgebra
    have : IsScalarTower (TauCeti.holomorphyRing S₁) (TauCeti.holomorphyRing T₁) F' :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsLocalization.Away w_S₁ (TauCeti.holomorphyRing T₁) :=
      TauCeti.isLocalization_away_holomorphyRing_inter hF' w_S₁ (hw_S₁_coe ▸ hw'_ne) rfl
    let ψ₁_ring : TauCeti.holomorphyRing T₁ →+* L :=
      IsLocalization.Away.lift w_S₁ (g := φ₁.toRingHom) (IsUnit.mk0 _ hφ₁_w_ne)
    let ψ₁ : TauCeti.holomorphyRing T₁ →ₐ[K] L :=
      { ψ₁_ring with
        commutes' := fun c ↦ by
          change ψ₁_ring (algebraMap (TauCeti.holomorphyRing S₁) (TauCeti.holomorphyRing T₁)
            (algebraMap K (TauCeti.holomorphyRing S₁) c)) = algebraMap K L c
          rw [IsLocalization.Away.lift_eq]
          exact φ₁.commutes c }
    obtain ⟨j₁, hj₁_x⟩ := hAq_to_holo T₁ (fun P hP ↦ hw_S₁_coe ▸ hP.2)
    refine ⟨ψ₁.comp j₁, ?_⟩
    let x_T₁ := j₁ (Ideal.Quotient.mk (Ideal.span {q}) (MvPolynomial.X 1))
    let winv_T₁ : TauCeti.holomorphyRing T₁ :=
      ⟨w'⁻¹, TauCeti.mem_holomorphyRing_iff.mpr fun _ hP ↦ hw_S₁_coe ▸ hP.2⟩
    have hrel_T₁ : (x_T₁ - algebraMap K _ a₀) * (x_T₁ - algebraMap K _ a₁) ^ (D + 1) =
        winv_T₁ * Polynomial.aeval x_T₁ B_poly := by
      apply Subtype.ext
      change (TauCeti.holomorphyRing T₁).val
          ((x_T₁ - algebraMap K _ a₀) * (x_T₁ - algebraMap K _ a₁) ^ (D + 1)) =
        (TauCeti.holomorphyRing T₁).val (winv_T₁ * Polynomial.aeval x_T₁ B_poly)
      rw [map_mul, map_pow, map_sub, map_sub, AlgHom.commutes, AlgHom.commutes,
        map_mul, (Polynomial.aeval_algHom_apply (TauCeti.holomorphyRing T₁).val x_T₁ B_poly).symm,
        show (TauCeti.holomorphyRing T₁).val x_T₁ = x' from hj₁_x,
        show (TauCeti.holomorphyRing T₁).val winv_T₁ = w'⁻¹ from rfl]
      exact hx'_eq
    intro hB0
    rw [AlgHom.comp_apply] at hB0
    have hrel_L := congrArg ψ₁ hrel_T₁
    rw [map_mul, map_mul, (Polynomial.aeval_algHom_apply ψ₁ x_T₁ B_poly).symm, hB0, mul_zero]
      at hrel_L
    rcases mul_eq_zero.mp hrel_L with hx0 | hx1
    · have hEq : ψ₁ x_T₁ = algebraMap K L a₀ := by
        rwa [map_sub, AlgHom.commutes, sub_eq_zero] at hx0
      rw [hEq, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
        map_eq_zero_iff _ (algebraMap K L).injective] at hB0
      exact ha₀_B hB0
    · have hEq : ψ₁ x_T₁ = algebraMap K L a₁ := by
        rw [map_pow] at hx1
        have hsub0 := (pow_eq_zero_iff (by omega)).mp hx1
        rwa [map_sub, AlgHom.commutes, sub_eq_zero] at hsub0
      rw [hEq, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
        map_eq_zero_iff _ (algebraMap K L).injective] at hB0
      exact ha₁_B hB0
  have hcov := TauCeti.AlgebraicGeometry.twoChartModel.range_ιFinite_union_range_ιInfinity
    hF' hz₀_ne
  have hmem_univ : pt.hom (IsLocalRing.closedPoint L) ∈
      Set.range (TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF' hz₀_ne) ∪
        Set.range (TauCeti.AlgebraicGeometry.twoChartModel.ιInfinity hF' hz₀_ne) := by
    rw [hcov]
    trivial
  rcases hmem_univ with hfin | hinf
  · obtain ⟨z_hom, hz_hom⟩ :=
      (Scheme.Hom.exists_lift_of_isPreimmersion
        (TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF' hz₀_ne) pt.hom).mpr hfin
    let pt₁ : (Spec.map (CommRingCat.ofHom
        (algebraMap K (TauCeti.holomorphyRing S₁)))).RationalPoint L :=
      ⟨z_hom, by
        rw [← TauCeti.AlgebraicGeometry.twoChartModel.ιFinite_over hF' hz₀_ne, ← Category.assoc,
          hz_hom, pt.comp_eq]⟩
    exact h_from_S₁ (Scheme.Hom.rationalPointSpecEquivAlgHom pt₁)
  · obtain ⟨z_hom, hz_hom⟩ :=
      (Scheme.Hom.exists_lift_of_isPreimmersion
        (TauCeti.AlgebraicGeometry.twoChartModel.ιInfinity hF' hz₀_ne) pt.hom).mpr hinf
    let pt₂ : (Spec.map (CommRingCat.ofHom
        (algebraMap K (TauCeti.holomorphyRing S₂)))).RationalPoint L :=
      ⟨z_hom, by
        rw [← TauCeti.AlgebraicGeometry.twoChartModel.ιInfinity_over hF' hz₀_ne, ← Category.assoc,
          hz_hom, pt.comp_eq]⟩
    let φ₂ : TauCeti.holomorphyRing S₂ →ₐ[K] L := Scheme.Hom.rationalPointSpecEquivAlgHom pt₂
    let zinv_S₂ : TauCeti.holomorphyRing S₂ :=
      ⟨z₀⁻¹, TauCeti.mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩
    by_cases hzinv0 : φ₂ zinv_S₂ = 0
    · let m := h₀.natDegree
      have hm_pos : 1 ≤ m := hh₀_irr.natDegree_pos
      let u_inf : TauCeti.holomorphyRing S₂ :=
        1 + ∑ i ∈ Finset.range m,
          algebraMap K (TauCeti.holomorphyRing S₂) (h₀.coeff i) * zinv_S₂ ^ (m - i)
      have hu_inf_coe : (u_inf : F') = w' * (z₀⁻¹) ^ m := by
        have haev_h₀ :
            w' = z₀ ^ m + ∑ i ∈ Finset.range m, algebraMap K F' (h₀.coeff i) * z₀ ^ i := by
          rw [← hz₀_h₀, Polynomial.aeval_eq_sum_range, show h₀.natDegree = m from rfl,
            Finset.sum_range_succ,
            show h₀.coeff m = h₀.leadingCoeff from Polynomial.coeff_natDegree,
            hh₀_monic.leadingCoeff, one_smul]
          simp only [Algebra.smul_def, add_comm]
        have hu_lhs : (u_inf : F') =
            1 + ∑ i ∈ Finset.range m, algebraMap K F' (h₀.coeff i) * (z₀⁻¹) ^ (m - i) := by
          change (TauCeti.holomorphyRing S₂).val u_inf = _
          simp only [u_inf, map_add, map_one, map_sum, map_mul, map_pow, AlgHom.commutes]
          rfl
        rw [hu_lhs, haev_h₀, add_mul, ← mul_pow, mul_inv_cancel₀ hz₀_ne, one_pow, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have hsplit : (z₀⁻¹) ^ m = (z₀⁻¹) ^ i * (z₀⁻¹) ^ (m - i) := by
          rw [← pow_add, Nat.add_sub_of_le hi.le]
        rw [mul_assoc, hsplit, ← mul_assoc (z₀ ^ i), ← mul_pow, mul_inv_cancel₀ hz₀_ne,
          one_pow, one_mul]
      have hu_inf_ne : (u_inf : F') ≠ 0 :=
        hu_inf_coe ▸ mul_ne_zero hw'_ne (pow_ne_zero m (inv_ne_zero hz₀_ne))
      have hφ₂_u : φ₂ u_inf = 1 := by
        simp only [u_inf, map_add, map_one, map_sum, map_mul, map_pow, hzinv0]
        have hsum0 : ∑ x ∈ Finset.range m,
            φ₂ (algebraMap K (TauCeti.holomorphyRing S₂) (h₀.coeff x)) * (0 : L) ^ (m - x) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [zero_pow (by omega), mul_zero]
        rw [hsum0, add_zero]
      let T₂ : Set (TauCeti.Place K F') := S₂ ∩ {P | (u_inf : F')⁻¹ ∈ P.integers}
      let ι₂ : TauCeti.holomorphyRing S₂ →ₐ[K] TauCeti.holomorphyRing T₂ :=
        Subalgebra.inclusion (TauCeti.holomorphyRing_antitone Set.inter_subset_left)
      let _ : Algebra (TauCeti.holomorphyRing S₂) (TauCeti.holomorphyRing T₂) :=
        ι₂.toRingHom.toAlgebra
      have : IsScalarTower (TauCeti.holomorphyRing S₂) (TauCeti.holomorphyRing T₂) F' :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have : IsLocalization.Away u_inf (TauCeti.holomorphyRing T₂) :=
        TauCeti.isLocalization_away_holomorphyRing_inter hF' u_inf hu_inf_ne rfl
      let ψ₂_ring : TauCeti.holomorphyRing T₂ →+* L :=
        IsLocalization.Away.lift u_inf (g := φ₂.toRingHom) (by
          rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ₂_u]
          exact isUnit_one)
      let ψ₂ : TauCeti.holomorphyRing T₂ →ₐ[K] L :=
        { ψ₂_ring with
          commutes' := fun c ↦ by
            change ψ₂_ring (algebraMap (TauCeti.holomorphyRing S₂) (TauCeti.holomorphyRing T₂)
              (algebraMap K (TauCeti.holomorphyRing S₂) c)) = algebraMap K L c
            rw [IsLocalization.Away.lift_eq]
            exact φ₂.commutes c }
      have hwinv_eq : w'⁻¹ = (z₀⁻¹) ^ m * (u_inf : F')⁻¹ := by
        rw [hu_inf_coe, mul_inv_rev, mul_inv_cancel_left₀ (pow_ne_zero m (inv_ne_zero hz₀_ne))]
      have hT₂_winv : ∀ P ∈ T₂, w'⁻¹ ∈ P.integers := fun P hP ↦ by
        rw [hwinv_eq]
        exact mul_mem (pow_mem hP.1 m) hP.2
      obtain ⟨j₂, hj₂_x⟩ := hAq_to_holo T₂ hT₂_winv
      refine ⟨ψ₂.comp j₂, ?_⟩
      let x_T₂ := j₂ (Ideal.Quotient.mk (Ideal.span {q}) (MvPolynomial.X 1))
      let zinv_T₂ : TauCeti.holomorphyRing T₂ := ι₂ zinv_S₂
      let uinv_T₂ : TauCeti.holomorphyRing T₂ :=
        ⟨(u_inf : F')⁻¹, TauCeti.mem_holomorphyRing_iff.mpr fun _ hP ↦ hP.2⟩
      have hrel_T₂ : (x_T₂ - algebraMap K _ a₀) * (x_T₂ - algebraMap K _ a₁) ^ (D + 1) =
          zinv_T₂ ^ m * uinv_T₂ * Polynomial.aeval x_T₂ B_poly := by
        apply Subtype.ext
        change (TauCeti.holomorphyRing T₂).val
            ((x_T₂ - algebraMap K _ a₀) * (x_T₂ - algebraMap K _ a₁) ^ (D + 1)) =
          (TauCeti.holomorphyRing T₂).val (zinv_T₂ ^ m * uinv_T₂ * Polynomial.aeval x_T₂ B_poly)
        rw [map_mul, map_pow, map_sub, map_sub, AlgHom.commutes, AlgHom.commutes,
          map_mul, map_mul, map_pow,
          (Polynomial.aeval_algHom_apply (TauCeti.holomorphyRing T₂).val x_T₂ B_poly).symm,
          show (TauCeti.holomorphyRing T₂).val x_T₂ = x' from hj₂_x,
          show (TauCeti.holomorphyRing T₂).val zinv_T₂ = z₀⁻¹ from rfl,
          show (TauCeti.holomorphyRing T₂).val uinv_T₂ = (u_inf : F')⁻¹ from rfl, ← hwinv_eq]
        exact hx'_eq
      have hψ₂_zinv : ψ₂ zinv_T₂ = 0 := by
        change ψ₂_ring (algebraMap (TauCeti.holomorphyRing S₂) (TauCeti.holomorphyRing T₂)
          zinv_S₂) = 0
        rw [IsLocalization.Away.lift_eq]
        exact hzinv0
      have hrel_L := congrArg ψ₂ hrel_T₂
      have hrhs0 : ψ₂ (zinv_T₂ ^ m * uinv_T₂ * Polynomial.aeval x_T₂ B_poly) = 0 := by
        rw [map_mul, map_mul, map_pow, hψ₂_zinv, zero_pow (by omega), zero_mul, zero_mul]
      rw [hrhs0, map_mul] at hrel_L
      intro hB0
      rw [AlgHom.comp_apply] at hB0
      rcases mul_eq_zero.mp hrel_L with hx0 | hx1
      · have hEq : ψ₂ x_T₂ = algebraMap K L a₀ := by
          rwa [map_sub, AlgHom.commutes, sub_eq_zero] at hx0
        rw [hEq, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
          map_eq_zero_iff _ (algebraMap K L).injective] at hB0
        exact ha₀_B hB0
      · have hEq : ψ₂ x_T₂ = algebraMap K L a₁ := by
          rw [map_pow] at hx1
          have hsub0 := (pow_eq_zero_iff (by omega)).mp hx1
          rwa [map_sub, AlgHom.commutes, sub_eq_zero] at hsub0
        rw [hEq, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
          map_eq_zero_iff _ (algebraMap K L).injective] at hB0
        exact ha₁_B hB0
    · let T₂' : Set (TauCeti.Place K F') := S₂ ∩ {P | (zinv_S₂ : F')⁻¹ ∈ P.integers}
      let ι₂' : TauCeti.holomorphyRing S₂ →ₐ[K] TauCeti.holomorphyRing T₂' :=
        Subalgebra.inclusion (TauCeti.holomorphyRing_antitone Set.inter_subset_left)
      let _ : Algebra (TauCeti.holomorphyRing S₂) (TauCeti.holomorphyRing T₂') :=
        ι₂'.toRingHom.toAlgebra
      have : IsScalarTower (TauCeti.holomorphyRing S₂) (TauCeti.holomorphyRing T₂') F' :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have : IsLocalization.Away zinv_S₂ (TauCeti.holomorphyRing T₂') :=
        TauCeti.isLocalization_away_holomorphyRing_inter hF' zinv_S₂ (inv_ne_zero hz₀_ne) rfl
      let ψ₂'_ring : TauCeti.holomorphyRing T₂' →+* L :=
        IsLocalization.Away.lift zinv_S₂ (g := φ₂.toRingHom) (IsUnit.mk0 _ hzinv0)
      let ψ₂' : TauCeti.holomorphyRing T₂' →ₐ[K] L :=
        { ψ₂'_ring with
          commutes' := fun c ↦ by
            change ψ₂'_ring (algebraMap (TauCeti.holomorphyRing S₂) (TauCeti.holomorphyRing T₂')
              (algebraMap K (TauCeti.holomorphyRing S₂) c)) = algebraMap K L c
            rw [IsLocalization.Away.lift_eq]
            exact φ₂.commutes c }
      have hsub_S₁ : T₂' ⊆ S₁ := fun P hP ↦ by
        have h1 : (z₀⁻¹)⁻¹ ∈ P.integers := hP.2
        rwa [inv_inv] at h1
      exact h_from_S₁ (ψ₂'.comp (Subalgebra.inclusion (TauCeti.holomorphyRing_antitone hsub_S₁)))

/-- **Bivariate Kummer Curve Lift**: over a characteristic-zero field `K` and a `K`-algebra field
`L` in which a monic irreducible polynomial `h₀ ∈ K[X]` has no root, if every geometrically
integral regular proper curve over `K` admits an `L`-rational point, then any absolutely
irreducible polynomial `q ∈ K[X_0, X_1]` monic in `X_0` together with any `q_b` not divisible by
`q` possesses an `L`-point `v` with `q(v) = 0` and `q_b(v) ≠ 0`. -/
theorem exists_bivariate_eval_of_forall_curve {K L : Type u} [Field K] [CharZero K]
    [Field L] [Algebra K L] {h₀ : Polynomial K} (hh₀_monic : h₀.Monic) (hh₀_irr : Irreducible h₀)
    (hh₀_no : ∀ a : L, Polynomial.aeval a h₀ ≠ 0)
    (hcurves : ∀ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat K)
      [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))],
      Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L))
    {q q_b : MvPolynomial (Fin 2) K} (hq_abs : q.IsAbsolutelyIrreducible)
    (hQ_monic : (MvPolynomial.mvToBivX K q).Monic) (hq_ndvd : ¬ q ∣ q_b) :
    ∃ v : Fin 2 → L, MvPolynomial.aeval v q = 0 ∧ MvPolynomial.aeval v q_b ≠ 0 := by
  classical
  let A_q := MvPolynomial (Fin 2) K ⧸ Ideal.span {q}
  have : IsDomain A_q := (Ideal.Quotient.isDomain_iff_prime _).mpr
    ((Ideal.span_singleton_prime hq_abs.ne_zero).mpr hq_abs.irreducible.prime)
  let F := FractionRing A_q
  have : Algebra.IsRegularExtension K F := isRegularExtension_fractionRing_quotient_span hq_abs
  obtain ⟨hx_trans, hy_int, htop_F⟩ :=
    isFunctionField_fractionRing_bivariate hq_abs.irreducible hQ_monic
  let mkQ : MvPolynomial (Fin 2) K →ₐ[K] F :=
    (IsScalarTower.toAlgHom K A_q F).comp (Ideal.Quotient.mkₐ K (Ideal.span {q}))
  let x : F := mkQ (MvPolynomial.X 1)
  let y : F := mkQ (MvPolynomial.X 0)
  change Transcendental K x at hx_trans
  change _root_.IsIntegral K⟮x⟯ y at hy_int
  change K⟮x⟯⟮y⟯ = ⊤ at htop_F
  have : FiniteDimensional K⟮x⟯ K⟮x⟯⟮y⟯ := IntermediateField.adjoin.finiteDimensional hy_int
  have : FiniteDimensional K⟮x⟯ F :=
    Module.Finite.equiv (IntermediateField.equivOfEq htop_F |>.trans
      IntermediateField.topEquiv).toLinearEquiv
  have hF : TauCeti.IsFunctionField K F :=
    TauCeti.IsFunctionField.of_finiteDimensional_adjoin hx_trans
  obtain ⟨B_poly, p_inv, hB_monic, hp_inv⟩ :=
    exists_monic_mul_inv_eq_aeval_quotient hq_abs.irreducible hQ_monic hq_ndvd
  obtain ⟨a₀, a₁, q₀, ha₀_B, ha₁_B, hord_w⟩ :=
    exists_unramified_pair_and_place hF hx_trans hB_monic
  let D := B_poly.natDegree
  let w : F := Polynomial.aeval x B_poly /
    ((x - algebraMap K F a₀) * (x - algebraMap K F a₁) ^ (D + 1))
  let P_w : Polynomial F := h₀.map (algebraMap K F) - Polynomial.C w
  have hPw_deg : P_w.natDegree = h₀.natDegree := by
    refine (Polynomial.natDegree_sub_eq_left_of_natDegree_lt ?_).trans
      (hh₀_monic.natDegree_map (algebraMap K F))
    rw [hh₀_monic.natDegree_map, Polynomial.natDegree_C]
    exact hh₀_irr.natDegree_pos
  let G : Polynomial F := P_w.factor
  have : Fact (Irreducible G) := Polynomial.fact_irreducible_factor P_w
  have hG_dvd : G ∣ P_w :=
    Polynomial.factor_dvd_of_natDegree_ne_zero (hPw_deg ▸ hh₀_irr.natDegree_pos.ne')
  obtain ⟨hF', hreg_F', hz₀_trans⟩ :=
    kummer_factor_regular_extension hF hord_w hh₀_monic hh₀_irr hh₀_no hG_dvd
  let F' := AdjoinRoot G
  let z₀ : F' := AdjoinRoot.root G
  change Transcendental K z₀ at hz₀_trans
  have hz₀_h₀ : Polynomial.aeval z₀ h₀ = algebraMap F F' w := by
    obtain ⟨H, hH⟩ := hG_dvd
    have h0 : Polynomial.aeval z₀ P_w = 0 := by
      rw [hH, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    have h1 : Polynomial.aeval z₀ (h₀.map (algebraMap K F)) - algebraMap F F' w = 0 := by
      simpa [P_w] using h0
    rw [Polynomial.aeval_map_algebraMap] at h1
    exact sub_eq_zero.mp h1
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hz₀_trans (h0 ▸ isAlgebraic_zero)
  let X_C := TauCeti.AlgebraicGeometry.twoChartModel hF' hz₀_ne
  have : X_C.IsCurveOver K := TauCeti.AlgebraicGeometry.twoChartModel.isCurveOver hz₀_trans
  let C_curve : TauCeti.AlgebraicGeometry.RegularProperCurveCat K := ⟨X_C⟩
  have : Algebra.IsRegularExtension K X_C.functionField :=
    (TauCeti.AlgebraicGeometry.twoChartModel.functionFieldEquiv hz₀_trans).symm.isRegularExtension
  have : GeometricallyIntegral (C_curve.toScheme ↘ Spec (.of K)) :=
    (Scheme.geometricallyIntegral_iff_isRegularExtension_functionField K X_C).mpr inferInstance
  obtain ⟨pt⟩ := hcurves C_curve
  let x' : F' := algebraMap F F' x
  let y' : F' := algebraMap F F' y
  let w' : F' := algebraMap F F' w
  change q₀.ord w = -1 at hord_w
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    rw [hw0, q₀.ord_zero] at hord_w
    omega
  have hw'_ne : w' ≠ 0 := (map_ne_zero_iff _ (algebraMap F F').injective).mpr hw_ne
  have hq_xy : MvPolynomial.aeval ![y', x'] q = 0 := by
    have hcomp : MvPolynomial.aeval ![y', x'] = (IsScalarTower.toAlgHom K F F').comp mkQ := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [y', y]
      · simp [x', x]
    rw [hcomp, AlgHom.comp_apply]
    change algebraMap F F' (algebraMap A_q F (Ideal.Quotient.mk (Ideal.span {q}) q)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self q), map_zero, map_zero]
  have hx'_eq : (x' - algebraMap K F' a₀) * (x' - algebraMap K F' a₁) ^ (D + 1) =
      w'⁻¹ * Polynomial.aeval x' B_poly := by
    have hden_ne : (x - algebraMap K F a₀) * (x - algebraMap K F a₁) ^ (D + 1) ≠ 0 :=
      mul_ne_zero (fun h0 ↦ hx_trans (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a₀))
        (pow_ne_zero _ (fun h0 ↦ hx_trans (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a₁)))
    have hw_mul : w * ((x - algebraMap K F a₀) * (x - algebraMap K F a₁) ^ (D + 1)) =
        Polynomial.aeval x B_poly := div_mul_cancel₀ _ hden_ne
    have haev_x' : algebraMap F F' (Polynomial.aeval x B_poly) = Polynomial.aeval x' B_poly :=
      (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K F F') x B_poly).symm
    have hw'_mul : w' * ((x' - algebraMap K F' a₀) * (x' - algebraMap K F' a₁) ^ (D + 1)) =
        Polynomial.aeval x' B_poly := by
      have hmap := congrArg (algebraMap F F') hw_mul
      simpa only [map_mul, map_sub, map_pow, ← IsScalarTower.algebraMap_apply K F F',
        haev_x', x', w'] using hmap
    rw [← hw'_mul, inv_mul_cancel_left₀ hw'_ne]
  obtain ⟨ψ_Aq, hB_nz⟩ := exists_algHom_quotient_of_kummer_point hF' hh₀_monic hh₀_irr hh₀_no
    hB_monic ha₀_B ha₁_B hQ_monic hz₀_ne hw'_ne hz₀_h₀ hq_xy hx'_eq pt
  let v : Fin 2 → L :=
    ![ψ_Aq (Ideal.Quotient.mk (Ideal.span {q}) (MvPolynomial.X 0)),
      ψ_Aq (Ideal.Quotient.mk (Ideal.span {q}) (MvPolynomial.X 1))]
  have hv_eq : MvPolynomial.aeval v = ψ_Aq.comp (Ideal.Quotient.mkₐ K (Ideal.span {q})) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [v]
    · simp [v]
  refine ⟨v, ?_, ?_⟩
  · rw [hv_eq, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self q), map_zero]
  · rw [hv_eq, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    intro hqb0
    have hmul := congrArg ψ_Aq hp_inv
    rw [map_mul, hqb0, mul_zero,
      (Polynomial.aeval_algHom_apply ψ_Aq _ B_poly).symm] at hmul
    exact hB_nz hmul.symm

end LayerTwoBivariate

/-! ### 3. Multivariate Bertini plane-slicing for monic separable hypersurfaces -/

section LayerThreeBertiniSlice

private theorem finSuccEquiv_map_aeval {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {m : ℕ} (q : MvPolynomial (Fin (m + 1)) K) (w : Fin m → A) :
    (MvPolynomial.finSuccEquiv K m q).map (MvPolynomial.aeval w).toRingHom =
      MvPolynomial.fiberPoly q w := by
  rw [MvPolynomial.fiberPoly_eq_eval₂]
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C, ← MvPolynomial.algebraMap_eq,
      (MvPolynomial.finSuccEquiv K m).commutes]
    simp
  | add p r hp hr =>
    rw [map_add, Polynomial.map_add, MvPolynomial.eval₂_add, hp, hr]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, MvPolynomial.eval₂_mul, hp, MvPolynomial.eval₂_X]
    cases i using Fin.cases with
    | zero => simp [MvPolynomial.finSuccEquiv_X_zero]
    | succ j => simp [MvPolynomial.finSuccEquiv_X_succ]

private theorem eval_fiberPoly {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {m : ℕ} (q : MvPolynomial (Fin (m + 1)) K) (w : Fin m → A) (x : A) :
    (MvPolynomial.fiberPoly q w).eval x = MvPolynomial.aeval (Fin.cases x w) q := by
  rw [MvPolynomial.fiberPoly_eq_eval₂, MvPolynomial.aeval_def, ← Polynomial.coe_evalRingHom,
    MvPolynomial.hom_eval₂]
  congr 1
  · ext c
    simp
  · ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp

/-- **Monic Bertini–Kummer Hypersurface Lift**: over a characteristic-zero field `K` and a
`K`-algebra field `L` in which a monic irreducible polynomial `h₀ ∈ K[X]` has no root, if every
geometrically integral regular proper curve over `K` admits an `L`-rational point, then any
absolutely irreducible polynomial `g ∈ K[X_0, …, X_m]` with `X_0`-monic leading coefficient `1` of
total degree and `pderiv 0 g ≠ 0`, together with any `g_b` not divisible by `g`, possesses an
`L`-point `v` with `g(v) = 0` and `g_b(v) ≠ 0`. -/
theorem exists_eval_of_monic_pderiv_ne_zero
    {K L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L]
    (hcurves : ∀ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat K)
      [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))],
      Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L))
    {h₀ : Polynomial K} (hh₀_monic : h₀.Monic) (hh₀_irr : Irreducible h₀)
    (hh₀_no : ∀ a : L, Polynomial.aeval a h₀ ≠ 0)
    {m : ℕ} {g g_b : MvPolynomial (Fin (m + 1)) K} (hg : g.IsAbsolutelyIrreducible)
    (hg_lead : g.coeff (Finsupp.single 0 g.totalDegree) = 1)
    (hp0 : MvPolynomial.pderiv 0 g ≠ 0) (hndvd : ¬ (g ∣ g_b)) :
    ∃ v : Fin (m + 1) → L, MvPolynomial.aeval v g = 0 ∧ MvPolynomial.aeval v g_b ≠ 0 := by
  classical
  set d := g.totalDegree
  have hd_pos : 1 ≤ d := hg.totalDegree_pos
  set P_g := MvPolynomial.finSuccEquiv K m g
  set P_b := MvPolynomial.finSuccEquiv K m g_b
  have hPg_eq : P_g = MvPolynomial.fiberPoly g MvPolynomial.X := by
    simpa [P_g, MvPolynomial.aeval_X_left] using
      finSuccEquiv_map_aeval g (MvPolynomial.X : Fin m → MvPolynomial (Fin m) K)
  have hPg_monic : P_g.Monic := hPg_eq ▸ MvPolynomial.fiberPoly_monic le_rfl hg_lead MvPolynomial.X
  have hPg_deg : P_g.natDegree = d :=
    hPg_eq ▸ MvPolynomial.fiberPoly_natDegree le_rfl hg_lead MvPolynomial.X
  have hndvd_P : ¬ (P_g ∣ P_b) := by
    rintro ⟨q, hq⟩
    apply hndvd
    refine ⟨(MvPolynomial.finSuccEquiv K m).symm q, (MvPolynomial.finSuccEquiv K m).injective ?_⟩
    rw [map_mul, (MvPolynomial.finSuccEquiv K m).apply_symm_apply]
    exact hq
  set rem_b := P_b %ₘ P_g
  set q_b := P_b /ₘ P_g
  have hrem_ne : rem_b ≠ 0 := mt (Polynomial.modByMonic_eq_zero_iff_dvd hPg_monic).mp hndvd_P
  have hdiv_eq : rem_b + P_g * q_b = P_b := Polynomial.modByMonic_add_div P_b P_g
  have hrem_nat : rem_b.natDegree < d := by
    have hlt := Polynomial.degree_modByMonic_lt P_b hPg_monic
    rw [Polynomial.degree_eq_natDegree hrem_ne, Polynomial.degree_eq_natDegree hPg_monic.ne_zero,
      hPg_deg] at hlt
    exact Nat.cast_lt.mp hlt
  by_cases hd1 : d = 1
  · have hrem_nat0 : rem_b.natDegree = 0 := by omega
    have hrem_C : rem_b = Polynomial.C (rem_b.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hrem_nat0
    have hc0_ne : rem_b.coeff 0 ≠ 0 := fun h0 ↦ hrem_ne (by rw [hrem_C, h0, map_zero])
    obtain ⟨u', hu'⟩ := MvPolynomial.exists_eval_ne_zero hc0_ne
    let w_L : Fin m → L := algebraMap K L ∘ u'
    have haev_w : ∀ p : MvPolynomial (Fin m) K,
        MvPolynomial.aeval w_L p = algebraMap K L (MvPolynomial.eval u' p) := by
      intro p
      have hcomp : MvPolynomial.aeval w_L =
          (Algebra.ofId K L).comp (MvPolynomial.aeval u') :=
        MvPolynomial.algHom_ext fun j ↦ by simp [w_L]
      rw [hcomp, AlgHom.comp_apply, Algebra.ofId_apply]
      rfl
    let fib_g := MvPolynomial.fiberPoly g w_L
    have hfib_monic : fib_g.Monic := MvPolynomial.fiberPoly_monic le_rfl hg_lead w_L
    have hfib_deg : fib_g.natDegree = 1 :=
      (MvPolynomial.fiberPoly_natDegree le_rfl hg_lead w_L).trans hd1
    let x_L : L := - fib_g.coeff 0
    have hfib_root : fib_g.eval x_L = 0 := by
      rw [Polynomial.eq_X_add_C_of_degree_le_one
        (Polynomial.degree_le_of_natDegree_le hfib_deg.le),
        show fib_g.coeff 1 = 1 from hfib_deg ▸ hfib_monic.leadingCoeff]
      simp [x_L]
    have hfib_b_eq : MvPolynomial.fiberPoly g_b w_L =
        Polynomial.C (MvPolynomial.aeval w_L (rem_b.coeff 0)) +
          fib_g * q_b.map (MvPolynomial.aeval w_L).toRingHom := by
      have hmap := congrArg (Polynomial.map (MvPolynomial.aeval w_L).toRingHom) hdiv_eq
      rw [Polynomial.map_add, Polynomial.map_mul, finSuccEquiv_map_aeval, finSuccEquiv_map_aeval,
        hrem_C, Polynomial.map_C] at hmap
      exact hmap.symm
    refine ⟨Fin.cases x_L w_L, ?_, ?_⟩
    · rw [← eval_fiberPoly, hfib_root]
    · rw [← eval_fiberPoly, hfib_b_eq, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        hfib_root, zero_mul, add_zero, haev_w]
      exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hu'
  · have hd2 : 2 ≤ d := by omega
    obtain ⟨k, hk_mem⟩ := Polynomial.support_nonempty.mpr hrem_ne
    have hk_ne : rem_b.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk_mem
    obtain ⟨hdiscr_ne, -, hdiscr_sep⟩ :=
      MvPolynomial.discr_finSuccEquiv_props hd_pos hg.irreducible le_rfl hg_lead hp0
    obtain ⟨w₀, hw₀⟩ := MvPolynomial.exists_eval_ne_zero (mul_ne_zero hdiscr_ne hk_ne)
    rw [map_mul, mul_ne_zero_iff] at hw₀
    have hsep₀ : (MvPolynomial.fiberPoly g w₀).Separable := hdiscr_sep w₀ hw₀.1
    let Ω := AlgebraicClosure K
    let g_Ω : MvPolynomial (Fin (m + 1)) Ω := g.map (algebraMap K Ω)
    let w_Ω : Fin m → Ω := algebraMap K Ω ∘ w₀
    have hgΩ_irr : Irreducible g_Ω := MvPolynomial.isAbsolutelyIrreducible_iff.mp hg
    have hgΩ_deg : g_Ω.totalDegree ≤ d := by
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun s hs ↦ MvPolynomial.le_totalDegree ?_
      rw [MvPolynomial.mem_support_iff] at hs ⊢
      exact fun h0 ↦ hs (by rw [MvPolynomial.coeff_map, h0, map_zero])
    have hgΩ_lead : g_Ω.coeff (Finsupp.single 0 d) = 1 := by
      rw [MvPolynomial.coeff_map, hg_lead, map_one]
    have hsep_Ω : (MvPolynomial.fiberPoly g_Ω w_Ω).Separable := by
      rw [MvPolynomial.fiberPoly_map_algebraMap]
      exact hsep₀.map
    obtain ⟨Φ, hΦ_ne, -, hΦ_irr⟩ :=
      MvPolynomial.exists_bertini_irreducible_poly hd2 hgΩ_irr hgΩ_deg hgΩ_lead hsep_Ω
    obtain ⟨u₀, hu₀⟩ := exists_eval_algebraMap_ne_zero_of_infinite (K := K) hΦ_ne
    have hslice_irr : (MvPolynomial.sliceMv g w₀ u₀).IsAbsolutelyIrreducible := by
      rw [MvPolynomial.isAbsolutelyIrreducible_iff, ← MvPolynomial.sliceMv_map_algebraMap]
      exact hΦ_irr (algebraMap K Ω ∘ u₀) hu₀
    have hslice_monic : (MvPolynomial.mvToBivX K (MvPolynomial.sliceMv g w₀ u₀)).Monic := by
      rw [MvPolynomial.mvToBivX_sliceMv]
      exact MvPolynomial.sliceXY_monic le_rfl hg_lead w₀ u₀
    have hslice_ndvd : ¬ (MvPolynomial.sliceMv g w₀ u₀ ∣ MvPolynomial.sliceMv g_b w₀ u₀) := by
      rintro ⟨h_q, hh_q⟩
      have hfib_dvd : MvPolynomial.fiberPoly g w₀ ∣ MvPolynomial.fiberPoly g_b w₀ := by
        refine ⟨(MvPolynomial.mvToBivX K h_q).map (Polynomial.evalRingHom 0), ?_⟩
        have h1 := congrArg
          (fun p ↦ (MvPolynomial.mvToBivX K p).map (Polynomial.evalRingHom 0)) hh_q
        rw [map_mul, Polynomial.map_mul, MvPolynomial.mvToBivX_sliceMv,
          MvPolynomial.mvToBivX_sliceMv, MvPolynomial.sliceXY_map_eval_zero,
          MvPolynomial.sliceXY_map_eval_zero] at h1
        exact h1
      have haev_eq : (MvPolynomial.aeval w₀).toRingHom = MvPolynomial.eval w₀ := rfl
      have hmap := congrArg (Polynomial.map (MvPolynomial.aeval w₀).toRingHom) hdiv_eq
      rw [Polynomial.map_add, Polynomial.map_mul, finSuccEquiv_map_aeval, finSuccEquiv_map_aeval,
        haev_eq] at hmap
      have hdvd_rem : MvPolynomial.fiberPoly g w₀ ∣ rem_b.map (MvPolynomial.eval w₀) := by
        rw [eq_sub_of_add_eq hmap]
        exact dvd_sub hfib_dvd (dvd_mul_right _ _)
      have hrem_w_ne : rem_b.map (MvPolynomial.eval w₀) ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : Polynomial K ↦ p.coeff k) h0
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
        exact hw₀.2 hc
      have hrem_w_deg : (rem_b.map (MvPolynomial.eval w₀)).natDegree < d :=
        Polynomial.natDegree_map_le.trans_lt hrem_nat
      have hfib_w_deg : (MvPolynomial.fiberPoly g w₀).natDegree = d :=
        MvPolynomial.fiberPoly_natDegree le_rfl hg_lead w₀
      have hle := Polynomial.natDegree_le_of_dvd hdvd_rem hrem_w_ne
      omega
    obtain ⟨v₂, hv₂_g, hv₂_b⟩ := exists_bivariate_eval_of_forall_curve hh₀_monic hh₀_irr
      hh₀_no hcurves hslice_irr hslice_monic hslice_ndvd
    let v : Fin (m + 1) → L :=
      Fin.cases (v₂ 0) (fun j ↦ algebraMap K L (w₀ j) + algebraMap K L (u₀ j) * v₂ 1)
    have haev_slice : ∀ p : MvPolynomial (Fin (m + 1)) K,
        MvPolynomial.aeval v p = MvPolynomial.aeval v₂ (MvPolynomial.sliceMv p w₀ u₀) := fun p ↦ by
      have hv₂_eq : ![v₂ 0, v₂ 1] = v₂ := by
        ext i
        fin_cases i
        · rfl
        · rfl
      have heval_eq :
          MvPolynomial.aeval v₂ ((MvPolynomial.sliceMv p w₀ u₀).map (algebraMap K L)) =
            MvPolynomial.eval v₂ ((MvPolynomial.sliceMv p w₀ u₀).map (algebraMap K L)) := rfl
      rw [← MvPolynomial.aeval_map_algebraMap L v₂ (MvPolynomial.sliceMv p w₀ u₀), heval_eq,
        show (MvPolynomial.sliceMv p w₀ u₀).map (algebraMap K L) =
          MvPolynomial.sliceMv p (algebraMap K L ∘ w₀) (algebraMap K L ∘ u₀) from
            MvPolynomial.sliceMv_map (Algebra.ofId K L) p w₀ u₀,
        ← hv₂_eq, MvPolynomial.eval_sliceMv]
      rfl
    exact ⟨v, (haev_slice g).trans hv₂_g, fun h0 ↦ hv₂_b ((haev_slice g_b).symm.trans h0)⟩

end LayerThreeBertiniSlice

end PaperLib.AlgebraicGeometry
