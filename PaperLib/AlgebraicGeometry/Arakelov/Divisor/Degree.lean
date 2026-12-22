module

public import PaperLib.AlgebraicGeometry.Arakelov.Divisor.Basic
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import TauCeti.RingTheory.DedekindDomain.Factorization

import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Metrized Fractional Ideals, Global Sections, and Arakelov Degree

For an Arakelov divisor $D = (D_{\mathrm{fin}}, D_\infty) \in \mathrm{Div}_{\mathrm{Ar}}(K)$ over
a number field $K$, this module attaches the invertible fractional ideal
$\mathcal{O}_K(D) := \prod_{\mathfrak{p}} \mathfrak{p}^{-D_{\mathrm{fin}}(\mathfrak{p})}$, the
purely finite section `ofFractionalIdeal`, the placewise archimedean norms
$\lVert f \rVert_{D, w} := \lvert f \rvert_w \exp(-D_\infty(w))$, the global section set
$H^0_{\mathrm{Ar}}(D)$ together with its finiteness via Minkowski's ideal lattice, the Arakelov
degree homomorphism $\widehat{\deg} : \mathrm{Div}_{\mathrm{Ar}}(K) \to+ \mathbb{R}$, the
exponential Arakelov norm $\mathfrak{N}(D) := \exp(\widehat{\deg}(D))$, and the ideal-norm
cancellation identity $\mathrm{N}(\mathcal{O}_K(D)) \cdot \mathfrak{N}(D) = \exp(\sum_w n_w
D_\infty(w))$.

## Main declarations

- `NumberField.ArakelovDivisor.fractionalIdeal`, `NumberField.ArakelovDivisor.ofFractionalIdeal`,
  `NumberField.ArakelovDivisor.coe_mem_fractionalIdeal_iff`: invertible fractional ideal
  $\mathcal{O}_K(D)$, its purely finite section, and the valuation criterion for membership.
- `NumberField.ArakelovDivisor.archNormAt`, `NumberField.ArakelovDivisor.globalSections`,
  `NumberField.ArakelovDivisor.finite_globalSections`: archimedean metric at $w$, global section
  set $H^0_{\mathrm{Ar}}(D)$, and its finiteness via Minkowski's ideal lattice.
- `NumberField.ArakelovDivisor.degree`, `NumberField.ArakelovDivisor.norm`,
  `NumberField.ArakelovDivisor.absNorm_fractionalIdeal_mul_norm`: Arakelov degree homomorphism,
  exponential norm, monotonicity, surjectivity, and the ideal-norm cancellation identity.

## References

* Alain Connes, Caterina Consani, *Riemann-Roch for the ring $\mathbb Z$*, arXiv:2306.00456
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open IsDedekindDomain NumberField
open scoped nonZeroDivisors

namespace NumberField

namespace ArakelovDivisor

section FractionalIdealAndDegree

variable {K : Type*} [Field K] [NumberField K]

/-- The invertible fractional ideal $\mathcal{O}_K(D) := \prod_{\mathfrak{p}}
\mathfrak{p}^{-D_{\mathrm{fin}}(\mathfrak{p})}$ associated to an Arakelov divisor $D$. -/
noncomputable def fractionalIdeal (D : ArakelovDivisor K) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  D.finPart.prod fun p n ↦ p.unitOfPrime K ^ (-n)

/-- Definitional product formula for the invertible fractional ideal `D.fractionalIdeal`. -/
lemma fractionalIdeal_def (D : ArakelovDivisor K) :
    D.fractionalIdeal = D.finPart.prod fun p n ↦ p.unitOfPrime K ^ (-n) := rfl

/-- For $0 \in \mathrm{Div}_{\mathrm{Ar}}(K)$, $\mathcal{O}_K(0) = \mathcal{O}_K$. -/
@[simp, grind =] theorem fractionalIdeal_zero : (0 : ArakelovDivisor K).fractionalIdeal = 1 := by
  simp [fractionalIdeal]

/-- Multiplicativity $\mathcal{O}_K(D + E) = \mathcal{O}_K(D)\mathcal{O}_K(E)$ of the associated
invertible fractional ideal. -/
theorem fractionalIdeal_add (D E : ArakelovDivisor K) :
    (D + E).fractionalIdeal = D.fractionalIdeal * E.fractionalIdeal :=
  Finsupp.prod_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [neg_add, zpow_add])

/-- Inversion identity $\mathcal{O}_K(-D) = \mathcal{O}_K(D)^{-1}$ for the associated invertible
fractional ideal. -/
theorem fractionalIdeal_neg (D : ArakelovDivisor K) :
    (-D).fractionalIdeal = D.fractionalIdeal⁻¹ := by
  apply mul_left_cancel (a := D.fractionalIdeal)
  rw [← fractionalIdeal_add, add_neg_cancel, fractionalIdeal_zero, mul_inv_cancel]

/-- Subtraction identity $\mathcal{O}_K(D - E) = \mathcal{O}_K(D) / \mathcal{O}_K(E)$. -/
theorem fractionalIdeal_sub (D E : ArakelovDivisor K) :
    (D - E).fractionalIdeal = D.fractionalIdeal / E.fractionalIdeal := by
  rw [sub_eq_add_neg, fractionalIdeal_add, fractionalIdeal_neg, div_eq_mul_inv]

/-- A purely archimedean Arakelov divisor has trivial associated fractional ideal `1`. -/
@[simp, grind =] lemma fractionalIdeal_ofInfinite (D_inf : InfinitePlace K → ℝ) :
    (ofInfinite D_inf).fractionalIdeal = 1 := by simp [fractionalIdeal]

/-- Representation of $\mathcal{O}_K(D)$ as a global `finprod` over all height-one primes of
$\mathcal{O}_K$. -/
theorem fractionalIdeal_eq_finprod (D : ArakelovDivisor K) :
    D.fractionalIdeal = ∏ᶠ p : HeightOneSpectrum (𝓞 K), p.unitOfPrime K ^ (-D.finPart p) := by
  classical
  rw [fractionalIdeal, Finsupp.prod,
    finprod_eq_finsetProd_of_mulSupport_subset _ (s := D.finPart.support)]
  exact fun p hp ↦ Finset.mem_coe.mpr
    (Finsupp.mem_support_iff.mpr fun h0 ↦ hp (by simp [h0]))

/-- The `p`-adic order of `D.fractionalIdeal` equals `-D.finPart p`. -/
@[simp, grind =] lemma count_fractionalIdeal (D : ArakelovDivisor K) (p : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K p (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) = -D.finPart p := by
  have hcoe : (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) =
      D.finPart.prod fun q n ↦ (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (-n) := by
    rw [fractionalIdeal, Finsupp.prod, ← Units.coeHom_apply, map_prod]
    exact Finset.prod_congr rfl fun q _ ↦ by
      rw [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime]
  have hneg : (D.finPart.prod fun q n ↦ (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (-n)) =
      (-D.finPart).prod fun q n ↦ (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ n :=
    (Finsupp.prod_neg_index (fun _ ↦ zpow_zero _)).symm
  rw [hcoe, hneg, FractionalIdeal.count_finsuppProd, neg_apply]

/-- The purely finite Arakelov divisor attached to an invertible fractional ideal $I$, with
finite part $\mathfrak{p} \mapsto -\mathrm{ord}_{\mathfrak{p}}(I)$ and zero archimedean part,
so that $\mathcal{O}_K(\mathrm{ofFractionalIdeal}(I)) = I$. -/
noncomputable def ofFractionalIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ArakelovDivisor K where
  finPart := Finsupp.ofSupportFinite
    (fun p ↦ -FractionalIdeal.count K p (I : FractionalIdeal (𝓞 K)⁰ K))
    ((Filter.eventually_cofinite.mp
      (FractionalIdeal.finite_factors (I : FractionalIdeal (𝓞 K)⁰ K))).subset
        fun _ hp ↦ by simpa using hp)
  infPart := 0

/-- Definitional formula for the purely finite Arakelov divisor `ofFractionalIdeal I`. -/
lemma ofFractionalIdeal_def (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ofFractionalIdeal I =
      ⟨Finsupp.ofSupportFinite
        (fun p ↦ -FractionalIdeal.count K p (I : FractionalIdeal (𝓞 K)⁰ K))
        ((Filter.eventually_cofinite.mp
          (FractionalIdeal.finite_factors (I : FractionalIdeal (𝓞 K)⁰ K))).subset
            fun _ hp ↦ by simpa using hp), 0⟩ := rfl

/-- At each height-one prime `p`, `(ofFractionalIdeal I).finPart p` is `-count K p I`. -/
@[simp, grind =] lemma ofFractionalIdeal_finPart_apply (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (p : HeightOneSpectrum (𝓞 K)) :
    (ofFractionalIdeal I).finPart p = -FractionalIdeal.count K p (I : FractionalIdeal (𝓞 K)⁰ K) :=
  rfl

/-- The archimedean component of `ofFractionalIdeal I` is `0`. -/
@[simp, grind =] lemma ofFractionalIdeal_infPart (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (ofFractionalIdeal I).infPart = 0 := rfl

/-- Taking the associated fractional ideal of `ofFractionalIdeal I` recovers `I`. -/
@[simp, grind =] lemma fractionalIdeal_ofFractionalIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (ofFractionalIdeal I).fractionalIdeal = I :=
  FractionalIdeal.units_ext_count fun p ↦ by simp

/-- Every invertible fractional ideal over $\mathcal{O}_K$ arises as $\mathcal{O}_K(D)$ for an
Arakelov divisor $D$. -/
theorem fractionalIdeal_surjective : Function.Surjective (fractionalIdeal (K := K)) :=
  fun I ↦ ⟨ofFractionalIdeal I, fractionalIdeal_ofFractionalIdeal I⟩

private lemma le_one_of_forall_count_nonneg {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : ∀ p : HeightOneSpectrum (𝓞 K),
      0 ≤ FractionalIdeal.count K p (J : FractionalIdeal (𝓞 K)⁰ K)) :
    (J : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K (Units.ne_zero J)]
  exact finprod_induction (fun I : FractionalIdeal (𝓞 K)⁰ K ↦ I ≤ 1) le_rfl
    (fun _ _ hI₁ hI₂ ↦ (mul_le_mul' hI₁ hI₂).trans_eq (one_mul _)) fun p ↦
    zpow_le_one₀ (bot_lt_iff_ne_bot.mpr (FractionalIdeal.coeIdeal_ne_zero.mpr p.ne_bot))
      FractionalIdeal.coeIdeal_le_one (hJ p)

/-- Monotonicity of $\mathcal{O}_K(D)$: if $D_{\mathrm{fin}} \le E_{\mathrm{fin}}$, then
$\mathcal{O}_K(D) \subseteq \mathcal{O}_K(E)$. -/
theorem fractionalIdeal_mono_of_finPart_le {D E : ArakelovDivisor K}
    (h : ∀ p, D.finPart p ≤ E.finPart p) :
    (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) ≤ E.fractionalIdeal := by
  set J := D.fractionalIdeal * E.fractionalIdeal⁻¹
  have hJ : (J : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := le_one_of_forall_count_nonneg fun p ↦ by
    rw [Units.val_mul, FractionalIdeal.count_mul K p (Units.ne_zero _) (Units.ne_zero _),
      Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, count_fractionalIdeal,
      count_fractionalIdeal]
    have := h p; omega
  calc (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)
      = (J : FractionalIdeal (𝓞 K)⁰ K) * E.fractionalIdeal := by simp [J]
    _ ≤ 1 * E.fractionalIdeal := mul_le_mul_left hJ _
    _ = E.fractionalIdeal := one_mul _

/-- Valuation criterion for membership in $\mathcal{O}_K(D)$: a nonzero element $f \in K^\times$
belongs to $\mathcal{O}_K(D)$ if and only if $\mathrm{ord}_{\mathfrak{p}}(f) +
D_{\mathrm{fin}}(\mathfrak{p}) \ge 0$ for every $\mathfrak{p} \in
\mathrm{HeightOneSpectrum}(\mathcal{O}_K)$. -/
theorem coe_mem_fractionalIdeal_iff (D : ArakelovDivisor K) (f : Kˣ) :
    (f : K) ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) ↔
      ∀ p : HeightOneSpectrum (𝓞 K),
        0 ≤ FractionalIdeal.count K p
          (toPrincipalIdeal (𝓞 K) K f : FractionalIdeal (𝓞 K)⁰ K) + D.finPart p := by
  rw [← FractionalIdeal.spanSingleton_le_iff_mem, ← coe_toPrincipalIdeal]
  refine ⟨fun h p ↦ ?_, fun h ↦ ?_⟩
  · have hm := FractionalIdeal.count_mono K p (Units.ne_zero (toPrincipalIdeal (𝓞 K) K f)) h
    rw [count_fractionalIdeal] at hm; omega
  · set J := toPrincipalIdeal (𝓞 K) K f * D.fractionalIdeal⁻¹
    have hJ : (J : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := le_one_of_forall_count_nonneg fun p ↦ by
      rw [Units.val_mul, FractionalIdeal.count_mul K p (Units.ne_zero _) (Units.ne_zero _),
        Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, count_fractionalIdeal, neg_neg]
      exact h p
    calc (toPrincipalIdeal (𝓞 K) K f : FractionalIdeal (𝓞 K)⁰ K)
        = (J : FractionalIdeal (𝓞 K)⁰ K) * D.fractionalIdeal := by simp [J]
      _ ≤ 1 * D.fractionalIdeal := mul_le_mul_left hJ _
      _ = D.fractionalIdeal := one_mul _

/-- The archimedean metric $\lVert f \rVert_{D, w} := \lvert f \rvert_w \exp(-D_\infty(w))$ of an
Arakelov divisor $D$ at an infinite place $w$. -/
noncomputable def archNormAt (D : ArakelovDivisor K) (w : InfinitePlace K) (f : K) : ℝ :=
  w f * Real.exp (-D.infPart w)

/-- Definitional formula `D.archNormAt w f = w f * Real.exp (-D.infPart w)`. -/
lemma archNormAt_def (D : ArakelovDivisor K) (w : InfinitePlace K) (f : K) :
    D.archNormAt w f = w f * Real.exp (-D.infPart w) := rfl

/-- The archimedean metric vanishes at `0 : K`. -/
@[simp, grind =] lemma archNormAt_zero_right (D : ArakelovDivisor K) (w : InfinitePlace K) :
    D.archNormAt w 0 = 0 := by simp [archNormAt]

/-- For the zero Arakelov divisor, the archimedean metric at `w` equals the place value `w f`. -/
@[simp, grind =] lemma zero_archNormAt (w : InfinitePlace K) (f : K) :
    (0 : ArakelovDivisor K).archNormAt w f = w f := by simp [archNormAt]

/-- The archimedean metric $\lVert f \rVert_{D, w}$ is nonnegative. -/
lemma archNormAt_nonneg (D : ArakelovDivisor K) (w : InfinitePlace K) (f : K) :
    0 ≤ D.archNormAt w f := mul_nonneg (apply_nonneg w f) (Real.exp_nonneg _)

/-- Multiplicativity $\lVert f g \rVert_{D + E, w} = \lVert f \rVert_{D, w} \lVert g \rVert_{E, w}$
of the archimedean metric across divisor addition and field multiplication. -/
theorem archNormAt_add_mul (D E : ArakelovDivisor K) (w : InfinitePlace K) (f g : K) :
    (D + E).archNormAt w (f * g) = D.archNormAt w f * E.archNormAt w g := by
  simp only [archNormAt, add_infPart, Pi.add_apply, map_mul, neg_add, Real.exp_add]; ring

/-- The set $H^0_{\mathrm{Ar}}(D) := \{f \in \mathcal{O}_K(D) \mid \forall w,\;
\lVert f \rVert_{D, w} \le 1\}$ of global sections (or effective elements) of an Arakelov divisor
$D$. -/
def globalSections (D : ArakelovDivisor K) : Set K :=
  {f : K | f ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) ∧
    ∀ w : InfinitePlace K, D.archNormAt w f ≤ 1}

/-- Definitional set formula for the global sections `D.globalSections`. -/
lemma globalSections_def (D : ArakelovDivisor K) :
    D.globalSections =
      {f : K | f ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) ∧
        ∀ w : InfinitePlace K, D.archNormAt w f ≤ 1} := rfl

/-- Membership criterion for the global section set $H^0_{\mathrm{Ar}}(D)$. -/
@[simp, grind =] lemma mem_globalSections {D : ArakelovDivisor K} {f : K} :
    f ∈ D.globalSections ↔
      f ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) ∧
        ∀ w : InfinitePlace K, D.archNormAt w f ≤ 1 := Iff.rfl

/-- Zero always belongs to the global section set $H^0_{\mathrm{Ar}}(D)$. -/
theorem zero_mem_globalSections (D : ArakelovDivisor K) : (0 : K) ∈ D.globalSections :=
  ⟨(D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K).zero_mem, fun _ ↦ by simp⟩

/-- Multiplication of global sections maps $H^0_{\mathrm{Ar}}(D) \times H^0_{\mathrm{Ar}}(E)$ into
$H^0_{\mathrm{Ar}}(D + E)$. -/
theorem mul_mem_globalSections {D E : ArakelovDivisor K} {f g : K}
    (hf : f ∈ D.globalSections) (hg : g ∈ E.globalSections) :
    f * g ∈ (D + E).globalSections := by
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [fractionalIdeal_add, Units.val_mul]
    exact FractionalIdeal.mul_mem_mul hf.1 hg.1
  · rw [archNormAt_add_mul]
    exact (mul_le_mul_of_nonneg_left (hg.2 w) (archNormAt_nonneg D w f)).trans
      (by simpa using hf.2 w)

/-- Monotonicity of global sections: if $D \le E$, then $H^0_{\mathrm{Ar}}(D) \subseteq
H^0_{\mathrm{Ar}}(E)$. -/
theorem globalSections_mono {D E : ArakelovDivisor K} (h : D ≤ E) :
    D.globalSections ⊆ E.globalSections := fun f ⟨hf_mem, hf_arch⟩ ↦
  ⟨fractionalIdeal_mono_of_finPart_le h.1 hf_mem, fun w ↦
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (h.2 w)))
      (apply_nonneg w f)).trans (hf_arch w)⟩

/-- Finiteness of global sections: for every Arakelov divisor $D$, $H^0_{\mathrm{Ar}}(D)$ is
finite, as its Minkowski image lies in the intersection of the discrete ideal lattice
$\sigma(\mathcal{O}_K(D))$ with a closed ball in the mixed space. -/
theorem finite_globalSections (D : ArakelovDivisor K) : D.globalSections.Finite := by
  classical
  let R : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace K ↦ Real.exp (D.infPart w)
  have hfin : (Metric.closedBall (0 : mixedEmbedding.mixedSpace K) R ∩
      (mixedEmbedding.idealLattice K D.fractionalIdeal :
        Set (mixedEmbedding.mixedSpace K))).Finite := by
    rw [← mixedEmbedding.span_idealLatticeBasis]
    exact ZSpan.setFinite_inter (mixedEmbedding.fractionalIdealLatticeBasis K D.fractionalIdeal)
      Metric.isBounded_closedBall
  refine Set.Finite.of_finite_image (f := mixedEmbedding K)
    (hfin.subset ?_) (mixedEmbedding_injective K).injOn
  rintro _ ⟨f, ⟨hf_mem, hf_arch⟩, rfl⟩
  refine ⟨?_, (mixedEmbedding.mem_idealLattice K D.fractionalIdeal).mpr ⟨f, hf_mem, rfl⟩⟩
  rw [mem_closedBall_zero_iff, mixedEmbedding.norm_eq_sup'_normAtPlace]
  refine Finset.sup'_le Finset.univ_nonempty _ fun w _ ↦ ?_
  rw [mixedEmbedding.normAtPlace_apply]
  have hle : w f ≤ Real.exp (D.infPart w) := by
    simpa [archNormAt, mul_assoc, ← Real.exp_add] using
      mul_le_mul_of_nonneg_right (hf_arch w) (Real.exp_nonneg (D.infPart w))
  exact hle.trans
    (Finset.le_sup' (fun w : InfinitePlace K ↦ Real.exp (D.infPart w)) (Finset.mem_univ w))

/-- The Arakelov degree homomorphism $\widehat{\deg} : \mathrm{Div}_{\mathrm{Ar}}(K) \to
\mathbb{R}$, defined by $\sum_{\mathfrak{p}} D_{\mathrm{fin}}(\mathfrak{p})
\log(\mathrm{N}\mathfrak{p}) + \sum_w n_w D_\infty(w)$. -/
noncomputable def degree : ArakelovDivisor K →+ ℝ where
  toFun D := D.finPart.sum (fun p n ↦ (n : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ)) +
    ∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w
  map_zero' := by simp
  map_add' D E := by
    simp only [add_finPart, add_infPart, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)]; ring

/-- Explicit formula for the Arakelov degree `D.degree`. -/
lemma degree_apply (D : ArakelovDivisor K) :
    D.degree = D.finPart.sum (fun p n ↦ (n : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ)) +
      ∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w := rfl

/-- Arakelov degree of a purely finite divisor `ofFinite D_fin`. -/
@[simp, grind =] lemma degree_ofFinite (D_fin : HeightOneSpectrum (𝓞 K) →₀ ℤ) :
    (ofFinite D_fin).degree =
      D_fin.sum fun p n ↦ (n : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ) := by simp [degree_apply]

/-- Arakelov degree of a purely archimedean divisor `ofInfinite D_inf`. -/
@[simp, grind =] lemma degree_ofInfinite (D_inf : InfinitePlace K → ℝ) :
    (ofInfinite D_inf).degree = ∑ w : InfinitePlace K, (w.mult : ℝ) * D_inf w := by
  simp [degree_apply]

/-- Monotonicity of Arakelov degree: $D \le E \implies \widehat{\deg}(D) \le \widehat{\deg}(E)$. -/
theorem degree_mono {D E : ArakelovDivisor K} (h : D ≤ E) : D.degree ≤ E.degree := by
  classical
  let S := D.finPart.support ∪ E.finPart.support
  rw [degree_apply, degree_apply,
    Finsupp.sum_of_support_subset D.finPart Finset.subset_union_left _ (fun _ _ ↦ by simp),
    Finsupp.sum_of_support_subset E.finPart Finset.subset_union_right _ (fun _ _ ↦ by simp)]
  refine add_le_add (Finset.sum_le_sum fun p _ ↦ ?_) (Finset.sum_le_sum fun w _ ↦ ?_)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.1 p)
      (Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm p).le))
  · exact mul_le_mul_of_nonneg_left (h.2 w) (Nat.cast_nonneg _)

/-- An effective Arakelov divisor of degree zero must vanish identically. -/
theorem eq_zero_of_isEffective_of_degree_eq_zero {D : ArakelovDivisor K}
    (hD : 0 ≤ D) (hdeg : D.degree = 0) : D = 0 := by
  have hfin_nn : ∀ p ∈ D.finPart.support,
      0 ≤ (D.finPart p : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ) := fun p _ ↦
    mul_nonneg (by exact_mod_cast hD.1 p)
      (Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm p).le))
  have hinf_nn : ∀ w ∈ (Finset.univ : Finset (InfinitePlace K)),
      0 ≤ (w.mult : ℝ) * D.infPart w := fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (hD.2 w)
  have hsum_fin_nn := Finset.sum_nonneg hfin_nn
  have hsum_inf_nn := Finset.sum_nonneg hinf_nn
  rw [degree_apply, Finsupp.sum] at hdeg
  have hfin_zero := (Finset.sum_eq_zero_iff_of_nonneg hfin_nn).mp (by linarith)
  have hinf_zero := (Finset.sum_eq_zero_iff_of_nonneg hinf_nn).mp (by linarith)
  ext p
  · by_contra hp0
    have hmul := hfin_zero p (Finsupp.mem_support_iff.mpr hp0)
    have hlog_pos : 0 < Real.log (Ideal.absNorm p.asIdeal : ℝ) :=
      Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p)
    exact hp0 (by exact_mod_cast (mul_eq_zero.mp hmul).resolve_right hlog_pos.ne')
  · exact (mul_eq_zero.mp (hinf_zero p (Finset.mem_univ p))).resolve_left
      InfinitePlace.mult_coe_ne_zero

/-- Strict monotonicity of Arakelov degree: $D < E \implies \widehat{\deg}(D) <
\widehat{\deg}(E)$. -/
theorem degree_strictMono {D E : ArakelovDivisor K} (h : D < E) : D.degree < E.degree := by
  refine lt_of_le_of_ne (degree_mono h.le) fun heq ↦ h.ne ?_
  have hsub_deg : (E - D).degree = 0 := by rw [map_sub, heq, sub_self]
  exact (sub_eq_zero.mp (eq_zero_of_isEffective_of_degree_eq_zero
    (sub_nonneg.mpr h.le) hsub_deg)).symm

/-- Strictly positive Arakelov divisors have strictly positive degree. -/
theorem degree_pos_of_pos {D : ArakelovDivisor K} (h : 0 < D) : 0 < D.degree := by
  simpa using degree_strictMono h

/-- Surjectivity of $\widehat{\deg} : \mathrm{Div}_{\mathrm{Ar}}(K) \to \mathbb{R}$. -/
theorem degree_surjective : Function.Surjective (ArakelovDivisor.degree (K := K)) := fun t ↦
  ⟨ofInfinite fun _ ↦ t / (Module.finrank ℚ K : ℝ), by
    rw [degree_ofInfinite, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]⟩

/-- The Arakelov norm $\mathfrak{N}(D) := \exp(\widehat{\deg}(D))$ of an Arakelov divisor $D$. -/
noncomputable def norm (D : ArakelovDivisor K) : ℝ := Real.exp D.degree

/-- Definitional formula `D.norm = Real.exp D.degree`. -/
lemma norm_def (D : ArakelovDivisor K) : D.norm = Real.exp D.degree := rfl

/-- The Arakelov norm $\mathfrak{N}(D)$ is strictly positive. -/
lemma norm_pos (D : ArakelovDivisor K) : 0 < D.norm := Real.exp_pos _

/-- The Arakelov norm of the zero divisor is `1`. -/
@[simp, grind =] lemma norm_zero : (0 : ArakelovDivisor K).norm = 1 := by simp [norm]

/-- Multiplicativity $\mathfrak{N}(D + E) = \mathfrak{N}(D)\mathfrak{N}(E)$ of the Arakelov norm. -/
lemma norm_add (D E : ArakelovDivisor K) : (D + E).norm = D.norm * E.norm := by
  rw [norm, norm, norm, map_add, Real.exp_add]

/-- Inversion identity $\mathfrak{N}(-D) = \mathfrak{N}(D)^{-1}$ of the Arakelov norm. -/
lemma norm_neg (D : ArakelovDivisor K) : (-D).norm = D.norm⁻¹ := by
  rw [norm, norm, map_neg, Real.exp_neg]

/-- Ideal norm identity: $\mathrm{N}(\mathcal{O}_K(D)) \cdot \mathfrak{N}(D) =
\exp(\sum_w n_w D_\infty(w))$. -/
theorem absNorm_fractionalIdeal_mul_norm (D : ArakelovDivisor K) :
    (FractionalIdeal.absNorm (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * D.norm =
      Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w) := by
  have hnorm : (FractionalIdeal.absNorm (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      Real.exp (-D.finPart.sum fun p n ↦ (n : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ)) := by
    have hcoe : (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) =
        D.finPart.prod fun p n ↦ (p.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (-n) := by
      rw [fractionalIdeal, Finsupp.prod, ← Units.coeHom_apply, map_prod]
      exact Finset.prod_congr rfl fun p _ ↦ by
        rw [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime]
    rw [hcoe, Finsupp.prod, map_prod, Rat.cast_prod, Finsupp.sum, ← Finset.sum_neg_distrib,
      Real.exp_sum]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hp_pos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm p).pos
    rw [map_zpow₀, FractionalIdeal.coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast,
      Real.exp_neg, mul_comm (D.finPart p : ℝ), Real.exp_mul, Real.exp_log hp_pos,
      Real.rpow_intCast, zpow_neg]
  rw [hnorm, norm, degree_apply, ← Real.exp_add]; congr 1; ring

end FractionalIdealAndDegree

end ArakelovDivisor

end NumberField
