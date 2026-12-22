module

public import PaperLib.NumberTheory.NumberField.RootDiscriminant
public import TauCeti.NumberTheory.Height.NumberField

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.NumberField.ProductFormula
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.NumberTheory.EffectiveBounds.WorkedExamples
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Silverman's Relative Discriminant and Weil Height Inequality

This module proves Silverman's upper bound on the absolute ideal norm of the relative discriminant
ideal $\mathfrak{d}_{E/F}$ of a finite extension $E / F$ of algebraic number fields in terms of
the absolute multiplicative and logarithmic Weil heights of any primitive generator $\alpha$ of
$E$ over $F$, under standard Lean axioms.

Given number fields $F$ and $E$ of degrees $[E : \mathbb{Q}] = n$ and $[E : F] = d$ with
$E = F(\alpha)$, embedding $E$ into a Galois closure $L / \mathbb{Q}$ and applying the product
formula in $L$ to the Vandermonde product
$\delta = \prod_{\sigma \ne \tau} (\sigma(\alpha) - \tau(\alpha))$ over all $F$-embeddings
$\sigma, \tau : E \hookrightarrow_F L$, together with local integral approximations of $\alpha$
(or $\alpha^{-1}$) modulo powers of height-one prime ideals and Euler's derivative formula for the
different ideal $\mathcal{D}_{E/F}$, yields
\[
  \mathrm{N}(\mathfrak{d}_{E/F})
    \le \bigl(2 \, H(\alpha)^2\bigr)^{[E : \mathbb{Q}] ([E : F] - 1)}.
\]
Taking $[E : \mathbb{Q}][E : F]$-th roots and using $([E : F] - 1) / [E : F] \le 1$ deduces
Widmer's normalized relative discriminant bound
\[
  \mathrm{N}(\mathfrak{d}_{E/F})^{1 / ([E : \mathbb{Q}][E : F])}
    \le 2 \, H(\alpha)^2 = 2 \exp\bigl(2 \, h(\alpha)\bigr).
\]
Both $\mathbb{Q} / \mathbb{Q}$ at $\alpha = 1$ and $\mathbb{Q}(i) / \mathbb{Q}$ at $\alpha = i$
attain exact equality in Silverman's bound.

## Main declarations

- `NumberField.absNorm_relDiscr_le_absMulHeight₁_pow`: Silverman's relative discriminant bound
  $\mathrm{N}(\mathfrak{d}_{E/F}) \le (2 H(\alpha)^2)^{[E:\mathbb{Q}]([E:F]-1)}$ for
  $F(\alpha) = E$.
- `NumberField.absNorm_relDiscr_le_absMulHeight₁_pow_of_adjoin`: variant under
  `Algebra.adjoin F {α} = ⊤`.
- `NumberField.abs_discr_le_absMulHeight₁_pow`: specialization to $F = \mathbb{Q}$ bounding the
  absolute discriminant $|\Delta_E| \le (2 H(\alpha)^2)^{[E:\mathbb{Q}]([E:\mathbb{Q}]-1)}$.
- `NumberField.rpow_absNorm_relDiscr_le_two_mul_sq_absMulHeight₁`: normalized root bound
  $\mathrm{N}(\mathfrak{d}_{E/F})^{1/([E:\mathbb{Q}][E:F])} \le 2 H(\alpha)^2$.
- `NumberField.rpow_absNorm_relDiscr_le_exp_absLogHeight₁`,
  `NumberField.rpow_absNorm_relDiscr_le_exp_absLogHeight₁_of_adjoin`: Widmer's logarithmic-height
  bound $\mathrm{N}(\mathfrak{d}_{E/F})^{1/([E:\mathbb{Q}][E:F])} \le 2 \exp(2 h(\alpha))$.
- `NumberField.absNorm_relDiscr_rat_eq_silverman_bound`,
  `NumberField.absNorm_relDiscr_cyclotomicField_four_eq_silverman_bound`: concrete non-vacuity and
  sharpness witnesses over $\mathbb{Q}$ and $\mathbb{Q}(i)$.

## References

* Sara Checcoli, Arno Fehm, *On Widmer's criteria for the Northcott property*, arXiv:2401.03730
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped NumberField
open Finset Height Ideal IntermediateField IsDedekindDomain Module Polynomial

namespace NumberField

section Helpers

private lemma add_le_two_mul_mul_of_one_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a + b ≤ 2 * a * b := by
  nlinarith

private lemma prod_erase_mul_eq_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ) :
    (∏ i : ι, ∏ j ∈ univ.erase i, (g i * g j)) =
      ∏ i : ι, g i ^ (2 * (Fintype.card ι - 1)) := by
  have hswap : (∏ i : ι, ∏ j ∈ univ.erase i, g j) = ∏ j : ι, ∏ _i ∈ univ.erase j, g j := by
    have heq (i : ι) : (∏ j ∈ univ.erase i, g j) = ∏ j : ι, if j = i then 1 else g j := by
      rw [← prod_filter_mul_prod_filter_not univ (fun j ↦ j = i)
        (fun j ↦ if j = i then 1 else g j)]
      have h1 : (∏ x ∈ univ with x = i, if x = i then 1 else g x) = 1 :=
        prod_eq_one fun x hx ↦ ite_eq_left_iff.mpr fun hne ↦ absurd (mem_filter.mp hx).2 hne
      have h2 : filter (fun x ↦ ¬ x = i) univ = univ.erase i := by
        ext x; simp [and_comm]
      rw [h1, one_mul, h2]
      exact prod_congr rfl fun x hx ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_mem_erase hx)).symm
    have heq' (j : ι) : (∏ _i ∈ univ.erase j, g j) = ∏ i : ι, if j = i then 1 else g j := by
      rw [← prod_filter_mul_prod_filter_not univ (fun i ↦ j = i)
        (fun i ↦ if j = i then 1 else g j)]
      have h1 : (∏ x ∈ univ with j = x, if j = x then 1 else g j) = 1 :=
        prod_eq_one fun x hx ↦ ite_eq_left_iff.mpr fun hne ↦ absurd (mem_filter.mp hx).2 hne
      have h2 : filter (fun x ↦ ¬ j = x) univ = univ.erase j := by
        ext x; simp [eq_comm]
      rw [h1, one_mul, h2]
      exact prod_congr rfl fun x hx ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd h.symm (ne_of_mem_erase hx)).symm
    simp_rw [heq, heq']
    exact prod_comm
  calc (∏ i : ι, ∏ j ∈ univ.erase i, (g i * g j))
      = (∏ i : ι, ∏ _j ∈ univ.erase i, g i) * ∏ i : ι, ∏ j ∈ univ.erase i, g j := by
          simp_rw [prod_mul_distrib]
    _ = (∏ i : ι, g i ^ (Fintype.card ι - 1)) * ∏ i : ι, g i ^ (Fintype.card ι - 1) := by
          rw [hswap]
          congr 1 <;> refine prod_congr rfl fun i _ ↦ ?_ <;>
            rw [prod_const, card_erase_of_mem (mem_univ i), card_univ]
    _ = ∏ i : ι, g i ^ (2 * (Fintype.card ι - 1)) := by
          rw [← prod_mul_distrib]
          refine prod_congr rfl fun i _ ↦ ?_
          rw [← pow_add, two_mul]

private lemma algHom_apply_inj_of_adjoin_eq_top {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] {y : E} (hy : IntermediateField.adjoin F {y} = ⊤) :
    Function.Injective (fun τ : E →ₐ[F] L ↦ τ y) := by
  intro τ₁ τ₂ h
  have heq : ∀ z ∈ IntermediateField.adjoin F {y}, τ₁ z = τ₂ z := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact h
    | algebraMap r => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | mul a b _ _ ha hb => simp [ha, hb]
    | inv a _ ha => simp [ha]
  ext z
  exact heq z (hy ▸ trivial)

private lemma adjoin_eq_top_of_algHom_inj {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [Normal F L] [Nonempty (E →ₐ[F] L)] {y : E}
    (hinj : Function.Injective (fun σ : E →ₐ[F] L ↦ σ y)) :
    IntermediateField.adjoin F {y} = ⊤ := by
  let M : IntermediateField F E := IntermediateField.adjoin F {y}
  have : Algebra.IsSeparable F M := Algebra.isSeparable_tower_bot_of_isSeparable F M E
  obtain ⟨σ₀⟩ : Nonempty (E →ₐ[F] L) := inferInstance
  have : Nonempty (M →ₐ[F] L) := ⟨σ₀.comp M.val⟩
  have hcardE : Fintype.card (E →ₐ[F] L) = finrank F E := AlgHom.card_of_normal
  have hcardM : Fintype.card (M →ₐ[F] L) = finrank F M := AlgHom.card_of_normal
  have hres_inj : Function.Injective (fun σ : E →ₐ[F] L ↦ σ.comp M.val) := by
    intro σ₁ σ₂ h
    apply hinj
    exact AlgHom.congr_fun h ⟨y, IntermediateField.mem_adjoin_simple_self F y⟩
  have hle : finrank F E ≤ finrank F M := by
    rw [← hcardE, ← hcardM]
    exact Fintype.card_le_of_injective _ hres_inj
  apply IntermediateField.toSubalgebra_injective
  rw [IntermediateField.top_toSubalgebra, ← Algebra.toSubmodule_eq_top]
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hle)

private lemma prod_sub_eq_aeval_derivative_minpoly {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [Normal F L] [DecidableEq (E →ₐ[F] L)] {y : E}
    (hy : IntermediateField.adjoin F {y} = ⊤) (σ₀ : E →ₐ[F] L) :
    (∏ τ ∈ univ.erase σ₀, (σ₀ y - τ y)) = σ₀ (aeval y (derivative (minpoly F y))) := by
  classical
  have : Nonempty (E →ₐ[F] L) := ⟨σ₀⟩
  have hy_int : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  have hinj : Function.Injective (fun τ : E →ₐ[F] L ↦ τ y) :=
    algHom_apply_inj_of_adjoin_eq_top hy
  let p : L[X] := (minpoly F y).map (algebraMap F L)
  have hp_monic : p.Monic := (minpoly.monic hy_int).map (algebraMap F L)
  have hdeg : p.natDegree = Fintype.card (E →ₐ[F] L) := by
    rw [natDegree_map, AlgHom.card_of_normal, ← IntermediateField.adjoin.finrank hy_int, hy]
    exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  let rootsSet : Finset L := univ.image (fun τ : E →ₐ[F] L ↦ τ y)
  have hcard_roots : rootsSet.card = p.natDegree := by
    rw [card_image_of_injective _ hinj, card_univ, hdeg]
  have hdvd : (∏ r ∈ rootsSet, (X - C r)) ∣ p := by
    refine Finset.prod_dvd_of_coprime
      (fun a _ b _ hab ↦ Polynomial.pairwise_coprime_X_sub_C Function.injective_id hab)
      fun r hr ↦ ?_
    obtain ⟨τ, -, rfl⟩ := mem_image.mp hr
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_map, ← aeval_def,
      aeval_algHom_apply, minpoly.aeval, map_zero]
  have hp_eq : p = ∏ τ : E →ₐ[F] L, (X - C (τ y)) := by
    obtain ⟨q, hq⟩ := hdvd
    have hmon_prod : (∏ r ∈ rootsSet, (X - C r)).Monic :=
      monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
    have hq_deg : (∏ r ∈ rootsSet, (X - C r)).natDegree = p.natDegree := by
      rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _,
        sum_congr rfl fun _ _ ↦ natDegree_X_sub_C _, sum_const, smul_eq_mul, mul_one, hcard_roots]
    have hq_monic : q.Monic := hmon_prod.of_mul_monic_left (hq ▸ hp_monic)
    have hq0 : q.natDegree = 0 := by
      have hd := congrArg natDegree hq
      rw [hmon_prod.natDegree_mul hq_monic, hq_deg] at hd
      omega
    rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq0, mul_one,
      prod_image fun _ _ _ _ h ↦ hinj h]
  have hsplit : p = (X - C (σ₀ y)) * ∏ τ ∈ univ.erase σ₀, (X - C (τ y)) := by
    rw [hp_eq, ← mul_prod_erase univ _ (mem_univ σ₀)]
  have hder : eval (σ₀ y) (derivative p) = ∏ τ ∈ univ.erase σ₀, (σ₀ y - τ y) := by
    rw [hsplit, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
    exact prod_congr rfl fun τ _ ↦ by simp
  rw [← hder, ← aeval_algHom_apply]
  simp [p, derivative_map, eval_map, aeval_def]

private lemma exists_mem_differentIdeal_eq_prod_sub {F E L : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Field L] [Algebra F E] [Algebra F L] [Normal F L]
    [DecidableEq (E →ₐ[F] L)] {γ : 𝓞 E}
    (hγ : IntermediateField.adjoin F {(γ : E)} = ⊤) (σ₀ : E →ₐ[F] L) :
    ∃ d₀ : 𝓞 E, d₀ ∈ differentIdeal (𝓞 F) (𝓞 E) ∧ d₀ ≠ 0 ∧
      ((RingOfIntegers.mapRingHom σ₀.toRingHom d₀ : 𝓞 L) : L) =
        ∏ τ ∈ univ.erase σ₀, (σ₀ (γ : E) - τ (γ : E)) := by
  classical
  have hγ_alg : Algebra.adjoin F {algebraMap (𝓞 E) E γ} = ⊤ := by
    have htop := congrArg IntermediateField.toSubalgebra hγ
    rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (γ : E)), IntermediateField.top_toSubalgebra] at htop
  let d₀ : 𝓞 E := aeval γ (derivative (minpoly (𝓞 F) γ))
  have hd₀_mem : d₀ ∈ differentIdeal (𝓞 F) (𝓞 E) :=
    aeval_derivative_mem_differentIdeal (𝓞 F) F E γ hγ_alg
  have hmin : minpoly F (algebraMap (𝓞 E) E γ) =
      (minpoly (𝓞 F) γ).map (algebraMap (𝓞 F) F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions F E
      (IsIntegralClosure.isIntegral (𝓞 F) E γ)
  have haeval : aeval (γ : E) (derivative (minpoly F (γ : E))) = (d₀ : E) := by
    change aeval (algebraMap (𝓞 E) E γ) (derivative (minpoly F (algebraMap (𝓞 E) E γ))) =
      algebraMap (𝓞 E) E d₀
    rw [hmin, derivative_map, aeval_map_algebraMap, aeval_algebraMap_apply]
  have hd₀_coe : σ₀ (d₀ : E) = ∏ τ ∈ univ.erase σ₀, (σ₀ (γ : E) - τ (γ : E)) := by
    rw [prod_sub_eq_aeval_derivative_minpoly hγ σ₀, haeval]
  have hprod_ne : (∏ τ ∈ univ.erase σ₀, (σ₀ (γ : E) - τ (γ : E))) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro τ hτ
    exact sub_ne_zero.mpr fun heq ↦ (ne_of_mem_erase hτ)
      (algHom_apply_inj_of_adjoin_eq_top hγ heq.symm)
  have hd₀_ne : d₀ ≠ 0 := by
    intro h0
    apply hprod_ne
    rw [← hd₀_coe, h0]
    simp
  refine ⟨d₀, hd₀_mem, hd₀_ne, ?_⟩
  rw [RingOfIntegers.mapRingHom_apply]
  exact hd₀_coe

private noncomputable def comapPrime {E L : Type*} [Field E] [Field L]
    (Q : HeightOneSpectrum (𝓞 L)) (σ : E →+* L) :
    HeightOneSpectrum (𝓞 E) := by
  let _ : Algebra E L := σ.toAlgebra
  exact Q.under (𝓞 E)

private lemma comapPrime_asIdeal {E L : Type*} [Field E] [Field L]
    (Q : HeightOneSpectrum (𝓞 L)) (σ : E →+* L) :
    (comapPrime Q σ).asIdeal = Q.asIdeal.comap (RingOfIntegers.mapRingHom σ) :=
  rfl

private lemma finitePlace_apply_ringHom_eq_pow {E L : Type*} [Field E] [NumberField E]
    [Field L] [NumberField L] (w : FinitePlace L) (σ : E →+* L) :
    ∃ k : ℕ, 0 < k ∧ ∀ x : E,
      w (σ x) = FinitePlace.mk (comapPrime w.maximalIdeal σ) x ^ k := by
  let _ : Algebra E L := σ.toAlgebra
  let Q := w.maximalIdeal
  let P := Q.under (𝓞 E)
  have : Q.asIdeal.LiesOver P.asIdeal := ⟨rfl⟩
  refine ⟨Q.asIdeal.ramificationIdx (𝓞 E) * Q.asIdeal.inertiaDeg (𝓞 E),
    mul_pos (Q.asIdeal.ramificationIdx_pos (𝓞 E)) (Q.asIdeal.inertiaDeg_pos (𝓞 E)), fun x ↦ ?_⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap P Q x
  change w (algebraMap E L x) = FinitePlace.mk P x ^ _
  rw [← FinitePlace.norm_embedding_eq w]
  simpa [FinitePlace.equivHeightOneSpectrum, Q] using h

private lemma finitePlace_apply_eq_of_comapPrime_eq {E L : Type*} [Field E] [NumberField E]
    [Field L] [NumberField L] (w : FinitePlace L) {σ τ : E →+* L}
    (hP : comapPrime w.maximalIdeal σ = comapPrime w.maximalIdeal τ) (x : E) :
    w (σ x) = w (τ x) := by
  let P := comapPrime w.maximalIdeal σ
  obtain ⟨k₁, _, hσ⟩ := finitePlace_apply_ringHom_eq_pow w σ
  obtain ⟨k₂, _, hτ⟩ := finitePlace_apply_ringHom_eq_pow w τ
  rw [← hP] at hτ
  suffices k₁ = k₂ by rw [hσ, hτ, this]
  let N₀ : ℕ := P.asIdeal.absNorm
  have hN₀_mem : (N₀ : 𝓞 E) ∈ P.asIdeal := P.asIdeal.absNorm_mem
  have hN₀_ne : N₀ ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot
  have hv_lt : FinitePlace.mk P (N₀ : E) < 1 := by
    have hm : ((N₀ : 𝓞 E) : E) = (N₀ : E) := by simp
    rw [← hm, FinitePlace.mk_apply]
    exact (FinitePlace.norm_lt_one_iff_mem E P (N₀ : 𝓞 E)).mpr hN₀_mem
  have hv_pos : 0 < FinitePlace.mk P (N₀ : E) :=
    FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hN₀_ne)
  have heq : FinitePlace.mk P (N₀ : E) ^ k₁ = FinitePlace.mk P (N₀ : E) ^ k₂ := by
    rw [← hσ, ← hτ]
    exact congrArg w (by simp)
  exact StrictAnti.injective (pow_right_strictAnti₀ hv_pos hv_lt) heq

private lemma finitePlace_map_coe_lt_one_iff {E L : Type*} [Field E]
    [Field L] [NumberField L] (w : FinitePlace L) (σ : E →+* L) (z : 𝓞 E) :
    w (σ (z : E)) < 1 ↔ z ∈ (comapPrime w.maximalIdeal σ).asIdeal := by
  have heq : σ (z : E) = ((RingOfIntegers.mapRingHom σ z : 𝓞 L) : L) :=
    (RingOfIntegers.mapRingHom_apply σ z).symm
  rw [heq, ← FinitePlace.norm_embedding_eq w]
  exact FinitePlace.norm_lt_one_iff_mem L w.maximalIdeal (RingOfIntegers.mapRingHom σ z)

private lemma finitePlace_map_coe_eq_one_iff {E L : Type*} [Field E]
    [Field L] [NumberField L] (w : FinitePlace L) (σ : E →+* L) (z : 𝓞 E) :
    w (σ (z : E)) = 1 ↔ z ∉ (comapPrime w.maximalIdeal σ).asIdeal := by
  have heq : σ (z : E) = ((RingOfIntegers.mapRingHom σ z : 𝓞 L) : L) :=
    (RingOfIntegers.mapRingHom_apply σ z).symm
  rw [heq, ← FinitePlace.norm_embedding_eq w]
  exact FinitePlace.norm_eq_one_iff_notMem L w.maximalIdeal (RingOfIntegers.mapRingHom σ z)

private lemma absNorm_map_ringOfIntegers {E L : Type*} [Field E] [NumberField E]
    [Field L] [NumberField L] (I : Ideal (𝓞 E)) (σ : E →+* L) (m : ℕ)
    (hm : finrank ℚ L = finrank ℚ E * m) :
    (I.map (RingOfIntegers.mapRingHom σ)).absNorm = I.absNorm ^ m := by
  let _ : Algebra E L := σ.toAlgebra
  have : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hfin_eq : finrank E L = m := by
    have h1 := Module.finrank_mul_finrank ℚ E L
    have hpos : 0 < finrank ℚ E := finrank_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans hm)
  have hmap_eq : RingOfIntegers.mapRingHom σ = algebraMap (𝓞 E) (𝓞 L) := rfl
  rw [hmap_eq, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 E) E (𝓞 L) L, hfin_eq]

private lemma exists_mul_eq_int_of_finitePlace_le_one {E : Type*} [Field E] [NumberField E]
    (P : HeightOneSpectrum (𝓞 E)) {β : E} (hβ : FinitePlace.mk P β ≤ 1) :
    ∃ x s : 𝓞 E, s ∉ P.asIdeal ∧ β * (s : E) = (x : E) := by
  obtain ⟨a, b, hb_mem, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) β
  have hb : (b : 𝓞 E) ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hbE : algebraMap (𝓞 E) E b ≠ 0 :=
    (FaithfulSMul.algebraMap_injective (𝓞 E) E).ne hb
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, 1, P.isPrime.one_notMem, by simp⟩
  have haE : algebraMap (𝓞 E) E a ≠ 0 :=
    (FaithfulSMul.algebraMap_injective (𝓞 E) E).ne ha
  let v := FinitePlace.mk P
  have hN1 : 1 < P.asIdeal.absNorm := by
    have h0 : P.asIdeal.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot
    have h1 : P.asIdeal.absNorm ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr P.isMaximal.ne_top
    omega
  have hva := FinitePlace.apply_mul_absNorm_pow_eq_one v ha
  have hvb := FinitePlace.apply_mul_absNorm_pow_eq_one v hb
  rw [FinitePlace.maximalIdeal_mk P] at hva hvb
  have hv_le : v (a : E) ≤ v (b : E) := by
    have hpos : 0 < v (b : E) := FinitePlace.pos_iff.mpr hbE
    have hdiv : v (algebraMap (𝓞 E) E a / algebraMap (𝓞 E) E b) ≤ 1 := hβ
    rwa [map_div₀, div_le_one hpos] at hdiv
  let e := multiplicity P.asIdeal (span {(b : 𝓞 E)})
  have he_le : e ≤ multiplicity P.asIdeal (span {a}) := by
    by_contra! hlt
    have hpow : (P.asIdeal.absNorm : ℝ) ^ multiplicity P.asIdeal (span {a}) <
        (P.asIdeal.absNorm : ℝ) ^ e := by
      exact_mod_cast Nat.pow_lt_pow_right hN1 hlt
    have ha_pos : 0 < v (a : E) := FinitePlace.pos_iff.mpr haE
    have hprod_lt : v (a : E) * (P.asIdeal.absNorm : ℝ) ^ multiplicity P.asIdeal (span {a}) <
        v (b : E) * (P.asIdeal.absNorm : ℝ) ^ e := by
      calc v (a : E) * (P.asIdeal.absNorm : ℝ) ^ multiplicity P.asIdeal (span {a})
          < v (a : E) * (P.asIdeal.absNorm : ℝ) ^ e :=
            mul_lt_mul_of_pos_left hpow ha_pos
        _ ≤ v (b : E) * (P.asIdeal.absNorm : ℝ) ^ e :=
            mul_le_mul_of_nonneg_right hv_le (by positivity)
    linarith
  obtain ⟨J, hJ⟩ : P.asIdeal ^ e ∣ span {(b : 𝓞 E)} :=
    pow_multiplicity_dvd P.asIdeal (span {(b : 𝓞 E)})
  have hJ_not_le : ¬ J ≤ P.asIdeal := by
    intro hleJ
    obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr hleJ
    have hdvd_succ : P.asIdeal ^ (e + 1) ∣ span {(b : 𝓞 E)} := by
      refine ⟨K, ?_⟩
      rw [hJ, hK, pow_succ, mul_assoc]
    have hfin := FiniteMultiplicity.of_prime_left P.prime
      (mt Ideal.span_singleton_eq_bot.mp hb)
    exact (hfin.multiplicity_lt_iff_not_dvd.mp (Nat.lt_succ_self e)) hdvd_succ
  have hex_s : ∃ s ∈ J, s ∉ P.asIdeal := by
    by_contra! H
    exact hJ_not_le H
  obtain ⟨s, hsJ, hsP⟩ := hex_s
  have hdvd_a : P.asIdeal ^ e ∣ span {a} :=
    dvd_trans (pow_dvd_pow P.asIdeal he_le) (pow_multiplicity_dvd P.asIdeal (span {a}))
  have hsa : s * a ∈ span {(b : 𝓞 E)} := by
    have hmem : s * a ∈ J * span {a} := Ideal.mul_mem_mul hsJ (Ideal.mem_span_singleton_self a)
    obtain ⟨M, hM⟩ := hdvd_a
    have hsub : J * span {a} ≤ span {(b : 𝓞 E)} := by
      calc J * span {a}
          = M * span {(b : 𝓞 E)} := by
            rw [hM, hJ, ← mul_assoc, mul_comm J (P.asIdeal ^ e), mul_comm _ M]
        _ ≤ span {(b : 𝓞 E)} := Ideal.mul_le_right
    exact hsub hmem
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hsa
  refine ⟨x, s, hsP, ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff hbE, mul_comm (algebraMap (𝓞 E) E a),
    mul_comm (algebraMap (𝓞 E) E x)]
  have hxE := congrArg (algebraMap (𝓞 E) E) hx
  simpa [RingOfIntegers.coe_eq_algebraMap] using hxE

private lemma finitePlace_le_zpow_neg_of_mem_pow {L : Type*} [Field L] [NumberField L]
    (w : FinitePlace L) {z : 𝓞 L} {N : ℕ} (hz : z ∈ w.maximalIdeal.asIdeal ^ N) :
    w (z : L) ≤ (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ (-(N : ℤ)) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp only [map_zero]
    positivity
  have hzL : (z : L) ≠ 0 := (FaithfulSMul.algebraMap_injective (𝓞 L) L).ne hz0
  have h := FinitePlace.apply_mul_absNorm_pow_eq_one w hz0
  have hN1 : 1 ≤ w.maximalIdeal.asIdeal.absNorm := by
    have h0 : w.maximalIdeal.asIdeal.absNorm ≠ 0 :=
      Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
    omega
  have hle : N ≤ multiplicity w.maximalIdeal.asIdeal (span {z}) := by
    have hdvd : w.maximalIdeal.asIdeal ^ N ∣ span {z} :=
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz))
    have hfin := FiniteMultiplicity.of_prime_left w.maximalIdeal.prime
      (mt Ideal.span_singleton_eq_bot.mp hz0)
    exact not_lt.mp (hfin.multiplicity_lt_iff_not_dvd.not.mpr (not_not.mpr hdvd))
  have hpow : (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ N ≤
      (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ multiplicity w.maximalIdeal.asIdeal (span {z}) := by
    exact_mod_cast Nat.pow_le_pow_right hN1 hle
  have hpos : 0 < (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ N := by positivity
  rw [zpow_neg, zpow_natCast, le_inv_comm₀ (FinitePlace.pos_iff.mpr hzL) hpos]
  exact hpow.trans_eq (eq_inv_of_mul_eq_one_right h)

private lemma nonarchimedean_eq_of_lt {L : Type*} [Field L] [NumberField L]
    (w : FinitePlace L) {a b : L} (hlt : w b < w a) : w (a + b) = w a := by
  apply le_antisymm
  · exact (w.add_le a b).trans (max_eq_left hlt.le).le
  · have h : w a ≤ max (w (a + b)) (w (-b)) := by
      simpa using w.add_le (a + b) (-b)
    rw [map_neg_eq_map] at h
    rcases max_choice (w (a + b)) (w b) with hm | hm
    · rwa [hm] at h
    · rw [hm] at h; linarith

private lemma exists_avoiding_nat {ι : Type*} [Finite ι] {L : Type*} [Field L] [CharZero L]
    (a b : ι → L) (hb : ∀ i, b i ≠ 0) :
    ∃ k : ℕ, ∀ i : ι, a i + (k : L) * b i ≠ 0 := by
  classical
  let _ := Fintype.ofFinite ι
  let badOf : ι → Finset ℕ := fun i ↦
    if h : ∃ k : ℕ, a i + (k : L) * b i = 0 then {Classical.choose h} else ∅
  let m : ℕ := (univ.biUnion badOf).sup id + 1
  refine ⟨m, fun i hi ↦ ?_⟩
  have hex : ∃ k : ℕ, a i + (k : L) * b i = 0 := ⟨_, hi⟩
  let k₀ := Classical.choose hex
  have hk₀_eq : a i + (k₀ : L) * b i = 0 := Classical.choose_spec hex
  have hk₀_mem : k₀ ∈ univ.biUnion badOf :=
    mem_biUnion.mpr ⟨i, mem_univ i, by simp [badOf, hex, k₀]⟩
  have hk₀_lt : k₀ < m :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hk₀_mem)
  have hsub : ((m : L) - (k₀ : L)) * b i = 0 := by
    linear_combination hi - hk₀_eq
  have heqL : (m : L) = (k₀ : L) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (hb i))
  have heq : m = k₀ := Nat.cast_injective heqL
  omega

private lemma exists_int_primitive_generator {F E : Type*} [Field F]
    [Field E] [NumberField E] [Algebra F E] {α : E} (hα : IntermediateField.adjoin F {α} = ⊤) :
    ∃ θ : 𝓞 E, IntermediateField.adjoin F {(θ : E)} = ⊤ := by
  obtain ⟨a₀, b₀, hb₀_mem, hα_div⟩ := IsFractionRing.div_surjective (A := 𝓞 E) α
  have hb₀ : (b₀ : 𝓞 E) ≠ 0 := nonZeroDivisors.ne_zero hb₀_mem
  obtain ⟨n₀, hn₀_ne, hn₀_mem⟩ :
      ∃ n₀ : ℕ, n₀ ≠ 0 ∧ (n₀ : 𝓞 E) ∈ span {(b₀ : 𝓞 E)} :=
    ⟨(span {(b₀ : 𝓞 E)}).absNorm,
      Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp hb₀),
      (span {(b₀ : 𝓞 E)}).absNorm_mem⟩
  obtain ⟨c₀, hc₀⟩ := Ideal.mem_span_singleton.mp hn₀_mem
  refine ⟨c₀ * a₀, ?_⟩
  have hcE : ((c₀ * a₀ : 𝓞 E) : E) = (n₀ : E) * α := by
    have hbE : algebraMap (𝓞 E) E b₀ ≠ 0 :=
      (FaithfulSMul.algebraMap_injective (𝓞 E) E).ne hb₀
    have hc₀E := congrArg (algebraMap (𝓞 E) E) hc₀
    rw [← hα_div]
    calc algebraMap (𝓞 E) E (c₀ * a₀)
        = (algebraMap (𝓞 E) E b₀ * algebraMap (𝓞 E) E c₀) *
            (algebraMap (𝓞 E) E a₀ / algebraMap (𝓞 E) E b₀) := by
              rw [map_mul]; field_simp [hbE]
      _ = (n₀ : E) * (algebraMap (𝓞 E) E a₀ / algebraMap (𝓞 E) E b₀) := by
            rw [← map_mul, ← hc₀E, map_natCast]
  rw [hcE, ← hα]
  have hn₀E : (n₀ : E) ≠ 0 := Nat.cast_ne_zero.mpr hn₀_ne
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact mul_mem (_root_.natCast_mem _ n₀) (IntermediateField.mem_adjoin_simple_self F α)
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have hmem := mul_mem (inv_mem
      (_root_.natCast_mem (IntermediateField.adjoin F {(n₀ : E) * α}) n₀))
      (IntermediateField.mem_adjoin_simple_self F ((n₀ : E) * α))
    rwa [inv_mul_cancel_left₀ hn₀E] at hmem

private lemma exists_nat_ne_zero_mem {E : Type*} [Field E] [NumberField E]
    {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) : ∃ m : ℕ, m ≠ 0 ∧ (m : 𝓞 E) ∈ I :=
  ⟨I.absNorm, Ideal.absNorm_eq_zero_iff.not.mpr hI, I.absNorm_mem⟩

private lemma exists_crt_primitive_int {F E L : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra F E] [Algebra F L]
    [Normal F L] [Nonempty (E →ₐ[F] L)] {α : E} (hα : IntermediateField.adjoin F {α} = ⊤)
    (P₁ : HeightOneSpectrum (𝓞 E)) (J_other : Ideal (𝓞 E)) (hJ_ne : J_other ≠ ⊥)
    (hcop_other : IsCoprime P₁.asIdeal J_other) (N : ℕ) (hN1 : 1 ≤ N)
    (x s t₀ : 𝓞 E) (hsP₁ : s ∉ P₁.asIdeal) :
    ∃ r γ : 𝓞 E,
      r ∉ P₁.asIdeal ∧
      1 - s * r ∈ P₁.asIdeal ^ N ∧
      IntermediateField.adjoin F {(γ : E)} = ⊤ ∧
      γ - r * x ∈ P₁.asIdeal ^ N ∧
      γ - t₀ ∈ J_other := by
  obtain ⟨θ, hθ_adjoin⟩ := exists_int_primitive_generator hα
  have hcop_s1 : IsCoprime P₁.asIdeal (span {s}) := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    have heq := P₁.isMaximal.eq_of_le hne le_sup_left
    exact hsP₁ (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  have hN0 : N ≠ 0 := by omega
  obtain ⟨u_s, hu_s, v_s, hv_s, huv_s⟩ := Ideal.isCoprime_iff_exists.mp hcop_s1.pow_left
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hv_s
  have hr_notMem : r ∉ P₁.asIdeal := by
    intro hr_mem
    have hu_mem : u_s ∈ P₁.asIdeal := Ideal.pow_le_self hN0 hu_s
    have h1 : (1 : 𝓞 E) ∈ P₁.asIdeal :=
      huv_s ▸ add_mem hu_mem (Ideal.mul_mem_left _ s hr_mem)
    exact P₁.isPrime.one_notMem h1
  obtain ⟨u_o, hu_o, v_o, hv_o, huv_o⟩ := Ideal.isCoprime_iff_exists.mp hcop_other.pow_left
  obtain ⟨γ₀, hγ₀_P₁, hγ₀_other⟩ :
      ∃ γ₀ : 𝓞 E, γ₀ - r * x ∈ P₁.asIdeal ^ N ∧ γ₀ - t₀ ∈ J_other := by
    refine ⟨v_o * (r * x) + u_o * t₀, ?_, ?_⟩
    · have heq : v_o * (r * x) + u_o * t₀ - r * x = u_o * (t₀ - r * x) := by
        linear_combination huv_o * (r * x)
      exact heq ▸ Ideal.mul_mem_right _ _ hu_o
    · have heq : v_o * (r * x) + u_o * t₀ - t₀ = v_o * (r * x - t₀) := by
        linear_combination huv_o * t₀
      exact heq ▸ Ideal.mul_mem_right _ _ hv_o
  obtain ⟨m₁, hm₁_ne, hm₁_mem⟩ := exists_nat_ne_zero_mem P₁.ne_bot
  obtain ⟨m₂, hm₂_ne, hm₂_mem⟩ := exists_nat_ne_zero_mem hJ_ne
  obtain ⟨m₀, hm₀_ne, hm₀_P₁, hm₀_other⟩ :
      ∃ m₀ : ℕ, m₀ ≠ 0 ∧ (m₀ : 𝓞 E) ∈ P₁.asIdeal ^ N ∧ (m₀ : 𝓞 E) ∈ J_other := by
    refine ⟨m₁ ^ N * m₂, Nat.mul_ne_zero (pow_ne_zero N hm₁_ne) hm₂_ne, ?_, ?_⟩
    · rw [Nat.cast_mul, Nat.cast_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hm₁_mem N)
    · rw [Nat.cast_mul]
      exact Ideal.mul_mem_left _ _ hm₂_mem
  classical
  let idx := {p : (E →ₐ[F] L) × (E →ₐ[F] L) // p.1 ≠ p.2}
  obtain ⟨k, hk⟩ := exists_avoiding_nat
    (fun p : idx ↦ p.val.1 (γ₀ : E) - p.val.2 (γ₀ : E))
    (fun p : idx ↦ (m₀ : L) * (p.val.1 (θ : E) - p.val.2 (θ : E)))
    (fun p ↦ mul_ne_zero (Nat.cast_ne_zero.mpr hm₀_ne)
      (sub_ne_zero.mpr fun h ↦ p.property (algHom_apply_inj_of_adjoin_eq_top hθ_adjoin h)))
  obtain ⟨γ, hγ_def⟩ : ∃ γ : 𝓞 E, γ = γ₀ + (k : 𝓞 E) * (m₀ : 𝓞 E) * θ := ⟨_, rfl⟩
  have hγ_coe : (γ : E) = (γ₀ : E) + (k : E) * (m₀ : E) * (θ : E) := by
    rw [hγ_def]; push_cast; rfl
  have hγ_adjoin : IntermediateField.adjoin F {(γ : E)} = ⊤ := by
    apply adjoin_eq_top_of_algHom_inj (L := L)
    intro σ₁ σ₂ heq
    by_contra hne
    refine hk ⟨(σ₁, σ₂), hne⟩ ?_
    dsimp only at heq ⊢
    have h1 : σ₁ (γ : E) = σ₁ (γ₀ : E) + (k : L) * (m₀ : L) * σ₁ (θ : E) := by
      rw [hγ_coe]; simp [mul_assoc]
    have h2 : σ₂ (γ : E) = σ₂ (γ₀ : E) + (k : L) * (m₀ : L) * σ₂ (θ : E) := by
      rw [hγ_coe]; simp [mul_assoc]
    rw [h1, h2] at heq
    linear_combination heq
  refine ⟨r, γ, hr_notMem, ?_, hγ_adjoin, ?_, ?_⟩
  · have hsr : 1 - s * r = u_s := by linear_combination -huv_s
    exact hsr ▸ hu_s
  · have heq : γ - r * x = (γ₀ - r * x) + ((k : 𝓞 E) * θ) * (m₀ : 𝓞 E) := by
      rw [hγ_def]; ring
    exact heq ▸ add_mem hγ₀_P₁ (Ideal.mul_mem_left _ _ hm₀_P₁)
  · have heq : γ - t₀ = (γ₀ - t₀) + ((k : 𝓞 E) * θ) * (m₀ : 𝓞 E) := by
      rw [hγ_def]; ring
    exact heq ▸ add_mem hγ₀_other (Ideal.mul_mem_left _ _ hm₀_other)

private lemma exists_local_differentIdeal_bound {F E L : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra F E] [Algebra F L] [Normal F L]
    [DecidableEq (E →ₐ[F] L)] (w : FinitePlace L) {α : E}
    (hα : IntermediateField.adjoin F {α} = ⊤) (hd2 : 2 ≤ finrank F E) (σ₀ : E →ₐ[F] L) :
    ∃ d₀ : 𝓞 E, d₀ ∈ differentIdeal (𝓞 F) (𝓞 E) ∧ d₀ ≠ 0 ∧
      (∏ τ ∈ univ.erase σ₀, w (σ₀ α - τ α)) ≤
        w (σ₀ (d₀ : E)) * ∏ τ ∈ univ.erase σ₀, (max (w (σ₀ α)) 1 * max (w (τ α)) 1) := by
  classical
  have : Nonempty (E →ₐ[F] L) := ⟨σ₀⟩
  let Q := w.maximalIdeal
  let P_of : (E →ₐ[F] L) → HeightOneSpectrum (𝓞 E) := fun τ ↦ comapPrime Q τ.toRingHom
  let P₁ := P_of σ₀
  have hα_ne : α ≠ 0 := by
    rintro rfl
    have hbot : IntermediateField.adjoin F {(0 : E)} = ⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.mpr ⟨0, map_zero _⟩
    have h1 : finrank F (IntermediateField.adjoin F {(0 : E)}) = 1 := by
      rw [hbot]; exact IntermediateField.finrank_bot
    rw [hα] at h1
    have htop : finrank F (⊤ : IntermediateField F E) = finrank F E :=
      IntermediateField.topEquiv.toLinearEquiv.finrank_eq
    omega
  let β : E := if w (σ₀ α) ≤ 1 then α else α⁻¹
  have hβ_adjoin : IntermediateField.adjoin F {β} = ⊤ := by
    dsimp only [β]
    split_ifs
    · exact hα
    · rw [← hα]
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact inv_mem (IntermediateField.mem_adjoin_simple_self F α)
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        simpa using inv_mem (IntermediateField.mem_adjoin_simple_self F α⁻¹)
  have hwβ : w (σ₀ β) ≤ 1 := by
    dsimp only [β]
    split_ifs with hle
    · exact hle
    · rw [map_inv₀ σ₀, map_inv₀ w]
      exact inv_le_one_of_one_le₀ (le_of_not_ge hle)
  have hvβ : FinitePlace.mk P₁ β ≤ 1 := by
    obtain ⟨k, hk, hpow⟩ := finitePlace_apply_ringHom_eq_pow w σ₀.toRingHom
    change FinitePlace.mk (comapPrime Q σ₀.toRingHom) β ≤ 1
    by_contra! hgt
    have h1 : 1 < w (σ₀ β) := by
      change 1 < w (σ₀.toRingHom β)
      rw [hpow]
      exact one_lt_pow₀ hgt hk.ne'
    linarith
  obtain ⟨x, s, hsP₁, hβ_eq⟩ := exists_mul_eq_int_of_finitePlace_le_one P₁ hvβ
  have hNQ_gt1 : (1 : ℝ) < Q.asIdeal.absNorm := by
    have h0 : Q.asIdeal.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr Q.ne_bot
    have h1 : Q.asIdeal.absNorm ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr Q.isMaximal.ne_top
    exact_mod_cast (by omega : 1 < Q.asIdeal.absNorm)
  have hex_N : ∃ N : ℕ, 1 ≤ N ∧ ∀ τ ∈ univ.erase σ₀,
      (Q.asIdeal.absNorm : ℝ) ^ (-(N : ℤ)) < w (σ₀ β - τ β) := by
    have hne_empty : (univ.erase σ₀).Nonempty := by
      have hcard : 2 ≤ (univ : Finset (E →ₐ[F] L)).card := by
        rw [card_univ, AlgHom.card_of_normal]; exact hd2
      rw [← card_pos, card_erase_of_mem (mem_univ σ₀)]; omega
    let m : ℝ := (univ.erase σ₀).inf' hne_empty fun τ ↦ w (σ₀ β - τ β)
    have hm_pos : 0 < m := by
      rw [lt_inf'_iff]; intro τ hτ
      exact FinitePlace.pos_iff.mpr (sub_ne_zero.mpr fun heq ↦
        (ne_of_mem_erase hτ) (algHom_apply_inj_of_adjoin_eq_top hβ_adjoin heq.symm))
    obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hm_pos (inv_lt_one_of_one_lt₀ hNQ_gt1)
    refine ⟨N₀ + 1, by omega, fun τ hτ ↦ ?_⟩
    have hlt1 : ((Q.asIdeal.absNorm : ℝ)⁻¹) ^ (N₀ + 1) ≤ ((Q.asIdeal.absNorm : ℝ)⁻¹) ^ N₀ :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hNQ_gt1.le) (Nat.le_succ N₀)
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact (hlt1.trans_lt hN₀).trans_le (inf'_le _ hτ)
  obtain ⟨N, hN1, hN_lt⟩ := hex_N
  have hN0 : N ≠ 0 := by omega
  let otherPrimes : Finset (HeightOneSpectrum (𝓞 E)) := (univ.image P_of).erase P₁
  let J_other : Ideal (𝓞 E) := ∏ P' ∈ otherPrimes, P'.asIdeal
  have hJ_ne : J_other ≠ ⊥ := by
    rw [← Submodule.zero_eq_bot, prod_ne_zero_iff]
    intro P' _
    exact P'.ne_bot
  have hcop_other : IsCoprime P₁.asIdeal J_other := by
    refine IsCoprime.prod_right fun P' hP' ↦ ?_
    rw [Ideal.isCoprime_iff_sup_eq]
    refine Ideal.IsMaximal.coprime_of_ne P₁.isMaximal P'.isMaximal fun heq ↦ ?_
    exact (ne_of_mem_erase hP') (HeightOneSpectrum.ext heq.symm)
  let t₀ : 𝓞 E := if x ∈ P₁.asIdeal then 1 else 0
  obtain ⟨r, γ, hr_notMem, hsr_one, hγ_adjoin, hγ_P₁, hγ_other⟩ :=
    exists_crt_primitive_int (L := L) hα P₁ J_other hJ_ne hcop_other N hN1 x s t₀ hsP₁
  obtain ⟨d₀, hd₀_mem, hd₀_ne, hd₀_eq⟩ := exists_mem_differentIdeal_eq_prod_sub hγ_adjoin σ₀
  refine ⟨d₀, hd₀_mem, hd₀_ne, ?_⟩
  have hw_d₀ : w (σ₀ (d₀ : E)) = ∏ τ ∈ univ.erase σ₀, w (σ₀ (γ : E) - τ (γ : E)) := by
    have hd₀E : σ₀ (d₀ : E) = ∏ τ ∈ univ.erase σ₀, (σ₀ (γ : E) - τ (γ : E)) := by
      simpa [RingOfIntegers.mapRingHom_apply] using hd₀_eq
    rw [hd₀E, map_prod]
  rw [hw_d₀, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun τ _ ↦ by positivity) fun τ hτ ↦ ?_
  by_cases hPτ : P_of τ = P₁
  · have happrox : ∀ ρ : E →ₐ[F] L, P_of ρ = P₁ →
        w (ρ ((γ : E) - β)) ≤ (Q.asIdeal.absNorm : ℝ) ^ (-(N : ℤ)) := by
      intro ρ hρ
      have hsr_mem : s * r - 1 ∈ P₁.asIdeal ^ N := by
        simpa [neg_sub] using neg_mem hsr_one
      have hdiff : (γ : E) - β = ((γ - r * x : 𝓞 E) : E) + ((s * r - 1 : 𝓞 E) : E) * β := by
        calc (γ : E) - β
            = ((γ : E) - (r : E) * (x : E)) + ((r : E) * (x : E) - β) := by ring
          _ = ((γ : E) - (r : E) * (x : E)) + ((r : E) * (β * (s : E)) - β) := by rw [← hβ_eq]
          _ = ((γ - r * x : 𝓞 E) : E) + ((s * r - 1 : 𝓞 E) : E) * β := by
                push_cast; ring
      have hcomap : P₁.asIdeal ≤ Q.asIdeal.comap (RingOfIntegers.mapRingHom ρ.toRingHom) :=
        (congrArg HeightOneSpectrum.asIdeal hρ).symm.le
      have hmap_pow : ∀ z ∈ P₁.asIdeal ^ N,
          RingOfIntegers.mapRingHom ρ.toRingHom z ∈ Q.asIdeal ^ N := by
        intro z hz
        have hle : (P₁.asIdeal ^ N).map (RingOfIntegers.mapRingHom ρ.toRingHom) ≤
            Q.asIdeal ^ N := by
          rw [Ideal.map_pow]
          exact pow_le_pow_left (Ideal.map_le_iff_le_comap.mpr hcomap) N
        exact hle (Ideal.mem_map_of_mem _ hz)
      have hw1 : w (ρ ((γ - r * x : 𝓞 E) : E)) ≤ (Q.asIdeal.absNorm : ℝ) ^ (-(N : ℤ)) := by
        have heq : ρ ((γ - r * x : 𝓞 E) : E) =
            ((RingOfIntegers.mapRingHom ρ.toRingHom (γ - r * x) : 𝓞 L) : L) :=
          (RingOfIntegers.mapRingHom_apply ρ.toRingHom _).symm
        rw [heq]
        exact finitePlace_le_zpow_neg_of_mem_pow w (hmap_pow _ hγ_P₁)
      have hw2 : w (ρ ((s * r - 1 : 𝓞 E) : E)) ≤ (Q.asIdeal.absNorm : ℝ) ^ (-(N : ℤ)) := by
        have heq : ρ ((s * r - 1 : 𝓞 E) : E) =
            ((RingOfIntegers.mapRingHom ρ.toRingHom (s * r - 1) : 𝓞 L) : L) :=
          (RingOfIntegers.mapRingHom_apply ρ.toRingHom _).symm
        rw [heq]
        exact finitePlace_le_zpow_neg_of_mem_pow w (hmap_pow _ hsr_mem)
      have hwρβ : w (ρ β) ≤ 1 :=
        (finitePlace_apply_eq_of_comapPrime_eq w (σ := ρ.toRingHom)
          (τ := σ₀.toRingHom) hρ β).le.trans hwβ
      rw [hdiff, map_add, map_mul]
      refine (w.add_le _ _).trans (max_le hw1 ?_)
      rw [map_mul w]
      calc w (ρ ((s * r - 1 : 𝓞 E) : E)) * w (ρ β)
          ≤ (Q.asIdeal.absNorm : ℝ) ^ (-(N : ℤ)) * 1 :=
            mul_le_mul hw2 hwρβ (by positivity) (by positivity)
        _ = (Q.asIdeal.absNorm : ℝ) ^ (-(N : ℤ)) := mul_one _
    have herr : w (σ₀ ((γ : E) - β) - τ ((γ : E) - β)) < w (σ₀ β - τ β) := by
      have hle_err : w (σ₀ ((γ : E) - β) - τ ((γ : E) - β)) ≤
          (Q.asIdeal.absNorm : ℝ) ^ (-(N : ℤ)) := by
        rw [sub_eq_add_neg]
        refine (w.add_le _ _).trans (max_le (happrox σ₀ rfl) ?_)
        rw [map_neg_eq_map]; exact happrox τ hPτ
      exact hle_err.trans_lt (hN_lt τ hτ)
    have hw_eq : w (σ₀ (γ : E) - τ (γ : E)) = w (σ₀ β - τ β) := by
      have hsplit : σ₀ (γ : E) - τ (γ : E) =
          (σ₀ β - τ β) + (σ₀ ((γ : E) - β) - τ ((γ : E) - β)) := by
        simp only [map_sub]; ring
      rw [hsplit]; exact nonarchimedean_eq_of_lt w herr
    rw [hw_eq]
    dsimp only [β]
    split_ifs with hle_α
    · exact le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _))
    · have hgt_σ₀ : 1 < w (σ₀ α) := lt_of_not_ge hle_α
      have hw_τα : w (τ α) = w (σ₀ α) :=
        finitePlace_apply_eq_of_comapPrime_eq w (σ := τ.toRingHom) (τ := σ₀.toRingHom) hPτ α
      have hinv : σ₀ α⁻¹ - τ α⁻¹ = (τ α - σ₀ α) / (σ₀ α * τ α) := by
        have h1 : σ₀ α ≠ 0 := (map_ne_zero σ₀).mpr hα_ne
        have h2 : τ α ≠ 0 := (map_ne_zero τ).mpr hα_ne
        rw [map_inv₀, map_inv₀]
        field_simp
      rw [hinv, map_div₀, map_mul w, max_eq_left hgt_σ₀.le, hw_τα, max_eq_left hgt_σ₀.le]
      have hpos : 0 < w (σ₀ α) * w (σ₀ α) := by positivity
      rw [div_mul_cancel₀ _ hpos.ne', ← neg_sub (σ₀ α) (τ α), map_neg_eq_map]
  · have hmem_other : P_of τ ∈ otherPrimes :=
      mem_erase.mpr ⟨hPτ, mem_image_of_mem P_of (mem_univ τ)⟩
    have hdvd_J : (P_of τ).asIdeal ∣ J_other := dvd_prod_of_mem _ hmem_other
    have hmem_Pτ : γ - t₀ ∈ (P_of τ).asIdeal := Ideal.dvd_iff_le.mp hdvd_J hγ_other
    have hw_one : w (σ₀ (γ : E) - τ (γ : E)) = 1 := by
      dsimp only [t₀] at hmem_Pτ ⊢
      by_cases hx : x ∈ P₁.asIdeal
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h] at hmem_Pτ
        have hγ_mem_P₁ : γ ∈ P₁.asIdeal := by
          have h1 : γ - r * x ∈ P₁.asIdeal := Ideal.pow_le_self hN0 hγ_P₁
          have h2 : r * x ∈ P₁.asIdeal := Ideal.mul_mem_left _ r hx
          simpa using add_mem h1 h2
        have hσ₀_lt : w (σ₀ (γ : E)) < 1 :=
          (finitePlace_map_coe_lt_one_iff w σ₀.toRingHom γ).mpr hγ_mem_P₁
        have hτ_sub_lt : w (τ (γ : E) - 1) < 1 := by
          have hsub_coe : τ (γ : E) - 1 = τ.toRingHom ((γ - 1 : 𝓞 E) : E) := by simp
          rw [hsub_coe]
          exact (finitePlace_map_coe_lt_one_iff w τ.toRingHom (γ - 1)).mpr hmem_Pτ
        have hτ_eq1 : w (τ (γ : E)) = 1 := by
          have hsplit : τ (γ : E) = 1 + (τ (γ : E) - 1) := by ring
          rw [hsplit, nonarchimedean_eq_of_lt w (by simpa using hτ_sub_lt), map_one]
        have hdiff_split : σ₀ (γ : E) - τ (γ : E) = (- τ (γ : E)) + σ₀ (γ : E) := by ring
        rw [hdiff_split, nonarchimedean_eq_of_lt w (by rw [map_neg_eq_map, hτ_eq1]; exact hσ₀_lt),
          map_neg_eq_map, hτ_eq1]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, sub_zero] at hmem_Pτ
        have hγ_notMem_P₁ : γ ∉ P₁.asIdeal := by
          intro hγ_in
          have h1 : γ - r * x ∈ P₁.asIdeal := Ideal.pow_le_self hN0 hγ_P₁
          have hrx : r * x ∈ P₁.asIdeal := by simpa using sub_mem hγ_in h1
          rcases P₁.isPrime.mem_or_mem hrx with hr_in | hx_in
          · exact hr_notMem hr_in
          · exact hx hx_in
        have hσ₀_eq1 : w (σ₀ (γ : E)) = 1 :=
          (finitePlace_map_coe_eq_one_iff w σ₀.toRingHom γ).mpr hγ_notMem_P₁
        have hτ_lt : w (τ (γ : E)) < 1 :=
          (finitePlace_map_coe_lt_one_iff w τ.toRingHom γ).mpr hmem_Pτ
        rw [sub_eq_add_neg,
          nonarchimedean_eq_of_lt w (by rw [map_neg_eq_map, hσ₀_eq1]; exact hτ_lt), hσ₀_eq1]
    rw [hw_one, one_mul, sub_eq_add_neg]
    refine (w.add_le _ _).trans ?_
    rw [map_neg_eq_map]
    refine max_le ?_ ?_
    · exact (le_max_left _ _).trans
        (le_mul_of_one_le_right (by positivity) (le_max_right _ _))
    · exact (le_max_left _ _).trans
        (le_mul_of_one_le_left (by positivity) (le_max_right _ _))

private lemma finitePlace_vandermonde_bound {F E L : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra F E] [Algebra F L] [Normal F L]
    [DecidableEq (E →ₐ[F] L)] (w : FinitePlace L) {α : E}
    (hα : IntermediateField.adjoin F {α} = ⊤) (hd2 : 2 ≤ finrank F E) :
    let δ : L := ∏ σ : E →ₐ[F] L, ∏ τ ∈ univ.erase σ, (σ α - τ α)
    let ℐ : Ideal (𝓞 L) :=
      ∏ σ : E →ₐ[F] L, (differentIdeal (𝓞 F) (𝓞 E)).map (RingOfIntegers.mapRingHom σ.toRingHom)
    w δ * (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ multiplicity w.maximalIdeal.asIdeal ℐ ≤
      ∏ σ : E →ₐ[F] L, max (w (σ α)) 1 ^ (2 * (finrank F E - 1)) := by
  classical
  intro δ ℐ
  by_cases hne : Nonempty (E →ₐ[F] L)
  · choose d_of hd_mem hd_ne hd_bound using
      fun σ₀ ↦ exists_local_differentIdeal_bound w hα hd2 σ₀
    let z : 𝓞 L := ∏ σ : E →ₐ[F] L, RingOfIntegers.mapRingHom σ.toRingHom (d_of σ)
    have hz_mem : z ∈ ℐ := Ideal.prod_mem_prod fun σ _ ↦ Ideal.mem_map_of_mem _ (hd_mem σ)
    have hz_ne : z ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro σ _ h0
      have h0L : σ (d_of σ : E) = 0 := by
        simpa [RingOfIntegers.mapRingHom_apply] using congrArg (fun u : 𝓞 L ↦ (u : L)) h0
      exact hd_ne σ ((FaithfulSMul.algebraMap_injective (𝓞 E) E)
        ((map_eq_zero σ).mp h0L))
    have hwδ : w δ ≤ w (z : L) *
        ∏ σ : E →ₐ[F] L, max (w (σ α)) 1 ^ (2 * (finrank F E - 1)) := by
      have hcard : Fintype.card (E →ₐ[F] L) = finrank F E := AlgHom.card_of_normal
      rw [← hcard, ← prod_erase_mul_eq_pow]
      have hwz : w (z : L) = ∏ σ : E →ₐ[F] L, w (σ (d_of σ : E)) := by
        simp [z, RingOfIntegers.mapRingHom_apply, map_prod]
      rw [hwz, ← prod_mul_distrib]
      calc w δ
          = ∏ σ : E →ₐ[F] L, ∏ τ ∈ univ.erase σ, w (σ α - τ α) := by
              simp [δ, map_prod]
        _ ≤ ∏ σ : E →ₐ[F] L, (w (σ (d_of σ : E)) *
              ∏ τ ∈ univ.erase σ, (max (w (σ α)) 1 * max (w (τ α)) 1)) :=
              prod_le_prod₀ (fun _ _ ↦ by positivity) fun σ _ ↦ hd_bound σ
    have hmul_z : w (z : L) *
        (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ multiplicity w.maximalIdeal.asIdeal ℐ ≤ 1 := by
      have hz_eq1 := FinitePlace.apply_mul_absNorm_pow_eq_one w hz_ne
      have hle_mult : multiplicity w.maximalIdeal.asIdeal ℐ ≤
          multiplicity w.maximalIdeal.asIdeal (span {z}) := by
        have hdvd : ℐ ∣ span {z} :=
          Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz_mem))
        obtain ⟨M, hM⟩ := hdvd
        have hfin := FiniteMultiplicity.of_prime_left w.maximalIdeal.prime
          (mt Ideal.span_singleton_eq_bot.mp hz_ne)
        have hdvd_pow : w.maximalIdeal.asIdeal ^ multiplicity w.maximalIdeal.asIdeal ℐ ∣
            span {z} := dvd_trans (pow_multiplicity_dvd _ _) ⟨M, hM⟩
        exact not_lt.mp (hfin.multiplicity_lt_iff_not_dvd.not.mpr (not_not.mpr hdvd_pow))
      have hN1 : 1 ≤ w.maximalIdeal.asIdeal.absNorm := by
        have h0 : w.maximalIdeal.asIdeal.absNorm ≠ 0 :=
          Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
        omega
      let mℐ := multiplicity w.maximalIdeal.asIdeal ℐ
      let mz := multiplicity w.maximalIdeal.asIdeal (span {z})
      have hpow : (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ mℐ ≤
          (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ mz := by
        exact_mod_cast Nat.pow_le_pow_right hN1 hle_mult
      calc w (z : L) * (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ mℐ
          ≤ w (z : L) * (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ mz :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = 1 := hz_eq1
    calc w δ * (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ multiplicity w.maximalIdeal.asIdeal ℐ
        ≤ (w (z : L) * ∏ σ : E →ₐ[F] L, max (w (σ α)) 1 ^ (2 * (finrank F E - 1))) *
            (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ multiplicity w.maximalIdeal.asIdeal ℐ :=
          mul_le_mul_of_nonneg_right hwδ (by positivity)
      _ = (w (z : L) *
            (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ multiplicity w.maximalIdeal.asIdeal ℐ) *
            ∏ σ : E →ₐ[F] L, max (w (σ α)) 1 ^ (2 * (finrank F E - 1)) := by ring
      _ ≤ 1 * ∏ σ : E →ₐ[F] L, max (w (σ α)) 1 ^ (2 * (finrank F E - 1)) :=
          mul_le_mul_of_nonneg_right hmul_z
            (prod_nonneg fun _ _ ↦ pow_nonneg (by positivity) _)
      _ = ∏ σ : E →ₐ[F] L, max (w (σ α)) 1 ^ (2 * (finrank F E - 1)) := one_mul _
  · have : IsEmpty (E →ₐ[F] L) := not_nonempty_iff.mp hne
    simp [δ, ℐ]

private lemma infinitePlace_vandermonde_bound {F E L : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Field L] [Algebra F E] [Algebra F L]
    [Normal F L] [Nonempty (E →ₐ[F] L)] [DecidableEq (E →ₐ[F] L)] (w : InfinitePlace L) (α : E) :
    let δ : L := ∏ σ : E →ₐ[F] L, ∏ τ ∈ univ.erase σ, (σ α - τ α)
    w δ ≤ 2 ^ (finrank F E * (finrank F E - 1)) *
      ∏ σ : E →ₐ[F] L, max (w (σ α)) 1 ^ (2 * (finrank F E - 1)) := by
  classical
  intro δ
  have hcard : Fintype.card (E →ₐ[F] L) = finrank F E := AlgHom.card_of_normal
  calc w δ
      = ∏ σ : E →ₐ[F] L, ∏ τ ∈ univ.erase σ, w (σ α - τ α) := by
          simp [δ, map_prod]
    _ ≤ ∏ σ : E →ₐ[F] L, ∏ τ ∈ univ.erase σ,
          (2 * (max (w (σ α)) 1 * max (w (τ α)) 1)) := by
          refine prod_le_prod₀ (fun _ _ ↦ prod_nonneg fun _ _ ↦ by positivity) fun σ _ ↦ ?_
          refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun τ _ ↦ ?_
          calc w (σ α - τ α)
              = w.val (σ α + -τ α) := by rw [sub_eq_add_neg]; rfl
            _ ≤ w.val (σ α) + w.val (-τ α) := w.val.add_le _ _
            _ = w (σ α) + w (τ α) := by rw [w.val.map_neg]; rfl
            _ ≤ max (w (σ α)) 1 + max (w (τ α)) 1 :=
                add_le_add (le_max_left _ _) (le_max_left _ _)
            _ ≤ 2 * max (w (σ α)) 1 * max (w (τ α)) 1 :=
                add_le_two_mul_mul_of_one_le (le_max_right _ _) (le_max_right _ _)
            _ = 2 * (max (w (σ α)) 1 * max (w (τ α)) 1) := by ring
    _ = (∏ _σ : E →ₐ[F] L, ∏ _τ ∈ univ.erase _σ, (2 : ℝ)) *
          ∏ σ : E →ₐ[F] L, ∏ τ ∈ univ.erase σ, (max (w (σ α)) 1 * max (w (τ α)) 1) := by
          simp_rw [prod_mul_distrib]
    _ = 2 ^ (finrank F E * (finrank F E - 1)) *
          ∏ σ : E →ₐ[F] L, max (w (σ α)) 1 ^ (2 * (finrank F E - 1)) := by
          rw [prod_erase_mul_eq_pow, hcard]
          congr 1
          have h1 : (∏ σ : E →ₐ[F] L, ∏ _τ ∈ univ.erase σ, (2 : ℝ)) =
              ∏ _σ : E →ₐ[F] L, (2 : ℝ) ^ (finrank F E - 1) := by
            refine prod_congr rfl fun σ _ ↦ ?_
            rw [prod_const, card_erase_of_mem (mem_univ σ), card_univ, hcard]
          rw [h1, prod_const, card_univ, hcard, ← pow_mul, mul_comm]

end Helpers

section MainBounds

/-- **Silverman's relative discriminant inequality**: for any finite extension $E / F$ of number
fields and any primitive element $\alpha \in E$ with $F(\alpha) = E$, the absolute ideal norm of
the relative discriminant $\mathfrak{d}_{E/F}$ satisfies
$\mathrm{N}(\mathfrak{d}_{E/F}) \le (2 H(\alpha)^2)^{[E : \mathbb{Q}] ([E : F] - 1)}$,
where $H(\alpha)$ is the absolute multiplicative Weil height. -/
theorem absNorm_relDiscr_le_absMulHeight₁_pow {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {α : E}
    (hα : IntermediateField.adjoin F {α} = ⊤) :
    (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) : ℝ) ≤
      (2 * absMulHeight₁ α ^ 2) ^ (finrank ℚ E * (finrank F E - 1)) := by
  classical
  let d := finrank F E
  by_cases hd : d ≤ 1
  · have hd_pos : 0 < d := finrank_pos
    have hd1 : finrank F E = 1 := by omega
    have hbij : Function.Bijective (algebraMap F E) :=
      Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd1
    let e : F ≃+* E := RingEquiv.ofBijective (algebraMap F E) hbij
    have hdiscr : (discr E).natAbs = (discr F).natAbs :=
      congrArg Int.natAbs (discr_eq_discr_of_ringEquiv F e).symm
    have htower := natAbs_discr_eq_pow_mul_absNorm_relDiscr F E
    rw [hd1, pow_one, hdiscr] at htower
    have hpos_F : 0 < (discr F).natAbs := Int.natAbs_pos.mpr (discr_ne_zero F)
    have hnorm1 : Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) = 1 :=
      Nat.eq_of_mul_eq_mul_left hpos_F (by linarith)
    simp [hnorm1, hd1]
  · have hd2 : 2 ≤ finrank F E := by omega
    -- Embed E into its normal closure L inside AlgebraicClosure ℚ.
    let ιE : E →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
    have : FiniteDimensional ℚ ιE.fieldRange := Module.Finite.range ιE.toLinearMap
    let L_sub : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      IntermediateField.normalClosure ℚ ιE.fieldRange (AlgebraicClosure ℚ)
    let L := ↥L_sub
    have : NumberField L := ⟨⟩
    let jE : E →+* L :=
      (IntermediateField.inclusion
        (IntermediateField.le_normalClosure ιE.fieldRange)).toRingHom.comp
        ιE.rangeRestrict.toRingHom
    let _ : Algebra E L := jE.toAlgebra
    let _ : Algebra F L := (jE.comp (algebraMap F E)).toAlgebra
    have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    have : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    have : Normal F L := Normal.tower_top_of_normal ℚ F L
    let σ_id : E →ₐ[F] L := IsScalarTower.toAlgHom F E L
    have : Nonempty (E →ₐ[F] L) := ⟨σ_id⟩
    have hcard : Fintype.card (E →ₐ[F] L) = finrank F E := AlgHom.card_of_normal
    let δ : L := ∏ σ : E →ₐ[F] L, ∏ τ ∈ univ.erase σ, (σ α - τ α)
    have hδ_ne : δ ≠ 0 := by
      dsimp only [δ]
      rw [prod_ne_zero_iff]
      intro σ _
      rw [prod_ne_zero_iff]
      intro τ hτ
      exact sub_ne_zero.mpr fun heq ↦ (ne_of_mem_erase hτ)
        (algHom_apply_inj_of_adjoin_eq_top hα heq.symm)
    let 𝒟 : Ideal (𝓞 E) := differentIdeal (𝓞 F) (𝓞 E)
    let ℐ : Ideal (𝓞 L) :=
      ∏ σ : E →ₐ[F] L, 𝒟.map (RingOfIntegers.mapRingHom σ.toRingHom)
    have h𝒟_ne : 𝒟 ≠ ⊥ := differentIdeal_ne_bot
    have hℐ_ne : ℐ ≠ ⊥ := by
      dsimp only [ℐ]
      rw [← Submodule.zero_eq_bot, prod_ne_zero_iff]
      intro σ _
      let _ : Algebra E L := σ.toRingHom.toAlgebra
      exact Ideal.map_ne_bot_of_ne_bot h𝒟_ne
    -- Norm of ℐ in 𝓞 L equals N(𝔇_{E/F}) ^ (d * [L : E]).
    let m := finrank E L
    have hm_pos : 0 < m := finrank_pos
    have hfinL : finrank ℚ L = finrank ℚ E * m :=
      (Module.finrank_mul_finrank ℚ E L).symm
    have hℐ_norm : ℐ.absNorm =
        (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E))) ^ (finrank F E * m) := by
      have h𝒟_norm : 𝒟.absNorm = Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) := by
        rw [TauCeti.relDiscr_def, Ideal.absNorm_relNorm]
      rw [map_prod, prod_congr rfl fun σ _ ↦
        absNorm_map_ringOfIntegers 𝒟 σ.toRingHom m hfinL,
        prod_const, card_univ, hcard, ← pow_mul, mul_comm m, h𝒟_norm]
    -- Finite-place product bound.
    have hfin_supp_δ : (fun w : FinitePlace L ↦ w δ).HasFiniteMulSupport :=
      FinitePlace.hasFiniteMulSupport hδ_ne
    have hfin_supp_ℐ : (fun w : FinitePlace L ↦
        (w.maximalIdeal.asIdeal.absNorm : ℝ) ^
          multiplicity w.maximalIdeal.asIdeal ℐ).HasFiniteMulSupport := by
      simpa only [Nat.cast_pow] using
        FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity ℐ fun I ↦ (I.absNorm : ℝ)
    have hfin_supp_lhs : (fun w : FinitePlace L ↦
        w δ * (w.maximalIdeal.asIdeal.absNorm : ℝ) ^
          multiplicity w.maximalIdeal.asIdeal ℐ).HasFiniteMulSupport :=
      (hfin_supp_δ.union hfin_supp_ℐ).subset (Function.mulSupport_mul _ _)
    have hfin_supp_max (σ : E →ₐ[F] L) :
        (fun w : FinitePlace L ↦ max (w (σ α)) 1).HasFiniteMulSupport := by
      rcases eq_or_ne (σ α) 0 with h0 | hne0
      · simp [h0, Function.HasFiniteMulSupport]
      · refine (FinitePlace.hasFiniteMulSupport hne0).subset fun w hw ↦ ?_
        rw [Function.mem_mulSupport] at hw ⊢
        exact fun h1 ↦ hw (by simp [h1])
    have hfin_supp_pow (σ : E →ₐ[F] L) :
        (fun w : FinitePlace L ↦
          max (w (σ α)) 1 ^ (2 * (finrank F E - 1))).HasFiniteMulSupport := by
      refine (hfin_supp_max σ).subset fun w hw ↦ ?_
      rw [Function.mem_mulSupport] at hw ⊢
      exact fun h1 ↦ hw (by simp [h1])
    have hfin_supp_rhs : (fun w : FinitePlace L ↦
        ∏ σ : E →ₐ[F] L, max (w (σ α)) 1 ^ (2 * (finrank F E - 1))).HasFiniteMulSupport := by
      refine (Set.Finite.biUnion (finite_toSet (univ : Finset (E →ₐ[F] L)))
        fun σ _ ↦ hfin_supp_pow σ).subset fun w hw ↦ ?_
      rw [Function.mem_mulSupport] at hw
      by_contra hnot
      refine hw (prod_eq_one fun σ _ ↦ ?_)
      by_contra hσ
      exact hnot (Set.mem_iUnion₂.mpr ⟨σ, mem_univ σ, hσ⟩)
    have hℐ_finprod : (∏ᶠ w : FinitePlace L,
        (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ multiplicity w.maximalIdeal.asIdeal ℐ) =
        (ℐ.absNorm : ℝ) := by
      conv_rhs => rw [← FinitePlace.finprod_finitePlace_pow_multiplicity hℐ_ne]
      rw [map_finprod Ideal.absNorm
        (FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity ℐ (·)), Nat.cast_finprod']
      exact finprod_congr fun w ↦ by simp
    have hfin_prod_bound : (∏ᶠ w : FinitePlace L, w δ) * (ℐ.absNorm : ℝ) ≤
        ∏ σ : E →ₐ[F] L, (∏ᶠ w : FinitePlace L, max (w (σ α)) 1) ^ (2 * (finrank F E - 1)) := by
      rw [← hℐ_finprod, ← finprod_mul_distrib hfin_supp_δ hfin_supp_ℐ]
      calc (∏ᶠ w : FinitePlace L,
            w δ * (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ multiplicity w.maximalIdeal.asIdeal ℐ)
          ≤ ∏ᶠ w : FinitePlace L,
              ∏ σ : E →ₐ[F] L, max (w (σ α)) 1 ^ (2 * (finrank F E - 1)) := by
            refine finprod_le_finprod₀ hfin_supp_lhs (fun _ ↦ by positivity) hfin_supp_rhs
              fun w ↦ finitePlace_vandermonde_bound w hα hd2
        _ = ∏ σ : E →ₐ[F] L,
              ∏ᶠ w : FinitePlace L, max (w (σ α)) 1 ^ (2 * (finrank F E - 1)) :=
            finprod_prod_comm univ
              (fun (w : FinitePlace L) (σ : E →ₐ[F] L) ↦
                max (w (σ α)) 1 ^ (2 * (finrank F E - 1)))
              fun σ _ ↦ hfin_supp_pow σ
        _ = ∏ σ : E →ₐ[F] L,
              (∏ᶠ w : FinitePlace L, max (w (σ α)) 1) ^ (2 * (finrank F E - 1)) := by
            refine prod_congr rfl fun σ _ ↦ ?_
            exact (finprod_pow (hfin_supp_max σ) _).symm
    -- Infinite-place product bound.
    have hinf_prod_bound : (∏ w : InfinitePlace L, w δ ^ w.mult) ≤
        2 ^ (finrank ℚ L * (finrank F E * (finrank F E - 1))) *
          ∏ σ : E →ₐ[F] L,
            (∏ w : InfinitePlace L, max (w (σ α)) 1 ^ w.mult) ^ (2 * (finrank F E - 1)) := by
      calc (∏ w : InfinitePlace L, w δ ^ w.mult)
          ≤ ∏ w : InfinitePlace L,
              (2 ^ (finrank F E * (finrank F E - 1)) *
                ∏ σ : E →ₐ[F] L, max (w (σ α)) 1 ^ (2 * (finrank F E - 1))) ^ w.mult := by
            refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦ ?_
            exact pow_le_pow_left₀ (by positivity) (infinitePlace_vandermonde_bound w α) _
        _ = (∏ w : InfinitePlace L, (2 ^ (finrank F E * (finrank F E - 1)) : ℝ) ^ w.mult) *
              ∏ w : InfinitePlace L,
                (∏ σ : E →ₐ[F] L, max (w (σ α)) 1 ^ (2 * (finrank F E - 1))) ^ w.mult := by
            simp_rw [mul_pow]
            rw [prod_mul_distrib]
        _ = 2 ^ (finrank ℚ L * (finrank F E * (finrank F E - 1))) *
              ∏ σ : E →ₐ[F] L,
                (∏ w : InfinitePlace L, max (w (σ α)) 1 ^ w.mult) ^ (2 * (finrank F E - 1)) := by
            congr 1
            · rw [prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← pow_mul, mul_comm]
            · simp_rw [← prod_pow]
              rw [prod_comm]
              refine prod_congr rfl fun σ _ ↦ prod_congr rfl fun w _ ↦ ?_
              rw [← pow_mul, ← pow_mul, mul_comm]
    -- Combine infinite and finite places via the product formula on δ ≠ 0.
    have hprod_formula := NumberField.prod_abs_eq_one hδ_ne
    have hcombined : (ℐ.absNorm : ℝ) ≤
        2 ^ (finrank ℚ L * (finrank F E * (finrank F E - 1))) *
          ∏ σ : E →ₐ[F] L, mulHeight₁ (σ α) ^ (2 * (finrank F E - 1)) := by
      calc (ℐ.absNorm : ℝ)
          = 1 * (ℐ.absNorm : ℝ) := (one_mul _).symm
        _ = ((∏ w : InfinitePlace L, w δ ^ w.mult) * (∏ᶠ w : FinitePlace L, w δ)) *
              (ℐ.absNorm : ℝ) := by rw [hprod_formula]
        _ = (∏ w : InfinitePlace L, w δ ^ w.mult) *
              ((∏ᶠ w : FinitePlace L, w δ) * (ℐ.absNorm : ℝ)) := mul_assoc _ _ _
        _ ≤ (2 ^ (finrank ℚ L * (finrank F E * (finrank F E - 1))) *
              ∏ σ : E →ₐ[F] L,
                (∏ w : InfinitePlace L, max (w (σ α)) 1 ^ w.mult) ^ (2 * (finrank F E - 1))) *
              ∏ σ : E →ₐ[F] L,
                (∏ᶠ w : FinitePlace L, max (w (σ α)) 1) ^ (2 * (finrank F E - 1)) :=
            mul_le_mul hinf_prod_bound hfin_prod_bound
              (mul_nonneg (finprod_nonneg fun _ ↦ by positivity) (by positivity))
              (by positivity)
        _ = 2 ^ (finrank ℚ L * (finrank F E * (finrank F E - 1))) *
              ∏ σ : E →ₐ[F] L, mulHeight₁ (σ α) ^ (2 * (finrank F E - 1)) := by
            rw [mul_assoc, ← prod_mul_distrib]
            congr 1
            refine prod_congr rfl fun σ _ ↦ ?_
            rw [← mul_pow, ← mulHeight₁_eq]
    have hheight_σ : ∀ σ : E →ₐ[F] L,
        mulHeight₁ (σ α) = absMulHeight₁ α ^ finrank ℚ L := by
      intro σ
      have habs : absMulHeight₁ (σ α) = absMulHeight₁ α := absMulHeight₁_map σ.toRingHom α
      rw [← habs, absMulHeight₁_eq_rpow,
        Real.rpow_inv_natCast_pow (mulHeight₁_nonneg _) finrank_pos.ne']
    have hpow_ineq :
        ((Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) : ℝ)) ^ (finrank F E * m) ≤
          ((2 * absMulHeight₁ α ^ 2) ^ (finrank ℚ E * (finrank F E - 1))) ^
            (finrank F E * m) := by
      rw [← Nat.cast_pow, ← hℐ_norm]
      refine hcombined.trans_eq ?_
      simp_rw [hheight_σ]
      rw [prod_const, card_univ, hcard, hfinL, ← pow_mul (2 * absMulHeight₁ α ^ 2), mul_pow]
      congr 1
      · congr 1
        ring
      · simp only [← pow_mul]
        congr 1
        ring
    have hexp_ne : finrank F E * m ≠ 0 := (mul_pos finrank_pos hm_pos).ne'
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hexp_ne).mp hpow_ineq

/-- Variant of `NumberField.absNorm_relDiscr_le_absMulHeight₁_pow` assuming
`Algebra.adjoin F {α} = ⊤`. -/
theorem absNorm_relDiscr_le_absMulHeight₁_pow_of_adjoin {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {α : E}
    (hα : Algebra.adjoin F {α} = ⊤) :
    (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) : ℝ) ≤
      (2 * absMulHeight₁ α ^ 2) ^ (finrank ℚ E * (finrank F E - 1)) :=
  absNorm_relDiscr_le_absMulHeight₁_pow (IntermediateField.adjoin_eq_top_of_algebra F {α} hα)

/-- Specialization of Silverman's inequality to $F = \mathbb{Q}$: for any number field $E$ and
primitive generator $\alpha \in E$ with $\mathbb{Q}(\alpha) = E$,
$|\Delta_E| \le (2 H(\alpha)^2)^{[E : \mathbb{Q}] ([E : \mathbb{Q}] - 1)}$. -/
theorem abs_discr_le_absMulHeight₁_pow {E : Type*} [Field E] [NumberField E] {α : E}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) :
    |(discr E : ℝ)| ≤
      (2 * absMulHeight₁ α ^ 2) ^ (finrank ℚ E * (finrank ℚ E - 1)) := by
  have h := abs_discr_eq_pow_mul_absNorm_relDiscr ℚ E
  rw [Rat.numberField_discr, Int.cast_one, abs_one, one_pow, one_mul] at h
  rw [h]
  exact absNorm_relDiscr_le_absMulHeight₁_pow hα

/-- **Normalized root form of Silverman's relative discriminant bound**: for any extension $E / F$
of number fields and $\alpha \in E$ with $F(\alpha) = E$,
$\mathrm{N}(\mathfrak{d}_{E/F})^{1 / ([E : \mathbb{Q}][E : F])} \le 2 H(\alpha)^2$. -/
theorem rpow_absNorm_relDiscr_le_two_mul_sq_absMulHeight₁ {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {α : E}
    (hα : IntermediateField.adjoin F {α} = ⊤) :
    (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) : ℝ) ^
        (1 / ((finrank ℚ E * finrank F E : ℕ) : ℝ)) ≤
      2 * absMulHeight₁ α ^ 2 := by
  have hn_pos : 0 < finrank ℚ E * finrank F E := mul_pos finrank_pos finrank_pos
  have hn_rpos : (0 : ℝ) < (finrank ℚ E * finrank F E : ℕ) := Nat.cast_pos.mpr hn_pos
  have hbase_ge1 : 1 ≤ 2 * absMulHeight₁ α ^ 2 := by
    have h1 : 1 ≤ absMulHeight₁ α := one_le_absMulHeight₁ α
    nlinarith
  have hle_exp : finrank ℚ E * (finrank F E - 1) ≤ finrank ℚ E * finrank F E :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hpow_le : (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) : ℝ) ≤
      (2 * absMulHeight₁ α ^ 2) ^ (finrank ℚ E * finrank F E) :=
    (absNorm_relDiscr_le_absMulHeight₁_pow hα).trans
      (pow_le_pow_right₀ hbase_ge1 hle_exp)
  calc (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) : ℝ) ^
          (1 / ((finrank ℚ E * finrank F E : ℕ) : ℝ))
      ≤ ((2 * absMulHeight₁ α ^ 2) ^ (finrank ℚ E * finrank F E)) ^
          (1 / ((finrank ℚ E * finrank F E : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
    _ = 2 * absMulHeight₁ α ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hn_rpos.ne', Real.rpow_one]

/-- **Widmer's logarithmic-height relative discriminant bound**: for any extension $E / F$ of
number fields and $\alpha \in E$ with $F(\alpha) = E$,
$\mathrm{N}(\mathfrak{d}_{E/F})^{1 / ([E : \mathbb{Q}][E : F])} \le 2 \exp(2 h(\alpha))$. -/
theorem rpow_absNorm_relDiscr_le_exp_absLogHeight₁ {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {α : E}
    (hα : IntermediateField.adjoin F {α} = ⊤) :
    (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) : ℝ) ^
        (1 / ((finrank ℚ E * finrank F E : ℕ) : ℝ)) ≤
      2 * Real.exp (2 * absLogHeight₁ α) := by
  have hpos : 0 < absMulHeight₁ α := zero_lt_one.trans_le (one_le_absMulHeight₁ α)
  have hexp : Real.exp (2 * absLogHeight₁ α) = absMulHeight₁ α ^ 2 := by
    rw [absLogHeight₁, two_mul, Real.exp_add, Real.exp_log hpos, sq]
  rw [hexp]
  exact rpow_absNorm_relDiscr_le_two_mul_sq_absMulHeight₁ hα

/-- Variant of `NumberField.rpow_absNorm_relDiscr_le_exp_absLogHeight₁` assuming
`Algebra.adjoin F {α} = ⊤`. -/
theorem rpow_absNorm_relDiscr_le_exp_absLogHeight₁_of_adjoin {F E : Type*} [Field F]
    [NumberField F] [Field E] [NumberField E] [Algebra F E] {α : E}
    (hα : Algebra.adjoin F {α} = ⊤) :
    (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) : ℝ) ^
        (1 / ((finrank ℚ E * finrank F E : ℕ) : ℝ)) ≤
      2 * Real.exp (2 * absLogHeight₁ α) :=
  rpow_absNorm_relDiscr_le_exp_absLogHeight₁
    (IntermediateField.adjoin_eq_top_of_algebra F {α} hα)

end MainBounds

section SharpnessWitnesses

/-- Base-case sharpness witness on $\mathbb{Q} / \mathbb{Q}$ at $\alpha = 1$: both sides of
Silverman's relative discriminant inequality equal $1$. -/
theorem absNorm_relDiscr_rat_eq_silverman_bound :
    IntermediateField.adjoin ℚ {(1 : ℚ)} = ⊤ ∧
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 ℚ)) : ℝ) = 1 ∧
      (2 * absMulHeight₁ (1 : ℚ) ^ 2) ^ (finrank ℚ ℚ * (finrank ℚ ℚ - 1)) = 1 := by
  have hadj : IntermediateField.adjoin ℚ {(1 : ℚ)} = ⊤ := Subsingleton.elim _ _
  have hnorm : (Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 ℚ)) : ℝ) = 1 := by
    have h := abs_discr_eq_pow_mul_absNorm_relDiscr ℚ ℚ
    rw [Rat.numberField_discr, Int.cast_one, abs_one, one_pow, one_mul] at h
    exact h.symm
  exact ⟨hadj, hnorm, by simp [Module.finrank_self]⟩

/-- Nontrivial sharpness witness on the Gaussian rationals
$E = \mathbb{Q}(i) = \mathrm{CyclotomicField}\,4\,\mathbb{Q}$: there exists a primitive generator
$\zeta \in E$ with $H(\zeta) = 1$ such that both sides of Silverman's relative discriminant
inequality equal $4$, showing that the constant $2$ and exponent $[E : \mathbb{Q}]([E : F] - 1)$
are sharp. -/
theorem absNorm_relDiscr_cyclotomicField_four_eq_silverman_bound :
    ∃ ζ : CyclotomicField 4 ℚ,
      IntermediateField.adjoin ℚ {ζ} = ⊤ ∧
      absMulHeight₁ ζ = 1 ∧
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 (CyclotomicField 4 ℚ))) : ℝ) = 4 ∧
      (2 * absMulHeight₁ ζ ^ 2) ^
        (finrank ℚ (CyclotomicField 4 ℚ) * (finrank ℚ (CyclotomicField 4 ℚ) - 1)) = 4 := by
  let E := CyclotomicField 4 ℚ
  have : IsCyclotomicExtension {4} ℚ E := CyclotomicField.isCyclotomicExtension 4 ℚ
  let ζ : E := IsCyclotomicExtension.zeta 4 ℚ E
  have hdeg : finrank ℚ E = 2 := by
    rw [IsCyclotomicExtension.finrank E
      (Polynomial.cyclotomic.irreducible_rat (n := 4) (by decide))]
    decide
  have hadj : IntermediateField.adjoin ℚ {ζ} = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra ℚ {ζ}
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top
        (IsCyclotomicExtension.zeta_spec 4 ℚ E))
  have hζ_pow : ζ ^ 4 = 1 := (IsCyclotomicExtension.zeta_spec 4 ℚ E).pow_eq_one
  have hH : absMulHeight₁ ζ = 1 := by
    have hp : absMulHeight₁ ζ ^ 4 = 1 := by
      rw [← absMulHeight₁_pow, hζ_pow, absMulHeight₁_one]
    exact (pow_eq_one_iff_of_nonneg (zero_le_one.trans (one_le_absMulHeight₁ ζ))
      (by decide)).mp hp
  have hnorm : (Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 E)) : ℝ) = 4 := by
    have h := abs_discr_eq_pow_mul_absNorm_relDiscr ℚ E
    rw [Rat.numberField_discr, Int.cast_one, abs_one, one_pow, one_mul,
      ← Int.cast_abs, NumberField.WorkedExamples.abs_discr_cyclotomicField_four] at h
    simpa using h.symm
  refine ⟨ζ, hadj, hH, hnorm, ?_⟩
  rw [hH, hdeg]
  norm_num

end SharpnessWitnesses

end NumberField
