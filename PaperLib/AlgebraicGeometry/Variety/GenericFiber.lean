/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.ProjectionDegree

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Algebraic Elimination and Generic Fiber Cardinality for Dominant Projections

Building on `PaperLib.AlgebraicGeometry.Variety.ProjectionDegree`, this module proves algebraic
elimination and generic `m`-to-`1` fiber cardinality for dominant coordinate projections of
irreducible affine varieties over algebraically closed fields of characteristic `0`:

1. **Hypersurface dimension drop**: the zero locus of any nonzero polynomial `D` in
   `MvPolynomial (Fin d) K` over an algebraically closed field `K` has topological Zariski Krull
   dimension strictly less than `d`.
2. **Separable primitive-element fiber parametrization**: for a `d`-dimensional Zariski-closed
   irreducible variety `V ⊆ Fin n → K` over an algebraically closed field `K` of characteristic `0`
   and a dominant projection `κ : Fin d → Fin n`, there exists a nonzero discriminant polynomial
   `D_all` in `MvPolynomial (Fin d) K`, a separable elimination polynomial `M` of degree
   `affineProjDegree V κ`, rational reconstruction polynomials `H j / D_den`, a separating linear
   form/coordinate `P₀`, and coordinate minimal polynomials `Q_alg j`, parametrizing every fiber
   above `D_all w ≠ 0`.
3. **Generic `m`-to-`1` fiber cardinality**: outside the proper Zariski-closed subset
   `W = zeroLocus K {D_all}` (`topologicalKrullDim W < d`), every fiber `{x ∈ V | x ∘ κ = w}` is
   finite of exact cardinality `affineProjDegree V κ`.

## Main declarations

* `AlgebraicGeometry.topologicalKrullDim_zeroLocus_singleton_lt`: strict dimension bound `< d` for
  the zero locus of any nonzero `D : MvPolynomial (Fin d) K`.
* `AlgebraicGeometry.exists_separable_fiber_parametrization`: primitive-element algebraic
  elimination parametrization of generic fibers above `D_all w ≠ 0`.
* `AlgebraicGeometry.exists_zariskiClosed_card_fiber_eq_affineProjDegree`: generic `m`-to-`1` fiber
  cardinality outside a proper Zariski-closed locus `W` (`topologicalKrullDim W < d`).

## References

* Vahagn Aslanyan, *Complex solutions of polynomial equations on the unit circle*,
  arXiv:2409.12867 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Order Set TopologicalSpace Topology
open scoped IntermediateField

namespace AlgebraicGeometry

section GenericFiber

private lemma exists_clear_denom_poly {R K₀ : Type*} [CommRing R] [IsDomain R]
    [Field K₀] [Algebra R K₀] [IsFractionRing R K₀] (f : Polynomial K₀) :
    ∃ (c : R) (F : Polynomial R), c ≠ 0 ∧
      F.map (algebraMap R K₀) = Polynomial.C (algebraMap R K₀ c) * f := by
  refine Polynomial.induction_on' f ?_ ?_
  · rintro p q ⟨c₁, F₁, hc₁, hF₁⟩ ⟨c₂, F₂, hc₂, hF₂⟩
    refine ⟨c₁ * c₂, Polynomial.C c₂ * F₁ + Polynomial.C c₁ * F₂, mul_ne_zero hc₁ hc₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hF₁, hF₂, map_mul]
    ring
  · intro m k
    obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) k
    have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hs
    have hsK : algebraMap R K₀ s ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    refine ⟨s, Polynomial.monomial m r, hs0, ?_⟩
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, mul_div_cancel₀ _ hsK]

private lemma exists_integral_inv_mul {R A K₀ L : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A]
    [Field K₀] [Algebra R K₀] [IsFractionRing R K₀]
    [Field L] [Algebra A L] [IsFractionRing A L]
    [Algebra K₀ L] (hmap : ∀ r : R, algebraMap K₀ L (algebraMap R K₀ r) =
      algebraMap A L (algebraMap R A r))
    [Algebra.IsAlgebraic K₀ L] {b : A} (hb : b ≠ 0) :
    ∃ (r : R) (a' : A), r ≠ 0 ∧ algebraMap R A r = b * a' := by
  let y : L := algebraMap A L b
  have hy0 : y ≠ 0 := fun h0 ↦ hb ((IsFractionRing.injective A L) (h0.trans (map_zero _).symm))
  have hy_int : IsIntegral K₀ y := (Algebra.IsAlgebraic.isAlgebraic (R := K₀) y).isIntegral
  let μ : Polynomial K₀ := minpoly K₀ y
  have hμ_irr : Irreducible μ := minpoly.irreducible hy_int
  have hμ_c0 : μ.coeff 0 ≠ 0 := by
    intro hc0
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.2 hc0
    rcases hμ_irr.isUnit_or_isUnit hq with huX | huq
    · exact Polynomial.not_isUnit_X huX
    · have haeval : Polynomial.aeval y μ = 0 := minpoly.aeval K₀ y
      rw [hq, map_mul, Polynomial.aeval_X, mul_eq_zero] at haeval
      rcases haeval with hyz | hqy
      · exact hy0 hyz
      · obtain ⟨u, rfl⟩ := huq
        have hu_unit : IsUnit (Polynomial.aeval y (u : Polynomial K₀)) :=
          u.isUnit.map (Polynomial.aeval y).toMonoidHom
        exact hu_unit.ne_zero hqy
  obtain ⟨c, F, hc0, hF⟩ := exists_clear_denom_poly (R := R) (K₀ := K₀) μ
  have hcK : algebraMap R K₀ c ≠ 0 := fun h0 ↦
    hc0 ((IsFractionRing.injective R K₀) (h0.trans (map_zero _).symm))
  have hF0_K : algebraMap R K₀ (F.coeff 0) ≠ 0 := by
    have hcoeff := congrArg (fun p : Polynomial K₀ ↦ p.coeff 0) hF
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hcoeff
    rw [hcoeff]
    exact mul_ne_zero hcK hμ_c0
  have hF0 : F.coeff 0 ≠ 0 := fun h0 ↦ hF0_K (by simp [h0])
  have heval_L : Polynomial.eval₂ (algebraMap A L) y (F.map (algebraMap R A)) = 0 := by
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap A L).comp (algebraMap R A) =
        (algebraMap K₀ L).comp (algebraMap R K₀) := RingHom.ext fun r ↦ (hmap r).symm
    rw [hcomp, ← Polynomial.eval₂_map, hF, ← Polynomial.aeval_def, map_mul,
      minpoly.aeval K₀ y, mul_zero]
  have heval_A : Polynomial.eval b (F.map (algebraMap R A)) = 0 := by
    apply IsFractionRing.injective A L
    rw [map_zero, ← heval_L]
    simp [y]
  have hdiv := congrArg (fun p : Polynomial R ↦ Polynomial.eval b (p.map (algebraMap R A)))
    (Polynomial.X_mul_divX_add F)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    heval_A] at hdiv
  refine ⟨F.coeff 0, -Polynomial.eval b (F.divX.map (algebraMap R A)), hF0, ?_⟩
  linear_combination hdiv

private lemma exists_homogenized_subst {K : Type*} [Field K] {n d : ℕ}
    {K₀ : Type*} [Field K₀] [Algebra (MvPolynomial (Fin d) K) K₀]
    [IsFractionRing (MvPolynomial (Fin d) K) K₀]
    [Algebra K K₀] [IsScalarTower K (MvPolynomial (Fin d) K) K₀]
    {D : MvPolynomial (Fin d) K} (hD0 : D ≠ 0)
    (H : Fin n → Polynomial (MvPolynomial (Fin d) K))
    (Φ : MvPolynomial (Fin n) K →ₐ[K] Polynomial K₀)
    (hΦ : ∀ j : Fin n, Φ (MvPolynomial.X j) =
      Polynomial.C (algebraMap (MvPolynomial (Fin d) K) K₀ D)⁻¹ *
        (H j).map (algebraMap (MvPolynomial (Fin d) K) K₀))
    (p : MvPolynomial (Fin n) K) :
    ∃ (k : ℕ) (S : Polynomial (MvPolynomial (Fin d) K)),
      Polynomial.C (algebraMap (MvPolynomial (Fin d) K) K₀ (D ^ k)) * Φ p =
        S.map (algebraMap (MvPolynomial (Fin d) K) K₀) ∧
      ∀ (z : Fin d → K), MvPolynomial.eval z D ≠ 0 → ∀ t : K,
        (MvPolynomial.eval z D) ^ k *
          MvPolynomial.eval
            (fun j ↦ ((H j).map (MvPolynomial.eval z)).eval t / MvPolynomial.eval z D) p =
          (S.map (MvPolynomial.eval z)).eval t := by
  let R := MvPolynomial (Fin d) K
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, Polynomial.C (MvPolynomial.C c), ?_, ?_⟩
    · simp only [pow_zero, map_one, one_mul, Polynomial.map_C]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_apply,
        IsScalarTower.algebraMap_apply K R K₀ c]
      rfl
    · intro z _ t
      simp
  | add p₁ p₂ hp₁ hp₂ =>
    obtain ⟨k₁, S₁, hS₁_alg, hS₁_eval⟩ := hp₁
    obtain ⟨k₂, S₂, hS₂_alg, hS₂_eval⟩ := hp₂
    refine ⟨k₁ + k₂, Polynomial.C (D ^ k₂) * S₁ + Polynomial.C (D ^ k₁) * S₂, ?_, ?_⟩
    · have h1 : Polynomial.C (algebraMap R K₀ (D ^ k₁)) *
          Polynomial.C (algebraMap R K₀ (D ^ k₂)) * Φ p₁ =
          Polynomial.C (algebraMap R K₀ (D ^ k₂)) * S₁.map (algebraMap R K₀) := by
        calc Polynomial.C (algebraMap R K₀ (D ^ k₁)) *
              Polynomial.C (algebraMap R K₀ (D ^ k₂)) * Φ p₁
            = Polynomial.C (algebraMap R K₀ (D ^ k₂)) *
                (Polynomial.C (algebraMap R K₀ (D ^ k₁)) * Φ p₁) := by ring
          _ = Polynomial.C (algebraMap R K₀ (D ^ k₂)) * S₁.map (algebraMap R K₀) := by
                rw [hS₁_alg]
      have h2 : Polynomial.C (algebraMap R K₀ (D ^ k₁)) *
          Polynomial.C (algebraMap R K₀ (D ^ k₂)) * Φ p₂ =
          Polynomial.C (algebraMap R K₀ (D ^ k₁)) * S₂.map (algebraMap R K₀) := by
        rw [mul_assoc, hS₂_alg]
      rw [pow_add, map_mul, Polynomial.C_mul, map_add, mul_add, h1, h2]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
      rfl
    · intro z hzD t
      simp only [pow_add, map_add, mul_add, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        MvPolynomial.eval_pow]
      have e1 := hS₁_eval z hzD t
      have e2 := hS₂_eval z hzD t
      linear_combination (MvPolynomial.eval z D) ^ k₂ * e1 + (MvPolynomial.eval z D) ^ k₁ * e2
  | mul_X p₁ j hp₁ =>
    obtain ⟨k₁, S₁, hS₁_alg, hS₁_eval⟩ := hp₁
    refine ⟨k₁ + 1, S₁ * H j, ?_, ?_⟩
    · have hDK : algebraMap R K₀ D ≠ 0 := fun h0 ↦
        hD0 ((IsFractionRing.injective R K₀) (h0.trans (map_zero _).symm))
      rw [pow_succ, map_mul, Polynomial.C_mul, map_mul, hΦ j, Polynomial.map_mul]
      calc Polynomial.C (algebraMap R K₀ (D ^ k₁)) * Polynomial.C (algebraMap R K₀ D) *
            (Φ p₁ * (Polynomial.C (algebraMap R K₀ D)⁻¹ *
              (H j).map (algebraMap R K₀)))
          = (Polynomial.C (algebraMap R K₀ (D ^ k₁)) * Φ p₁) *
              ((Polynomial.C (algebraMap R K₀ D) * Polynomial.C (algebraMap R K₀ D)⁻¹) *
                (H j).map (algebraMap R K₀)) := by ring
        _ = S₁.map (algebraMap R K₀) * (1 * (H j).map (algebraMap R K₀)) := by
              rw [hS₁_alg, ← Polynomial.C_mul, mul_inv_cancel₀ hDK, map_one]
        _ = S₁.map (algebraMap R K₀) * (H j).map (algebraMap R K₀) := by rw [one_mul]
    · intro z hzD t
      rw [pow_succ, map_mul, MvPolynomial.eval_X, Polynomial.map_mul, Polynomial.eval_mul,
        ← hS₁_eval z hzD t]
      calc (MvPolynomial.eval z D ^ k₁ * MvPolynomial.eval z D) *
            (MvPolynomial.eval
                (fun i ↦ ((H i).map (MvPolynomial.eval z)).eval t / MvPolynomial.eval z D) p₁ *
              (((H j).map (MvPolynomial.eval z)).eval t / MvPolynomial.eval z D))
          = (MvPolynomial.eval z D ^ k₁ *
              MvPolynomial.eval
                (fun i ↦ ((H i).map (MvPolynomial.eval z)).eval t / MvPolynomial.eval z D) p₁) *
              (((H j).map (MvPolynomial.eval z)).eval t / MvPolynomial.eval z D *
                MvPolynomial.eval z D) := by ring
        _ = (MvPolynomial.eval z D ^ k₁ *
              MvPolynomial.eval
                (fun i ↦ ((H i).map (MvPolynomial.eval z)).eval t / MvPolynomial.eval z D) p₁) *
              ((H j).map (MvPolynomial.eval z)).eval t := by
              rw [div_mul_cancel₀ _ hzD]

private lemma lt_of_add_one_le_nat {x : WithBot ℕ∞} {d : ℕ}
    (hx : x ≠ ⊥) (hle : x + 1 ≤ (d : WithBot ℕ∞)) : x < (d : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => exact (hx rfl).elim
  | coe a =>
    cases a using ENat.recTopCoe with
    | top =>
      exfalso
      have htop : (⊤ : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by simpa using hle
      exact (WithBot.coe_lt_coe.2 (ENat.natCast_lt_top d)).not_ge htop
    | coe k =>
      have hk : k + 1 ≤ d := by exact_mod_cast hle
      exact_mod_cast (by omega : k < d)

/-- The zero locus of any nonzero polynomial `D : MvPolynomial (Fin d) K` over a field `K` has
topological Zariski Krull dimension strictly less than `d`. -/
theorem topologicalKrullDim_zeroLocus_singleton_lt {K : Type*} [Field K]
    {d : ℕ} {D : MvPolynomial (Fin d) K} (hD : D ≠ 0) :
    @topologicalKrullDim {z // z ∈ MvPolynomial.zeroLocus K (Ideal.span {D})}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (Fin d))) <
      (d : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin d → K) := affineZariskiTopology K (Fin d)
  let W : Set (Fin d → K) := MvPolynomial.zeroLocus K (Ideal.span {D})
  by_cases hW_empty : W = ∅
  · have _ : IsEmpty {z // z ∈ W} := ⟨fun ⟨z, hz⟩ ↦ by rw [hW_empty] at hz; exact hz⟩
    have _ : IsEmpty (IrreducibleCloseds {z // z ∈ W}) :=
      ⟨fun C ↦ let ⟨x, _⟩ := C.isIrreducible.nonempty; IsEmpty.false x⟩
    have hbot : @topologicalKrullDim {z // z ∈ W} _ = ⊥ := by
      rw [topologicalKrullDim]
      exact Order.krullDim_eq_bot
    rw [hbot]
    exact WithBot.bot_lt_coe _
  · obtain ⟨w₀, hw₀⟩ := Set.ne_empty_iff_nonempty.1 hW_empty
    let R := MvPolynomial (Fin d) K
    let J : Ideal R := MvPolynomial.vanishingIdeal K W
    have hJ_ne_top : J ≠ ⊤ := by
      intro htop
      have h1 : (1 : R) ∈ J := htop ▸ Submodule.mem_top
      have hev := h1 w₀ hw₀
      simp at hev
    have hD_mem : D ∈ J :=
      MvPolynomial.le_vanishingIdeal_zeroLocus (Ideal.span {D}) (Ideal.subset_span rfl)
    have hbot_lt : (⊥ : Ideal R) < J := lt_of_le_of_ne bot_le fun h0 ↦ hD (by rwa [← h0] at hD_mem)
    have hring_le := TauCeti.ringKrullDim_quotient_add_one_le_of_lt (p := (⊥ : Ideal R)) (q := J)
      hbot_lt
    have hring_bot : ringKrullDim (R ⧸ (⊥ : Ideal R)) = (d : WithBot ℕ∞) := by
      let e : R ≃+* R ⧸ (⊥ : Ideal R) :=
        RingEquiv.ofBijective (Ideal.Quotient.mk (⊥ : Ideal R))
          ⟨(RingHom.injective_iff_ker_eq_bot _).2 Ideal.mk_ker, Ideal.Quotient.mk_surjective⟩
      rw [e.symm.ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_field K, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hJ_nontriv : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJ_ne_top
    have hJ_ne_bot : ringKrullDim (R ⧸ J) ≠ ⊥ := fun h0 ↦
      not_subsingleton_iff_nontrivial.2 hJ_nontriv (ringKrullDim_eq_bot_iff_subsingleton.1 h0)
    rw [hring_bot] at hring_le
    exact (topologicalKrullDim_subspace_le_ringKrullDim_quotient W).trans_lt
      (lt_of_add_one_le_nat hJ_ne_bot hring_le)

private lemma exists_primitive_integral_minpoly_bezout
    {R A K₀ L : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [Algebra R A]
    [Field K₀] [Algebra R K₀] [IsFractionRing R K₀]
    [Field L] [Algebra A L] [IsFractionRing A L] [Algebra K₀ L]
    (hmap_compat : ∀ r : R, algebraMap K₀ L (algebraMap R K₀ r) =
      algebraMap A L (algebraMap R A r))
    [FiniteDimensional K₀ L] [Algebra.IsSeparable K₀ L] :
    ∃ (t₀ : A) (c : R) (M A_bez B_bez : Polynomial R) (D_bez : R),
      K₀⟮algebraMap A L t₀⟯ = ⊤ ∧
      c ≠ 0 ∧ D_bez ≠ 0 ∧
      M.map (algebraMap R K₀) =
        Polynomial.C (algebraMap R K₀ c) * minpoly K₀ (algebraMap A L t₀) ∧
      M.natDegree = Module.finrank K₀ L ∧
      M.coeff (Module.finrank K₀ L) = c ∧
      A_bez * M + B_bez * Polynomial.derivative M = Polynomial.C D_bez ∧
      M.eval₂ (algebraMap R A) t₀ = 0 := by
  have _ : Algebra.IsAlgebraic K₀ L := Algebra.IsAlgebraic.of_finite K₀ L
  obtain ⟨θ, hθ_top⟩ := Field.exists_primitive_element K₀ L
  obtain ⟨a₀, b₀, hb₀, hθ_eq⟩ := IsFractionRing.div_surjective (A := A) θ
  have hb₀_ne : b₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hb₀
  obtain ⟨r₀, a', hr₀_ne, hr₀_eq⟩ := exists_integral_inv_mul (R := R) (A := A) (K₀ := K₀)
    (L := L) hmap_compat hb₀_ne
  let t₀ : A := a₀ * a'
  let y₀ : L := algebraMap A L t₀
  have hr₀K_ne : algebraMap R K₀ r₀ ≠ 0 := fun h0 ↦
    hr₀_ne ((IsFractionRing.injective R K₀) (h0.trans (map_zero _).symm))
  have hr₀L_ne : algebraMap K₀ L (algebraMap R K₀ r₀) ≠ 0 := fun h0 ↦
    hr₀K_ne ((algebraMap K₀ L).injective (h0.trans (map_zero _).symm))
  have hy₀_eq : y₀ = θ * algebraMap K₀ L (algebraMap R K₀ r₀) := by
    have hb₀L : algebraMap A L b₀ ≠ 0 := fun h0 ↦
      hb₀_ne ((IsFractionRing.injective A L) (h0.trans (map_zero _).symm))
    calc y₀ = algebraMap A L a₀ * algebraMap A L a' := map_mul _ a₀ a'
      _ = (θ * algebraMap A L b₀) * algebraMap A L a' := by
            rw [← hθ_eq, div_mul_cancel₀ _ hb₀L]
      _ = θ * algebraMap A L (b₀ * a') := by rw [mul_assoc, ← map_mul]
      _ = θ * algebraMap K₀ L (algebraMap R K₀ r₀) := by rw [← hr₀_eq, hmap_compat]
  have hy₀_top : K₀⟮y₀⟯ = ⊤ := by
    rw [eq_top_iff, ← hθ_top, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    have hθ_mem : θ = y₀ * (algebraMap K₀ L (algebraMap R K₀ r₀))⁻¹ := by
      rw [hy₀_eq, mul_assoc, mul_inv_cancel₀ hr₀L_ne, mul_one]
    rw [hθ_mem]
    exact IntermediateField.mul_mem _ (IntermediateField.mem_adjoin_simple_self K₀ y₀)
      (IntermediateField.inv_mem _ (IntermediateField.algebraMap_mem _ _))
  have hy₀_int : IsIntegral K₀ y₀ := (Algebra.IsAlgebraic.isAlgebraic (R := K₀) y₀).isIntegral
  let μ : Polynomial K₀ := minpoly K₀ y₀
  have hμ_deg : μ.natDegree = Module.finrank K₀ L := by
    rw [← IntermediateField.adjoin.finrank hy₀_int, hy₀_top]
    exact LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
  obtain ⟨c, M, hc_ne, hM⟩ := exists_clear_denom_poly (R := R) (K₀ := K₀) μ
  have hcK : algebraMap R K₀ c ≠ 0 := fun h0 ↦
    hc_ne ((IsFractionRing.injective R K₀) (h0.trans (map_zero _).symm))
  have hM_deg : M.natDegree = Module.finrank K₀ L := by
    rw [← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K₀), hM,
      Polynomial.natDegree_C_mul hcK, hμ_deg]
  have hM_lead : M.coeff (Module.finrank K₀ L) = c := by
    apply IsFractionRing.injective R K₀
    rw [← Polynomial.coeff_map, hM, Polynomial.coeff_C_mul, ← hμ_deg]
    have hmon : μ.leadingCoeff = 1 := minpoly.monic hy₀_int
    rw [Polynomial.leadingCoeff] at hmon
    rw [hmon, mul_one]
  have hμ_sep : μ.Separable := Algebra.IsSeparable.isSeparable K₀ y₀
  obtain ⟨A_k, B_k, hAB_k⟩ := (Polynomial.separable_def _).1 hμ_sep
  obtain ⟨dA, A_bez0, hdA_ne, hA_bez⟩ := exists_clear_denom_poly (R := R) (K₀ := K₀) A_k
  obtain ⟨dB, B_bez0, hdB_ne, hB_bez⟩ := exists_clear_denom_poly (R := R) (K₀ := K₀) B_k
  let A_bez : Polynomial R := Polynomial.C dB * A_bez0
  let B_bez : Polynomial R := Polynomial.C dA * B_bez0
  let D_bez : R := c * dA * dB
  have hD_bez_ne : D_bez ≠ 0 := mul_ne_zero (mul_ne_zero hc_ne hdA_ne) hdB_ne
  have hAB_R : A_bez * M + B_bez * Polynomial.derivative M = Polynomial.C D_bez := by
    apply Polynomial.map_injective (algebraMap R K₀) (IsFractionRing.injective R K₀)
    have hM' : (Polynomial.derivative M).map (algebraMap R K₀) =
        Polynomial.C (algebraMap R K₀ c) * Polynomial.derivative μ := by
      rw [← Polynomial.derivative_map, hM, Polynomial.derivative_C_mul]
    simp only [A_bez, B_bez, D_bez, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      hA_bez, hB_bez, hM, hM']
    calc (Polynomial.C (algebraMap R K₀ dB) * (Polynomial.C (algebraMap R K₀ dA) * A_k)) *
          (Polynomial.C (algebraMap R K₀ c) * μ) +
          (Polynomial.C (algebraMap R K₀ dA) * (Polynomial.C (algebraMap R K₀ dB) * B_k)) *
          (Polynomial.C (algebraMap R K₀ c) * Polynomial.derivative μ)
        = Polynomial.C (algebraMap R K₀ (c * dA * dB)) *
            (A_k * μ + B_k * Polynomial.derivative μ) := by
          simp only [map_mul]; ring
      _ = Polynomial.C (algebraMap R K₀ (c * dA * dB)) := by
          rw [hAB_k, mul_one]
  have hM_in_A : M.eval₂ (algebraMap R A) t₀ = 0 := by
    apply IsFractionRing.injective A L
    rw [map_zero]
    have h1 : algebraMap A L (M.eval₂ (algebraMap R A) t₀) =
        (M.map (algebraMap R K₀)).aeval y₀ := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
      congr 1
      exact RingHom.ext fun r ↦ (hmap_compat r).symm
    rw [h1, hM, map_mul, minpoly.aeval K₀ y₀, mul_zero]
  exact ⟨t₀, c, M, A_bez, B_bez, D_bez, hy₀_top, hc_ne, hD_bez_ne, hM, hM_deg, hM_lead, hAB_R,
    hM_in_A⟩

private lemma exists_rational_reconstruction
    {n : ℕ} {R A K₀ L : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [Algebra R A]
    [Field K₀] [Algebra R K₀] [IsFractionRing R K₀]
    [Field L] [Algebra A L] [IsFractionRing A L] [Algebra K₀ L]
    (hmap_compat : ∀ r : R, algebraMap K₀ L (algebraMap R K₀ r) =
      algebraMap A L (algebraMap R A r))
    [Algebra.IsAlgebraic K₀ L]
    {t₀ : A} (hy₀_top : K₀⟮algebraMap A L t₀⟯ = ⊤) (x_A : Fin n → A) :
    ∃ (D_den : R) (H : Fin n → Polynomial R),
      D_den ≠ 0 ∧
      (∀ j : Fin n,
        ((H j).map (algebraMap R K₀)).aeval (algebraMap A L t₀) =
          algebraMap K₀ L (algebraMap R K₀ D_den) * algebraMap A L (x_A j)) ∧
      (∀ j : Fin n,
        algebraMap R A D_den * x_A j = (H j).eval₂ (algebraMap R A) t₀) := by
  classical
  let y₀ : L := algebraMap A L t₀
  have hy₀_int : IsIntegral K₀ y₀ := (Algebra.IsAlgebraic.isAlgebraic (R := K₀) y₀).isIntegral
  have hpoly_x (j : Fin n) :
      ∃ q : Polynomial K₀, Polynomial.aeval y₀ q = algebraMap A L (x_A j) := by
    have hmem : algebraMap A L (x_A j) ∈ (K₀⟮y₀⟯).toSubalgebra := by rw [hy₀_top]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hy₀_int.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hmem
    exact hmem
  choose q_x hq_x using hpoly_x
  have hcd_x (j : Fin n) : ∃ (c_j : R) (H_j : Polynomial R), c_j ≠ 0 ∧
      H_j.map (algebraMap R K₀) = Polynomial.C (algebraMap R K₀ c_j) * q_x j :=
    exists_clear_denom_poly (q_x j)
  choose c_x H_x0 hc_x_ne hH_x0 using hcd_x
  let D_den : R := ∏ j : Fin n, c_x j
  have hD_den_ne : D_den ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ ↦ hc_x_ne j
  let H : Fin n → Polynomial R := fun j ↦
    Polynomial.C (∏ i ∈ Finset.univ.erase j, c_x i) * H_x0 j
  have hH_eval (j : Fin n) :
      ((H j).map (algebraMap R K₀)).aeval y₀ =
        algebraMap K₀ L (algebraMap R K₀ D_den) * algebraMap A L (x_A j) := by
    have hD_split : D_den = (∏ i ∈ Finset.univ.erase j, c_x i) * c_x j :=
      (Finset.prod_erase_mul Finset.univ c_x (Finset.mem_univ j)).symm
    have hHmap : (H j).map (algebraMap R K₀) =
        Polynomial.C (algebraMap R K₀ D_den) * q_x j := by
      simp only [H, Polynomial.map_mul, Polynomial.map_C, hH_x0 j, hD_split, map_mul, mul_assoc]
    rw [hHmap, map_mul, Polynomial.aeval_C, hq_x j]
  have hH_in_A (j : Fin n) :
      algebraMap R A D_den * x_A j = (H j).eval₂ (algebraMap R A) t₀ := by
    apply IsFractionRing.injective A L
    rw [map_mul, ← hmap_compat D_den]
    symm
    have h1 : algebraMap A L ((H j).eval₂ (algebraMap R A) t₀) =
        ((H j).map (algebraMap R K₀)).aeval y₀ := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
      congr 1
      exact RingHom.ext fun r ↦ (hmap_compat r).symm
    exact h1.trans (hH_eval j)
  exact ⟨D_den, H, hD_den_ne, hH_eval, hH_in_A⟩

private lemma exists_mul_eq_M_mul_of_aeval_eq_zero
    {R K₀ L : Type*} [CommRing R] [IsDomain R]
    [Field K₀] [Algebra R K₀] [IsFractionRing R K₀]
    [Field L] [Algebra K₀ L]
    {y₀ : L} {c : R} {M : Polynomial R}
    (hM : M.map (algebraMap R K₀) = Polynomial.C (algebraMap R K₀ c) * minpoly K₀ y₀)
    {T : Polynomial R} (hT : (T.map (algebraMap R K₀)).aeval y₀ = 0) :
    ∃ (d_T : R) (Q_T : Polynomial R), d_T ≠ 0 ∧
      Polynomial.C (d_T * c) * T = M * Q_T := by
  obtain ⟨q, hq⟩ := minpoly.dvd K₀ y₀ hT
  obtain ⟨d_T, Q_T, hd_T_ne, hQ_T⟩ := exists_clear_denom_poly (R := R) (K₀ := K₀) q
  refine ⟨d_T, Q_T, hd_T_ne, ?_⟩
  apply Polynomial.map_injective (algebraMap R K₀) (IsFractionRing.injective R K₀)
  simp only [Polynomial.map_mul, Polynomial.map_C, map_mul, hQ_T, hM, hq]
  ring

private lemma aeval_homogenized_phi {K : Type*} [Field K] {n d : ℕ}
    {A K₀ L : Type*} [CommRing A] [IsDomain A] [Algebra K A]
    [Field K₀] [Algebra (MvPolynomial (Fin d) K) K₀]
    [IsFractionRing (MvPolynomial (Fin d) K) K₀]
    [Algebra K K₀] [IsScalarTower K (MvPolynomial (Fin d) K) K₀]
    [Field L] [Algebra A L] [IsFractionRing A L] [Algebra K L]
    [Algebra K₀ L] [IsScalarTower K K₀ L] [IsScalarTower K A L]
    (π : MvPolynomial (Fin n) K →ₐ[K] A)
    {D_den : MvPolynomial (Fin d) K} (hD_den_ne : D_den ≠ 0)
    (H : Fin n → Polynomial (MvPolynomial (Fin d) K))
    {y₀ : L}
    (hH_eval : ∀ j : Fin n,
      ((H j).map (algebraMap (MvPolynomial (Fin d) K) K₀)).aeval y₀ =
        algebraMap K₀ L (algebraMap (MvPolynomial (Fin d) K) K₀ D_den) *
          algebraMap A L (π (MvPolynomial.X j)))
    (p : MvPolynomial (Fin n) K) :
    (MvPolynomial.aeval (fun j ↦
      Polynomial.C (algebraMap (MvPolynomial (Fin d) K) K₀ D_den)⁻¹ *
        (H j).map (algebraMap (MvPolynomial (Fin d) K) K₀)) p).aeval y₀ =
      algebraMap A L (π p) := by
  let R := MvPolynomial (Fin d) K
  induction p using MvPolynomial.induction_on with
  | C c_k =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, Polynomial.algebraMap_apply,
      Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply K K₀ L,
      IsScalarTower.algebraMap_apply K A L c_k]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, map_add, map_add, map_add, hp₁, hp₂]
  | mul_X p₁ j hp₁ =>
    have hDK : algebraMap R K₀ D_den ≠ 0 := fun h0 ↦
      hD_den_ne ((IsFractionRing.injective R K₀) (h0.trans (map_zero _).symm))
    have hDL : algebraMap K₀ L (algebraMap R K₀ D_den) ≠ 0 := fun h0 ↦
      hDK ((algebraMap K₀ L).injective (h0.trans (map_zero _).symm))
    rw [map_mul, map_mul, map_mul, map_mul, hp₁, MvPolynomial.aeval_X,
      map_mul, Polynomial.aeval_C, map_inv₀, hH_eval j, inv_mul_cancel_left₀ hDL]

private lemma exists_coord_annihilating_poly
    {K : Type*} [Field K] {n d : ℕ} {V : Set (Fin n → K)} {κ : Fin d → Fin n}
    {A K₀ L : Type*} [CommRing A] [IsDomain A]
    [Field K₀] [Algebra (MvPolynomial (Fin d) K) K₀]
    [IsFractionRing (MvPolynomial (Fin d) K) K₀]
    [Field L] [Algebra A L] [IsFractionRing A L] [Algebra K₀ L]
    (π : MvPolynomial (Fin n) K →+* A)
    (hπ_ker : ∀ p : MvPolynomial (Fin n) K, π p = 0 → ∀ x ∈ V, MvPolynomial.eval x p = 0)
    (hmap_compat : ∀ r : MvPolynomial (Fin d) K,
      algebraMap K₀ L (algebraMap (MvPolynomial (Fin d) K) K₀ r) =
        algebraMap A L (π (MvPolynomial.rename κ r)))
    [Algebra.IsAlgebraic K₀ L] (j : Fin n) :
    ∃ Q_j : Polynomial (MvPolynomial (Fin d) K), Q_j ≠ 0 ∧
      ∀ x ∈ V, (Q_j.map (MvPolynomial.eval (fun i ↦ x (κ i)))).eval (x j) = 0 := by
  let R := MvPolynomial (Fin d) K
  let x_L : L := algebraMap A L (π (MvPolynomial.X j))
  let ν := minpoly K₀ x_L
  have hν_ne : ν ≠ 0 :=
    minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic (R := K₀) x_L).isIntegral
  obtain ⟨c_j, Q_j, hc_j_ne, hQ_j⟩ := exists_clear_denom_poly (R := R) (K₀ := K₀) ν
  have hQ_j_ne : Q_j ≠ 0 := by
    intro h0
    have h0' : Q_j.map (algebraMap R K₀) = 0 := by simp [h0]
    rw [hQ_j, mul_eq_zero, Polynomial.C_eq_zero] at h0'
    rcases h0' with hc0 | hν0
    · exact hc_j_ne ((IsFractionRing.injective R K₀) (hc0.trans (map_zero _).symm))
    · exact hν_ne hν0
  refine ⟨Q_j, hQ_j_ne, fun x hx ↦ ?_⟩
  let liftQ : MvPolynomial (Fin n) K :=
    Q_j.eval₂ (MvPolynomial.rename κ).toRingHom (MvPolynomial.X j)
  have hπ_liftQ : π liftQ = 0 := by
    apply IsFractionRing.injective A L
    rw [map_zero]
    have h1 : algebraMap A L (π liftQ) = (Q_j.map (algebraMap R K₀)).aeval x_L := by
      dsimp only [liftQ, x_L]
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
      congr 1
      exact RingHom.ext fun r ↦ (hmap_compat r).symm
    rw [h1, hQ_j, map_mul, minpoly.aeval K₀ x_L, mul_zero]
  have hev0 : MvPolynomial.eval x liftQ = 0 := hπ_ker liftQ hπ_liftQ x hx
  dsimp only [liftQ] at hev0
  rw [← hev0, Polynomial.eval_map, Polynomial.hom_eval₂, MvPolynomial.eval_X]
  congr 1
  exact RingHom.ext fun r ↦ by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.eval_rename]
    rfl

private lemma fiber_spec_of_elim_data
    {K : Type*} [Field K] {n d : ℕ} {V : Set (Fin n → K)} {κ : Fin d → Fin n}
    (hV_closed : @IsClosed (Fin n → K) (affineZariskiTopology K (Fin n)) V)
    {S_gen : Finset (MvPolynomial (Fin n) K)}
    (hS_gen : Ideal.span (S_gen : Set (MvPolynomial (Fin n) K)) = MvPolynomial.vanishingIdeal K V)
    {c D_den D_bez d_P : MvPolynomial (Fin d) K}
    {M A_bez B_bez : Polynomial (MvPolynomial (Fin d) K)}
    {H : Fin n → Polynomial (MvPolynomial (Fin d) K)}
    {P₀ : MvPolynomial (Fin n) K}
    {k_gen : S_gen → ℕ}
    {S_gen_poly Q_gen : S_gen → Polynomial (MvPolynomial (Fin d) K)}
    {d_gen : S_gen → MvPolynomial (Fin d) K}
    {k_P : ℕ} {S_P Q_P : Polynomial (MvPolynomial (Fin d) K)}
    {d'_arr : Fin d → MvPolynomial (Fin d) K}
    {Q'_arr : Fin d → Polynomial (MvPolynomial (Fin d) K)}
    (hM_deg : M.natDegree = affineProjDegree V κ)
    (hM_lead : M.coeff (affineProjDegree V κ) = c)
    (hAB_R : A_bez * M + B_bez * Polynomial.derivative M = Polynomial.C D_bez)
    (hS_gen_eval : ∀ (gs : S_gen) (z : Fin d → K), MvPolynomial.eval z D_den ≠ 0 → ∀ t : K,
      (MvPolynomial.eval z D_den) ^ k_gen gs *
        MvPolynomial.eval
          (fun j ↦ ((H j).map (MvPolynomial.eval z)).eval t / MvPolynomial.eval z D_den) gs.val =
        ((S_gen_poly gs).map (MvPolynomial.eval z)).eval t)
    (hMQ_gen : ∀ gs : S_gen, Polynomial.C (d_gen gs * c) * S_gen_poly gs = M * Q_gen gs)
    (hSP_eval : ∀ (z : Fin d → K), MvPolynomial.eval z D_den ≠ 0 → ∀ t : K,
      (MvPolynomial.eval z D_den) ^ k_P *
        MvPolynomial.eval
          (fun j ↦ ((H j).map (MvPolynomial.eval z)).eval t / MvPolynomial.eval z D_den) P₀ =
        (S_P.map (MvPolynomial.eval z)).eval t)
    (hMQ_P : Polynomial.C (d_P * c) * (S_P - Polynomial.C (D_den ^ k_P) * Polynomial.X) = M * Q_P)
    (hMQ' : ∀ i : Fin d,
      Polynomial.C (d'_arr i * c) * (H (κ i) - Polynomial.C (D_den * MvPolynomial.X i)) =
        M * Q'_arr i)
    (hM_in_I : M.eval₂ (MvPolynomial.rename κ).toRingHom P₀ ∈ MvPolynomial.vanishingIdeal K V)
    (hH_in_I : ∀ j : Fin n,
      MvPolynomial.rename κ D_den * MvPolynomial.X j -
        (H j).eval₂ (MvPolynomial.rename κ).toRingHom P₀ ∈ MvPolynomial.vanishingIdeal K V)
    {w : Fin d → K}
    (hwc : MvPolynomial.eval w c ≠ 0) (hwD_den : MvPolynomial.eval w D_den ≠ 0)
    (hwD_bez : MvPolynomial.eval w D_bez ≠ 0) (hwd_P : MvPolynomial.eval w d_P ≠ 0)
    (hwd' : ∀ i : Fin d, MvPolynomial.eval w (d'_arr i) ≠ 0)
    (hwd_gen : ∀ g : S_gen, MvPolynomial.eval w (d_gen g) ≠ 0) :
    MvPolynomial.eval w D_den ≠ 0 ∧
    MvPolynomial.eval w D_bez ≠ 0 ∧
    (M.map (MvPolynomial.eval w)).natDegree = affineProjDegree V κ ∧
    (A_bez.map (MvPolynomial.eval w)) * (M.map (MvPolynomial.eval w)) +
      (B_bez.map (MvPolynomial.eval w)) * (M.map (MvPolynomial.eval w)).derivative =
      Polynomial.C (MvPolynomial.eval w D_bez) ∧
    (∀ t : K, (M.map (MvPolynomial.eval w)).IsRoot t →
      ((M.map (MvPolynomial.eval w)).derivative.eval t ≠ 0)) ∧
    (∀ t : K, (M.map (MvPolynomial.eval w)).IsRoot t →
      let x : Fin n → K := fun j ↦
        ((H j).map (MvPolynomial.eval w)).eval t / MvPolynomial.eval w D_den
      x ∈ V ∧ (fun i ↦ x (κ i)) = w ∧ MvPolynomial.eval x P₀ = t) ∧
    (∀ x ∈ V, (fun i ↦ x (κ i)) = w →
      let t : K := MvPolynomial.eval x P₀
      (M.map (MvPolynomial.eval w)).IsRoot t ∧
      ∀ j : Fin n,
        x j = ((H j).map (MvPolynomial.eval w)).eval t / MvPolynomial.eval w D_den) := by
  let R := MvPolynomial (Fin d) K
  have hMw_deg : (M.map (MvPolynomial.eval w)).natDegree = affineProjDegree V κ := by
    refine le_antisymm (Polynomial.natDegree_map_le.trans hM_deg.le) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_map, hM_lead]
    exact hwc
  have hBez_w : (A_bez.map (MvPolynomial.eval w)) * (M.map (MvPolynomial.eval w)) +
      (B_bez.map (MvPolynomial.eval w)) * (M.map (MvPolynomial.eval w)).derivative =
      Polynomial.C (MvPolynomial.eval w D_bez) := by
    have h := congrArg (Polynomial.map (MvPolynomial.eval w)) hAB_R
    simpa [Polynomial.derivative_map] using h
  have hderiv_ne : ∀ t : K, (M.map (MvPolynomial.eval w)).IsRoot t →
      (M.map (MvPolynomial.eval w)).derivative.eval t ≠ 0 := by
    intro t ht hdt0
    have h0 := congrArg (fun p : Polynomial K ↦ p.eval t) hBez_w
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, ht.eq_zero,
      hdt0, mul_zero, add_zero] at h0
    exact hwD_bez h0.symm
  refine ⟨hwD_den, hwD_bez, hMw_deg, hBez_w, hderiv_ne, ?_, ?_⟩
  · intro t ht
    let x : Fin n → K := fun j ↦
      ((H j).map (MvPolynomial.eval w)).eval t / MvPolynomial.eval w D_den
    have hxκ : (fun i ↦ x (κ i)) = w := by
      ext i
      have h := congrArg (fun p : Polynomial R ↦ (p.map (MvPolynomial.eval w)).eval t) (hMQ' i)
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_C, ht.eq_zero, zero_mul, mul_eq_zero] at h
      have hsub0 : ((H (κ i)).map (MvPolynomial.eval w)).eval t -
          MvPolynomial.eval w D_den * w i = 0 := by
        rcases h with hdc0 | hok
        · exfalso; rw [map_mul] at hdc0; exact mul_ne_zero (hwd' i) hwc hdc0
        · simpa [sub_eq_zero] using hok
      have heq : ((H (κ i)).map (MvPolynomial.eval w)).eval t = MvPolynomial.eval w D_den * w i :=
        sub_eq_zero.1 hsub0
      change ((H (κ i)).map (MvPolynomial.eval w)).eval t / MvPolynomial.eval w D_den = w i
      rw [heq, mul_div_cancel_left₀ _ hwD_den]
    have hxV : x ∈ V := by
      have hzero_I : MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K V) = V := by
        rw [← MvPolynomial.zariskiClosure_apply]
        exact isClosed_affineZariski_iff_zariskiClosure.1 hV_closed
      rw [← hzero_I]
      intro p hp
      rw [← hS_gen] at hp
      have hp_mem : p ∈ Ideal.span (S_gen : Set (MvPolynomial (Fin n) K)) := hp
      refine Submodule.span_induction (p := fun q _ ↦ MvPolynomial.aeval x q = 0) ?_ ?_ ?_ ?_ hp_mem
      · intro g hg
        let gs : S_gen := ⟨g, hg⟩
        have h := congrArg (fun q : Polynomial R ↦ (q.map (MvPolynomial.eval w)).eval t)
          (hMQ_gen gs)
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
          ht.eq_zero, zero_mul, mul_eq_zero] at h
        have hS0 : ((S_gen_poly gs).map (MvPolynomial.eval w)).eval t = 0 := by
          rcases h with hdc0 | hok
          · exfalso; rw [map_mul] at hdc0; exact mul_ne_zero (hwd_gen gs) hwc hdc0
          · exact hok
        have heval_g := hS_gen_eval gs w hwD_den t
        rw [hS0, mul_eq_zero] at heval_g
        rcases heval_g with hpow0 | hg0
        · exact (pow_ne_zero _ hwD_den hpow0).elim
        · simpa [MvPolynomial.aeval_def, x] using hg0
      · exact map_zero _
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro a b _ hb; rw [smul_eq_mul, map_mul, hb, mul_zero]
    have hxP₀ : MvPolynomial.eval x P₀ = t := by
      have h := congrArg (fun q : Polynomial R ↦ (q.map (MvPolynomial.eval w)).eval t) hMQ_P
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        ht.eq_zero, zero_mul, mul_eq_zero] at h
      have hsub0 : (S_P.map (MvPolynomial.eval w)).eval t -
          (MvPolynomial.eval w D_den) ^ k_P * t = 0 := by
        rcases h with hdc0 | hok
        · exfalso; rw [map_mul] at hdc0; exact mul_ne_zero hwd_P hwc hdc0
        · simpa using hok
      have heval_P := hSP_eval w hwD_den t
      rw [← heval_P, sub_eq_zero] at hsub0
      exact mul_left_cancel₀ (pow_ne_zero k_P hwD_den) hsub0
    exact ⟨hxV, hxκ, hxP₀⟩
  · intro x hxV hxκ
    let t : K := MvPolynomial.eval x P₀
    have ht_root : (M.map (MvPolynomial.eval w)).IsRoot t := by
      have hev0 : MvPolynomial.eval x (M.eval₂ (MvPolynomial.rename κ).toRingHom P₀) = 0 := by
        simpa [MvPolynomial.aeval_def] using hM_in_I x hxV
      rw [Polynomial.IsRoot, Polynomial.eval_map, ← hev0, Polynomial.hom_eval₂]
      congr 1
      have hcomp : x ∘ κ = w := hxκ
      exact RingHom.ext fun r ↦ by simp [MvPolynomial.eval_rename, hcomp]
    refine ⟨ht_root, fun j ↦ ?_⟩
    have hev0 : MvPolynomial.eval x (MvPolynomial.rename κ D_den * MvPolynomial.X j -
        (H j).eval₂ (MvPolynomial.rename κ).toRingHom P₀) = 0 := by
      simpa [MvPolynomial.aeval_def] using hH_in_I j x hxV
    have heval_H : MvPolynomial.eval x ((H j).eval₂ (MvPolynomial.rename κ).toRingHom P₀) =
        ((H j).map (MvPolynomial.eval w)).eval t := by
      rw [Polynomial.eval_map, Polynomial.hom_eval₂]
      congr 1
      have hcomp : x ∘ κ = w := hxκ
      exact RingHom.ext fun r ↦ by simp [MvPolynomial.eval_rename, hcomp]
    have hmul_eq : MvPolynomial.eval w D_den * x j =
        ((H j).map (MvPolynomial.eval w)).eval t := by
      have hcomp : x ∘ κ = w := hxκ
      simp only [map_sub, map_mul, MvPolynomial.eval_rename, hcomp, MvPolynomial.eval_X,
        heval_H, sub_eq_zero] at hev0
      exact hev0
    exact (eq_div_iff hwD_den).2 (by rw [mul_comm]; exact hmul_eq)

/-- **Separable primitive-element fiber parametrization** for a dominant `d`-coordinate projection
`κ : Fin d → Fin n` on a `d`-dimensional Zariski-closed irreducible variety `V ⊆ Fin n → K` over
an algebraically closed field `K` of characteristic `0`. Outside the nonzero polynomial locus
`D_all w = 0`, every fiber above `w` is put in bijection with the simple roots of `M.map (eval w)`
of degree `affineProjDegree V κ` via `H j / D_den` and inverse `P₀`, and each coordinate
satisfies a nonzero polynomial `Q_alg j` over `K[Fin d]`. -/
theorem exists_separable_fiber_parametrization
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n d : ℕ}
    {V : Set (Fin n → K)} {κ : Fin d → Fin n}
    (hV_closed : @IsClosed (Fin n → K) (affineZariskiTopology K (Fin n)) V)
    (hV_irr : @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) V)
    (hV_dim : @topologicalKrullDim {x // x ∈ V}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (Fin n))) =
      (d : WithBot ℕ∞))
    (hdom : MvPolynomial.zariskiClosure K ((fun x i ↦ x (κ i)) '' V) = Set.univ) :
    ∃ (D_all D_den : MvPolynomial (Fin d) K) (M : Polynomial (MvPolynomial (Fin d) K))
      (A_bez B_bez : Polynomial (MvPolynomial (Fin d) K)) (D_bez : MvPolynomial (Fin d) K)
      (H : Fin n → Polynomial (MvPolynomial (Fin d) K)) (P₀ : MvPolynomial (Fin n) K)
      (Q_alg : Fin n → Polynomial (MvPolynomial (Fin d) K)),
      D_all ≠ 0 ∧ D_den ≠ 0 ∧ D_bez ≠ 0 ∧
      M.natDegree = affineProjDegree V κ ∧
      (∀ w : Fin d → K, MvPolynomial.eval w D_all ≠ 0 →
        MvPolynomial.eval w D_den ≠ 0 ∧
        MvPolynomial.eval w D_bez ≠ 0 ∧
        (M.map (MvPolynomial.eval w)).natDegree = affineProjDegree V κ ∧
        (A_bez.map (MvPolynomial.eval w)) * (M.map (MvPolynomial.eval w)) +
          (B_bez.map (MvPolynomial.eval w)) * (M.map (MvPolynomial.eval w)).derivative =
          Polynomial.C (MvPolynomial.eval w D_bez) ∧
        (∀ t : K, (M.map (MvPolynomial.eval w)).IsRoot t →
          ((M.map (MvPolynomial.eval w)).derivative.eval t ≠ 0)) ∧
        (∀ t : K, (M.map (MvPolynomial.eval w)).IsRoot t →
          let x : Fin n → K := fun j ↦
            ((H j).map (MvPolynomial.eval w)).eval t / MvPolynomial.eval w D_den
          x ∈ V ∧ (fun i ↦ x (κ i)) = w ∧ MvPolynomial.eval x P₀ = t) ∧
        (∀ x ∈ V, (fun i ↦ x (κ i)) = w →
          let t : K := MvPolynomial.eval x P₀
          (M.map (MvPolynomial.eval w)).IsRoot t ∧
          ∀ j : Fin n,
            x j = ((H j).map (MvPolynomial.eval w)).eval t / MvPolynomial.eval w D_den)) ∧
      (∀ j : Fin n, Q_alg j ≠ 0 ∧ ∀ x ∈ V,
        ((Q_alg j).map (MvPolynomial.eval (fun i ↦ x (κ i)))).eval (x j) = 0) := by
  classical
  let R := MvPolynomial (Fin d) K
  let I : Ideal (MvPolynomial (Fin n) K) := MvPolynomial.vanishingIdeal K V
  let A := MvPolynomial (Fin n) K ⧸ I
  let K₀ := FractionRing R
  have hI_prime : I.IsPrime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hV_irr
  let _ : IsDomain A := (Ideal.Quotient.isDomain_iff_prime I).2 hI_prime
  let L := FractionRing A
  have hinj : Function.Injective (affineProjPullback V κ) :=
    affineProjPullback_injective_iff.2 hdom
  let _ : Algebra R A := (affineProjPullback V κ).toRingHom.toAlgebra
  let mapKL : K₀ →+* L := IsFractionRing.map (K := K₀) (L := L)
    (j := (affineProjPullback V κ).toRingHom) hinj
  let _ : Algebra K₀ L := mapKL.toAlgebra
  have hmap_compat (r : R) :
      algebraMap K₀ L (algebraMap R K₀ r) = algebraMap A L (algebraMap R A r) := by
    change mapKL (algebraMap R K₀ r) = algebraMap A L (algebraMap R A r)
    exact IsLocalization.map_eq _ r
  have htower_KL (c : K) : mapKL (algebraMap K K₀ c) = algebraMap K L c := by
    have hc1 : algebraMap K K₀ c = algebraMap R K₀ (MvPolynomial.C c) :=
      IsScalarTower.algebraMap_apply K R K₀ c
    have hc2 : algebraMap K L c = algebraMap A L (Ideal.Quotient.mk I (MvPolynomial.C c)) :=
      IsScalarTower.algebraMap_apply K A L c
    rw [hc1, hc2]
    refine (IsLocalization.map_eq _ (MvPolynomial.C c)).trans ?_
    congr 1
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, affineProjPullback_def, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.rename_C]
  let _ : IsScalarTower K K₀ L := IsScalarTower.of_algebraMap_eq (fun c ↦ (htower_KL c).symm)
  let _ : IsScalarTower K R K₀ := inferInstance
  have _ : CharZero K₀ := by
    constructor
    intro a b hab
    have hinj_KK₀ : Function.Injective (algebraMap K K₀) :=
      (IsFractionRing.injective R K₀).comp (MvPolynomial.C_injective (Fin d) K)
    exact Nat.cast_injective (hinj_KK₀ (by simpa [map_natCast] using hab))
  have _ : FiniteDimensional K₀ L :=
    finiteDimensional_fractionRing_of_dominant hV_closed hV_irr hV_dim hinj
  have hm_eq : affineProjDegree V κ = Module.finrank K₀ L :=
    affineProjDegree_eq_finrank_fractionRing hV_irr hinj
  have _ : Algebra.IsSeparable K₀ L := inferInstance
  have _ : Algebra.IsAlgebraic K₀ L := Algebra.IsAlgebraic.of_finite K₀ L
  obtain ⟨t₀, c, M, A_bez, B_bez, D_bez, hy₀_top, hc_ne, hD_bez_ne, hM, hM_deg', hM_lead', hAB_R,
    hM_in_A⟩ := exists_primitive_integral_minpoly_bezout (R := R) (A := A) (K₀ := K₀) (L := L)
      hmap_compat
  have hM_deg : M.natDegree = affineProjDegree V κ := hM_deg'.trans hm_eq.symm
  have hM_lead : M.coeff (affineProjDegree V κ) = c := by rwa [hm_eq]
  obtain ⟨D_den, H, hD_den_ne, hH_eval, hH_in_A⟩ :=
    exists_rational_reconstruction (R := R) (A := A) (K₀ := K₀) (L := L) hmap_compat hy₀_top
      (fun j ↦ Ideal.Quotient.mk I (MvPolynomial.X j))
  obtain ⟨P₀, hP₀⟩ := Ideal.Quotient.mk_surjective t₀
  let y₀ : L := algebraMap A L t₀
  let Φ : MvPolynomial (Fin n) K →ₐ[K] Polynomial K₀ :=
    MvPolynomial.aeval fun j ↦ Polynomial.C (algebraMap R K₀ D_den)⁻¹ *
      (H j).map (algebraMap R K₀)
  have hΦ_aeval (p : MvPolynomial (Fin n) K) :
      (Φ p).aeval y₀ = algebraMap A L (Ideal.Quotient.mk I p) :=
    aeval_homogenized_phi (Ideal.Quotient.mkₐ K I) hD_den_ne H hH_eval p
  obtain ⟨S_gen, hS_gen⟩ := IsNoetherian.noetherian I
  have hgen_elim (g : MvPolynomial (Fin n) K) (hg : g ∈ S_gen) :
      ∃ (k_g : ℕ) (S_g Q_g : Polynomial R) (d_g : R), d_g ≠ 0 ∧
        (∀ z : Fin d → K, MvPolynomial.eval z D_den ≠ 0 → ∀ t : K,
          (MvPolynomial.eval z D_den) ^ k_g *
            MvPolynomial.eval
              (fun j ↦ ((H j).map (MvPolynomial.eval z)).eval t / MvPolynomial.eval z D_den) g =
            (S_g.map (MvPolynomial.eval z)).eval t) ∧
        Polynomial.C (d_g * c) * S_g = M * Q_g := by
    have hgI : g ∈ I := by rw [← hS_gen]; exact Ideal.subset_span hg
    obtain ⟨k_g, S_g, hSg_alg, hSg_eval⟩ := exists_homogenized_subst
      hD_den_ne H Φ (fun j ↦ MvPolynomial.aeval_X _ j) g
    have hSg_aeval : (S_g.map (algebraMap R K₀)).aeval y₀ = 0 := by
      rw [← hSg_alg, map_mul, hΦ_aeval, (Ideal.Quotient.eq_zero_iff_mem).2 hgI, map_zero, mul_zero]
    obtain ⟨d_g, Q_g, hd_g_ne, hMQ_g⟩ := exists_mul_eq_M_mul_of_aeval_eq_zero hM hSg_aeval
    exact ⟨k_g, S_g, Q_g, d_g, hd_g_ne, hSg_eval, hMQ_g⟩
  choose k_gen S_gen_poly Q_gen d_gen hd_gen_ne hS_gen_eval hMQ_gen using
    fun g : S_gen ↦ hgen_elim g.val g.property
  obtain ⟨k_P, S_P, hSP_alg, hSP_eval⟩ := exists_homogenized_subst
    hD_den_ne H Φ (fun j ↦ MvPolynomial.aeval_X _ j) P₀
  have hSP_aeval : ((S_P - Polynomial.C (D_den ^ k_P) * Polynomial.X).map (algebraMap R K₀)).aeval
      y₀ = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ← hSP_alg,
      ← mul_sub, map_mul, map_sub, hΦ_aeval, hP₀, Polynomial.aeval_X, sub_self, mul_zero]
  obtain ⟨d_P, Q_P, hd_P_ne, hMQ_P⟩ := exists_mul_eq_M_mul_of_aeval_eq_zero hM hSP_aeval
  have hκ_elim (i : Fin d) : ∃ (d'_i : R) (Q'_i : Polynomial R), d'_i ≠ 0 ∧
      Polynomial.C (d'_i * c) * (H (κ i) - Polynomial.C (D_den * MvPolynomial.X i)) =
        M * Q'_i := by
    have hT_aeval : ((H (κ i) - Polynomial.C (D_den * MvPolynomial.X i)).map
        (algebraMap R K₀)).aeval y₀ = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_C, map_sub, Polynomial.aeval_C, hH_eval (κ i)]
      have hxκ : algebraMap A L (Ideal.Quotient.mk I (MvPolynomial.X (κ i))) =
          algebraMap K₀ L (algebraMap R K₀ (MvPolynomial.X i)) := by
        rw [hmap_compat]
        change algebraMap A L (Ideal.Quotient.mk I (MvPolynomial.X (κ i))) =
          algebraMap A L (affineProjPullback V κ (MvPolynomial.X i))
        rw [affineProjPullback_X]
      rw [hxκ, map_mul, map_mul, sub_self]
    exact exists_mul_eq_M_mul_of_aeval_eq_zero hM hT_aeval
  choose d'_arr Q'_arr hd'_ne hMQ' using hκ_elim
  have hM_in_I : M.eval₂ (MvPolynomial.rename κ).toRingHom P₀ ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂, hP₀]
    convert hM_in_A using 2
    exact RingHom.ext fun r ↦ by
      change Ideal.Quotient.mk I (MvPolynomial.rename κ r) = (affineProjPullback V κ) r
      rw [affineProjPullback_def]; rfl
  have hH_in_I (j : Fin n) :
      MvPolynomial.rename κ D_den * MvPolynomial.X j -
        (H j).eval₂ (MvPolynomial.rename κ).toRingHom P₀ ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, sub_eq_zero]
    have h1 : Ideal.Quotient.mk I (MvPolynomial.rename κ D_den) = algebraMap R A D_den := by
      change Ideal.Quotient.mk I (MvPolynomial.rename κ D_den) = (affineProjPullback V κ) D_den
      rw [affineProjPullback_def]; rfl
    have h2 : Ideal.Quotient.mk I ((H j).eval₂ (MvPolynomial.rename κ).toRingHom P₀) =
        (H j).eval₂ (algebraMap R A) t₀ := by
      rw [Polynomial.hom_eval₂, hP₀]
      congr 1
      exact RingHom.ext fun r ↦ by
        change Ideal.Quotient.mk I (MvPolynomial.rename κ r) = (affineProjPullback V κ) r
        rw [affineProjPullback_def]; rfl
    rw [h1, h2]
    exact hH_in_A j
  have halg_coord (j : Fin n) : ∃ Q_j : Polynomial R, Q_j ≠ 0 ∧
      ∀ x ∈ V, (Q_j.map (MvPolynomial.eval (fun i ↦ x (κ i)))).eval (x j) = 0 :=
    exists_coord_annihilating_poly (A := A) (K₀ := K₀) (L := L) (Ideal.Quotient.mk I)
      (fun p hp x hx ↦ by
        have hpI : p ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 hp
        simpa [MvPolynomial.aeval_def] using hpI x hx)
      (fun r ↦ by
        rw [hmap_compat r]
        congr 1
        change (affineProjPullback V κ) r = Ideal.Quotient.mk I (MvPolynomial.rename κ r)
        rw [affineProjPullback_def]; rfl)
      j
  choose Q_alg hQ_alg_ne hQ_alg_van using halg_coord
  let D_all : R :=
    c * D_den * D_bez * d_P * (∏ i : Fin d, d'_arr i) * (∏ g : S_gen, d_gen g)
  have hD_all_ne : D_all ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne hD_den_ne)
      hD_bez_ne) hd_P_ne) ?_) ?_
    · exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hd'_ne i
    · exact Finset.prod_ne_zero_iff.2 fun g _ ↦ hd_gen_ne g
  refine ⟨D_all, D_den, M, A_bez, B_bez, D_bez, H, P₀, Q_alg,
    hD_all_ne, hD_den_ne, hD_bez_ne, hM_deg, ?_, fun j ↦ ⟨hQ_alg_ne j, hQ_alg_van j⟩⟩
  intro w hw
  have hw_eval : MvPolynomial.eval w D_all ≠ 0 := hw
  dsimp only [D_all] at hw_eval
  simp only [map_mul, mul_ne_zero_iff, map_prod] at hw_eval
  obtain ⟨⟨⟨⟨⟨hwc, hwD_den⟩, hwD_bez⟩, hwd_P⟩, hwd'_prod⟩, hwd_gen_prod⟩ := hw_eval
  exact fiber_spec_of_elim_data hV_closed hS_gen hM_deg hM_lead hAB_R hS_gen_eval hMQ_gen
    hSP_eval hMQ_P hMQ' hM_in_I hH_in_I hwc hwD_den hwD_bez hwd_P
    (fun i ↦ Finset.prod_ne_zero_iff.1 hwd'_prod i (Finset.mem_univ i))
    (fun g ↦ Finset.prod_ne_zero_iff.1 hwd_gen_prod g (Finset.mem_univ g))

/-- For a `d`-dimensional Zariski-closed irreducible variety `V ⊆ Fin n → K` over an algebraically
closed field `K` of characteristic `0` and a dominant `d`-coordinate projection `κ : Fin d → Fin n`,
there exists a proper Zariski-closed subset `W ⊆ Fin d → K` (`topologicalKrullDim W < d`) such
that every fiber `{x ∈ V | (fun i ↦ x (κ i)) = w}` over `w ∈ Wᶜ` is finite and has exact
cardinality `affineProjDegree V κ`. -/
theorem exists_zariskiClosed_card_fiber_eq_affineProjDegree
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n d : ℕ}
    {V : Set (Fin n → K)} {κ : Fin d → Fin n}
    (hV_closed : @IsClosed (Fin n → K) (affineZariskiTopology K (Fin n)) V)
    (hV_irr : @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) V)
    (hV_dim : @topologicalKrullDim {x // x ∈ V}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (Fin n))) =
      (d : WithBot ℕ∞))
    (hdom : MvPolynomial.zariskiClosure K ((fun x i ↦ x (κ i)) '' V) = Set.univ) :
    ∃ W : Set (Fin d → K),
      @IsClosed (Fin d → K) (affineZariskiTopology K (Fin d)) W ∧
      @topologicalKrullDim {z // z ∈ W}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (Fin d))) <
        (d : WithBot ℕ∞) ∧
      ∀ w ∈ Wᶜ,
        {x ∈ V | (fun i ↦ x (κ i)) = w}.Finite ∧
        Nat.card {x ∈ V | (fun i ↦ x (κ i)) = w} = affineProjDegree V κ := by
  classical
  obtain ⟨D_all, D_den, M, A_bez, B_bez, D_bez, H, P₀, _, hD_all_ne, _, _, _, hw_spec, _⟩ :=
    exists_separable_fiber_parametrization hV_closed hV_irr hV_dim hdom
  refine ⟨MvPolynomial.zeroLocus K (Ideal.span {D_all}),
    isClosed_affineZariski_zeroLocus _,
    topologicalKrullDim_zeroLocus_singleton_lt hD_all_ne, ?_⟩
  intro w hw
  have hwD : MvPolynomial.eval w D_all ≠ 0 := fun h0 ↦ hw fun p hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
    simp [MvPolynomial.aeval_def, h0]
  obtain ⟨_, hwD_bez, hMw_deg, hBez_w, _, hfwd, hbwd⟩ := hw_spec w hwD
  let Mz := M.map (MvPolynomial.eval w)
  have hMz_sep : Mz.Separable := by
    rw [Polynomial.separable_def]
    refine ⟨Polynomial.C (MvPolynomial.eval w D_bez)⁻¹ * A_bez.map (MvPolynomial.eval w),
      Polynomial.C (MvPolynomial.eval w D_bez)⁻¹ * B_bez.map (MvPolynomial.eval w), ?_⟩
    calc (Polynomial.C (MvPolynomial.eval w D_bez)⁻¹ * A_bez.map (MvPolynomial.eval w)) * Mz +
          (Polynomial.C (MvPolynomial.eval w D_bez)⁻¹ * B_bez.map (MvPolynomial.eval w)) *
            Mz.derivative
        = Polynomial.C (MvPolynomial.eval w D_bez)⁻¹ *
            (A_bez.map (MvPolynomial.eval w) * Mz +
              B_bez.map (MvPolynomial.eval w) * Mz.derivative) := by ring
      _ = Polynomial.C (MvPolynomial.eval w D_bez)⁻¹ *
            Polynomial.C (MvPolynomial.eval w D_bez) := by rw [hBez_w]
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hwD_bez, map_one]
  let φ : {t : K // Mz.IsRoot t} ≃ {x : Fin n → K // x ∈ V ∧ (fun i ↦ x (κ i)) = w} :=
    { toFun := fun t ↦
        ⟨fun j ↦ ((H j).map (MvPolynomial.eval w)).eval t.val / MvPolynomial.eval w D_den,
          (hfwd t.val t.property).1, (hfwd t.val t.property).2.1⟩
      invFun := fun x ↦ ⟨MvPolynomial.eval x.val P₀, (hbwd x.val x.property.1 x.property.2).1⟩
      left_inv := fun t ↦ Subtype.ext (hfwd t.val t.property).2.2
      right_inv := fun x ↦ Subtype.ext (funext fun j ↦
          ((hbwd x.val x.property.1 x.property.2).2 j).symm) }
  have hroot_fin : ({t : K | Mz.IsRoot t}).Finite :=
    Polynomial.finite_setOfPred_isRoot hMz_sep.ne_zero
  have _ : Finite {t : K // Mz.IsRoot t} := hroot_fin.to_subtype
  have hroot_card : Nat.card {t : K // Mz.IsRoot t} = affineProjDegree V κ := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun z ↦
      (Multiset.mem_toFinset.trans (Polynomial.mem_roots hMz_sep.ne_zero)).symm),
      Nat.card_eq_fintype_card, Fintype.card_coe,
      Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hMz_sep),
      IsAlgClosed.card_roots_eq_natDegree, hMw_deg]
  have hfib_fin : Finite {x : Fin n → K // x ∈ V ∧ (fun i ↦ x (κ i)) = w} :=
    Finite.of_equiv _ φ
  exact ⟨Set.finite_coe_iff.1 hfib_fin, (Nat.card_congr φ.symm).trans hroot_card⟩

end GenericFiber

end AlgebraicGeometry
