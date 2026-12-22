module

public import PaperLib.RingTheory.EtaleOrder.CosetDirichlet
public import PaperLib.RingTheory.EtaleOrder.LatticeHomothety
public import PaperLib.RingTheory.EtaleOrder.TateFourier
public import Mathlib.Algebra.Polynomial.Laurent

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Algebra.Group.AddChar.Equiv
import TauCeti.Algebra.Group.AddChar.Nat
import TauCeti.Algebra.Group.AddChar.Order
import TauCeti.Algebra.Group.AddChar.Pairing
import TauCeti.Algebra.Group.AddChar.Prod
import TauCeti.Algebra.Group.AddChar.Quotient
import TauCeti.Algebra.Group.AddChar.Reduction
import TauCeti.Algebra.Group.AddChar.Star
import TauCeti.Algebra.Group.AddChar.Valuation

/-!
# Homothety Fiber Zeta Functions and Local Fourier Functional Equations

For a nonarchimedean local field $K$ with valuation ring $\mathcal{O}_K$ and residue cardinality
$q = |\kappa_K|$, a finite family $(L_i)_{i \in \iota}$ of local field extensions of $K$ with
compatible valuations, an $\mathcal{O}_K$-order $\Lambda \le \mathcal{O}_L$, and a nondegenerate
$K$-linear functional $\ell \colon \prod_i L_i \to K$ under which $\mathcal{O}_L$ and each
$\mathcal{O}_{L_i}$ are self-dual with $e(\Lambda^{\vee_\ell}, \mathcal{O}_L) = n \in \mathbb{N}$,
this module evaluates each homothety fiber zeta function $Z_{\mathcal{C}}(s)$ as a rational Laurent
polynomial in $\mathbb{Q}[T; T^{-1}]$ evaluated at $q^{-s}$ divided by
$\prod_i (1 - q^{-f_i s})$, proves the local finite Tate Fourier functional equation pairing
$\mathcal{C}$ with $\mathcal{C}^\vee$, and sums over the finite set $\mathcal{H}(\Lambda)$ to
obtain the global Laurent functional equation for $\zeta_{\Lambda, \Lambda^{\vee_\ell}}(s)$ under
standard Lean axioms.

## Main declarations

- `LaurentPolynomial.shiftScale`, `LaurentPolynomial.shiftScale_def`,
  `LaurentPolynomial.eval₂_shiftScale`, `LaurentPolynomial.eq_of_eval₂_pow_inv`: polynomial
  shifting/scaling, complex evaluation, and uniqueness of rational Laurent polynomials in
  $\mathbb{Q}[T; T^{-1}]$.
- `EtaleOrder.homothetyFiberZeta`: partial Dirichlet series over finite-index $\Lambda$-submodules
  of $\Lambda^{\vee_\ell}$ in a fixed homothety class $\mathcal{C}$.
- `EtaleOrder.exists_homothetyFiber_laurent_and_dual_eq`: absolute convergence, Laurent polynomial
  evaluation, and local Fourier functional equation linking $\mathcal{C}$ and $\mathcal{C}^\vee$.
- `EtaleOrder.exists_submoduleZeta_laurent_and_functional_eq`: global absolute convergence,
  Laurent polynomial rationality, and functional equation for
  $\zeta_{\Lambda, \Lambda^{\vee_\ell}}(s)$.

## Source correspondence

- `sec:hz-homothety-zeta`: module overview of homothety fiber zeta functions and local Fourier
  duality.
- `def:hz-laurent-and-fiber-zeta`: `LaurentPolynomial.shiftScale`,
  `LaurentPolynomial.shiftScale_def`, `EtaleOrder.homothetyFiberZeta`,
  `EtaleOrder.homothetyFiberZeta_def`.
- `lem:hz-laurent-uniqueness`: `LaurentPolynomial.eval₂_shiftScale`,
  `LaurentPolynomial.eq_of_eval₂_pow_inv`.
- `thm:hz-fiber-and-global-laurent`: `EtaleOrder.exists_homothetyFiber_laurent_and_dual_eq`,
  `EtaleOrder.exists_submoduleZeta_laurent_and_functional_eq`.

## References

* Malors Espinosa, *Zeta Functions of Certain Quadratic Orders*, arXiv:2402.08007 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open ValuativeRel IsLocalRing Polynomial
open scoped BigOperators Pointwise LaurentPolynomial

/-! ### 1. Shifted rational Laurent polynomials and uniqueness -/

namespace LaurentPolynomial

section RationalLaurent

/-- Shifted and scaled Laurent polynomial representing $(T^k / d)\, g(T)$ in
$\mathbb{Q}[T; T^{-1}]$ for $k \in \mathbb{Z}$, $d \in \mathbb{N}$, and $g \in \mathbb{Z}[X]$. -/
noncomputable def shiftScale (k : ℤ) (d : ℕ) (g : ℤ[X]) : ℚ[T;T⁻¹] :=
  ∑ m ∈ g.support, C ((g.coeff m : ℚ) / (d : ℚ)) * T (k + (m : ℤ))

/-- Explicit finite-sum formula for `LaurentPolynomial.shiftScale`. -/
theorem shiftScale_def (k : ℤ) (d : ℕ) (g : ℤ[X]) :
    shiftScale k d g =
      ∑ m ∈ g.support, C ((g.coeff m : ℚ) / (d : ℚ)) * T (k + (m : ℤ)) :=
  rfl

/-- Complex evaluation of `LaurentPolynomial.shiftScale` at $x \in \mathbb{C}^\times$ equals
$(x^k / d)\, g(x)$. -/
theorem eval₂_shiftScale (x : ℂˣ) (k : ℤ) (d : ℕ) (g : ℤ[X]) :
    eval₂ (algebraMap ℚ ℂ) x (shiftScale k d g) =
      (x : ℂ) ^ k / (d : ℂ) * Polynomial.aeval (x : ℂ) g := by
  rw [shiftScale_def, map_sum, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
    Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [eval₂_C_mul_T, Units.val_zpow_eq_zpow_val, eq_intCast, eq_ratCast, zpow_add₀ x.ne_zero,
    zpow_natCast]
  push_cast
  ring

/-- **Uniqueness of rational Laurent polynomials from evaluations at $q^{-m}$ ($m \ge 1$):** if
$q > 1$ and two Laurent polynomials in $\mathbb{Q}[T; T^{-1}]$ agree at $q^{-m}$ for all
$m \ge 1$, then they are equal. -/
theorem eq_of_eval₂_pow_inv {q : ℕ} (hq : 1 < q) {P Q : ℚ[T;T⁻¹]}
    (h : ∀ m : ℕ, 1 ≤ m → ∀ u : ℂˣ, (u : ℂ) = (q : ℂ) ^ (-(m : ℂ)) →
      eval₂ (algebraMap ℚ ℂ) u P = eval₂ (algebraMap ℚ ℂ) u Q) :
    P = Q := by
  classical
  have hsub : ∀ m : ℕ, 1 ≤ m → ∀ u : ℂˣ, (u : ℂ) = (q : ℂ) ^ (-(m : ℂ)) →
      eval₂ (algebraMap ℚ ℂ) u (P - Q) = 0 := fun m hm u hu ↦ by
    rw [map_sub, h m hm u hu, sub_self]
  by_contra hne
  set D : ℚ[T;T⁻¹] := P - Q
  have hD_ne : D.coeff ≠ 0 := fun hc ↦ hne (sub_eq_zero.mp (LaurentPolynomial.ext fun a ↦ by
    change D.coeff a = 0; rw [hc]; rfl))
  have hsupp : D.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hD_ne
  set m₀ := D.coeff.support.min' hsupp
  let R : ℂ[X] :=
    ∑ n ∈ D.coeff.support, Polynomial.C ((D.coeff n : ℚ) : ℂ) * Polynomial.X ^ (n - m₀).toNat
  have hR_coeff0 : R.coeff 0 = ((D.coeff m₀ : ℚ) : ℂ) := by
    change (Polynomial.lcoeff ℂ 0) R = ((D.coeff m₀ : ℚ) : ℂ)
    rw [map_sum, Finset.sum_eq_single m₀]
    · simp
    · intro n hn _
      have hle : m₀ ≤ n := Finset.min'_le _ _ hn
      have hpos : 0 < (n - m₀).toNat := by omega
      change (Polynomial.C ((D.coeff n : ℚ) : ℂ) * Polynomial.X ^ (n - m₀).toNat).coeff 0 = 0
      rw [Polynomial.coeff_C_mul_X_pow]; simp [hpos.ne]
    · intro hnot; exact absurd (Finset.min'_mem _ hsupp) hnot
  have hR0 : R ≠ 0 := fun h0 ↦
    (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsupp))
      (Rat.cast_eq_zero.mp (by rw [← hR_coeff0, h0, Polynomial.coeff_zero]))
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hqC0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let seq : ℕ → ℂˣ := fun m ↦
    Units.mk0 ((q : ℂ) ^ (-((m + 1 : ℕ) : ℂ))) (Complex.cpow_ne_zero_iff.mpr (Or.inl hqC0))
  have hseq_root : ∀ m : ℕ, R.eval (seq m : ℂ) = 0 := fun m ↦ by
    have hcalc : R.eval (seq m : ℂ) =
        (seq m : ℂ) ^ (-m₀) * eval₂ (algebraMap ℚ ℂ) (seq m) D := by
      change Polynomial.evalRingHom (seq m : ℂ) R = _
      rw [map_sum, eval₂_eq_smeval, smeval_eq_sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      change Polynomial.eval (seq m : ℂ)
          (Polynomial.C ((D.coeff n : ℚ) : ℂ) * Polynomial.X ^ (n - m₀).toNat) = _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.min'_le _ _ hn)),
        sub_eq_neg_add, zpow_add₀ (seq m).ne_zero, Units.val_zpow_eq_zpow_val, Rat.smul_def]
      ring
    rw [hcalc, hsub (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) (seq m) rfl, mul_zero]
  have hseq_inj : Function.Injective seq := fun m₁ m₂ heq ↦ by
    have hnorm := congrArg (fun u : ℂˣ ↦ ‖(u : ℂ)‖) heq
    have hnorm_val (m : ℕ) : ‖(seq m : ℂ)‖ = ((q : ℝ) ^ (m + 1))⁻¹ := by
      change ‖(q : ℂ) ^ (-((m + 1 : ℕ) : ℂ))‖ = _
      rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos,
        show (-((m + 1 : ℕ) : ℂ)).re = -((m + 1 : ℕ) : ℝ) by simp,
        Real.rpow_neg hq_pos.le, Real.rpow_natCast]
    rw [hnorm_val m₁, hnorm_val m₂, inv_inj] at hnorm
    have := (pow_right_strictMono₀ (show (1 : ℝ) < q by exact_mod_cast hq)).injective hnorm
    omega
  let toRoot : ℕ → {z : ℂ // z ∈ R.roots.toFinset} := fun m ↦
    ⟨(seq m : ℂ), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR0).mpr (hseq_root m))⟩
  have _ : Finite ℕ :=
    Finite.of_injective toRoot fun _ _ h ↦ hseq_inj (Units.ext (congrArg Subtype.val h))
  exact not_finite ℕ

end RationalLaurent

end LaurentPolynomial

namespace EtaleOrder

open IsNonarchimedeanLocalField

/-! ### 2. Complex product `tsum` helpers -/

section ProductTsum

private lemma summable_and_tsum_prod_complex {α β : Type*} {f : α → ℂ} {g : β → ℂ}
    (hf : Summable f) (hg : Summable g) :
    Summable (fun p : α × β ↦ f p.1 * g p.2) ∧
      (∑' p : α × β, f p.1 * g p.2) = (∑' a, f a) * (∑' b, g b) := by
  have hsum : Summable (fun p : α × β ↦ f p.1 * g p.2) :=
    ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun a ↦ by simpa [norm_mul] using hg.norm.mul_left ‖f a‖, by
        simpa [norm_mul, tsum_mul_left] using hf.norm.mul_right (∑' b, ‖g b‖)⟩).of_norm
  exact ⟨hsum, by
    simpa [tsum_mul_left, tsum_mul_right] using hsum.tsum_prod' fun a ↦ hg.mul_left (f a)⟩

private lemma summable_and_tsum_fin_pi_complex : ∀ (n : ℕ) {α : Fin n → Type*}
    (f : ∀ i, α i → ℂ), (∀ i, Summable (f i)) →
    Summable (fun x : ∀ i, α i ↦ ∏ i, f i (x i)) ∧
      (∑' x : ∀ i, α i, ∏ i, f i (x i)) = ∏ i, ∑' a : α i, f i a
  | 0, α, _, _ =>
    let _ : Unique (∀ i : Fin 0, α i) := Pi.uniqueOfIsEmpty _
    ⟨Summable.of_finite, by simp⟩
  | n + 1, α, f, hf => by
    have ih := summable_and_tsum_fin_pi_complex n (fun i : Fin n ↦ f i.succ) fun i ↦ hf i.succ
    have hprod := summable_and_tsum_prod_complex (hf 0) ih.1
    let e : (α 0 × ∀ i : Fin n, α i.succ) ≃ (∀ i : Fin (n + 1), α i) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun g ↦ (g 0, fun i ↦ g i.succ),
        left_inv := fun ⟨a, g⟩ ↦ Prod.ext rfl (_root_.funext fun i ↦ Fin.cons_succ a g i),
        right_inv := Fin.cons_self_tail }
    have hcomp : ((fun x : ∀ i, α i ↦ ∏ i, f i (x i)) ∘ ⇑e) =
        fun p : α 0 × ∀ i : Fin n, α i.succ ↦ f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
      ext ⟨a, g⟩; simp only [Function.comp_apply, Fin.prod_univ_succ]
      change f 0 (Fin.cons a g 0) * ∏ i : Fin n, f i.succ (Fin.cons a g i.succ) = _; simp
    have hts : (∑' p : α 0 × ∀ i : Fin n, α i.succ, ∏ i : Fin (n + 1), f i (e p i)) =
        ∑' p : α 0 × ∀ i : Fin n, α i.succ, f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) :=
      congrArg tsum hcomp
    exact ⟨e.summable_iff.mp (hcomp.symm ▸ hprod.1),
      by rw [← e.tsum_eq, hts, hprod.2, ih.2, Fin.prod_univ_succ]⟩

private lemma summable_and_tsum_pi_complex {ι : Type*} [Fintype ι] {α : ι → Type*}
    (f : ∀ i, α i → ℂ) (hf : ∀ i, Summable (f i)) :
    Summable (fun x : ∀ i, α i ↦ ∏ i, f i (x i)) ∧
      (∑' x : ∀ i, α i, ∏ i, f i (x i)) = ∏ i, ∑' a : α i, f i a := by
  let eι := Fintype.equivFin ι
  let ePi := (Equiv.piCongrLeft' α eι).symm
  have hfin := summable_and_tsum_fin_pi_complex (Fintype.card ι)
    (fun j ↦ f (eι.symm j)) fun j ↦ hf (eι.symm j)
  have hcomp : ((fun x : ∀ i, α i ↦ ∏ i, f i (x i)) ∘ ⇑ePi) =
      fun y : ∀ j : Fin (Fintype.card ι), α (eι.symm j) ↦ ∏ j, f (eι.symm j) (y j) := by
    ext y; exact (Fintype.prod_equiv eι.symm _ _ fun j ↦ by simp [ePi]).symm
  have hts : (∑' y : ∀ j : Fin (Fintype.card ι), α (eι.symm j), ∏ i, f i (ePi y i)) =
      ∑' y : ∀ j : Fin (Fintype.card ι), α (eι.symm j), ∏ j, f (eι.symm j) (y j) :=
    congrArg tsum hcomp
  refine ⟨ePi.summable_iff.mp (hcomp.symm ▸ hfin.1), ?_⟩
  rw [← ePi.tsum_eq, hts, hfin.2]; exact Fintype.prod_equiv eι.symm _ _ fun _ ↦ rfl

private lemma summable_and_tsum_prod_finite_right {α β : Type*} [Finite β] [Nonempty β]
    {f : α → ℂ} :
    (Summable (fun p : α × β ↦ f p.1) ↔ Summable f) ∧
      (∑' p : α × β, f p.1) = (Nat.card β : ℂ) * ∑' a, f a := by
  let _ : Fintype β := Fintype.ofFinite β
  have hinj : ∀ b : β, Function.Injective (fun a : α ↦ (a, b)) := fun _ _ _ h ↦ (Prod.mk.inj h).1
  have hone : Summable (fun _ : β ↦ (1 : ℂ)) := Summable.of_finite
  refine ⟨⟨fun h ↦ by inhabit β; exact h.comp_injective (hinj default),
      fun h ↦ by simpa using (summable_and_tsum_prod_complex h hone).1⟩, ?_⟩
  by_cases hf : Summable f
  · simpa [tsum_fintype, Nat.card_eq_fintype_card, mul_comm] using
      (summable_and_tsum_prod_complex hf hone).2
  · have hp : ¬ Summable (fun p : α × β ↦ f p.1) := fun h ↦ by
      inhabit β; exact hf (h.comp_injective (hinj default))
    rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable hp, mul_zero]

private lemma summable_sigma_of_finite_base {α : Type*} [Finite α] {β : α → Type*}
    {f : (a : α) × β a → ℂ} (hf : ∀ a, Summable (fun b ↦ f ⟨a, b⟩)) : Summable f :=
  ((summable_sigma_of_nonneg (f := fun p ↦ ‖f p‖) (fun _ ↦ norm_nonneg _)).mpr
    ⟨fun a ↦ (hf a).norm, Summable.of_finite⟩).of_norm

end ProductTsum

/-! ### 3. Homothety fiber zeta functions and local Fourier functional equations -/

section HomothetyZeta

variable {ι : Type*}
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable (L : ι → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]

/-- Partial Dirichlet series $Z_{\mathcal{C}}(s)$ summing $[\Lambda^{\vee_\ell} : J]^{-s}$ over
finite-index $\Lambda$-submodules $J \subseteq \Lambda^{\vee_\ell}$ in homothety class
$\mathcal{C} \in \mathcal{H}(\Lambda)$. -/
noncomputable def homothetyFiberZeta (Λ : Subalgebra 𝒪[K] (∀ i, L i))
    [Submodule.IsFullLattice K Λ.toSubmodule] {ℓ : (∀ i, L i) →ₗ[K] K}
    (hB : ℓ.mulBilinForm.Nondegenerate) (C : HomothetyClass K L Λ) (s : ℂ) : ℂ :=
  ∑' J : homothetyFiber K L Λ hB C,
    ((Nat.card (Subalgebra.dualOrderSubmodule ℓ Λ ⧸ J.val.val) : ℂ) ^ s)⁻¹

/-- Explicit `tsum` formula for `EtaleOrder.homothetyFiberZeta`. -/
theorem homothetyFiberZeta_def (Λ : Subalgebra 𝒪[K] (∀ i, L i))
    [Submodule.IsFullLattice K Λ.toSubmodule] {ℓ : (∀ i, L i) →ₗ[K] K}
    (hB : ℓ.mulBilinForm.Nondegenerate) (C : HomothetyClass K L Λ) (s : ℂ) :
    homothetyFiberZeta K L Λ hB C s =
      ∑' J : homothetyFiber K L Λ hB C,
        ((Nat.card (Subalgebra.dualOrderSubmodule ℓ Λ ⧸ J.val.val) : ℂ) ^ s)⁻¹ :=
  rfl

variable {K L}
variable [∀ i, ValuativeRel (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsNonarchimedeanLocalField (L i)] [∀ i, ValuativeExtension K (L i)]

local instance instModuleFiniteKLHZ (i : ι) : Module.Finite K (L i) :=
  TauCeti.finite_of_valuativeExtension K (L i)

local instance instNeZeroMaximalIdealPowHZ {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (D : ℕ) : NeZero (𝓂[F] ^ D) :=
  ⟨pow_ne_zero D (IsDiscreteValuationRing.not_a_field 𝒪[F])⟩

/-- Finite quotient ring $\mathcal{O}_F / \mathfrak{m}_F^D$ for a nonarchimedean local field $F$.
-/
noncomputable local instance instFintypeQuotientMaximalIdealPowHZ {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (D : ℕ) :
    Fintype (𝒪[F] ⧸ 𝓂[F] ^ D) := Fintype.ofFinite _

private lemma sigma_pi_ext {α ι' : Type*} {β : α → ι' → Type*} {a₁ a₂ : α}
    {f₁ : ∀ i, β a₁ i} {f₂ : ∀ i, β a₂ i} (ha : a₁ = a₂) (hf : ∀ i, HEq (f₁ i) (f₂ i)) :
    (⟨a₁, f₁⟩ : (a : α) × ∀ i, β a i) = ⟨a₂, f₂⟩ := by
  subst ha; exact congrArg (Sigma.mk a₁) (_root_.funext fun i ↦ eq_of_heq (hf i))

private lemma coset_orbit_heq_of_mul {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : ℕ} {z₁ z₂ : 𝒪[F] ⧸ 𝓂[F] ^ D} (hz : z₁ = z₂)
    (c₁ : cosetNonzero F D z₁) (c₂ : cosetNonzero F D z₂) (u : (𝓂[F] ^ D).principalUnitGroup)
    (hc : c₁.val = (u.val : 𝒪[F]) * c₂.val) :
    HEq (⟦c₁⟧ : MulAction.orbitRel.Quotient (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D z₁))
        (⟦c₂⟧ :
          MulAction.orbitRel.Quotient (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D z₂)) := by
  subst hz
  exact heq_of_eq (Quotient.sound
    (s := MulAction.orbitRel (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D z₁))
    ⟨u, Subtype.ext hc.symm⟩)

private noncomputable def unifPowUnit (ϖ : ∀ i, 𝒪[L i]) (hϖ : ∀ i, Irreducible (ϖ i)) (D : ℕ) :
    (∀ i, L i)ˣ where
  val i := ((ϖ i : L i) ^ D)
  inv i := ((ϖ i : L i) ^ D)⁻¹
  val_inv := _root_.funext fun i ↦
    mul_inv_cancel₀ (pow_ne_zero D fun h ↦ (hϖ i).ne_zero (Subtype.ext h))
  inv_val := _root_.funext fun i ↦
    inv_mul_cancel₀ (pow_ne_zero D fun h ↦ (hϖ i).ne_zero (Subtype.ext h))

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsNonarchimedeanLocalField (L i)] in
private lemma unifPowUnit_mem_prodIntegerOrder (ϖ : ∀ i, 𝒪[L i]) (hϖ : ∀ i, Irreducible (ϖ i))
    (D : ℕ) : (unifPowUnit ϖ hϖ D : ∀ i, L i) ∈ prodIntegerOrder K L := fun i ↦
  (𝒪[L i]).pow_mem (ϖ i).property D

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma mem_unifPowUnit_smul_OL_iff (ϖ : ∀ i, 𝒪[L i]) (hϖ : ∀ i, Irreducible (ϖ i))
    (D : ℕ) {x : ∀ i, L i} :
    x ∈ (unifPowUnit ϖ hϖ D : ∀ i, L i) • (prodIntegerOrder K L).toSubmodule ↔
      ∃ hx : x ∈ prodIntegerOrder K L, ∀ i, (⟨x i, hx i⟩ : 𝒪[L i]) ∈ 𝓂[L i] ^ D := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    have hx := (prodIntegerOrder K L).mul_mem (unifPowUnit_mem_prodIntegerOrder ϖ hϖ D) hy
    refine ⟨hx, fun i ↦ ?_⟩
    rw [(hϖ i).maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨⟨y i, hy i⟩, Subtype.ext (by simp [unifPowUnit])⟩
  · rintro ⟨hx, hmem⟩
    have hdiv : ∀ i, ∃ b : 𝒪[L i], (⟨x i, hx i⟩ : 𝒪[L i]) = ϖ i ^ D * b := fun i ↦ by
      have hi := hmem i
      rwa [(hϖ i).maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hi
    choose b hb using hdiv
    exact ⟨fun i ↦ (b i : L i), fun i ↦ (b i).property,
      _root_.funext fun i ↦ by simpa [unifPowUnit] using (congrArg Subtype.val (hb i)).symm⟩

private noncomputable def redHomD (D : ℕ) :
    prodIntegerOrder K L →+* ∀ i, 𝒪[L i] ⧸ 𝓂[L i] ^ D where
  toFun x i := Ideal.Quotient.mk (𝓂[L i] ^ D) ⟨x.val i, x.property i⟩
  map_one' := _root_.funext fun i ↦ map_one (Ideal.Quotient.mk (𝓂[L i] ^ D))
  map_mul' x y := _root_.funext fun i ↦
    map_mul (Ideal.Quotient.mk (𝓂[L i] ^ D)) ⟨x.val i, x.property i⟩ ⟨y.val i, y.property i⟩
  map_zero' := _root_.funext fun i ↦ map_zero (Ideal.Quotient.mk (𝓂[L i] ^ D))
  map_add' x y := _root_.funext fun i ↦
    map_add (Ideal.Quotient.mk (𝓂[L i] ^ D)) ⟨x.val i, x.property i⟩ ⟨y.val i, y.property i⟩

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma redHomD_apply (D : ℕ) (x : prodIntegerOrder K L) (i : ι) :
    redHomD (K := K) (L := L) D x i = Ideal.Quotient.mk (𝓂[L i] ^ D) ⟨x.val i, x.property i⟩ := rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma redHomD_zero (D : ℕ) : redHomD (K := K) (L := L) D 0 = 0 :=
  (redHomD (K := K) (L := L) D).map_zero'

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma redHomD_add (D : ℕ) (x y : prodIntegerOrder K L) :
    redHomD (K := K) (L := L) D (x + y) =
      redHomD (K := K) (L := L) D x + redHomD (K := K) (L := L) D y :=
  (redHomD (K := K) (L := L) D).map_add' x y

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma redHomD_mul (D : ℕ) (x y : prodIntegerOrder K L) :
    redHomD (K := K) (L := L) D (x * y) =
      redHomD (K := K) (L := L) D x * redHomD (K := K) (L := L) D y :=
  (redHomD (K := K) (L := L) D).map_mul' x y

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma redHomD_sub (D : ℕ) (x y : prodIntegerOrder K L) :
    redHomD (K := K) (L := L) D (x - y) =
      redHomD (K := K) (L := L) D x - redHomD (K := K) (L := L) D y :=
  _root_.funext fun i ↦
    (Ideal.Quotient.mk (𝓂[L i] ^ D)).map_sub ⟨x.val i, x.property i⟩ ⟨y.val i, y.property i⟩

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma redHomD_surjective (D : ℕ) : Function.Surjective (redHomD (K := K) (L := L) D) :=
  fun z ↦ by
    choose a ha using fun i ↦ Ideal.Quotient.mk_surjective (z i)
    exact ⟨⟨fun i ↦ (a i : L i), fun i ↦ (a i).property⟩, _root_.funext ha⟩

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma redHomD_eq_zero_iff (ϖ : ∀ i, 𝒪[L i]) (hϖ : ∀ i, Irreducible (ϖ i)) (D : ℕ)
    (x : prodIntegerOrder K L) :
    redHomD (K := K) (L := L) D x = 0 ↔
      x.val ∈ (unifPowUnit ϖ hϖ D : ∀ i, L i) • (prodIntegerOrder K L).toSubmodule := by
  rw [mem_unifPowUnit_smul_OL_iff]
  exact ⟨fun hx ↦ ⟨x.property, fun i ↦
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [← redHomD_apply, hx]; rfl)⟩,
    fun ⟨_, hmem⟩ ↦ _root_.funext fun i ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hmem i)⟩

private noncomputable def prodUnitEmbed : (∀ i, 𝒪[L i]ˣ) →* (∀ i, L i)ˣ where
  toFun u :=
    { val := fun i ↦ ((u i : 𝒪[L i]) : L i), inv := fun i ↦ ((↑(u i)⁻¹ : 𝒪[L i]) : L i),
      val_inv := _root_.funext fun i ↦ congrArg Subtype.val (Units.mul_inv (u i)),
      inv_val := _root_.funext fun i ↦ congrArg Subtype.val (Units.inv_mul (u i)) }
  map_one' := Units.ext <| _root_.funext fun _ ↦ rfl
  map_mul' _ _ := Units.ext <| _root_.funext fun _ ↦ rfl

omit [∀ i, TopologicalSpace (L i)] [∀ i, IsNonarchimedeanLocalField (L i)] in
private lemma prodUnitEmbed_apply (u : ∀ i, 𝒪[L i]ˣ) (i : ι) :
    (prodUnitEmbed u : ∀ j, L j) i = ((u i : 𝒪[L i]) : L i) := rfl

omit [∀ i, TopologicalSpace (L i)] [∀ i, IsNonarchimedeanLocalField (L i)] in
private lemma prodUnitEmbed_injective : Function.Injective (prodUnitEmbed (L := L)) :=
  fun _ _ h ↦ _root_.funext fun i ↦ Units.ext (Subtype.ext (congrFun (congrArg Units.val h) i))

private def prodPrincipalUnits (D : ℕ) : Subgroup (∀ i, 𝒪[L i]ˣ) where
  carrier := {u | ∀ i, u i ∈ (𝓂[L i] ^ D).principalUnitGroup}
  one_mem' _ := Subgroup.one_mem _
  mul_mem' hu hv i := Subgroup.mul_mem _ (hu i) (hv i)
  inv_mem' hu i := Subgroup.inv_mem _ (hu i)

private lemma exists_depth_unifPow_le_smul [Finite ι] (ϖ : ∀ i, 𝒪[L i])
    (hϖ : ∀ i, Irreducible (ϖ i)) {r : 𝒪[K]} (hr0 : r ≠ 0) :
    ∃ D : ℕ, 1 ≤ D ∧
      ∀ x ∈ (unifPowUnit ϖ hϖ D : ∀ i, L i) • (prodIntegerOrder K L).toSubmodule,
        ∃ y ∈ prodIntegerOrder K L, x = r • y := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hr_ne : ∀ i, algebraMap 𝒪[K] 𝒪[L i] r ≠ 0 :=
    fun i h ↦ hr0 (FaithfulSMul.algebraMap_injective 𝒪[K] 𝒪[L i] (h.trans (map_zero _).symm))
  let v : ι → ℕ := fun i ↦ (IsDiscreteValuationRing.addVal 𝒪[L i] (algebraMap 𝒪[K] 𝒪[L i] r)).toNat
  let D : ℕ := max 1 (Finset.univ.sup v)
  refine ⟨D, le_max_left _ _, fun x hx ↦ ?_⟩
  obtain ⟨hxOL, hxD⟩ := (mem_unifPowUnit_smul_OL_iff ϖ hϖ D).mp hx
  have hdiv : ∀ i, ∃ b : 𝒪[L i], (⟨x i, hxOL i⟩ : 𝒪[L i]) = algebraMap 𝒪[K] 𝒪[L i] r * b := by
    intro i
    obtain ⟨m, u, hmu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hr_ne i) (hϖ i)
    have hmv : m = v i := by
      dsimp [v]; rw [hmu, IsDiscreteValuationRing.addVal_def' u (hϖ i) m, ENat.toNat_natCast]
    have hle : m ≤ D := hmv.symm ▸ (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right 1 _)
    have hmem_m : (⟨x i, hxOL i⟩ : 𝒪[L i]) ∈ 𝓂[L i] ^ m := Ideal.pow_le_pow_right hle (hxD i)
    rwa [(hϖ i).maximalIdeal_eq, Ideal.span_singleton_pow,
      ← Ideal.span_singleton_mul_left_unit u.isUnit, ← hmu, Ideal.mem_span_singleton] at hmem_m
  choose b hb using hdiv
  refine ⟨fun i ↦ (b i : L i), fun i ↦ (b i).property, _root_.funext fun i ↦ ?_⟩
  change x i = (r • (fun j ↦ (b j : L j))) i
  rw [Pi.smul_apply, Algebra.smul_def, IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[L i] (L i)]
  exact congrArg Subtype.val (hb i)

private lemma exists_admissible_depth [Finite ι] {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    {ℓ : (∀ i, L i) →ₗ[K] K} (hB : ℓ.mulBilinForm.Nondegenerate)
    (M : OrderLattice K L Λ) (ϖ : ∀ i, 𝒪[L i]) (hϖ : ∀ i, Irreducible (ϖ i)) :
    ∃ D : ℕ, 1 ≤ D ∧
      (unifPowUnit ϖ hϖ D : ∀ i, L i) • (prodIntegerOrder K L).toSubmodule ≤
        (dualOrderLattice hB M).toSubmodule.restrictScalars 𝒪[K] ∧
      ∀ a ∈ (unifPowUnit ϖ hϖ D : ∀ i, L i) • (prodIntegerOrder K L).toSubmodule,
        ∀ m ∈ M.toSubmodule, a * m ∈ M.toSubmodule := by
  set OL := (prodIntegerOrder K L).toSubmodule
  set M₀ := M.toSubmodule.restrictScalars 𝒪[K]
  set N₀ := (dualOrderLattice hB M).toSubmodule.restrictScalars 𝒪[K]
  obtain ⟨r₁, hr₁0, hr₁⟩ := Submodule.IsLattice.exists_ne_zero_forall_smul_mem K N₀
    Submodule.IsFullLattice.span_eq_top (Submodule.IsLattice.fg K OL)
  obtain ⟨D₁, hD₁, h1⟩ := exists_depth_unifPow_le_smul (K := K) (L := L) ϖ hϖ hr₁0
  have hOLM_fg : (OL * M₀).FG :=
    (Submodule.IsLattice.fg K OL).mul (Submodule.IsLattice.fg K M₀)
  obtain ⟨r₂, hr₂0, hr₂⟩ := Submodule.IsLattice.exists_ne_zero_forall_smul_mem K M₀
    Submodule.IsFullLattice.span_eq_top hOLM_fg
  obtain ⟨D₂, hD₂, h2⟩ := exists_depth_unifPow_le_smul (K := K) (L := L) ϖ hϖ hr₂0
  let D := max D₁ D₂
  have hmono : ∀ {D' : ℕ}, D' ≤ D →
      (unifPowUnit ϖ hϖ D : ∀ i, L i) • OL ≤ (unifPowUnit ϖ hϖ D' : ∀ i, L i) • OL := by
    intro D' hle x hx
    obtain ⟨hxOL, hxD⟩ := (mem_unifPowUnit_smul_OL_iff ϖ hϖ D).mp hx
    exact (mem_unifPowUnit_smul_OL_iff ϖ hϖ D').mpr
      ⟨hxOL, fun i ↦ Ideal.pow_le_pow_right hle (hxD i)⟩
  refine ⟨D, hD₁.trans (le_max_left _ _), fun x hx ↦ ?_, fun a ha m hm ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := h1 x (hmono (le_max_left _ _) hx); exact hr₁ y hy
  · obtain ⟨y, hy, rfl⟩ := h2 a (hmono (le_max_right _ _) ha)
    rw [smul_mul_assoc]; exact hr₂ (y * m) (Submodule.mul_mem_mul hy hm)

private lemma cpow_natCast_pow_inv {q : ℕ} (hq : 0 < q) (k : ℕ) (s : ℂ) :
    (((q : ℂ) ^ k : ℂ) ^ s)⁻¹ = ((q : ℂ) ^ (-s)) ^ k := by
  have hq_real : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqk_real : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hq_real k
  have hpow : ((q : ℂ) ^ k : ℂ) ^ s = ((q : ℂ) ^ s) ^ k := by
    rw [show ((q : ℂ) ^ k : ℂ) = (((q : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl,
      show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hqk_real.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq_real.ne'),
      ← Complex.ofReal_log hqk_real.le, ← Complex.ofReal_log hq_real.le, Real.log_pow]
    push_cast; rw [mul_assoc, Complex.exp_natCast_mul]
  rw [hpow, ← inv_pow, ← Complex.cpow_neg]

private noncomputable def modImageD (D : ℕ) (W : Submodule 𝒪[K] (∀ i, L i)) :
    AddSubgroup (∀ i, 𝒪[L i] ⧸ 𝓂[L i] ^ D) :=
  (W.submoduleOf (prodIntegerOrder K L).toSubmodule).toAddSubgroup.map
    (redHomD (K := K) (L := L) D).toAddMonoidHom

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma mem_modImageD_iff (ϖ : ∀ i, 𝒪[L i]) (hϖ : ∀ i, Irreducible (ϖ i)) (D : ℕ)
    {W : Submodule 𝒪[K] (∀ i, L i)}
    (hD_le : (unifPowUnit ϖ hϖ D : ∀ i, L i) • (prodIntegerOrder K L).toSubmodule ≤ W)
    (x : prodIntegerOrder K L) :
    redHomD (K := K) (L := L) D x ∈ modImageD (K := K) (L := L) D W ↔ x.val ∈ W := by
  refine ⟨fun ⟨y, hyW, hyx⟩ ↦ ?_, fun hxW ↦ ⟨x, hxW, rfl⟩⟩
  have hdiff : redHomD (K := K) (L := L) D (x - y) = 0 := by
    rw [redHomD_sub, show redHomD (K := K) (L := L) D y = redHomD (K := K) (L := L) D x from hyx,
      sub_self]
  rw [show x.val = y.val + (x.val - y.val) by ring]
  exact W.add_mem hyW (hD_le ((redHomD_eq_zero_iff ϖ hϖ D (x - y)).mp hdiff))

private lemma exists_orbitSplitEquiv [Finite ι] {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    {ℓ : (∀ i, L i) →ₗ[K] K} (hB : ℓ.mulBilinForm.Nondegenerate) (M : OrderLattice K L Λ)
    (ϖ : ∀ i, 𝒪[L i]) (hϖ : ∀ i, Irreducible (ϖ i)) (D : ℕ)
    (hD_stab : ∀ a ∈ (unifPowUnit ϖ hϖ D : ∀ i, L i) • (prodIntegerOrder K L).toSubmodule,
      ∀ m ∈ M.toSubmodule, a * m ∈ M.toSubmodule) :
    let stabO := (MulAction.stabilizer (∀ i, L i)ˣ M).comap prodUnitEmbed
    let U_D := prodPrincipalUnits (L := L) D
    ∃ (actU : MulAction U_D (dualUnitSet hB M)),
      (∀ (u : U_D) (w : dualUnitSet hB M),
        (@SMul.smul _ _ actU.toSMul u w).val = prodUnitEmbed u.val * w.val) ∧
      Finite (stabO ⧸ U_D.subgroupOf stabO) ∧
      0 < Nat.card (stabO ⧸ U_D.subgroupOf stabO) ∧
      ∃ (π : @MulAction.orbitRel.Quotient U_D (dualUnitSet hB M) _ actU →
          MulAction.orbitRel.Quotient (MulAction.stabilizer (∀ i, L i)ˣ M) (dualUnitSet hB M))
        (eSplit :
          (MulAction.orbitRel.Quotient (MulAction.stabilizer (∀ i, L i)ˣ M) (dualUnitSet hB M)) ×
            (stabO ⧸ U_D.subgroupOf stabO) ≃
          @MulAction.orbitRel.Quotient U_D (dualUnitSet hB M) _ actU),
        (∀ w : dualUnitSet hB M,
          π (@Quotient.mk _ (@MulAction.orbitRel U_D (dualUnitSet hB M) _ actU) w) = ⟦w⟧) ∧
        (∀ p, π (eSplit p) = p.1) := by
  dsimp only
  let _ : Fintype ι := Fintype.ofFinite ι
  set stabO : Subgroup (∀ i, 𝒪[L i]ˣ) := (MulAction.stabilizer (∀ i, L i)ˣ M).comap prodUnitEmbed
  set U_D : Subgroup (∀ i, 𝒪[L i]ˣ) := prodPrincipalUnits (L := L) D
  have hU_le_stab : U_D ≤ stabO := fun u hu ↦ by
    change prodUnitEmbed u • M = M
    have hsub_in : ∀ v ∈ U_D, ∀ m ∈ M.toSubmodule,
        (prodUnitEmbed v : ∀ i, L i) * m ∈ M.toSubmodule := fun v hv m hm ↦ by
      have hdiff : (prodUnitEmbed v : ∀ i, L i) - 1 ∈
          (unifPowUnit ϖ hϖ D : ∀ i, L i) • (prodIntegerOrder K L).toSubmodule :=
        (mem_unifPowUnit_smul_OL_iff ϖ hϖ D).mpr
          ⟨fun i ↦ (𝒪[L i]).sub_mem (v i).val.property (𝒪[L i]).one_mem,
            fun i ↦ Ideal.mem_principalUnitGroup.mp (hv i)⟩
      rw [show (prodUnitEmbed v : ∀ i, L i) * m = m + ((prodUnitEmbed v : ∀ i, L i) - 1) * m by
        ring]
      exact M.toSubmodule.add_mem hm (hD_stab _ hdiff m hm)
    ext x; rw [mem_smul_orderLattice_iff]
    exact ⟨fun hx ↦ by simpa [← mul_assoc] using hsub_in u hu _ hx,
      fun hx ↦ map_inv prodUnitEmbed u ▸ hsub_in u⁻¹ (U_D.inv_mem hu) x hx⟩
  have hfin_quot : Finite (stabO ⧸ U_D.subgroupOf stabO) := by
    let φ : stabO →* ∀ i, (𝒪[L i] ⧸ 𝓂[L i] ^ D)ˣ :=
      { toFun := fun g i ↦ Units.map (Ideal.Quotient.mk (𝓂[L i] ^ D)).toMonoidHom (g.val i),
        map_one' := _root_.funext fun _ ↦ map_one _,
        map_mul' := fun _ _ ↦ _root_.funext fun _ ↦ map_mul _ _ _ }
    have hker : φ.ker = U_D.subgroupOf stabO := Subgroup.ext fun g ↦ by
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, U_D, prodPrincipalUnits,
        Subgroup.mem_mk, funext_iff, Pi.one_apply, φ]
      refine forall_congr' fun i ↦ ?_
      change g.val i ∈ (Units.map (Ideal.Quotient.mk (𝓂[L i] ^ D)).toMonoidHom).ker ↔ _
      rw [← Ideal.principalUnitGroup_eq_ker_unitsMap]
    exact Finite.of_equiv _ ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivRange φ)).toEquiv.symm
  let actU : MulAction U_D (dualUnitSet hB M) :=
    { smul := fun u w ↦ (⟨prodUnitEmbed u.val, hU_le_stab u.property⟩ :
        MulAction.stabilizer (∀ i, L i)ˣ M) • w,
      one_smul := fun w ↦ Subtype.ext
        (by change prodUnitEmbed 1 * w.val = w.val; rw [map_one, one_mul]),
      mul_smul := fun u v w ↦ Subtype.ext (by
        change prodUnitEmbed (u.val * v.val) * w.val =
          prodUnitEmbed u.val * (prodUnitEmbed v.val * w.val)
        rw [map_mul, mul_assoc]) }
  refine ⟨actU, fun _ _ ↦ rfl, hfin_quot, Nat.card_pos, ?_⟩
  let π : MulAction.orbitRel.Quotient U_D (dualUnitSet hB M) →
      MulAction.orbitRel.Quotient (MulAction.stabilizer (∀ i, L i)ˣ M) (dualUnitSet hB M) :=
    Quotient.lift (fun w ↦ ⟦w⟧) fun w₁ w₂ ⟨u, hu⟩ ↦
      Quotient.sound (s := MulAction.orbitRel (MulAction.stabilizer (∀ i, L i)ˣ M)
        (dualUnitSet hB M)) ⟨⟨prodUnitEmbed u.val, hU_le_stab u.property⟩, hu⟩
  let toU : (MulAction.orbitRel.Quotient (MulAction.stabilizer (∀ i, L i)ˣ M) (dualUnitSet hB M)) ×
      (stabO ⧸ U_D.subgroupOf stabO) → MulAction.orbitRel.Quotient U_D (dualUnitSet hB M) :=
    fun p ↦ Quotient.liftOn' p.2
      (fun g : stabO ↦ ⟦(⟨prodUnitEmbed g.val, g.property⟩ :
        MulAction.stabilizer (∀ i, L i)ˣ M) • p.1.out⟧)
      fun g₁ g₂ h ↦ by
        have hmem : g₁⁻¹ * g₂ ∈ U_D.subgroupOf stabO := QuotientGroup.leftRel_apply.mp h
        have hu_mem : g₁.val * g₂.val⁻¹ ∈ U_D := by
          rw [show g₁.val * g₂.val⁻¹ = (g₁.val⁻¹ * g₂.val)⁻¹ by rw [mul_inv_rev, inv_inv, mul_comm]]
          exact U_D.inv_mem hmem
        refine Quotient.sound (s := MulAction.orbitRel U_D (dualUnitSet hB M))
          ⟨⟨g₁.val * g₂.val⁻¹, hu_mem⟩, Subtype.ext ?_⟩
        change prodUnitEmbed (g₁.val * g₂.val⁻¹) * (prodUnitEmbed g₂.val * p.1.out.val) =
          prodUnitEmbed g₁.val * p.1.out.val
        rw [map_mul, map_inv, mul_assoc, ← mul_assoc (prodUnitEmbed g₂.val)⁻¹, inv_mul_cancel,
          one_mul]
  have hπ_toU : ∀ p, π (toU p) = p.1 := fun ⟨o, q⟩ ↦ by
    induction q using Quotient.inductionOn with | h g =>
    exact (Quotient.sound (s := MulAction.orbitRel (MulAction.stabilizer (∀ i, L i)ˣ M)
      (dualUnitSet hB M)) ⟨⟨prodUnitEmbed g.val, g.property⟩, rfl⟩).trans (Quotient.out_eq o)
  have htoU_bij : Function.Bijective toU := by
    refine ⟨fun ⟨o₁, q₁⟩ ⟨o₂, q₂⟩ heq ↦ ?_, fun oU ↦ ?_⟩
    · have ho : o₁ = o₂ :=
        (hπ_toU (o₁, q₁)).symm.trans ((congrArg π heq).trans (hπ_toU (o₂, q₂)))
      subst ho
      induction q₁ using Quotient.inductionOn with | h g₁ =>
      induction q₂ using Quotient.inductionOn with | h g₂ =>
      obtain ⟨u, hu⟩ := Quotient.exact heq
      have hmul : prodUnitEmbed (u.val * g₂.val) * o₁.out.val =
          prodUnitEmbed g₁.val * o₁.out.val := by
        have h' : prodUnitEmbed u.val * (prodUnitEmbed g₂.val * o₁.out.val) =
            prodUnitEmbed g₁.val * o₁.out.val := congrArg Subtype.val hu
        rwa [map_mul, mul_assoc]
      have hg_eq : u.val * g₂.val = g₁.val := prodUnitEmbed_injective (mul_right_cancel hmul)
      refine Prod.ext rfl (Quotient.sound' (QuotientGroup.leftRel_apply.mpr ?_))
      change (g₁.val⁻¹ * g₂.val) ∈ U_D
      rw [show (g₁.val⁻¹ * g₂.val) = u.val⁻¹ by
        rw [← hg_eq, mul_inv_rev, mul_assoc, mul_comm u.val⁻¹, ← mul_assoc,
          inv_mul_cancel, one_mul]]
      exact U_D.inv_mem u.property
    · induction oU using Quotient.inductionOn with | h w =>
      set o : MulAction.orbitRel.Quotient (MulAction.stabilizer (∀ i, L i)ˣ M) (dualUnitSet hB M) :=
        ⟦w⟧
      obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq o)
      have hg_mem := stabilizer_mem_prodIntegerOrder M g.property
      let gO : ∀ i, 𝒪[L i]ˣ := fun i ↦
        ⟨⟨(g.val : ∀ j, L j) i, hg_mem.1 i⟩, ⟨(↑g.val⁻¹ : ∀ j, L j) i, hg_mem.2 i⟩,
          Subtype.ext (congrFun g.val.mul_inv i), Subtype.ext (congrFun g.val.inv_mul i)⟩
      have hgO_eq : prodUnitEmbed gO = g.val := Units.ext <| _root_.funext fun _ ↦ rfl
      have hgO_stab : gO⁻¹ ∈ stabO := by
        change prodUnitEmbed gO⁻¹ ∈ MulAction.stabilizer (∀ i, L i)ˣ M
        rw [map_inv, hgO_eq]; exact Subgroup.inv_mem _ g.property
      refine ⟨(o, QuotientGroup.mk ⟨gO⁻¹, hgO_stab⟩),
        Quotient.sound (s := MulAction.orbitRel U_D (dualUnitSet hB M)) ⟨1, Subtype.ext ?_⟩⟩
      change prodUnitEmbed 1 * w.val = prodUnitEmbed gO⁻¹ * o.out.val
      rw [map_one, one_mul, map_inv, hgO_eq, ← show g.val * w.val = o.out.val from
        congrArg Subtype.val hg, ← mul_assoc, inv_mul_cancel, one_mul]
  exact ⟨π, Equiv.ofBijective toU htoU_bij, fun _ ↦ rfl, hπ_toU⟩

/-- Evaluation of a homothety fiber zeta series $Z_{\mathcal{C}}(s)$ as a rational Laurent
polynomial in $\mathbb{Q}[T; T^{-1}]$ using any admissible representative $(M, D)$. -/
private lemma eval_homothetyFiber_as_laurent [Fintype ι]
    {Λ : Subalgebra 𝒪[K] (∀ i, L i)} [Submodule.IsFullLattice K Λ.toSubmodule]
    {ℓ : (∀ i, L i) →ₗ[K] K} (hB : ℓ.mulBilinForm.Nondegenerate) {C : HomothetyClass K L Λ}
    (M : OrderLattice K L Λ) (hMC : Quotient.mk'' M = C)
    (ϖ : ∀ i, 𝒪[L i]) (hϖ : ∀ i, Irreducible (ϖ i)) {D : ℕ} (hD : 1 ≤ D)
    (hN_le : (dualOrderLattice hB M).toSubmodule.restrictScalars 𝒪[K] ≤
      (prodIntegerOrder K L).toSubmodule)
    (hD_le_N : (unifPowUnit ϖ hϖ D : ∀ i, L i) • (prodIntegerOrder K L).toSubmodule ≤
      (dualOrderLattice hB M).toSubmodule.restrictScalars 𝒪[K])
    (hD_stab : ∀ a ∈ (unifPowUnit ϖ hϖ D : ∀ i, L i) • (prodIntegerOrder K L).toSubmodule,
      ∀ m ∈ M.toSubmodule, a * m ∈ M.toSubmodule) :
    let stabO := (MulAction.stabilizer (∀ i, L i)ˣ M).comap prodUnitEmbed
    let dM := Nat.card (stabO ⧸ (prodPrincipalUnits (L := L) D).subgroupOf stabO)
    let Nbar := modImageD (K := K) (L := L) D
      ((dualOrderLattice hB M).toSubmodule.restrictScalars 𝒪[K])
    let kM : ℤ := relLatticeExp K ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K])
      (M.toSubmodule.restrictScalars 𝒪[K])
    0 < dM ∧
      ∀ (S : Finset (∀ i, 𝒪[L i] ⧸ 𝓂[L i] ^ D)),
        (∀ z, z ∈ S ↔ z ∈ Nbar) →
        ∀ s : ℂ, 0 < s.re →
          Summable (fun J : homothetyFiber K L Λ hB C ↦
            ((Nat.card (Subalgebra.dualOrderSubmodule ℓ Λ ⧸ J.val.val) : ℂ) ^ s)⁻¹) ∧
          (∏ i : ι, (1 - ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ TauCeti.inertiaDegree K (L i))) *
              homothetyFiberZeta K L Λ hB C s =
            LaurentPolynomial.eval₂ (algebraMap ℚ ℂ)
              (Units.mk0 ((Nat.card 𝓀[K] : ℂ) ^ (-s))
                (Complex.cpow_ne_zero_iff.mpr
                  (Or.inl (Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[K])).ne'))))
              (LaurentPolynomial.shiftScale kM dM
                (∑ z ∈ S, ∏ i : ι, finiteTateKernel K (L i) D (z i))) := by
  classical
  dsimp only
  set stabO : Subgroup (∀ i, 𝒪[L i]ˣ) :=
    (MulAction.stabilizer (∀ i, L i)ˣ M).comap prodUnitEmbed
  set U_D : Subgroup (∀ i, 𝒪[L i]ˣ) := prodPrincipalUnits (L := L) D
  set dM := Nat.card (stabO ⧸ U_D.subgroupOf stabO)
  set Nbar := modImageD (K := K) (L := L) D
    ((dualOrderLattice hB M).toSubmodule.restrictScalars 𝒪[K])
  set kM : ℤ := relLatticeExp K ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K])
    (M.toSubmodule.restrictScalars 𝒪[K])
  obtain ⟨actU, hactU, hfinQ, hdM_pos, π, eSplit, hπ_mk, hπ_eSplit⟩ :=
    exists_orbitSplitEquiv hB M ϖ hϖ D hD_stab
  let _ : MulAction U_D (dualUnitSet hB M) := actU
  let _ : Finite (stabO ⧸ U_D.subgroupOf stabO) := hfinQ
  refine ⟨hdM_pos, fun S hS s hs ↦ ?_⟩
  let _ : Fintype Nbar := Fintype.ofFinite Nbar
  have hmem_Nbar := mem_modImageD_iff ϖ hϖ D hD_le_N
  let toCoset : MulAction.orbitRel.Quotient U_D (dualUnitSet hB M) →
      (z : Nbar) × ∀ i : ι, MulAction.orbitRel.Quotient
        (𝓂[L i] ^ D).principalUnitGroup (cosetNonzero (L i) D (z.val i)) :=
    Quotient.lift
      (fun w : dualUnitSet hB M ↦
        ⟨⟨redHomD (K := K) (L := L) D ⟨w.val, hN_le w.property⟩,
            (hmem_Nbar ⟨w.val, hN_le w.property⟩).mpr w.property⟩,
          fun i ↦ ⟦⟨⟨(w.val : ∀ j, L j) i, hN_le w.property i⟩, fun h0 ↦ zero_ne_one (by
            have h1 : (w.val : ∀ j, L j) i * (↑w.val⁻¹ : ∀ j, L j) i = 1 :=
              congrFun w.val.mul_inv i
            have hw0 : (w.val : ∀ j, L j) i = 0 := congrArg Subtype.val h0
            rw [hw0, zero_mul] at h1; exact h1), rfl⟩⟧⟩)
      fun w₁ w₂ ⟨u, hu⟩ ↦ by
        have hw₁₂ : w₁.val = prodUnitEmbed u.val * w₂.val :=
          (congrArg Subtype.val hu).symm.trans (hactU u w₂)
        have hci : ∀ i, (⟨(w₁.val : ∀ j, L j) i, hN_le w₁.property i⟩ : 𝒪[L i]) =
            (u.val i : 𝒪[L i]) * ⟨(w₂.val : ∀ j, L j) i, hN_le w₂.property i⟩ := fun i ↦
          Subtype.ext <| by
            simpa [prodUnitEmbed_apply] using congrFun (congrArg Units.val hw₁₂) i
        have hz_eq : redHomD (K := K) (L := L) D ⟨w₁.val, hN_le w₁.property⟩ =
            redHomD (K := K) (L := L) D ⟨w₂.val, hN_le w₂.property⟩ := _root_.funext fun i ↦ by
          rw [redHomD_apply, redHomD_apply, hci i, map_mul,
            show Ideal.Quotient.mk (𝓂[L i] ^ D) (u.val i : 𝒪[L i]) = 1 by
              rw [← map_one (Ideal.Quotient.mk (𝓂[L i] ^ D)), Ideal.Quotient.eq]
              exact Ideal.mem_principalUnitGroup.mp (u.property i),
            one_mul]
        exact sigma_pi_ext (β := fun (z : Nbar) (i : ι) ↦ MulAction.orbitRel.Quotient
            (𝓂[L i] ^ D).principalUnitGroup (cosetNonzero (L i) D (z.val i)))
          (Subtype.ext hz_eq) fun i ↦
            coset_orbit_heq_of_mul (congrFun hz_eq i) _ _ ⟨u.val i, u.property i⟩ (hci i)
  have htoCoset_bij : Function.Bijective toCoset := by
    refine ⟨fun o₁ o₂ h ↦ ?_, fun ⟨z, f⟩ ↦ ?_⟩
    · induction o₁ using Quotient.inductionOn with | h w₁ =>
      induction o₂ using Quotient.inductionOn with | h w₂ =>
      have hcoord : ∀ i, ∃ u : (𝓂[L i] ^ D).principalUnitGroup,
          (u.val : 𝒪[L i]) * ⟨(w₂.val : ∀ j, L j) i, hN_le w₂.property i⟩ =
            ⟨(w₁.val : ∀ j, L j) i, hN_le w₁.property i⟩ := fun i ↦ by
        have haux : ∀ {z₁ z₂ : Nbar}
            {f₁ : ∀ j, MulAction.orbitRel.Quotient
              (𝓂[L j] ^ D).principalUnitGroup (cosetNonzero (L j) D (z₁.val j))}
            {f₂ : ∀ j, MulAction.orbitRel.Quotient
              (𝓂[L j] ^ D).principalUnitGroup (cosetNonzero (L j) D (z₂.val j))},
            (⟨z₁, f₁⟩ : (z : Nbar) × ∀ j, MulAction.orbitRel.Quotient
              (𝓂[L j] ^ D).principalUnitGroup (cosetNonzero (L j) D (z.val j))) = ⟨z₂, f₂⟩ →
              HEq (f₁ i) (f₂ i) := by intro _ _ _ _ heq; cases heq; rfl
        have hqi := haux h
        have hzi : (toCoset ⟦w₁⟧).1.val i = (toCoset ⟦w₂⟧).1.val i :=
          congrFun (congrArg (·.1.val) h) i
        have hqeq : ∀ (z₁ z₂ : 𝒪[L i] ⧸ 𝓂[L i] ^ D) (hz' : z₁ = z₂)
            (c₁ : cosetNonzero (L i) D z₁) (c₂ : cosetNonzero (L i) D z₂),
            HEq (⟦c₁⟧ : MulAction.orbitRel.Quotient
                  (𝓂[L i] ^ D).principalUnitGroup (cosetNonzero (L i) D z₁))
                (⟦c₂⟧ : MulAction.orbitRel.Quotient
                  (𝓂[L i] ^ D).principalUnitGroup (cosetNonzero (L i) D z₂)) →
            ∃ u : (𝓂[L i] ^ D).principalUnitGroup, (u.val : 𝒪[L i]) * c₂.val = c₁.val := by
          intro z₁ z₂ hz' c₁ c₂ hq; subst hz'
          obtain ⟨u, hu⟩ := Quotient.exact (eq_of_heq hq)
          exact ⟨u, congrArg Subtype.val hu⟩
        exact hqeq _ _ hzi _ _ hqi
      choose u hu using hcoord
      let uU : U_D := ⟨fun i ↦ (u i).val, fun i ↦ (u i).property⟩
      refine Quotient.sound (s := MulAction.orbitRel U_D (dualUnitSet hB M)) ⟨uU, Subtype.ext ?_⟩
      exact (hactU uU w₂).trans (Units.ext <| _root_.funext fun i ↦ congrArg Subtype.val (hu i))
    · let a : ∀ i, cosetNonzero (L i) D (z.val i) := fun i ↦ (f i).out
      have ha0 : ∀ i, ((a i).val : L i) ≠ 0 := fun i h ↦ (a i).property.1 (Subtype.ext h)
      let wU : (∀ i, L i)ˣ :=
        ⟨fun i ↦ ((a i).val : L i), fun i ↦ ((a i).val : L i)⁻¹,
          _root_.funext fun i ↦ mul_inv_cancel₀ (ha0 i),
          _root_.funext fun i ↦ inv_mul_cancel₀ (ha0 i)⟩
      have hwOL : (wU : ∀ i, L i) ∈ prodIntegerOrder K L := fun i ↦ (a i).val.property
      have hw_red : redHomD (K := K) (L := L) D ⟨wU, hwOL⟩ = z.val :=
        _root_.funext fun i ↦ (a i).property.2
      have hwN : (wU : ∀ i, L i) ∈ (dualOrderLattice hB M).toSubmodule :=
        (hmem_Nbar ⟨wU, hwOL⟩).mp (hw_red ▸ z.property)
      refine ⟨⟦⟨wU, hwN⟩⟧, sigma_pi_ext (β := fun (z : Nbar) (i : ι) ↦ MulAction.orbitRel.Quotient
          (𝓂[L i] ^ D).principalUnitGroup (cosetNonzero (L i) D (z.val i)))
        (Subtype.ext hw_red) fun i ↦
          (coset_orbit_heq_of_mul (congrFun hw_red i) _ (a i) 1 (one_mul _).symm).trans
            (heq_of_eq (Quotient.out_eq (f i)))⟩
  let eCoset := Equiv.ofBijective toCoset htoCoset_bij
  set qC : ℂ := (Nat.card 𝓀[K] : ℂ)
  set x : ℂ := qC ^ (-s)
  have hq_pos : 0 < Nat.card 𝓀[K] := Nat.card_pos
  have hx0 : x ≠ 0 := by
    dsimp [x, qC]
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hq_pos.ne')]
    exact Complex.exp_ne_zero _
  let termFib (J : homothetyFiber K L Λ hB C) : ℂ :=
    ((Nat.card (Subalgebra.dualOrderSubmodule ℓ Λ ⧸ J.val.val) : ℂ) ^ s)⁻¹
  let termOrb (o : MulAction.orbitRel.Quotient (MulAction.stabilizer (∀ i, L i)ˣ M)
      (dualUnitSet hB M)) : ℂ := termFib (homothetyFiberEquiv Λ hB M hMC o)
  let termCoset (p : (z : Nbar) × ∀ i : ι, MulAction.orbitRel.Quotient
      (𝓂[L i] ^ D).principalUnitGroup (cosetNonzero (L i) D (z.val i))) : ℂ :=
    x ^ kM * ∏ i : ι,
      (((Nat.card 𝓀[L i] : ℂ) ^ cosetOrbitVal (L i) D (p.1.val i) (p.2 i) : ℂ) ^ s)⁻¹
  have hterm_eq : ∀ p, termCoset (eCoset (eSplit p)) = termOrb p.1 := fun p ↦ by
    have hπ := hπ_eSplit p
    revert hπ; generalize eSplit p = oU
    induction oU using Quotient.inductionOn with | h w =>
    intro hπ; rw [← hπ, hπ_mk w]
    have hwOL : (w.val : ∀ i, L i) ∈ prodIntegerOrder K L := hN_le w.property
    obtain ⟨k, hk_eq, hk_card⟩ := natCard_quotient_homothetyFiberEquiv Λ hB M hMC w hwOL
    change x ^ kM * ∏ i : ι,
        (((Nat.card 𝓀[L i] : ℂ) ^
          (IsDiscreteValuationRing.addVal 𝒪[L i] ⟨(w.val : ∀ j, L j) i, hwOL i⟩).toNat : ℂ) ^ s)⁻¹ =
      ((Nat.card (Subalgebra.dualOrderSubmodule ℓ Λ ⧸
          (homothetyFiberEquiv Λ hB M hMC ⟦w⟧).val.val) : ℂ) ^ s)⁻¹
    rw [hk_card, Nat.cast_pow, cpow_natCast_pow_inv hq_pos k s, ← zpow_natCast, hk_eq,
      zpow_add₀ hx0, zpow_natCast, ← Finset.prod_pow_eq_pow_sum]
    refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [TauCeti.natCard_residueField K (L i), Nat.cast_pow, ← pow_mul,
      cpow_natCast_pow_inv hq_pos _ s]
  have hpi : ∀ z : Nbar, Summable (fun f ↦ termCoset ⟨z, f⟩ / (x ^ kM)) ∧
      (∑' f, termCoset ⟨z, f⟩) = x ^ kM * ∏ i : ι, ∑' o : MulAction.orbitRel.Quotient
          (𝓂[L i] ^ D).principalUnitGroup (cosetNonzero (L i) D (z.val i)),
        (((Nat.card 𝓀[L i] : ℂ) ^ cosetOrbitVal (L i) D (z.val i) o : ℂ) ^ s)⁻¹ := fun z ↦ by
    have h := summable_and_tsum_pi_complex
      (fun i (o : MulAction.orbitRel.Quotient (𝓂[L i] ^ D).principalUnitGroup
          (cosetNonzero (L i) D (z.val i))) ↦
        (((Nat.card 𝓀[L i] : ℂ) ^ cosetOrbitVal (L i) D (z.val i) o : ℂ) ^ s)⁻¹)
      fun i ↦ summable_cosetOrbit_cpow hD (z.val i) hs
    have hpow0 : x ^ kM ≠ 0 := zpow_ne_zero kM hx0
    refine ⟨h.1.congr fun f ↦ ?_, (tsum_mul_left (a := x ^ kM)).trans (congrArg (x ^ kM * ·) h.2)⟩
    dsimp only [termCoset]; rw [mul_div_cancel_left₀ _ hpow0]
  have hsum_z : ∀ z : Nbar, Summable (fun f ↦ termCoset ⟨z, f⟩) := fun z ↦
    ((hpi z).1.mul_left (x ^ kM)).congr fun f ↦ mul_div_cancel₀ _ (zpow_ne_zero kM hx0)
  have hsum_coset : Summable termCoset := summable_sigma_of_finite_base hsum_z
  have hsum_orb : Summable termOrb := (summable_and_tsum_prod_finite_right.1).mp <|
    (eSplit.summable_iff.mpr (eCoset.summable_iff.mpr hsum_coset)).congr hterm_eq
  refine ⟨(homothetyFiberEquiv Λ hB M hMC).summable_iff.mp hsum_orb, ?_⟩
  have htsum_split : (∑' p, termCoset p) = (dM : ℂ) * homothetyFiberZeta K L Λ hB C s := by
    calc ∑' p, termCoset p
        = ∑' p, termCoset (eCoset (eSplit p)) := by rw [← eCoset.tsum_eq, ← eSplit.tsum_eq]
      _ = ∑' p : (MulAction.orbitRel.Quotient (MulAction.stabilizer (∀ i, L i)ˣ M)
            (dualUnitSet hB M)) × (stabO ⧸ U_D.subgroupOf stabO), termOrb p.1 :=
          tsum_congr hterm_eq
      _ = (dM : ℂ) * ∑' o, termOrb o := summable_and_tsum_prod_finite_right.2
      _ = (dM : ℂ) * homothetyFiberZeta K L Λ hB C s := by
          rw [homothetyFiberZeta_def, ← (homothetyFiberEquiv Λ hB M hMC).tsum_eq]
  have hS_sum : (∑ z : Nbar, ∏ i : ι, Polynomial.aeval x (finiteTateKernel K (L i) D (z.val i))) =
      ∑ z ∈ S, ∏ i : ι, Polynomial.aeval x (finiteTateKernel K (L i) D (z i)) :=
    (Finset.sum_subtype S hS fun z ↦
      ∏ i : ι, Polynomial.aeval x (finiteTateKernel K (L i) D (z i))).symm
  have hfactor : ∀ z : Nbar, (∏ i : ι, (1 - x ^ TauCeti.inertiaDegree K (L i))) *
        (∑' f, termCoset ⟨z, f⟩) =
      x ^ kM * ∏ i : ι, Polynomial.aeval x (finiteTateKernel K (L i) D (z.val i)) := fun z ↦ by
    rw [(hpi z).2, ← mul_assoc, mul_comm _ (x ^ kM), mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg (x ^ kM * ·) (Finset.prod_congr rfl fun i _ ↦
      mul_tsum_cosetOrbit_eq_aeval_finiteTateKernel hD (z.val i) hs)
  have htsum_coset : (∏ i : ι, (1 - x ^ TauCeti.inertiaDegree K (L i))) * (∑' p, termCoset p) =
      x ^ kM * ∑ z ∈ S, ∏ i : ι, Polynomial.aeval x (finiteTateKernel K (L i) D (z i)) := by
    rw [← hS_sum, hsum_coset.tsum_sigma' hsum_z, tsum_fintype, Finset.mul_sum,
      Finset.sum_congr rfl fun z _ ↦ hfactor z, ← Finset.mul_sum]
  have hunit_eq : Units.mk0 ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[K])).ne'))) = Units.mk0 x hx0 :=
    Units.ext rfl
  rw [hunit_eq, LaurentPolynomial.eval₂_shiftScale (Units.mk0 x hx0), map_sum]
  have hdM_ne : (dM : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdM_pos.ne'
  calc (∏ i : ι, (1 - x ^ TauCeti.inertiaDegree K (L i))) * homothetyFiberZeta K L Λ hB C s
      = ((∏ i : ι, (1 - x ^ TauCeti.inertiaDegree K (L i))) *
          ((dM : ℂ) * homothetyFiberZeta K L Λ hB C s)) / (dM : ℂ) := by
        rw [← mul_assoc, mul_comm _ (dM : ℂ), mul_assoc, mul_div_cancel_left₀ _ hdM_ne]
    _ = (x ^ kM * ∑ z ∈ S, ∏ i : ι, Polynomial.aeval x (finiteTateKernel K (L i) D (z i))) /
          (dM : ℂ) := by rw [← htsum_split, htsum_coset]
    _ = x ^ kM / (dM : ℂ) *
          ∑ z ∈ S, Polynomial.aeval x (∏ i : ι, finiteTateKernel K (L i) D (z i)) := by
        rw [mul_div_right_comm]; congr 1
        exact Finset.sum_congr rfl fun z _ ↦ (map_prod _ _ _).symm

/-- Coordinatewise inclusion $\mathcal{O}_{L_i} \to \mathcal{O}_L$ into the $i$-th factor. -/
private noncomputable def singleIntO [DecidableEq ι] (i : ι) (a : 𝒪[L i]) : prodIntegerOrder K L :=
  ⟨fun j ↦ if h : j = i then h ▸ (a : L i) else 0, fun j ↦ by
    dsimp only; split_ifs with h
    · subst h; exact a.property
    · exact (𝒪[L j]).zero_mem⟩

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma redHomD_smul_singleIntO [DecidableEq ι] (D : ℕ) (i : ι) (r : 𝒪[K]) (a : 𝒪[L i]) :
    redHomD (K := K) (L := L) D (r • singleIntO (K := K) (L := L) i a) =
      Pi.single i (Ideal.Quotient.mk (𝓂[L i] ^ D) (algebraMap 𝒪[K] 𝒪[L i] r * a)) := by
  refine _root_.funext fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    rw [Pi.single_eq_same, redHomD_apply]
    congr 1; apply Subtype.ext
    change (r : K) • (if h : j = j then h ▸ (a : L j) else 0) =
      ((algebraMap 𝒪[K] 𝒪[L j] r : 𝒪[L j]) : L j) * (a : L j)
    simp only [↓reduceDIte]
    have hsm : ((r : K) • (a : L j)) = algebraMap 𝒪[K] (L j) r * (a : L j) := Algebra.smul_def _ _
    rw [hsm, IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[L j] (L j)]; rfl
  · rw [Pi.single_eq_of_ne hji, redHomD_apply]
    have h0 : (⟨(r • singleIntO (K := K) (L := L) i a).val j,
        (r • singleIntO (K := K) (L := L) i a).property j⟩ : 𝒪[L j]) = 0 := Subtype.ext <| by
      change (r : K) • (if h : j = i then h ▸ (a : L i) else 0) = 0; simp [hji]
    rw [h0, map_zero]

/-- Construction of a product additive character $\Psi = \prod_i \chi_i$ on
$\prod_i (\mathcal{O}_{L_i} / \mathfrak{m}_{L_i}^D)$ with primitive coordinate factors $\chi_i$
and annihilator orthogonality between $\overline{M'}$ and $\overline{N}$. -/
private lemma exists_product_addChar_orth [Fintype ι] [DecidableEq ι]
    {Λ : Subalgebra 𝒪[K] (∀ i, L i)} {ℓ : (∀ i, L i) →ₗ[K] K}
    (hB : ℓ.mulBilinForm.Nondegenerate)
    (hOL_self : ℓ.mulBilinForm.dualSubmodule (prodIntegerOrder K L).toSubmodule =
      (prodIntegerOrder K L).toSubmodule)
    (hcoord_self : ∀ i : ι,
      (ℓ.comp (LinearMap.single K L i)).mulBilinForm.dualSubmodule (integerSubmodule K (L i)) =
        integerSubmodule K (L i))
    (M : OrderLattice K L Λ) (ϖ : ∀ i, 𝒪[L i]) (hϖ : ∀ i, Irreducible (ϖ i))
    {D : ℕ} (hD : 1 ≤ D)
    (hD_le_N : (unifPowUnit ϖ hϖ D : ∀ i, L i) • (prodIntegerOrder K L).toSubmodule ≤
      (dualOrderLattice hB M).toSubmodule.restrictScalars 𝒪[K])
    (hM'_le_OL : ((unifPowUnit ϖ hϖ D) • M).toSubmodule.restrictScalars 𝒪[K] ≤
      (prodIntegerOrder K L).toSubmodule)
    (hD_le_M' : (unifPowUnit ϖ hϖ D : ∀ i, L i) • (prodIntegerOrder K L).toSubmodule ≤
      ((unifPowUnit ϖ hϖ D) • M).toSubmodule.restrictScalars 𝒪[K]) :
    ∃ (Ψ : AddChar (∀ i, 𝒪[L i] ⧸ 𝓂[L i] ^ D) ℂ)
      (χ : ∀ i, AddChar (𝒪[L i] ⧸ 𝓂[L i] ^ D) ℂ),
      (∀ z, Ψ z = ∏ i : ι, χ i (z i)) ∧
      (∀ i, IsPrimitiveQuotientAddChar (L i) D (χ i)) ∧
      (∀ (S : Finset (∀ i, 𝒪[L i] ⧸ 𝓂[L i] ^ D)),
        (∀ y, y ∈ S ↔ y ∈ modImageD (K := K) (L := L) D
          (((unifPowUnit ϖ hϖ D) • M).toSubmodule.restrictScalars 𝒪[K])) →
        ∀ z, (z ∈ modImageD (K := K) (L := L) D
            ((dualOrderLattice hB M).toSubmodule.restrictScalars 𝒪[K]) →
              (∑ y ∈ S, Ψ (y * z)) = (S.card : ℂ)) ∧
          (z ∉ modImageD (K := K) (L := L) D
            ((dualOrderLattice hB M).toSubmodule.restrictScalars 𝒪[K]) →
              (∑ y ∈ S, Ψ (y * z)) = 0)) := by
  classical
  set OL := (prodIntegerOrder K L).toSubmodule
  set wD : (∀ i, L i)ˣ := unifPowUnit ϖ hϖ D
  set N := dualOrderLattice hB M
  set M' : OrderLattice K L Λ := wD • M
  set Nbar := modImageD (K := K) (L := L) D (N.toSubmodule.restrictScalars 𝒪[K])
  set M'bar := modImageD (K := K) (L := L) D (M'.toSubmodule.restrictScalars 𝒪[K])
  obtain ⟨πK, hπK⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let _ : Submodule.IsFullLattice K ((↑wD⁻¹ : ∀ i, L i) • OL) := isLattice_unit_smul wD⁻¹ OL
  obtain ⟨rK, hrK0, hrK_mem⟩ := Submodule.IsLattice.exists_ne_zero_forall_smul_mem K OL
    Submodule.IsFullLattice.span_eq_top (Submodule.IsLattice.fg K ((↑wD⁻¹ : ∀ i, L i) • OL))
  obtain ⟨b₀, uK, hrK_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hrK0 hπK
  let B : ℕ := max 1 b₀
  have hB_pos : 1 ≤ B := le_max_left _ _
  have hπB_mem_OL : ∀ z ∈ (↑wD⁻¹ : ∀ i, L i) • OL, (πK ^ B) • z ∈ OL := fun z hz ↦ by
    rw [show πK ^ B = rK * ((↑uK⁻¹ : 𝒪[K]) * πK ^ (B - b₀)) by
      rw [hrK_eq, mul_comm (uK : 𝒪[K]), mul_assoc, ← mul_assoc (uK : 𝒪[K]), Units.mul_inv, one_mul,
        ← pow_add, Nat.add_sub_of_le (le_max_right 1 b₀)], mul_comm, mul_smul]
    exact OL.smul_mem _ (hrK_mem z hz)
  have hℓ_OL : ∀ y ∈ OL, ℓ y ∈ (1 : Submodule 𝒪[K] K) := fun y hy ↦ by
    have h1 : (1 : ∀ i, L i) ∈ ℓ.mulBilinForm.dualSubmodule OL :=
      hOL_self.symm ▸ (prodIntegerOrder K L).one_mem
    simpa [LinearMap.mulBilinForm_apply] using h1 y hy
  have hα_mem : ∀ z : prodIntegerOrder K L,
      ∃ a : 𝒪[K], algebraMap 𝒪[K] K a =
        (πK ^ B : 𝒪[K]) • ℓ ((↑wD⁻¹ : ∀ i, L i) * z.val) := fun z ↦ by
    have hℓ_mem := hℓ_OL _ (hπB_mem_OL _ ⟨z.val, z.property, rfl⟩)
    rw [← IsScalarTower.algebraMap_smul K (πK ^ B), map_smul,
      IsScalarTower.algebraMap_smul K (πK ^ B)] at hℓ_mem
    exact Submodule.mem_one.mp hℓ_mem
  let α : prodIntegerOrder K L →+ 𝒪[K] :=
    { toFun := fun z ↦ (hα_mem z).choose
      map_zero' := FaithfulSMul.algebraMap_injective 𝒪[K] K (by rw [(hα_mem 0).choose_spec]; simp)
      map_add' := fun z₁ z₂ ↦ FaithfulSMul.algebraMap_injective 𝒪[K] K (by
        rw [map_add, (hα_mem (z₁ + z₂)).choose_spec, (hα_mem z₁).choose_spec,
          (hα_mem z₂).choose_spec]
        change (πK ^ B) • ℓ ((↑wD⁻¹ : ∀ i, L i) * (z₁.val + z₂.val)) = _
        rw [mul_add, map_add, smul_add]) }
  have hα_spec : ∀ z : prodIntegerOrder K L,
      algebraMap 𝒪[K] K (α z) = (πK ^ B : 𝒪[K]) • ℓ ((↑wD⁻¹ : ∀ i, L i) * z.val) :=
    fun z ↦ (hα_mem z).choose_spec
  have hα_smul : ∀ (r : 𝒪[K]) (z : prodIntegerOrder K L), α (r • z) = r * α z := fun r z ↦
    FaithfulSMul.algebraMap_injective 𝒪[K] K (by
      rw [map_mul (algebraMap 𝒪[K] K), hα_spec, hα_spec]
      change (πK ^ B) • ℓ ((↑wD⁻¹ : ∀ i, L i) * (r • z.val)) =
        algebraMap 𝒪[K] K r * ((πK ^ B) • ℓ ((↑wD⁻¹ : ∀ i, L i) * z.val))
      rw [mul_smul_comm, ← IsScalarTower.algebraMap_smul K r, map_smul,
        ← IsScalarTower.algebraMap_smul K (πK ^ B), ← IsScalarTower.algebraMap_smul K (πK ^ B),
        smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)
  have hα_in_mB : ∀ z : prodIntegerOrder K L,
      α z ∈ 𝓂[K] ^ B ↔ ℓ ((↑wD⁻¹ : ∀ i, L i) * z.val) ∈ (1 : Submodule 𝒪[K] K) := fun z ↦ by
    rw [hπK.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, Submodule.mem_one]
    have hπK0 : algebraMap 𝒪[K] K (πK ^ B) ≠ 0 := fun h ↦ pow_ne_zero B hπK.ne_zero (Subtype.ext h)
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, mul_left_cancel₀ hπK0 (by
      have h1 := congrArg (algebraMap 𝒪[K] K) ha
      rw [hα_spec, map_mul (algebraMap 𝒪[K] K), ← IsScalarTower.algebraMap_smul K (πK ^ B),
        smul_eq_mul] at h1
      exact h1.symm)⟩, fun ⟨a, ha⟩ ↦ ⟨a, FaithfulSMul.algebraMap_injective 𝒪[K] K (by
      rw [hα_spec, map_mul (algebraMap 𝒪[K] K), ← IsScalarTower.algebraMap_smul K (πK ^ B),
        smul_eq_mul, ha])⟩⟩
  obtain ⟨χK, hχK⟩ := exists_isPrimitiveQuotientAddChar (F := K) hB_pos
  have hΨ_ker : ∀ z₁ z₂ : prodIntegerOrder K L,
      redHomD (K := K) (L := L) D z₁ = redHomD (K := K) (L := L) D z₂ →
      χK (Ideal.Quotient.mk (𝓂[K] ^ B) (α z₁)) = χK (Ideal.Quotient.mk (𝓂[K] ^ B) (α z₂)) := by
    intro z₁ z₂ hred
    have hdiff : redHomD (K := K) (L := L) D (z₁ - z₂) = 0 := by rw [redHomD_sub, hred, sub_self]
    obtain ⟨y, hy, hyz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
      ((redHomD_eq_zero_iff ϖ hϖ D (z₁ - z₂)).mp hdiff)
    have hw_inv : (↑wD⁻¹ : ∀ i, L i) * (z₁ - z₂).val = y := by
      rw [← hyz, smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]
    rw [show Ideal.Quotient.mk (𝓂[K] ^ B) (α z₁) = Ideal.Quotient.mk (𝓂[K] ^ B) (α z₂) by
      rw [Ideal.Quotient.eq, ← map_sub]; exact (hα_in_mB (z₁ - z₂)).mpr (hw_inv ▸ hℓ_OL y hy)]
  let liftD : (∀ i, 𝒪[L i] ⧸ 𝓂[L i] ^ D) → prodIntegerOrder K L :=
    fun z ↦ (redHomD_surjective (K := K) (L := L) D z).choose
  have hliftD : ∀ z, redHomD (K := K) (L := L) D (liftD z) = z :=
    fun z ↦ (redHomD_surjective (K := K) (L := L) D z).choose_spec
  let Ψ : AddChar (∀ i, 𝒪[L i] ⧸ 𝓂[L i] ^ D) ℂ :=
    { toFun := fun z ↦ χK (Ideal.Quotient.mk (𝓂[K] ^ B) (α (liftD z))),
      map_zero_eq_one' := by
        rw [hΨ_ker _ _ ((hliftD 0).trans (redHomD_zero D).symm), map_zero, map_zero,
          χK.map_zero_eq_one],
      map_add_eq_mul' := fun z₁ z₂ ↦ by
        have hadd : redHomD (K := K) (L := L) D (liftD (z₁ + z₂)) =
            redHomD (K := K) (L := L) D (liftD z₁ + liftD z₂) := by
          rw [redHomD_add, hliftD, hliftD, hliftD]
        rw [hΨ_ker _ _ hadd, map_add, map_add, χK.map_add_eq_mul] }
  have hΨ_mk : ∀ a : prodIntegerOrder K L,
      Ψ (redHomD (K := K) (L := L) D a) = χK (Ideal.Quotient.mk (𝓂[K] ^ B) (α a)) := fun a ↦
    hΨ_ker _ _ (hliftD _)
  let χ : ∀ i, AddChar (𝒪[L i] ⧸ 𝓂[L i] ^ D) ℂ := fun i ↦
    { toFun := fun zi ↦ Ψ (Pi.single i zi), map_zero_eq_one' := by simp,
      map_add_eq_mul' := fun a b ↦ by rw [Pi.single_add, Ψ.map_add_eq_mul] }
  refine ⟨Ψ, χ, fun z ↦ ?_, fun i ↦ ?_, fun S hS z ↦ ?_⟩
  · conv_lhs => rw [show z = ∑ i : ι, Pi.single i (z i) by
      ext j; rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
        (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same]]
    exact AddChar.map_sum_eq_prod Ψ Finset.univ (fun i ↦ Pi.single i (z i))
  · by_contra hnot
    rw [isPrimitiveQuotientAddChar_iff] at hnot; push Not at hnot
    have hall : ∀ b : 𝒪[L i],
        ℓ (LinearMap.single K L i (((ϖ i : L i)⁻¹) * (b : L i))) ∈ (1 : Submodule 𝒪[K] K) := by
      intro b
      let aO : 𝒪[L i] := ϖ i ^ (D - 1) * b
      let zO : prodIntegerOrder K L := singleIntO i aO
      have hJ_triv : ∀ c ∈ Ideal.span ({α zO} : Set 𝒪[K]),
          χK (Ideal.Quotient.mk (𝓂[K] ^ B) c) = 1 := by
        intro c hc; obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hc
        rw [mul_comm, ← hα_smul r zO, ← hΨ_mk (r • zO), redHomD_smul_singleIntO]
        have hpow : ϖ i ^ (D - 1) ∈ 𝓂[L i] ^ (D - 1) :=
          Ideal.pow_mem_pow ((hϖ i).maximalIdeal_eq ▸ Ideal.mem_span_singleton_self (ϖ i)) _
        exact hnot _ (Ideal.mem_map_of_mem _
          (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hpow)))
      have hℓ_mem := (hα_in_mB zO).mp (((hχK.ideal_le_pow_iff hB_pos (Ideal.span {α zO})).mp
        hJ_triv) (Ideal.mem_span_singleton_self _))
      have hmul_eq : (↑wD⁻¹ : ∀ j, L j) * zO.val =
          LinearMap.single K L i (((ϖ i : L i)⁻¹) * (b : L i)) := _root_.funext fun j ↦ by
        by_cases hji : j = i
        · subst hji
          change ((ϖ j : L j) ^ D)⁻¹ * (if h : j = j then h ▸ (aO : L j) else 0) =
            LinearMap.single K L j (((ϖ j : L j)⁻¹) * (b : L j)) j
          simp only [↓reduceDIte, LinearMap.single_apply, Pi.single_eq_same]
          change ((ϖ j : L j) ^ D)⁻¹ * ((ϖ j : L j) ^ (D - 1) * (b : L j)) = _
          have hϖ0 : (ϖ j : L j) ≠ 0 := fun h ↦ (hϖ j).ne_zero (Subtype.ext h)
          rw [show (ϖ j : L j) ^ D = (ϖ j : L j) ^ (D - 1) * (ϖ j : L j) by
              rw [← pow_succ, Nat.sub_add_cancel hD],
            mul_inv, mul_comm ((ϖ j : L j) ^ (D - 1))⁻¹, mul_assoc, ← mul_assoc _ _ (b : L j),
            inv_mul_cancel₀ (pow_ne_zero _ hϖ0), one_mul]
        · change ((ϖ j : L j) ^ D)⁻¹ * (if h : j = i then h ▸ (aO : L i) else 0) =
            LinearMap.single K L i (((ϖ i : L i)⁻¹) * (b : L i)) j
          simp [hji]
      rwa [hmul_eq] at hℓ_mem
    have hinv_mem : (ϖ i : L i)⁻¹ ∈ integerSubmodule K (L i) := by
      rw [← hcoord_self i]; exact fun y hy ↦ hall ⟨y, hy⟩
    have h1_mem : (1 : 𝒪[L i]) ∈ 𝓂[L i] := by
      rw [(hϖ i).maximalIdeal_eq, Ideal.mem_span_singleton]
      exact ⟨⟨(ϖ i : L i)⁻¹, hinv_mem⟩, Subtype.ext <|
        (mul_inv_cancel₀ (fun h ↦ (hϖ i).ne_zero (Subtype.ext h))).symm⟩
    exact (maximalIdeal.isMaximal 𝒪[L i]).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
  · let _ : Fintype M'bar := Fintype.ofFinite M'bar
    have hmem_Nbar := mem_modImageD_iff ϖ hϖ D hD_le_N
    have hmem_M'bar := mem_modImageD_iff ϖ hϖ D hD_le_M'
    let φz : AddChar M'bar ℂ :=
      { toFun := fun y ↦ Ψ (y.val * z), map_zero_eq_one' := by simp,
        map_add_eq_mul' := fun y₁ y₂ ↦ by rw [AddSubgroup.coe_add, add_mul, Ψ.map_add_eq_mul] }
    have htriv : φz = 0 ↔ z ∈ Nbar := by
      obtain ⟨a, rfl⟩ := redHomD_surjective (K := K) (L := L) D z
      rw [hmem_Nbar a, DFunLike.ext_iff]
      refine ⟨fun h ↦ (mem_dualOrderLattice_iff hB M).mpr fun m hm ↦ ?_, fun haN ⟨y, hy⟩ ↦ ?_⟩
      · have hbm : (wD : ∀ i, L i) * m ∈ M'.toSubmodule := by
          rw [mem_smul_orderLattice_iff]; simpa [← mul_assoc] using hm
        let b : prodIntegerOrder K L := ⟨(wD : ∀ i, L i) * m, hM'_le_OL hbm⟩
        have hJ_triv : ∀ c ∈ Ideal.span ({α (b * a)} : Set 𝒪[K]),
            χK (Ideal.Quotient.mk (𝓂[K] ^ B) c) = 1 := by
          intro c hc; obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hc
          rw [mul_comm, ← hα_smul r (b * a), ← smul_mul_assoc, ← hΨ_mk ((r • b) * a), redHomD_mul]
          exact h ⟨redHomD (K := K) (L := L) D (r • b),
            (hmem_M'bar (r • b)).mpr ((M'.toSubmodule.restrictScalars 𝒪[K]).smul_mem r hbm)⟩
        have hℓ_mem := (hα_in_mB (b * a)).mp (((hχK.ideal_le_pow_iff hB_pos
          (Ideal.span {α (b * a)})).mp hJ_triv) (Ideal.mem_span_singleton_self _))
        have hba : (↑wD⁻¹ : ∀ i, L i) * (b * a).val = a.val * m := by
          change (↑wD⁻¹ : ∀ i, L i) * (((wD : ∀ i, L i) * m) * a.val) = a.val * m
          rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_comm]
        rwa [hba] at hℓ_mem
      · obtain ⟨b, rfl⟩ := redHomD_surjective (K := K) (L := L) D y
        have hmM : (↑wD⁻¹ : ∀ i, L i) * b.val ∈ M.toSubmodule := (hmem_M'bar b).mp hy
        change Ψ (redHomD (K := K) (L := L) D b * redHomD (K := K) (L := L) D a) = 1
        rw [← redHomD_mul, hΨ_mk]
        have hα_mB : α (b * a) ∈ 𝓂[K] ^ B := by
          rw [hα_in_mB, show (↑wD⁻¹ : ∀ i, L i) * (b * a).val =
              a.val * ((↑wD⁻¹ : ∀ i, L i) * b.val) by
            change (↑wD⁻¹ : ∀ i, L i) * (b.val * a.val) =
              a.val * ((↑wD⁻¹ : ∀ i, L i) * b.val)
            ring]
          exact haN _ hmM
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hα_mB, χK.map_zero_eq_one]
    have hS_sum : (∑ y ∈ S, Ψ (y * z)) = ∑ y : M'bar, φz y :=
      Finset.sum_subtype S hS fun y ↦ Ψ (y * z)
    have hS_card : S.card = Fintype.card M'bar := by
      simpa using (Finset.sum_subtype S hS fun _ ↦ (1 : ℕ))
    have hchar := AddChar.sum_eq_ite φz
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · rw [hS_sum, hS_card, hchar]; simp only [htriv.mpr hz, ↓reduceIte]
    · rw [hS_sum, hchar]; simp only [show φz ≠ 0 from fun h ↦ hz (htriv.mp h), ↓reduceIte]

private lemma card_filter_modImageD_eq [Finite ι]
    (ϖ : ∀ i, 𝒪[L i]) (hϖ : ∀ i, Irreducible (ϖ i)) (D : ℕ)
    (W : Submodule 𝒪[K] (∀ i, L i)) [Submodule.IsFullLattice K W]
    (hW_le : W ≤ (prodIntegerOrder K L).toSubmodule)
    (hD_le : (unifPowUnit ϖ hϖ D : ∀ i, L i) • (prodIntegerOrder K L).toSubmodule ≤ W)
    (S : Finset (∀ i, 𝒪[L i] ⧸ 𝓂[L i] ^ D))
    (hS : ∀ y, y ∈ S ↔ y ∈ modImageD (K := K) (L := L) D W) :
    (S.card : ℂ) = (Nat.card 𝓀[K] : ℂ) ^
      relLatticeExp K W ((unifPowUnit ϖ hϖ D : ∀ i, L i) • (prodIntegerOrder K L).toSubmodule) := by
  classical
  set Wbar := modImageD (K := K) (L := L) D W
  let _ : Fintype Wbar := Fintype.ofFinite Wbar
  have hSc : S.card = Fintype.card Wbar := by
    simpa using (Finset.sum_subtype S hS fun _ ↦ (1 : ℕ))
  let inc : W →+ (∀ i, 𝒪[L i] ⧸ 𝓂[L i] ^ D) :=
    { toFun := fun y ↦ redHomD (K := K) (L := L) D ⟨y.val, hW_le y.property⟩,
      map_zero' := redHomD_zero D,
      map_add' := fun a b ↦
        redHomD_add D ⟨a.val, hW_le a.property⟩ ⟨b.val, hW_le b.property⟩ }
  have hmem_Wbar := mem_modImageD_iff ϖ hϖ D hD_le
  have hker : inc.ker = (((unifPowUnit ϖ hϖ D : ∀ i, L i) •
      (prodIntegerOrder K L).toSubmodule).submoduleOf W).toAddSubgroup :=
    AddSubgroup.ext fun y ↦ by
      rw [AddMonoidHom.mem_ker]
      exact redHomD_eq_zero_iff ϖ hϖ D ⟨y.val, hW_le y.property⟩
  have hran : inc.range = Wbar :=
    AddSubgroup.ext fun z ↦
      ⟨fun ⟨y, hy⟩ ↦ hy ▸ (hmem_Wbar ⟨y.val, hW_le y.property⟩).mpr y.property,
        fun hz ↦ by
          obtain ⟨b, rfl⟩ := redHomD_surjective (K := K) (L := L) D z
          exact ⟨⟨b.val, (hmem_Wbar b).mp hz⟩, rfl⟩⟩
  let eqv := ((QuotientAddGroup.quotientAddEquivOfEq hker).symm.toEquiv.trans
    (QuotientAddGroup.quotientKerEquivRange inc).toEquiv).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [hran])
  have hcard_eq : S.card = Nat.card
      (W ⧸ ((unifPowUnit ϖ hϖ D : ∀ i, L i) • (prodIntegerOrder K L).toSubmodule).submoduleOf W) :=
    by rw [hSc, ← Nat.card_eq_fintype_card, ← Nat.card_congr eqv]
       exact Nat.card_congr (Quotient.congr (Equiv.refl _) fun _ _ ↦ Iff.rfl)
  let _ : Submodule.IsFullLattice K
      ((unifPowUnit ϖ hϖ D : ∀ i, L i) • (prodIntegerOrder K L).toSubmodule) :=
    isLattice_unit_smul (unifPowUnit ϖ hϖ D) (prodIntegerOrder K L).toSubmodule
  rw [hcard_eq, natCard_quotient_eq_pow_sublatticeExp hD_le, Nat.cast_pow, ← zpow_natCast,
    ← relLatticeExp_of_le hD_le]

private lemma laurent_feq_coeff {qC x : ℂ} (hqC0 : qC ≠ 0) (hx : x ≠ 0) (n Fsum : ℕ)
    (k₁ : ℤ) (dval sumM' : ℂ) :
    (qC * x ^ 2) ^ n * (((qC * x)⁻¹) ^ (2 * (n : ℤ) - k₁ - (Fsum : ℤ)) / dval * sumM') =
      x ^ k₁ / dval * (qC ^ (k₁ - (n : ℤ)) * (qC * x) ^ Fsum * sumM') := by
  have h1 : (qC * x ^ 2) ^ n * ((qC * x)⁻¹) ^ (2 * (n : ℤ) - k₁ - (Fsum : ℤ)) =
      x ^ k₁ * (qC ^ (k₁ - (n : ℤ)) * (qC * x) ^ Fsum) := by
    have ha : (qC * x ^ 2) ^ n = qC ^ (n : ℤ) * x ^ ((2 * n : ℕ) : ℤ) := by
      rw [mul_pow, ← pow_mul, zpow_natCast, zpow_natCast]
    have hb : ((qC * x)⁻¹) ^ (2 * (n : ℤ) - k₁ - (Fsum : ℤ)) =
        qC ^ (k₁ + (Fsum : ℤ) - 2 * (n : ℤ)) * x ^ (k₁ + (Fsum : ℤ) - 2 * (n : ℤ)) := by
      rw [inv_zpow, ← zpow_neg,
        show -(2 * (n : ℤ) - k₁ - (Fsum : ℤ)) = k₁ + (Fsum : ℤ) - 2 * (n : ℤ) by ring, mul_zpow]
    have hc : (qC * x) ^ Fsum = qC ^ (Fsum : ℤ) * x ^ (Fsum : ℤ) := by
      rw [mul_pow, zpow_natCast, zpow_natCast]
    have hd : qC ^ (n : ℤ) * qC ^ (k₁ + (Fsum : ℤ) - 2 * (n : ℤ)) =
        qC ^ (k₁ - (n : ℤ)) * qC ^ (Fsum : ℤ) := by
      rw [← zpow_add₀ hqC0, ← zpow_add₀ hqC0]; exact congrArg (qC ^ ·) (by ring)
    have he : x ^ ((2 * n : ℕ) : ℤ) * x ^ (k₁ + (Fsum : ℤ) - 2 * (n : ℤ)) =
        x ^ k₁ * x ^ (Fsum : ℤ) := by
      rw [← zpow_add₀ hx, ← zpow_add₀ hx]; exact congrArg (x ^ ·) (by push_cast; ring)
    rw [ha, hb, hc]; linear_combination
      (x ^ ((2 * n : ℕ) : ℤ) * x ^ (k₁ + (Fsum : ℤ) - 2 * (n : ℤ))) * hd +
        (qC ^ (k₁ - (n : ℤ)) * qC ^ (Fsum : ℤ)) * he
  linear_combination sumM' / dval * h1

private lemma eval₂_shiftScale_sum_prod {α ι : Type*} [Fintype ι] (x : ℂˣ) (k : ℤ) (d : ℕ)
    (S : Finset α) (f : α → ι → ℤ[X]) :
    LaurentPolynomial.eval₂ (algebraMap ℚ ℂ) x
        (LaurentPolynomial.shiftScale k d (∑ z ∈ S, ∏ i : ι, f z i)) =
      (x : ℂ) ^ k / (d : ℂ) * ∑ z ∈ S, ∏ i : ι, Polynomial.aeval (x : ℂ) (f z i) := by
  rw [LaurentPolynomial.eval₂_shiftScale, map_sum (Polynomial.aeval (x : ℂ))]
  exact congrArg (_ * ·)
    (Finset.sum_congr rfl fun _ _ ↦ map_prod (Polynomial.aeval (x : ℂ) : ℤ[X] →ₐ[ℤ] ℂ) _ _)

private lemma double_sum_finiteTateKernel_eq [Fintype ι] {D : ℕ} (hD : 1 ≤ D)
    {Nbar : AddSubgroup (∀ i, 𝒪[L i] ⧸ 𝓂[L i] ^ D)}
    (SN SM' : Finset (∀ i, 𝒪[L i] ⧸ 𝓂[L i] ^ D)) (hSN : ∀ z, z ∈ SN ↔ z ∈ Nbar)
    (Ψ : AddChar (∀ i, 𝒪[L i] ⧸ 𝓂[L i] ^ D) ℂ)
    (χ : ∀ i, AddChar (𝒪[L i] ⧸ 𝓂[L i] ^ D) ℂ) (hΨ_prod : ∀ z, Ψ z = ∏ i : ι, χ i (z i))
    (hχ_prim : ∀ i, IsPrimitiveQuotientAddChar (L i) D (χ i))
    (horth : ∀ z, (z ∈ Nbar → (∑ y ∈ SM', Ψ (y * z)) = (SM'.card : ℂ)) ∧
      (z ∉ Nbar → (∑ y ∈ SM', Ψ (y * z)) = 0))
    {x : ℂ} (hx : x ≠ 0) :
    (SM'.card : ℂ) *
        (∑ z ∈ SN, ∏ i : ι, Polynomial.aeval x (finiteTateKernel K (L i) D (z i))) =
      ((Nat.card 𝓀[K] : ℂ) * x) ^ (D * ∑ i : ι, TauCeti.inertiaDegree K (L i)) *
        ∑ y ∈ SM', ∏ i : ι,
          Polynomial.aeval (((Nat.card 𝓀[K] : ℂ) * x)⁻¹) (finiteTateKernel K (L i) D (y i)) := by
  classical
  have hway1 : (∑ y ∈ SM', ∑ z : ∀ i, 𝒪[L i] ⧸ 𝓂[L i] ^ D,
        (∏ i : ι, Polynomial.aeval x (finiteTateKernel K (L i) D (z i))) * Ψ (y * z)) =
      (SM'.card : ℂ) *
        ∑ z ∈ SN, ∏ i : ι, Polynomial.aeval x (finiteTateKernel K (L i) D (z i)) := by
    have hSN_eq : SN = Finset.univ.filter (· ∈ Nbar) := by ext z; simp [hSN z]
    rw [Finset.sum_comm, hSN_eq]
    refine (?_ : _ = ∑ z ∈ Finset.univ.filter (· ∈ Nbar), (SM'.card : ℂ) *
      ∏ i : ι, Polynomial.aeval x (finiteTateKernel K (L i) D (z i))).trans
      (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.mul_sum]
    by_cases hz : z ∈ Nbar
    · rw [(horth z).1 hz, mul_comm]; simp only [hz, ↓reduceIte]
    · rw [(horth z).2 hz, mul_zero]; simp only [hz, ↓reduceIte]
  have hway2 : (∑ y ∈ SM', ∑ z : ∀ i, 𝒪[L i] ⧸ 𝓂[L i] ^ D,
        (∏ i : ι, Polynomial.aeval x (finiteTateKernel K (L i) D (z i))) * Ψ (y * z)) =
      ((Nat.card 𝓀[K] : ℂ) * x) ^ (D * ∑ i : ι, TauCeti.inertiaDegree K (L i)) *
        ∑ y ∈ SM', ∏ i : ι,
          Polynomial.aeval (((Nat.card 𝓀[K] : ℂ) * x)⁻¹) (finiteTateKernel K (L i) D (y i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hinner : (∑ z : ∀ i, 𝒪[L i] ⧸ 𝓂[L i] ^ D,
          (∏ i : ι, Polynomial.aeval x (finiteTateKernel K (L i) D (z i))) * Ψ (y * z)) =
        ∏ i : ι, ∑ zi : 𝒪[L i] ⧸ 𝓂[L i] ^ D,
          Polynomial.aeval x (finiteTateKernel K (L i) D zi) * χ i (y i * zi) := by
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [hΨ_prod (y * z), ← Finset.prod_mul_distrib]; rfl
    rw [hinner, Finset.prod_congr rfl fun i _ ↦
      sum_aeval_finiteTateKernel_mul_addChar hD (hχ_prim i) (y i) hx, Finset.prod_mul_distrib]
    congr 1
    have hpow : ∀ i : ι,
        ((Nat.card 𝓀[L i] : ℂ) * x ^ TauCeti.inertiaDegree K (L i)) ^ D =
          ((Nat.card 𝓀[K] : ℂ) * x) ^ (D * TauCeti.inertiaDegree K (L i)) := fun i ↦ by
      rw [TauCeti.natCard_residueField K (L i), Nat.cast_pow, ← mul_pow, ← pow_mul, Nat.mul_comm]
    rw [Finset.prod_congr rfl fun i _ ↦ hpow i, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  exact hway1.symm.trans hway2

/-- **Local Fourier functional equation on homothety fibers:** for each homothety class
$\mathcal{C} \in \mathcal{H}(\Lambda)$ under a self-dual pairing $\ell$ with
$e(\Lambda^{\vee_\ell}, \mathcal{O}_L) = n$, rational Laurent polynomials $P_{\mathcal{C}},
P_{\mathcal{C}^\vee} \in \mathbb{Q}[T; T^{-1}]$ evaluate the Euler-cleared fiber series and
satisfy $(q x^2)^n \mathrm{ev}_{(q x)^{-1}}(P_{\mathcal{C}^\vee}) = \mathrm{ev}_x(P_{\mathcal{C}})$
($x \in \mathbb{C}^\times$). -/
theorem exists_homothetyFiber_laurent_and_dual_eq [Fintype ι] [DecidableEq ι]
    (Λ : Subalgebra 𝒪[K] (∀ i, L i)) [Submodule.IsFullLattice K Λ.toSubmodule]
    {ℓ : (∀ i, L i) →ₗ[K] K} (hB : ℓ.mulBilinForm.Nondegenerate)
    (hOL_self : ℓ.mulBilinForm.dualSubmodule (prodIntegerOrder K L).toSubmodule =
      (prodIntegerOrder K L).toSubmodule)
    (hcoord_self : ∀ i : ι,
      (ℓ.comp (LinearMap.single K L i)).mulBilinForm.dualSubmodule (integerSubmodule K (L i)) =
        integerSubmodule K (L i))
    {n : ℕ}
    (hn : relLatticeExp K ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K])
      (prodIntegerOrder K L).toSubmodule = (n : ℤ))
    (C : HomothetyClass K L Λ) :
    ∃ P₁ P₂ : ℚ[T;T⁻¹],
      (∀ s : ℂ, 0 < s.re →
        Summable (fun J : homothetyFiber K L Λ hB C ↦
          ((Nat.card (Subalgebra.dualOrderSubmodule ℓ Λ ⧸ J.val.val) : ℂ) ^ s)⁻¹) ∧
        (∏ i : ι, (1 - ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ TauCeti.inertiaDegree K (L i))) *
            homothetyFiberZeta K L Λ hB C s =
          LaurentPolynomial.eval₂ (algebraMap ℚ ℂ)
            (Units.mk0 ((Nat.card 𝓀[K] : ℂ) ^ (-s))
              (Complex.cpow_ne_zero_iff.mpr
                (Or.inl (Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[K])).ne'))))
            P₁) ∧
      (∀ s : ℂ, 0 < s.re →
        Summable (fun J : homothetyFiber K L Λ hB (dualHomothetyEquiv hB C) ↦
          ((Nat.card (Subalgebra.dualOrderSubmodule ℓ Λ ⧸ J.val.val) : ℂ) ^ s)⁻¹) ∧
        (∏ i : ι, (1 - ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ TauCeti.inertiaDegree K (L i))) *
            homothetyFiberZeta K L Λ hB (dualHomothetyEquiv hB C) s =
          LaurentPolynomial.eval₂ (algebraMap ℚ ℂ)
            (Units.mk0 ((Nat.card 𝓀[K] : ℂ) ^ (-s))
              (Complex.cpow_ne_zero_iff.mpr
                (Or.inl (Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[K])).ne'))))
            P₂) ∧
      (∀ x : ℂˣ,
        ((Nat.card 𝓀[K] : ℂ) * (x : ℂ) ^ 2) ^ n *
            LaurentPolynomial.eval₂ (algebraMap ℚ ℂ)
              ((Units.mk0 (Nat.card 𝓀[K] : ℂ)
                (Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[K])).ne') * x)⁻¹)
              P₂ =
          LaurentPolynomial.eval₂ (algebraMap ℚ ℂ) x P₁) := by
  classical
  set OL := (prodIntegerOrder K L).toSubmodule
  obtain ⟨M, hMC, hN_le⟩ := exists_rep_dualOrderLattice_le_prodIntegerOrder (K := K) (L := L) hB C
  choose ϖ hϖ using fun i ↦ IsDiscreteValuationRing.exists_irreducible 𝒪[L i]
  obtain ⟨D, hD, hD_le_N, hD_stab⟩ := exists_admissible_depth hB M ϖ hϖ
  set wD : (∀ i, L i)ˣ := unifPowUnit ϖ hϖ D
  set N := dualOrderLattice hB M
  set M_tilde : OrderLattice K L Λ := wD⁻¹ • N
  set M' : OrderLattice K L Λ := wD • M
  have hMtilde_dual : dualOrderLattice hB M_tilde = M' := by simp [M_tilde, M', N]
  have hMtilde_class : Quotient.mk'' M_tilde = dualHomothetyEquiv hB C :=
    (Quotient.sound (s := MulAction.orbitRel (∀ i, L i)ˣ (OrderLattice K L Λ)) ⟨wD⁻¹, rfl⟩).trans
      (by rw [← hMC]; rfl)
  have hsymm : ℓ.mulBilinForm.IsSymm :=
    (LinearMap.isSymm_mulBilinForm_iff ℓ).mpr fun a b ↦ congrArg ℓ (mul_comm a b)
  have hOL_le_M : OL ≤ M.toSubmodule.restrictScalars 𝒪[K] := by
    have h1 : ℓ.mulBilinForm.dualSubmodule OL ≤
        ℓ.mulBilinForm.dualSubmodule ((dualOrderLattice hB M).toSubmodule.restrictScalars 𝒪[K]) :=
      fun x hx y hy ↦ hx y (hN_le hy)
    rwa [hOL_self, restrictScalars_dualOrderLattice,
      Submodule.dualSubmodule_dualSubmodule_of_isSymm hB hsymm] at h1
  have hM'_le_OL : M'.toSubmodule.restrictScalars 𝒪[K] ≤ OL := by
    have h1 : ℓ.mulBilinForm.dualSubmodule
          ((dualOrderLattice hB M).toSubmodule.restrictScalars 𝒪[K]) ≤
        ℓ.mulBilinForm.dualSubmodule ((wD : ∀ i, L i) • OL) := fun x hx y hy ↦ hx y (hD_le_N hy)
    rw [restrictScalars_dualOrderLattice, Submodule.dualSubmodule_dualSubmodule_of_isSymm hB hsymm,
      LinearMap.dualSubmodule_mulBilinForm_smul, hOL_self] at h1
    intro x hx; rw [restrictScalars_smul_orderLattice] at hx
    obtain ⟨m, hm, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    obtain ⟨y, hy, hym⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (h1 hm)
    exact (by rw [← hym, smul_eq_mul, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul] :
      (wD : ∀ i, L i) • m = y) ▸ hy
  have hD_le_M' : (wD : ∀ i, L i) • OL ≤ M'.toSubmodule.restrictScalars 𝒪[K] := by
    rw [restrictScalars_smul_orderLattice]; rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hOL_le_M hx, rfl⟩
  have hD_stab_tilde : ∀ a ∈ (wD : ∀ i, L i) • OL,
      ∀ m ∈ M_tilde.toSubmodule, a * m ∈ M_tilde.toSubmodule := fun a ha m hm ↦ by
    rw [mem_smul_orderLattice_iff, inv_inv, mem_dualOrderLattice_iff] at hm ⊢
    exact fun y hy ↦ by
      rw [show (wD : ∀ i, L i) * (a * m) * y = (wD : ∀ i, L i) * m * (a * y) by ring]
      exact hm (a * y) (hD_stab a ha y hy)
  set Nbar := modImageD (K := K) (L := L) D (N.toSubmodule.restrictScalars 𝒪[K])
  set M'bar := modImageD (K := K) (L := L) D (M'.toSubmodule.restrictScalars 𝒪[K])
  set SN : Finset (∀ i, 𝒪[L i] ⧸ 𝓂[L i] ^ D) := Finset.univ.filter (· ∈ Nbar)
  set SM' : Finset (∀ i, 𝒪[L i] ⧸ 𝓂[L i] ^ D) := Finset.univ.filter (· ∈ M'bar)
  have hSN : ∀ z, z ∈ SN ↔ z ∈ Nbar := fun z ↦ by simp [SN]
  have hSM' : ∀ y, y ∈ SM' ↔ y ∈ M'bar := fun y ↦ by simp [SM']
  have hEval₁ := (eval_homothetyFiber_as_laurent hB M hMC ϖ hϖ hD hN_le hD_le_N hD_stab).2 SN hSN
  have hEval₂ := (eval_homothetyFiber_as_laurent hB M_tilde hMtilde_class ϖ hϖ hD
    (hMtilde_dual.symm ▸ hM'_le_OL) (hMtilde_dual.symm ▸ hD_le_M') hD_stab_tilde).2 SM'
    (fun y ↦ hMtilde_dual ▸ hSM' y)
  set stabO₁ := (MulAction.stabilizer (∀ i, L i)ˣ M).comap prodUnitEmbed
  set stabO₂ := (MulAction.stabilizer (∀ i, L i)ˣ M_tilde).comap prodUnitEmbed
  have hd_eq : Nat.card (stabO₁ ⧸ (prodPrincipalUnits (L := L) D).subgroupOf stabO₁) =
      Nat.card (stabO₂ ⧸ (prodPrincipalUnits (L := L) D).subgroupOf stabO₂) := by
    have hst : stabO₁ = stabO₂ := by
      dsimp [stabO₁, stabO₂, M_tilde, N]
      rw [stabilizer_smul_orderLattice, stabilizer_dualOrderLattice]
    rw [hst]
  set d₁ := Nat.card (stabO₁ ⧸ (prodPrincipalUnits (L := L) D).subgroupOf stabO₁)
  set k₁ : ℤ := relLatticeExp K ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K])
    (M.toSubmodule.restrictScalars 𝒪[K])
  set k₂ : ℤ := relLatticeExp K ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K])
    (M_tilde.toSubmodule.restrictScalars 𝒪[K])
  obtain ⟨Ψ, χ, hΨ_prod, hχ_prim, horth_fn⟩ :=
    exists_product_addChar_orth hB hOL_self hcoord_self M ϖ hϖ hD hD_le_N hM'_le_OL hD_le_M'
  refine ⟨_, _, hEval₁, hEval₂, fun x ↦ ?_⟩
  let _ : Submodule.IsFullLattice K ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K]) :=
    Submodule.isLattice_dualSubmodule hB Λ.toSubmodule
  have hSM'_card : (SM'.card : ℂ) = (Nat.card 𝓀[K] : ℂ) ^ ((n : ℤ) - k₁) := by
    rw [card_filter_modImageD_eq ϖ hϖ D (M'.toSubmodule.restrictScalars 𝒪[K])
        hM'_le_OL hD_le_M' SM' hSM', restrictScalars_smul_orderLattice, relLatticeExp_unit_smul wD,
      relLatticeExp_add (M.toSubmodule.restrictScalars 𝒪[K])
        ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K]) OL,
      relLatticeExp_swap ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K])
        (M.toSubmodule.restrictScalars 𝒪[K]), hn]
    exact congrArg ((Nat.card 𝓀[K] : ℂ) ^ ·) (by ring : -k₁ + (n : ℤ) = (n : ℤ) - k₁)
  have hk₂_eq : k₂ = 2 * (n : ℤ) - k₁ - ↑(D * ∑ i : ι, TauCeti.inertiaDegree K (L i)) := by
    have h1 : relLatticeExp K OL (N.toSubmodule.restrictScalars 𝒪[K]) = (n : ℤ) - k₁ := by
      have hd := relLatticeExp_dualSubmodule hB (M.toSubmodule.restrictScalars 𝒪[K]) OL
      rw [hOL_self, ← restrictScalars_dualOrderLattice hB M] at hd
      rw [hd, relLatticeExp_add (M.toSubmodule.restrictScalars 𝒪[K])
          ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K]) OL,
        relLatticeExp_swap ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K])
          (M.toSubmodule.restrictScalars 𝒪[K]), hn]
      ring
    have h2 : relLatticeExp K (N.toSubmodule.restrictScalars 𝒪[K])
        (M_tilde.toSubmodule.restrictScalars 𝒪[K]) =
        -↑(D * ∑ i : ι, TauCeti.inertiaDegree K (L i)) := by
      have hsm : (wD : ∀ i, L i) • (M_tilde.toSubmodule.restrictScalars 𝒪[K]) =
          N.toSubmodule.restrictScalars 𝒪[K] := by
        rw [← restrictScalars_smul_orderLattice]; simp [M_tilde]
      rw [relLatticeExp_swap, ← hsm, relLatticeExp_self_unit_smul (K := K) (L := L)
        (M_tilde.toSubmodule.restrictScalars 𝒪[K]) wD (unifPowUnit_mem_prodIntegerOrder ϖ hϖ D)]
      congr 2; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq : (⟨(wD : ∀ j, L j) i,
            unifPowUnit_mem_prodIntegerOrder (K := K) ϖ hϖ D i⟩ : 𝒪[L i]) = ϖ i ^ D :=
        Subtype.ext (by simp [wD, unifPowUnit])
      rw [heq, (hϖ i).addVal_pow, ENat.toNat_natCast, mul_comm]
    exact (relLatticeExp_add ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K])
      OL (M_tilde.toSubmodule.restrictScalars 𝒪[K])).trans
      (by rw [relLatticeExp_add OL (N.toSubmodule.restrictScalars 𝒪[K])
        (M_tilde.toSubmodule.restrictScalars 𝒪[K]), hn, h1, h2]; ring)
  set qC : ℂ := (Nat.card 𝓀[K] : ℂ)
  have hqC0 : qC ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[K])).ne'
  have hdouble := double_sum_finiteTateKernel_eq (K := K) (L := L) hD SN SM' hSN Ψ χ hΨ_prod
    hχ_prim (horth_fn SM' hSM') x.ne_zero
  rw [hSM'_card] at hdouble
  have hinv_u : ((Units.mk0 (Nat.card 𝓀[K] : ℂ)
        (Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[K])).ne') * x)⁻¹ : ℂˣ) =
      Units.mk0 ((qC * (x : ℂ))⁻¹) (inv_ne_zero (mul_ne_zero hqC0 x.ne_zero)) :=
    Units.ext (by simp [qC])
  rw [hinv_u, eval₂_shiftScale_sum_prod, eval₂_shiftScale_sum_prod, ← hd_eq]
  set sumN : ℂ := ∑ z ∈ SN, ∏ i : ι, Polynomial.aeval (x : ℂ) (finiteTateKernel K (L i) D (z i))
  set sumM' : ℂ := ∑ y ∈ SM',
    ∏ i : ι, Polynomial.aeval ((qC * (x : ℂ))⁻¹) (finiteTateKernel K (L i) D (y i))
  set Fsum : ℕ := D * ∑ i : ι, TauCeti.inertiaDegree K (L i)
  have hq_inv : qC ^ (k₁ - (n : ℤ)) * qC ^ ((n : ℤ) - k₁) = 1 := by
    rw [← zpow_add₀ hqC0, show k₁ - (n : ℤ) + ((n : ℤ) - k₁) = 0 by ring, zpow_zero]
  have hsumN_sol : sumN = qC ^ (k₁ - (n : ℤ)) * (qC * (x : ℂ)) ^ Fsum * sumM' := by
    calc sumN = (qC ^ (k₁ - (n : ℤ)) * qC ^ ((n : ℤ) - k₁)) * sumN := by rw [hq_inv, one_mul]
      _ = qC ^ (k₁ - (n : ℤ)) * (qC * (x : ℂ)) ^ Fsum * sumM' := by rw [mul_assoc, hdouble]; ring
  rw [hsumN_sol, hk₂_eq]
  exact laurent_feq_coeff hqC0 x.ne_zero n Fsum k₁ (d₁ : ℂ) sumM'

/-- **Global Laurent rationality and functional equation for $\zeta_{\Lambda,
\Lambda^{\vee_\ell}}(s)$:** summing over $\mathcal{H}(\Lambda)$ yields $P_L \in \mathbb{Q}[T;
T^{-1}]$ evaluating $(\prod_i (1 - q^{-f_i s})) \zeta_{\Lambda, \Lambda^{\vee_\ell}}(s)$
($\mathrm{Re}(s) > 0$) with $(q x^2)^n \mathrm{ev}_{(q x)^{-1}}(P_L) = \mathrm{ev}_x(P_L)$
($x \in \mathbb{C}^\times$). -/
theorem exists_submoduleZeta_laurent_and_functional_eq [Fintype ι] [DecidableEq ι]
    {Λ : Subalgebra 𝒪[K] (∀ i, L i)} (hΛ_le : Λ ≤ prodIntegerOrder K L)
    [Submodule.IsFullLattice K Λ.toSubmodule] {ℓ : (∀ i, L i) →ₗ[K] K}
    (hB : ℓ.mulBilinForm.Nondegenerate)
    (hOL_self : ℓ.mulBilinForm.dualSubmodule (prodIntegerOrder K L).toSubmodule =
      (prodIntegerOrder K L).toSubmodule)
    (hcoord_self : ∀ i : ι,
      (ℓ.comp (LinearMap.single K L i)).mulBilinForm.dualSubmodule (integerSubmodule K (L i)) =
        integerSubmodule K (L i))
    {n : ℕ}
    (hn : relLatticeExp K ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K])
      (prodIntegerOrder K L).toSubmodule = (n : ℤ)) :
    ∃ P : ℚ[T;T⁻¹],
      (∀ s : ℂ, 0 < s.re →
        Summable (fun J : Submodule.finiteIndexSubmodules Λ (Subalgebra.dualOrderSubmodule ℓ Λ) ↦
          ((Nat.card (Subalgebra.dualOrderSubmodule ℓ Λ ⧸ J.val) : ℂ) ^ s)⁻¹)) ∧
      (∀ s : ℂ, 0 < s.re →
        (∏ i : ι, (1 - ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ TauCeti.inertiaDegree K (L i))) *
            Submodule.submoduleZeta Λ (Subalgebra.dualOrderSubmodule ℓ Λ) s =
          LaurentPolynomial.eval₂ (algebraMap ℚ ℂ)
            (Units.mk0 ((Nat.card 𝓀[K] : ℂ) ^ (-s))
              (Complex.cpow_ne_zero_iff.mpr
                (Or.inl (Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[K])).ne'))))
            P) ∧
      (∀ x : ℂˣ,
        ((Nat.card 𝓀[K] : ℂ) * (x : ℂ) ^ 2) ^ n *
            LaurentPolynomial.eval₂ (algebraMap ℚ ℂ)
              ((Units.mk0 (Nat.card 𝓀[K] : ℂ)
                (Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[K])).ne') * x)⁻¹)
              P =
          LaurentPolynomial.eval₂ (algebraMap ℚ ℂ) x P) := by
  classical
  have hfinH : Finite (HomothetyClass K L Λ) := finite_homothetyClass hΛ_le
  let _ : Fintype (HomothetyClass K L Λ) := Fintype.ofFinite _
  choose P₁ P₂ hP₁ hP₂ hfeq using
    fun C ↦ exists_homothetyFiber_laurent_and_dual_eq Λ hB hOL_self hcoord_self hn C
  have hP₂_eq : ∀ C, P₂ C = P₁ (dualHomothetyEquiv hB C) := fun C ↦
    LaurentPolynomial.eq_of_eval₂_pow_inv (Finite.one_lt_card (α := 𝓀[K])) fun m _ u hu ↦ by
      have hm_re : 0 < (m : ℂ).re := by simp; omega
      have hu_eq : u = Units.mk0 ((Nat.card 𝓀[K] : ℂ) ^ (-(m : ℂ)))
          (Complex.cpow_ne_zero_iff.mpr
            (Or.inl (Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[K])).ne'))) := Units.ext hu
      rw [hu_eq, ← (hP₂ C (m : ℂ) hm_re).2, (hP₁ (dualHomothetyEquiv hB C) (m : ℂ) hm_re).2]
  let Ptot : ℚ[T;T⁻¹] := ∑ C : HomothetyClass K L Λ, P₁ C
  let _ : Submodule.IsFullLattice K ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K]) :=
    Submodule.isLattice_dualSubmodule hB Λ.toSubmodule
  let ePart : ((C : HomothetyClass K L Λ) × homothetyFiber K L Λ hB C) ≃
      Submodule.finiteIndexSubmodules Λ (Subalgebra.dualOrderSubmodule ℓ Λ) :=
    Equiv.sigmaFiberEquiv (fun J ↦
      Quotient.mk'' (submoduleToOrderLattice (Subalgebra.dualOrderSubmodule ℓ Λ) J))
  have hsum_sig : ∀ s : ℂ, 0 < s.re →
      Summable (fun p : (C : HomothetyClass K L Λ) × homothetyFiber K L Λ hB C ↦
        ((Nat.card (Subalgebra.dualOrderSubmodule ℓ Λ ⧸ p.2.val.val) : ℂ) ^ s)⁻¹) := fun s hs ↦
    @summable_sigma_of_finite_base _ hfinH _ _ (fun C ↦ (hP₁ C s hs).1)
  refine ⟨Ptot, fun s hs ↦ ePart.summable_iff.mp (hsum_sig s hs), fun s hs ↦ ?_, fun x ↦ ?_⟩
  · rw [Submodule.submoduleZeta_def, ← ePart.tsum_eq]
    have hsplit : (∑' p : (C : HomothetyClass K L Λ) × homothetyFiber K L Λ hB C,
          ((Nat.card (Subalgebra.dualOrderSubmodule ℓ Λ ⧸ (ePart p).val) : ℂ) ^ s)⁻¹) =
        ∑ C : HomothetyClass K L Λ, homothetyFiberZeta K L Λ hB C s := by
      change (∑' p : (C : HomothetyClass K L Λ) × homothetyFiber K L Λ hB C,
          ((Nat.card (Subalgebra.dualOrderSubmodule ℓ Λ ⧸ p.2.val.val) : ℂ) ^ s)⁻¹) = _
      rw [(hsum_sig s hs).tsum_sigma' (fun C ↦ (hP₁ C s hs).1), tsum_fintype]; rfl
    rw [hsplit, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun C _ ↦ (hP₁ C s hs).2
  · rw [map_sum, map_sum, Finset.mul_sum]
    have heq := (Equiv.sum_comp (dualHomothetyEquiv hB) fun C ↦
      ((Nat.card 𝓀[K] : ℂ) * (x : ℂ) ^ 2) ^ n * LaurentPolynomial.eval₂ (algebraMap ℚ ℂ)
        ((Units.mk0 (Nat.card 𝓀[K] : ℂ)
          (Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[K])).ne') * x)⁻¹) (P₁ C)).symm
    exact heq.trans (Finset.sum_congr rfl fun C _ ↦ by rw [← hP₂_eq C, hfeq C x])

end HomothetyZeta

end EtaleOrder
