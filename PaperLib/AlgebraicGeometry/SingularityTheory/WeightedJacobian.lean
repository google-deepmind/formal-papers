module

public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RingTheory.MvPolynomial.Rescale

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Weighted Graded Pieces of Polynomial Milnor Algebras, Steenbrink Kernels, and Diagonal Symmetries

This module develops reusable algebraic infrastructure for weighted-graded pieces of polynomial
Jacobian (Milnor) algebras $M_{\mathrm{poly}}(f) = k[X_i : i \in \sigma] / J_f$:

1. **Graded pieces $R(f)_m$**: `MvPolynomial.weightedJacobianPiece w f m`, monomial-spanning
   characterizations, finite-dimensionality for positive weights, vanishing criteria, and
   upper/exact `Module.finrank` bounds.
2. **Power-cutoff and modular divisibility vanishing criteria**: vanishing of $R(f)_m$ when
   coordinate powers outside $T \subseteq \sigma$ lie in $J_f$ and modular weight congruences
   obstruct bounded exponent vectors, including a four-variable Weierstrass congruence corollary.
3. **Weighted-homogeneous Jacobian ideals and Brieskorn--Pham graded pieces**: weighted homogeneity
   of partial derivatives and Jacobian ideals, explicit monomial basis and exact dimension formula
   for `weightedJacobianPiece w (brieskornPham a) d`.
4. **Variable-vanishing evaluation and Steenbrink restriction kernels**: `MvPolynomial.evalZeroOn`,
   `MvPolynomial.steenbrinkRestrictionMap`, `MvPolynomial.steenbrinkKernel`, restricted graded maps,
   and exact rank--nullity dimension formulas.
5. **Diagonal rescaling automorphisms and eigenspace decompositions**: commutation of `pderiv` with
   `MvPolynomial.rescale`, `MvPolynomial.milnorDiagAut`,
   `MvPolynomial.weightedJacobianPieceDiagEquiv`, monomial-character spanning of eigenspaces,
   internal direct-sum decompositions, and `Module.finrank` additivity across eigenspaces.
6. **Concrete witnesses over $\mathbb{Q}$**: non-vacuity and vanishing witnesses for Brieskorn--Pham
   cusps, four-variable Weierstrass congruences, Steenbrink restriction kernels, and diagonal
   involution eigenspaces.

## Main declarations

- `MvPolynomial.weightedJacobianPiece`, `MvPolynomial.weightedJacobianPiece_eq_span_monomials`,
  `MvPolynomial.weightedJacobianPiece_eq_bot_of_forall_mem_jacobianIdeal`,
  `MvPolynomial.finite_weightedJacobianPiece`,
  `MvPolynomial.finrank_weightedJacobianPiece_le_card`,
  `MvPolynomial.finrank_weightedJacobianPiece_eq_card`.
- `MvPolynomial.weightedJacobianPiece_eq_bot_of_not_exists_bounded`,
  `MvPolynomial.weightedJacobianPiece_eq_bot_of_mod_weights`,
  `MvPolynomial.weightedJacobianPiece_eq_bot_of_two_var_mod`,
  `MvPolynomial.weightedJacobianPiece_eq_bot_weierstrass`.
- `MvPolynomial.IsWeightedHomogeneous.pderiv_nat`,
  `MvPolynomial.mem_jacobianIdeal_iff_weightedHomogeneousComponent_mem`,
  `MvPolynomial.brieskornPhamWeightedBasis`,
  `MvPolynomial.finrank_weightedJacobianPiece_brieskornPham`.
- `MvPolynomial.evalZeroOn`, `MvPolynomial.steenbrinkRestrictionMap`,
  `MvPolynomial.steenbrinkKernel`, `MvPolynomial.steenbrinkRestrictionLinear`,
  `MvPolynomial.kerSteenbrinkRestrictionLinearEquiv`,
  `MvPolynomial.finrank_range_add_finrank_steenbrinkKernel`,
  `MvPolynomial.finrank_target_add_finrank_steenbrinkKernel_of_surjective`.
- `MvPolynomial.pderiv_rescale`, `MvPolynomial.milnorDiagAut`,
  `MvPolynomial.weightedJacobianPieceDiagEquiv`,
  `MvPolynomial.eigenspace_weightedJacobianPieceDiagEquiv_eq_span`,
  `MvPolynomial.isInternal_eigenspace_weightedJacobianPieceDiagEquiv`,
  `MvPolynomial.finrank_weightedJacobianPiece_eq_sum_eigenspace`.
- `MvPolynomial.brieskornPham_cusp_weighted_witness`,
  `MvPolynomial.weierstrass_three_weights_witness`,
  `MvPolynomial.steenbrinkKernel_and_diagAut_witness`.
-/

public section

open scoped DirectSum

namespace MvPolynomial

/-! ### Graded pieces of polynomial Milnor algebras -/

section WeightedPiece

variable {k σ M : Type*} [CommRing k] [AddCommMonoid M]

/-- The weighted degree-$m$ piece $R(f)_m \subseteq M_{\mathrm{poly}}(f)$ of the polynomial Milnor
algebra of $f$, defined as the image of weighted-homogeneous polynomials of degree $m$ under the
quotient projection $k[X_i] \twoheadrightarrow M_{\mathrm{poly}}(f)$. -/
noncomputable def weightedJacobianPiece (w : σ → M) (f : MvPolynomial σ k) (m : M) :
    Submodule k (MilnorAlgebra f) :=
  Submodule.map (mkMilnor f).toLinearMap (weightedHomogeneousSubmodule k w m)

theorem weightedJacobianPiece_def (w : σ → M) (f : MvPolynomial σ k) (m : M) :
    weightedJacobianPiece w f m =
      Submodule.map (mkMilnor f).toLinearMap (weightedHomogeneousSubmodule k w m) := by
  rfl

@[simp, grind =]
theorem mem_weightedJacobianPiece_iff {w : σ → M} {f : MvPolynomial σ k} {m : M}
    {x : MilnorAlgebra f} :
    x ∈ weightedJacobianPiece w f m ↔ ∃ p, p.IsWeightedHomogeneous w m ∧ mkMilnor f p = x := by
  simp [weightedJacobianPiece]

/-- The residue class of a weighted-homogeneous polynomial of degree $m$ belongs to $R(f)_m$. -/
theorem mkMilnor_mem_weightedJacobianPiece {w : σ → M} {f p : MvPolynomial σ k} {m : M}
    (hp : p.IsWeightedHomogeneous w m) :
    mkMilnor f p ∈ weightedJacobianPiece w f m :=
  mem_weightedJacobianPiece_iff.mpr ⟨p, hp, rfl⟩

/-- The residue class of any scalar multiple of a monomial of weight $m$ belongs to $R(f)_m$. -/
theorem monomial_mem_weightedJacobianPiece {w : σ → M} {f : MvPolynomial σ k} {m : M}
    {d : σ →₀ ℕ} (hd : Finsupp.weight w d = m) (c : k) :
    mkMilnor f (monomial d c) ∈ weightedJacobianPiece w f m :=
  mkMilnor_mem_weightedJacobianPiece (isWeightedHomogeneous_monomial w d c hd)

/-- The weighted degree-$m$ piece $R(f)_m$ is the $k$-linear span of the residue classes of
monomials of weight $m$. -/
theorem weightedJacobianPiece_eq_span_monomials (w : σ → M) (f : MvPolynomial σ k) (m : M) :
    weightedJacobianPiece w f m =
      Submodule.span k
        ((fun d : σ →₀ ℕ ↦ mkMilnor f (monomial d (1 : k))) '' {d | Finsupp.weight w d = m}) := by
  rw [weightedJacobianPiece_def, weightedHomogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single, Submodule.map_span, ← Set.image_comp]
  rfl

/-- If every monomial of weight $m$ belongs to the Jacobian ideal $J_f$, then $R(f)_m = 0$. -/
theorem weightedJacobianPiece_eq_bot_of_forall_mem_jacobianIdeal {w : σ → M}
    {f : MvPolynomial σ k} {m : M}
    (h : ∀ d : σ →₀ ℕ, Finsupp.weight w d = m → monomial d (1 : k) ∈ jacobianIdeal f) :
    weightedJacobianPiece w f m = ⊥ := by
  rw [weightedJacobianPiece_eq_span_monomials, Submodule.span_eq_bot]
  rintro _ ⟨d, hd, rfl⟩
  exact RingTheory.mkMilnor_eq_zero_iff.mpr (h d hd)

/-- When $\sigma$ is finite and all integer weights are positive, each weighted graded piece
$R(f)_m$ is a finitely generated $k$-module. -/
theorem finite_weightedJacobianPiece [Finite σ] {w : σ → ℕ} (hw : ∀ i, w i ≠ 0)
    (f : MvPolynomial σ k) (m : ℕ) :
    Module.Finite k (weightedJacobianPiece w f m) := by
  rw [Module.Finite.iff_fg, weightedJacobianPiece_def]
  exact (weightedHomogeneousSubmodule_fg k w hw m).map _

end WeightedPiece

section WeightedPieceFinrank

variable {k σ M : Type*} [Field k] [AddCommMonoid M]

/-- If every monomial of weight $m$ belongs to $J_f$, then $\dim_k R(f)_m = 0$. -/
theorem finrank_weightedJacobianPiece_eq_zero_of_forall_mem_jacobianIdeal {w : σ → M}
    {f : MvPolynomial σ k} {m : M}
    (h : ∀ d : σ →₀ ℕ, Finsupp.weight w d = m → monomial d (1 : k) ∈ jacobianIdeal f) :
    Module.finrank k (weightedJacobianPiece w f m) = 0 := by
  rw [weightedJacobianPiece_eq_bot_of_forall_mem_jacobianIdeal h, finrank_bot]

/-- Upper bound on $\dim_k R(f)_m$ from a finite set $S$ of monomial exponents whose classes cover
$R(f)_m$. -/
theorem finrank_weightedJacobianPiece_le_card {w : σ → M} {f : MvPolynomial σ k} {m : M}
    (S : Finset (σ →₀ ℕ))
    (hspan : weightedJacobianPiece w f m ≤
      Submodule.span k
        ((fun d : σ →₀ ℕ ↦ mkMilnor f (monomial d (1 : k))) '' (S : Set (σ →₀ ℕ)))) :
    Module.finrank k (weightedJacobianPiece w f m) ≤ S.card := by
  have hfin : Module.Finite k
      (Submodule.span k
        ((fun d : σ →₀ ℕ ↦ mkMilnor f (monomial d (1 : k))) '' (S : Set (σ →₀ ℕ)))) :=
    Module.Finite.span_of_finite k (S.finite_toSet.image _)
  have hle : Module.finrank k (weightedJacobianPiece w f m) ≤
      Module.finrank k (Submodule.span k
        ((fun d : σ →₀ ℕ ↦ mkMilnor f (monomial d (1 : k))) '' (S : Set (σ →₀ ℕ)))) :=
    Submodule.finrank_mono hspan
  refine hle.trans ?_
  have hrng : (fun d : σ →₀ ℕ ↦ mkMilnor f (monomial d (1 : k))) '' (S : Set (σ →₀ ℕ)) =
      Set.range (fun d : S ↦ mkMilnor f (monomial (d : σ →₀ ℕ) (1 : k))) := by
    ext x; simp
  rw [hrng]
  have hcard := finrank_range_le_card (R := k)
    (fun d : S ↦ mkMilnor f (monomial (d : σ →₀ ℕ) (1 : k)))
  simpa [Set.finrank, Fintype.card_coe] using hcard

/-- Exact formula $\dim_k R(f)_m = |S|$ when a finite set $S$ of exponents yields a linearly
independent spanning family of $R(f)_m$. -/
theorem finrank_weightedJacobianPiece_eq_card {w : σ → M} {f : MvPolynomial σ k} {m : M}
    (S : Finset (σ →₀ ℕ))
    (hspan : weightedJacobianPiece w f m =
      Submodule.span k
        ((fun d : σ →₀ ℕ ↦ mkMilnor f (monomial d (1 : k))) '' (S : Set (σ →₀ ℕ))))
    (hlindep : LinearIndependent k (fun d : S ↦ mkMilnor f (monomial (d : σ →₀ ℕ) (1 : k)))) :
    Module.finrank k (weightedJacobianPiece w f m) = S.card := by
  have hrng : (fun d : σ →₀ ℕ ↦ mkMilnor f (monomial d (1 : k))) '' (S : Set (σ →₀ ℕ)) =
      Set.range (fun d : S ↦ mkMilnor f (monomial (d : σ →₀ ℕ) (1 : k))) := by
    ext x; simp
  rw [hspan, hrng, finrank_span_eq_card hlindep, Fintype.card_coe]

end WeightedPieceFinrank

/-! ### Power-cutoff and modular divisibility vanishing criteria -/

section ModularVanishing

variable {k σ : Type*} [CommRing k]

/-- If $X_j^b \in J_f$ and $d_j \ge b$, then every scalar multiple of $X^d$ lies in $J_f$. -/
theorem monomial_mem_jacobianIdeal_of_X_pow_mem {f : MvPolynomial σ k} {j : σ} {b : ℕ}
    (hX : (X j : MvPolynomial σ k) ^ b ∈ jacobianIdeal f) {d : σ →₀ ℕ} (hd : b ≤ d j) (c : k) :
    monomial d c ∈ jacobianIdeal f := by
  classical
  have hle : Finsupp.single j b ≤ d := fun i ↦ by
    by_cases hij : i = j
    · subst hij; simpa using hd
    · simp [Ne.symm hij]
  have hmul : monomial d c =
      monomial (d - Finsupp.single j b) c * (X j : MvPolynomial σ k) ^ b := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]
  rw [hmul]
  exact Ideal.mul_mem_left _ _ hX

/-- **Power-cutoff vanishing criterion**: if $X_j^{b_j} \in J_f$ for all $j \notin T$ and no
exponent vector $d$ of weight $m$ satisfies $d_j < b_j$ for all $j \notin T$, then $R(f)_m = 0$. -/
theorem weightedJacobianPiece_eq_bot_of_not_exists_bounded {w : σ → ℕ} {f : MvPolynomial σ k}
    {m : ℕ} {T : Set σ} {b : σ → ℕ}
    (hb : ∀ j ∉ T, (X j : MvPolynomial σ k) ^ (b j) ∈ jacobianIdeal f)
    (hno : ∀ d : σ →₀ ℕ, Finsupp.weight w d = m → (∀ j ∉ T, d j < b j) → False) :
    weightedJacobianPiece w f m = ⊥ := by
  refine weightedJacobianPiece_eq_bot_of_forall_mem_jacobianIdeal fun d hd ↦ ?_
  have hex : ∃ j ∉ T, b j ≤ d j := by
    by_contra h
    push Not at h
    exact hno d hd h
  obtain ⟨j, hjT, hbj⟩ := hex
  exact monomial_mem_jacobianIdeal_of_X_pow_mem (hb j hjT) hbj 1

/-- **Modular divisibility vanishing criterion**: if $c \mid w_i$ for all $i \in T$,
$X_j^{b_j} \in J_f$ for all $j \notin T$, and $m$ is not congruent modulo $c$ to the weight of any
exponent vector supported outside $T$ with $r_j < b_j$, then $R(f)_m = 0$. -/
theorem weightedJacobianPiece_eq_bot_of_mod_weights {w : σ → ℕ} {f : MvPolynomial σ k}
    {m c : ℕ} {T : Set σ} {b : σ → ℕ} (hw : ∀ i ∈ T, c ∣ w i)
    (hb : ∀ j ∉ T, (X j : MvPolynomial σ k) ^ (b j) ∈ jacobianIdeal f)
    (hmod : ∀ r : σ →₀ ℕ, (∀ i ∈ T, r i = 0) → (∀ j ∉ T, r j < b j) →
      ¬ (m ≡ Finsupp.weight w r [MOD c])) :
    weightedJacobianPiece w f m = ⊥ := by
  classical
  refine weightedJacobianPiece_eq_bot_of_not_exists_bounded hb fun d hwd hlt ↦ ?_
  let r : σ →₀ ℕ := d.filter (· ∉ T)
  let q : σ →₀ ℕ := d.filter (· ∈ T)
  have hr_zero : ∀ i ∈ T, r i = 0 := fun i hi ↦ by simp [r, hi]
  have hr_lt : ∀ j ∉ T, r j < b j := fun j hj ↦ by simpa [r, hj] using hlt j hj
  have hd_eq : r + q = d := by
    ext i
    by_cases hi : i ∈ T <;> simp [r, q, hi]
  have hq_dvd : c ∣ Finsupp.weight w q := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hiT : i ∈ T := by
      have hne : q i ≠ 0 := Finsupp.mem_support_iff.mp hi
      by_contra hnot
      exact hne (by simp [q, hnot])
    exact dvd_mul_of_dvd_right (hw i hiT) (q i)
  have hcongr : m ≡ Finsupp.weight w r [MOD c] := by
    rw [← hwd, ← hd_eq, map_add]
    obtain ⟨t, ht⟩ := hq_dvd
    rw [ht]
    simp [Nat.ModEq]
  exact hmod r hr_zero hr_lt hcongr

/-- **Two-variable modular vanishing criterion**: if $X_{i_y} \in J_f$, $X_{i_x}^2 \in J_f$,
$c \mid w_i$ for every remaining variable $i \notin \{i_x, i_y\}$, and
$m \not\equiv 0, w_{i_x} \pmod{c}$, then $R(f)_m = 0$. -/
theorem weightedJacobianPiece_eq_bot_of_two_var_mod {w : σ → ℕ} {f : MvPolynomial σ k}
    {m c : ℕ} {ix iy : σ} (hne : ix ≠ iy) (hy : (X iy : MvPolynomial σ k) ∈ jacobianIdeal f)
    (hx : (X ix : MvPolynomial σ k) ^ 2 ∈ jacobianIdeal f)
    (hw : ∀ i, i ≠ ix → i ≠ iy → c ∣ w i) (h0 : ¬ c ∣ m) (h1 : ¬ (m ≡ w ix [MOD c])) :
    weightedJacobianPiece w f m = ⊥ := by
  classical
  let T : Set σ := {i | i ≠ ix ∧ i ≠ iy}
  let b : σ → ℕ := fun i ↦ if i = ix then 2 else 1
  refine weightedJacobianPiece_eq_bot_of_mod_weights (T := T) (b := b)
    (fun i hi ↦ hw i hi.1 hi.2) (fun j hj ↦ ?_) (fun r hrT hrb hcongr ↦ ?_)
  · by_cases hje : j = ix
    · subst hje; simpa [b] using hx
    · have hjy : j = iy := by by_contra hne'; exact hj ⟨hje, hne'⟩
      subst hjy; simpa [b, hne.symm] using hy
  · have hr_iy : r iy = 0 := by
      have hlt := hrb iy fun h ↦ h.2 rfl
      simp only [b, hne.symm, ↓reduceIte] at hlt
      omega
    have hr_ix : r ix < 2 := by simpa [b] using hrb ix fun h ↦ h.1 rfl
    have hr_eq : r = Finsupp.single ix (r ix) := by
      ext i
      by_cases hi : i = ix
      · subst hi; simp
      · rw [Finsupp.single_eq_of_ne hi]
        by_cases hiy : i = iy
        · subst hiy; exact hr_iy
        · exact hrT i ⟨hi, hiy⟩
    rw [hr_eq, Finsupp.weight_single, smul_eq_mul] at hcongr
    interval_cases hval : r ix
    · simp only [zero_mul] at hcongr; exact h0 (Nat.dvd_of_mod_eq_zero hcongr)
    · simp only [one_mul] at hcongr; exact h1 hcongr

/-- **Four-variable Weierstrass congruence vanishing corollary**: for $f \in k[x, y, s, t]$
indexed by `Fin 4` ($0 \mapsto x$, $1 \mapsto y$, $2 \mapsto s$, $3 \mapsto t$) with
$y, x^2 \in J_f$, $c \mid w_s$, $c \mid w_t$, and $m \not\equiv 0, w_x \pmod{c}$, we have
$R(f)_m = 0$. -/
theorem weightedJacobianPiece_eq_bot_weierstrass {w : Fin 4 → ℕ} {f : MvPolynomial (Fin 4) k}
    {m c : ℕ} (hy : (X 1 : MvPolynomial (Fin 4) k) ∈ jacobianIdeal f)
    (hx : (X 0 : MvPolynomial (Fin 4) k) ^ 2 ∈ jacobianIdeal f)
    (hws : c ∣ w 2) (hwt : c ∣ w 3) (h0 : ¬ c ∣ m) (h1 : ¬ (m ≡ w 0 [MOD c])) :
    weightedJacobianPiece w f m = ⊥ :=
  weightedJacobianPiece_eq_bot_of_two_var_mod (ix := 0) (iy := 1) (by decide) hy hx
    (fun i hi0 hi1 ↦ by fin_cases i <;> simp_all) h0 h1

end ModularVanishing

/-! ### Weighted-homogeneous Jacobian ideals and Brieskorn--Pham graded pieces -/

section WeightedHomogeneousJacobian

variable {k σ : Type*} [CommRing k]

/-- If $f$ is weighted homogeneous of $\mathbb{N}$-degree $D < w_i$, then $\partial_{X_i} f = 0$. -/
theorem pderiv_eq_zero_of_lt_weight {w : σ → ℕ} {D : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w D) {i : σ} (hi : D < w i) :
    pderiv i f = 0 := by
  classical
  ext d
  rw [coeff_pderiv]
  change _ = 0
  by_cases hc : f.coeff (d + Finsupp.single i 1) = 0
  · simp [hc]
  · exfalso
    have hwt := hf hc
    rw [map_add, Finsupp.weight_single, one_smul] at hwt
    omega

/-- Every coordinate partial derivative of a weighted-homogeneous polynomial of $\mathbb{N}$-degree
$D$ is weighted homogeneous of degree $D - w_i$ (and vanishes when $D < w_i$). -/
theorem IsWeightedHomogeneous.pderiv_nat {w : σ → ℕ} {D : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w D) (i : σ) :
    (pderiv i f).IsWeightedHomogeneous w (D - w i) := by
  by_cases hle : w i ≤ D
  · exact hf.pderiv (Nat.sub_add_cancel hle)
  · rw [pderiv_eq_zero_of_lt_weight hf (Nat.lt_of_not_ge hle)]
    exact isWeightedHomogeneous_zero k w (D - w i)

/-- **Homogeneity of the Jacobian ideal**: if $f$ is weighted homogeneous of $\mathbb{N}$-degree
$D$, then $P \in J_f$ if and only if every weighted-homogeneous component of $P$ belongs to
$J_f$. -/
theorem mem_jacobianIdeal_iff_weightedHomogeneousComponent_mem {w : σ → ℕ} {D : ℕ}
    {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w D) (P : MvPolynomial σ k) :
    P ∈ jacobianIdeal f ↔ ∀ m : ℕ, weightedHomogeneousComponent w m P ∈ jacobianIdeal f := by
  let _ := MvPolynomial.weightedGradedAlgebra k w
  have hhom : (jacobianIdeal f).IsHomogeneous (weightedHomogeneousSubmodule k w) := by
    rw [show jacobianIdeal f = Ideal.span (Set.range fun i ↦ pderiv i f) from
      RingTheory.jacobianIdeal_def _ f]
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨D - w i, hf.pderiv_nat i⟩
  exact MvPolynomial.mem_iff_weightedHomogeneousComponent_mem k w hhom P

/-- Each weighted-homogeneous component of a polynomial in the Jacobian ideal of a
weighted-homogeneous polynomial lies in the Jacobian ideal. -/
theorem weightedHomogeneousComponent_mem_jacobianIdeal_of_mem {w : σ → ℕ} {D : ℕ}
    {f P : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w D) (hP : P ∈ jacobianIdeal f)
    (m : ℕ) :
    weightedHomogeneousComponent w m P ∈ jacobianIdeal f :=
  (mem_jacobianIdeal_iff_weightedHomogeneousComponent_mem hf P).mp hP m

end WeightedHomogeneousJacobian

section BrieskornPhamWeighted

variable {k σ : Type*} [Field k] [Fintype σ]

private lemma weight_brieskornBox_prod (w : σ → ℕ) {a : σ → ℕ} (m : ∀ i : σ, Fin (a i - 1)) :
    (∏ i : σ, (X i : MvPolynomial σ k) ^ (m i : ℕ)).IsWeightedHomogeneous w
      (∑ i : σ, w i * (m i : ℕ)) := by
  have hprod := IsWeightedHomogeneous.prod Finset.univ
    (fun i : σ ↦ (X i : MvPolynomial σ k) ^ (m i : ℕ))
    (fun i : σ ↦ (m i : ℕ) • w i)
    (fun i _ ↦ (isWeightedHomogeneous_X k w i).pow (m i : ℕ))
  simpa [smul_eq_mul, mul_comm] using hprod

private lemma weightedJacobianPiece_brieskornPham_eq_span (w : σ → ℕ) (a : σ → ℕ)
    (ha₀ : ∀ i, (a i : k) ≠ 0) (d : ℕ) :
    weightedJacobianPiece w (brieskornPham a : MvPolynomial σ k) d =
      Submodule.span k
        (Set.range fun m : {m : ∀ i : σ, Fin (a i - 1) // ∑ i : σ, w i * (m i : ℕ) = d} ↦
          brieskornPhamMilnorBasis a ha₀ m.val) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [weightedJacobianPiece_eq_span_monomials, Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    dsimp only
    by_cases hlt : ∀ i : σ, e i < a i - 1
    · let m : ∀ i : σ, Fin (a i - 1) := fun i ↦ ⟨e i, hlt i⟩
      have hm_wt : ∑ i : σ, w i * (m i : ℕ) = d := by
        have hwe : Finsupp.weight w e = d := he
        rw [Finsupp.weight_eq_sum] at hwe
        simpa [m, smul_eq_mul, mul_comm] using hwe
      have hmon : (monomial e (1 : k) : MvPolynomial σ k) =
          ∏ i : σ, (X i : MvPolynomial σ k) ^ (m i : ℕ) := by
        rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rw [hmon, ← brieskornPhamMilnorBasis_apply a ha₀ m]
      exact Submodule.subset_span ⟨⟨m, hm_wt⟩, rfl⟩
    · push Not at hlt
      obtain ⟨i, hi⟩ := hlt
      have hXi : (X i : MvPolynomial σ k) ^ (a i - 1) ∈
          jacobianIdeal (brieskornPham a : MvPolynomial σ k) := by
        rw [jacobianIdeal_brieskornPham ha₀]
        exact Ideal.subset_span ⟨i, rfl⟩
      have hzero : mkMilnor (brieskornPham a : MvPolynomial σ k) (monomial e 1) = 0 :=
        RingTheory.mkMilnor_eq_zero_iff.mpr (monomial_mem_jacobianIdeal_of_X_pow_mem hXi hi 1)
      rw [hzero]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨⟨m, hm⟩, rfl⟩
    dsimp only
    rw [brieskornPhamMilnorBasis_apply]
    exact mkMilnor_mem_weightedJacobianPiece (hm ▸ weight_brieskornBox_prod w m)

/-- **Explicit monomial basis of a weighted graded piece of a Brieskorn--Pham Milnor algebra**:
for $(a_i : k) \ne 0$, the box monomial classes $\bigl[\prod_i X_i^{m_i}\bigr]$ with
$0 \le m_i < a_i - 1$ and $\sum_i w_i m_i = d$ form a $k$-basis of
$R\bigl(\sum_i X_i^{a_i}\bigr)_d$. -/
noncomputable def brieskornPhamWeightedBasis (w : σ → ℕ) (a : σ → ℕ) (ha₀ : ∀ i, (a i : k) ≠ 0)
    (d : ℕ) :
    Module.Basis {m : ∀ i : σ, Fin (a i - 1) // ∑ i : σ, w i * (m i : ℕ) = d} k
      (weightedJacobianPiece w (brieskornPham a : MvPolynomial σ k) d) :=
  (Module.Basis.span
    ((brieskornPhamMilnorBasis a ha₀).linearIndependent.comp Subtype.val Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (weightedJacobianPiece_brieskornPham_eq_span w a ha₀ d).symm)

@[simp]
theorem coe_brieskornPhamWeightedBasis_apply (w : σ → ℕ) (a : σ → ℕ) (ha₀ : ∀ i, (a i : k) ≠ 0)
    (d : ℕ) (m : {m : ∀ i : σ, Fin (a i - 1) // ∑ i : σ, w i * (m i : ℕ) = d}) :
    (brieskornPhamWeightedBasis w a ha₀ d m :
        MilnorAlgebra (brieskornPham a : MvPolynomial σ k)) =
      mkMilnor (brieskornPham a : MvPolynomial σ k) (∏ i : σ, X i ^ (m.val i : ℕ)) := by
  simp [brieskornPhamWeightedBasis]

/-- **Exact dimension formula for weighted graded pieces of a Brieskorn--Pham Milnor algebra**:
$\dim_k R\bigl(\sum_i X_i^{a_i}\bigr)_d = \#\bigl\{m \in \prod_i \{0, \dots, a_i - 2\} :
\sum_i w_i m_i = d\bigr\}$. -/
theorem finrank_weightedJacobianPiece_brieskornPham (w : σ → ℕ) (a : σ → ℕ)
    (ha₀ : ∀ i, (a i : k) ≠ 0) (d : ℕ) :
    Module.finrank k (weightedJacobianPiece w (brieskornPham a : MvPolynomial σ k) d) =
      Nat.card {m : ∀ i : σ, Fin (a i - 1) // ∑ i : σ, w i * (m i : ℕ) = d} := by
  classical
  rw [Module.finrank_eq_card_basis (brieskornPhamWeightedBasis w a ha₀ d), Nat.card_eq_fintype_card]

end BrieskornPhamWeighted

/-! ### Variable-vanishing evaluation and Steenbrink restriction kernels -/

section EvalZeroOn

variable {k σ : Type*} [CommSemiring k]

/-- The $k$-algebra endomorphism of $k[X_i : i \in \sigma]$ sending $X_i \mapsto 0$ for $i \in S$
and fixing $X_i$ for $i \notin S$. -/
noncomputable def evalZeroOn (S : Set σ) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  by classical exact aeval fun i ↦ if i ∈ S then 0 else X i

theorem evalZeroOn_def (S : Set σ) [DecidablePred (· ∈ S)] :
    evalZeroOn (k := k) S = aeval fun i ↦ if i ∈ S then 0 else X i := by
  refine algHom_ext fun i ↦ ?_
  classical
  simp only [evalZeroOn, aeval_X]
  split_ifs <;> rfl

@[simp]
theorem evalZeroOn_X_of_mem {S : Set σ} {i : σ} (hi : i ∈ S) :
    evalZeroOn (k := k) S (X i) = 0 := by
  classical simp [evalZeroOn, hi]

@[simp]
theorem evalZeroOn_X_of_notMem {S : Set σ} {i : σ} (hi : i ∉ S) :
    evalZeroOn (k := k) S (X i) = X i := by
  classical simp [evalZeroOn, hi]

/-- Setting the variables in $S$ to zero annihilates every monomial divisible by $X_i$ for some
$i \in S$. -/
theorem evalZeroOn_monomial_of_exists_mem {S : Set σ} {d : σ →₀ ℕ} (c : k)
    (h : ∃ i ∈ S, d i ≠ 0) :
    evalZeroOn S (monomial d c) = 0 := by
  classical
  obtain ⟨i, hiS, hdi⟩ := h
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hprod : ∏ j ∈ d.support, evalZeroOn (k := k) S (X j ^ d j) = 0 := by
    refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdi) ?_
    rw [map_pow, evalZeroOn_X_of_mem hiS, zero_pow hdi]
  rw [hprod, mul_zero]

/-- Setting the variables in $S$ to zero fixes every monomial whose support is disjoint from $S$. -/
theorem evalZeroOn_monomial_of_forall_notMem {S : Set σ} {d : σ →₀ ℕ} (c : k)
    (h : ∀ i ∈ S, d i = 0) :
    evalZeroOn S (monomial d c) = monomial d c := by
  classical
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, Finsupp.prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi_not : i ∉ S := fun hiS ↦ Finsupp.mem_support_iff.mp hi (h i hiS)
  rw [map_pow, evalZeroOn_X_of_notMem hi_not]

/-- Setting a subset of variables to zero preserves weighted homogeneity of every degree. -/
theorem evalZeroOn_isWeightedHomogeneous {M : Type*} [AddCommMonoid M] {w : σ → M} {m : M}
    (S : Set σ) {p : MvPolynomial σ k} (hp : p.IsWeightedHomogeneous w m) :
    (evalZeroOn S p).IsWeightedHomogeneous w m := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero k w m
  | add p q _ _ ihp ihq => rw [map_add]; exact ihp.add ihq
  | monomial d r hr =>
    by_cases h : ∃ i ∈ S, d i ≠ 0
    · rw [evalZeroOn_monomial_of_exists_mem r h]; exact isWeightedHomogeneous_zero k w m
    · push Not at h
      rw [evalZeroOn_monomial_of_forall_notMem r h]
      exact isWeightedHomogeneous_monomial w d r hr

@[simp]
theorem evalZeroOn_evalZeroOn (S : Set σ) (p : MvPolynomial σ k) :
    evalZeroOn S (evalZeroOn S p) = evalZeroOn S p := by
  have hcomp : (evalZeroOn (k := k) S).comp (evalZeroOn S) = evalZeroOn S := by
    refine algHom_ext fun i ↦ ?_
    by_cases hi : i ∈ S <;> simp [hi]
  exact AlgHom.congr_fun hcomp p

end EvalZeroOn

section SteenbrinkRestriction

variable {k σ τ M M' : Type*} [CommRing k] [AddCommMonoid M] [AddCommMonoid M']

/-- The canonical $k$-algebra homomorphism $M_{\mathrm{poly}}(f) \to M_{\mathrm{poly}}(g)$
induced by an algebra map $\varphi : k[\sigma] \to k[\tau]$ carrying $J_f$ into $J_g$. -/
noncomputable def steenbrinkRestrictionMap (f : MvPolynomial σ k) (g : MvPolynomial τ k)
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hφ : ∀ i, φ (pderiv i f) ∈ jacobianIdeal g) :
    MilnorAlgebra f →ₐ[k] MilnorAlgebra g :=
  RingTheory.liftMilnor (MvPolynomial.pderiv (R := k)) f ((mkMilnor g).comp φ) fun i ↦
    RingTheory.mkMilnor_eq_zero_iff.mpr (hφ i)

theorem steenbrinkRestrictionMap_def (f : MvPolynomial σ k) (g : MvPolynomial τ k)
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hφ : ∀ i, φ (pderiv i f) ∈ jacobianIdeal g) :
    steenbrinkRestrictionMap f g φ hφ =
      RingTheory.liftMilnor (MvPolynomial.pderiv (R := k)) f ((mkMilnor g).comp φ) fun i ↦
        RingTheory.mkMilnor_eq_zero_iff.mpr (hφ i) := by
  rfl

@[simp, grind =]
theorem steenbrinkRestrictionMap_mkMilnor (f : MvPolynomial σ k) (g : MvPolynomial τ k)
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hφ : ∀ i, φ (pderiv i f) ∈ jacobianIdeal g) (p : MvPolynomial σ k) :
    steenbrinkRestrictionMap f g φ hφ (mkMilnor f p) = mkMilnor g (φ p) :=
  RingTheory.liftMilnor_mkMilnor _ _ _ _ p

/-- The graded Steenbrink restriction kernel $K(f, g, \varphi)_m = R(f)_m \cap \ker(\bar{\varphi})$
inside $M_{\mathrm{poly}}(f)$. -/
noncomputable def steenbrinkKernel (w : σ → M) (f : MvPolynomial σ k) (g : MvPolynomial τ k)
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hφ : ∀ i, φ (pderiv i f) ∈ jacobianIdeal g) (m : M) :
    Submodule k (MilnorAlgebra f) :=
  weightedJacobianPiece w f m ⊓ LinearMap.ker (steenbrinkRestrictionMap f g φ hφ).toLinearMap

theorem steenbrinkKernel_def (w : σ → M) (f : MvPolynomial σ k) (g : MvPolynomial τ k)
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hφ : ∀ i, φ (pderiv i f) ∈ jacobianIdeal g) (m : M) :
    steenbrinkKernel w f g φ hφ m =
      weightedJacobianPiece w f m ⊓
        LinearMap.ker (steenbrinkRestrictionMap f g φ hφ).toLinearMap := by
  rfl

@[simp, grind =]
theorem mem_steenbrinkKernel_iff {w : σ → M} {f : MvPolynomial σ k} {g : MvPolynomial τ k}
    {φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k}
    {hφ : ∀ i, φ (pderiv i f) ∈ jacobianIdeal g} {m : M} {x : MilnorAlgebra f} :
    x ∈ steenbrinkKernel w f g φ hφ m ↔
      x ∈ weightedJacobianPiece w f m ∧ steenbrinkRestrictionMap f g φ hφ x = 0 := by
  simp [steenbrinkKernel]

/-- The graded Steenbrink restriction kernel $K(f, g, \varphi)_m$ is a submodule of $R(f)_m$. -/
theorem steenbrinkKernel_le_weightedJacobianPiece (w : σ → M) (f : MvPolynomial σ k)
    (g : MvPolynomial τ k) (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hφ : ∀ i, φ (pderiv i f) ∈ jacobianIdeal g) (m : M) :
    steenbrinkKernel w f g φ hφ m ≤ weightedJacobianPiece w f m :=
  inf_le_left

/-- If the graded piece $R(f)_m$ vanishes, then the Steenbrink restriction kernel
$K(f, g, \varphi)_m$ also vanishes. -/
theorem steenbrinkKernel_eq_bot_of_weightedJacobianPiece_eq_bot {w : σ → M}
    {f : MvPolynomial σ k} {g : MvPolynomial τ k}
    {φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k}
    {hφ : ∀ i, φ (pderiv i f) ∈ jacobianIdeal g} {m : M}
    (hbot : weightedJacobianPiece w f m = ⊥) :
    steenbrinkKernel w f g φ hφ m = ⊥ := by
  rw [steenbrinkKernel_def, hbot, bot_inf_eq]

/-- Restricted linear map $R(f)_m \to R(g)_{m'}$ when $\bar{\varphi}$ maps $R(f)_m$ into
$R(g)_{m'}$. -/
noncomputable def steenbrinkRestrictionLinear (w : σ → M) (w' : τ → M') (f : MvPolynomial σ k)
    (g : MvPolynomial τ k) (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hφ : ∀ i, φ (pderiv i f) ∈ jacobianIdeal g) (m : M) (m' : M')
    (hmaps : ∀ x ∈ weightedJacobianPiece w f m,
      steenbrinkRestrictionMap f g φ hφ x ∈ weightedJacobianPiece w' g m') :
    weightedJacobianPiece w f m →ₗ[k] weightedJacobianPiece w' g m' :=
  LinearMap.codRestrict (weightedJacobianPiece w' g m')
    ((steenbrinkRestrictionMap f g φ hφ).toLinearMap.domRestrict (weightedJacobianPiece w f m))
    fun x ↦ hmaps x.val x.property

@[simp]
theorem coe_steenbrinkRestrictionLinear_apply (w : σ → M) (w' : τ → M') (f : MvPolynomial σ k)
    (g : MvPolynomial τ k) (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hφ : ∀ i, φ (pderiv i f) ∈ jacobianIdeal g) (m : M) (m' : M')
    (hmaps : ∀ x ∈ weightedJacobianPiece w f m,
      steenbrinkRestrictionMap f g φ hφ x ∈ weightedJacobianPiece w' g m')
    (x : weightedJacobianPiece w f m) :
    (steenbrinkRestrictionLinear w w' f g φ hφ m m' hmaps x : MilnorAlgebra g) =
      steenbrinkRestrictionMap f g φ hφ x.val := by
  rfl

/-- Canonical $k$-linear equivalence identifying the kernel of the restricted map
$R(f)_m \to R(g)_{m'}$ with `steenbrinkKernel w f g φ hφ m`. -/
noncomputable def kerSteenbrinkRestrictionLinearEquiv (w : σ → M) (w' : τ → M')
    (f : MvPolynomial σ k) (g : MvPolynomial τ k)
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hφ : ∀ i, φ (pderiv i f) ∈ jacobianIdeal g) (m : M) (m' : M')
    (hmaps : ∀ x ∈ weightedJacobianPiece w f m,
      steenbrinkRestrictionMap f g φ hφ x ∈ weightedJacobianPiece w' g m') :
    LinearMap.ker (steenbrinkRestrictionLinear w w' f g φ hφ m m' hmaps) ≃ₗ[k]
      steenbrinkKernel w f g φ hφ m where
  toFun x := ⟨x.val.val, mem_steenbrinkKernel_iff.mpr ⟨x.val.property, congrArg Subtype.val
      x.property⟩⟩
  invFun y := ⟨⟨y.val, (mem_steenbrinkKernel_iff.mp y.property).1⟩, by
    rw [LinearMap.mem_ker]
    exact Subtype.ext (mem_steenbrinkKernel_iff.mp y.property).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_kerSteenbrinkRestrictionLinearEquiv_apply (w : σ → M) (w' : τ → M')
    (f : MvPolynomial σ k) (g : MvPolynomial τ k)
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hφ : ∀ i, φ (pderiv i f) ∈ jacobianIdeal g) (m : M) (m' : M')
    (hmaps : ∀ x ∈ weightedJacobianPiece w f m,
      steenbrinkRestrictionMap f g φ hφ x ∈ weightedJacobianPiece w' g m')
    (x : LinearMap.ker (steenbrinkRestrictionLinear w w' f g φ hφ m m' hmaps)) :
    (kerSteenbrinkRestrictionLinearEquiv w w' f g φ hφ m m' hmaps x : MilnorAlgebra f) =
        x.val.val := by
  rfl

@[simp]
theorem coe_kerSteenbrinkRestrictionLinearEquiv_symm_apply (w : σ → M) (w' : τ → M')
    (f : MvPolynomial σ k) (g : MvPolynomial τ k)
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hφ : ∀ i, φ (pderiv i f) ∈ jacobianIdeal g) (m : M) (m' : M')
    (hmaps : ∀ x ∈ weightedJacobianPiece w f m,
      steenbrinkRestrictionMap f g φ hφ x ∈ weightedJacobianPiece w' g m')
    (y : steenbrinkKernel w f g φ hφ m) :
    (((kerSteenbrinkRestrictionLinearEquiv w w' f g φ hφ m m' hmaps).symm y :
        weightedJacobianPiece w f m) : MilnorAlgebra f) = y.val := by
  rfl

end SteenbrinkRestriction

section SteenbrinkFinrank

variable {k σ τ M M' : Type*} [Field k] [AddCommMonoid M] [AddCommMonoid M']

/-- **Rank--nullity for graded Steenbrink restriction**: when $R(f)_m$ is finite-dimensional over
$k$, $\dim_k \mathrm{im}(\bar{\varphi}|_{R(f)_m}) + \dim_k K(f, g, \varphi)_m = \dim_k R(f)_m$. -/
theorem finrank_range_add_finrank_steenbrinkKernel (w : σ → M) (w' : τ → M')
    (f : MvPolynomial σ k) (g : MvPolynomial τ k)
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hφ : ∀ i, φ (pderiv i f) ∈ jacobianIdeal g) (m : M) (m' : M')
    (hmaps : ∀ x ∈ weightedJacobianPiece w f m,
      steenbrinkRestrictionMap f g φ hφ x ∈ weightedJacobianPiece w' g m')
    [Module.Finite k (weightedJacobianPiece w f m)] :
    Module.finrank k (LinearMap.range (steenbrinkRestrictionLinear w w' f g φ hφ m m' hmaps)) +
        Module.finrank k (steenbrinkKernel w f g φ hφ m) =
      Module.finrank k (weightedJacobianPiece w f m) := by
  rw [← (kerSteenbrinkRestrictionLinearEquiv w w' f g φ hφ m m' hmaps).finrank_eq]
  exact LinearMap.finrank_range_add_finrank_ker
    (steenbrinkRestrictionLinear w w' f g φ hφ m m' hmaps)

/-- When the restricted Steenbrink map $R(f)_m \to R(g)_{m'}$ is surjective and $R(f)_m$ is
finite-dimensional over $k$, $\dim_k R(g)_{m'} + \dim_k K(f, g, \varphi)_m = \dim_k R(f)_m$. -/
theorem finrank_target_add_finrank_steenbrinkKernel_of_surjective (w : σ → M) (w' : τ → M')
    (f : MvPolynomial σ k) (g : MvPolynomial τ k)
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hφ : ∀ i, φ (pderiv i f) ∈ jacobianIdeal g) (m : M) (m' : M')
    (hmaps : ∀ x ∈ weightedJacobianPiece w f m,
      steenbrinkRestrictionMap f g φ hφ x ∈ weightedJacobianPiece w' g m')
    [Module.Finite k (weightedJacobianPiece w f m)]
    (hsurj : Function.Surjective (steenbrinkRestrictionLinear w w' f g φ hφ m m' hmaps)) :
    Module.finrank k (weightedJacobianPiece w' g m') +
        Module.finrank k (steenbrinkKernel w f g φ hφ m) =
      Module.finrank k (weightedJacobianPiece w f m) := by
  have hrng : LinearMap.range (steenbrinkRestrictionLinear w w' f g φ hφ m m' hmaps) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have h := finrank_range_add_finrank_steenbrinkKernel w w' f g φ hφ m m' hmaps
  rwa [hrng, finrank_top] at h

end SteenbrinkFinrank

/-! ### Diagonal rescaling automorphisms and eigenspace decompositions -/

section DiagonalAutomorphisms

variable {k σ M : Type*} [CommRing k] [AddCommMonoid M]

/-- Commutation of coordinate partial derivatives with diagonal variable rescaling
`MvPolynomial.rescale`: $\partial_{X_i}(p(c \cdot X)) = c_i \cdot (\partial_{X_i} p)(c \cdot X)$. -/
theorem pderiv_rescale (c : σ → k) (i : σ) (p : MvPolynomial σ k) :
    pderiv i (rescale c p) = C (c i) * rescale c (pderiv i p) := by
  classical
  ext d
  rw [coeff_pderiv, coeff_rescale, coeff_C_mul, coeff_rescale, coeff_pderiv]
  have hprod : ((d + Finsupp.single i 1).prod fun j n ↦ c j ^ n) =
      c i * (d.prod fun j n ↦ c j ^ n) := by
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    simp [Finsupp.prod_single_index, mul_comm]
  rw [hprod]
  ring

/-- Diagonal variable rescaling preserves weighted homogeneity of every degree. -/
theorem rescale_isWeightedHomogeneous {w : σ → M} {m : M} (c : σ → k) {p : MvPolynomial σ k}
    (hp : p.IsWeightedHomogeneous w m) :
    (rescale c p).IsWeightedHomogeneous w m := fun _ hd ↦
  hp (mem_support_iff.mp (support_rescale_subset c p (mem_support_iff.mpr hd)))

private lemma rescale_pderiv_mem_jacobianIdeal {c : σ → k} (hc : ∀ i, IsUnit (c i))
    {f : MvPolynomial σ k} (hf : rescale c f = f) (i : σ) :
    rescale c (pderiv i f) ∈ jacobianIdeal f := by
  obtain ⟨u, hu⟩ := hc i
  have h1 : C (c i) * rescale c (pderiv i f) ∈ jacobianIdeal f := by
    rw [← pderiv_rescale, hf]
    exact RingTheory.derivation_mem_jacobianIdeal (MvPolynomial.pderiv (R := k)) f i
  have h2 := Ideal.mul_mem_left _ (C ((u⁻¹ : kˣ) : k)) h1
  rwa [← mul_assoc, ← map_mul, ← hu, Units.inv_mul, map_one, one_mul] at h2

/-- **Diagonal rescaling automorphism of a polynomial Milnor algebra**: if $c : \sigma \to k$
consists of units and $f(c \cdot X) = f(X)$, then `MvPolynomial.rescale c` descends to a
$k$-algebra automorphism of $M_{\mathrm{poly}}(f)$. -/
noncomputable def milnorDiagAut (c : σ → k) (hc : ∀ i, IsUnit (c i)) (f : MvPolynomial σ k)
    (hf : rescale c f = f) :
    MilnorAlgebra f ≃ₐ[k] MilnorAlgebra f := by
  let cInv : σ → k := fun i ↦ (((hc i).unit⁻¹ : kˣ) : k)
  have hmul : ∀ i, c i * cInv i = 1 := fun i ↦ (hc i).mul_val_inv
  have hmul' : ∀ i, cInv i * c i = 1 := fun i ↦ by rw [mul_comm, hmul i]
  have hcInv : ∀ i, IsUnit (cInv i) := fun i ↦ ((hc i).unit⁻¹).isUnit
  have hfInv : rescale cInv f = f := by
    calc rescale cInv f = rescale cInv (rescale c f) := by rw [hf]
      _ = f := rescale_rescale_of_mul_eq_one hmul f
  let fwd : MilnorAlgebra f →ₐ[k] MilnorAlgebra f :=
    RingTheory.liftMilnor (MvPolynomial.pderiv (R := k)) f ((mkMilnor f).comp (rescale c)) fun i ↦
      RingTheory.mkMilnor_eq_zero_iff.mpr (rescale_pderiv_mem_jacobianIdeal hc hf i)
  let bwd : MilnorAlgebra f →ₐ[k] MilnorAlgebra f :=
    RingTheory.liftMilnor (MvPolynomial.pderiv (R := k)) f ((mkMilnor f).comp (rescale cInv))
      fun i ↦ RingTheory.mkMilnor_eq_zero_iff.mpr (rescale_pderiv_mem_jacobianIdeal hcInv hfInv i)
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · refine RingTheory.milnorAlgebra_algHom_ext (algHom_ext fun i ↦ ?_)
    change fwd (bwd (mkMilnor f (X i))) = mkMilnor f (X i)
    rw [show bwd (mkMilnor f (X i)) = mkMilnor f (rescale cInv (X i)) from
        RingTheory.liftMilnor_mkMilnor _ _ _ _ _,
      show fwd (mkMilnor f (rescale cInv (X i))) = mkMilnor f (rescale c (rescale cInv (X i))) from
        RingTheory.liftMilnor_mkMilnor _ _ _ _ _,
      rescale_rescale_of_mul_eq_one hmul']
  · refine RingTheory.milnorAlgebra_algHom_ext (algHom_ext fun i ↦ ?_)
    change bwd (fwd (mkMilnor f (X i))) = mkMilnor f (X i)
    rw [show fwd (mkMilnor f (X i)) = mkMilnor f (rescale c (X i)) from
        RingTheory.liftMilnor_mkMilnor _ _ _ _ _,
      show bwd (mkMilnor f (rescale c (X i))) = mkMilnor f (rescale cInv (rescale c (X i))) from
        RingTheory.liftMilnor_mkMilnor _ _ _ _ _,
      rescale_rescale_of_mul_eq_one hmul]

@[simp, grind =]
theorem milnorDiagAut_mkMilnor (c : σ → k) (hc : ∀ i, IsUnit (c i)) (f : MvPolynomial σ k)
    (hf : rescale c f = f) (p : MvPolynomial σ k) :
    milnorDiagAut c hc f hf (mkMilnor f p) = mkMilnor f (rescale c p) :=
  RingTheory.liftMilnor_mkMilnor _ _ _ _ p

/-- On monomial residue classes, `milnorDiagAut c` acts by the monomial character
$\prod_{i \in \mathrm{supp}(d)} c_i^{d_i}$. -/
theorem milnorDiagAut_mkMilnor_monomial (c : σ → k) (hc : ∀ i, IsUnit (c i))
    (f : MvPolynomial σ k) (hf : rescale c f = f) (d : σ →₀ ℕ) :
    milnorDiagAut c hc f hf (mkMilnor f (monomial d 1)) =
      (∏ i ∈ d.support, c i ^ (d i)) • mkMilnor f (monomial d 1) := by
  rw [milnorDiagAut_mkMilnor, rescale_monomial, mul_one,
    show monomial d (d.prod fun i n ↦ c i ^ n) =
        (∏ i ∈ d.support, c i ^ (d i)) • monomial d (1 : k) by
      rw [smul_monomial, smul_eq_mul, mul_one]; rfl,
    AlgHom.map_smul_of_tower]

/-- The inverse of `milnorDiagAut c` acts on residue classes by rescaling by any pointwise inverse
tuple $b$ satisfying $c_i b_i = 1$. -/
theorem milnorDiagAut_symm_mkMilnor {c b : σ → k} (hc : ∀ i, IsUnit (c i)) (f : MvPolynomial σ k)
    (hf : rescale c f = f) (hcb : ∀ i, c i * b i = 1) (p : MvPolynomial σ k) :
    (milnorDiagAut c hc f hf).symm (mkMilnor f p) = mkMilnor f (rescale b p) := by
  apply (milnorDiagAut c hc f hf).injective
  rw [AlgEquiv.apply_symm_apply, milnorDiagAut_mkMilnor,
    rescale_rescale_of_mul_eq_one (fun i ↦ by rw [mul_comm, hcb i])]

/-- The diagonal automorphism `milnorDiagAut c` preserves every weighted graded piece $R(f)_m$,
inducing a $k$-linear automorphism of $R(f)_m$. -/
noncomputable def weightedJacobianPieceDiagEquiv (w : σ → M) (c : σ → k) (hc : ∀ i, IsUnit (c i))
    (f : MvPolynomial σ k) (hf : rescale c f = f) (m : M) :
    weightedJacobianPiece w f m ≃ₗ[k] weightedJacobianPiece w f m where
  toFun x := ⟨milnorDiagAut c hc f hf x.val, by
    obtain ⟨p, hp, hpx⟩ := mem_weightedJacobianPiece_iff.mp x.property
    rw [← hpx, milnorDiagAut_mkMilnor]
    exact mkMilnor_mem_weightedJacobianPiece (rescale_isWeightedHomogeneous c hp)⟩
  invFun x := ⟨(milnorDiagAut c hc f hf).symm x.val, by
    obtain ⟨p, hp, hpx⟩ := mem_weightedJacobianPiece_iff.mp x.property
    let cInv : σ → k := fun i ↦ (((hc i).unit⁻¹ : kˣ) : k)
    have hcb : ∀ i, c i * cInv i = 1 := fun i ↦ (hc i).mul_val_inv
    rw [← hpx, milnorDiagAut_symm_mkMilnor hc f hf hcb]
    exact mkMilnor_mem_weightedJacobianPiece (rescale_isWeightedHomogeneous cInv hp)⟩
  map_add' _ _ := by apply Subtype.ext; exact map_add _ _ _
  map_smul' _ _ := by apply Subtype.ext; exact AlgHom.map_smul_of_tower _ _ _
  left_inv x := by apply Subtype.ext; exact (milnorDiagAut c hc f hf).symm_apply_apply x.val
  right_inv x := by apply Subtype.ext; exact (milnorDiagAut c hc f hf).apply_symm_apply x.val

@[simp]
theorem coe_weightedJacobianPieceDiagEquiv_apply (w : σ → M) (c : σ → k) (hc : ∀ i, IsUnit (c i))
    (f : MvPolynomial σ k) (hf : rescale c f = f) (m : M)
    (x : weightedJacobianPiece w f m) :
    (weightedJacobianPieceDiagEquiv w c hc f hf m x : MilnorAlgebra f) =
      milnorDiagAut c hc f hf x.val := by
  rfl

@[simp]
theorem coe_weightedJacobianPieceDiagEquiv_symm_apply (w : σ → M) (c : σ → k)
    (hc : ∀ i, IsUnit (c i)) (f : MvPolynomial σ k) (hf : rescale c f = f) (m : M)
    (x : weightedJacobianPiece w f m) :
    ((weightedJacobianPieceDiagEquiv w c hc f hf m).symm x : MilnorAlgebra f) =
      (milnorDiagAut c hc f hf).symm x.val := by
  rfl

/-- On a monomial class of weight $m$, `weightedJacobianPieceDiagEquiv` acts by the diagonal
monomial character $\prod_{i \in \mathrm{supp}(d)} c_i^{d_i}$. -/
theorem weightedJacobianPieceDiagEquiv_mkMilnor_monomial (w : σ → M) (c : σ → k)
    (hc : ∀ i, IsUnit (c i)) (f : MvPolynomial σ k) (hf : rescale c f = f) {m : M}
    {d : σ →₀ ℕ} (hd : Finsupp.weight w d = m) :
    weightedJacobianPieceDiagEquiv w c hc f hf m
        ⟨mkMilnor f (monomial d 1), monomial_mem_weightedJacobianPiece hd 1⟩ =
      (∏ i ∈ d.support, c i ^ (d i)) •
        ⟨mkMilnor f (monomial d 1), monomial_mem_weightedJacobianPiece hd 1⟩ := by
  apply Subtype.ext
  simpa using milnorDiagAut_mkMilnor_monomial c hc f hf d

end DiagonalAutomorphisms

section EigenspaceDecomposition

variable {k σ M : Type*} [Field k] [AddCommMonoid M]

/-- If the eigenspaces of a linear endomorphism $T$ over a finite set $S$ of eigenvalues span the
ambient vector space $V$, then $V$ is the internal direct sum of those eigenspaces. -/
theorem isInternal_eigenspace_of_iSup_eq_top [DecidableEq k] {V : Type*} [AddCommGroup V]
    [Module k V] (T : Module.End k V) (S : Finset k) (hspan : ⨆ μ ∈ S, T.eigenspace μ = ⊤) :
    DirectSum.IsInternal (fun μ : S ↦ T.eigenspace (μ : k)) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨T.eigenspaces_iSupIndep.comp Subtype.val_injective, ?_⟩
  simpa [iSup_subtype] using hspan

/-- **Eigenspace dimension additivity**: if $V$ is finite-dimensional over $k$ and spanned by the
eigenspaces of $T$ for eigenvalues in a finite set $S$, then
$\dim_k V = \sum_{\mu \in S} \dim_k \ker(T - \mu I)$. -/
theorem finrank_eq_sum_finrank_eigenspace {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (T : Module.End k V) (S : Finset k)
    (hspan : ⨆ μ ∈ S, T.eigenspace μ = ⊤) :
    Module.finrank k V = ∑ μ ∈ S, Module.finrank k (T.eigenspace μ) := by
  classical
  have hint := isInternal_eigenspace_of_iSup_eq_top T S hspan
  let e : (⨁ μ : S, T.eigenspace (μ : k)) ≃ₗ[k] V :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap fun μ : S ↦ T.eigenspace (μ : k)) hint
  rw [← e.finrank_eq, Module.finrank_directSum]
  exact Finset.sum_coe_sort S (fun μ ↦ Module.finrank k (T.eigenspace μ))

/-- Each $\mu$-eigenspace of `weightedJacobianPieceDiagEquiv` on $R(f)_m$ is spanned by the classes
of monomials of weight $m$ whose diagonal character equals $\mu$. -/
theorem eigenspace_weightedJacobianPieceDiagEquiv_eq_span (w : σ → M) (c : σ → k)
    (hc : ∀ i, IsUnit (c i)) (f : MvPolynomial σ k) (hf : rescale c f = f) (m : M) (μ : k) :
    Module.End.eigenspace (weightedJacobianPieceDiagEquiv w c hc f hf m).toLinearMap μ =
      Submodule.span k
        {v : weightedJacobianPiece w f m |
          ∃ d : σ →₀ ℕ, Finsupp.weight w d = m ∧
            (∏ i ∈ d.support, c i ^ (d i)) = μ ∧ v.val = mkMilnor f (monomial d 1)} := by
  classical
  let T : Module.End k (weightedJacobianPiece w f m) :=
    (weightedJacobianPieceDiagEquiv w c hc f hf m).toLinearMap
  let ev : (σ →₀ ℕ) → k := fun d ↦ ∏ i ∈ d.support, c i ^ (d i)
  refine le_antisymm ?_ ?_
  · intro v hv
    obtain ⟨P, hP, hPv⟩ := mem_weightedJacobianPiece_iff.mp v.property
    let E : Finset k := insert μ (P.support.image ev)
    let Ppart : k → MvPolynomial σ k :=
      fun ν ↦ ∑ d ∈ P.support with ev d = ν, monomial d (P.coeff d)
    have hPpart_hom : ∀ ν, (Ppart ν).IsWeightedHomogeneous w m := fun ν ↦
      IsWeightedHomogeneous.sum _ _ _ fun d hd ↦
        isWeightedHomogeneous_monomial w d _ (hP (mem_support_iff.mp (Finset.mem_filter.mp hd).1))
    let vpart : k → weightedJacobianPiece w f m :=
      fun ν ↦ ⟨mkMilnor f (Ppart ν), mkMilnor_mem_weightedJacobianPiece (hPpart_hom ν)⟩
    have hvpart_eig : ∀ ν, vpart ν ∈ T.eigenspace ν := fun ν ↦ by
      rw [Module.End.mem_eigenspace_iff]
      apply Subtype.ext
      change milnorDiagAut c hc f hf (mkMilnor f (Ppart ν)) = ν • mkMilnor f (Ppart ν)
      simp only [Ppart, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hev : ev d = ν := (Finset.mem_filter.mp hd).2
      have hsmul : monomial d (P.coeff d) = P.coeff d • monomial d (1 : k) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hsmul, AlgHom.map_smul_of_tower, map_smul, milnorDiagAut_mkMilnor_monomial,
        smul_comm, ← hev]
    have hsum_P : ∑ ν ∈ E, Ppart ν = P := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := P.support) (t := E) (g := ev)
        (f := fun d ↦ monomial d (P.coeff d))
        (fun d hd ↦ Finset.mem_insert_of_mem (Finset.mem_image_of_mem ev hd))
      simpa [Ppart] using hfib.trans P.as_sum.symm
    have hsum_v : ∑ ν ∈ E, vpart ν = v := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change (∑ ν ∈ E, mkMilnor f (Ppart ν)) = v.val
      rw [← map_sum, hsum_P, hPv]
    have hdiff_eq : vpart μ - v = -(∑ ν ∈ E.erase μ, vpart ν) := by
      have htot := Finset.add_sum_erase E vpart (Finset.mem_insert_self μ _)
      rw [hsum_v] at htot
      exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, htot, sub_self])
    have hmem_left : vpart μ - v ∈ T.eigenspace μ := Submodule.sub_mem _ (hvpart_eig μ) hv
    have hmem_right : vpart μ - v ∈ ⨆ ν ≠ μ, T.eigenspace ν := by
      rw [hdiff_eq]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun ν hν ↦ ?_)
      exact Submodule.mem_iSup_of_mem ν
        (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hν) (hvpart_eig ν))
    have hv_eq : v = vpart μ :=
      (sub_eq_zero.mp (Submodule.disjoint_def.mp (T.eigenspaces_iSupIndep μ) _ hmem_left
        hmem_right)).symm
    rw [hv_eq]
    have hvpart_eq : vpart μ =
        ∑ d ∈ (P.support.filter fun d ↦ ev d = μ).attach,
          P.coeff d.val •
            (⟨mkMilnor f (monomial d.val 1),
              monomial_mem_weightedJacobianPiece
                (hP (mem_support_iff.mp (Finset.mem_filter.mp d.property).1)) 1⟩ :
              weightedJacobianPiece w f m) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change mkMilnor f (Ppart μ) = _
      simp only [Ppart, map_sum, Submodule.coe_smul_of_tower]
      rw [← Finset.sum_attach (P.support.filter fun d ↦ ev d = μ)]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← AlgHom.map_smul_of_tower, smul_monomial, smul_eq_mul, mul_one]
    rw [hvpart_eq]
    refine Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨d.val, hP (mem_support_iff.mp (Finset.mem_filter.mp d.property).1),
      (Finset.mem_filter.mp d.property).2, rfl⟩
  · rw [Submodule.span_le]
    rintro v ⟨d, hwd, hev, hv⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
    apply Subtype.ext
    change milnorDiagAut c hc f hf v.val = μ • v.val
    rw [hv, milnorDiagAut_mkMilnor_monomial, hev]

/-- **Internal eigenspace direct-sum decomposition of $R(f)_m$**: if every monomial of weight $m$
has diagonal character in a finite set $S \subseteq k$, then $R(f)_m$ is the internal direct sum
of the eigenspaces of `weightedJacobianPieceDiagEquiv` indexed by $S$. -/
theorem isInternal_eigenspace_weightedJacobianPieceDiagEquiv [DecidableEq k] (w : σ → M)
    (c : σ → k) (hc : ∀ i, IsUnit (c i)) (f : MvPolynomial σ k) (hf : rescale c f = f) (m : M)
    (S : Finset k)
    (hS : ∀ d : σ →₀ ℕ, Finsupp.weight w d = m → (∏ i ∈ d.support, c i ^ (d i)) ∈ S) :
    DirectSum.IsInternal (fun μ : S ↦
      Module.End.eigenspace
        (weightedJacobianPieceDiagEquiv w c hc f hf m).toLinearMap (μ : k)) := by
  refine isInternal_eigenspace_of_iSup_eq_top _ S ?_
  rw [eq_top_iff]
  intro v _
  obtain ⟨P, hP, hPv⟩ := mem_weightedJacobianPiece_iff.mp v.property
  have hv_sum : v = ∑ d ∈ P.support.attach,
      P.coeff d.val •
        (⟨mkMilnor f (monomial d.val 1),
          monomial_mem_weightedJacobianPiece (hP (mem_support_iff.mp d.property)) 1⟩ :
          weightedJacobianPiece w f m) := by
    apply Subtype.ext
    rw [← hPv]
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Submodule.coe_sum, ← Finset.sum_attach P.support]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, ← AlgHom.map_smul_of_tower, smul_monomial, smul_eq_mul,
      mul_one]
  rw [hv_sum]
  refine Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ ?_
  have hwd : Finsupp.weight w d.val = m := hP (mem_support_iff.mp d.property)
  let μ : k := ∏ i ∈ d.val.support, c i ^ (d.val i)
  refine Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem (hS d.val hwd) ?_)
  rw [Module.End.mem_eigenspace_iff]
  exact weightedJacobianPieceDiagEquiv_mkMilnor_monomial w c hc f hf hwd

/-- **Eigenspace dimension additivity on $R(f)_m$**: when $R(f)_m$ is finite-dimensional over $k$
and every monomial of weight $m$ has diagonal character in $S$,
$\dim_k R(f)_m = \sum_{\mu \in S} \dim_k R(f)_m^{(\mu)}$. -/
theorem finrank_weightedJacobianPiece_eq_sum_eigenspace (w : σ → M) (c : σ → k)
    (hc : ∀ i, IsUnit (c i)) (f : MvPolynomial σ k) (hf : rescale c f = f) (m : M)
    [Module.Finite k (weightedJacobianPiece w f m)] (S : Finset k)
    (hS : ∀ d : σ →₀ ℕ, Finsupp.weight w d = m → (∏ i ∈ d.support, c i ^ (d i)) ∈ S) :
    Module.finrank k (weightedJacobianPiece w f m) =
      ∑ μ ∈ S,
        Module.finrank k
          (Module.End.eigenspace (weightedJacobianPieceDiagEquiv w c hc f hf m).toLinearMap μ) := by
  classical
  have hint := isInternal_eigenspace_weightedJacobianPieceDiagEquiv w c hc f hf m S hS
  have hspan : ⨆ μ ∈ S,
      Module.End.eigenspace (weightedJacobianPieceDiagEquiv w c hc f hf m).toLinearMap μ = ⊤ := by
    have htop := hint.submodule_iSup_eq_top
    simpa [iSup_subtype] using htop
  exact finrank_eq_sum_finrank_eigenspace _ S hspan

end EigenspaceDecomposition

/-! ### Concrete witnesses over $\mathbb{Q}$ -/

section Witnesses

private lemma weierstrass_witness_pderivs :
    let f : MvPolynomial (Fin 4) ℚ := X 1 ^ 2 + X 0 ^ 3 + X 2 ^ 2 * X 3 ^ 2
    pderiv (0 : Fin 4) f = 3 * X 0 ^ 2 ∧
      pderiv (1 : Fin 4) f = 2 * X 1 ∧
      pderiv (2 : Fin 4) f = 2 * X 2 * X 3 ^ 2 ∧
      pderiv (3 : Fin 4) f = 2 * X 2 ^ 2 * X 3 := by
  intro f
  refine ⟨by simp [f, pderiv_X], by simp [f, pderiv_X],
    by simp [f, pderiv_X]; ring, by simp [f, pderiv_X]; ring⟩

/-- Concrete Brieskorn--Pham witness over $\mathbb{Q}$: for $f(x, y) = x^3 + y^2$ with weights
$(2, 3)$, the graded piece $R(f)_2$ is $1$-dimensional (nontrivial, spanned by $[x]$) while
$R(f)_3 = 0$ (since $[y] = 0$). -/
theorem brieskornPham_cusp_weighted_witness :
    let f : MvPolynomial (Fin 2) ℚ := brieskornPham ![3, 2]
    let w : Fin 2 → ℕ := ![2, 3]
    Nontrivial (weightedJacobianPiece w f 2) ∧
      Module.finrank ℚ (weightedJacobianPiece w f 2) = 1 ∧
      weightedJacobianPiece w f 3 = ⊥ ∧
      Module.finrank ℚ (weightedJacobianPiece w f 3) = 0 := by
  intro f w
  have ha₀ : ∀ i : Fin 2, ((![3, 2] i : ℕ) : ℚ) ≠ 0 := fun i ↦ by fin_cases i <;> norm_num
  have h2 : Module.finrank ℚ (weightedJacobianPiece w f 2) = 1 := by
    rw [finrank_weightedJacobianPiece_brieskornPham w ![3, 2] ha₀ 2, Nat.card_eq_fintype_card]
    decide
  have h3 : Module.finrank ℚ (weightedJacobianPiece w f 3) = 0 := by
    rw [finrank_weightedJacobianPiece_brieskornPham w ![3, 2] ha₀ 3, Nat.card_eq_fintype_card]
    decide
  have _ : Module.Finite ℚ (weightedJacobianPiece w f 3) :=
    finite_weightedJacobianPiece (fun i ↦ by fin_cases i <;> decide) f 3
  refine ⟨Module.nontrivial_of_finrank_pos (by rw [h2]; exact Nat.zero_lt_one), h2, ?_, h3⟩
  exact Submodule.finrank_eq_zero.mp h3

/-- Concrete four-variable Weierstrass congruence witness over $\mathbb{Q}$: for
$f(x, y, s, t) = y^2 + x^3 + s^2 t^2$ with weights $(4, 6, 3, 3)$ and modulus $c = 3$, the piece
$R(f)_5$ vanishes by the Weierstrass congruence criterion, whereas $R(f)_4$ is nontrivial
(containing $[x] \ne 0$). -/
theorem weierstrass_three_weights_witness :
    let f : MvPolynomial (Fin 4) ℚ := X 1 ^ 2 + X 0 ^ 3 + X 2 ^ 2 * X 3 ^ 2
    let w : Fin 4 → ℕ := ![4, 6, 3, 3]
    weightedJacobianPiece w f 5 = ⊥ ∧
      Nontrivial (weightedJacobianPiece w f 4) ∧
      weightedJacobianPiece w f 4 ≠ ⊥ := by
  intro f w
  obtain ⟨hp0, hp1, hp2, hp3⟩ := weierstrass_witness_pderivs
  have hy : (X 1 : MvPolynomial (Fin 4) ℚ) ∈ jacobianIdeal f := by
    have hmem := RingTheory.derivation_mem_jacobianIdeal (MvPolynomial.pderiv (R := ℚ)) f 1
    rw [hp1] at hmem
    have hmul := Ideal.mul_mem_left _ (C (2⁻¹ : ℚ)) hmem
    convert hmul using 1
    rw [← mul_assoc, show C (2⁻¹ : ℚ) * (2 : MvPolynomial (Fin 4) ℚ) = 1 by
      rw [show (2 : MvPolynomial (Fin 4) ℚ) = C 2 from rfl, ← map_mul]; norm_num, one_mul]
  have hx : (X 0 : MvPolynomial (Fin 4) ℚ) ^ 2 ∈ jacobianIdeal f := by
    have hmem := RingTheory.derivation_mem_jacobianIdeal (MvPolynomial.pderiv (R := ℚ)) f 0
    rw [hp0] at hmem
    have hmul := Ideal.mul_mem_left _ (C (3⁻¹ : ℚ)) hmem
    convert hmul using 1
    rw [← mul_assoc, show C (3⁻¹ : ℚ) * (3 : MvPolynomial (Fin 4) ℚ) = 1 by
      rw [show (3 : MvPolynomial (Fin 4) ℚ) = C 3 from rfl, ← map_mul]; norm_num, one_mul]
  have h5 : weightedJacobianPiece w f 5 = ⊥ :=
    weightedJacobianPiece_eq_bot_weierstrass (c := 3) hy hx (by decide) (by decide) (by decide)
      (by decide)
  have hx0_ne : mkMilnor f (X 0 : MvPolynomial (Fin 4) ℚ) ≠ 0 := by
    intro h0
    have hmem : (X 0 : MvPolynomial (Fin 4) ℚ) ∈ jacobianIdeal f :=
      RingTheory.mkMilnor_eq_zero_iff.mp h0
    let ev : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] Polynomial ℚ := aeval ![Polynomial.X, 0, 0, 0]
    let I : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X ^ 2}
    have hle : jacobianIdeal f ≤ I.comap ev.toRingHom := by
      rw [RingTheory.jacobianIdeal_le_iff]
      intro i
      fin_cases i
      · change ev (pderiv 0 f) ∈ I
        rw [hp0]; simp only [ev, map_mul, map_pow, map_ofNat, aeval_X, Matrix.cons_val_zero]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · change ev (pderiv 1 f) ∈ I; rw [hp1]; simp [ev]
      · change ev (pderiv 2 f) ∈ I; rw [hp2]; simp [ev]
      · change ev (pderiv 3 f) ∈ I; rw [hp3]; simp [ev]
    have hX : Polynomial.X ∈ I := by simpa [ev] using hle hmem
    rw [Ideal.mem_span_singleton] at hX
    obtain ⟨q, hq⟩ := hX
    have hdeg := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) hq
    simp [Polynomial.coeff_X, pow_two, mul_assoc] at hdeg
  have hx0_mem : mkMilnor f (X 0 : MvPolynomial (Fin 4) ℚ) ∈ weightedJacobianPiece w f 4 :=
    mkMilnor_mem_weightedJacobianPiece (isWeightedHomogeneous_X ℚ w 0)
  refine ⟨h5, ⟨⟨⟨mkMilnor f (X 0), hx0_mem⟩, 0, fun h ↦ hx0_ne (congrArg Subtype.val h)⟩⟩, ?_⟩
  intro hbot; rw [hbot] at hx0_mem; exact hx0_ne hx0_mem

/-- Concrete Steenbrink kernel and diagonal involution witness over $\mathbb{Q}$: for
$f = y^2 + x^3 + s^2 t^2$ and $g = y^2 + x^3$ under $t \mapsto 0$ (`evalZeroOn {3}`) with weights
$(4, 6, 3, 3)$, the degree-$3$ Steenbrink kernel is nontrivial (containing $[t] \ne 0$), the
degree-$5$ kernel vanishes, and the diagonal involution $(x, y, s, t) \mapsto (x, -y, s, -t)$
splits $R(f)_3$ into $+1$ and $-1$ eigenspaces whose dimensions sum to
$\dim_{\mathbb{Q}} R(f)_3$. -/
theorem steenbrinkKernel_and_diagAut_witness :
    ∃ (f g : MvPolynomial (Fin 4) ℚ) (hφ : ∀ i, evalZeroOn ({3} : Set (Fin 4)) (pderiv i f) ∈
        jacobianIdeal g) (hf : rescale (![1, -1, 1, -1] : Fin 4 → ℚ) f = f),
      let w : Fin 4 → ℕ := ![4, 6, 3, 3]
      let hc : ∀ i : Fin 4, IsUnit ((![1, -1, 1, -1] : Fin 4 → ℚ) i) :=
        fun i ↦ by fin_cases i <;> norm_num
      Nontrivial (steenbrinkKernel w f g (evalZeroOn {3}) hφ 3) ∧
      steenbrinkKernel w f g (evalZeroOn {3}) hφ 5 = ⊥ ∧
      Module.finrank ℚ (weightedJacobianPiece w f 3) =
        Module.finrank ℚ
            (Module.End.eigenspace
              (weightedJacobianPieceDiagEquiv w (![1, -1, 1, -1]) hc f hf 3).toLinearMap 1) +
          Module.finrank ℚ
            (Module.End.eigenspace
              (weightedJacobianPieceDiagEquiv w (![1, -1, 1, -1]) hc f hf 3).toLinearMap (-1)) := by
  let f : MvPolynomial (Fin 4) ℚ := X 1 ^ 2 + X 0 ^ 3 + X 2 ^ 2 * X 3 ^ 2
  let g : MvPolynomial (Fin 4) ℚ := X 1 ^ 2 + X 0 ^ 3
  let w : Fin 4 → ℕ := ![4, 6, 3, 3]
  let c : Fin 4 → ℚ := ![1, -1, 1, -1]
  obtain ⟨hp0, hp1, hp2, hp3⟩ := weierstrass_witness_pderivs
  have hgp0 : pderiv (0 : Fin 4) g = 3 * X 0 ^ 2 := by simp [g, pderiv_X]
  have hgp1 : pderiv (1 : Fin 4) g = 2 * X 1 := by simp [g, pderiv_X]
  have hφ : ∀ i : Fin 4, evalZeroOn ({3} : Set (Fin 4)) (pderiv i f) ∈ jacobianIdeal g := by
    intro i
    fin_cases i
    · change evalZeroOn ({3} : Set (Fin 4)) (pderiv 0 f) ∈ jacobianIdeal g
      rw [hp0, map_mul, map_pow, map_ofNat, evalZeroOn_X_of_notMem (by decide), ← hgp0]
      exact RingTheory.derivation_mem_jacobianIdeal (MvPolynomial.pderiv (R := ℚ)) g 0
    · change evalZeroOn ({3} : Set (Fin 4)) (pderiv 1 f) ∈ jacobianIdeal g
      rw [hp1, map_mul, map_ofNat, evalZeroOn_X_of_notMem (by decide), ← hgp1]
      exact RingTheory.derivation_mem_jacobianIdeal (MvPolynomial.pderiv (R := ℚ)) g 1
    · change evalZeroOn ({3} : Set (Fin 4)) (pderiv 2 f) ∈ jacobianIdeal g
      rw [hp2, map_mul, map_pow, evalZeroOn_X_of_mem (by decide)]; simp
    · change evalZeroOn ({3} : Set (Fin 4)) (pderiv 3 f) ∈ jacobianIdeal g
      rw [hp3, map_mul, evalZeroOn_X_of_mem (by decide)]; simp
  have hf : rescale c f = f := by
    simp only [f, map_add, map_mul, map_pow, rescale_X, c]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_one, one_mul,
      map_neg]
    ring
  refine ⟨f, g, hφ, hf, ?_, ?_, ?_⟩
  · have ht_ne : mkMilnor f (X 3 : MvPolynomial (Fin 4) ℚ) ≠ 0 := by
      intro h0
      have hmem : (X 3 : MvPolynomial (Fin 4) ℚ) ∈ jacobianIdeal f :=
        RingTheory.mkMilnor_eq_zero_iff.mp h0
      let ev : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] ℚ := aeval ![0, 0, 0, 1]
      have hle : jacobianIdeal f ≤ RingHom.ker ev.toRingHom := by
        rw [RingTheory.jacobianIdeal_le_iff]
        intro i
        fin_cases i
        · change ev (pderiv 0 f) = 0; rw [hp0]; simp [ev]
        · change ev (pderiv 1 f) = 0; rw [hp1]; simp [ev]
        · change ev (pderiv 2 f) = 0; rw [hp2]; simp [ev]
        · change ev (pderiv 3 f) = 0; rw [hp3]; simp [ev]
      have h1 : ev (X 3 : MvPolynomial (Fin 4) ℚ) = 0 := hle hmem
      simp [ev] at h1
    have ht_mem : mkMilnor f (X 3 : MvPolynomial (Fin 4) ℚ) ∈
        steenbrinkKernel w f g (evalZeroOn {3}) hφ 3 := by
      rw [mem_steenbrinkKernel_iff]
      refine ⟨mkMilnor_mem_weightedJacobianPiece (isWeightedHomogeneous_X ℚ w 3), ?_⟩
      rw [steenbrinkRestrictionMap_mkMilnor, evalZeroOn_X_of_mem (by decide), map_zero]
    exact ⟨⟨⟨mkMilnor f (X 3), ht_mem⟩, 0, fun h ↦ ht_ne (congrArg Subtype.val h)⟩⟩
  · exact steenbrinkKernel_eq_bot_of_weightedJacobianPiece_eq_bot
      weierstrass_three_weights_witness.1
  · let hc : ∀ i : Fin 4, IsUnit (c i) := fun i ↦ by fin_cases i <;> norm_num [c]
    have _ : Module.Finite ℚ (weightedJacobianPiece w f 3) :=
      finite_weightedJacobianPiece (fun i ↦ by fin_cases i <;> decide) f 3
    have hS : ∀ d : Fin 4 →₀ ℕ, Finsupp.weight w d = 3 →
        (∏ i ∈ d.support, c i ^ (d i)) ∈ ({1, -1} : Finset ℚ) := by
      intro d _
      have hsq : (∏ i ∈ d.support, c i ^ (d i)) ^ 2 = 1 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        rw [← pow_mul, mul_comm, pow_mul]
        have hci : c i ^ 2 = 1 := by fin_cases i <;> norm_num [c]
        rw [hci, one_pow]
      rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
    have hsum := finrank_weightedJacobianPiece_eq_sum_eigenspace w c hc f hf 3 {1, -1} hS
    simpa [Finset.sum_pair (show (1 : ℚ) ≠ -1 by norm_num)] using hsum

end Witnesses

end MvPolynomial
