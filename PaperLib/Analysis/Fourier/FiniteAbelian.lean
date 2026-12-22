module

public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Discrete Fourier Transform, Donoho–Stark Uncertainty, and Subgroup Annihilator Duality

On a finite additive abelian group $G$ with Pontryagin dual group $\widehat{G} =
\mathrm{Hom}_{\mathbb{Z}}(G, \mathbb{C}^\times)$ (`AddChar G ℂ`), harmonic analysis becomes finite
and algebraic while retaining full Parseval–Plancherel unitarity, convolution diagonalization, and
support uncertainty principles. Building on `Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality`
and `Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality` (including dual cardinality
`AddChar.card_eq : Fintype.card (AddChar G ℂ) = Fintype.card G`), this module develops:

1. **Discrete Fourier transform, inverse transform, and discrete convolution**:
   vector-valued `AddChar.dft`, `AddChar.dftInv`, their linear maps `AddChar.dftLM` and
   `AddChar.dftInvLM`, the linear isomorphism `AddChar.dftLinearEquiv`, and scalar convolution
   `AddChar.discreteConv`.
2. **Character orthogonality, Fourier inversion, Parseval–Plancherel, and convolution**:
   primal and dual conjugate-product character sums (`AddChar.sum_star_mul_eq_ite`,
   `AddChar.sum_char_star_mul_eq_ite`), exact inversion (`AddChar.dftInv_dft`,
   `AddChar.dft_dftInv`), sesquilinear and norm-square Parseval–Plancherel identities on complex
   inner product spaces (`AddChar.sum_inner_dft_eq`, `AddChar.sum_norm_dft_sq_eq`), and
   multiplicativity of `AddChar.dft` on `AddChar.discreteConv` (`AddChar.dft_discreteConv`).
3. **Donoho–Stark discrete support uncertainty**:
   for every non-zero $f \colon G \to \mathbb{C}$, the multiplicative support lower bound
   $|G| \le |\mathrm{supp}(f)| \cdot |\mathrm{supp}(\mathcal{F}_G f)|$
   (`AddChar.card_le_ncard_support_mul_ncard_support_dft`) and the arithmetic-geometric additive
   lower bound $2\sqrt{|G|} \le |\mathrm{supp}(f)| + |\mathrm{supp}(\mathcal{F}_G f)|$
   (`AddChar.two_mul_sqrt_card_le_ncard_support_add_ncard_support_dft`).
4. **Subgroup orthogonal annihilator duality, coset saturation, and non-saturation witness**:
   the orthogonal annihilator subgroup `AddSubgroup.orthogonalAnnihilator`, the discrete Fourier
   transform of subgroup indicators (`AddChar.dft_indicator_subgroup`), Lagrange-type cardinality
   duality $|H| \cdot |H^\perp| = |G|$ (`AddSubgroup.card_mul_card_orthogonalAnnihilator`), exact
   Donoho–Stark saturation on modulated coset indicators `AddChar.modulatedCosetIndicator`, and
   the strict non-saturation witness `AddChar.zmodThreeTwoPoint` on $\mathbb{Z}/3\mathbb{Z}$ with
   support product $2 \cdot 3 = 6 > 3$.

## Main declarations

* `AddChar.dft`, `AddChar.dftLM`, `AddChar.dftInv`, `AddChar.dftInvLM`, `AddChar.dftLinearEquiv`:
  discrete Fourier transform, inverse transform, and $\mathbb{C}$-linear isomorphism.
* `AddChar.discreteConv`, `AddChar.dft_discreteConv`: discrete convolution and multiplicativity.
* `AddChar.sum_star_mul_eq_ite`, `AddChar.sum_char_star_mul_eq_ite`: conjugate character sums.
* `AddChar.sum_inner_dft_eq`, `AddChar.sum_norm_dft_sq_eq`: Parseval–Plancherel identities.
* `AddChar.card_le_ncard_support_mul_ncard_support_dft`,
  `AddChar.two_mul_sqrt_card_le_ncard_support_add_ncard_support_dft`, `AddChar.donoho_stark`:
  Donoho–Stark multiplicative and additive support uncertainty bounds.
* `AddSubgroup.orthogonalAnnihilator`, `AddChar.dft_indicator_subgroup`,
  `AddSubgroup.card_mul_card_orthogonalAnnihilator`: subgroup annihilator Lagrange duality.
* `AddChar.modulatedCosetIndicator`, `AddChar.zmodThreeTwoPoint`: modulated coset Donoho–Stark
  extremizers and strict non-saturation witness on $\mathbb{Z}/3\mathbb{Z}$.

## References

* Tao Zhang, *Fuglede's conjecture holds in $\mathbb{Z}_{p}\times\mathbb{Z}_{p^{n}}$*,
  arXiv:2109.08400 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ComplexConjugate InnerProductSpace

namespace AddSubgroup

/-- The orthogonal annihilator $H^\perp = \{\chi \in \widehat{G} : \forall h \in H,\; \chi(h) = 1\}$
of an additive subgroup $H \le G$ inside the dual group $\widehat{G} = \mathrm{AddChar}(G,
\mathbb{C})$. -/
def orthogonalAnnihilator {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) : AddSubgroup (AddChar G ℂ) where
  carrier := {χ : AddChar G ℂ | ∀ h ∈ H, χ h = 1}
  zero_mem' h _ := AddChar.zero_apply h
  add_mem' {χ ψ} hχ hψ h hh := by rw [AddChar.add_apply, hχ h hh, hψ h hh, mul_one]
  neg_mem' {χ} hχ h hh := by rw [AddChar.neg_apply, hχ (-h) (H.neg_mem hh)]

/-- Definitional carrier equation for `AddSubgroup.orthogonalAnnihilator`. -/
theorem orthogonalAnnihilator_def {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    (H.orthogonalAnnihilator : Set (AddChar G ℂ)) =
      {χ : AddChar G ℂ | ∀ h ∈ H, χ h = 1} := by
  rfl

/-- Membership in `AddSubgroup.orthogonalAnnihilator` holds iff the character vanishes on `H`. -/
@[simp, grind =]
theorem mem_orthogonalAnnihilator_iff {G : Type*} [AddCommGroup G]
    {H : AddSubgroup G} {χ : AddChar G ℂ} :
    χ ∈ H.orthogonalAnnihilator ↔ ∀ h ∈ H, χ h = 1 := by
  rfl

/-- The orthogonal annihilator of the trivial subgroup `⊥` is the entire dual group `⊤`. -/
@[simp] theorem orthogonalAnnihilator_bot (G : Type*) [AddCommGroup G] :
    (⊥ : AddSubgroup G).orthogonalAnnihilator = ⊤ := by ext χ; simp

/-- The orthogonal annihilator of the whole group `⊤` is the trivial dual subgroup `⊥`. -/
@[simp] theorem orthogonalAnnihilator_top {G : Type*} [AddCommGroup G] :
    (⊤ : AddSubgroup G).orthogonalAnnihilator = ⊥ := by ext χ; simp [DFunLike.ext_iff]

/-- Inclusion-reversing monotonicity of `AddSubgroup.orthogonalAnnihilator`. -/
theorem orthogonalAnnihilator_antitone {G : Type*} [AddCommGroup G] :
    Antitone (orthogonalAnnihilator (G := G)) :=
  fun _ _ hle _ hχ x hx ↦ hχ x (hle hx)

end AddSubgroup

namespace AddChar

/-! ### Discrete Fourier Transform, Inverse Transform, and Discrete Convolution -/

section Defs

variable {G E : Type*} [AddCommGroup G] [Fintype G]

section Module

variable [AddCommMonoid E] [Module ℂ E]

/-- The discrete Fourier transform $\mathcal{F}_G \colon (G \to E) \to (\widehat{G} \to E)$ on a
finite additive abelian group $G$ with values in a $\mathbb{C}$-module $E$, defined by
$(\mathcal{F}_G f)(\chi) = \sum_{x \in G} \chi(-x) \cdot f(x)$. -/
noncomputable def dft (f : G → E) (χ : AddChar G ℂ) : E :=
  ∑ x : G, χ (-x) • f x

/-- Function-level definitional formula for `AddChar.dft`. -/
theorem dft_def (f : G → E) :
    dft f = fun χ : AddChar G ℂ ↦ ∑ x : G, χ (-x) • f x := by rfl

/-- Pointwise evaluation formula for `AddChar.dft`. -/
@[simp, grind =] theorem dft_apply (f : G → E) (χ : AddChar G ℂ) :
    dft f χ = ∑ x : G, χ (-x) • f x := by rfl

/-- The discrete Fourier transform of the zero function is zero. -/
@[simp]
theorem dft_zero : dft (0 : G → E) = 0 := by ext χ; simp

/-- Additivity of `AddChar.dft`: $\mathcal{F}_G(f + g) = \mathcal{F}_G f + \mathcal{F}_G g$. -/
theorem dft_add (f g : G → E) : dft (f + g) = dft f + dft g := by
  ext χ; simp [Finset.sum_add_distrib, smul_add]

/-- Complex scalar homogeneity of `AddChar.dft`: $\mathcal{F}_G(c \cdot f) = c \cdot
\mathcal{F}_G f$. -/
theorem dft_smul (c : ℂ) (f : G → E) : dft (c • f) = c • dft f := by
  ext χ; simp [Finset.smul_sum, smul_comm c]

/-- Evaluation of `AddChar.dft f` at the trivial character `0` sums `f` over `G`. -/
theorem dft_apply_zero (f : G → E) : dft f 0 = ∑ x : G, f x := by simp

variable (G E) in
/-- The discrete Fourier transform bundled as a $\mathbb{C}$-linear map
$(G \to E) \to_{\mathbb{C}} (\widehat{G} \to E)$. -/
noncomputable def dftLM : (G → E) →ₗ[ℂ] AddChar G ℂ → E where
  toFun := dft
  map_add' := dft_add
  map_smul' := dft_smul

/-- Definitional constructor formula for `AddChar.dftLM`. -/
theorem dftLM_def : dftLM G E = ⟨⟨dft, dft_add⟩, dft_smul⟩ := by rfl

/-- Evaluation of `AddChar.dftLM` agrees with `AddChar.dft`. -/
@[simp, grind =] theorem dftLM_apply (f : G → E) : dftLM G E f = dft f := by rfl

/-- The inverse discrete Fourier transform $\mathcal{F}_G^{-1} \colon (\widehat{G} \to E) \to
(G \to E)$ on a finite additive abelian group $G$, defined by
$(\mathcal{F}_G^{-1} F)(x) = |G|^{-1} \sum_{\chi \in \widehat{G}} \chi(x) \cdot F(\chi)$. -/
noncomputable def dftInv (F : AddChar G ℂ → E) (x : G) : E :=
  (Fintype.card G : ℂ)⁻¹ • ∑ χ : AddChar G ℂ, χ x • F χ

/-- Function-level definitional formula for `AddChar.dftInv`. -/
theorem dftInv_def (F : AddChar G ℂ → E) :
    dftInv F =
      fun x : G ↦ (Fintype.card G : ℂ)⁻¹ • ∑ χ : AddChar G ℂ, χ x • F χ := by rfl

/-- Pointwise evaluation formula for `AddChar.dftInv`. -/
@[simp, grind =] theorem dftInv_apply (F : AddChar G ℂ → E) (x : G) :
    dftInv F x = (Fintype.card G : ℂ)⁻¹ • ∑ χ : AddChar G ℂ, χ x • F χ := by rfl

/-- The inverse discrete Fourier transform of the zero function is zero. -/
@[simp]
theorem dftInv_zero : dftInv (0 : AddChar G ℂ → E) = 0 := by ext x; simp

/-- Additivity of `AddChar.dftInv`:
$\mathcal{F}_G^{-1}(F_1 + F_2) = \mathcal{F}_G^{-1} F_1 + \mathcal{F}_G^{-1} F_2$. -/
theorem dftInv_add (F₁ F₂ : AddChar G ℂ → E) :
    dftInv (F₁ + F₂) = dftInv F₁ + dftInv F₂ := by
  ext x; simp [Finset.sum_add_distrib, smul_add]

/-- Complex scalar homogeneity of `AddChar.dftInv`:
$\mathcal{F}_G^{-1}(c \cdot F) = c \cdot \mathcal{F}_G^{-1} F$. -/
theorem dftInv_smul (c : ℂ) (F : AddChar G ℂ → E) :
    dftInv (c • F) = c • dftInv F := by
  ext x; simp [Finset.smul_sum, smul_comm c]

/-- Evaluation of `AddChar.dftInv F` at `0 : G` averages `F` over `AddChar G ℂ`. -/
theorem dftInv_apply_zero (F : AddChar G ℂ → E) :
    dftInv F 0 = (Fintype.card G : ℂ)⁻¹ • ∑ χ : AddChar G ℂ, F χ := by simp

variable (G E) in
/-- The inverse discrete Fourier transform bundled as a $\mathbb{C}$-linear map
$(\widehat{G} \to E) \to_{\mathbb{C}} (G \to E)$. -/
noncomputable def dftInvLM : (AddChar G ℂ → E) →ₗ[ℂ] G → E where
  toFun := dftInv
  map_add' := dftInv_add
  map_smul' := dftInv_smul

/-- Definitional constructor formula for `AddChar.dftInvLM`. -/
theorem dftInvLM_def : dftInvLM G E = ⟨⟨dftInv, dftInv_add⟩, dftInv_smul⟩ := by rfl

/-- Evaluation of `AddChar.dftInvLM` agrees with `AddChar.dftInv`. -/
@[simp, grind =] theorem dftInvLM_apply (F : AddChar G ℂ → E) : dftInvLM G E F = dftInv F := by rfl

end Module

section AddCommGroupModule

variable [AddCommGroup E] [Module ℂ E]

/-- Negation equivariance of `AddChar.dft`: $\mathcal{F}_G(-f) = -\mathcal{F}_G f$. -/
@[simp] theorem dft_neg (f : G → E) : dft (-f) = -dft f := (dftLM G E).map_neg f

/-- Subtractivity of `AddChar.dft`: $\mathcal{F}_G(f - g) = \mathcal{F}_G f - \mathcal{F}_G g$. -/
theorem dft_sub (f g : G → E) : dft (f - g) = dft f - dft g := (dftLM G E).map_sub f g

/-- Negation equivariance of `AddChar.dftInv`: $\mathcal{F}_G^{-1}(-F) = -\mathcal{F}_G^{-1} F$. -/
@[simp] theorem dftInv_neg (F : AddChar G ℂ → E) : dftInv (-F) = -dftInv F :=
  (dftInvLM G E).map_neg F

/-- Subtractivity of `AddChar.dftInv`:
$\mathcal{F}_G^{-1}(F_1 - F_2) = \mathcal{F}_G^{-1} F_1 - \mathcal{F}_G^{-1} F_2$. -/
theorem dftInv_sub (F₁ F₂ : AddChar G ℂ → E) :
    dftInv (F₁ - F₂) = dftInv F₁ - dftInv F₂ := (dftInvLM G E).map_sub F₁ F₂

/-- Translating $f$ by $x_0$ modulates its discrete Fourier transform by $\chi(-x_0)$:
$(\mathcal{F}_G(x \mapsto f(x - x_0)))(\chi) = \chi(-x_0) \cdot (\mathcal{F}_G f)(\chi)$. -/
theorem dft_translate (f : G → E) (x₀ : G) (χ : AddChar G ℂ) :
    dft (fun x ↦ f (x - x₀)) χ = χ (-x₀) • dft f χ := by
  rw [dft_apply, dft_apply, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.subRight x₀) _ _ fun x ↦ ?_
  rw [Equiv.subRight_apply, smul_smul, ← map_add_eq_mul]
  congr 2; abel

/-- Modulating $f$ by an additive character $\chi_0 \in \widehat{G}$ shifts its discrete Fourier
transform: $(\mathcal{F}_G(\chi_0 \cdot f))(\chi) = (\mathcal{F}_G f)(\chi - \chi_0)$. -/
theorem dft_char_smul (χ₀ : AddChar G ℂ) (f : G → E) (χ : AddChar G ℂ) :
    dft (fun x ↦ χ₀ x • f x) χ = dft f (χ - χ₀) := by
  rw [dft_apply, dft_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_smul, sub_apply, neg_neg, mul_comm]

end AddCommGroupModule

/-- Discrete convolution $(f * g)(x) = \sum_{y \in G} f(y)\,g(x - y)$ of complex-valued functions on
a finite additive abelian group $G$. -/
def discreteConv (f g : G → ℂ) (x : G) : ℂ :=
  ∑ y : G, f y * g (x - y)

/-- Function-level definitional formula for `AddChar.discreteConv`. -/
theorem discreteConv_def (f g : G → ℂ) :
    discreteConv f g = fun x : G ↦ ∑ y : G, f y * g (x - y) := by rfl

/-- Pointwise evaluation formula for `AddChar.discreteConv`. -/
@[simp, grind =] theorem discreteConv_apply (f g : G → ℂ) (x : G) :
    discreteConv f g x = ∑ y : G, f y * g (x - y) := by rfl

/-- Discrete convolution with `0` on the left vanishes identically. -/
@[simp] theorem discreteConv_zero_left (g : G → ℂ) : discreteConv 0 g = 0 := by ext x; simp

/-- Discrete convolution with `0` on the right vanishes identically. -/
@[simp] theorem discreteConv_zero_right (f : G → ℂ) : discreteConv f 0 = 0 := by ext x; simp

/-- Commutativity of scalar discrete convolution on a finite additive abelian group. -/
theorem discreteConv_comm (f g : G → ℂ) : discreteConv f g = discreteConv g f := by
  ext x; rw [discreteConv_apply, discreteConv_apply]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_
  rw [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

end Defs

/-! ### Character Orthogonality, Inversion, Parseval–Plancherel, and Convolution -/

section InversionAndPlancherel

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Primal character orthogonality on a finite additive abelian group $G$: for characters
$\chi, \psi \in \widehat{G}$, the conjugate-product sum $\sum_{z \in G} \overline{\chi(z)}\,\psi(z)$
equals $|G|$ when $\chi = \psi$ and $0$ when $\chi \neq \psi$. -/
theorem sum_star_mul_eq_ite {χ ψ : AddChar G ℂ} [Decidable (χ = ψ)] :
    ∑ z : G, star (χ z) * ψ z = if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  classical
  have hterm (z : G) : star (χ z) * ψ z = (ψ - χ) z := by
    rw [sub_apply, map_neg_eq_inv, inv_apply_eq_conj, RCLike.star_def, mul_comm]
  simp_rw [hterm]
  rw [sum_eq_ite]
  by_cases h : χ = ψ
  · subst h; simp
  · have hsub : ψ - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hsub]

/-- Dual character orthogonality on a finite additive abelian group $G$: for elements $x, y \in G$,
the dual conjugate-product sum $\sum_{\chi \in \widehat{G}} \overline{\chi(x)}\,\chi(y)$ equals
$|G|$ when $x = y$ and $0$ when $x \neq y$. -/
theorem sum_char_star_mul_eq_ite {x y : G} [Decidable (x = y)] :
    ∑ χ : AddChar G ℂ, star (χ x) * χ y = if x = y then (Fintype.card G : ℂ) else 0 := by
  classical
  have hterm (χ : AddChar G ℂ) : star (χ x) * χ y = χ (y - x) := by
    rw [sub_eq_add_neg, map_add_eq_mul, map_neg_eq_inv, inv_apply_eq_conj, RCLike.star_def,
      mul_comm]
  simp_rw [hterm]
  rw [sum_apply_eq_ite]
  by_cases h : x = y
  · subst h; simp
  · have hsub : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hsub]

section VectorInversion

variable {E : Type*} [AddCommMonoid E] [Module ℂ E]

/-- Pointwise left Fourier inversion on a finite additive abelian group:
$(\mathcal{F}_G^{-1}(\mathcal{F}_G f))(x) = f(x)$. -/
theorem dftInv_dft_apply (f : G → E) (x : G) : dftInv (dft f) x = f x := by
  classical
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [dftInv_apply, dft_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hinner (y : G) :
      (∑ χ : AddChar G ℂ, ((Fintype.card G : ℂ)⁻¹ * (χ x * χ (-y))) • f y) =
        ((Fintype.card G : ℂ)⁻¹ * if y = x then (Fintype.card G : ℂ) else 0) • f y := by
    rw [← Finset.sum_smul, ← Finset.mul_sum, ← sum_char_star_mul_eq_ite (x := y) (y := x)]
    congr 2
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [map_neg_eq_inv, inv_apply_eq_conj, RCLike.star_def, mul_comm]
  simp_rw [hinner]
  have hsum :
      ∑ y : G,
          ((Fintype.card G : ℂ)⁻¹ * if y = x then (Fintype.card G : ℂ) else 0) • f y =
        ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)) • f x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx]
    · intro hmem; exact absurd (Finset.mem_univ x) hmem
  rw [hsum, inv_mul_cancel₀ hcard, one_smul]

/-- Exact left Fourier inversion on a finite additive abelian group:
$\mathcal{F}_G^{-1}(\mathcal{F}_G f) = f$. -/
@[simp]
theorem dftInv_dft (f : G → E) : dftInv (dft f) = f :=
  funext (dftInv_dft_apply f)

/-- Pointwise right Fourier inversion on a finite additive abelian group:
$(\mathcal{F}_G(\mathcal{F}_G^{-1} F))(\psi) = F(\psi)$. -/
theorem dft_dftInv_apply (F : AddChar G ℂ → E) (ψ : AddChar G ℂ) :
    dft (dftInv F) ψ = F ψ := by
  classical
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [dft_apply, dftInv_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hinner (χ : AddChar G ℂ) :
      (∑ x : G, (ψ (-x) * ((Fintype.card G : ℂ)⁻¹ * χ x)) • F χ) =
        ((Fintype.card G : ℂ)⁻¹ * if ψ = χ then (Fintype.card G : ℂ) else 0) • F χ := by
    have hpull : (∑ x : G, ψ (-x) * ((Fintype.card G : ℂ)⁻¹ * χ x)) =
        (Fintype.card G : ℂ)⁻¹ * ∑ x : G, star (ψ x) * χ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_neg_eq_inv, inv_apply_eq_conj, RCLike.star_def]
      ring
    rw [← Finset.sum_smul, hpull, sum_star_mul_eq_ite (χ := ψ) (ψ := χ)]
  simp_rw [hinner]
  have hsum :
      ∑ χ : AddChar G ℂ,
          ((Fintype.card G : ℂ)⁻¹ * if ψ = χ then (Fintype.card G : ℂ) else 0) • F χ =
        ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)) • F ψ := by
    rw [Finset.sum_eq_single ψ]
    · simp
    · intro χ _ hχψ; simp [Ne.symm hχψ]
    · intro hmem; exact absurd (Finset.mem_univ ψ) hmem
  rw [hsum, inv_mul_cancel₀ hcard, one_smul]

/-- Exact right Fourier inversion on a finite additive abelian group:
$\mathcal{F}_G(\mathcal{F}_G^{-1} F) = F$. -/
@[simp]
theorem dft_dftInv (F : AddChar G ℂ → E) : dft (dftInv F) = F :=
  funext (dft_dftInv_apply F)

variable (G E) in
/-- The discrete Fourier transform bundled as a $\mathbb{C}$-linear isomorphism
$(G \to E) \simeq_{\mathbb{C}} (\widehat{G} \to E)$, with explicit inverse `AddChar.dftInv`. -/
noncomputable def dftLinearEquiv : (G → E) ≃ₗ[ℂ] AddChar G ℂ → E where
  toLinearMap := dftLM G E
  invFun := dftInv
  left_inv := dftInv_dft
  right_inv := dft_dftInv

/-- The underlying linear map of `AddChar.dftLinearEquiv` is `AddChar.dftLM`. -/
theorem dftLinearEquiv_def : (dftLinearEquiv G E).toLinearMap = dftLM G E := by rfl

/-- Forward evaluation of `AddChar.dftLinearEquiv` agrees with `AddChar.dft`. -/
@[simp, grind =] theorem dftLinearEquiv_apply (f : G → E) :
    dftLinearEquiv G E f = dft f := by rfl

/-- Inverse evaluation of `AddChar.dftLinearEquiv` agrees with `AddChar.dftInv`. -/
@[simp, grind =] theorem dftLinearEquiv_symm_apply (F : AddChar G ℂ → E) :
    (dftLinearEquiv G E).symm F = dftInv F := by rfl

/-- `AddChar.dft` is injective on $(G \to E)$. -/
theorem dft_injective : Function.Injective (dft : (G → E) → AddChar G ℂ → E) :=
  (dftLinearEquiv G E).injective

/-- `AddChar.dftInv` is injective on $(\widehat{G} \to E)$. -/
theorem dftInv_injective : Function.Injective (dftInv : (AddChar G ℂ → E) → G → E) :=
  (dftLinearEquiv G E).symm.injective

end VectorInversion

section ParsevalPlancherel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Sesquilinear Parseval–Plancherel identity on a complex inner product space $E$:
$\sum_{\chi \in \widehat{G}} \langle (\mathcal{F}_G f)(\chi), (\mathcal{F}_G g)(\chi) \rangle =
|G| \sum_{x \in G} \langle f(x), g(x) \rangle$. -/
theorem sum_inner_dft_eq (f g : G → E) :
    ∑ χ : AddChar G ℂ, ⟪dft f χ, dft g χ⟫_ℂ =
      (Fintype.card G : ℂ) * ∑ x : G, ⟪f x, g x⟫_ℂ := by
  classical
  have hexpand (χ : AddChar G ℂ) :
      ⟪dft f χ, dft g χ⟫_ℂ =
        ∑ x : G, ∑ y : G, (star (χ (-x)) * χ (-y)) * ⟪f x, g y⟫_ℂ := by
    rw [dft_apply, dft_apply, sum_inner]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, RCLike.star_def, mul_assoc]
  simp_rw [hexpand]
  have hswap :
      ∑ χ : AddChar G ℂ, ∑ x : G, ∑ y : G,
          (star (χ (-x)) * χ (-y)) * ⟪f x, g y⟫_ℂ =
        ∑ x : G, ∑ y : G,
          (∑ χ : AddChar G ℂ, star (χ (-x)) * χ (-y)) * ⟪f x, g y⟫_ℂ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hswap]
  have horth (x y : G) :
      (∑ χ : AddChar G ℂ, star (χ (-x)) * χ (-y)) =
        if x = y then (Fintype.card G : ℂ) else 0 := by
    rw [sum_char_star_mul_eq_ite (x := -x) (y := -y)]
    simp [neg_inj]
  simp_rw [horth]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp

/-- Norm-square Parseval–Plancherel identity on a complex inner product space $E$:
$\sum_{\chi \in \widehat{G}} \|(\mathcal{F}_G f)(\chi)\|^2 = |G| \sum_{x \in G} \|f(x)\|^2$. -/
theorem sum_norm_dft_sq_eq (f : G → E) :
    ∑ χ : AddChar G ℂ, ‖dft f χ‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ x : G, ‖f x‖ ^ 2 := by
  have h := sum_inner_dft_eq f f
  have h1 : (∑ χ : AddChar G ℂ, ⟪dft f χ, dft f χ⟫_ℂ) =
      ((∑ χ : AddChar G ℂ, ‖dft f χ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  have h2 : (Fintype.card G : ℂ) * ∑ x : G, ⟪f x, f x⟫_ℂ =
      (((Fintype.card G : ℝ) * ∑ x : G, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  rw [h1, h2] at h
  exact Complex.ofReal_injective h

end ParsevalPlancherel

/-- Pointwise convolution multiplicativity of `AddChar.dft`:
$(\mathcal{F}_G(f * g))(\chi) = (\mathcal{F}_G f)(\chi)\,(\mathcal{F}_G g)(\chi)$. -/
theorem dft_discreteConv_apply (f g : G → ℂ) (χ : AddChar G ℂ) :
    dft (discreteConv f g) χ = dft f χ * dft g χ := by
  rw [dft_apply, dft_apply, dft_apply, Finset.sum_mul_sum]
  simp_rw [discreteConv_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Fintype.sum_equiv (Equiv.subRight y) _ _ fun z ↦ ?_
  have hz : -z = -y + -(z - y) := by abel
  rw [Equiv.subRight_apply, hz, map_add_eq_mul]
  ring

/-- Function-level convolution multiplicativity of `AddChar.dft`:
$\mathcal{F}_G(f * g) = (\mathcal{F}_G f) \cdot (\mathcal{F}_G g)$. -/
@[simp]
theorem dft_discreteConv (f g : G → ℂ) :
    dft (discreteConv f g) = dft f * dft g :=
  funext (dft_discreteConv_apply f g)

end InversionAndPlancherel

/-! ### Donoho–Stark Discrete Support Uncertainty Inequality -/

section DonohoStark

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Pointwise $L^\infty$–$L^1$ bound for the discrete Fourier transform:
$\|(\mathcal{F}_G f)(\chi)\| \le \sum_{x \in G} \|f(x)\|$. -/
theorem norm_dft_le_sum_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : G → E) (χ : AddChar G ℂ) :
    ‖dft f χ‖ ≤ ∑ x : G, ‖f x‖ := by
  calc ‖dft f χ‖ = ‖∑ x : G, χ (-x) • f x‖ := rfl
    _ ≤ ∑ x : G, ‖χ (-x) • f x‖ := norm_sum_le _ _
    _ = ∑ x : G, ‖f x‖ := by simp [norm_smul, AddChar.norm_apply]

/-- Multiplicative Donoho–Stark support uncertainty inequality on a finite additive abelian group:
for every non-zero $f \colon G \to \mathbb{C}$,
$|G| \le |\mathrm{supp}(f)| \cdot |\mathrm{supp}(\mathcal{F}_G f)|$. -/
theorem card_le_ncard_support_mul_ncard_support_dft {f : G → ℂ} (hf : f ≠ 0) :
    Fintype.card G ≤ (Function.support f).ncard * (Function.support (dft f)).ncard := by
  classical
  set S := Finset.univ.filter (fun x : G ↦ f x ≠ 0)
  set T := Finset.univ.filter (fun χ : AddChar G ℂ ↦ dft f χ ≠ 0)
  have hS_card : S.card = (Function.support f).ncard := by
    have hcoe : (S : Set G) = Function.support f := by ext x; simp [S]
    rw [← Set.ncard_coe_finset S, hcoe]
  have hT_card : T.card = (Function.support (dft f)).ncard := by
    have hcoe : (T : Set (AddChar G ℂ)) = Function.support (dft f) := by ext χ; simp [T]
    rw [← Set.ncard_coe_finset T, hcoe]
  obtain ⟨x₀, hx₀⟩ : ∃ x : G, f x ≠ 0 := Function.ne_iff.mp hf
  have hsum_pos : 0 < ∑ x : G, ‖f x‖ ^ 2 :=
    Finset.sum_pos' (fun x _ ↦ sq_nonneg ‖f x‖)
      ⟨x₀, Finset.mem_univ x₀, sq_pos_of_pos (norm_pos_iff.mpr hx₀)⟩
  have hpt (χ : AddChar G ℂ) :
      ‖dft f χ‖ ^ 2 ≤ (S.card : ℝ) * ∑ x : G, ‖f x‖ ^ 2 := by
    have h1 : ‖dft f χ‖ ≤ ∑ x ∈ S, ‖f x‖ := by
      refine (norm_dft_le_sum_norm f χ).trans_eq ?_
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
      simp [hx]
    have h2 : (∑ x ∈ S, ‖f x‖) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, ‖f x‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h3 : ∑ x ∈ S, ‖f x‖ ^ 2 ≤ ∑ x : G, ‖f x‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun x ↦ sq_nonneg ‖f x‖
    calc ‖dft f χ‖ ^ 2
        ≤ (∑ x ∈ S, ‖f x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (S.card : ℝ) * ∑ x ∈ S, ‖f x‖ ^ 2 := h2
      _ ≤ (S.card : ℝ) * ∑ x : G, ‖f x‖ ^ 2 := by gcongr
  have htot : (Fintype.card G : ℝ) * ∑ x : G, ‖f x‖ ^ 2 ≤
      ((S.card * T.card : ℕ) : ℝ) * ∑ x : G, ‖f x‖ ^ 2 := by
    calc (Fintype.card G : ℝ) * ∑ x : G, ‖f x‖ ^ 2
        = ∑ χ : AddChar G ℂ, ‖dft f χ‖ ^ 2 := (sum_norm_dft_sq_eq f).symm
      _ = ∑ χ ∈ T, ‖dft f χ‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun χ _ hχ ↦ ?_
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hχ
          rw [hχ, norm_zero, zero_pow two_ne_zero]
      _ ≤ ∑ _χ ∈ T, (S.card : ℝ) * ∑ x : G, ‖f x‖ ^ 2 :=
          Finset.sum_le_sum fun χ _ ↦ hpt χ
      _ = ((S.card * T.card : ℕ) : ℝ) * ∑ x : G, ‖f x‖ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
  have hmul_real : (Fintype.card G : ℝ) ≤ ((S.card * T.card : ℕ) : ℝ) :=
    le_of_mul_le_mul_right htot hsum_pos
  rw [← hS_card, ← hT_card]
  exact_mod_cast hmul_real

/-- Additive Donoho–Stark support uncertainty inequality on a finite additive abelian group:
for every non-zero $f \colon G \to \mathbb{C}$,
$2\sqrt{|G|} \le |\mathrm{supp}(f)| + |\mathrm{supp}(\mathcal{F}_G f)|$. -/
theorem two_mul_sqrt_card_le_ncard_support_add_ncard_support_dft {f : G → ℂ} (hf : f ≠ 0) :
    2 * Real.sqrt (Fintype.card G) ≤
      ((Function.support f).ncard : ℝ) + ((Function.support (dft f)).ncard : ℝ) := by
  have hmul := card_le_ncard_support_mul_ncard_support_dft hf
  have hsqrt : Real.sqrt (Fintype.card G) ≤
      Real.sqrt (((Function.support f).ncard : ℝ) *
        ((Function.support (dft f)).ncard : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    exact_mod_cast hmul
  have hamgm : 2 * Real.sqrt (((Function.support f).ncard : ℝ) *
      ((Function.support (dft f)).ncard : ℝ)) ≤
      ((Function.support f).ncard : ℝ) + ((Function.support (dft f)).ncard : ℝ) := by
    have hsq := two_mul_le_add_sq
      (Real.sqrt ((Function.support f).ncard : ℝ))
      (Real.sqrt ((Function.support (dft f)).ncard : ℝ))
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
      mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)] at hsq
    exact hsq
  linarith

/-- Combined Donoho–Stark multiplicative and additive discrete support uncertainty bounds for any
non-zero $f \colon G \to \mathbb{C}$. -/
theorem donoho_stark {f : G → ℂ} (hf : f ≠ 0) :
    Fintype.card G ≤ (Function.support f).ncard * (Function.support (dft f)).ncard ∧
      2 * Real.sqrt (Fintype.card G) ≤
        ((Function.support f).ncard : ℝ) + ((Function.support (dft f)).ncard : ℝ) :=
  ⟨card_le_ncard_support_mul_ncard_support_dft hf,
    two_mul_sqrt_card_le_ncard_support_add_ncard_support_dft hf⟩

end DonohoStark

/-! ### Subgroup Annihilator Duality, Coset Saturation, and `ZMod 3` Non-Saturated Witness -/

section ModulatedCosetDefs

variable {G : Type*} [AddCommGroup G]

/-- The modulated coset indicator $f(x) = \chi_0(x)\,\mathbf{1}_{x_0 + H}(x)$ associated to an
additive subgroup $H \le G$, a spatial shift $x_0 \in G$, and a frequency character $\chi_0 \in
\widehat{G}$. -/
noncomputable def modulatedCosetIndicator (H : AddSubgroup G) (x₀ : G) (χ₀ : AddChar G ℂ)
    (x : G) : ℂ :=
  χ₀ x * ({y : G | y - x₀ ∈ H}.indicator (1 : G → ℂ) x)

/-- Function-level definitional formula for `AddChar.modulatedCosetIndicator`. -/
theorem modulatedCosetIndicator_def (H : AddSubgroup G) (x₀ : G) (χ₀ : AddChar G ℂ) :
    modulatedCosetIndicator H x₀ χ₀ =
      fun x : G ↦ χ₀ x * ({y : G | y - x₀ ∈ H}.indicator (1 : G → ℂ) x) := by rfl

/-- Pointwise evaluation formula for `AddChar.modulatedCosetIndicator`. -/
@[simp, grind =]
theorem modulatedCosetIndicator_apply (H : AddSubgroup G) (x₀ : G) (χ₀ : AddChar G ℂ)
    (x : G) :
    modulatedCosetIndicator H x₀ χ₀ x =
      χ₀ x * ({y : G | y - x₀ ∈ H}.indicator (1 : G → ℂ) x) := by rfl

/-- Support of `AddChar.modulatedCosetIndicator` is the translated coset $x_0 + H =
\{y \in G : y - x_0 \in H\}$. -/
theorem support_modulatedCosetIndicator [Finite G] (H : AddSubgroup G) (x₀ : G)
    (χ₀ : AddChar G ℂ) :
    Function.support (modulatedCosetIndicator H x₀ χ₀) = {y : G | y - x₀ ∈ H} := by
  ext x
  have hχ : χ₀ x ≠ 0 := by
    intro h0
    have hnorm := χ₀.norm_apply x
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  by_cases hx : x - x₀ ∈ H
  · have hmem : x ∈ {y : G | y - x₀ ∈ H} := hx
    rw [Function.mem_support, modulatedCosetIndicator_apply, Set.indicator_of_mem hmem,
      Pi.one_apply, mul_one]
    exact iff_of_true hχ hmem
  · have hmem : x ∉ {y : G | y - x₀ ∈ H} := hx
    rw [Function.mem_support, modulatedCosetIndicator_apply, Set.indicator_of_notMem hmem,
      mul_zero]
    exact iff_of_false (not_not.mpr rfl) hmem

/-- Every modulated coset indicator `AddChar.modulatedCosetIndicator` on a finite abelian group is
non-zero. -/
theorem modulatedCosetIndicator_ne_zero [Finite G] (H : AddSubgroup G) (x₀ : G)
    (χ₀ : AddChar G ℂ) :
    modulatedCosetIndicator H x₀ χ₀ ≠ 0 := by
  intro h0
  have hx₀ : x₀ ∈ Function.support (modulatedCosetIndicator H x₀ χ₀) := by
    rw [support_modulatedCosetIndicator]; simp [H.zero_mem]
  rw [h0] at hx₀
  exact hx₀ rfl

/-- Spatial support size of `AddChar.modulatedCosetIndicator`:
$|\mathrm{supp}(\chi_0 \cdot \mathbf{1}_{x_0 + H})| = |H|$. -/
theorem ncard_support_modulatedCosetIndicator [Finite G] (H : AddSubgroup G) (x₀ : G)
    (χ₀ : AddChar G ℂ) :
    (Function.support (modulatedCosetIndicator H x₀ χ₀)).ncard = Nat.card H := by
  rw [support_modulatedCosetIndicator]
  have himg : {y : G | y - x₀ ∈ H} = (fun h : G ↦ x₀ + h) '' (H : Set G) := by
    ext y
    exact ⟨fun hy ↦ ⟨y - x₀, hy, add_sub_cancel x₀ y⟩,
      fun ⟨h, hh, hy⟩ ↦ by subst hy; simpa⟩
  rw [himg, Set.ncard_image_of_injective _ (add_right_injective x₀)]
  exact Set.ncard_ofPred (· ∈ H)

end ModulatedCosetDefs

section SubgroupSaturation

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Pointwise evaluation of the discrete Fourier transform of the indicator $\mathbf{1}_H$ of an
additive subgroup $H \le G$: it equals $|H| \cdot \mathbf{1}_{H^\perp}(\chi)$. -/
theorem dft_indicator_subgroup_apply (H : AddSubgroup G) (χ : AddChar G ℂ) :
    dft ((H : Set G).indicator (1 : G → ℂ)) χ =
      (Nat.card H : ℂ) * (H.orthogonalAnnihilator : Set (AddChar G ℂ)).indicator 1 χ := by
  classical
  rw [dft_apply]
  let ψ : AddChar H ℂ := χ.compAddMonoidHom H.subtype
  have hsum :
      ∑ x : G, χ (-x) • (H : Set G).indicator (1 : G → ℂ) x = ∑ h : H, ψ (-h) := by
    have h1 : ∑ x : G, χ (-x) • (H : Set G).indicator (1 : G → ℂ) x =
        ∑ x ∈ Finset.univ.filter (fun x : G ↦ x ∈ H), χ (-x) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ H <;> simp [hx]
    rw [h1]
    refine Finset.sum_bij
      (fun (x : G) (hx : x ∈ Finset.univ.filter (· ∈ H)) ↦
        (⟨x, (Finset.mem_filter.mp hx).2⟩ : H))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
      (fun ⟨x, hx⟩ _ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]
  have hneg : ∑ h : H, ψ (-h) = ∑ h : H, ψ h :=
    Fintype.sum_equiv (Equiv.neg H) _ _ fun _ ↦ rfl
  rw [hneg, sum_eq_ite]
  have hψ0 : ψ = 0 ↔ χ ∈ H.orthogonalAnnihilator := by
    rw [DFunLike.ext_iff, AddSubgroup.mem_orthogonalAnnihilator_iff]
    exact ⟨fun h0 x hx ↦ by simpa [ψ] using h0 ⟨x, hx⟩,
      fun hχ ⟨x, hx⟩ ↦ by simpa [ψ] using hχ x hx⟩
  by_cases hχ : χ ∈ H.orthogonalAnnihilator
  · have h0 : ψ = 0 := hψ0.mpr hχ
    have hmem : χ ∈ (H.orthogonalAnnihilator : Set (AddChar G ℂ)) := hχ
    simp only [h0, ↓reduceIte, Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
      Nat.card_eq_fintype_card]
  · have h0 : ψ ≠ 0 := mt hψ0.mp hχ
    have hmem : χ ∉ (H.orthogonalAnnihilator : Set (AddChar G ℂ)) := hχ
    simp only [h0, ↓reduceIte, Set.indicator_of_notMem hmem, mul_zero]

/-- The discrete Fourier transform of the subgroup indicator $\mathbf{1}_H$ equals
$|H| \cdot \mathbf{1}_{H^\perp}$. -/
theorem dft_indicator_subgroup (H : AddSubgroup G) :
    dft ((H : Set G).indicator (1 : G → ℂ)) =
      (Nat.card H : ℂ) • ((H.orthogonalAnnihilator : Set (AddChar G ℂ)).indicator 1) :=
  funext (dft_indicator_subgroup_apply H)

/-- Lagrange duality for the orthogonal annihilator of an additive subgroup $H \le G$:
$|H| \cdot |H^\perp| = |G|$. -/
theorem _root_.AddSubgroup.card_mul_card_orthogonalAnnihilator (H : AddSubgroup G) :
    Nat.card H * Nat.card H.orthogonalAnnihilator = Fintype.card G := by
  classical
  have hplanch := sum_norm_dft_sq_eq ((H : Set G).indicator (1 : G → ℂ))
  rw [dft_indicator_subgroup H] at hplanch
  set S_ann := Finset.univ.filter (fun χ : AddChar G ℂ ↦ χ ∈ H.orthogonalAnnihilator)
  have hlhs :
      ∑ χ : AddChar G ℂ,
          ‖((Nat.card H : ℂ) • (H.orthogonalAnnihilator : Set (AddChar G ℂ)).indicator
            (1 : AddChar G ℂ → ℂ)) χ‖ ^ 2 =
        (Nat.card H : ℝ) ^ 2 * (Nat.card H.orthogonalAnnihilator : ℝ) := by
    have h1 :
        ∑ χ : AddChar G ℂ,
            ‖((Nat.card H : ℂ) • (H.orthogonalAnnihilator : Set (AddChar G ℂ)).indicator
              (1 : AddChar G ℂ → ℂ)) χ‖ ^ 2 =
          ∑ _χ ∈ S_ann, (Nat.card H : ℝ) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      by_cases hχ : χ ∈ H.orthogonalAnnihilator
      · have hmem : χ ∈ (H.orthogonalAnnihilator : Set (AddChar G ℂ)) := hχ
        simp only [Pi.smul_apply, Set.indicator_of_mem hmem, Pi.one_apply, smul_eq_mul,
          mul_one, Complex.norm_natCast, hχ, ↓reduceIte]
      · have hmem : χ ∉ (H.orthogonalAnnihilator : Set (AddChar G ℂ)) := hχ
        simp only [Pi.smul_apply, Set.indicator_of_notMem hmem, smul_zero, norm_zero,
          zero_pow two_ne_zero, hχ, ↓reduceIte]
    have hcard : S_ann.card = Nat.card H.orthogonalAnnihilator := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype S_ann (by simp [S_ann])]
    rw [h1, Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
  have hrhs :
      ∑ x : G, ‖(H : Set G).indicator (1 : G → ℂ) x‖ ^ 2 = (Nat.card H : ℝ) := by
    have h1 : ∑ x : G, ‖(H : Set G).indicator (1 : G → ℂ) x‖ ^ 2 =
        ∑ _x ∈ Finset.univ.filter (fun x : G ↦ x ∈ H), (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ H
      · have hmem : x ∈ (H : Set G) := hx
        simp only [Set.indicator_of_mem hmem, Pi.one_apply, norm_one, one_pow, hx, ↓reduceIte]
      · have hmem : x ∉ (H : Set G) := hx
        simp only [Set.indicator_of_notMem hmem, norm_zero, zero_pow two_ne_zero, hx,
          ↓reduceIte]
    have hcard : (Finset.univ.filter (fun x : G ↦ x ∈ H)).card = Nat.card H := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
        (Finset.univ.filter (fun x : G ↦ x ∈ H)) (by simp)]
    rw [h1, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
  rw [hlhs, hrhs] at hplanch
  have hH_pos : (0 : ℝ) < Nat.card H := by
    rw [Nat.cast_pos, Nat.card_eq_fintype_card]; exact Fintype.card_pos
  have hreal :
      (Nat.card H : ℝ) * (Nat.card H.orthogonalAnnihilator : ℝ) = (Fintype.card G : ℝ) :=
    mul_left_cancel₀ hH_pos.ne' (by linarith)
  exact_mod_cast hreal

/-- Set-cardinality (`Set.ncard`) formulation of Lagrange annihilator duality:
$|\,H\,| \cdot |\,H^\perp\,| = |G|$. -/
theorem _root_.AddSubgroup.ncard_mul_ncard_orthogonalAnnihilator (H : AddSubgroup G) :
    (H : Set G).ncard * (H.orthogonalAnnihilator : Set (AddChar G ℂ)).ncard =
      Fintype.card G := by
  have hc1 : (H : Set G).ncard = Nat.card H := Set.ncard_ofPred (· ∈ H)
  have hc2 : (H.orthogonalAnnihilator : Set (AddChar G ℂ)).ncard =
      Nat.card H.orthogonalAnnihilator := Set.ncard_ofPred (· ∈ H.orthogonalAnnihilator)
  rw [hc1, hc2]
  exact H.card_mul_card_orthogonalAnnihilator


/-- Explicit formula for the discrete Fourier transform of `AddChar.modulatedCosetIndicator`:
$(\mathcal{F}_G(\chi_0 \cdot \mathbf{1}_{x_0 + H}))(\chi) = (\chi_0 - \chi)(x_0)\,|H|\,
\mathbf{1}_{H^\perp}(\chi - \chi_0)$. -/
theorem dft_modulatedCosetIndicator_apply (H : AddSubgroup G) (x₀ : G)
    (χ₀ χ : AddChar G ℂ) :
    dft (modulatedCosetIndicator H x₀ χ₀) χ =
      (χ₀ - χ) x₀ * (Nat.card H : ℂ) *
        (H.orthogonalAnnihilator : Set (AddChar G ℂ)).indicator 1 (χ - χ₀) := by
  have hmod : modulatedCosetIndicator H x₀ χ₀ =
      fun x : G ↦ χ₀ x •
        (fun z : G ↦ (H : Set G).indicator (1 : G → ℂ) (z - x₀)) x := by
    ext x
    by_cases hx : x - x₀ ∈ H
    · have h1 : x ∈ {y : G | y - x₀ ∈ H} := hx
      have h2 : x - x₀ ∈ (H : Set G) := hx
      simp [h1, h2]
    · have h1 : x ∉ {y : G | y - x₀ ∈ H} := hx
      have h2 : x - x₀ ∉ (H : Set G) := hx
      simp [h1, h2]
  rw [hmod, dft_char_smul, dft_translate, dft_indicator_subgroup_apply, smul_eq_mul]
  have hphase : (χ - χ₀) (-x₀) = (χ₀ - χ) x₀ := by rw [← neg_apply, neg_sub]
  rw [hphase, mul_assoc]

/-- Support of the discrete Fourier transform of `AddChar.modulatedCosetIndicator` is the coset
$\chi_0 + H^\perp = \{\chi \in \widehat{G} : \chi - \chi_0 \in H^\perp\}$. -/
theorem support_dft_modulatedCosetIndicator (H : AddSubgroup G) (x₀ : G) (χ₀ : AddChar G ℂ) :
    Function.support (dft (modulatedCosetIndicator H x₀ χ₀)) =
      {χ : AddChar G ℂ | χ - χ₀ ∈ H.orthogonalAnnihilator} := by
  classical
  ext χ
  rw [Function.mem_support, dft_modulatedCosetIndicator_apply]
  have hphase : (χ₀ - χ) x₀ ≠ 0 := by
    intro h0
    have hnorm := (χ₀ - χ).norm_apply x₀
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hcard : (Nat.card H : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Nat.card_eq_fintype_card]; exact Fintype.card_ne_zero
  by_cases hχ : χ - χ₀ ∈ H.orthogonalAnnihilator
  · have hmem : χ - χ₀ ∈ (H.orthogonalAnnihilator : Set (AddChar G ℂ)) := hχ
    rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    exact iff_of_true (mul_ne_zero hphase hcard) hχ
  · have hmem : χ - χ₀ ∉ (H.orthogonalAnnihilator : Set (AddChar G ℂ)) := hχ
    rw [Set.indicator_of_notMem hmem, mul_zero]
    exact iff_of_false (not_not.mpr rfl) hχ

/-- Frequency support size of `AddChar.modulatedCosetIndicator`:
$|\mathrm{supp}(\mathcal{F}_G(\chi_0 \cdot \mathbf{1}_{x_0 + H}))| = |H^\perp|$. -/
theorem ncard_support_dft_modulatedCosetIndicator (H : AddSubgroup G) (x₀ : G)
    (χ₀ : AddChar G ℂ) :
    (Function.support (dft (modulatedCosetIndicator H x₀ χ₀))).ncard =
      Nat.card H.orthogonalAnnihilator := by
  rw [support_dft_modulatedCosetIndicator]
  have himg : {χ : AddChar G ℂ | χ - χ₀ ∈ H.orthogonalAnnihilator} =
      (fun ψ : AddChar G ℂ ↦ χ₀ + ψ) ''
        (H.orthogonalAnnihilator : Set (AddChar G ℂ)) := by
    ext χ
    exact ⟨fun hχ ↦ ⟨χ - χ₀, hχ, add_sub_cancel χ₀ χ⟩,
      fun ⟨ψ, hψ, hχ⟩ ↦ by subst hχ; simpa⟩
  rw [himg, Set.ncard_image_of_injective _ (add_right_injective χ₀)]
  exact Set.ncard_ofPred (· ∈ H.orthogonalAnnihilator)

/-- Exact Donoho–Stark saturation for modulated coset indicators:
$|\mathrm{supp}(f)| \cdot |\mathrm{supp}(\mathcal{F}_G f)| = |G|$. -/
theorem ncard_support_mul_ncard_support_dft_modulatedCosetIndicator (H : AddSubgroup G)
    (x₀ : G) (χ₀ : AddChar G ℂ) :
    (Function.support (modulatedCosetIndicator H x₀ χ₀)).ncard *
        (Function.support (dft (modulatedCosetIndicator H x₀ χ₀))).ncard =
      Fintype.card G := by
  rw [ncard_support_modulatedCosetIndicator, ncard_support_dft_modulatedCosetIndicator]
  exact H.card_mul_card_orthogonalAnnihilator

end SubgroupSaturation

/-! ### Strict Non-Saturation Witness on $\mathbb{Z}/3\mathbb{Z}$ -/

section ZModThreeWitness

/-- The two-point indicator $\mathbf{1}_{\{0, 1\}} \colon \mathbb{Z}/3\mathbb{Z} \to \mathbb{C}$ on
`ZMod 3`, furnishing a non-zero signal whose spatial and frequency support product strictly exceeds
$|G| = 3$. -/
noncomputable def zmodThreeTwoPoint : ZMod 3 → ℂ :=
  ({0, 1} : Set (ZMod 3)).indicator 1

/-- Function-level definitional formula for `AddChar.zmodThreeTwoPoint`. -/
theorem zmodThreeTwoPoint_def :
    zmodThreeTwoPoint = ({0, 1} : Set (ZMod 3)).indicator (1 : ZMod 3 → ℂ) := by rfl

/-- Pointwise evaluation formula for `AddChar.zmodThreeTwoPoint`. -/
@[simp, grind =] theorem zmodThreeTwoPoint_apply (x : ZMod 3) :
    zmodThreeTwoPoint x = ({0, 1} : Set (ZMod 3)).indicator (1 : ZMod 3 → ℂ) x := by rfl

/-- `AddChar.zmodThreeTwoPoint` is non-zero. -/
theorem zmodThreeTwoPoint_ne_zero : zmodThreeTwoPoint ≠ 0 := by
  intro h0; have h := congrFun h0 0; simp at h

/-- Spatial support cardinality of `AddChar.zmodThreeTwoPoint` is $2$. -/
theorem ncard_support_zmodThreeTwoPoint :
    (Function.support zmodThreeTwoPoint).ncard = 2 := by
  have hsupp : Function.support zmodThreeTwoPoint = ({0, 1} : Set (ZMod 3)) := by
    ext x; simp [zmodThreeTwoPoint]
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  rw [hsupp, Set.ncard_pair h01]

/-- For every character $\chi \in \widehat{\mathbb{Z}/3\mathbb{Z}}$, the discrete Fourier transform
of `AddChar.zmodThreeTwoPoint` evaluates to $1 + \chi(-1) \neq 0$. -/
theorem dft_zmodThreeTwoPoint_ne_zero (χ : AddChar (ZMod 3) ℂ) :
    dft zmodThreeTwoPoint χ ≠ 0 := by
  have hval : dft zmodThreeTwoPoint χ = 1 + χ (-1) := by
    have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    have h01 : (0 : ZMod 3) ≠ 1 := by decide
    have h02 : (0 : ZMod 3) ≠ 2 := by decide
    have h12 : (1 : ZMod 3) ≠ 2 := by decide
    rw [dft_apply, huniv, Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp [zmodThreeTwoPoint, h12.symm, h02.symm]
  rw [hval]
  intro hzero
  have hminus : χ (-1) = -1 := eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hzero)
  have hpow : χ (-1) ^ 3 = 1 := by
    rw [← map_nsmul_eq_pow]
    have h3 : 3 • (-1 : ZMod 3) = 0 := by decide
    rw [h3, map_zero_eq_one]
  rw [hminus] at hpow
  norm_num at hpow

/-- Frequency support cardinality of `AddChar.zmodThreeTwoPoint` is $3$. -/
theorem ncard_support_dft_zmodThreeTwoPoint :
    (Function.support (dft zmodThreeTwoPoint)).ncard = 3 := by
  have hsupp : Function.support (dft zmodThreeTwoPoint) = Set.univ :=
    Set.eq_univ_iff_forall.mpr dft_zmodThreeTwoPoint_ne_zero
  rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card, card_eq, ZMod.card]

/-- Exact support product of `AddChar.zmodThreeTwoPoint`:
$|\mathrm{supp}(f)| \cdot |\mathrm{supp}(\mathcal{F}_G f)| = 6$. -/
theorem ncard_support_mul_ncard_support_dft_zmodThreeTwoPoint :
    (Function.support zmodThreeTwoPoint).ncard *
        (Function.support (dft zmodThreeTwoPoint)).ncard = 6 := by
  rw [ncard_support_zmodThreeTwoPoint, ncard_support_dft_zmodThreeTwoPoint]

/-- Strict non-saturation of the Donoho–Stark uncertainty bound on $\mathbb{Z}/3\mathbb{Z}$:
$|\mathbb{Z}/3\mathbb{Z}| = 3 < 6 = |\mathrm{supp}(f)| \cdot |\mathrm{supp}(\mathcal{F}_G f)|$. -/
theorem card_lt_ncard_support_mul_ncard_support_dft_zmodThreeTwoPoint :
    Fintype.card (ZMod 3) <
      (Function.support zmodThreeTwoPoint).ncard *
        (Function.support (dft zmodThreeTwoPoint)).ncard := by
  rw [ZMod.card, ncard_support_mul_ncard_support_dft_zmodThreeTwoPoint]
  omega

end ZModThreeWitness

end AddChar
