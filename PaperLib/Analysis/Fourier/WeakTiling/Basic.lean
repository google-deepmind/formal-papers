module

public import PaperLib.Analysis.Fourier.Delsarte
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.GroupTheory.Complement

/-!
# Real Discrete Convolution, Finite-Abelian Tiling, Spectral Sets, and Weak Pd-Tiling

Fourier-analytic framework on finite additive abelian groups $G$ relating translational tilings,
spectral sets, weak pd-tilings, and functional pd-tilings:
1. **Real discrete convolution (`AddChar.realConv`)**: algebra, Fourier multiplicativity,
   injectivity of `realDft`, double-dual inversion (`AddChar.realDft_realDftRe_of_even`),
   dual convolution (`AddChar.realConv_realDftRe_eq_const`), and character-sum DFT.
2. **Tilings (`Finset.IsAddTiling`, `Finset.IsAddTile`)**: equivalence with
   `AddSubgroup.IsComplement` and convolution/DFT characterizations.
3. **Spectral sets (`Finset.IsCharSpectrum`, `Finset.IsSpectral`)**: $L^2(A)$ orthogonal bases
   and spectral zero sets (`Finset.IsCharSpectrum.realDft_indicator_sub_eq_zero`).
4. **Weak/functional pd-tilings & pd-flatness (`Finset.IsWeakPdTiling`, `Finset.IsWeakPdTile`,
   `AddChar.IsFunctionalPdTiling`, `AddCommGroup.IsPdFlat`)**: support separation, evenness,
   tiling/spectral implications, product inheritance, and `ZMod 2`/`ZMod 3`/`ZMod 4` witnesses.

## Main declarations

* `AddChar.realConv`, `AddChar.realDft_realConv`, `AddChar.realDft_injective`,
  `AddChar.realDft_realDftRe_of_even`, `AddChar.realConv_realDftRe_eq_const`,
  `AddChar.realDft_norm_sq_sum_char_apply`.
* `Finset.IsAddTiling`, `Finset.IsAddTile`, `Finset.IsCharSpectrum`, `Finset.IsSpectral`.
* `Finset.IsWeakPdTiling`, `Finset.IsWeakPdTile`, `AddChar.IsFunctionalPdTiling`,
  `AddCommGroup.IsPdFlat`.

## References

* Gergely Kiss, Dávid Matolcsi, Máté Matolcsi, Gábor Somlai, *Tiling and weak tiling in
  $(\mathbb{Z}_p)^d$*, arXiv:2212.05513 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ComplexConjugate Pointwise

private lemma sum_indicator_mul_eq {G α : Type*} [Fintype G] [Semiring α]
    (A : Finset G) (f : G → α) :
    ∑ x : G, Set.indicator (A : Set G) 1 x * f x = ∑ a ∈ A, f a := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A), Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  have h1 : ∑ a ∈ A, Set.indicator (A : Set G) 1 a * f a = ∑ a ∈ A, f a :=
    Finset.sum_congr rfl fun a (ha : a ∈ (A : Set G)) ↦ by
      rw [Set.indicator_of_mem ha, Pi.one_apply, one_mul]
  have h2 : ∑ a ∈ Finset.univ.filter (fun x ↦ ¬ x ∈ A), Set.indicator (A : Set G) 1 a * f a = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      rw [Set.indicator_of_notMem (Finset.mem_filter.mp ha).2, zero_mul]
  rw [h1, h2, add_zero]

private lemma indicator_nonneg_real {G : Type*} (S : Set G) (x : G) :
    0 ≤ Set.indicator S (1 : G → ℝ) x := by by_cases hx : x ∈ S <;> simp [hx]
/-! ### Real Discrete Convolution and DFT Identities -/
namespace AddChar
section RealConv
variable {G : Type*} [AddCommGroup G] [Fintype G]
/-- Discrete convolution $(f * g)(x) = \sum_{y \in G} f(x - y)\,g(y)$ on a finite abelian
group $G$. -/
def realConv (f g : G → ℝ) (x : G) : ℝ := ∑ y : G, f (x - y) * g y

theorem realConv_def (f g : G → ℝ) : realConv f g = fun x : G ↦ ∑ y : G, f (x - y) * g y := by rfl

@[simp, grind =] theorem realConv_apply (f g : G → ℝ) (x : G) :
    realConv f g x = ∑ y : G, f (x - y) * g y := by rfl

@[simp] theorem realConv_zero_left (g : G → ℝ) : realConv 0 g = 0 := by ext x; simp

@[simp] theorem realConv_zero_right (f : G → ℝ) : realConv f 0 = 0 := by ext x; simp

/-- Left additivity of `AddChar.realConv`. -/
theorem realConv_add_left (f₁ f₂ g : G → ℝ) :
    realConv (f₁ + f₂) g = realConv f₁ g + realConv f₂ g := by
  ext x; simp [Finset.sum_add_distrib, add_mul]

/-- Right additivity of `AddChar.realConv`. -/
theorem realConv_add_right (f g₁ g₂ : G → ℝ) :
    realConv f (g₁ + g₂) = realConv f g₁ + realConv f g₂ := by
  ext x; simp [Finset.sum_add_distrib, mul_add]

/-- Left scalar homogeneity of `AddChar.realConv`. -/
theorem realConv_smul_left (c : ℝ) (f g : G → ℝ) :
    realConv (c • f) g = c • realConv f g := by ext x; simp [Finset.mul_sum, mul_assoc]

/-- Right scalar homogeneity of `AddChar.realConv`. -/
theorem realConv_smul_right (c : ℝ) (f g : G → ℝ) :
    realConv f (c • g) = c • realConv f g := by
  ext x; simp only [realConv_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Commutativity of `AddChar.realConv`. -/
theorem realConv_comm (f g : G → ℝ) : realConv f g = realConv g f := by
  ext x; rw [realConv_apply, realConv_apply]
  exact Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ by
    rw [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

/-- Associativity of `AddChar.realConv`. -/
theorem realConv_assoc (f g h : G → ℝ) :
    realConv (realConv f g) h = realConv f (realConv g h) := by
  ext x; simp only [realConv_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ Fintype.sum_equiv (Equiv.addRight z) _ _ fun y ↦ by
    dsimp only [Equiv.coe_addRight]; rw [add_sub_cancel_right, add_comm y z, ← sub_sub, mul_assoc]

/-- Total-mass multiplicativity of `AddChar.realConv`. -/
theorem sum_realConv (f g : G → ℝ) :
    ∑ x : G, realConv f g x = (∑ x : G, f x) * (∑ y : G, g y) := by
  simp only [realConv_apply]
  calc ∑ x : G, ∑ y : G, f (x - y) * g y = ∑ y : G, ∑ x : G, f (x - y) * g y := Finset.sum_comm
    _ = ∑ y : G, (∑ x : G, f x) * g y := Finset.sum_congr rfl fun y _ ↦ by
        rw [← Finset.sum_mul]
        exact congrArg (· * g y) (Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl)
    _ = (∑ x : G, f x) * ∑ y : G, g y := (Finset.mul_sum _ _ _).symm

/-- Convolution of nonnegative real functions is nonnegative. -/
theorem realConv_nonneg {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : G) :
    0 ≤ realConv f g x := Finset.sum_nonneg fun y _ ↦ mul_nonneg (hf (x - y)) (hg y)

/-- Convolution with `Set.indicator (A : Set G) 1` on the left sums translates over `A`. -/
theorem realConv_indicator_left (A : Finset G) (h : G → ℝ) (x : G) :
    realConv (Set.indicator (A : Set G) 1) h x = ∑ a ∈ A, h (x - a) := by
  rw [realConv_apply, Fintype.sum_equiv (Equiv.subLeft x) _
    (fun a ↦ Set.indicator (A : Set G) 1 a * h (x - a))
    fun y ↦ by rw [Equiv.subLeft_apply, sub_sub_cancel]]
  exact sum_indicator_mul_eq A (fun a ↦ h (x - a))

/-- Convolution with $\delta_0 = \mathbf{1}_{\{0\}}$ on the left is the identity. -/
theorem realConv_delta_left (f : G → ℝ) : realConv (Set.indicator ({0} : Set G) 1) f = f := by
  ext x; have hcoe : (({0} : Finset G) : Set G) = ({0} : Set G) := by simp
  rw [← hcoe, realConv_indicator_left, Finset.sum_singleton, sub_zero]

/-- Convolution with $\delta_0 = \mathbf{1}_{\{0\}}$ on the right is the identity. -/
theorem realConv_delta_right (f : G → ℝ) : realConv f (Set.indicator ({0} : Set G) 1) = f := by
  rw [realConv_comm, realConv_delta_left]

/-- Convolution with a constant function on the right scales the total mass. -/
theorem realConv_const_right (f : G → ℝ) (c : ℝ) :
    realConv f (fun _ ↦ c) = fun _ ↦ (∑ x : G, f x) * c := by
  ext x; rw [realConv_apply, ← Finset.sum_mul]
  exact congrArg (· * c) (Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ ↦ rfl)

/-- Pointwise convolution theorem for `AddChar.realDft`. -/
theorem realDft_realConv_apply (f g : G → ℝ) (γ : AddChar G ℂ) :
    realDft (realConv f g) γ = realDft f γ * realDft g γ := by
  rw [realDft_apply, realDft_apply, realDft_apply, Finset.sum_mul_sum]
  simp_rw [realConv_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ by
    have hx : γ x = γ (x - y) * γ y := by rw [← map_add_eq_mul, sub_add_cancel]
    rw [Equiv.subRight_apply, hx]; ring

@[simp] theorem realDft_realConv (f g : G → ℝ) :
    realDft (realConv f g) = realDft f * realDft g := funext (realDft_realConv_apply f g)

/-- Fourier transform of the autocorrelation $f * f_-$. -/
theorem realDft_realConv_reflect_apply (f : G → ℝ) (γ : AddChar G ℂ) :
    realDft (realConv f (fun x ↦ f (-x))) γ = ((‖realDft f γ‖ ^ 2 : ℝ) : ℂ) := by
  rw [realDft_realConv_apply, realDft_comp_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Injectivity of `AddChar.realDft` on real-valued functions $G \to \mathbb{R}$. -/
theorem realDft_injective : Function.Injective (realDft (G := G)) := by
  intro f g hfg
  have hdft : dft (fun x ↦ (f x : ℂ)) = dft (fun x ↦ (g x : ℂ)) := by
    ext γ; rw [dft_ofReal_eq_realDft_neg, dft_ofReal_eq_realDft_neg, hfg]
  ext x; exact Complex.ofReal_injective (congrFun (dft_injective hdft) x)

/-- Pointwise evaluation of `AddChar.realDft` on a finset indicator. -/
theorem realDft_indicator_apply (A : Finset G) (γ : AddChar G ℂ) :
    realDft (Set.indicator (A : Set G) 1) γ = ∑ a ∈ A, γ a := by
  have hco (x : G) : γ x * ((Set.indicator (A : Set G) (1 : G → ℝ) x : ℝ) : ℂ) =
      Set.indicator (A : Set G) (1 : G → ℂ) x * γ x := by
    by_cases hx : x ∈ (A : Set G) <;> simp [hx]
  rw [realDft_apply, Finset.sum_congr rfl fun x _ ↦ hco x]
  exact sum_indicator_mul_eq A (fun a ↦ γ a)

/-- Evaluation of `AddChar.realDft` of a finset indicator at `0 : AddChar G ℂ`. -/
theorem realDft_indicator_zero (A : Finset G) :
    realDft (Set.indicator (A : Set G) 1) 0 = (A.card : ℂ) := by rw [realDft_indicator_apply]; simp

/-- The Fourier transform of $\delta_0 = \mathbf{1}_{\{0\}}$ is identically $1$. -/
theorem realDft_delta_zero : realDft (Set.indicator ({0} : Set G) 1) = 1 := by
  ext γ; have hcoe : (({0} : Finset G) : Set G) = ({0} : Set G) := by simp
  rw [← hcoe, realDft_indicator_apply, Finset.sum_singleton, map_zero_eq_one, Pi.one_apply]

/-- The Fourier transform of $1$ is $|G|\,\delta_0$ on $\widehat{G}$. -/
theorem realDft_const_one (γ : AddChar G ℂ) :
    realDft (1 : G → ℝ) γ = if γ = 0 then (Fintype.card G : ℂ) else 0 := by
  rw [realDft_apply]; simp_rw [Pi.one_apply, Complex.ofReal_one, mul_one]; exact sum_eq_ite γ

private lemma realConv_eq_one_of_realDft_mul (f g : G → ℝ)
    (hmul : ∀ γ : AddChar G ℂ,
      realDft f γ * realDft g γ = if γ = 0 then (Fintype.card G : ℂ) else 0) :
    realConv f g = 1 := by
  apply realDft_injective; ext γ; rw [realDft_realConv_apply, hmul, realDft_const_one]

/-- A real-valued function whose `AddChar.realDft` is purely real everywhere is even. -/
theorem even_of_im_realDft_eq_zero {f : G → ℝ}
    (him : ∀ γ : AddChar G ℂ, (realDft f γ).im = 0) (x : G) : f (-x) = f x := by
  have hft : realDft (fun y ↦ f (-y)) = realDft f := by
    ext γ; rw [realDft_comp_neg]
    exact Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im, him γ, neg_zero])
  exact congrFun (realDft_injective hft) x

/-- Double-dual Fourier inversion for an even real-valued function $f(-x) = f(x)$. -/
theorem realDft_realDftRe_of_even {f : G → ℝ} (heven : ∀ x : G, f (-x) = f x) (x : G) :
    realDft (realDftRe f) (doubleDualEquiv x) = (Fintype.card G : ℂ) * (f x : ℂ) := by
  rw [realDft_apply]
  have hsum : ∑ γ : AddChar G ℂ, (doubleDualEquiv x) γ * (realDftRe f γ : ℂ) =
      ∑ γ : AddChar G ℂ, conj (γ (-x)) * realDft f γ :=
    Finset.sum_congr rfl fun γ _ ↦ by
      rw [coe_doubleDualEquiv, doubleDualEmb_apply, ← realDft_eq_ofReal_realDftRe_of_even heven γ,
        map_neg_eq_inv, inv_apply_eq_conj, Complex.conj_conj]
  rw [hsum, sum_conj_mul_realDft, heven x]

/-- If two even functions $f, h \colon G \to \mathbb{R}$ satisfy $f(0) = h(0) = 1$ and
$\mathrm{supp}(f) \cap \mathrm{supp}(h) = \{0\}$, then
$\widehat{f} * \widehat{h} = |G|\,1_{\widehat{G}}$. -/
theorem realConv_realDftRe_eq_const {f h : G → ℝ}
    (hf_even : ∀ x : G, f (-x) = f x) (hh_even : ∀ x : G, h (-x) = h x)
    (hf0 : f 0 = 1) (hh0 : h 0 = 1)
    (hsupp : Function.support f ∩ Function.support h = {0}) :
    realConv (realDftRe f) (realDftRe h) = fun _ ↦ (Fintype.card G : ℝ) := by
  apply realDft_injective; ext ψ; obtain ⟨x, rfl⟩ := doubleDualEquiv.surjective ψ
  have hconst : (fun _ : AddChar G ℂ ↦ (Fintype.card G : ℝ)) =
      (Fintype.card G : ℝ) • (1 : AddChar G ℂ → ℝ) := by ext _; simp
  rw [realDft_realConv_apply, realDft_realDftRe_of_even hf_even x,
    realDft_realDftRe_of_even hh_even x, hconst, realDft_smul, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_natCast, realDft_const_one, card_eq]
  by_cases hx : x = 0
  · subst hx; simp [hf0, hh0]
  · have hnz : doubleDualEquiv x ≠ 0 :=
      mt (map_eq_zero_iff doubleDualEquiv doubleDualEquiv.injective).mp hx
    have hmul : f x * h x = 0 := by
      have hnot : x ∉ Function.support f ∩ Function.support h := hsupp ▸ hx
      simp only [Set.mem_inter_iff, Function.mem_support, not_and_or, not_not] at hnot
      rcases hnot with hfx | hhx <;> simp [*]
    simp only [hnz, ↓reduceIte, mul_zero]
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, hmul, Complex.ofReal_zero, mul_zero]

/-- Explicit DFT of the squared modulus of a finite character sum. -/
theorem realDft_norm_sq_sum_char_apply (S : Finset (AddChar G ℂ)) (χ : AddChar G ℂ) :
    realDft (fun x : G ↦ ‖∑ γ ∈ S, γ x‖ ^ 2) χ = (Fintype.card G : ℂ) *
      (realConv (Set.indicator (S : Set (AddChar G ℂ)) 1)
        (Set.indicator ((-S : Finset (AddChar G ℂ)) : Set (AddChar G ℂ)) 1) χ : ℂ) := by
  classical
  have hnorm (x : G) : ((‖∑ γ ∈ S, γ x‖ ^ 2 : ℝ) : ℂ) = ∑ γ₁ ∈ S, ∑ γ₂ ∈ S, (γ₁ - γ₂) x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [sub_apply, map_neg_eq_inv, inv_apply_eq_conj]
  rw [realDft_apply]; simp_rw [hnorm, Finset.mul_sum]; rw [Finset.sum_comm]
  have h1 : ∑ γ₁ ∈ S, ∑ x : G, ∑ γ₂ ∈ S, χ x * (γ₁ - γ₂) x =
      ∑ γ₂ ∈ S, ∑ γ₁ ∈ S, ∑ x : G, (χ + γ₁ - γ₂) x :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [sub_apply, sub_apply, AddChar.add_apply, mul_assoc])).trans Finset.sum_comm
  have h2 : ∑ γ₂ ∈ S, ∑ γ₁ ∈ S, ∑ x : G, (χ + γ₁ - γ₂) x =
      (Fintype.card G : ℂ) * ∑ γ₂ ∈ S, ∑ γ₁ ∈ S, (if χ + γ₁ - γ₂ = 0 then (1 : ℂ) else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [sum_eq_ite]; split_ifs <;> simp
  rw [h1, h2, realConv_indicator_left, Complex.ofReal_sum]; congr 1
  refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
  have hcond (γ₁ : AddChar G ℂ) : (χ + γ₁ - γ₂ = 0) ↔ (γ₁ = γ₂ - χ) := by
    rw [sub_eq_zero, add_comm χ γ₁, eq_sub_iff_add_eq]
  have hmem_neg : χ - γ₂ ∈ ((-S : Finset (AddChar G ℂ)) : Set (AddChar G ℂ)) ↔ γ₂ - χ ∈ S := by
    rw [Finset.mem_coe, Finset.mem_neg]
    exact ⟨fun ⟨y, hy, heq⟩ ↦ by rwa [show γ₂ - χ = y by rw [← neg_sub χ γ₂, ← heq, neg_neg]],
      fun h ↦ ⟨γ₂ - χ, h, neg_sub γ₂ χ⟩⟩
  simp_rw [hcond]; by_cases hmem : γ₂ - χ ∈ S
  · have hm : χ - γ₂ ∈ ((-S : Finset (AddChar G ℂ)) : Set (AddChar G ℂ)) := hmem_neg.mpr hmem
    rw [Finset.sum_eq_single (γ₂ - χ) (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd hmem h),
      Set.indicator_of_mem hm]; simp
  · have hm : χ - γ₂ ∉ ((-S : Finset (AddChar G ℂ)) : Set (AddChar G ℂ)) := mt hmem_neg.mp hmem
    rw [Finset.sum_eq_zero fun γ₁ hγ₁ ↦ by
      have hne : γ₁ ≠ γ₂ - χ := fun heq ↦ hmem (heq ▸ hγ₁); simp [hne],
      Set.indicator_of_notMem hm]; simp

end RealConv
end AddChar
/-! ### Finite-Abelian Translational Tilings and Tiles -/
namespace Finset
section Tiling
variable {G : Type*} [AddCommGroup G]
/-- Two finite subsets $A, B \subseteq G$ form a *translational tiling* ($A \oplus B = G$) if
every $g \in G$ has a unique representation $g = a + b$ with $a \in A$, $b \in B$. -/
def IsAddTiling (A B : Finset G) : Prop := ∀ g : G, ∃! p : A × B, (p.1 : G) + (p.2 : G) = g

theorem isAddTiling_def (A B : Finset G) :
    A.IsAddTiling B = ∀ g : G, ∃! p : A × B, (p.1 : G) + (p.2 : G) = g := by rfl

@[simp, grind =] theorem isAddTiling_iff (A B : Finset G) :
    A.IsAddTiling B ↔ ∀ g : G, ∃! p : A × B, (p.1 : G) + (p.2 : G) = g := by rfl

/-- Equivalence between `Finset.IsAddTiling` and Mathlib's `AddSubgroup.IsComplement`. -/
theorem isAddTiling_iff_isAddComplement (A B : Finset G) :
    A.IsAddTiling B ↔ AddSubgroup.IsComplement (A : Set G) (B : Set G) := by
  rw [isAddTiling_iff, AddSubgroup.isComplement_iff_existsUnique]; rfl

/-- Symmetry of `Finset.IsAddTiling`: $A \oplus B = G \iff B \oplus A = G$. -/
theorem isAddTiling_comm (A B : Finset G) : A.IsAddTiling B ↔ B.IsAddTiling A := by
  have hsymm {X Y : Finset G} (h : X.IsAddTiling Y) : Y.IsAddTiling X := fun g ↦ by
    obtain ⟨⟨a, b⟩, hab, huniq⟩ := h g
    refine ⟨(b, a), by simpa [add_comm] using hab, fun ⟨b', a'⟩ hba' ↦ ?_⟩
    rcases Prod.ext_iff.mp (huniq (a', b') (by simpa [add_comm] using hba')) with ⟨ha, hb⟩
    exact Prod.ext hb ha
  exact ⟨hsymm, hsymm⟩

/-- The left factor of a translational tiling is nonempty. -/
theorem IsAddTiling.nonempty_left {A B : Finset G} (h : A.IsAddTiling B) : A.Nonempty := by
  obtain ⟨⟨a, _⟩, -, -⟩ := h 0; exact ⟨a.val, a.property⟩

/-- The right factor of a translational tiling is nonempty. -/
theorem IsAddTiling.nonempty_right {A B : Finset G} (h : A.IsAddTiling B) : B.Nonempty :=
  ((isAddTiling_comm A B).mp h).nonempty_left

private lemma isAddTiling_image_add_right_of [DecidableEq G] {A B : Finset G} (t : G)
    (h : A.IsAddTiling B) : (A.image (· + t)).IsAddTiling B := fun g ↦ by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, huniq⟩ := h (g - t)
  refine ⟨(⟨a + t, Finset.mem_image_of_mem _ ha⟩, ⟨b, hb⟩),
    by change a + t + b = g; rw [add_right_comm, show a + b = g - t from hab, sub_add_cancel],
    fun ⟨⟨x', hx'⟩, ⟨b', hb'⟩⟩ h' ↦ ?_⟩
  rcases Finset.mem_image.mp hx' with ⟨a', ha', rfl⟩
  have hsum' : (⟨a', ha'⟩ : ↥A).val + (⟨b', hb'⟩ : ↥B).val = g - t :=
    eq_sub_of_add_eq (by rw [← h']; change a' + b' + t = a' + t + b'; abel)
  rcases Prod.ext_iff.mp (huniq (⟨a', ha'⟩, ⟨b', hb'⟩) hsum') with ⟨h1, h2⟩
  have ha'_eq : a' = a := Subtype.ext_iff.mp h1
  exact Prod.ext (Subtype.ext (by simp [ha'_eq])) (Subtype.ext (Subtype.ext_iff.mp h2))

/-- Right translation invariance of `Finset.IsAddTiling` on the left factor. -/
theorem isAddTiling_image_add_right [DecidableEq G] (A B : Finset G) (t : G) :
    (A.image (· + t)).IsAddTiling B ↔ A.IsAddTiling B := by
  refine ⟨fun h ↦ ?_, isAddTiling_image_add_right_of t⟩
  rw [← show (A.image (· + t)).image (· + (-t)) = A by rw [Finset.image_image]; simp]
  exact isAddTiling_image_add_right_of (-t) h
section FintypeTiling
variable [Fintype G]

/-- Cardinality factorization $|A| \cdot |B| = |G|$ for a translational tiling $A \oplus B = G$. -/
theorem IsAddTiling.card_mul_card {A B : Finset G} (h : A.IsAddTiling B) :
    A.card * B.card = Fintype.card G := by
  have hc := (isAddTiling_iff_isAddComplement A B |>.mp h).card_mul_card
  rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hc

/-- Functional characterization of translational tiling: $A \oplus B = G \iff 1_A * 1_B = 1_G$. -/
theorem isAddTiling_iff_realConv_indicator (A B : Finset G) : A.IsAddTiling B ↔
    AddChar.realConv (Set.indicator (A : Set G) 1) (Set.indicator (B : Set G) 1) = 1 := by
  classical
  rw [isAddTiling_iff, funext_iff]; refine forall_congr' fun g ↦ ?_
  have hconv : AddChar.realConv (Set.indicator (A : Set G) 1) (Set.indicator (B : Set G) 1) g =
      ((A.filter (fun a ↦ g - a ∈ B)).card : ℝ) := by
    rw [AddChar.realConv_indicator_left, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      by_cases hga : g - a ∈ B
      · have hm : g - a ∈ (B : Set G) := hga; simp [hga, hm]
      · have hm : g - a ∉ (B : Set G) := hga; simp [hga, hm]
  rw [Pi.one_apply, hconv, Nat.cast_eq_one, Finset.card_eq_one]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, huniq⟩
    have hga : g - a ∈ B := by rw [← eq_sub_of_add_eq' (show a + b = g from hab)]; exact hb
    refine ⟨a, Finset.ext fun a' ↦ ?_⟩; rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨ha', hga'⟩ ↦ Subtype.ext_iff.mp
      (Prod.ext_iff.mp (huniq (⟨a', ha'⟩, ⟨g - a', hga'⟩) (add_sub_cancel a' g))).1,
      fun h ↦ h ▸ ⟨ha, hga⟩⟩
  · rintro ⟨a, ha_eq⟩
    obtain ⟨ha, hga⟩ := Finset.mem_filter.mp (ha_eq ▸ Finset.mem_singleton_self a)
    refine ⟨(⟨a, ha⟩, ⟨g - a, hga⟩), add_sub_cancel a g, fun ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab' ↦ ?_⟩
    have hga' : g - a' ∈ B := by rw [← eq_sub_of_add_eq' (show a' + b' = g from hab')]; exact hb'
    obtain rfl : a' = a := Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_filter.mpr ⟨ha', hga'⟩)
    exact Prod.ext rfl (Subtype.ext (eq_sub_of_add_eq' hab'))

/-- Fourier-analytic characterization of translational tiling. -/
theorem isAddTiling_iff_realDft_indicator_mul_eq (A B : Finset G) : A.IsAddTiling B ↔
    ∀ γ : AddChar G ℂ, AddChar.realDft (Set.indicator (A : Set G) 1) γ *
      AddChar.realDft (Set.indicator (B : Set G) 1) γ =
      if γ = 0 then (Fintype.card G : ℂ) else 0 := by
  rw [isAddTiling_iff_realConv_indicator, ← AddChar.realDft_injective.eq_iff, funext_iff]
  simp only [AddChar.realDft_realConv_apply, AddChar.realDft_const_one]
end FintypeTiling

/-- A finite subset $A \subseteq G$ *tiles* $G$ (`A.IsAddTile`) if $A \oplus B = G$ for some $B$. -/
def IsAddTile (A : Finset G) : Prop := ∃ B : Finset G, A.IsAddTiling B

theorem isAddTile_def (A : Finset G) : A.IsAddTile = ∃ B : Finset G, A.IsAddTiling B := by rfl

@[simp, grind =] theorem isAddTile_iff (A : Finset G) :
    A.IsAddTile ↔ ∃ B : Finset G, A.IsAddTiling B := by rfl

/-- The empty subset cannot tile $G$. -/
theorem not_isAddTile_empty : ¬ (∅ : Finset G).IsAddTile := by
  rintro ⟨B, hB⟩; exact hB.nonempty_left.ne_empty rfl

/-- Every additive tile is nonempty. -/
theorem IsAddTile.nonempty {A : Finset G} (h : A.IsAddTile) : A.Nonempty := by
  obtain ⟨B, hB⟩ := h; exact hB.nonempty_left

/-- Every singleton $\{a\}$ tiles a finite additive abelian group $G$. -/
theorem isAddTile_singleton [Finite G] (a : G) : ({a} : Finset G).IsAddTile := by
  cases nonempty_fintype G
  refine ⟨Finset.univ, fun g ↦ ⟨(⟨a, Finset.mem_singleton_self a⟩, ⟨g - a, Finset.mem_univ _⟩),
    add_sub_cancel a g, fun ⟨⟨a', ha'⟩, ⟨b', _⟩⟩ hab' ↦ ?_⟩⟩
  obtain rfl := Finset.mem_singleton.mp ha'
  exact Prod.ext rfl (Subtype.ext (eq_sub_of_add_eq' hab'))

/-- The whole group `Finset.univ` tiles any finite additive abelian group $G$. -/
theorem isAddTile_univ [Fintype G] : (Finset.univ : Finset G).IsAddTile := by
  refine ⟨{0}, fun g ↦ ⟨(⟨g, Finset.mem_univ g⟩, ⟨0, Finset.mem_singleton_self 0⟩), add_zero g,
    fun ⟨⟨a', _⟩, ⟨b', hb'⟩⟩ hab' ↦ ?_⟩⟩
  obtain rfl := Finset.mem_singleton.mp hb'; exact Prod.ext (Subtype.ext (by simpa using hab')) rfl

/-- The cardinality of an additive tile divides $|G|$. -/
theorem IsAddTile.card_dvd [Fintype G] {A : Finset G} (h : A.IsAddTile) :
    A.card ∣ Fintype.card G := by obtain ⟨B, hB⟩ := h; exact ⟨B.card, hB.card_mul_card.symm⟩

/-- Right translation preserves `Finset.IsAddTile`. -/
theorem isAddTile_image_add_right [DecidableEq G] (A : Finset G) (t : G) :
    (A.image (· + t)).IsAddTile ↔ A.IsAddTile := by
  simp only [isAddTile_iff, isAddTiling_image_add_right]

private lemma isAddTile_image_addEquiv_of {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq Y] (f : X ≃+ Y) {S : Finset X} (hS : S.IsAddTile) : (S.image f).IsAddTile := by
  classical
  obtain ⟨B, hB⟩ := hS; refine ⟨B.image f, fun y ↦ ?_⟩
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, huniq⟩ := hB (f.symm y)
  refine ⟨(⟨f a, Finset.mem_image_of_mem _ ha⟩, ⟨f b, Finset.mem_image_of_mem _ hb⟩),
    by change f a + f b = y; rw [← map_add, show a + b = f.symm y from hab, f.apply_symm_apply],
    fun ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ hxy' ↦ ?_⟩
  rcases Finset.mem_image.mp hx' with ⟨a', ha', rfl⟩
  rcases Finset.mem_image.mp hy' with ⟨b', hb', rfl⟩
  have hsum' : (⟨a', ha'⟩ : ↥S).val + (⟨b', hb'⟩ : ↥B).val = f.symm y := f.injective (by
    change f (a' + b') = f (f.symm y); rw [map_add, f.apply_symm_apply]; exact hxy')
  rcases Prod.ext_iff.mp (huniq (⟨a', ha'⟩, ⟨b', hb'⟩) hsum') with ⟨h1, h2⟩
  exact Prod.ext (Subtype.ext (congrArg f (Subtype.ext_iff.mp h1)))
    (Subtype.ext (congrArg f (Subtype.ext_iff.mp h2)))

/-- Transporting a finite subset along an additive group isomorphism preserves
`Finset.IsAddTile`. -/
theorem isAddTile_image_addEquiv {H : Type*} [AddCommGroup H] [DecidableEq H]
    (e : G ≃+ H) (A : Finset G) : (A.image e).IsAddTile ↔ A.IsAddTile := by
  classical
  exact ⟨fun h ↦ by simpa [Finset.image_image] using isAddTile_image_addEquiv_of e.symm h,
    isAddTile_image_addEquiv_of e⟩

end Tiling

/-! ### Spectral Sets and Orthogonal Character Bases -/

section Spectral
variable {G : Type*} [AddCommGroup G]

/-- A finite set of characters $S \subseteq \widehat{G}$ is a *spectrum* of $A \subseteq G$
if $|S| = |A|$ and distinct characters in $S$ are pairwise orthogonal in $L^2(A)$. -/
def IsCharSpectrum (A : Finset G) (S : Finset (AddChar G ℂ)) : Prop :=
  S.card = A.card ∧ ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → ∑ a ∈ A, γ₁ a * star (γ₂ a) = 0

theorem isCharSpectrum_def (A : Finset G) (S : Finset (AddChar G ℂ)) : A.IsCharSpectrum S =
    (S.card = A.card ∧ ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → ∑ a ∈ A, γ₁ a * star (γ₂ a) = 0) := by rfl

@[simp, grind =] theorem isCharSpectrum_iff (A : Finset G) (S : Finset (AddChar G ℂ)) :
    A.IsCharSpectrum S ↔
      S.card = A.card ∧ ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → ∑ a ∈ A, γ₁ a * star (γ₂ a) = 0 := by rfl

/-- A finite subset $A \subseteq G$ is *spectral* if it admits a finite character spectrum. -/
def IsSpectral (A : Finset G) : Prop := ∃ S : Finset (AddChar G ℂ), A.IsCharSpectrum S

theorem isSpectral_def (A : Finset G) :
    A.IsSpectral = ∃ S : Finset (AddChar G ℂ), A.IsCharSpectrum S := by rfl

@[simp, grind =] theorem isSpectral_iff (A : Finset G) :
    A.IsSpectral ↔ ∃ S : Finset (AddChar G ℂ), A.IsCharSpectrum S := by rfl

/-- Every singleton $\{a\} \subseteq G$ is spectral with spectrum $\{0\}$. -/
theorem isSpectral_singleton (a : G) : ({a} : Finset G).IsSpectral := by
  refine ⟨{0}, by simp, fun γ₁ h₁ γ₂ h₂ hne ↦ ?_⟩
  rw [Finset.mem_singleton] at h₁ h₂; exact absurd (h₁.trans h₂.symm) hne

private lemma isCharSpectrum_image_add_right_of [DecidableEq G] {A : Finset G}
    {S : Finset (AddChar G ℂ)} (t : G) (h : A.IsCharSpectrum S) :
    (A.image (· + t)).IsCharSpectrum S := by
  refine ⟨h.1.trans (Finset.card_image_of_injective A (add_left_injective t)).symm,
    fun γ₁ h₁ γ₂ h₂ hne ↦ ?_⟩
  rw [Finset.sum_image (fun x _ y _ h ↦ add_right_cancel h)]
  have hsum : ∑ a ∈ A, γ₁ (a + t) * star (γ₂ (a + t)) =
      (γ₁ t * star (γ₂ t)) * ∑ a ∈ A, γ₁ a * star (γ₂ a) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by
      rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, RCLike.star_def, map_mul,
        ← RCLike.star_def]; ring
  rw [hsum, h.2 γ₁ h₁ γ₂ h₂ hne, mul_zero]

/-- Right translation preserves character spectra. -/
theorem isCharSpectrum_image_add_right [DecidableEq G] (A : Finset G)
    (S : Finset (AddChar G ℂ)) (t : G) :
    (A.image (· + t)).IsCharSpectrum S ↔ A.IsCharSpectrum S := by
  refine ⟨fun h ↦ ?_, isCharSpectrum_image_add_right_of t⟩
  rw [← show (A.image (· + t)).image (· + (-t)) = A by rw [Finset.image_image]; simp]
  exact isCharSpectrum_image_add_right_of (-t) h

/-- Right translation preserves `Finset.IsSpectral`. -/
theorem isSpectral_image_add_right [DecidableEq G] (A : Finset G) (t : G) :
    (A.image (· + t)).IsSpectral ↔ A.IsSpectral := by
  simp only [isSpectral_iff, isCharSpectrum_image_add_right]

private lemma isSpectral_image_addEquiv_of {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq Y] (f : X ≃+ Y) {B : Finset X} (hB : B.IsSpectral) : (B.image f).IsSpectral := by
  obtain ⟨S, hScard, hSorth⟩ := hB
  let φ : AddChar X ℂ ↪ AddChar Y ℂ := ⟨fun γ ↦ γ.compAddMonoidHom f.symm.toAddMonoidHom,
    fun _ _ h ↦ by ext x; simpa using DFunLike.congr_fun h (f x)⟩
  refine ⟨S.map φ, by rw [Finset.card_map, hScard, Finset.card_image_of_injective B f.injective],
    fun ψ₁ h₁ ψ₂ h₂ hne ↦ ?_⟩
  rcases Finset.mem_map.mp h₁ with ⟨γ₁, hγ₁, rfl⟩; rcases Finset.mem_map.mp h₂ with ⟨γ₂, hγ₂, rfl⟩
  rw [Finset.sum_image (fun x _ y _ h ↦ f.injective h)]
  simpa [φ] using hSorth γ₁ hγ₁ γ₂ hγ₂ (fun heq ↦ hne (by rw [heq]))

/-- Transporting a finite subset along an additive group isomorphism preserves
`Finset.IsSpectral`. -/
theorem isSpectral_image_addEquiv {H : Type*} [AddCommGroup H] [DecidableEq H]
    (e : G ≃+ H) (A : Finset G) : (A.image e).IsSpectral ↔ A.IsSpectral := by
  classical
  exact ⟨fun h ↦ by simpa [Finset.image_image] using isSpectral_image_addEquiv_of e.symm h,
    isSpectral_image_addEquiv_of e⟩

/-- The restrictions of a character spectrum $S$ of $A$ form a linearly independent spanning
family of $A \to \mathbb{C}$. -/
theorem IsCharSpectrum.linearIndependent_and_span [Finite G] {A : Finset G}
    {S : Finset (AddChar G ℂ)} (hS : A.IsCharSpectrum S) :
    LinearIndependent ℂ (fun γ : S ↦ (fun a : A ↦ (γ : AddChar G ℂ) a)) ∧
      Submodule.span ℂ (Set.range (fun γ : S ↦ (fun a : A ↦ (γ : AddChar G ℂ) a))) = ⊤ := by
  let v : S → (A → ℂ) := fun γ a ↦ (γ : AddChar G ℂ) a
  have hlin : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc γ₀
    have hpair : ∑ a : A, (∑ γ : S, c γ • v γ) a * star ((γ₀ : AddChar G ℂ) a) = 0 := by
      rw [hc]; simp
    have hexp : ∑ a : A, (∑ γ : S, c γ • v γ) a * star ((γ₀ : AddChar G ℂ) a) =
        ∑ γ : S, c γ * ∑ a : A, (γ : AddChar G ℂ) a * star ((γ₀ : AddChar G ℂ) a) := by
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdiag : ∑ γ : S, c γ * ∑ a : A, (γ : AddChar G ℂ) a * star ((γ₀ : AddChar G ℂ) a) =
        c γ₀ * (A.card : ℂ) := by
      rw [Finset.sum_eq_single γ₀]
      · have h1 : ∑ a : A, (γ₀ : AddChar G ℂ) a * star ((γ₀ : AddChar G ℂ) a) =
            ∑ _a : A, (1 : ℂ) := Finset.sum_congr rfl fun a _ ↦ by
          rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply,
            one_pow, Complex.ofReal_one]
        rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
      · intro γ _ hne; rw [(Finset.sum_coe_sort A
          (fun a ↦ (γ : AddChar G ℂ) a * star ((γ₀ : AddChar G ℂ) a))).trans
          (hS.2 γ.val γ.property γ₀.val γ₀.property (fun h ↦ hne (Subtype.ext h))), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ γ₀) hnot
    rw [hexp, hdiag] at hpair
    have hSc : 0 < S.card := Finset.card_pos.mpr ⟨γ₀.val, γ₀.property⟩
    rw [hS.1] at hSc; exact (mul_eq_zero.mp hpair).resolve_right (Nat.cast_ne_zero.mpr hSc.ne')
  refine ⟨hlin, ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · obtain rfl : A = ∅ := Finset.card_eq_zero.mp hS.1.symm; exact Subsingleton.elim _ _
  · have : Nonempty S := hSne.to_subtype
    have hcard : Fintype.card S = Module.finrank ℂ (A → ℂ) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe, hS.1]
    simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using
      (basisOfLinearIndependentOfCardEqFinrank hlin hcard).span_eq

/-- Every nonzero difference $\gamma_1 - \gamma_2$ of distinct spectrum characters vanishes in
`AddChar.realDft (Set.indicator (A : Set G) 1)`. -/
theorem IsCharSpectrum.realDft_indicator_sub_eq_zero [Fintype G] {A : Finset G}
    {S : Finset (AddChar G ℂ)} (hS : A.IsCharSpectrum S) {γ₁ γ₂ : AddChar G ℂ}
    (h₁ : γ₁ ∈ S) (h₂ : γ₂ ∈ S) (hne : γ₁ ≠ γ₂) :
    AddChar.realDft (Set.indicator (A : Set G) 1) (γ₁ - γ₂) = 0 := by
  rw [AddChar.realDft_indicator_apply]
  calc ∑ a ∈ A, (γ₁ - γ₂) a
      = ∑ a ∈ A, γ₁ a * star (γ₂ a) := Finset.sum_congr rfl fun a _ ↦ by
          rw [AddChar.sub_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, RCLike.star_def]
    _ = 0 := hS.2 γ₁ h₁ γ₂ h₂ hne
end Spectral

/-! ### Weak Pd-Tiling, Functional Pd-Tiling, and Pd-Flatness -/

section WeakPdTiling
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A finite subset $A \subseteq G$ *weakly pd-tiles* $G$ with witness $h \colon G \to \mathbb{R}$
if $h \ge 0$, $h(0) = 1$, $1_A * h = 1_G$, and $\widehat{h}(\gamma) \in [0, \infty)$. -/
def IsWeakPdTiling (A : Finset G) (h : G → ℝ) : Prop :=
  (∀ x, 0 ≤ h x) ∧ h 0 = 1 ∧ AddChar.realConv (Set.indicator (A : Set G) 1) h = 1 ∧
    ∀ γ : AddChar G ℂ, (AddChar.realDft h γ).im = 0 ∧ 0 ≤ (AddChar.realDft h γ).re

theorem isWeakPdTiling_def (A : Finset G) (h : G → ℝ) :
    A.IsWeakPdTiling h = ((∀ x, 0 ≤ h x) ∧ h 0 = 1 ∧
      AddChar.realConv (Set.indicator (A : Set G) 1) h = 1 ∧
      ∀ γ : AddChar G ℂ, (AddChar.realDft h γ).im = 0 ∧ 0 ≤ (AddChar.realDft h γ).re) := by rfl

@[simp, grind =] theorem isWeakPdTiling_iff (A : Finset G) (h : G → ℝ) :
    A.IsWeakPdTiling h ↔ (∀ x, 0 ≤ h x) ∧ h 0 = 1 ∧
      AddChar.realConv (Set.indicator (A : Set G) 1) h = 1 ∧
      ∀ γ : AddChar G ℂ, (AddChar.realDft h γ).im = 0 ∧ 0 ≤ (AddChar.realDft h γ).re := by rfl

/-- A finite subset $A \subseteq G$ is a *weak pd-tile* if `A.IsWeakPdTiling h` for some `h`. -/
def IsWeakPdTile (A : Finset G) : Prop := ∃ h : G → ℝ, A.IsWeakPdTiling h

theorem isWeakPdTile_def (A : Finset G) : A.IsWeakPdTile = ∃ h : G → ℝ, A.IsWeakPdTiling h := by rfl

@[simp, grind =] theorem isWeakPdTile_iff (A : Finset G) :
    A.IsWeakPdTile ↔ ∃ h : G → ℝ, A.IsWeakPdTiling h := by rfl

/-- Nonnegativity of a weak pd-tiling witness. -/
theorem IsWeakPdTiling.nonneg {A : Finset G} {h : G → ℝ} (hA : A.IsWeakPdTiling h) (x : G) :
    0 ≤ h x := hA.1 x

/-- Value at $0$ of a weak pd-tiling witness. -/
theorem IsWeakPdTiling.apply_zero {A : Finset G} {h : G → ℝ} (hA : A.IsWeakPdTiling h) :
    h 0 = 1 := hA.2.1

/-- Convolution identity $1_A * h = 1_G$ of a weak pd-tiling witness. -/
theorem IsWeakPdTiling.realConv_eq {A : Finset G} {h : G → ℝ} (hA : A.IsWeakPdTiling h) :
    AddChar.realConv (Set.indicator (A : Set G) 1) h = 1 := hA.2.2.1

/-- Real-spectrum condition $\mathrm{Im}\,\widehat{h}(\gamma) = 0$. -/
theorem IsWeakPdTiling.im_realDft_eq_zero {A : Finset G} {h : G → ℝ} (hA : A.IsWeakPdTiling h)
    (γ : AddChar G ℂ) : (AddChar.realDft h γ).im = 0 := (hA.2.2.2 γ).1

/-- Spectral nonnegativity $\mathrm{Re}\,\widehat{h}(\gamma) \ge 0$. -/
theorem IsWeakPdTiling.re_realDft_nonneg {A : Finset G} {h : G → ℝ} (hA : A.IsWeakPdTiling h)
    (γ : AddChar G ℂ) : 0 ≤ (AddChar.realDft h γ).re := (hA.2.2.2 γ).2

/-- Every weak pd-tile is nonempty. -/
theorem IsWeakPdTiling.nonempty {A : Finset G} {h : G → ℝ} (hA : A.IsWeakPdTiling h) :
    A.Nonempty := by
  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
  have h0 := congrFun hA.realConv_eq 0
  rw [AddChar.realConv_indicator_left, Finset.sum_empty, Pi.one_apply] at h0; exact zero_ne_one h0

/-- Support separation for a weak pd-tiling: $(A - A) \cap \mathrm{supp}(h) = \{0\}$. -/
theorem IsWeakPdTiling.support_sub_inter_support {A : Finset G} {h : G → ℝ}
    (hA : A.IsWeakPdTiling h) : ((A : Set G) - (A : Set G)) ∩ Function.support h = {0} := by
  classical
  ext x; simp only [Set.mem_inter_iff, Set.mem_sub, Finset.mem_coe, Function.mem_support,
    Set.mem_singleton_iff]
  refine ⟨?_, fun h0 ↦ h0 ▸ let ⟨a, ha⟩ := hA.nonempty; ⟨⟨a, ha, a, ha, sub_self a⟩,
    by rw [hA.apply_zero]; exact one_ne_zero⟩⟩
  rintro ⟨⟨a, ha, a', ha', rfl⟩, hx⟩; by_contra hne
  have hpos : 0 < h (a - a') := lt_of_le_of_ne (hA.nonneg _) (Ne.symm hx)
  have hconv : AddChar.realConv (Set.indicator (A : Set G) 1) h a = 1 := congrFun hA.realConv_eq a
  rw [AddChar.realConv_indicator_left] at hconv
  have hge : h 0 + h (a - a') ≤ ∑ b ∈ A, h (a - b) := by
    rw [← Finset.add_sum_erase _ _ ha, sub_self]
    exact add_le_add_right (Finset.single_le_sum (fun b _ ↦ hA.nonneg (a - b))
      (Finset.mem_erase.mpr ⟨fun e ↦ hne (sub_eq_zero.mpr e.symm), ha'⟩)) _
  rw [hconv, hA.apply_zero] at hge; linarith

/-- Every weak pd-tiling function $h$ is automatically even: $h(-x) = h(x)$. -/
theorem IsWeakPdTiling.even {A : Finset G} {h : G → ℝ} (hA : A.IsWeakPdTiling h) (x : G) :
    h (-x) = h x := AddChar.even_of_im_realDft_eq_zero hA.im_realDft_eq_zero x

/-- Spectral product identity for a weak pd-tiling. -/
theorem IsWeakPdTiling.realDft_mul_eq {A : Finset G} {h : G → ℝ} (hA : A.IsWeakPdTiling h)
    (γ : AddChar G ℂ) : AddChar.realDft (Set.indicator (A : Set G) 1) γ * AddChar.realDft h γ =
      if γ = 0 then (Fintype.card G : ℂ) else 0 := by
  have hft := congrArg (fun f ↦ AddChar.realDft f γ) hA.realConv_eq
  rwa [AddChar.realDft_realConv_apply, AddChar.realDft_const_one] at hft

/-- Mass conservation identity for a weak pd-tiling: $|A| \sum_{x \in G} h(x) = |G|$. -/
theorem IsWeakPdTiling.card_mul_sum_eq_card {A : Finset G} {h : G → ℝ} (hA : A.IsWeakPdTiling h) :
    (A.card : ℝ) * ∑ x : G, h x = (Fintype.card G : ℝ) := by
  have hsum := congrArg (fun f ↦ ∑ x : G, f x) hA.realConv_eq; rw [AddChar.sum_realConv] at hsum
  have hind : ∑ x : G, Set.indicator (A : Set G) (1 : G → ℝ) x = (A.card : ℝ) := by
    rw [show ∑ x : G, Set.indicator (A : Set G) (1 : G → ℝ) x =
      ∑ x : G, Set.indicator (A : Set G) 1 x * (1 : ℝ) by simp,
      sum_indicator_mul_eq A (fun _ ↦ (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hind] at hsum; simpa using hsum

/-- Right translation preserves `Finset.IsWeakPdTiling`. -/
theorem isWeakPdTiling_image_add_right [DecidableEq G] (A : Finset G) (h : G → ℝ) (t : G) :
    (A.image (· + t)).IsWeakPdTiling h ↔ A.IsWeakPdTiling h := by
  have hconv (x : G) : AddChar.realConv
      (Set.indicator ((A.image (· + t) : Finset G) : Set G) 1) h x =
        AddChar.realConv (Set.indicator (A : Set G) 1) h (x - t) := by
    rw [AddChar.realConv_indicator_left, AddChar.realConv_indicator_left,
      Finset.sum_image (fun a _ b _ hab ↦ add_right_cancel hab)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [sub_sub, add_comm t a, ← sub_sub]
  simp only [isWeakPdTiling_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun heq ↦ funext fun x ↦ by
    have hx := congrFun heq (x + t); rwa [hconv, add_sub_cancel_right, Pi.one_apply] at hx,
    fun heq ↦ funext fun x ↦ by rw [hconv, heq, Pi.one_apply, Pi.one_apply]⟩

/-- Right translation preserves `Finset.IsWeakPdTile`. -/
theorem isWeakPdTile_image_add_right [DecidableEq G] (A : Finset G) (t : G) :
    (A.image (· + t)).IsWeakPdTile ↔ A.IsWeakPdTile := by
  simp only [isWeakPdTile_iff, isWeakPdTiling_image_add_right]

private lemma autocorr_nonneg (B : Finset G) (x : G) :
    0 ≤ ((B.card : ℝ)⁻¹ • AddChar.realConv (Set.indicator (B : Set G) 1)
      (fun y ↦ Set.indicator (B : Set G) 1 (-y))) x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (AddChar.realConv_nonneg (indicator_nonneg_real _)
    (fun y ↦ indicator_nonneg_real _ (-y)) x)

private lemma autocorr_zero {B : Finset G} (hB : B.Nonempty) :
    ((B.card : ℝ)⁻¹ • AddChar.realConv (Set.indicator (B : Set G) 1)
      (fun y ↦ Set.indicator (B : Set G) 1 (-y))) 0 = 1 := by
  rw [Pi.smul_apply, smul_eq_mul, AddChar.realConv_indicator_left]
  have hsum : ∑ b ∈ B, Set.indicator (B : Set G) (1 : G → ℝ) (-(0 - b)) = (B.card : ℝ) :=
    (Finset.sum_congr rfl fun b (hb : b ∈ (B : Set G)) ↦ by
      rw [zero_sub, neg_neg, Set.indicator_of_mem hb, Pi.one_apply]).trans (by simp)
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hB.card_ne_zero)]

private lemma realDft_autocorr (B : Finset G) (γ : AddChar G ℂ) :
    AddChar.realDft ((B.card : ℝ)⁻¹ • AddChar.realConv (Set.indicator (B : Set G) 1)
      (fun y ↦ Set.indicator (B : Set G) 1 (-y))) γ =
      (((B.card : ℝ)⁻¹ * ‖AddChar.realDft (Set.indicator (B : Set G) 1) γ‖ ^ 2 : ℝ) : ℂ) := by
  rw [AddChar.realDft_smul, Pi.smul_apply, smul_eq_mul, AddChar.realDft_realConv_reflect_apply]
  push_cast; rfl

private lemma realConv_autocorr_mul_eq_one (S : Finset G) (hS : S.Nonempty) (g : G → ℝ)
    (hmul : ∀ γ : AddChar G ℂ,
      AddChar.realDft (Set.indicator (S : Set G) 1) γ * AddChar.realDft g γ =
        if γ = 0 then (Fintype.card G : ℂ) else 0) :
    AddChar.realConv ((S.card : ℝ)⁻¹ • AddChar.realConv (Set.indicator (S : Set G) 1)
      (fun x ↦ Set.indicator (S : Set G) 1 (-x))) g = 1 := by
  refine AddChar.realConv_eq_one_of_realDft_mul _ g fun γ ↦ ?_; rw [realDft_autocorr]
  have hSne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hsq : ((‖AddChar.realDft (Set.indicator (S : Set G) 1) γ‖ ^ 2 : ℝ) : ℂ) =
      conj (AddChar.realDft (Set.indicator (S : Set G) 1) γ) *
        AddChar.realDft (Set.indicator (S : Set G) 1) γ := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, hsq]
  have hγm := hmul γ; by_cases hγ : γ = 0
  · subst hγ; simp only [↓reduceIte] at hγm ⊢
    rw [mul_assoc, mul_assoc, hγm, AddChar.realDft_indicator_zero, Complex.conj_natCast,
      ← mul_assoc, inv_mul_cancel₀ hSne, one_mul]
  · simp only [hγ, ↓reduceIte] at hγm ⊢; rw [mul_assoc, mul_assoc, hγm, mul_zero, mul_zero]

/-- A translational tiling $A \oplus B = G$ induces a weak pd-tiling of $G$ by $A$ via
$h = \frac{1}{|B|} 1_B * 1_{-B}$. -/
theorem IsAddTiling.isWeakPdTiling {A B : Finset G} (hAB : A.IsAddTiling B) :
    A.IsWeakPdTiling ((B.card : ℝ)⁻¹ • AddChar.realConv (Set.indicator (B : Set G) 1)
      (fun x ↦ Set.indicator (B : Set G) 1 (-x))) := by
  have hconv : AddChar.realConv (Set.indicator (A : Set G) 1)
      ((B.card : ℝ)⁻¹ • AddChar.realConv (Set.indicator (B : Set G) 1)
        (fun x ↦ Set.indicator (B : Set G) 1 (-x))) = 1 := by
    rw [AddChar.realConv_comm]
    exact realConv_autocorr_mul_eq_one B hAB.nonempty_right _ fun γ ↦ by
      rw [mul_comm]; exact (isAddTiling_iff_realDft_indicator_mul_eq A B).mp hAB γ
  refine ⟨autocorr_nonneg B, autocorr_zero hAB.nonempty_right, hconv, fun γ ↦ ?_⟩
  rw [realDft_autocorr, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)⟩

/-- Every additive tile is a weak pd-tile. -/
theorem IsAddTile.isWeakPdTile {A : Finset G} (h : A.IsAddTile) : A.IsWeakPdTile := by
  obtain ⟨B, hB⟩ := h; exact ⟨_, hB.isWeakPdTiling⟩

/-- A nonempty spectral set $A \subseteq G$ with character spectrum $S$ weakly pd-tiles $G$ via
$h(x) = \frac{1}{|A|^2} \bigl\|\sum_{\gamma \in S} \gamma(x)\bigr\|^2$. -/
theorem IsCharSpectrum.isWeakPdTiling {A : Finset G} {S : Finset (AddChar G ℂ)}
    (hS : A.IsCharSpectrum S) (hA : A.Nonempty) :
    A.IsWeakPdTiling (((A.card : ℝ) ^ 2)⁻¹ • fun x : G ↦ ‖∑ γ ∈ S, γ x‖ ^ 2) := by
  let h : G → ℝ := ((A.card : ℝ) ^ 2)⁻¹ • fun x : G ↦ ‖∑ γ ∈ S, γ x‖ ^ 2
  have hAne : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_ne_zero
  have h0 : h 0 = 1 := by
    change ((A.card : ℝ) ^ 2)⁻¹ * ‖∑ γ ∈ S, γ 0‖ ^ 2 = 1
    rw [show ∑ γ ∈ S, γ 0 = (A.card : ℂ) by simp [hS.1], Complex.norm_natCast,
      inv_mul_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hA.card_ne_zero))]
  have hdft (χ : AddChar G ℂ) : AddChar.realDft h χ = ((((A.card : ℝ) ^ 2)⁻¹ *
      (Fintype.card G : ℝ) * AddChar.realConv (Set.indicator (S : Set (AddChar G ℂ)) 1)
        (Set.indicator ((-S : Finset (AddChar G ℂ)) : Set (AddChar G ℂ)) 1) χ : ℝ) : ℂ) := by
    simp only [h, AddChar.realDft_smul, Pi.smul_apply, smul_eq_mul,
      AddChar.realDft_norm_sq_sum_char_apply]; push_cast; ring
  have hconv : AddChar.realConv (Set.indicator (A : Set G) 1) h = 1 := by
    refine AddChar.realConv_eq_one_of_realDft_mul _ h fun χ ↦ ?_; rw [hdft]
    by_cases hχ : χ = 0
    · subst hχ; simp only [↓reduceIte]
      have hSconv0 : AddChar.realConv (Set.indicator (S : Set (AddChar G ℂ)) 1)
          (Set.indicator ((-S : Finset (AddChar G ℂ)) : Set (AddChar G ℂ)) 1) 0 = (A.card : ℝ) :=
        (AddChar.realConv_indicator_left S _ 0).trans ((Finset.sum_congr rfl fun γ hγ ↦ by
          have hm : -γ ∈ ((-S : Finset (AddChar G ℂ)) : Set (AddChar G ℂ)) :=
            Finset.mem_coe.mpr (Finset.mem_neg.mpr ⟨γ, hγ, rfl⟩)
          rw [zero_sub, Set.indicator_of_mem hm, Pi.one_apply]).trans (by simp [hS.1]))
      rw [AddChar.realDft_indicator_zero, hSconv0]; push_cast; field_simp [hAne]
    · simp only [hχ, ↓reduceIte]
      have hsum_zero : AddChar.realDft (Set.indicator (A : Set G) 1) χ *
          ((AddChar.realConv (Set.indicator (S : Set (AddChar G ℂ)) 1)
            (Set.indicator ((-S : Finset (AddChar G ℂ)) : Set (AddChar G ℂ)) 1) χ : ℝ) : ℂ) =
          0 := by
        rw [AddChar.realConv_indicator_left, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_eq_zero fun γ₁ hγ₁ ↦ ?_
        by_cases hmem : χ - γ₁ ∈ ((-S : Finset (AddChar G ℂ)) : Set (AddChar G ℂ))
        · have hmem' : γ₁ - χ ∈ S := by
            rcases Finset.mem_neg.mp (Finset.mem_coe.mp hmem) with ⟨γ₂, hγ₂, heq⟩
            rwa [show γ₁ - χ = γ₂ by rw [← neg_sub χ γ₁, ← heq, neg_neg]]
          have hzero := hS.realDft_indicator_sub_eq_zero hγ₁ hmem'
            (fun heq ↦ hχ (sub_eq_self.mp heq.symm))
          rw [sub_sub_cancel] at hzero; rw [hzero, zero_mul]
        · rw [Set.indicator_of_notMem hmem, Complex.ofReal_zero, mul_zero]
      rw [Complex.ofReal_mul, mul_left_comm, hsum_zero, mul_zero]
  refine ⟨fun _ ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _), h0, hconv, fun χ ↦ ?_⟩
  rw [hdft χ, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Nat.cast_nonneg _))
    (AddChar.realConv_nonneg (indicator_nonneg_real _) (indicator_nonneg_real _) χ)⟩

/-- Every nonempty spectral set weakly pd-tiles $G$. -/
theorem IsSpectral.isWeakPdTile {A : Finset G} (hspec : A.IsSpectral) (hA : A.Nonempty) :
    A.IsWeakPdTile := by obtain ⟨S, hS⟩ := hspec; exact ⟨_, hS.isWeakPdTiling hA⟩

end WeakPdTiling
end Finset

namespace AddChar
section FunctionalPdTiling
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A pair $(f, h)$ is a *functional pd-tiling* if $f, h \ge 0$, $f(0) = h(0) = 1$, $f * h = 1_G$,
and $\widehat{f}, \widehat{h}$ are real and nonnegative on $\widehat{G}$. -/
def IsFunctionalPdTiling (f h : G → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ h x) ∧ f 0 = 1 ∧ h 0 = 1 ∧ realConv f h = 1 ∧
    (∀ γ : AddChar G ℂ, (realDft f γ).im = 0 ∧ 0 ≤ (realDft f γ).re) ∧
    (∀ γ : AddChar G ℂ, (realDft h γ).im = 0 ∧ 0 ≤ (realDft h γ).re)

theorem isFunctionalPdTiling_def (f h : G → ℝ) :
    IsFunctionalPdTiling f h = ((∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ h x) ∧ f 0 = 1 ∧ h 0 = 1 ∧
      realConv f h = 1 ∧ (∀ γ : AddChar G ℂ, (realDft f γ).im = 0 ∧ 0 ≤ (realDft f γ).re) ∧
      (∀ γ : AddChar G ℂ, (realDft h γ).im = 0 ∧ 0 ≤ (realDft h γ).re)) := by rfl

@[simp, grind =] theorem isFunctionalPdTiling_iff (f h : G → ℝ) :
    IsFunctionalPdTiling f h ↔ (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ h x) ∧ f 0 = 1 ∧ h 0 = 1 ∧
      realConv f h = 1 ∧ (∀ γ : AddChar G ℂ, (realDft f γ).im = 0 ∧ 0 ≤ (realDft f γ).re) ∧
      (∀ γ : AddChar G ℂ, (realDft h γ).im = 0 ∧ 0 ≤ (realDft h γ).re) := by rfl

/-- Symmetry of `AddChar.IsFunctionalPdTiling`. -/
theorem isFunctionalPdTiling_comm (f h : G → ℝ) :
    IsFunctionalPdTiling f h ↔ IsFunctionalPdTiling h f := by
  simp only [isFunctionalPdTiling_iff, realConv_comm f h]; tauto

/-- The left component of a functional pd-tiling is even. -/
theorem IsFunctionalPdTiling.even_left {f h : G → ℝ} (hfh : IsFunctionalPdTiling f h) (x : G) :
    f (-x) = f x := even_of_im_realDft_eq_zero (fun γ ↦ (hfh.2.2.2.2.2.1 γ).1) x

/-- The right component of a functional pd-tiling is even. -/
theorem IsFunctionalPdTiling.even_right {f h : G → ℝ} (hfh : IsFunctionalPdTiling f h) (x : G) :
    h (-x) = h x := even_of_im_realDft_eq_zero (fun γ ↦ (hfh.2.2.2.2.2.2 γ).1) x

/-- Support separation for a functional pd-tiling:
$\mathrm{supp}(f) \cap \mathrm{supp}(h) = \{0\}$. -/
theorem IsFunctionalPdTiling.support_inter {f h : G → ℝ} (hfh : IsFunctionalPdTiling f h) :
    Function.support f ∩ Function.support h = {0} := by
  classical
  ext x; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_singleton_iff]
  refine ⟨?_, fun h0 ↦ h0 ▸ by rw [hfh.2.2.1, hfh.2.2.2.1]; exact ⟨one_ne_zero, one_ne_zero⟩⟩
  rintro ⟨hfx, hhx⟩; by_contra hx0
  have h0 : realConv f h 0 = 1 := congrFun hfh.2.2.2.2.1 0
  rw [realConv_apply] at h0; simp_rw [zero_sub, hfh.even_left] at h0
  have hge : f 0 * h 0 + f x * h x ≤ ∑ y : G, f y * h y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : G))]
    exact add_le_add_right (Finset.single_le_sum (fun y _ ↦ mul_nonneg (hfh.1 y) (hfh.2.1 y))
      (Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩)) _
  have hpos : 0 < f x * h x :=
    mul_pos (lt_of_le_of_ne (hfh.1 x) (Ne.symm hfx)) (lt_of_le_of_ne (hfh.2.1 x) (Ne.symm hhx))
  rw [h0, hfh.2.2.1, hfh.2.2.2.1, mul_one] at hge; linarith

/-- Fourier-side convolution identity for a functional pd-tiling. -/
theorem IsFunctionalPdTiling.realConv_realDftRe_eq_const {f h : G → ℝ}
    (hfh : IsFunctionalPdTiling f h) :
    realConv (realDftRe f) (realDftRe h) = fun _ ↦ (Fintype.card G : ℝ) :=
  AddChar.realConv_realDftRe_eq_const hfh.even_left hfh.even_right hfh.2.2.1 hfh.2.2.2.1
    hfh.support_inter
end FunctionalPdTiling
end AddChar

namespace Finset
section FunctionalPdTilingBridge
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Every weak pd-tiling $1_A * h = 1_G$ induces a functional pd-tiling $(f, h)$ with
$f = \frac{1}{|A|} 1_A * 1_{-A}$. -/
theorem IsWeakPdTiling.isFunctionalPdTiling {A : Finset G} {h : G → ℝ}
    (hA : A.IsWeakPdTiling h) : AddChar.IsFunctionalPdTiling ((A.card : ℝ)⁻¹ •
      AddChar.realConv (Set.indicator (A : Set G) 1)
        (fun x ↦ Set.indicator (A : Set G) 1 (-x))) h := by
  refine ⟨Finset.autocorr_nonneg A, hA.1, Finset.autocorr_zero hA.nonempty, hA.2.1,
    Finset.realConv_autocorr_mul_eq_one A hA.nonempty h hA.realDft_mul_eq, fun γ ↦ ?_, hA.2.2.2⟩
  rw [Finset.realDft_autocorr, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)⟩

end FunctionalPdTilingBridge
end Finset

namespace AddCommGroup
section PdFlat

/-- A finite additive abelian group $G$ is *pd-flat* if every weak pd-tile in $G$ tiles $G$
properly. -/
def IsPdFlat (G : Type*) [AddCommGroup G] [Fintype G] : Prop :=
  ∀ A : Finset G, A.IsWeakPdTile → A.IsAddTile

theorem isPdFlat_def (G : Type*) [AddCommGroup G] [Fintype G] :
    IsPdFlat G = ∀ A : Finset G, A.IsWeakPdTile → A.IsAddTile := by rfl

@[simp, grind =] theorem isPdFlat_iff (G : Type*) [AddCommGroup G] [Fintype G] :
    IsPdFlat G ↔ ∀ A : Finset G, A.IsWeakPdTile → A.IsAddTile := by rfl

/-- On any pd-flat group, every nonempty spectral set tiles the group. -/
theorem IsPdFlat.isAddTile_of_isSpectral {G : Type*} [AddCommGroup G] [Fintype G]
    (hflat : IsPdFlat G) {A : Finset G} (hspec : A.IsSpectral) (hA : A.Nonempty) :
    A.IsAddTile := hflat A (hspec.isWeakPdTile hA)

/-- Transfer of pd-flatness along an additive group isomorphism. -/
theorem isPdFlat_of_addEquiv {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [Fintype H] (e : G ≃+ H) (hG : IsPdFlat G) : IsPdFlat H := by
  classical
  intro B ⟨h, hh⟩; let A : Finset G := B.image e.symm
  have hAw : A.IsWeakPdTiling (fun x ↦ h (e x)) := by
    refine ⟨fun x ↦ hh.nonneg (e x), by simpa using hh.apply_zero, ?_, fun γ ↦ ?_⟩
    · ext x; rw [AddChar.realConv_indicator_left, Pi.one_apply,
        (Finset.sum_image (fun _ _ _ _ h12 ↦ e.symm.injective h12)).trans
          (Finset.sum_congr rfl fun b _ ↦ by rw [map_sub, e.apply_symm_apply]),
        ← AddChar.realConv_indicator_left, hh.realConv_eq, Pi.one_apply]
    · let ψ : AddChar H ℂ := γ.compAddMonoidHom e.symm.toAddMonoidHom
      rw [show AddChar.realDft (fun x ↦ h (e x)) γ = AddChar.realDft h ψ by
        rw [AddChar.realDft_apply, AddChar.realDft_apply]
        exact Fintype.sum_equiv e.toEquiv _ _ fun x ↦ by simp [ψ]]
      exact ⟨hh.im_realDft_eq_zero ψ, hh.re_realDft_nonneg ψ⟩
  obtain ⟨C, hC⟩ := hG A ⟨_, hAw⟩; rw [show B = A.image e by simp [A, Finset.image_image]]
  exact (Finset.isAddTile_image_addEquiv e A).mpr ⟨C, hC⟩

/-- If $G \times H$ is pd-flat, then the left factor $G$ is pd-flat. -/
theorem isPdFlat_left_of_prod {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [Fintype H] (hGH : IsPdFlat (G × H)) : IsPdFlat G := by
  classical
  intro A ⟨h, hA⟩; let A' : Finset (G × H) := A ×ˢ {0}; let h' : G × H → ℝ := fun p ↦ h p.1
  have hA' : A'.IsWeakPdTiling h' := by
    refine ⟨fun p ↦ hA.nonneg p.1, hA.apply_zero, ?_, fun χ ↦ ?_⟩
    · ext ⟨x, y⟩; rw [AddChar.realConv_indicator_left, Pi.one_apply,
        show ∑ p ∈ A', h' ((x, y) - p) = ∑ a ∈ A, h (x - a) by
          dsimp [A', h']; rw [Finset.sum_product_right, Finset.sum_singleton],
        ← AddChar.realConv_indicator_left, hA.realConv_eq, Pi.one_apply]
    · let χ₁ : AddChar G ℂ := χ.compAddMonoidHom (AddMonoidHom.inl G H)
      let χ₂ : AddChar H ℂ := χ.compAddMonoidHom (AddMonoidHom.inr G H)
      have hdft : AddChar.realDft h' χ =
          AddChar.realDft h χ₁ * (if χ₂ = 0 then (Fintype.card H : ℂ) else 0) := by
        rw [AddChar.realDft_apply, Fintype.sum_prod_type]
        have hsplit (x : G) (y : H) : χ (x, y) * (h' (x, y) : ℂ) = (χ₁ x * (h x : ℂ)) * χ₂ y := by
          have hχ : χ (x, y) = χ₁ x * χ₂ y := by
            rw [show (x, y) = AddMonoidHom.inl G H x + AddMonoidHom.inr G H y by ext <;> simp,
              AddChar.map_add_eq_mul]; rfl
          rw [hχ]; simp only [h']; ring
        simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, AddChar.sum_eq_ite,
          AddChar.realDft_apply]
      rw [hdft]; by_cases hχ₂ : χ₂ = 0
      · simp only [hχ₂, ↓reduceIte]; exact ⟨by rw [Complex.mul_im, Complex.natCast_im, mul_zero,
          zero_add, Complex.natCast_re, hA.im_realDft_eq_zero χ₁, zero_mul], by
          rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
          exact mul_nonneg (hA.re_realDft_nonneg χ₁) (Nat.cast_nonneg _)⟩
      · simp only [hχ₂, ↓reduceIte, mul_zero, Complex.zero_im, Complex.zero_re, le_refl, and_self]
  obtain ⟨B', hB'⟩ := hGH A' ⟨h', hA'⟩
  refine ⟨Finset.univ.filter (fun g : G ↦ (g, (0 : H)) ∈ B'), fun g ↦ ?_⟩
  obtain ⟨⟨⟨⟨a, z⟩, haz⟩, ⟨⟨b, y⟩, hby⟩⟩, hsum, huniq⟩ := hB' (g, (0 : H))
  have hz0 : z = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp haz).2
  have hbB : b ∈ Finset.univ.filter (fun x : G ↦ (x, (0 : H)) ∈ B') :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ b,
      (by simpa [hz0] using (Prod.ext_iff.mp hsum).2 : y = 0) ▸ hby⟩
  refine ⟨(⟨a, (Finset.mem_product.mp haz).1⟩, ⟨b, hbB⟩), (Prod.ext_iff.mp hsum).1,
    fun ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab' ↦ ?_⟩
  rcases Prod.ext_iff.mp (huniq (⟨(a', 0), Finset.mem_product.mpr ⟨ha',
    Finset.mem_singleton_self 0⟩⟩, ⟨(b', 0), (Finset.mem_filter.mp hb').2⟩)
    (Prod.ext hab' (add_zero 0))) with ⟨h1, h2⟩
  exact Prod.ext (Subtype.ext (Prod.ext_iff.mp (Subtype.ext_iff.mp h1)).1)
    (Subtype.ext (Prod.ext_iff.mp (Subtype.ext_iff.mp h2)).1)
end PdFlat
end AddCommGroup

/-! ### Concrete Nontrivial Witnesses on `ZMod 2`, `ZMod 3`, and `ZMod 4` -/

private lemma apply_eq_zero_of_isWeakPdTiling {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} {h : G → ℝ} (hA : A.IsWeakPdTiling h) {x : G} (hx0 : x ≠ 0)
    (hx : x ∈ (A : Set G) - (A : Set G)) : h x = 0 := by
  by_contra hnz
  have hmem : x ∈ ((A : Set G) - (A : Set G)) ∩ Function.support h := ⟨hx, hnz⟩
  rw [hA.support_sub_inter_support, Set.mem_singleton_iff] at hmem; exact hx0 hmem

private lemma zmodFour_pair_existsUnique (a₀ b₀ : ZMod 4)
    (ha₀ : a₀ ∈ ({0, 2} : Finset (ZMod 4))) (hb₀ : b₀ ∈ ({0, 1} : Finset (ZMod 4))) :
    ∃! p : ({0, 2} : Finset (ZMod 4)) × ({0, 1} : Finset (ZMod 4)),
      (p.1 : ZMod 4) + (p.2 : ZMod 4) = a₀ + b₀ := by
  refine ⟨(⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩), rfl, fun ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ h ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha₀ hb₀ ha' hb'
  rcases ha₀ with rfl | rfl <;> rcases hb₀ with rfl | rfl <;>
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  all_goals first | rfl | (dsimp at h; exact absurd h (by decide))

namespace Finset
section Witnesses

/-- Positive nontrivial witness: $\{0, 2\}$ tiles $\mathbb{Z}/4\mathbb{Z}$ with $\{0, 1\}$. -/
theorem isAddTiling_zmodFour_pair : ({0, 2} : Finset (ZMod 4)).IsAddTiling {0, 1} := fun g ↦ by
  rcases (by decide : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) g with rfl | rfl | rfl | rfl
  · exact zmodFour_pair_existsUnique 0 0 (by simp) (by simp)
  · exact zmodFour_pair_existsUnique 0 1 (by simp) (by simp)
  · exact zmodFour_pair_existsUnique 2 0 (by simp) (by simp)
  · exact zmodFour_pair_existsUnique 2 1 (by simp) (by simp)

/-- Positive nontrivial witness: $\{0, 2\}$ is an additive tile in $\mathbb{Z}/4\mathbb{Z}$. -/
theorem isAddTile_zmodFour_pair : ({0, 2} : Finset (ZMod 4)).IsAddTile :=
  ⟨{0, 1}, isAddTiling_zmodFour_pair⟩

/-- Positive nontrivial witness: $\{0, 2\}$ weakly pd-tiles $\mathbb{Z}/4\mathbb{Z}$ via
`AddChar.zmodFourDualWitness`. -/
theorem isWeakPdTiling_zmodFour_pair :
    ({0, 2} : Finset (ZMod 4)).IsWeakPdTiling AddChar.zmodFourDualWitness := by
  have hz : AddChar.zmodFourDualWitness 0 = 1 ∧ AddChar.zmodFourDualWitness 1 = 1 / 2 ∧
      AddChar.zmodFourDualWitness 2 = 0 ∧ AddChar.zmodFourDualWitness 3 = 1 / 2 :=
    ⟨by simp [AddChar.zmodFourDualWitness_apply],
      by simp [AddChar.zmodFourDualWitness_apply, show (1 : ZMod 4) ≠ 0 by decide,
        show (1 : ZMod 4) ≠ 2 by decide],
      by simp [AddChar.zmodFourDualWitness_apply, show (2 : ZMod 4) ≠ 0 by decide],
      by simp [AddChar.zmodFourDualWitness_apply, show (3 : ZMod 4) ≠ 0 by decide,
        show (3 : ZMod 4) ≠ 2 by decide]⟩
  refine ⟨AddChar.isDualDelsarteWitness_zmodFourDualWitness.nonneg,
    AddChar.isDualDelsarteWitness_zmodFourDualWitness.apply_zero, ?_, fun γ ↦ ?_⟩
  · ext x; rw [AddChar.realConv_indicator_left, Pi.one_apply, Finset.sum_pair (by decide)]
    rcases (by decide : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) x with rfl | rfl | rfl | rfl
    · rw [sub_zero, show (0 : ZMod 4) - 2 = 2 by decide, hz.1, hz.2.2.1]; norm_num
    · rw [sub_zero, show (1 : ZMod 4) - 2 = 3 by decide, hz.2.1, hz.2.2.2]; norm_num
    · rw [sub_zero, show (2 : ZMod 4) - 2 = 0 by decide, hz.2.2.1, hz.1]; norm_num
    · rw [sub_zero, show (3 : ZMod 4) - 2 = 1 by decide, hz.2.2.2, hz.2.1]; norm_num
  · exact ⟨AddChar.im_realDft_eq_zero_of_even AddChar.zmodFourDualWitness_even γ, by
      rw [← AddChar.realDftRe_apply]
      exact AddChar.isDualDelsarteWitness_zmodFourDualWitness.realDftRe_nonneg γ⟩

/-- Positive nontrivial witness: $\{0, 2\}$ is a weak pd-tile in $\mathbb{Z}/4\mathbb{Z}$. -/
theorem isWeakPdTile_zmodFour_pair : ({0, 2} : Finset (ZMod 4)).IsWeakPdTile :=
  ⟨AddChar.zmodFourDualWitness, isWeakPdTiling_zmodFour_pair⟩

/-- Negative nontrivial witness: $\{0, 1, 2\}$ does not weakly pd-tile $\mathbb{Z}/4\mathbb{Z}$. -/
theorem not_isWeakPdTile_zmodFour_zeroOneTwo :
    ¬ ({0, 1, 2} : Finset (ZMod 4)).IsWeakPdTile := by
  rintro ⟨h, hh⟩; have hconv := congrFun hh.realConv_eq 3
  rw [AddChar.realConv_indicator_left, Pi.one_apply, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, show (3 : ZMod 4) - 0 = 3 by decide,
    show (3 : ZMod 4) - 1 = 2 by decide, show (3 : ZMod 4) - 2 = 1 by decide,
    apply_eq_zero_of_isWeakPdTiling hh (by decide)
      (Set.mem_sub.mpr ⟨0, by simp, 1, by simp, by decide⟩),
    apply_eq_zero_of_isWeakPdTiling hh (by decide)
      (Set.mem_sub.mpr ⟨2, by simp, 0, by simp, by decide⟩),
    apply_eq_zero_of_isWeakPdTiling hh (by decide)
      (Set.mem_sub.mpr ⟨1, by simp, 0, by simp, by decide⟩)] at hconv; linarith

/-- Negative nontrivial witness: $\{0, 1, 2\}$ does not tile $\mathbb{Z}/4\mathbb{Z}$. -/
theorem not_isAddTile_zmodFour_zeroOneTwo : ¬ ({0, 1, 2} : Finset (ZMod 4)).IsAddTile :=
  fun h ↦ not_isWeakPdTile_zmodFour_zeroOneTwo h.isWeakPdTile

/-- Negative nontrivial witness: $\{0, 1\}$ does not weakly pd-tile $\mathbb{Z}/3\mathbb{Z}$. -/
theorem not_isWeakPdTile_zmodThree_zeroOne : ¬ ({0, 1} : Finset (ZMod 3)).IsWeakPdTile := by
  rintro ⟨h, hh⟩; have hconv := congrFun hh.realConv_eq 2
  rw [AddChar.realConv_indicator_left, Pi.one_apply, Finset.sum_pair (by decide),
    show (2 : ZMod 3) - 0 = 2 by decide, show (2 : ZMod 3) - 1 = 1 by decide,
    apply_eq_zero_of_isWeakPdTiling hh (by decide)
      (Set.mem_sub.mpr ⟨0, by simp, 1, by simp, by decide⟩),
    apply_eq_zero_of_isWeakPdTiling hh (by decide)
      (Set.mem_sub.mpr ⟨1, by simp, 0, by simp, by decide⟩)] at hconv; linarith
end Witnesses
end Finset

namespace AddCommGroup
section Witnesses
/-- Positive witness: $\mathbb{Z}/2\mathbb{Z}$ is pd-flat. -/
theorem isPdFlat_zmodTwo : IsPdFlat (ZMod 2) := by
  intro A ⟨h, hA⟩
  have hle : A.card ≤ 2 := by simpa [ZMod.card] using Finset.card_le_univ A
  have hpos : 0 < A.card := hA.nonempty.card_pos
  interval_cases hcard : A.card
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard; rw [ha]; exact Finset.isAddTile_singleton a
  · rw [Finset.eq_univ_of_card A (by simpa [ZMod.card] using hcard)]; exact Finset.isAddTile_univ

/-- Positive witness: $\mathbb{Z}/3\mathbb{Z}$ is pd-flat. -/
theorem isPdFlat_zmodThree : IsPdFlat (ZMod 3) := by
  intro A ⟨h, hA⟩
  have hle : A.card ≤ 3 := by simpa [ZMod.card] using Finset.card_le_univ A
  have hpos : 0 < A.card := hA.nonempty.card_pos
  interval_cases hcard : A.card
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard; rw [ha]; exact Finset.isAddTile_singleton a
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    exfalso; apply Finset.not_isWeakPdTile_zmodThree_zeroOne
    rcases (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) (b - a) with h0 | h1 | h2
    · exact absurd h0 (sub_ne_zero.mpr hab.symm)
    · have himg : ({a, b} : Finset (ZMod 3)).image (· + (-a)) = {0, 1} := by
        rw [Finset.image_insert, Finset.image_singleton, add_neg_cancel, ← sub_eq_add_neg, h1]
      exact himg ▸ (Finset.isWeakPdTile_image_add_right {a, b} (-a)).mpr ⟨h, hA⟩
    · have himg : ({a, b} : Finset (ZMod 3)).image (· + (-b)) = {0, 1} := by
        rw [Finset.image_insert, Finset.image_singleton, add_neg_cancel, ← sub_eq_add_neg,
          ← neg_sub b a, h2, show -(2 : ZMod 3) = 1 by decide, Finset.pair_comm]
      exact himg ▸ (Finset.isWeakPdTile_image_add_right {a, b} (-b)).mpr ⟨h, hA⟩
  · rw [Finset.eq_univ_of_card A (by simpa [ZMod.card] using hcard)]; exact Finset.isAddTile_univ
end Witnesses
end AddCommGroup
