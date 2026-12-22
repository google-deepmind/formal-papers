module

public import PaperLib.Analysis.BooleanFunction.NoiseOperator
public import Mathlib.InformationTheory.Hamming

/-!
# Convolution, Pointwise Products, and Bit-Flip Kernels on the Boolean Hypercube

Coordinatewise modulo-two addition (XOR), normalized Walsh–Fourier convolution, spectral
product-to-convolution duality, and the Hamming-distance and bit-flip convolution representations
of the Beckner–Ornstein–Uhlenbeck noise operator on $(\iota \to \mathrm{Bool}) \to \mathbb{R}$.

## Main declarations

- `BooleanFunction.boolXor`, `BooleanFunction.boolXorEquiv`, `BooleanFunction.walshChar_boolXor`,
  `BooleanFunction.hammingDist_boolXor_cancel_left`, `BooleanFunction.hammingDist_boolXor_false`:
  coordinatewise Boolean XOR on $\iota \to \mathrm{Bool}$, its self-inverse translation
  equivalence, character multiplicativity $\chi_S(x \oplus y) = \chi_S(x)\,\chi_S(y)$, and
  Hamming-distance translation invariance.
- `BooleanFunction.cubeConv`, `BooleanFunction.fourierCoeff_cubeConv`,
  `BooleanFunction.cubeConv_self_eq_sum_fourierCoeff_sq`, `BooleanFunction.plancherel_cubeConv`:
  normalized hypercube convolution $(f * g)(x) := \mathbb{E}_z[f(z)\,g(x \oplus z)]$, the
  convolution multiplier identity $\widehat{f * g}(S) = \widehat{f}(S)\,\widehat{g}(S)$, and the
  autocorrelation expansion $(f * f)(x) = \sum_S \widehat{f}(S)^2\,\chi_S(x)$.
- `BooleanFunction.fourierCoeff_mul`: spectral convolution formula for pointwise products,
  $\widehat{f \cdot g}(S) = \sum_{T \subseteq \iota} \widehat{f}(T)\,\widehat{g}(S \triangle T)$.
- `BooleanFunction.noiseKernel_eq_pow_hammingDist`, `BooleanFunction.bitFlipKernel`,
  `BooleanFunction.sum_bitFlipKernel`, `BooleanFunction.fourierCoeff_bitFlipKernel`,
  `BooleanFunction.noiseOp_one_sub_two_mul_eq_sum_boolXor`,
  `BooleanFunction.noiseOp_one_sub_two_mul_eq_cubeConv`: Hamming-distance formula for $K_\rho(x,y)$
  and equivalence between $T_{1-2q}$ and convolution with the independent bit-flip kernel $B_q$.

## References

* Gil Kalai, Yosef Rinott, Tomer Shoham, *Random Circuit Sampling: Fourier Expansion and
  Statistics*, arXiv:2404.00935 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators
open CommunicationComplexity (boolSign_false boolSign_true boolSign_not boolSign_mul_self)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Coordinatewise Boolean XOR and Character Multiplicativity -/

section BoolXor

variable {ι : Type*}

private lemma boolSign_bne (a b : Bool) : σ (a != b) = σ a * σ b := by
  cases a <;> cases b <;> simp [boolSign_false, boolSign_true]

/-- Coordinatewise modulo-two addition (XOR) $(x \oplus y)_i := (x_i \ne y_i)$ on
$\iota \to \mathrm{Bool}$. -/
def boolXor (x y : Ω[ι]) : Ω[ι] :=
  fun i ↦ (x i != y i)

/-- Definitional unfolding of `BooleanFunction.boolXor`. -/
lemma boolXor_def (x y : Ω[ι]) : boolXor x y = fun i ↦ (x i != y i) := by rfl

@[simp, grind =]
lemma boolXor_apply (x y : Ω[ι]) (i : ι) : boolXor x y i = (x i != y i) := by rfl

/-- Commutativity of coordinatewise Boolean XOR: $x \oplus y = y \oplus x$. -/
lemma boolXor_comm (x y : Ω[ι]) : boolXor x y = boolXor y x := by
  ext i; simp only [boolXor_apply]; cases x i <;> cases y i <;> rfl

/-- Associativity of coordinatewise Boolean XOR:
$(x \oplus y) \oplus z = x \oplus (y \oplus z)$. -/
lemma boolXor_assoc (x y z : Ω[ι]) : boolXor (boolXor x y) z = boolXor x (boolXor y z) := by
  ext i; simp only [boolXor_apply]; cases x i <;> cases y i <;> cases z i <;> rfl

@[simp, grind =]
lemma boolXor_self (x : Ω[ι]) : boolXor x x = fun _ ↦ false := by
  ext i; simp [boolXor_apply]

@[simp, grind =]
lemma boolXor_false_left (x : Ω[ι]) : boolXor (fun _ ↦ false) x = x := by
  ext i; simp only [boolXor_apply]; cases x i <;> rfl

@[simp, grind =]
lemma boolXor_false_right (x : Ω[ι]) : boolXor x (fun _ ↦ false) = x := by
  ext i; simp only [boolXor_apply]; cases x i <;> rfl

@[simp, grind =]
lemma boolXor_cancel_left (x y : Ω[ι]) : boolXor x (boolXor x y) = y := by
  rw [← boolXor_assoc, boolXor_self, boolXor_false_left]

@[simp, grind =]
lemma boolXor_cancel_right (x y : Ω[ι]) : boolXor (boolXor x y) y = x := by
  rw [boolXor_assoc, boolXor_self, boolXor_false_right]

/-- Translation on $\iota \to \mathrm{Bool}$ by coordinatewise XOR with $x$ as a self-inverse
equivalence. -/
def boolXorEquiv (x : Ω[ι]) : Ω[ι] ≃ Ω[ι] where
  toFun y := boolXor x y
  invFun y := boolXor x y
  left_inv y := boolXor_cancel_left x y
  right_inv y := boolXor_cancel_left x y

/-- Definitional unfolding of `BooleanFunction.boolXorEquiv`. -/
lemma boolXorEquiv_def (x : Ω[ι]) :
    boolXorEquiv x =
      ⟨boolXor x, boolXor x, boolXor_cancel_left x, boolXor_cancel_left x⟩ := by rfl

@[simp, grind =]
lemma boolXorEquiv_apply (x y : Ω[ι]) : boolXorEquiv x y = boolXor x y := by rfl

@[simp, grind =]
lemma boolXorEquiv_symm_apply (x y : Ω[ι]) : (boolXorEquiv x).symm y = boolXor x y := by rfl

/-- Walsh–Fourier characters are group homomorphisms from $(\iota \to \mathrm{Bool}, \oplus)$ to
$(\{\pm 1\}, \cdot)$: $\chi_S(x \oplus y) = \chi_S(x)\,\chi_S(y)$. -/
theorem walshChar_boolXor (S : Finset ι) (x y : Ω[ι]) :
    walshChar S (boolXor x y) = walshChar S x * walshChar S y := by
  simp only [walshChar_def, boolXor_apply, boolSign_bne, Finset.prod_mul_distrib]

end BoolXor

/-! ### Normalized Hypercube Convolution and Pointwise-Product Spectral Duality -/

section Convolution

variable {ι : Type*} [Fintype ι]

/-- Normalized convolution $(f * g)(x) := \mathbb{E}_z[f(z)\,g(x \oplus z)]
= 2^{-|\iota|} \sum_{z \in \{0, 1\}^\iota} f(z)\,g(x \oplus z)$ on the Boolean hypercube. -/
def cubeConv (f g : Ω[ι] → ℝ) (x : Ω[ι]) : ℝ :=
  cubeExpect (fun z ↦ f z * g (boolXor x z))

/-- Definitional unfolding of `BooleanFunction.cubeConv`. -/
lemma cubeConv_def (f g : Ω[ι] → ℝ) (x : Ω[ι]) :
    cubeConv f g x = cubeExpect (fun z ↦ f z * g (boolXor x z)) := by rfl

@[simp, grind =]
lemma cubeConv_zero_left (g : Ω[ι] → ℝ) : cubeConv 0 g = 0 := by
  ext x; simp [cubeConv_def]

@[simp, grind =]
lemma cubeConv_zero_right (f : Ω[ι] → ℝ) : cubeConv f 0 = 0 := by
  ext x; simp [cubeConv_def]

/-- Commutativity of hypercube convolution: $f * g = g * f$. -/
theorem cubeConv_comm (f g : Ω[ι] → ℝ) : cubeConv f g = cubeConv g f := by
  ext x
  rw [cubeConv_def, cubeConv_def, ← cubeExpect_comp_equiv (boolXorEquiv x)]
  refine congrArg cubeExpect (funext fun z ↦ ?_)
  rw [boolXorEquiv_apply, boolXor_cancel_left, mul_comm]

/-- Left additivity of hypercube convolution: $(f_1 + f_2) * g = f_1 * g + f_2 * g$. -/
lemma cubeConv_add_left (f₁ f₂ g : Ω[ι] → ℝ) :
    cubeConv (fun x ↦ f₁ x + f₂ x) g = fun x ↦ cubeConv f₁ g x + cubeConv f₂ g x := by
  ext x; simp_rw [cubeConv_def, add_mul, cubeExpect_add]

/-- Right additivity of hypercube convolution: $f * (g_1 + g_2) = f * g_1 + f * g_2$. -/
lemma cubeConv_add_right (f g₁ g₂ : Ω[ι] → ℝ) :
    cubeConv f (fun x ↦ g₁ x + g₂ x) = fun x ↦ cubeConv f g₁ x + cubeConv f g₂ x := by
  ext x; simp_rw [cubeConv_def, mul_add, cubeExpect_add]

/-- Left scalar homogeneity of hypercube convolution: $(c f) * g = c (f * g)$. -/
lemma cubeConv_smul_left (c : ℝ) (f g : Ω[ι] → ℝ) :
    cubeConv (fun x ↦ c * f x) g = fun x ↦ c * cubeConv f g x := by
  ext x; simp_rw [cubeConv_def, mul_assoc, cubeExpect_smul]

/-- Right scalar homogeneity of hypercube convolution: $f * (c g) = c (f * g)$. -/
lemma cubeConv_smul_right (c : ℝ) (f g : Ω[ι] → ℝ) :
    cubeConv f (fun x ↦ c * g x) = fun x ↦ c * cubeConv f g x := by
  ext x; simp_rw [cubeConv_def, mul_left_comm _ c _, cubeExpect_smul]

/-- Nonnegativity of hypercube convolution of nonnegative functions. -/
lemma cubeConv_nonneg {f g : Ω[ι] → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : Ω[ι]) :
    0 ≤ cubeConv f g x :=
  cubeExpect_nonneg fun z ↦ mul_nonneg (hf z) (hg (boolXor x z))

/-- Uniform expectation of a convolution factors as the product of expectations:
$\mathbb{E}[f * g] = \mathbb{E}[f]\,\mathbb{E}[g]$. -/
theorem cubeExpect_cubeConv (f g : Ω[ι] → ℝ) :
    cubeExpect (cubeConv f g) = cubeExpect f * cubeExpect g := by
  rw [show cubeConv f g = fun x ↦ cubeExpect (fun z ↦ f z * g (boolXor x z)) from
    funext (cubeConv_def f g)]
  simp_rw [cubeExpect_def]
  have hswap :
      (∑ x : Ω[ι], (∑ z : Ω[ι], f z * g (boolXor x z)) / (2 : ℝ) ^ Fintype.card ι) =
        ∑ z : Ω[ι], f z * ((∑ x : Ω[ι], g (boolXor x z)) / (2 : ℝ) ^ Fintype.card ι) := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hswap]
  have htrans : ∀ z : Ω[ι], (∑ x : Ω[ι], g (boolXor x z)) = ∑ y : Ω[ι], g y := fun z ↦ by
    simp_rw [boolXor_comm _ z]
    exact (boolXorEquiv z).sum_comp g
  simp_rw [htrans, ← Finset.sum_mul]
  ring

/-- **Walsh–Fourier convolution theorem**: $\widehat{f * g}(S) = \widehat{f}(S)\,\widehat{g}(S)$. -/
@[simp, grind =]
theorem fourierCoeff_cubeConv (f g : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (cubeConv f g) S = fourierCoeff f S * fourierCoeff g S := by
  rw [fourierCoeff_def, cubeInner_def]
  have hinner : ∀ x : Ω[ι], cubeConv f g x * walshChar S x =
      cubeExpect (fun z ↦ (f z * walshChar S z) *
        (g (boolXor x z) * walshChar S (boolXor x z))) := fun x ↦ by
    rw [cubeConv_def, mul_comm _ (walshChar S x), ← cubeExpect_smul]
    refine congrArg cubeExpect (funext fun z ↦ ?_)
    have hchi : walshChar S x = walshChar S (boolXor x z) * walshChar S z := by
      conv_lhs => rw [← boolXor_cancel_right x z]
      exact walshChar_boolXor S (boolXor x z) z
    rw [hchi]
    ring
  simp_rw [hinner, cubeExpect_def]
  have hswap :
      (∑ x : Ω[ι], (∑ z : Ω[ι], (f z * walshChar S z) *
          (g (boolXor x z) * walshChar S (boolXor x z))) / (2 : ℝ) ^ Fintype.card ι) =
        ∑ z : Ω[ι], (f z * walshChar S z) *
          ((∑ x : Ω[ι], g (boolXor x z) * walshChar S (boolXor x z)) /
            (2 : ℝ) ^ Fintype.card ι) := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hswap]
  have htrans : ∀ z : Ω[ι],
      (∑ x : Ω[ι], g (boolXor x z) * walshChar S (boolXor x z)) =
        ∑ y : Ω[ι], g y * walshChar S y := fun z ↦ by
    simp_rw [boolXor_comm _ z]
    exact (boolXorEquiv z).sum_comp (fun y ↦ g y * walshChar S y)
  simp_rw [htrans, ← Finset.sum_mul]
  rw [fourierCoeff_def, fourierCoeff_def, cubeInner_def, cubeInner_def,
    cubeExpect_def, cubeExpect_def]
  ring

/-- Associativity of hypercube convolution: $(f * g) * h = f * (g * h)$. -/
theorem cubeConv_assoc (f g h : Ω[ι] → ℝ) :
    cubeConv (cubeConv f g) h = cubeConv f (cubeConv g h) := by
  apply walshLinearEquiv.injective
  ext S
  simp [fourierCoeff_cubeConv, mul_assoc]

/-- Autocorrelation Fourier expansion:
$(f * f)(x) = \sum_{S \subseteq \iota} \widehat{f}(S)^2\,\chi_S(x)$. -/
theorem cubeConv_self_eq_sum_fourierCoeff_sq (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    cubeConv f f x = ∑ S : Finset ι, fourierCoeff f S ^ 2 * walshChar S x := by
  conv_lhs => rw [fourier_inversion (cubeConv f f) x]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_cubeConv, sq]

/-- Inner product of convolutions via Walsh–Fourier multipliers:
$\langle f_1 * g_1, f_2 * g_2 \rangle = \sum_S \widehat{f_1}(S)\,\widehat{g_1}(S)\,
\widehat{f_2}(S)\,\widehat{g_2}(S)$. -/
theorem plancherel_cubeConv (f₁ g₁ f₂ g₂ : Ω[ι] → ℝ) :
    cubeInner (cubeConv f₁ g₁) (cubeConv f₂ g₂) =
      ∑ S : Finset ι,
        (fourierCoeff f₁ S * fourierCoeff g₁ S) * (fourierCoeff f₂ S * fourierCoeff g₂ S) := by
  rw [plancherel]
  simp only [fourierCoeff_cubeConv]

/-- **Spectral convolution formula for pointwise products**: for $h(x) = f(x)\,g(x)$,
$\widehat{h}(S) = \sum_{T \subseteq \iota} \widehat{f}(T)\,\widehat{g}(S \triangle T)$. -/
theorem fourierCoeff_mul [DecidableEq ι] (f g : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (fun x ↦ f x * g x) S =
      ∑ T : Finset ι, fourierCoeff f T * fourierCoeff g (symmDiff S T) := by
  have hexp : (fun x : Ω[ι] ↦ f x * g x) =
      fun x ↦ ∑ T : Finset ι, fourierCoeff f T * (g x * walshChar T x) := by
    ext x
    rw [fourier_inversion f x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun T _ ↦ by ring
  rw [hexp, fourierCoeff_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [fourierCoeff_smul, fourierCoeff_def, cubeInner_def, fourierCoeff_def, cubeInner_def]
  congr 2
  ext x
  rw [mul_assoc, mul_comm (walshChar T x) (walshChar S x), ← walshChar_symmDiff S T x]

end Convolution

/-! ### Hamming-Distance Noise Kernel and Symmetric Bit-Flip Convolution -/

section BitFlipNoise

variable {ι : Type*} [Fintype ι]

/-- Translation invariance of Hamming distance under coordinatewise XOR on the left:
$d_{\mathrm{H}}(x \oplus y, x \oplus z) = d_{\mathrm{H}}(y, z)$. -/
theorem hammingDist_boolXor_cancel_left (x y z : Ω[ι]) :
    hammingDist (boolXor x y) (boolXor x z) = hammingDist y z := by
  have hbij : ∀ i : ι, boolXor x y i ≠ boolXor x z i ↔ y i ≠ z i := fun i ↦ by
    simp only [boolXor_apply]
    cases x i <;> cases y i <;> cases z i <;> simp
  simp only [hammingDist, hbij]

/-- Hamming distance between $x$ and $x \oplus y$ equals the Hamming weight
$d_{\mathrm{H}}(y, 0)$ of $y$. -/
theorem hammingDist_boolXor_false (x y : Ω[ι]) :
    hammingDist x (boolXor x y) = hammingDist y (fun _ ↦ false) := by
  have h := hammingDist_boolXor_cancel_left x (fun _ ↦ false) y
  simpa only [boolXor_false_right] using h.trans (hammingDist_comm _ _)

/-- **Hamming-distance representation of `BooleanFunction.noiseKernel`**:
$K_\rho(x, y) = \bigl(\frac{1 + \rho}{2}\bigr)^{|\iota| - d_{\mathrm{H}}(x, y)}
\bigl(\frac{1 - \rho}{2}\bigr)^{d_{\mathrm{H}}(x, y)}$. -/
theorem noiseKernel_eq_pow_hammingDist (ρ : ℝ) (x y : Ω[ι]) :
    noiseKernel ρ x y =
      ((1 + ρ) / 2) ^ (Fintype.card ι - hammingDist x y) *
        ((1 - ρ) / 2) ^ hammingDist x y := by
  classical
  let D : Finset ι := Finset.univ.filter fun i ↦ x i ≠ y i
  have hcardD : D.card = hammingDist x y := rfl
  have hcardDc : (Finset.univ \ D).card = Fintype.card ι - hammingDist x y := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, hcardD]
  rw [noiseKernel_def, ← Finset.prod_sdiff (Finset.subset_univ D)]
  have hsame : ∀ i ∈ Finset.univ \ D, (1 + ρ * σ (x i) * σ (y i)) / 2 = (1 + ρ) / 2 := by
    intro i hi
    have hxy : x i = y i := by
      simpa [D] using (Finset.mem_sdiff.mp hi).2
    rw [hxy, mul_assoc, boolSign_mul_self, mul_one]
  have hdiff : ∀ i ∈ D, (1 + ρ * σ (x i) * σ (y i)) / 2 = (1 - ρ) / 2 := by
    intro i hi
    have hxy : x i ≠ y i := (Finset.mem_filter.mp hi).2
    cases hx : x i <;> cases hy : y i
    · exact absurd (hx.trans hy.symm) hxy
    · simp [boolSign_false, boolSign_true, sub_eq_add_neg]
    · simp [boolSign_false, boolSign_true, sub_eq_add_neg]
    · exact absurd (hx.trans hy.symm) hxy
  rw [Finset.prod_congr rfl hsame, Finset.prod_congr rfl hdiff,
    Finset.prod_const, Finset.prod_const, hcardDc, hcardD, mul_comm]

/-- Symmetric independent bit-flip probability mass function
$B_q(y) := (1 - q)^{|\iota| - |y|}\,q^{|y|}$ on $\iota \to \mathrm{Bool}$, where
$|y| = d_{\mathrm{H}}(y, 0)$ is the number of `true` coordinates of $y$. -/
def bitFlipKernel (q : ℝ) (y : Ω[ι]) : ℝ :=
  (1 - q) ^ (Fintype.card ι - hammingDist y (fun _ ↦ false)) *
    q ^ hammingDist y (fun _ ↦ false)

/-- Definitional unfolding of `BooleanFunction.bitFlipKernel`. -/
lemma bitFlipKernel_def (q : ℝ) (y : Ω[ι]) :
    bitFlipKernel q y =
      (1 - q) ^ (Fintype.card ι - hammingDist y (fun _ ↦ false)) *
        q ^ hammingDist y (fun _ ↦ false) := by rfl

/-- Connection between `BooleanFunction.bitFlipKernel` and `BooleanFunction.noiseKernel` at
correlation $\rho = 1 - 2q$: $K_{1 - 2q}(x, x \oplus y) = B_q(y)$. -/
theorem noiseKernel_one_sub_two_mul_boolXor (q : ℝ) (x y : Ω[ι]) :
    noiseKernel (1 - 2 * q) x (boolXor x y) = bitFlipKernel q y := by
  rw [noiseKernel_eq_pow_hammingDist, hammingDist_boolXor_false, bitFlipKernel_def]
  congr 2 <;> ring

/-- Expression of `bitFlipKernel q y` as `noiseKernel (1 - 2 * q)` anchored at the all-zero
bitstring. -/
lemma bitFlipKernel_eq_noiseKernel_false (q : ℝ) (y : Ω[ι]) :
    bitFlipKernel q y = noiseKernel (1 - 2 * q) (fun _ ↦ false) y := by
  simpa using (noiseKernel_one_sub_two_mul_boolXor q (fun _ ↦ false) y).symm

/-- Nonnegativity of the bit-flip probability mass function for $q \in [0, 1]$. -/
theorem bitFlipKernel_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (y : Ω[ι]) :
    0 ≤ bitFlipKernel q y :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr hq1) _) (pow_nonneg hq0 _)

/-- Normalization $\sum_{y \in \{0, 1\}^\iota} B_q(y) = 1$ for every $q \in \mathbb{R}$. -/
@[simp, grind =]
theorem sum_bitFlipKernel (q : ℝ) : (∑ y : Ω[ι], bitFlipKernel q y) = 1 := by
  simp_rw [bitFlipKernel_eq_noiseKernel_false]
  exact sum_noiseKernel_right (1 - 2 * q) (fun _ ↦ false)

/-- **Symmetric bit-flip channel representation of $T_{1 - 2q}$**:
$T_{1 - 2q} f(x) = \sum_{y \in \{0, 1\}^\iota} f(x \oplus y)\,B_q(y)$. -/
theorem noiseOp_one_sub_two_mul_eq_sum_boolXor (q : ℝ) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    noiseOp (1 - 2 * q) f x = ∑ y : Ω[ι], f (boolXor x y) * bitFlipKernel q y := by
  rw [noiseOp_eq_sum_noiseKernel, ← (boolXorEquiv x).sum_comp]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [boolXorEquiv_apply, noiseKernel_one_sub_two_mul_boolXor, mul_comm]

/-- Representation of $T_{1 - 2q} f$ as normalized hypercube convolution with the scaled
bit-flip density $2^{|\iota|} B_q$. -/
theorem noiseOp_one_sub_two_mul_eq_cubeConv (q : ℝ) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    noiseOp (1 - 2 * q) f x =
      cubeConv f (fun y ↦ (2 : ℝ) ^ Fintype.card ι * bitFlipKernel q y) x := by
  rw [cubeConv_comm, cubeConv_def, cubeExpect_def, noiseOp_one_sub_two_mul_eq_sum_boolXor]
  have hN : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  simp_rw [mul_assoc, ← Finset.mul_sum, mul_div_cancel_left₀ _ hN, mul_comm (bitFlipKernel q _)]

/-- Walsh–Fourier coefficients of `BooleanFunction.bitFlipKernel`:
$\widehat{B_q}(S) = 2^{-|\iota|} (1 - 2q)^{|S|}$. -/
theorem fourierCoeff_bitFlipKernel (q : ℝ) (S : Finset ι) :
    fourierCoeff (bitFlipKernel q) S =
      (1 - 2 * q) ^ S.card / (2 : ℝ) ^ Fintype.card ι := by
  have hval := noiseOp_one_sub_two_mul_eq_sum_boolXor q (walshChar S) (fun _ ↦ false)
  rw [noiseOp_walshChar] at hval
  simp only [boolXor_false_left] at hval
  have hexp : walshChar S (fun _ : ι ↦ false) = 1 := by
    simp [walshChar_def, boolSign_false]
  rw [hexp, mul_one] at hval
  rw [fourierCoeff_def, cubeInner_def, cubeExpect_def]
  simp_rw [mul_comm (bitFlipKernel q _) (walshChar S _)]
  rw [← hval]

end BitFlipNoise

end BooleanFunction
