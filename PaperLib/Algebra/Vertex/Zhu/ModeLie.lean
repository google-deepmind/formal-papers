module

public import PaperLib.Algebra.Vertex.Borcherds.LieQuotient
public import PaperLib.Algebra.Vertex.TensorProduct
public import PaperLib.Algebra.Vertex.Zhu.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Mode Lie Algebra of a Formal Vertex Algebra and Graded Triangular Decomposition

Constructs the canonical mode Lie algebra $\hat{\mathfrak{g}}(V) = (V \otimes_R R[t, t^{-1}]) /
\mathrm{im}(T \otimes \mathrm{id} + \mathrm{id} \otimes \mathrm{d}/\mathrm{d}t)$ of a formal
vertex algebra `A : FormalVertexAxioms R V` over a $\mathbb{Q}$-algebra `R`, directly as the
Borcherds `LieQuotient` of the tensor product formal vertex algebra
`tensorProduct A (LaurentPolynomial.derivative' R).formalVertexAxioms`:

1. **Mode Lie algebra and Borcherds bracket**: `ModeLieAlgebra A` with its inherited `LieRing`
   and `LieAlgebra R` instances, the mode generator map `modeLie A : ℤ → V →ₗ[R] ModeLieAlgebra A`
   sending $n \mapsto (a \mapsto a_{[n]} = [a \otimes t^n])$, derivative relation
   $(T a)_{[n]} = -n a_{[n - 1]}$, vacuum centrality $[|0\rangle_{[n]}, x] = 0$, and the full
   Borcherds mode commutator formula
   $[a_{[m]}, b_{[n]}] = \sum_{j \ge 0} \binom{m}{j} (a_{(j)} b)_{[m + n - j]}$.
2. **Module representation homomorphism**: For every formal vertex module
   `W : FormalVertexModule A M`, constructs the Lie algebra homomorphism
   `modeLieHom W : ModeLieAlgebra A →ₗ⁅R⁆ Module.End R M` sending $a_{[n]} \mapsto a^M_{(n)}$.
3. **$\mathbb{Z}$-grading, triangular decomposition, and Zhu algebra homomorphism**: For a
   grading-restricted vertex algebra `hgr : A.IsGradingRestricted L0 weight` over a
   characteristic-zero field `K`, constructs the degree operator $D_0$ with
   $D_0(a_{[n]}) = (k - n - 1) a_{[n]}$ for $a \in V_{(k)}$, proves the internal direct-sum
   grading `modeLieWeight hgr : ℤ → Submodule K (ModeLieAlgebra A)` with graded bracket,
   defines the complementary Lie subalgebras `modeLiePos hgr`, `modeLieZero hgr`,
   `modeLieNeg hgr`, and `modeLieNonpos hgr`, and constructs the canonical Lie homomorphism
   `modeLieNonposToZhuHom hgr : modeLieNonpos hgr →ₗ⁅K⁆ ZhuAlgebra hgr`.
4. **Nontriviality**: Verifies that `ModeLieAlgebra` is nontrivial on $(\mathbb{C}, 0)$ via
   `modeLieToZhuLinear`.

## Main declarations

- `VertexAlgebra.modeLoopAxioms`,
  `VertexAlgebra.ModeLieAlgebra`,
  `VertexAlgebra.modeLie`,
  `VertexAlgebra.modeLie_translation`,
  `VertexAlgebra.modeLie_vacuum_of_ne`,
  `VertexAlgebra.lie_modeLie`,
  `VertexAlgebra.lie_modeLie_vacuum`.
- `VertexAlgebra.modeLieHom`,
  `VertexAlgebra.modeLieHom_modeLie`.
- `VertexAlgebra.modeLieDegreeOp`,
  `VertexAlgebra.modeLieDegreeOp_modeLie`,
  `VertexAlgebra.modeLieWeight`,
  `VertexAlgebra.modeLie_mem_modeLieWeight`,
  `VertexAlgebra.isInternal_modeLieWeight`,
  `VertexAlgebra.lie_mem_modeLieWeight`,
  `VertexAlgebra.modeLiePos`,
  `VertexAlgebra.modeLieZero`,
  `VertexAlgebra.modeLieNeg`,
  `VertexAlgebra.modeLieNonpos`,
  `VertexAlgebra.isCompl_modeLiePos_modeLieNonpos`,
  `VertexAlgebra.modeLieNonposToZhuHom`,
  `VertexAlgebra.modeLieNonposToZhuHom_modeLie_of_eq`,
  `VertexAlgebra.modeLieNonposToZhuHom_modeLie_of_lt`.

## References

* Masahiko Miyamoto, *Rationality of holomorphic vertex operator algebras*, arXiv:2303.12268
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset LaurentPolynomial TauCeti VertexOperator
open scoped DirectSum LaurentPolynomial TensorProduct VertexOperator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace VertexAlgebra
open PaperLib.Algebra.Vertex

/-! ### 1. Loop formal vertex algebra and mode Lie algebra -/

section ModeLieAlgebra

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]

/-- The loop formal vertex algebra $V \otimes_R R[t, t^{-1}]$ obtained as the tensor product of
`A` with the differential commutative vertex algebra `(R[t, t⁻¹], d/dt)`. -/
def modeLoopAxioms (A : FormalVertexAxioms R V) :
    FormalVertexAxioms R (V ⊗[R] R[T;T⁻¹]) :=
  tensorProduct A (LaurentPolynomial.derivative' R).formalVertexAxioms

/-- Definitional unfolding of `VertexAlgebra.modeLoopAxioms`. -/
lemma modeLoopAxioms_def (A : FormalVertexAxioms R V) :
    modeLoopAxioms A = tensorProduct A (LaurentPolynomial.derivative' R).formalVertexAxioms := by
  rfl

/-- The canonical **mode Lie algebra** $\hat{\mathfrak{g}}(V) = (V \otimes_R R[t, t^{-1}]) /
\mathrm{im}(T \otimes \mathrm{id} + \mathrm{id} \otimes \mathrm{d}/\mathrm{d}t)$, realized as the
Borcherds `LieQuotient` of `modeLoopAxioms A`. -/
abbrev ModeLieAlgebra (A : FormalVertexAxioms R V) : Type _ :=
  (modeLoopAxioms A).LieQuotient

omit [Algebra ℚ R] in
/-- Evaluation of the $j$-th derivative of $T^m \in R[T, T^{-1}]$:
$(\mathrm{d}/\mathrm{d}T)^j (T^m) = j! \binom{m}{j} T^{m - j}$. -/
private lemma derivative_pow_T (m : ℤ) (j : ℕ) :
    (((LaurentPolynomial.derivative' R : Module.End R R[T;T⁻¹]) ^ j) (T m)) =
      (j.factorial : ℤ) • Ring.choose m j • (T (m - j) : R[T;T⁻¹]) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_zsmul, map_zsmul, Derivation.coeFn_coe,
      LaurentPolynomial.derivative'_apply, LaurentPolynomial.derivative_T]
    have hmul : ((m - j : ℤ) : R[T;T⁻¹]) * T (m - j - 1) = (m - j) • (T (m - j - 1) : R[T;T⁻¹]) :=
      by rw [zsmul_eq_mul]
    rw [hmul, smul_smul, smul_smul, smul_smul,
      show m - (j : ℤ) - 1 = m - ↑(j + 1) by omega]
    congr 1
    have hch := Ring.choose_smul_choose m (Nat.le_succ j)
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel_left, Ring.choose_one_right,
      Nat.choose_succ_self_right, nsmul_eq_mul] at hch
    rw [Nat.factorial_succ]; push_cast at hch ⊢
    linear_combination (j.factorial : ℤ) * hch.symm

/-- Divided-power derivative on Laurent monomials:
$(j!)^{-1} (\mathrm{d}/\mathrm{d}T)^j (T^m) = \binom{m}{j} T^{m - j}$. -/
private lemma inv_factorial_derivative_pow_T (m : ℤ) (j : ℕ) :
    (j.factorial : ℚ)⁻¹ • (((LaurentPolynomial.derivative' R : Module.End R R[T;T⁻¹]) ^ j) (T m)) =
      Ring.choose m j • (T (m - j) : R[T;T⁻¹]) := by
  rw [derivative_pow_T, ← Int.cast_smul_eq_zsmul ℚ (j.factorial : ℤ), smul_smul, Int.cast_natCast,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr j.factorial_ne_zero), one_smul]

/-- The $n$-th mode generator map $a \mapsto a_{[n]} = [a \otimes T^n]$ into
`ModeLieAlgebra A`. -/
def modeLie (A : FormalVertexAxioms R V) (n : ℤ) : V →ₗ[R] ModeLieAlgebra A where
  toFun a := (modeLoopAxioms A).lieQuotientMk (a ⊗ₜ[R] T n)
  map_add' a b := by rw [TensorProduct.add_tmul, map_add]
  map_smul' r a := by rw [← TensorProduct.smul_tmul', map_smul, RingHom.id_apply]

/-- Definitional unfolding of `VertexAlgebra.modeLie`. -/
lemma modeLie_def (A : FormalVertexAxioms R V) (n : ℤ) (a : V) :
    modeLie A n a = (modeLoopAxioms A).lieQuotientMk (a ⊗ₜ[R] T n) := by rfl

/-- Coset identity relating `(modeLoopAxioms A).lieQuotientMk (a ⊗ₜ[R] T n)` to `modeLie A n a`. -/
@[simp, grind =]
theorem lieQuotientMk_tmul_T (A : FormalVertexAxioms R V) (a : V) (n : ℤ) :
    (modeLoopAxioms A).lieQuotientMk (a ⊗ₜ[R] T n) = modeLie A n a := by rfl

/-- Induction principle on `ModeLieAlgebra A` from the spanning generators `modeLie A n a`. -/
theorem modeLieAlgebra_induction {A : FormalVertexAxioms R V}
    {P : ModeLieAlgebra A → Prop} (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ (a : V) (n : ℤ), P (modeLie A n a)) (x : ModeLieAlgebra A) : P x := by
  obtain ⟨u, rfl⟩ := (modeLoopAxioms A).lieQuotientMk_surjective x
  refine TensorProduct.inductionOn u (fun a p ↦ ?_)
    (fun u₁ u₂ h₁ h₂ ↦ by rw [map_add]; exact hadd _ _ h₁ h₂)
  induction p using LaurentPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [TensorProduct.tmul_add, map_add]; exact hadd _ _ h₁ h₂
  | C_mul_T n r =>
    have hsmul : C r * T n = r • (T n : R[T;T⁻¹]) := by rw [Algebra.smul_def]; rfl
    rw [hsmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', lieQuotientMk_tmul_T]
    exact hgen (r • a) n

/-- Translation relation in the mode Lie algebra: $(T a)_{[n]} = -n a_{[n - 1]}$. -/
@[simp, grind =]
theorem modeLie_translation (A : FormalVertexAxioms R V) (a : V) (n : ℤ) :
    modeLie A n (A.translation a) = (-n) • modeLie A (n - 1) a := by
  have htr := (modeLoopAxioms A).lieQuotientMk_translation (a ⊗ₜ[R] T n)
  rw [modeLoopAxioms_def, tensorProduct_translation_tmul, Derivation.formalVertexAxioms_translation,
    Derivation.coeFn_coe, LaurentPolynomial.derivative'_apply, LaurentPolynomial.derivative_T,
    show ((n : R[T;T⁻¹]) * T (n - 1)) = n • (T (n - 1) : R[T;T⁻¹]) by rw [zsmul_eq_mul],
    map_add, ← Int.cast_smul_eq_zsmul R n, TensorProduct.tmul_smul, map_smul,
    Int.cast_smul_eq_zsmul R n] at htr
  change modeLie A n (A.translation a) + n • modeLie A (n - 1) a = 0 at htr
  rw [eq_neg_of_add_eq_zero_left htr, neg_smul]

/-- Vacuum modes vanish in `ModeLieAlgebra A` for all $n \ne -1$: $|0\rangle_{[n]} = 0$. -/
@[simp, grind =]
theorem modeLie_vacuum_of_ne (A : FormalVertexAxioms R V) {n : ℤ} (hn : n ≠ -1) :
    modeLie A n A.vacuum = 0 := by
  have htr := modeLie_translation A A.vacuum (n + 1)
  rw [A.translation_vacuum, map_zero, add_sub_cancel_right] at htr
  have hzero : (-(n + 1) : ℤ) • modeLie A n A.vacuum = 0 := htr.symm
  rw [← Int.cast_smul_eq_zsmul R (-(n + 1) : ℤ)] at hzero
  have hinv := congrArg (fun z ↦ algebraMap ℚ R (((-(n + 1) : ℤ) : ℚ)⁻¹) • z) hzero
  rw [smul_zero, smul_smul, ← map_intCast (algebraMap ℚ R), ← map_mul,
    inv_mul_cancel₀ (Int.cast_ne_zero.mpr (by omega)), map_one, one_smul] at hinv
  exact hinv

/-- **Borcherds mode Lie bracket**: for all $a, b \in V$ and $m, n \in \mathbb{Z}$,
$[a_{[m]}, b_{[n]}] = \sum_{j \ge 0} \binom{m}{j} (a_{(j)} b)_{[m + n - j]}$. -/
theorem lie_modeLie (A : FormalVertexAxioms R V) (a b : V) (m n : ℤ) :
    ⁅modeLie A m a, modeLie A n b⁆ =
      ∑ᶠ j : ℕ, Ring.choose m j • modeLie A (m + n - j) (((A.field a)[[j]]) b) := by
  rw [modeLie_def, modeLie_def, (modeLoopAxioms A).lie_lieQuotientMk]
  have h0 : (((modeLoopAxioms A).field (a ⊗ₜ[R] T m))[[0]]) (b ⊗ₜ[R] T n) =
      ∑ᶠ p : ℤ, (((A.field a)[[p]]) b) ⊗ₜ[R]
        ((((LaurentPolynomial.derivative' R).formalVertexAxioms.field (T m))[[0 - 1 - p]])
          (T n)) := by
    rw [modeLoopAxioms_def, ncoeff_tensorProduct_field_tmul]
  rw [h0]
  obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
  have hsum : (∑ᶠ p : ℤ, (((A.field a)[[p]]) b) ⊗ₜ[R]
        ((((LaurentPolynomial.derivative' R).formalVertexAxioms.field (T m))[[0 - 1 - p]])
          (T n))) =
      ∑ j ∈ range N, Ring.choose m j • ((((A.field a)[[j]]) b) ⊗ₜ[R] (T (m + n - j) : R[T;T⁻¹])) :=
    by
    rw [finsum_eq_sum_of_support_subset _ (s := (range N).image (fun j : ℕ ↦ (j : ℤ))) (fun p hp ↦
      by
        rw [Finset.mem_coe, Finset.mem_image]; by_contra! h; apply hp; dsimp only
        rcases lt_or_ge p 0 with hp0 | hp0
        · rw [Derivation.ncoeff_formalVertexAxioms_field_of_nonneg _ (T m) (by omega),
            LinearMap.zero_apply, TensorProduct.tmul_zero]
        · lift p to ℕ using hp0
          have hpN : N ≤ p := by
            by_contra! hlt; exact h p (Finset.mem_range.mpr hlt) rfl
          rw [hN p (by omega), TensorProduct.zero_tmul]),
      Finset.sum_image (f := fun p : ℤ ↦ (((A.field a)[[p]]) b) ⊗ₜ[R]
        ((((LaurentPolynomial.derivative' R).formalVertexAxioms.field (T m))[[0 - 1 - p]]) (T n)))
        (g := fun j : ℕ ↦ (j : ℤ)) (fun _ _ _ _ h ↦ Nat.cast_injective h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (0 : ℤ) - 1 - (j : ℤ) = -(j : ℤ) - 1 by omega,
      Derivation.ncoeff_formalVertexAxioms_field_neg (LaurentPolynomial.derivative' R) (T m) j,
      LinearMap.mulLeft_apply, inv_factorial_derivative_pow_T m j, smul_mul_assoc,
      ← T_add, ← Int.cast_smul_eq_zsmul R (Ring.choose m j), TensorProduct.tmul_smul,
      Int.cast_smul_eq_zsmul R (Ring.choose m j), show m - (j : ℤ) + n = m + n - j by omega]
  rw [hsum, map_sum,
    finsum_eq_sum_of_support_subset _ (s := range N) (fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge; apply hj; dsimp only
      rw [hN j (by omega), map_zero, smul_zero])]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul]; rfl

/-- The vacuum mode $|0\rangle_{[n]}$ is central in `ModeLieAlgebra A`. -/
@[simp, grind =]
theorem lie_modeLie_vacuum (A : FormalVertexAxioms R V) (n : ℤ) (x : ModeLieAlgebra A) :
    ⁅modeLie A n A.vacuum, x⁆ = 0 := by
  refine modeLieAlgebra_induction (P := fun z ↦ ⁅modeLie A n A.vacuum, z⁆ = 0)
    (fun y z hy hz ↦ by rw [lie_add, hy, hz, add_zero]) (fun b m ↦ ?_) x
  rw [lie_modeLie A]
  exact finsum_eq_zero_of_forall_eq_zero fun j ↦ by
    rw [A.ncoeff_field_vacuum_of_ne (by omega : (j : ℤ) ≠ -1), LinearMap.zero_apply, map_zero,
      smul_zero]

/-- Centrality of $|0\rangle_{[n]}$ on the right in `ModeLieAlgebra A`. -/
@[simp, grind =]
theorem lie_vacuum_modeLie (A : FormalVertexAxioms R V) (n : ℤ) (x : ModeLieAlgebra A) :
    ⁅x, modeLie A n A.vacuum⁆ = 0 := by
  rw [← lie_skew, lie_modeLie_vacuum A, neg_zero]

end ModeLieAlgebra

/-! ### 2. Canonical module representation of the mode Lie algebra -/

section ModeLieRepresentation

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V} [AddCommGroup M] [Module R M]

private def modeLieBilin (W : FormalVertexModule A M) :
    V →ₗ[R] R[T;T⁻¹] →ₗ[R] Module.End R M where
  toFun a :=
    (Finsupp.lsum R fun n : ℤ ↦
      LinearMap.toSpanSingleton R (Module.End R M) ((W.field a)[[n]])).comp
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
  map_add' a b := LinearMap.ext fun p ↦ by
    induction p using LaurentPolynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
    | C_mul_T n r =>
      have hc : (C r * T n : R[T;T⁻¹]).coeff = Finsupp.single n r := by
        rw [← single_eq_C_mul_T]; exact AddMonoidAlgebra.coeff_single n r
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        AddMonoidAlgebra.coeffLinearEquiv_apply, hc, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, LinearMap.add_apply, map_add, Pi.add_apply, smul_add]
  map_smul' r a := LinearMap.ext fun p ↦ by
    induction p using LaurentPolynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      simp only [RingHom.id_apply, LinearMap.smul_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | C_mul_T n c =>
      have hc : (C c * T n : R[T;T⁻¹]).coeff = Finsupp.single n c := by
        rw [← single_eq_C_mul_T]; exact AddMonoidAlgebra.coeff_single n c
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        AddMonoidAlgebra.coeffLinearEquiv_apply, hc, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, RingHom.id_apply, LinearMap.smul_apply, map_smul,
        Pi.smul_apply]
      exact smul_comm c r _

omit [Algebra ℚ R] in
private lemma modeLieBilin_apply_T (W : FormalVertexModule A M) (a : V) (n : ℤ) :
    modeLieBilin W a (T n) = (W.field a)[[n]] := by
  have hT : (T n : R[T;T⁻¹]) = AddMonoidAlgebra.single n 1 := by
    rw [single_eq_C_mul_T, map_one, one_mul]
  have hc : (T n : R[T;T⁻¹]).coeff = Finsupp.single n 1 := by
    rw [hT]; exact AddMonoidAlgebra.coeff_single n 1
  simp only [modeLieBilin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, AddMonoidAlgebra.coeffLinearEquiv_apply, hc, Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply, one_smul]

private def modeLieLinear (W : FormalVertexModule A M) :
    ModeLieAlgebra A →ₗ[R] Module.End R M :=
  ((LinearMap.range (modeLoopAxioms A).translation).liftQ (TensorProduct.lift (modeLieBilin W)) <|
    by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    refine TensorProduct.inductionOn u (fun a p ↦ ?_)
      (fun u₁ u₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂, add_zero])
    induction p using LaurentPolynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂, add_zero]
    | C_mul_T n r =>
      have hsmul : C r * T n = r • (T n : R[T;T⁻¹]) := by rw [Algebra.smul_def]; rfl
      rw [hsmul, TensorProduct.tmul_smul, map_smul, map_smul]
      suffices h0 : TensorProduct.lift (modeLieBilin W)
          ((modeLoopAxioms A).translation (a ⊗ₜ[R] T n)) = 0 by rw [h0, smul_zero]
      rw [modeLoopAxioms_def, tensorProduct_translation_tmul,
        Derivation.formalVertexAxioms_translation, Derivation.coeFn_coe,
        LaurentPolynomial.derivative'_apply, LaurentPolynomial.derivative_T,
        show ((n : R[T;T⁻¹]) * T (n - 1)) = n • (T (n - 1) : R[T;T⁻¹]) by rw [zsmul_eq_mul],
        ← Int.cast_smul_eq_zsmul R n, TensorProduct.tmul_smul, map_add, map_smul,
        TensorProduct.lift.tmul, TensorProduct.lift.tmul, modeLieBilin_apply_T,
        modeLieBilin_apply_T, W.ncoeff_field_translation, Int.cast_smul_eq_zsmul R n,
        neg_smul, neg_add_cancel]) ∘ₗ
    (modeLoopAxioms A).lieQuotientEquiv.toLinearMap

private lemma modeLieLinear_modeLie (W : FormalVertexModule A M) (a : V) (n : ℤ) :
    modeLieLinear W (modeLie A n a) = (W.field a)[[n]] := by
  rw [modeLieLinear, LinearMap.comp_apply, modeLie_def, LinearEquiv.coe_toLinearMap,
    FormalVertexAxioms.lieQuotientEquiv_apply, FormalVertexAxioms.val_lieQuotientMk,
    Submodule.liftQ_apply, TensorProduct.lift.tmul, modeLieBilin_apply_T]

/-- The canonical Lie algebra representation `ModeLieAlgebra A →ₗ⁅R⁆ Module.End R M` of any formal
vertex module `W`, sending $a_{[n]}$ to the normalized mode endomorphism $a^M_{(n)}$. -/
def modeLieHom (W : FormalVertexModule A M) : ModeLieAlgebra A →ₗ⁅R⁆ Module.End R M where
  toLinearMap := modeLieLinear W
  map_lie' {x y} := by
    refine modeLieAlgebra_induction
      (P := fun x' ↦ modeLieLinear W ⁅x', y⁆ = ⁅modeLieLinear W x', modeLieLinear W y⁆)
      (fun x₁ x₂ h₁ h₂ ↦ by simp only [add_lie, map_add, h₁, h₂]) (fun a m ↦ ?_) x
    refine modeLieAlgebra_induction
      (P := fun y' ↦ modeLieLinear W ⁅modeLie A m a, y'⁆ =
        ⁅modeLieLinear W (modeLie A m a), modeLieLinear W y'⁆)
      (fun y₁ y₂ h₁ h₂ ↦ by simp only [lie_add, map_add, h₁, h₂]) (fun b n ↦ ?_) y
    rw [modeLieLinear_modeLie, modeLieLinear_modeLie, lie_modeLie A]
    obtain ⟨N₁, hN₁⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
    obtain ⟨N₂, hN₂⟩ := W.exists_isLocalOfOrder a b
    let N := max N₁ N₂
    rw [finsum_eq_sum_of_support_subset _ (s := range N) (fun j hj ↦ by
          rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge; apply hj; dsimp only
          rw [hN₁ j (by omega), map_zero, smul_zero]),
      map_sum, W.lie_ncoeff_eq_sum_of_isLocalOfOrder (hN₂.mono (le_max_right N₁ N₂)) m n]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul, modeLieLinear_modeLie]

/-- Evaluating `modeLieHom W` on `modeLie A n a` yields the module mode `(W.field a)[[n]]`. -/
@[simp, grind =]
theorem modeLieHom_modeLie (W : FormalVertexModule A M) (a : V) (n : ℤ) :
    modeLieHom W (modeLie A n a) = (W.field a)[[n]] :=
  modeLieLinear_modeLie W a n

end ModeLieRepresentation

/-! ### 3. $\mathbb{Z}$-grading, triangular decomposition, and Zhu algebra homomorphism -/

section GradingAndTriangular

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V}

/-- The Euler-weight operator $p \mapsto -(t \frac{\mathrm{d}}{\mathrm{d}t} + 1) p$ on
$K[T, T^{-1}]$, sending $T^n \mapsto -(n + 1) T^n$. -/
private def laurentNegEuler : K[T;T⁻¹] →ₗ[K] K[T;T⁻¹] :=
  (Finsupp.lsum K fun n : ℤ ↦ (-(n + 1) : ℤ) • AddMonoidAlgebra.lsingle (R := K) n).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

omit [CharZero K] in
private lemma laurentNegEuler_T (n : ℤ) :
    laurentNegEuler (K := K) (T n) = (-(n + 1) : ℤ) • (T n : K[T;T⁻¹]) := by
  have hT : (T n : K[T;T⁻¹]) = AddMonoidAlgebra.single n 1 := by
    rw [single_eq_C_mul_T, map_one, one_mul]
  have hc : (T n : K[T;T⁻¹]).coeff = Finsupp.single n 1 := by
    rw [hT]; exact AddMonoidAlgebra.coeff_single n 1
  rw [laurentNegEuler, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    AddMonoidAlgebra.coeffLinearEquiv_apply, hc, Finsupp.lsum_single, LinearMap.smul_apply,
    AddMonoidAlgebra.lsingle_apply, hT]

omit [CharZero K] in
private lemma laurentNegEuler_derivative (p : K[T;T⁻¹]) :
    laurentNegEuler (LaurentPolynomial.derivative p) =
      LaurentPolynomial.derivative (laurentNegEuler p) + LaurentPolynomial.derivative p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
  | C_mul_T n r =>
    have hsmul : C r * T n = r • (T n : K[T;T⁻¹]) := by rw [Algebra.smul_def]; rfl
    rw [hsmul, map_smul, map_smul, map_smul, map_smul, ← smul_add]
    congr 1
    rw [LaurentPolynomial.derivative_T,
      show ((n : K[T;T⁻¹]) * T (n - 1)) = n • (T (n - 1) : K[T;T⁻¹]) by rw [zsmul_eq_mul],
      map_zsmul, laurentNegEuler_T, laurentNegEuler_T, map_zsmul, LaurentPolynomial.derivative_T,
      show ((n : K[T;T⁻¹]) * T (n - 1)) = n • (T (n - 1) : K[T;T⁻¹]) by rw [zsmul_eq_mul],
      smul_smul, smul_smul, ← add_smul]
    congr 1; ring

/-- Pre-quotient degree operator $L_0 \otimes \mathrm{id} + \mathrm{id} \otimes (-t \partial_t - 1)$
on $V \otimes_K K[T, T^{-1}]$, acting on $a \otimes T^n$ ($a \in V_{(k)}$) by $(k - n - 1)$. -/
private def loopDegreeOp (L0 : V →ₗ[K] V) : V ⊗[K] K[T;T⁻¹] →ₗ[K] V ⊗[K] K[T;T⁻¹] :=
  TensorProduct.map L0 LinearMap.id + TensorProduct.map LinearMap.id laurentNegEuler

omit [CharZero K] in
private lemma loopDegreeOp_tmul (L0 : V →ₗ[K] V) (a : V) (n : ℤ) :
    loopDegreeOp L0 (a ⊗ₜ[K] T n) =
      (L0 a) ⊗ₜ[K] T n + (-(n + 1) : ℤ) • (a ⊗ₜ[K] T n) := by
  simp only [loopDegreeOp, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    laurentNegEuler_T, ← Int.cast_smul_eq_zsmul K, TensorProduct.tmul_smul]

private lemma loopDegreeOp_translation (hgr : A.IsGradingRestricted L0 weight)
    (u : V ⊗[K] K[T;T⁻¹]) :
    loopDegreeOp L0 ((modeLoopAxioms A).translation u) =
      (modeLoopAxioms A).translation (loopDegreeOp L0 u + u) := by
  have hL0T : ∀ a : V, L0 (A.translation a) = A.translation (L0 a + a) := fun a ↦ by
    let D : V →ₗ[K] V := L0 ∘ₗ A.translation - A.translation ∘ₗ (L0 + LinearMap.id)
    suffices h : a ∈ LinearMap.ker D by
      simpa [D, sub_eq_zero] using LinearMap.mem_ker.mp h
    have htop : (⊤ : Submodule K V) ≤ LinearMap.ker D := by
      rw [← hgr.isInternal.submodule_iSup_eq_top]
      refine iSup_le fun k x hx ↦ LinearMap.mem_ker.mpr ?_
      simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.id_apply, map_add, hgr.L0_translation_apply hx, hgr.eigenspace k hx, map_smul]
      rw [Int.cast_add, Int.cast_one, add_smul, one_smul, sub_self]
    exact htop Submodule.mem_top
  refine TensorProduct.inductionOn u (fun a p ↦ ?_)
    (fun u₁ u₂ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]; abel)
  rw [modeLoopAxioms_def, tensorProduct_translation_tmul,
    Derivation.formalVertexAxioms_translation, Derivation.coeFn_coe,
    LaurentPolynomial.derivative'_apply]
  simp only [loopDegreeOp, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    map_add, tensorProduct_translation_tmul, Derivation.formalVertexAxioms_translation,
    Derivation.coeFn_coe, LaurentPolynomial.derivative'_apply, hL0T a,
    laurentNegEuler_derivative p, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

/-- The canonical degree operator $D_0 : \hat{\mathfrak{g}}(V) \to_K \hat{\mathfrak{g}}(V)$ on
`ModeLieAlgebra A`, acting on $a_{[n]}$ ($a \in V_{(k)}$) as multiplication by $k - n - 1$. -/
def modeLieDegreeOp (hgr : A.IsGradingRestricted L0 weight) :
    ModeLieAlgebra A →ₗ[K] ModeLieAlgebra A :=
  ((LinearMap.range (modeLoopAxioms A).translation).liftQ
    ((modeLoopAxioms A).lieQuotientMk ∘ₗ loopDegreeOp L0) <| by
      rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, loopDegreeOp_translation hgr u,
        (modeLoopAxioms A).lieQuotientMk_translation]) ∘ₗ
    (modeLoopAxioms A).lieQuotientEquiv.toLinearMap

/-- Evaluation of `modeLieDegreeOp hgr` on a mode generator `modeLie A n a` for $a \in V_{(k)}$:
$D_0(a_{[n]}) = (k - n - 1) a_{[n]}$. -/
theorem modeLieDegreeOp_modeLie (hgr : A.IsGradingRestricted L0 weight) {k : ℤ} {a : V}
    (ha : a ∈ weight k) (n : ℤ) :
    modeLieDegreeOp hgr (modeLie A n a) = ((k - n - 1 : ℤ) : K) • modeLie A n a := by
  rw [modeLieDegreeOp, LinearMap.comp_apply, modeLie_def, LinearEquiv.coe_toLinearMap,
    FormalVertexAxioms.lieQuotientEquiv_apply, FormalVertexAxioms.val_lieQuotientMk,
    Submodule.liftQ_apply, LinearMap.comp_apply, loopDegreeOp_tmul, hgr.eigenspace k ha,
    ← TensorProduct.smul_tmul', map_add, map_smul, map_zsmul, lieQuotientMk_tmul_T,
    ← Int.cast_smul_eq_zsmul K (-(n + 1)), ← add_smul]
  congr 1; push_cast; ring

/-- The degree-$d$ homogeneous subspace $\hat{\mathfrak{g}}(V)_{(d)}$ of `ModeLieAlgebra A`,
defined as the `(d : K)`-eigenspace of `modeLieDegreeOp hgr`. -/
def modeLieWeight (hgr : A.IsGradingRestricted L0 weight) (d : ℤ) :
    Submodule K (ModeLieAlgebra A) :=
  Module.End.eigenspace (modeLieDegreeOp hgr) (d : K)

/-- Characterization of membership in `modeLieWeight hgr d`. -/
@[simp, grind =]
theorem mem_modeLieWeight_iff (hgr : A.IsGradingRestricted L0 weight) {d : ℤ}
    {x : ModeLieAlgebra A} :
    x ∈ modeLieWeight hgr d ↔ modeLieDegreeOp hgr x = (d : K) • x :=
  Module.End.mem_eigenspace_iff

/-- For $a \in V_{(k)}$, the mode generator $a_{[n]}$ lies in degree $k - n - 1$. -/
theorem modeLie_mem_modeLieWeight (hgr : A.IsGradingRestricted L0 weight) {k : ℤ} {a : V}
    (ha : a ∈ weight k) (n : ℤ) :
    modeLie A n a ∈ modeLieWeight hgr (k - n - 1) := by
  rw [mem_modeLieWeight_iff, modeLieDegreeOp_modeLie hgr ha n]

/-- **Internal $\mathbb{Z}$-grading of `ModeLieAlgebra A`**: $\hat{\mathfrak{g}}(V) =
\bigoplus_{d \in \mathbb{Z}} \hat{\mathfrak{g}}(V)_{(d)}$. -/
theorem isInternal_modeLieWeight (hgr : A.IsGradingRestricted L0 weight) :
    DirectSum.IsInternal (modeLieWeight hgr) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨(Module.End.eigenspaces_iSupIndep (modeLieDegreeOp hgr)).comp Int.cast_injective,
    eq_top_iff.mpr fun x _ ↦ ?_⟩
  refine modeLieAlgebra_induction
    (fun _ _ hx hy ↦ Submodule.add_mem _ hx hy) (fun a n ↦ ?_) x
  have ha : a ∈ ⨆ k : ℤ, weight k := by rw [hgr.isInternal.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction (p := weight)
    (motive := fun v ↦ modeLie A n v ∈ ⨆ d : ℤ, modeLieWeight hgr d) ha
    (fun k v hv ↦ Submodule.mem_iSup_of_mem (k - n - 1) (modeLie_mem_modeLieWeight hgr hv n))
    (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)

/-- Mode generators $a_{[k - d - 1]}$ ($a \in V_{(k)}$) span `modeLieWeight hgr d`. -/
theorem modeLieWeight_eq_span (hgr : A.IsGradingRestricted L0 weight) (d : ℤ) :
    modeLieWeight hgr d =
      Submodule.span K { x : ModeLieAlgebra A |
        ∃ (k : ℤ) (a : V), a ∈ weight k ∧ x = modeLie A (k - d - 1) a } := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · let S (e : ℤ) : Submodule K (ModeLieAlgebra A) :=
      Submodule.span K { x : ModeLieAlgebra A |
        ∃ (k : ℤ) (a : V), a ∈ weight k ∧ x = modeLie A (k - e - 1) a }
    have hS_le (e : ℤ) : S e ≤ modeLieWeight hgr e := Submodule.span_le.mpr <| by
      rintro _ ⟨k, a, ha, rfl⟩
      simpa [show k - (k - e - 1) - 1 = e by omega] using
        modeLie_mem_modeLieWeight hgr ha (k - e - 1)
    have hsup : ⨆ e : ℤ, S e = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      refine modeLieAlgebra_induction
        (fun _ _ hx hy ↦ Submodule.add_mem _ hx hy) (fun a n ↦ ?_) x
      have ha : a ∈ ⨆ k : ℤ, weight k := by rw [hgr.isInternal.submodule_iSup_eq_top]; trivial
      refine Submodule.iSup_induction (p := weight)
        (motive := fun v ↦ modeLie A n v ∈ ⨆ e : ℤ, S e) ha
        (fun k v hv ↦ Submodule.mem_iSup_of_mem (k - n - 1) <|
          Submodule.subset_span ⟨k, v, hv, by rw [show k - (k - n - 1) - 1 = n by omega]⟩)
        (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    intro x hx
    have hxtop : x ∈ ⨆ e : ℤ, S e := by rw [hsup]; trivial
    let _ : DirectSum.Decomposition (modeLieWeight hgr) :=
      (isInternal_modeLieWeight hgr).chooseDecomposition
    have hx_comp : ∀ y ∈ ⨆ e : ℤ, S e,
        ((DirectSum.decomposeLinearEquiv (modeLieWeight hgr) y d : modeLieWeight hgr d) :
          ModeLieAlgebra A) ∈ S d := fun y hy ↦
      Submodule.iSup_induction (p := S)
        (motive := fun z ↦
          ((DirectSum.decomposeLinearEquiv (modeLieWeight hgr) z d : modeLieWeight hgr d) :
            ModeLieAlgebra A) ∈ S d) hy
        (fun e z hz ↦ by
          rw [DirectSum.decomposeLinearEquiv_apply_coe (modeLieWeight hgr) e ⟨z, hS_le e hz⟩]
          by_cases hed : e = d
          · subst hed; rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]; exact hz
          · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hed),
              Submodule.coe_zero]; exact (S d).zero_mem)
        (by simp) (fun _ _ h₁ h₂ ↦ by simp [map_add, (S d).add_mem h₁ h₂])
    have hdec := hx_comp x hxtop
    rwa [DirectSum.decomposeLinearEquiv_apply_coe (modeLieWeight hgr) d ⟨x, hx⟩,
      DirectSum.lof_eq_of, DirectSum.of_eq_same] at hdec
  · rintro _ ⟨k, a, ha, rfl⟩
    simpa [show k - (k - d - 1) - 1 = d by omega] using
      modeLie_mem_modeLieWeight hgr ha (k - d - 1)

/-- **Graded Lie bracket**: `modeLieWeight hgr` is a $\mathbb{Z}$-grading of the Lie algebra
`ModeLieAlgebra A`. -/
theorem lie_mem_modeLieWeight (hgr : A.IsGradingRestricted L0 weight) {d₁ d₂ : ℤ}
    {x y : ModeLieAlgebra A} (hx : x ∈ modeLieWeight hgr d₁) (hy : y ∈ modeLieWeight hgr d₂) :
    ⁅x, y⁆ ∈ modeLieWeight hgr (d₁ + d₂) := by
  rw [modeLieWeight_eq_span] at hx hy
  refine Submodule.span_induction (p := fun u _ ↦ ⁅u, y⁆ ∈ modeLieWeight hgr (d₁ + d₂))
    ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_lie]; exact Submodule.add_mem _ h₁ h₂)
    (fun r _ _ h ↦ by rw [smul_lie]; exact Submodule.smul_mem _ r h) hx
  rintro _ ⟨k, a, ha, rfl⟩
  refine Submodule.span_induction
    (p := fun v _ ↦ ⁅modeLie A (k - d₁ - 1) a, v⁆ ∈ modeLieWeight hgr (d₁ + d₂))
    ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [lie_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun r _ _ h ↦ by rw [lie_smul]; exact Submodule.smul_mem _ r h) hy
  rintro _ ⟨l, b, hb, rfl⟩
  rw [lie_modeLie A]
  obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
  rw [finsum_eq_sum_of_support_subset _ (s := range N) (fun j hj ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge; apply hj; dsimp only
    rw [hN j (by omega), map_zero, smul_zero])]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul K]
  refine Submodule.smul_mem _ _ ?_
  have hmem := modeLie_mem_modeLieWeight hgr (hgr.ncoeff_mem j ha hb)
    ((k - d₁ - 1) + (l - d₂ - 1) - j)
  rwa [show k + l - (j : ℤ) - 1 - ((k - d₁ - 1) + (l - d₂ - 1) - j) - 1 = d₁ + d₂ by omega] at hmem

/-- `modeLieDegreeOp hgr` is a Lie derivation of `ModeLieAlgebra A`. -/
theorem modeLieDegreeOp_lie (hgr : A.IsGradingRestricted L0 weight) (x y : ModeLieAlgebra A) :
    modeLieDegreeOp hgr ⁅x, y⁆ = ⁅modeLieDegreeOp hgr x, y⁆ + ⁅x, modeLieDegreeOp hgr y⁆ := by
  have hxtop : x ∈ ⨆ d₁ : ℤ, modeLieWeight hgr d₁ := by
    rw [(isInternal_modeLieWeight hgr).submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction (p := modeLieWeight hgr)
    (motive := fun u ↦ modeLieDegreeOp hgr ⁅u, y⁆ =
      ⁅modeLieDegreeOp hgr u, y⁆ + ⁅u, modeLieDegreeOp hgr y⁆) hxtop
    (fun d₁ u hu ↦ ?_) (by simp) (fun _ _ h₁ h₂ ↦ by simp only [add_lie, map_add, h₁, h₂]; abel)
  have hytop : y ∈ ⨆ d₂ : ℤ, modeLieWeight hgr d₂ := by
    rw [(isInternal_modeLieWeight hgr).submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction (p := modeLieWeight hgr)
    (motive := fun v ↦ modeLieDegreeOp hgr ⁅u, v⁆ =
      ⁅modeLieDegreeOp hgr u, v⁆ + ⁅u, modeLieDegreeOp hgr v⁆) hytop
    (fun d₂ v hv ↦ ?_) (by simp) (fun _ _ h₁ h₂ ↦ by simp only [lie_add, map_add, h₁, h₂]; abel)
  rw [(mem_modeLieWeight_iff hgr).mp (lie_mem_modeLieWeight hgr hu hv),
    (mem_modeLieWeight_iff hgr).mp hu, (mem_modeLieWeight_iff hgr).mp hv,
    smul_lie, lie_smul, ← add_smul, Int.cast_add]

/-- Helper constructing a `LieSubalgebra` from a predicate on `ℤ` closed under addition. -/
private def modeLieSubalgebraOfPred (hgr : A.IsGradingRestricted L0 weight)
    (P : ℤ → Prop) (hadd : ∀ {d₁ d₂ : ℤ}, P d₁ → P d₂ → P (d₁ + d₂)) :
    LieSubalgebra K (ModeLieAlgebra A) where
  toSubmodule := ⨆ (d : ℤ) (_ : P d), modeLieWeight hgr d
  lie_mem' {x y} hx hy := by
    refine Submodule.iSup_induction (p := fun d₁ ↦ ⨆ (_ : P d₁), modeLieWeight hgr d₁)
      (motive := fun u ↦ ⁅u, y⁆ ∈ ⨆ (d : ℤ) (_ : P d), modeLieWeight hgr d) hx
      (fun d₁ u hu ↦ ?_) (by simp)
      (fun _ _ h₁ h₂ ↦ by rw [add_lie]; exact Submodule.add_mem _ h₁ h₂)
    refine Submodule.iSup_induction (p := fun _ : P d₁ ↦ modeLieWeight hgr d₁)
      (motive := fun u ↦ ⁅u, y⁆ ∈ ⨆ (d : ℤ) (_ : P d), modeLieWeight hgr d) hu
      (fun hd₁ u hu' ↦ ?_) (by simp)
      (fun _ _ h₁ h₂ ↦ by rw [add_lie]; exact Submodule.add_mem _ h₁ h₂)
    refine Submodule.iSup_induction (p := fun d₂ ↦ ⨆ (_ : P d₂), modeLieWeight hgr d₂)
      (motive := fun v ↦ ⁅u, v⁆ ∈ ⨆ (d : ℤ) (_ : P d), modeLieWeight hgr d) hy
      (fun d₂ v hv ↦ ?_) (by simp)
      (fun _ _ h₁ h₂ ↦ by rw [lie_add]; exact Submodule.add_mem _ h₁ h₂)
    refine Submodule.iSup_induction (p := fun _ : P d₂ ↦ modeLieWeight hgr d₂)
      (motive := fun v ↦ ⁅u, v⁆ ∈ ⨆ (d : ℤ) (_ : P d), modeLieWeight hgr d) hv
      (fun hd₂ v hv' ↦ Submodule.mem_iSup_of_mem (d₁ + d₂) <|
        Submodule.mem_iSup_of_mem (hadd hd₁ hd₂) (lie_mem_modeLieWeight hgr hu' hv'))
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [lie_add]; exact Submodule.add_mem _ h₁ h₂)

/-- The positive-degree Lie subalgebra $\hat{\mathfrak{g}}(V)_+ = \bigoplus_{d > 0}
\hat{\mathfrak{g}}(V)_{(d)}$ (creation modes raising degree). -/
def modeLiePos (hgr : A.IsGradingRestricted L0 weight) : LieSubalgebra K (ModeLieAlgebra A) :=
  modeLieSubalgebraOfPred hgr (fun d ↦ 0 < d) (fun h₁ h₂ ↦ by omega)

/-- The degree-$0$ Lie subalgebra $\hat{\mathfrak{g}}(V)_0 = \hat{\mathfrak{g}}(V)_{(0)}$
(degree-preserving modes). -/
def modeLieZero (hgr : A.IsGradingRestricted L0 weight) : LieSubalgebra K (ModeLieAlgebra A) :=
  modeLieSubalgebraOfPred hgr (fun d ↦ d = 0) (fun h₁ h₂ ↦ by omega)

/-- The negative-degree Lie subalgebra $\hat{\mathfrak{g}}(V)_- = \bigoplus_{d < 0}
\hat{\mathfrak{g}}(V)_{(d)}$ (annihilation modes lowering degree). -/
def modeLieNeg (hgr : A.IsGradingRestricted L0 weight) : LieSubalgebra K (ModeLieAlgebra A) :=
  modeLieSubalgebraOfPred hgr (fun d ↦ d < 0) (fun h₁ h₂ ↦ by omega)

/-- The nonpositive-degree parabolic Lie subalgebra $\hat{\mathfrak{g}}(V)_{\le 0} =
\bigoplus_{d \le 0} \hat{\mathfrak{g}}(V)_{(d)}$. -/
def modeLieNonpos (hgr : A.IsGradingRestricted L0 weight) : LieSubalgebra K (ModeLieAlgebra A) :=
  modeLieSubalgebraOfPred hgr (fun d ↦ d ≤ 0) (fun h₁ h₂ ↦ by omega)

/-- Membership of a homogeneous element of positive degree in `modeLiePos hgr`. -/
theorem mem_modeLiePos_of_mem_weight (hgr : A.IsGradingRestricted L0 weight) {d : ℤ} (hd : 0 < d)
    {x : ModeLieAlgebra A} (hx : x ∈ modeLieWeight hgr d) : x ∈ modeLiePos hgr :=
  Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem hd hx)

/-- `modeLieZero hgr` has underlying submodule `modeLieWeight hgr 0`. -/
@[simp]
theorem coe_modeLieZero (hgr : A.IsGradingRestricted L0 weight) :
    (modeLieZero hgr : Submodule K (ModeLieAlgebra A)) = modeLieWeight hgr 0 := by
  change (⨆ (d : ℤ) (_ : d = 0), modeLieWeight hgr d) = modeLieWeight hgr 0
  exact le_antisymm (iSup₂_le fun d hd ↦ hd ▸ le_rfl)
    (le_iSup₂ (f := fun d (_ : d = 0) ↦ modeLieWeight hgr d) 0 rfl)

/-- Membership of a homogeneous element of negative degree in `modeLieNeg hgr`. -/
theorem mem_modeLieNeg_of_mem_weight (hgr : A.IsGradingRestricted L0 weight) {d : ℤ} (hd : d < 0)
    {x : ModeLieAlgebra A} (hx : x ∈ modeLieWeight hgr d) : x ∈ modeLieNeg hgr :=
  Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem hd hx)

/-- Membership of a homogeneous element of nonpositive degree in `modeLieNonpos hgr`. -/
theorem mem_modeLieNonpos_of_mem_weight (hgr : A.IsGradingRestricted L0 weight) {d : ℤ} (hd : d ≤ 0)
    {x : ModeLieAlgebra A} (hx : x ∈ modeLieWeight hgr d) : x ∈ modeLieNonpos hgr :=
  Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem hd hx)

/-- **Triangular complementarity**: $\hat{\mathfrak{g}}(V) = \hat{\mathfrak{g}}(V)_+ \oplus
\hat{\mathfrak{g}}(V)_{\le 0}$ as `K`-submodules. -/
theorem isCompl_modeLiePos_modeLieNonpos (hgr : A.IsGradingRestricted L0 weight) :
    IsCompl (modeLiePos hgr : Submodule K (ModeLieAlgebra A))
      (modeLieNonpos hgr : Submodule K (ModeLieAlgebra A)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx₁ hx₂
    let _ : DirectSum.Decomposition (modeLieWeight hgr) :=
      (isInternal_modeLieWeight hgr).chooseDecomposition
    have hcomp_eq_zero : ∀ d : ℤ,
        DirectSum.decomposeLinearEquiv (modeLieWeight hgr) x d = 0 := fun d ↦ by
      rcases lt_or_ge 0 d with hd | hd
      · refine Submodule.iSup_induction
          (p := fun e ↦ ⨆ (_ : e ≤ 0), modeLieWeight hgr e)
          (motive := fun z ↦ DirectSum.decomposeLinearEquiv (modeLieWeight hgr) z d = 0)
          hx₂ (fun e z hz ↦ Submodule.iSup_induction (p := fun _ : e ≤ 0 ↦ modeLieWeight hgr e)
            (motive := fun z ↦ DirectSum.decomposeLinearEquiv (modeLieWeight hgr) z d = 0)
            hz (fun he z hz' ↦ by
              rw [DirectSum.decomposeLinearEquiv_apply_coe (modeLieWeight hgr) e ⟨z, hz'⟩,
                DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (by omega)])
            (by simp) (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂]))
          (by simp) (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
      · refine Submodule.iSup_induction
          (p := fun e ↦ ⨆ (_ : 0 < e), modeLieWeight hgr e)
          (motive := fun z ↦ DirectSum.decomposeLinearEquiv (modeLieWeight hgr) z d = 0)
          hx₁ (fun e z hz ↦ Submodule.iSup_induction (p := fun _ : 0 < e ↦ modeLieWeight hgr e)
            (motive := fun z ↦ DirectSum.decomposeLinearEquiv (modeLieWeight hgr) z d = 0)
            hz (fun he z hz' ↦ by
              rw [DirectSum.decomposeLinearEquiv_apply_coe (modeLieWeight hgr) e ⟨z, hz'⟩,
                DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (by omega)])
            (by simp) (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂]))
          (by simp) (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
    have h0 : DirectSum.decomposeLinearEquiv (modeLieWeight hgr) x = 0 :=
      DFinsupp.ext hcomp_eq_zero
    exact (DirectSum.decomposeLinearEquiv (modeLieWeight hgr)).injective
      (h0.trans (map_zero _).symm)
  · rw [codisjoint_iff, eq_top_iff, ← (isInternal_modeLieWeight hgr).submodule_iSup_eq_top]
    refine iSup_le fun d ↦ ?_
    rcases lt_or_ge 0 d with hd | hd
    · exact le_sup_of_le_left (le_iSup₂ (f := fun e (_ : 0 < e) ↦ modeLieWeight hgr e) d hd)
    · exact le_sup_of_le_right (le_iSup₂ (f := fun e (_ : e ≤ 0) ↦ modeLieWeight hgr e) d hd)

/-- The canonical projection $\hat{\mathfrak{g}}(V) \to_K A(V)$ sending $a_{[k - 1]}$
($a \in V_{(k)}$) to $[a] \in A(V)$ and all nonzero-degree modes to $0$. -/
private def modeLieToZhuBilin (hgr : A.IsGradingRestricted L0 weight) :
    V →ₗ[K] K[T;T⁻¹] →ₗ[K] ZhuAlgebra hgr :=
  DirectSum.toModule K ℤ (K[T;T⁻¹] →ₗ[K] ZhuAlgebra hgr)
    (fun k ↦
      { toFun := fun a ↦
          { toFun := fun p ↦ p.coeff (k - 1) • zhuMk hgr a.val
            map_add' := fun p q ↦ by
              rw [AddMonoidAlgebra.coeff_add, add_apply, add_smul]
            map_smul' := fun r p ↦ by
              rw [RingHom.id_apply, AddMonoidAlgebra.coeff_smul, smul_apply,
                smul_eq_mul, mul_smul] }
        map_add' := fun a b ↦ LinearMap.ext fun p ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
            map_add, smul_add]
        map_smul' := fun r a ↦ LinearMap.ext fun p ↦ by
          change p.coeff (k - 1) • zhuMk hgr (r • a.val) = r • (p.coeff (k - 1) • zhuMk hgr a.val)
          rw [map_smul, smul_comm] }) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap weight) hgr.isInternal).symm.toLinearMap

private lemma modeLieToZhuBilin_of_mem (hgr : A.IsGradingRestricted L0 weight) {k : ℤ} {a : V}
    (ha : a ∈ weight k) (p : K[T;T⁻¹]) :
    modeLieToZhuBilin hgr a p = p.coeff (k - 1) • zhuMk hgr a := by
  have hsymm : (LinearEquiv.ofBijective (DirectSum.coeLinearMap weight) hgr.isInternal).symm a =
      DirectSum.lof K ℤ (fun i ↦ weight i) k ⟨a, ha⟩ :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap weight) hgr.isInternal).injective <| by
      rw [LinearEquiv.apply_symm_apply]
      exact (DirectSum.coeLinearMap_lof (fun i ↦ weight i) k ⟨a, ha⟩).symm
  rw [modeLieToZhuBilin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm,
      DirectSum.toModule_lof]
  rfl

/-- Surjective `K`-linear map `ModeLieAlgebra A →ₗ[K] ZhuAlgebra hgr` sending degree-$0$ generators
$a_{[k - 1]}$ ($a \in V_{(k)}$) to $[a]$ and all nonzero-degree modes to $0$. -/
def modeLieToZhuLinear (hgr : A.IsGradingRestricted L0 weight) :
    ModeLieAlgebra A →ₗ[K] ZhuAlgebra hgr :=
  ((LinearMap.range (modeLoopAxioms A).translation).liftQ
    (TensorProduct.lift (modeLieToZhuBilin hgr)) <| by
      rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_ker]
      refine TensorProduct.inductionOn u (fun a p ↦ ?_)
        (fun u₁ u₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂, add_zero])
      have ha : a ∈ ⨆ k : ℤ, weight k := by rw [hgr.isInternal.submodule_iSup_eq_top]; trivial
      refine Submodule.iSup_induction (p := weight)
        (motive := fun v ↦ TensorProduct.lift (modeLieToZhuBilin hgr)
          ((modeLoopAxioms A).translation (v ⊗ₜ[K] p)) = 0) ha
        (fun k v hv ↦ ?_) (by simp)
        (fun _ _ h₁ h₂ ↦ by rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂, add_zero])
      rw [modeLoopAxioms_def, tensorProduct_translation_tmul,
        Derivation.formalVertexAxioms_translation, Derivation.coeFn_coe,
        LaurentPolynomial.derivative'_apply, map_add, TensorProduct.lift.tmul,
        TensorProduct.lift.tmul, modeLieToZhuBilin_of_mem hgr (hgr.translation_mem hv),
        modeLieToZhuBilin_of_mem hgr hv, LaurentPolynomial.coeff_derivative,
        add_sub_cancel_right, sub_add_cancel,
        show ((k - 1 : ℤ) : K) + 1 = (k : K) by push_cast; ring,
        ← smul_smul, ← smul_add, ← map_smul, ← map_add, ← hgr.eigenspace k hv,
        zhuMk_translation_add_L0, smul_zero]) ∘ₗ
    (modeLoopAxioms A).lieQuotientEquiv.toLinearMap

/-- Evaluation of `modeLieToZhuLinear hgr` on `modeLie A n a` for $a \in V_{(k)}$. -/
theorem modeLieToZhuLinear_modeLie (hgr : A.IsGradingRestricted L0 weight) {k : ℤ} {a : V}
    (ha : a ∈ weight k) (n : ℤ) :
    modeLieToZhuLinear hgr (modeLie A n a) = if n = k - 1 then zhuMk hgr a else 0 := by
  have hT : (T n : K[T;T⁻¹]) = AddMonoidAlgebra.single n 1 := by
    rw [single_eq_C_mul_T, map_one, one_mul]
  rw [modeLieToZhuLinear, LinearMap.comp_apply, modeLie_def, LinearEquiv.coe_toLinearMap,
    FormalVertexAxioms.lieQuotientEquiv_apply, FormalVertexAxioms.val_lieQuotientMk,
    Submodule.liftQ_apply, TensorProduct.lift.tmul, modeLieToZhuBilin_of_mem hgr ha, hT,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · exact one_smul K _
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact zero_smul K _

/-- `modeLieToZhuLinear hgr` vanishes on every nonzero homogeneous component `modeLieWeight hgr d`
($d \ne 0$). -/
theorem modeLieToZhuLinear_eq_zero_of_ne_zero (hgr : A.IsGradingRestricted L0 weight) {d : ℤ}
    (hd : d ≠ 0) {x : ModeLieAlgebra A} (hx : x ∈ modeLieWeight hgr d) :
    modeLieToZhuLinear hgr x = 0 := by
  rw [modeLieWeight_eq_span] at hx
  refine Submodule.span_induction (p := fun u _ ↦ modeLieToZhuLinear hgr u = 0)
    ?_ (map_zero _) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
    (fun r _ _ h ↦ by rw [map_smul, h, smul_zero]) hx
  rintro _ ⟨k, a, ha, rfl⟩
  rw [modeLieToZhuLinear_modeLie hgr ha, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- **Canonical Lie algebra homomorphism $\hat{\mathfrak{g}}(V)_{\le 0} \to A(V)$** sending each
degree-$0$ mode $a_{[k - 1]}$ ($a \in V_{(k)}$) to $[a] \in A(V)$ and annihilating
$\hat{\mathfrak{g}}(V)_-$. -/
def modeLieNonposToZhuHom (hgr : A.IsGradingRestricted L0 weight) :
    modeLieNonpos hgr →ₗ⁅K⁆ ZhuAlgebra hgr where
  toLinearMap := (modeLieToZhuLinear hgr).comp (modeLieNonpos hgr).toSubmodule.subtype
  map_lie' {x y} := by
    have hmem : ∀ (u v : ModeLieAlgebra A),
        u ∈ modeLieNonpos hgr → v ∈ modeLieNonpos hgr →
          modeLieToZhuLinear hgr ⁅u, v⁆ =
            ⁅modeLieToZhuLinear hgr u, modeLieToZhuLinear hgr v⁆ := fun u v hu hv ↦ by
      refine Submodule.iSup_induction (p := fun d₁ ↦ ⨆ (_ : d₁ ≤ 0), modeLieWeight hgr d₁)
        (motive := fun u ↦ modeLieToZhuLinear hgr ⁅u, v⁆ =
          ⁅modeLieToZhuLinear hgr u, modeLieToZhuLinear hgr v⁆) hu
        (fun d₁ u hu₁ ↦ Submodule.iSup_induction (p := fun _ : d₁ ≤ 0 ↦ modeLieWeight hgr d₁)
          (motive := fun u ↦ modeLieToZhuLinear hgr ⁅u, v⁆ =
            ⁅modeLieToZhuLinear hgr u, modeLieToZhuLinear hgr v⁆) hu₁
          (fun hd₁ u hu' ↦ Submodule.iSup_induction
            (p := fun d₂ ↦ ⨆ (_ : d₂ ≤ 0), modeLieWeight hgr d₂)
            (motive := fun v ↦ modeLieToZhuLinear hgr ⁅u, v⁆ =
              ⁅modeLieToZhuLinear hgr u, modeLieToZhuLinear hgr v⁆) hv
            (fun d₂ v hv₁ ↦ Submodule.iSup_induction (p := fun _ : d₂ ≤ 0 ↦ modeLieWeight hgr d₂)
              (motive := fun v ↦ modeLieToZhuLinear hgr ⁅u, v⁆ =
                ⁅modeLieToZhuLinear hgr u, modeLieToZhuLinear hgr v⁆) hv₁
              (fun hd₂ v hv' ↦ ?_) (by simp)
              (fun _ _ h₁ h₂ ↦ by simp only [lie_add, map_add, h₁, h₂]))
            (by simp) (fun _ _ h₁ h₂ ↦ by simp only [lie_add, map_add, h₁, h₂]))
          (by simp) (fun _ _ h₁ h₂ ↦ by simp only [add_lie, map_add, h₁, h₂]))
        (by simp) (fun _ _ h₁ h₂ ↦ by simp only [add_lie, map_add, h₁, h₂])
      rcases eq_or_lt_of_le hd₁ with rfl | hd₁_neg
      · rcases eq_or_lt_of_le hd₂ with rfl | hd₂_neg
        · rw [modeLieWeight_eq_span] at hu' hv'
          refine Submodule.span_induction
            (p := fun a' _ ↦ modeLieToZhuLinear hgr ⁅a', v⁆ =
              ⁅modeLieToZhuLinear hgr a', modeLieToZhuLinear hgr v⁆)
            ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp only [add_lie, map_add, h₁, h₂])
            (fun r _ _ h ↦ by simp only [smul_lie, map_smul, h]) hu'
          rintro _ ⟨k, a, ha, rfl⟩
          refine Submodule.span_induction
            (p := fun b' _ ↦ modeLieToZhuLinear hgr ⁅modeLie A (k - 0 - 1) a, b'⁆ =
              ⁅modeLieToZhuLinear hgr (modeLie A (k - 0 - 1) a), modeLieToZhuLinear hgr b'⁆)
            ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp only [lie_add, map_add, h₁, h₂])
            (fun r _ _ h ↦ by simp only [lie_smul, map_smul, h]) hv'
          rintro _ ⟨l, b, hb, rfl⟩
          rw [sub_zero, sub_zero, lie_modeLie A, modeLieToZhuLinear_modeLie hgr ha,
            modeLieToZhuLinear_modeLie hgr hb, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Ring.lie_def,
            zhuMk_comm_of_mem_weight hgr ha b]
          obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
          rw [finsum_eq_sum_of_support_subset _ (s := range N) (fun j hj ↦ by
                rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge; apply hj; dsimp only
                rw [hN j (by omega), map_zero, smul_zero]),
            finsum_eq_sum_of_support_subset _ (s := range N) (fun j hj ↦ by
                rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge; apply hj; dsimp only
                rw [hN j (by omega), smul_zero]),
            map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_zsmul, map_zsmul, modeLieToZhuLinear_modeLie hgr (hgr.ncoeff_mem j ha hb),
            ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
        · rw [modeLieToZhuLinear_eq_zero_of_ne_zero hgr (by omega : 0 + d₂ ≠ 0)
              (lie_mem_modeLieWeight hgr hu' hv'),
            modeLieToZhuLinear_eq_zero_of_ne_zero hgr (by omega : d₂ ≠ 0) hv', lie_zero]
      · rw [modeLieToZhuLinear_eq_zero_of_ne_zero hgr (by omega : d₁ + d₂ ≠ 0)
            (lie_mem_modeLieWeight hgr hu' hv'),
          modeLieToZhuLinear_eq_zero_of_ne_zero hgr (by omega : d₁ ≠ 0) hu', zero_lie]
    exact hmem x.val y.val x.property y.property

/-- Evaluating `modeLieNonposToZhuHom hgr` on a degree-$0$ generator $a_{[k - 1]}$
($a \in V_{(k)}$) returns `zhuMk hgr a`. -/
theorem modeLieNonposToZhuHom_modeLie_of_eq (hgr : A.IsGradingRestricted L0 weight) {k : ℤ} {a : V}
    (ha : a ∈ weight k) :
    modeLieNonposToZhuHom hgr
      ⟨modeLie A (k - 1) a, mem_modeLieNonpos_of_mem_weight hgr le_rfl <| by
        simpa [show k - (k - 1) - 1 = 0 by omega] using modeLie_mem_modeLieWeight hgr ha (k - 1)⟩ =
      zhuMk hgr a := by
  change modeLieToZhuLinear hgr (modeLie A (k - 1) a) = zhuMk hgr a
  rw [modeLieToZhuLinear_modeLie hgr ha, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Evaluating `modeLieNonposToZhuHom hgr` on a negative-degree generator $a_{[n]}$ ($n \ge k$,
$a \in V_{(k)}$) returns $0$. -/
theorem modeLieNonposToZhuHom_modeLie_of_lt (hgr : A.IsGradingRestricted L0 weight) {k : ℤ} {a : V}
    (ha : a ∈ weight k) {n : ℤ} (hn : k ≤ n) :
    modeLieNonposToZhuHom hgr
      ⟨modeLie A n a, mem_modeLieNonpos_of_mem_weight hgr (by omega)
        (modeLie_mem_modeLieWeight hgr ha n)⟩ = 0 := by
  change modeLieToZhuLinear hgr (modeLie A n a) = 0
  rw [modeLieToZhuLinear_modeLie hgr ha, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- The vacuum mode $|0\rangle_{[-1]}$ maps to `1` under `modeLieNonposToZhuHom hgr`. -/
@[simp]
theorem modeLieNonposToZhuHom_vacuum (hgr : A.IsGradingRestricted L0 weight) :
    modeLieNonposToZhuHom hgr
      ⟨modeLie A (-1) A.vacuum, mem_modeLieNonpos_of_mem_weight hgr le_rfl <| by
        simpa using modeLie_mem_modeLieWeight hgr hgr.vacuum_mem (-1)⟩ = 1 := by
  simpa using modeLieNonposToZhuHom_modeLie_of_eq hgr hgr.vacuum_mem

end GradingAndTriangular

/-! ### 4. Nontriviality on $(\mathbb{C}, 0)$ -/

section Nontriviality

/-- The mode Lie algebra of the complex formal vertex algebra $(\mathbb{C}, 0)$ is nontrivial,
since $|0\rangle_{[-1]}$ maps to $1 \ne 0$ in `ZhuAlgebra`. -/
theorem nontrivial_modeLieAlgebra_zero_derivation_complex :
    Nontrivial (ModeLieAlgebra (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms) := by
  let A := (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms
  let hgr := FormalVertexAxioms.isGradingRestricted_zero_derivation_complex.1
  refine ⟨⟨modeLie A (-1) A.vacuum, 0, fun h0 ↦ ?_⟩⟩
  have h1 := congrArg (modeLieToZhuLinear hgr) h0
  rw [modeLieToZhuLinear_modeLie hgr hgr.vacuum_mem,
    ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), zhuMk_vacuum, map_zero] at h1
  have h2 := congrArg zhuAlgebraZeroDerivationComplexEquiv h1
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2

end Nontriviality

end VertexAlgebra

namespace TauCeti.FormalVertexAxioms
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
export VertexAlgebra (modeLoopAxioms modeLoopAxioms_def ModeLieAlgebra modeLie modeLie_def
  lieQuotientMk_tmul_T modeLieAlgebra_induction modeLie_translation modeLie_vacuum_of_ne
  lie_modeLie lie_modeLie_vacuum lie_vacuum_modeLie modeLieDegreeOp modeLieDegreeOp_modeLie
  modeLieWeight mem_modeLieWeight_iff modeLie_mem_modeLieWeight isInternal_modeLieWeight
  modeLieWeight_eq_span lie_mem_modeLieWeight modeLieDegreeOp_lie modeLiePos modeLieZero
  modeLieNeg modeLieNonpos mem_modeLiePos_of_mem_weight coe_modeLieZero
  mem_modeLieNeg_of_mem_weight mem_modeLieNonpos_of_mem_weight isCompl_modeLiePos_modeLieNonpos
  modeLieToZhuLinear modeLieToZhuLinear_modeLie modeLieToZhuLinear_eq_zero_of_ne_zero
  modeLieNonposToZhuHom modeLieNonposToZhuHom_modeLie_of_eq modeLieNonposToZhuHom_modeLie_of_lt
  modeLieNonposToZhuHom_vacuum nontrivial_modeLieAlgebra_zero_derivation_complex)
end TauCeti.FormalVertexAxioms

namespace TauCeti.FormalVertexModule
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
export VertexAlgebra (modeLieHom modeLieHom_modeLie)
end TauCeti.FormalVertexModule


