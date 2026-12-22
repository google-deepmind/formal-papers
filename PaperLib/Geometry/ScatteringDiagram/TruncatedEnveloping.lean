module

public import Mathlib.Algebra.Lie.Nilpotent
public import TauCeti.Algebra.HopfAlgebra.Dynkin
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation
public import TauCeti.Algebra.Lie.UniversalEnveloping.Derivation.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.HopfAlgebra
public import TauCeti.RingTheory.Nilpotent.Exp.Basic

import TauCeti.Algebra.Lie.LowerCentralSeries
import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.Equiv
import TauCeti.RingTheory.Nilpotent.Exp.Ideal

/-!
# Truncated Universal Enveloping Algebras and Basis-Free Faithfulness

For a Lie algebra $L$ over a commutative ring $R$, this module defines the augmentation ideal
$I_L = \ker(\varepsilon \colon U_R(L) \to R)$, the order-$N$ truncated universal enveloping
algebra $A_N(L) = U_R(L) / I_L^N$, the quotient homomorphism $\pi_N \colon U_R(L) \to A_N(L)$,
and the canonical Lie homomorphism $\pi_N \circ \iota \colon L \to A_N(L)$. It establishes the
iterated-bracket Dynkin operator formula on nonempty generator products fixed by a Lie derivation,
and over any commutative $\mathbb{Q}$-algebra $R$ (with no module-freeness assumption on $L$) proves
injectivity of $\iota \colon L \to U_R(L)$, basis-free faithfulness $\iota(L) \cap I_L^N = 0$, and
injectivity of $\pi_N \circ \iota$ whenever $N \ge 1$ and $\gamma_{N - 1}(L) = 0$ via the PBW
symmetrization degree-$1$ retraction and symmetric-group commutator contraction.

## Main declarations

* `TauCeti.envelopingAugIdeal`, `TauCeti.TruncatedEnveloping`, `TauCeti.truncatedEnvelopingMk`,
  `TauCeti.truncatedEnvelopingFactor`, `TauCeti.truncatedEnvelopingLieHom`,
  `TauCeti.truncatedEnvelopingLift`, `TauCeti.truncatedAugIdeal`: augmentation powers, truncated
  enveloping quotients, transition maps, universal quotient lifts, and nilpotent augmentation
  images.
* `TauCeti.foldLeftLie`, `TauCeti.dynkinOperator_envelopingDerivation_prod_cons`: left-nested Lie
  brackets and evaluation of the Dynkin operator of a lifted Lie derivation on generator products.
* `TauCeti.enveloping_ι_injective`, `TauCeti.range_ι_inf_envelopingAugIdeal_pow_eq_bot`,
  `TauCeti.truncatedEnvelopingLieHom_injective`: basis-free injectivity of $\iota$ and of
  $\pi_N \circ \iota$ when $\gamma_{N - 1}(L) = 0$.
-/

@[expose] public section

open scoped Pointwise DirectSum

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

section TruncatedEnveloping

variable (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]

/-- The augmentation ideal $I_L = \ker(\varepsilon \colon U_R(L) \to R)$ of `U_R(L)`. -/
noncomputable def envelopingAugIdeal : Ideal (UniversalEnvelopingAlgebra R L) :=
  (HopfIdeal.augmentation R (UniversalEnvelopingAlgebra R L)).toIdeal

/-- Definitional expansion of `TauCeti.envelopingAugIdeal`. -/
theorem envelopingAugIdeal_def :
    envelopingAugIdeal R L = (HopfIdeal.augmentation R (UniversalEnvelopingAlgebra R L)).toIdeal :=
  rfl

/-- The augmentation ideal of `UniversalEnvelopingAlgebra R L` is two-sided. -/
instance instIsTwoSidedEnvelopingAugIdeal : (envelopingAugIdeal R L).IsTwoSided := by
  rw [envelopingAugIdeal_def]; infer_instance

/-- Membership in `envelopingAugIdeal R L` holds iff the Hopf counit vanishes. -/
@[simp, grind =]
theorem mem_envelopingAugIdeal_iff {u : UniversalEnvelopingAlgebra R L} :
    u ∈ envelopingAugIdeal R L ↔ Coalgebra.counit (R := R) u = 0 := by
  rw [envelopingAugIdeal_def, HopfIdeal.mem_toIdeal, HopfIdeal.mem_augmentation]

/-- Canonical Lie generators belong to `envelopingAugIdeal R L`. -/
theorem ι_mem_envelopingAugIdeal (x : L) :
    UniversalEnvelopingAlgebra.ι R x ∈ envelopingAugIdeal R L :=
  UniversalEnvelopingAlgebra.ι_mem_augmentation R L x

/-- The order-`N` truncated universal enveloping algebra $A_N(L) = U_R(L) / I_L^N$. -/
def TruncatedEnveloping (N : ℕ) : Type (max u v) :=
  UniversalEnvelopingAlgebra R L ⧸ (envelopingAugIdeal R L) ^ N

/-- Quotient ring structure on `TauCeti.TruncatedEnveloping R L N`. -/
noncomputable instance instRingTruncatedEnveloping (N : ℕ) : Ring (TruncatedEnveloping R L N) :=
  inferInstanceAs (Ring (UniversalEnvelopingAlgebra R L ⧸ (envelopingAugIdeal R L) ^ N))

/-- Default zero element on `TauCeti.TruncatedEnveloping R L N`. -/
noncomputable instance instInhabitedTruncatedEnveloping (N : ℕ) :
    Inhabited (TruncatedEnveloping R L N) := ⟨0⟩

/-- Quotient `R`-algebra structure on `TauCeti.TruncatedEnveloping R L N`. -/
noncomputable instance instAlgebraTruncatedEnveloping (N : ℕ) :
    Algebra R (TruncatedEnveloping R L N) :=
  inferInstanceAs (Algebra R (UniversalEnvelopingAlgebra R L ⧸ (envelopingAugIdeal R L) ^ N))

/-- The quotient `R`-algebra homomorphism $\pi_N \colon U_R(L) \to A_N(L)$. -/
noncomputable def truncatedEnvelopingMk (N : ℕ) :
    UniversalEnvelopingAlgebra R L →ₐ[R] TruncatedEnveloping R L N :=
  Ideal.Quotient.mkₐ R ((envelopingAugIdeal R L) ^ N)

/-- Definitional expansion of `TauCeti.truncatedEnvelopingMk`. -/
theorem truncatedEnvelopingMk_def (N : ℕ) :
    truncatedEnvelopingMk R L N = Ideal.Quotient.mkₐ R ((envelopingAugIdeal R L) ^ N) := rfl

/-- Surjectivity of `TauCeti.truncatedEnvelopingMk`. -/
theorem truncatedEnvelopingMk_surjective (N : ℕ) :
    Function.Surjective (truncatedEnvelopingMk R L N) := Ideal.Quotient.mk_surjective

/-- Kernel characterization of `truncatedEnvelopingMk R L N` as `(envelopingAugIdeal R L) ^ N`. -/
@[simp, grind =]
theorem truncatedEnvelopingMk_eq_zero_iff {N : ℕ} {u : UniversalEnvelopingAlgebra R L} :
    truncatedEnvelopingMk R L N u = 0 ↔ u ∈ (envelopingAugIdeal R L) ^ N :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Transition `R`-algebra homomorphism $A_{N'}(L) \to A_N(L)$ for $N \le N'$. -/
noncomputable def truncatedEnvelopingFactor {N N' : ℕ} (h : N ≤ N') :
    TruncatedEnveloping R L N' →ₐ[R] TruncatedEnveloping R L N :=
  Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h)

/-- Definitional expansion of `TauCeti.truncatedEnvelopingFactor`. -/
theorem truncatedEnvelopingFactor_def {N N' : ℕ} (h : N ≤ N') :
    truncatedEnvelopingFactor R L h = Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h) := rfl

/-- Evaluating `truncatedEnvelopingFactor` on a quotient class lowers the truncation order. -/
@[simp, grind =]
theorem truncatedEnvelopingFactor_mk {N N' : ℕ} (h : N ≤ N') (u : UniversalEnvelopingAlgebra R L) :
    truncatedEnvelopingFactor R L h (truncatedEnvelopingMk R L N' u) =
      truncatedEnvelopingMk R L N u := rfl

/-- The canonical Lie `R`-algebra homomorphism $\pi_N \circ \iota \colon L \to A_N(L)$. -/
noncomputable def truncatedEnvelopingLieHom (N : ℕ) : L →ₗ⁅R⁆ TruncatedEnveloping R L N :=
  (truncatedEnvelopingMk R L N).toLieHom.comp (UniversalEnvelopingAlgebra.ι R)

/-- Definitional expansion of `TauCeti.truncatedEnvelopingLieHom`. -/
theorem truncatedEnvelopingLieHom_def (N : ℕ) :
    truncatedEnvelopingLieHom R L N =
      (truncatedEnvelopingMk R L N).toLieHom.comp (UniversalEnvelopingAlgebra.ι R) := rfl

/-- Evaluation of `TauCeti.truncatedEnvelopingLieHom` on `x : L`. -/
theorem truncatedEnvelopingLieHom_apply (N : ℕ) (x : L) :
    truncatedEnvelopingLieHom R L N x =
      truncatedEnvelopingMk R L N (UniversalEnvelopingAlgebra.ι R x) := rfl

/-- Universal quotient lift from `TruncatedEnveloping R L N` for an `R`-algebra homomorphism
vanishing on `(envelopingAugIdeal R L) ^ N`. -/
noncomputable def truncatedEnvelopingLift {A : Type w} [Ring A] [Algebra R A] {N : ℕ}
    (φ : UniversalEnvelopingAlgebra R L →ₐ[R] A)
    (hφ : (envelopingAugIdeal R L) ^ N ≤ RingHom.ker φ.toRingHom) :
    TruncatedEnveloping R L N →ₐ[R] A :=
  Ideal.Quotient.liftₐ ((envelopingAugIdeal R L) ^ N) φ fun _ hu ↦ hφ hu

/-- Evaluating `truncatedEnvelopingLift` on a quotient class recovers the lifted homomorphism. -/
@[simp, grind =]
theorem truncatedEnvelopingLift_mk {A : Type w} [Ring A] [Algebra R A] {N : ℕ}
    (φ : UniversalEnvelopingAlgebra R L →ₐ[R] A)
    (hφ : (envelopingAugIdeal R L) ^ N ≤ RingHom.ker φ.toRingHom)
    (u : UniversalEnvelopingAlgebra R L) :
    truncatedEnvelopingLift R L φ hφ (truncatedEnvelopingMk R L N u) = φ u := rfl

/-- Evaluating `truncatedEnvelopingLift` on `truncatedEnvelopingLieHom` recovers `φ ∘ ι`. -/
@[simp, grind =]
theorem truncatedEnvelopingLift_lieHom {A : Type w} [Ring A] [Algebra R A] {N : ℕ}
    (φ : UniversalEnvelopingAlgebra R L →ₐ[R] A)
    (hφ : (envelopingAugIdeal R L) ^ N ≤ RingHom.ker φ.toRingHom) (x : L) :
    truncatedEnvelopingLift R L φ hφ (truncatedEnvelopingLieHom R L N x) =
      φ (UniversalEnvelopingAlgebra.ι R x) := rfl

/-- Transition maps `truncatedEnvelopingFactor` commute with `truncatedEnvelopingLieHom`. -/
@[simp, grind =]
theorem truncatedEnvelopingFactor_lieHom {N N' : ℕ} (h : N ≤ N') (x : L) :
    truncatedEnvelopingFactor R L h (truncatedEnvelopingLieHom R L N' x) =
      truncatedEnvelopingLieHom R L N x := rfl

/-- Every image `truncatedEnvelopingLieHom R L N x` has $N$-th power zero. -/
theorem pow_truncatedEnvelopingLieHom_eq_zero (N : ℕ) (x : L) :
    (truncatedEnvelopingLieHom R L N x) ^ N = 0 := by
  rw [truncatedEnvelopingLieHom_apply, ← map_pow, truncatedEnvelopingMk_eq_zero_iff]
  exact Ideal.pow_mem_pow (ι_mem_envelopingAugIdeal R L x) N

/-- Every image `truncatedEnvelopingLieHom R L N x` is nilpotent in `TruncatedEnveloping R L N`. -/
theorem isNilpotent_truncatedEnvelopingLieHom (N : ℕ) (x : L) :
    IsNilpotent (truncatedEnvelopingLieHom R L N x) :=
  ⟨N, pow_truncatedEnvelopingLieHom_eq_zero R L N x⟩

/-- The image $\bar{I}_N(L)$ of the augmentation ideal inside `TruncatedEnveloping R L N`. -/
noncomputable def truncatedAugIdeal (N : ℕ) : Ideal (TruncatedEnveloping R L N) :=
  (envelopingAugIdeal R L).map (truncatedEnvelopingMk R L N).toRingHom

/-- Definitional expansion of `TauCeti.truncatedAugIdeal`. -/
theorem truncatedAugIdeal_def (N : ℕ) :
    truncatedAugIdeal R L N =
      (envelopingAugIdeal R L).map (truncatedEnvelopingMk R L N).toRingHom := rfl

/-- `TauCeti.truncatedAugIdeal R L N` is a two-sided ideal of `TruncatedEnveloping R L N`. -/
instance instIsTwoSidedTruncatedAugIdeal (N : ℕ) : (truncatedAugIdeal R L N).IsTwoSided := by
  have : RingHomSurjective (truncatedEnvelopingMk R L N).toRingHom :=
    ⟨truncatedEnvelopingMk_surjective R L N⟩
  rw [truncatedAugIdeal_def]; infer_instance

/-- Every canonical Lie image lies in `TauCeti.truncatedAugIdeal R L N`. -/
theorem truncatedEnvelopingLieHom_mem_truncatedAugIdeal (N : ℕ) (x : L) :
    truncatedEnvelopingLieHom R L N x ∈ truncatedAugIdeal R L N :=
  Ideal.mem_map_of_mem _ (ι_mem_envelopingAugIdeal R L x)

/-- The $N$-th power of `TauCeti.truncatedAugIdeal R L N` vanishes. -/
theorem truncatedAugIdeal_pow_eq_bot (N : ℕ) : (truncatedAugIdeal R L N) ^ N = ⊥ := by
  have hle : ∀ k : ℕ, (truncatedAugIdeal R L N) ^ k ≤
      ((envelopingAugIdeal R L) ^ k).map (truncatedEnvelopingMk R L N).toRingHom := fun k ↦ by
    let f := (truncatedEnvelopingMk R L N).toRingHom
    have : RingHomSurjective f := ⟨truncatedEnvelopingMk_surjective R L N⟩
    induction k with
    | zero =>
      rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, Ideal.map_top]
    | succ k ih =>
      rw [Submodule.pow_succ, Submodule.pow_succ]
      refine (Ideal.mul_mono_left ih).trans (Ideal.mul_le.mpr fun a ha b hb ↦ ?_)
      rw [Ideal.map_eq_submodule_map] at ha
      rw [truncatedAugIdeal_def, Ideal.map_eq_submodule_map] at hb
      obtain ⟨u, hu, rfl⟩ := ha; obtain ⟨v, hv, rfl⟩ := hb
      rw [RingHom.coe_toSemilinearMap, ← map_mul]
      exact Ideal.mem_map_of_mem f (Ideal.mul_mem_mul hu hv)
  refine eq_bot_iff.mpr ((hle N).trans (Ideal.map_le_iff_le_comap.mpr fun u hu ↦ ?_))
  rwa [Ideal.mem_comap, Ideal.mem_bot, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    truncatedEnvelopingMk_eq_zero_iff]

/-- Every element of `TauCeti.truncatedAugIdeal R L N` has $N$-th power zero. -/
theorem pow_eq_zero_of_mem_truncatedAugIdeal {N : ℕ} {a : TruncatedEnveloping R L N}
    (ha : a ∈ truncatedAugIdeal R L N) : a ^ N = 0 := by
  have hmem := Ideal.pow_mem_pow ha N
  rwa [truncatedAugIdeal_pow_eq_bot R L N, Ideal.mem_bot] at hmem

end TruncatedEnveloping

section TruncatedEnvelopingRatAlgebra

variable (R : Type u) [CommRing R] [Algebra ℚ R] (L : Type v) [LieRing L] [LieAlgebra R L]

/-- Compatible `ℚ`-algebra structure on `TruncatedEnveloping R L N` over a `ℚ`-algebra `R`. -/
noncomputable instance (priority := 900) instAlgebraRatTruncatedEnveloping (N : ℕ) :
    Algebra ℚ (TruncatedEnveloping R L N) :=
  Algebra.compHom (TruncatedEnveloping R L N) (algebraMap ℚ R)

/-- Scalar tower `ℚ → R → TruncatedEnveloping R L N` over a `ℚ`-algebra `R`. -/
instance (priority := 900) instIsScalarTowerRatTruncatedEnveloping (N : ℕ) :
    IsScalarTower ℚ R (TruncatedEnveloping R L N) := IsScalarTower.rat

/-- The product of exponentials of two Lie images in `TruncatedEnveloping R L N` differs from `1`
by an element whose $N$-th power vanishes. -/
theorem pow_exp_mul_exp_sub_one_truncatedEnvelopingLieHom (N : ℕ) (x y : L) :
    (IsNilpotent.exp (truncatedEnvelopingLieHom R L N x) *
        IsNilpotent.exp (truncatedEnvelopingLieHom R L N y) - 1) ^ N = 0 :=
  pow_eq_zero_of_mem_truncatedAugIdeal R L
    ((truncatedAugIdeal R L N).exp_mul_exp_sub_one_mem
      (truncatedEnvelopingLieHom_mem_truncatedAugIdeal R L N x)
      (truncatedEnvelopingLieHom_mem_truncatedAugIdeal R L N y)
      (isNilpotent_truncatedEnvelopingLieHom R L N x)
      (isNilpotent_truncatedEnvelopingLieHom R L N y))

/-- Unipotency of `exp (π_N (ι x)) * exp (π_N (ι y))` in `TruncatedEnveloping R L N`. -/
theorem isNilpotent_exp_mul_exp_sub_one_truncatedEnvelopingLieHom (N : ℕ) (x y : L) :
    IsNilpotent (IsNilpotent.exp (truncatedEnvelopingLieHom R L N x) *
      IsNilpotent.exp (truncatedEnvelopingLieHom R L N y) - 1) :=
  ⟨N, pow_exp_mul_exp_sub_one_truncatedEnvelopingLieHom R L N x y⟩

end TruncatedEnvelopingRatAlgebra

section DynkinIteratedBrackets

/-- Left-nested Lie bracket `⁅⋯⁅y₀, y₁⁆, …, y_k⁆` along a list of elements in a Lie ring. -/
def foldLeftLie {L : Type v} [LieRing L] (y₀ : L) : List L → L
  | [] => y₀
  | y :: ys => foldLeftLie ⁅y₀, y⁆ ys

/-- Definitional equation for `TauCeti.foldLeftLie`. -/
theorem foldLeftLie_def {L : Type v} [LieRing L] (y₀ : L) (ys : List L) :
    foldLeftLie y₀ ys = match ys with | [] => y₀ | y :: ys' => foldLeftLie ⁅y₀, y⁆ ys' := by
  cases ys <;> rfl

/-- Base case of `foldLeftLie` on the empty list. -/
@[simp, grind =] theorem foldLeftLie_nil {L : Type v} [LieRing L] (y₀ : L) :
    foldLeftLie y₀ [] = y₀ := rfl

/-- Recursive step of `foldLeftLie` on a nonempty list `y :: ys`. -/
@[simp, grind =] theorem foldLeftLie_cons {L : Type v} [LieRing L] (y₀ y : L) (ys : List L) :
    foldLeftLie y₀ (y :: ys) = foldLeftLie ⁅y₀, y⁆ ys := rfl

/-- Appending a single element to `foldLeftLie` brackets on the right. -/
@[simp, grind =]
theorem foldLeftLie_append_singleton {L : Type v} [LieRing L] (y₀ : L) (ys : List L) (z : L) :
    foldLeftLie y₀ (ys ++ [z]) = ⁅foldLeftLie y₀ ys, z⁆ := by
  induction ys generalizing y₀ with
  | nil => rfl
  | cons y ys ih => exact ih ⁅y₀, y⁆

/-- On any nonempty product $\iota(y_0)\iota(y_1)\cdots\iota(y_k)$ of generators fixed by a Lie
derivation $D$, the Dynkin operator $S \star \widetilde{D}$ evaluates to $\iota$ of the
$k$-fold left-nested bracket $[\cdots[y_0, y_1], \dots, y_k]$. -/
theorem dynkinOperator_envelopingDerivation_prod_cons {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] (D : LieDerivation R L L) (y₀ : L) (ys : List L)
    (hy₀ : D y₀ = y₀) (hys : ∀ y ∈ ys, D y = y) :
    HopfAlgebra.dynkinOperator (UniversalEnvelopingAlgebra.envelopingDerivation R L D)
        (((y₀ :: ys).map (UniversalEnvelopingAlgebra.ι R)).prod) =
      UniversalEnvelopingAlgebra.ι R (foldLeftLie y₀ ys) := by
  let ιL := UniversalEnvelopingAlgebra.ι R (L := L)
  have hprim : ∀ x : L, Bialgebra.IsPrimitiveElem R (ιL x) := fun x ↦
    ⟨UniversalEnvelopingAlgebra.counit_ι R L x, by
      rw [UniversalEnvelopingAlgebra.comul_ι]; exact add_comm _ _⟩
  induction ys using List.reverseRecOn with
  | nil =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      foldLeftLie_nil]
    rw [HopfAlgebra.dynkinOperator_of_isPrimitiveElem _ (hprim y₀),
      UniversalEnvelopingAlgebra.envelopingDerivation_ι, hy₀]
  | append_singleton ys z ih =>
    have hcounit : Coalgebra.counit (R := R) (((y₀ :: ys).map ιL).prod) = 0 := by
      simp only [List.map_cons, List.prod_cons, Bialgebra.counit_mul]
      rw [UniversalEnvelopingAlgebra.counit_ι, zero_mul]
    rw [show ((y₀ :: (ys ++ [z])).map ιL).prod = ((y₀ :: ys).map ιL).prod * ιL z by
        simp [List.prod_append, mul_assoc],
      HopfAlgebra.dynkinOperator_mul_primitive _ _ (hprim z),
      ih (fun y hy ↦ hys y (List.mem_append_left _ hy)),
      hcounit, zero_smul, add_zero, foldLeftLie_append_singleton, LieHom.map_lie,
      LieRing.of_associative_ring_bracket]

end DynkinIteratedBrackets

section BasisFreeFaithfulness

variable (R : Type) [CommRing R] [Algebra ℚ R] (L : Type v) [LieRing L] [LieAlgebra R L]

private noncomputable def pbwLieProj : UniversalEnvelopingAlgebra R L →ₗ[R] L :=
  (SymmetricAlgebra.homogeneousSubmoduleOneEquiv R L).toLinearMap.comp
    ((DirectSum.component R ℕ (fun n ↦ ↥(SymmetricAlgebra.homogeneousSubmodule R L n)) 1).comp
      ((DirectSum.decomposeLinearEquiv (SymmetricAlgebra.homogeneousSubmodule R L)).toLinearMap.comp
        (UniversalEnvelopingAlgebra.pbwSymmetrizationEquiv R L).symm.toLinearMap))

private theorem pbwLieProj_ι (x : L) :
    pbwLieProj R L (UniversalEnvelopingAlgebra.ι R x) = x := by
  have hsym :
      UniversalEnvelopingAlgebra.pbwSymmetrizationEquiv R L (SymmetricAlgebra.ι R L x) =
        UniversalEnvelopingAlgebra.ι R x := by simp
  have hmem := SymmetricAlgebra.ι_mem_homogeneousSubmodule R L x
  dsimp only [pbwLieProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [(UniversalEnvelopingAlgebra.pbwSymmetrizationEquiv R L).symm_apply_eq.mpr hsym.symm,
    DirectSum.decomposeLinearEquiv_apply]
  have hcomp :
      DirectSum.component R ℕ (fun n ↦ ↥(SymmetricAlgebra.homogeneousSubmodule R L n)) 1
          (DirectSum.decompose (SymmetricAlgebra.homogeneousSubmodule R L)
            (SymmetricAlgebra.ι R L x)) =
        ⟨SymmetricAlgebra.ι R L x, hmem⟩ :=
    Subtype.ext (DirectSum.decompose_of_mem_same (SymmetricAlgebra.homogeneousSubmodule R L) hmem)
  rw [hcomp]
  exact SymmetricAlgebra.ι_injective R L
    (SymmetricAlgebra.ι_homogeneousSubmoduleOneEquiv_apply R L ⟨SymmetricAlgebra.ι R L x, hmem⟩)

/-- Over any commutative `ℚ`-algebra `R` (in `Type`, including `ℚ`), the canonical Lie homomorphism
`UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L` is injective without any
module-freeness assumption on `L`. -/
theorem enveloping_ι_injective :
    Function.Injective (UniversalEnvelopingAlgebra.ι R (L := L)) :=
  Function.LeftInverse.injective (pbwLieProj_ι R L)

private theorem pbwLieProj_symm_prod_eq_zero {d : ℕ} (hd : d ≠ 1) (x : Fin d → L) :
    pbwLieProj R L
      (algebraMap ℚ R (d.factorial : ℚ)⁻¹ • ∑ σ : Equiv.Perm (Fin d),
        (List.ofFn fun j ↦ UniversalEnvelopingAlgebra.ι R (x (σ j))).prod) = 0 := by
  rw [← UniversalEnvelopingAlgebra.pbwSymmetrizationEquiv_prod_ι R L d x]
  have hmem : (∏ j : Fin d, SymmetricAlgebra.ι R L (x j)) ∈
      SymmetricAlgebra.homogeneousSubmodule R L d := by
    have hlist : ((List.ofFn x).map (SymmetricAlgebra.ι R L)).prod =
        ∏ j : Fin d, SymmetricAlgebra.ι R L (x j) := by rw [List.map_ofFn, List.prod_ofFn]; rfl
    rw [← hlist]
    simpa [List.length_ofFn] using
      SymmetricAlgebra.prod_map_ι_mem_homogeneousSubmodule R L (List.ofFn x)
  dsimp only [pbwLieProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.symm_apply_apply, DirectSum.decomposeLinearEquiv_apply]
  have hcomp :
      DirectSum.component R ℕ (fun n ↦ ↥(SymmetricAlgebra.homogeneousSubmodule R L n)) 1
          (DirectSum.decompose (SymmetricAlgebra.homogeneousSubmodule R L)
            (∏ j : Fin d, SymmetricAlgebra.ι R L (x j))) = 0 :=
    Subtype.ext (DirectSum.decompose_of_mem_ne (SymmetricAlgebra.homogeneousSubmodule R L) hmem hd)
  rw [hcomp, map_zero]

private theorem exists_contracted_weighted {R₀ : Type u} [CommRing R₀] {L₀ : Type v}
    [LieRing L₀] [LieAlgebra R₀ L₀] :
    ∀ {m : ℕ} (x : Fin (m + 2) → L₀ × ℕ)
      (_hx : ∀ i, 1 ≤ (x i).2 ∧ (x i).1 ∈ LieModule.lowerCentralSeries R₀ L₀ L₀ ((x i).2 - 1))
      (j : Fin (m + 1)),
      ∃ y : Fin (m + 1) → L₀ × ℕ, (∑ i, (y i).2 = ∑ i, (x i).2) ∧
        (∀ i, 1 ≤ (y i).2 ∧ (y i).1 ∈ LieModule.lowerCentralSeries R₀ L₀ L₀ ((y i).2 - 1)) ∧
        (List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι R₀ (x i).1).prod -
          (List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι R₀
            (x (Equiv.swap j.castSucc j.succ i)).1).prod =
          (List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι R₀ (y i).1).prod
  | 0, x, hx, j => by
    fin_cases j
    refine ⟨fun _ ↦ (⁅(x 0).1, (x 1).1⁆, (x 0).2 + (x 1).2), by simp [Fin.sum_univ_two],
      fun _ ↦ ?_, ?_⟩
    · have h0 := hx 0; have h1 := hx 1; have := h0.1; have := h1.1
      refine ⟨by dsimp only; omega, ?_⟩
      simpa only [show (x 0).2 - 1 + ((x 1).2 - 1) + 1 = (x 0).2 + (x 1).2 - 1 by omega] using
        TauCeti.lie_lowerCentralSeries_le L₀ _ _ (LieSubmodule.lie_mem_lie h0.2 h1.2)
    · simp only [Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one, List.ofFn_succ,
        List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Equiv.swap_apply_left,
        Equiv.swap_apply_right, LieHom.map_lie, LieRing.of_associative_ring_bracket]
  | m + 1, x, hx, j => by
    let ιU := UniversalEnvelopingAlgebra.ι R₀ (L := L₀)
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · let y : Fin (m + 2) → L₀ × ℕ :=
        Fin.cons (⁅(x 0).1, (x 1).1⁆, (x 0).2 + (x 1).2) (fun i : Fin (m + 1) ↦ x i.succ.succ)
      refine ⟨y, ?_, ?_, ?_⟩
      · simp only [y, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one,
          add_assoc]
      · intro i
        refine Fin.cases ?_ (fun i' ↦ hx i'.succ.succ) i
        have h0 := hx 0; have h1 := hx 1; have := h0.1; have := h1.1
        simp only [y, Fin.cons_zero]
        refine ⟨by omega, ?_⟩
        simpa only [show (x 0).2 - 1 + ((x 1).2 - 1) + 1 = (x 0).2 + (x 1).2 - 1 by omega] using
          TauCeti.lie_lowerCentralSeries_le L₀ _ _ (LieSubmodule.lie_mem_lie h0.2 h1.2)
      · have htail :
            (List.ofFn fun i : Fin (m + 1) ↦
                ιU (x ((Equiv.swap (0 : Fin (m + 3)) 1) i.succ.succ)).1).prod =
              (List.ofFn fun i : Fin (m + 1) ↦ ιU (x i.succ.succ).1).prod := by
          refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
          have hi0 : i.succ.succ ≠ (0 : Fin (m + 3)) := Fin.succ_ne_zero _
          have hi1 : i.succ.succ ≠ (1 : Fin (m + 3)) := fun h ↦
            Fin.succ_ne_zero i (Fin.succ_injective _ h)
          rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
        have hlhs1 : (List.ofFn fun i : Fin (m + 3) ↦ ιU (x i).1).prod =
            ιU (x 0).1 * ιU (x 1).1 *
              (List.ofFn fun i : Fin (m + 1) ↦ ιU (x i.succ.succ).1).prod := by
          rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, mul_assoc]; rfl
        have hlhs2 :
            (List.ofFn fun i : Fin (m + 3) ↦
                ιU (x (Equiv.swap (0 : Fin (m + 2)).castSucc (0 : Fin (m + 2)).succ i)).1).prod =
              ιU (x 1).1 * ιU (x 0).1 *
                (List.ofFn fun i : Fin (m + 1) ↦ ιU (x i.succ.succ).1).prod := by
          rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, List.ofFn_succ, List.prod_cons,
            List.ofFn_succ, List.prod_cons, Fin.succ_zero_eq_one, Equiv.swap_apply_left,
            Equiv.swap_apply_right, htail, mul_assoc]
        have hrhs : (List.ofFn fun i : Fin (m + 2) ↦ ιU (y i).1).prod =
            (ιU (x 0).1 * ιU (x 1).1 - ιU (x 1).1 * ιU (x 0).1) *
              (List.ofFn fun i : Fin (m + 1) ↦ ιU (x i.succ.succ).1).prod := by
          rw [List.ofFn_succ, List.prod_cons]
          simp only [y, Fin.cons_zero, Fin.cons_succ, LieHom.map_lie,
            LieRing.of_associative_ring_bracket]
        rw [hlhs1, hlhs2, hrhs, sub_mul]
    · obtain ⟨y', hsum, hy'_mem, hy'_eq⟩ :=
        exists_contracted_weighted (fun i : Fin (m + 2) ↦ x i.succ) (fun i ↦ hx i.succ) k
      let y : Fin (m + 2) → L₀ × ℕ := Fin.cons (x 0) y'
      refine ⟨y, by simp [y, Fin.sum_univ_succ, hsum], fun i ↦ Fin.cases (hx 0) hy'_mem i, ?_⟩
      have h0 : Equiv.swap k.succ.castSucc k.succ.succ (0 : Fin (m + 3)) = 0 := by
        rw [Fin.castSucc_succ]
        exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
      have hsucc : ∀ i : Fin (m + 2), Equiv.swap k.succ.castSucc k.succ.succ i.succ =
          (Equiv.swap k.castSucc k.succ i).succ := fun i ↦ by
        rw [Fin.castSucc_succ]
        by_cases hik : i = k.castSucc
        · subst hik; simp
        · by_cases hik' : i = k.succ
          · subst hik'; simp
          · rw [Equiv.swap_apply_of_ne_of_ne hik hik',
              Equiv.swap_apply_of_ne_of_ne (Fin.succ_inj.not.mpr hik) (Fin.succ_inj.not.mpr hik')]
      have hlhs1 : (List.ofFn fun i : Fin (m + 3) ↦ ιU (x i).1).prod =
          ιU (x 0).1 * (List.ofFn fun i : Fin (m + 2) ↦ ιU (x i.succ).1).prod := by
        rw [List.ofFn_succ, List.prod_cons]
      have hlhs2 :
          (List.ofFn fun i : Fin (m + 3) ↦
              ιU (x (Equiv.swap k.succ.castSucc k.succ.succ i)).1).prod =
            ιU (x 0).1 * (List.ofFn fun i : Fin (m + 2) ↦
              ιU (x ((Equiv.swap k.castSucc k.succ i).succ)).1).prod := by
        rw [List.ofFn_succ, List.prod_cons, h0]
        exact congrArg (ιU (x 0).1 * ·) (congrArg List.prod (congrArg List.ofFn
          (funext fun i ↦ by rw [hsucc i])))
      have hrhs : (List.ofFn fun i : Fin (m + 2) ↦ ιU (y i).1).prod =
          ιU (x 0).1 * (List.ofFn fun i : Fin (m + 1) ↦ ιU (y' i).1).prod := by
        rw [List.ofFn_succ, List.prod_cons]; rfl
      rw [hlhs1, hlhs2, ← mul_sub, hy'_eq, hrhs]

private theorem linearProj_weighted_perm_sub_mem {R₀ : Type u} [CommRing R₀] {L₀ : Type v}
    [LieRing L₀] [LieAlgebra R₀ L₀] (f : UniversalEnvelopingAlgebra R₀ L₀ →ₗ[R₀] L₀) {m W : ℕ}
    (ih : ∀ z : Fin (m + 1) → L₀ × ℕ, (∑ i, (z i).2 = W) →
      (∀ i, 1 ≤ (z i).2 ∧ (z i).1 ∈ LieModule.lowerCentralSeries R₀ L₀ L₀ ((z i).2 - 1)) →
      f ((List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι R₀ (z i).1).prod) ∈
        LieModule.lowerCentralSeries R₀ L₀ L₀ (W - 1))
    (x : Fin (m + 2) → L₀ × ℕ) (hW : ∑ i, (x i).2 = W)
    (hx : ∀ i, 1 ≤ (x i).2 ∧ (x i).1 ∈ LieModule.lowerCentralSeries R₀ L₀ L₀ ((x i).2 - 1))
    (σ : Equiv.Perm (Fin (m + 2))) :
    f ((List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι R₀ (x i).1).prod) -
      f ((List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι R₀ (x (σ i)).1).prod) ∈
        LieModule.lowerCentralSeries R₀ L₀ L₀ (W - 1) := by
  have hmem : σ ∈ Submonoid.closure
      (Set.range fun j : Fin (m + 1) ↦ Equiv.swap j.castSucc j.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hmem using Submonoid.closure_induction generalizing x with
  | mem τ hτ =>
    obtain ⟨j, rfl⟩ := hτ
    obtain ⟨y, hsum, hy_mem, hy_eq⟩ := exists_contracted_weighted x hx j
    rw [← map_sub, hy_eq]
    exact ih y (hsum.trans hW) hy_mem
  | one => simp
  | mul τ₁ τ₂ _ _ ih₁ ih₂ =>
    have hsplit :
        f ((List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι R₀ (x i).1).prod) -
          f ((List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι R₀ (x ((τ₁ * τ₂) i)).1).prod) =
        (f ((List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι R₀ (x i).1).prod) -
          f ((List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι R₀ (x (τ₁ i)).1).prod)) +
        (f ((List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι R₀ (x (τ₁ i)).1).prod) -
          f ((List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι R₀ (x (τ₁ (τ₂ i))).1).prod)) := by
      simp [Equiv.Perm.mul_apply]
    rw [hsplit]
    refine add_mem (ih₁ x hW hx) (ih₂ (fun i ↦ x (τ₁ i)) ?_ fun i ↦ hx (τ₁ i))
    rw [Equiv.Perm.sum_comp τ₁ Finset.univ (fun i ↦ (x i).2) (by simp), hW]

private theorem pbwLieProj_weighted_prod_mem :
    ∀ (k W : ℕ) (x : Fin (k + 1) → L × ℕ), (∑ i, (x i).2 = W) →
      (∀ i, 1 ≤ (x i).2 ∧ (x i).1 ∈ LieModule.lowerCentralSeries R L L ((x i).2 - 1)) →
      pbwLieProj R L ((List.ofFn fun j ↦ UniversalEnvelopingAlgebra.ι R (x j).1).prod) ∈
        LieModule.lowerCentralSeries R L L (W - 1)
  | 0, W, x, hW, hx => by
    have hW0 : (x 0).2 = W := by simpa using hW
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      pbwLieProj_ι]
    simpa only [hW0] using (hx 0).2
  | m + 1, W, x, hW, hx => by
    let p := (List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι R (x i).1).prod
    have havg : pbwLieProj R L p = algebraMap ℚ R ((m + 2).factorial : ℚ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin (m + 2)),
          (pbwLieProj R L p - pbwLieProj R L
            ((List.ofFn fun i ↦ UniversalEnvelopingAlgebra.ι R (x (σ i)).1).prod)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, ← map_sum, smul_sub, ← LinearMap.map_smul,
        pbwLieProj_symm_prod_eq_zero R L (by omega : m + 2 ≠ 1) (fun i ↦ (x i).1), sub_zero,
        ← Nat.cast_smul_eq_nsmul R, ← map_natCast (algebraMap ℚ R), smul_smul, ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), map_one, one_smul]
    rw [havg]
    exact Submodule.smul_mem _ _ (sum_mem fun σ _ ↦
      linearProj_weighted_perm_sub_mem (pbwLieProj R L)
        (pbwLieProj_weighted_prod_mem m W) x hW hx σ)

private theorem pbwLieProj_list_prod_mem_lowerCentralSeries {ys : List L} (hys : ys ≠ []) :
    pbwLieProj R L ((ys.map (UniversalEnvelopingAlgebra.ι R)).prod) ∈
      LieModule.lowerCentralSeries R L L (ys.length - 1) := by
  cases ys with
  | nil => contradiction
  | cons y₀ ys' =>
    let x : Fin (ys'.length + 1) → L × ℕ := fun i ↦ ((y₀ :: ys')[i.val], 1)
    have hfn : (List.ofFn fun i : Fin (ys'.length + 1) ↦ (y₀ :: ys')[i.val]) = y₀ :: ys' :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp
    have hprod : ((y₀ :: ys').map (UniversalEnvelopingAlgebra.ι R)).prod =
        (List.ofFn fun i : Fin (ys'.length + 1) ↦ UniversalEnvelopingAlgebra.ι R (x i).1).prod := by
      rw [← hfn, List.map_ofFn]; rfl
    rw [hprod]
    exact pbwLieProj_weighted_prod_mem R L ys'.length (ys'.length + 1) x (by simp [x])
      fun i ↦ ⟨le_rfl, by simp [x, LieModule.lowerCentralSeries_zero]⟩

private theorem linearProj_mul_mem_of_forall_list {R₀ : Type u} [CommRing R₀] {L₀ : Type v}
    [LieRing L₀] [LieAlgebra R₀ L₀] (f : UniversalEnvelopingAlgebra R₀ L₀ →ₗ[R₀] L₀) {n : ℕ}
    (a : UniversalEnvelopingAlgebra R₀ L₀) :
    ∀ {u : UniversalEnvelopingAlgebra R₀ L₀},
      (∀ zs : List L₀, f (((zs.map (UniversalEnvelopingAlgebra.ι R₀)).prod) * u) ∈
        LieModule.lowerCentralSeries R₀ L₀ L₀ n) →
      ∀ zs : List L₀, f (((zs.map (UniversalEnvelopingAlgebra.ι R₀)).prod) * (a * u)) ∈
        LieModule.lowerCentralSeries R₀ L₀ L₀ n := by
  induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι R₀ L₀ with
  | ι z =>
    intro u hu zs
    simpa [List.prod_append, mul_assoc] using hu (zs ++ [z])
  | algebraMap r =>
    intro u hu zs
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, map_smul]
    exact Submodule.smul_mem _ r (hu zs)
  | add b c hb hc =>
    intro u hu zs; rw [add_mul, mul_add, map_add]; exact add_mem (hb hu zs) (hc hu zs)
  | mul b c hb hc =>
    intro u hu zs; rw [mul_assoc]; exact hb (hc hu) zs

private theorem pbwLieProj_mem_lowerCentralSeries_of_mem_augPow {N : ℕ} (hN : 1 ≤ N)
    {u : UniversalEnvelopingAlgebra R L} (hu : u ∈ (envelopingAugIdeal R L) ^ N) :
    pbwLieProj R L u ∈ LieModule.lowerCentralSeries R L L (N - 1) := by
  rw [envelopingAugIdeal_def,
    UniversalEnvelopingAlgebra.augmentation_toIdeal_pow_eq_span_range_ι_pow] at hu
  have hgen : ∀ u ∈ (Set.range (UniversalEnvelopingAlgebra.ι R (L := L))) ^ N, ∀ zs : List L,
      pbwLieProj R L (((zs.map (UniversalEnvelopingAlgebra.ι R)).prod) * u) ∈
        LieModule.lowerCentralSeries R L L (N - 1) := by
    intro u hu zs
    obtain ⟨f, rfl⟩ := Set.mem_pow.mp hu
    choose g hg using fun i : Fin N ↦ (f i).property
    have hprod : (List.ofFn fun i : Fin N ↦ (f i : UniversalEnvelopingAlgebra R L)).prod =
        ((List.ofFn g).map (UniversalEnvelopingAlgebra.ι R)).prod := by
      rw [List.map_ofFn]
      exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ (hg i).symm))
    rw [hprod, ← List.prod_append, ← List.map_append]
    have hne : zs ++ List.ofFn g ≠ [] := fun hnil ↦ by
      have h0 := congrArg List.length hnil; simp at h0; omega
    exact LieModule.antitone_lowerCentralSeries R L L
      (by simp only [List.length_append, List.length_ofFn]; omega)
      (pbwLieProj_list_prod_mem_lowerCentralSeries R L hne)
  have hall : ∀ u ∈ Ideal.span ((Set.range (UniversalEnvelopingAlgebra.ι R (L := L))) ^ N),
      ∀ zs : List L, pbwLieProj R L (((zs.map (UniversalEnvelopingAlgebra.ι R)).prod) * u) ∈
        LieModule.lowerCentralSeries R L L (N - 1) := fun u hu ↦
    Submodule.span_induction hgen (fun _ ↦ by simp)
      (fun _ _ _ _ ha hb zs ↦ by rw [mul_add, map_add]; exact add_mem (ha zs) (hb zs))
      (fun a _ _ hx zs ↦ by
        rw [smul_eq_mul]; exact linearProj_mul_mem_of_forall_list (pbwLieProj R L) a hx zs) hu
  simpa using hall u hu []

/-- Over any commutative `ℚ`-algebra `R` (in `Type`), if $N \ge 1$ and $\gamma_{N - 1}(L) = 0$,
then the canonical Lie image $\iota(L)$ has trivial intersection with $I_L^N$. -/
theorem range_ι_inf_envelopingAugIdeal_pow_eq_bot {N : ℕ} (hN : 1 ≤ N)
    (hL : LieModule.lowerCentralSeries R L L (N - 1) = ⊥) :
    LinearMap.range (UniversalEnvelopingAlgebra.ι R (L := L)).toLinearMap ⊓
        (((envelopingAugIdeal R L) ^ N).restrictScalars R) = ⊥ := by
  rw [eq_bot_iff]
  rintro u ⟨⟨x, hx⟩, hu⟩
  have hproj := pbwLieProj_mem_lowerCentralSeries_of_mem_augPow R L hN hu
  rw [← hx, LieHom.coe_toLinearMap, pbwLieProj_ι, hL, LieSubmodule.mem_bot] at hproj
  rw [Submodule.mem_bot, ← hx, LieHom.coe_toLinearMap, hproj, map_zero]

/-- **Basis-free truncation faithfulness**: over any commutative `ℚ`-algebra `R` (in `Type`,
including `ℚ`), $\pi_N \circ \iota \colon L \to A_N(L)$ is injective whenever $N \ge 1$ and
$\gamma_{N - 1}(L) = 0$. -/
theorem truncatedEnvelopingLieHom_injective {N : ℕ} (hN : 1 ≤ N)
    (hL : LieModule.lowerCentralSeries R L L (N - 1) = ⊥) :
    Function.Injective (truncatedEnvelopingLieHom R L N) := by
  rw [← LieHom.ker_eq_bot, LieSubmodule.eq_bot_iff]
  intro x hx
  rw [LieHom.mem_ker, truncatedEnvelopingLieHom_apply, truncatedEnvelopingMk_eq_zero_iff] at hx
  have hmem : UniversalEnvelopingAlgebra.ι R x ∈
      LinearMap.range (UniversalEnvelopingAlgebra.ι R (L := L)).toLinearMap ⊓
        (((envelopingAugIdeal R L) ^ N).restrictScalars R) := ⟨⟨x, rfl⟩, hx⟩
  rw [range_ι_inf_envelopingAugIdeal_pow_eq_bot R L hN hL, Submodule.mem_bot] at hmem
  exact enveloping_ι_injective R L (by simpa using hmem)

end BasisFreeFaithfulness

end TauCeti
