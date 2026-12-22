module

public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rational

import TauCeti.RepresentationTheory.ClassicalGroups.ExtremeShape
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.CentralCharacter
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Classification
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Dimension
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Laurent
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary

/-!
# Contragredient Duality for Dominant Weights, Rational Representations, and Weyl Modules

This module establishes contragredient duality for $\mathrm{GL}_n$: the order-reversing negation
involutions `TauCeti.DominantWeight.dual` and `TauCeti.GTPattern.dual`, fiber bijections on
Gelfand–Tsetlin patterns, invariance of Type A Weyl numerators and dimensions, closure of complex
rational representations under linear duals, diagonal torus character inversion and weight-space
duality $W_\nu(\rho^*) \simeq_K (W_{-\nu}(\rho))^*$, the highest-weight identification
$(V_\lambda(\mathbb{C}))^* \cong V_{\lambda^\vee}(\mathbb{C})$, and the traceless adjoint
decomposition $\mathbb{C}^n \otimes_{\mathbb{C}} (\mathbb{C}^n)^* \cong \mathbb{C}_{\mathrm{triv}}
\oplus V_{\theta_n}(\mathbb{C})$ for $n \ge 2$.

## Main declarations

* `TauCeti.DominantWeight.dual` and `TauCeti.DominantWeight.dualEquiv`: contragredient involution
  and self-equivalence on `TauCeti.DominantWeight n`.
* `TauCeti.GTPattern.dual` and `TauCeti.GTPattern.dualTopWeightEquiv`: contragredient involution on
  `TauCeti.GTPattern n` and fiber equivalence between patterns of top weight `l` and `l.dual`.
* `TauCeti.weylDimensionNumerator_dual` and `TauCeti.weylDimension_dual`: invariance of the Type A
  Weyl numerator and Weyl dimension under contragredient duality.
* `TauCeti.exists_dominantWeight_dual_eq_self` and `TauCeti.exists_dominantWeight_dual_ne_self`:
  rank-`2` self-contragredient and non-self-contragredient witnesses.
* `TauCeti.IsRationalRep.prod`: closure of `TauCeti.IsRationalRep` under `Representation.prod`.
* `TauCeti.char_dual_diagGL`, `TauCeti.weightSpaceDualEquiv`, `TauCeti.finrank_weightSpace_dual`,
  and `TauCeti.isInternal_weightSpace_dual`: torus character inversion and weight-space duality.
* `TauCeti.nonempty_equiv_dual_rationalWeylRep`: `(rationalWeylRep ℂ n l).dual` is equivalent to
  `rationalWeylRep ℂ n l.dual`.
* `TauCeti.stdDominantWeight`, `TauCeti.stdDualDominantWeight`,
  `TauCeti.nonempty_equiv_stdDualRep_rationalWeylRep`, and
  `TauCeti.nonempty_equiv_stdDualRep_detPowerRep_tprod`: contragredient standard representation as
  $V_{(0, \dots, 0, -1)}(\mathbb{C}) \cong \det^{-1} \otimes \bigwedge^{n-1} \mathbb{C}^n$.
* `TauCeti.adjointDominantWeight`, `TauCeti.adjointDominantWeightSucc`,
  `TauCeti.weylDimension_adjointDominantWeight`, and
  `TauCeti.nonempty_equiv_stdRep_tprod_stdDualRep`: the adjoint dominant weight $\theta_n$ for
  $n \ge 2$, its dimension $n^2 - 1$, and $\mathbb{C}^n \otimes (\mathbb{C}^n)^* \cong
  \mathbb{C} \oplus V_{\theta_n}(\mathbb{C})$.
-/

public section

open _root_.Matrix

namespace TauCeti

/-! ### Contragredient involution on dominant weights -/

namespace DominantWeight

variable {n : ℕ}

/-- Explicit coordinate formula for `TauCeti.DominantWeight.dual`. -/
theorem dual_def (l : DominantWeight n) :
    l.dual =
      ⟨fun i ↦ -l.val i.rev, fun _ _ hij ↦ Int.neg_le_neg (l.antitone (Fin.rev_anti hij))⟩ := by
  ext i; exact dual_apply l i

/-- Contragredient duality as an explicit self-equivalence on `TauCeti.DominantWeight n`. -/
@[expose]
def dualEquiv : DominantWeight n ≃ DominantWeight n where
  toFun := dual
  invFun := dual
  left_inv := dual_dual
  right_inv := dual_dual

/-- Evaluation of `TauCeti.DominantWeight.dualEquiv` on a dominant weight $\lambda$. -/
@[simp]
theorem dualEquiv_apply (l : DominantWeight n) : dualEquiv l = l.dual := rfl

/-- `TauCeti.DominantWeight.dualEquiv` is its own inverse. -/
@[simp]
theorem dualEquiv_symm : (dualEquiv (n := n)).symm = dualEquiv := rfl

end DominantWeight

/-! ### Contragredient involution on Gelfand–Tsetlin patterns -/

namespace GTPattern

variable {n : ℕ}

/-- The **contragredient Gelfand–Tsetlin pattern** $P^\vee$ of rank $n$, reversing and negating
each active row via $(P^\vee)_{i, j} = -P_{j - 1 - i, j}$ for $0 \le i < j \le n$ and $0$ outside
the informative triangle. -/
@[expose]
def dual (P : GTPattern n) : GTPattern n where
  entry i j := if i < j ∧ j ≤ n then -P (j - 1 - i) j else 0
  zeros' h := by rw [ite_eq_right]; omega
  interlacing' {i j} hij hj := by
    rw [ite_eq_left ⟨hij, by omega⟩, ite_eq_left ⟨by omega, by omega⟩,
      ite_eq_left ⟨by omega, by omega⟩,
      show j + 1 - 1 - i = (j - 1 - i) + 1 by omega,
      show j + 1 - 1 - (i + 1) = j - 1 - i by omega]
    exact ⟨Int.neg_le_neg (P.entry_succ_succ_le_entry hj),
      Int.neg_le_neg (P.entry_le_entry_succ_row (by omega) hj)⟩

/-- Definitional unfolding of `TauCeti.GTPattern.dual`. -/
theorem dual_def (P : GTPattern n) :
    P.dual = ⟨fun i j ↦ if i < j ∧ j ≤ n then -P (j - 1 - i) j else 0,
      P.dual.zeros', P.dual.interlacing'⟩ := rfl

/-- Pointwise formula for the $(i, j)$-entry of `TauCeti.GTPattern.dual`. -/
theorem dual_apply (P : GTPattern n) (i j : ℕ) :
    P.dual i j = if i < j ∧ j ≤ n then -P (j - 1 - i) j else 0 := rfl

/-- Inside the active triangle $i < j \le n$, the $(i, j)$-entry of $P^\vee$ is
$-P_{j - 1 - i, j}$. -/
@[simp, grind =]
theorem dual_apply_of_lt_of_le (P : GTPattern n) {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    P.dual i j = -P (j - 1 - i) j := ite_eq_left ⟨hij, hj⟩

/-- Outside the active triangle $i < j \le n$, the $(i, j)$-entry of $P^\vee$ vanishes. -/
theorem dual_apply_of_not_lt_le (P : GTPattern n) {i j : ℕ} (h : ¬ (i < j ∧ j ≤ n)) :
    P.dual i j = 0 := ite_eq_right h

/-- Contragredient duality on `TauCeti.GTPattern n` is involutive: $(P^\vee)^\vee = P$. -/
@[simp, grind =]
theorem dual_dual (P : GTPattern n) : P.dual.dual = P := by
  ext i j
  by_cases h : i < j ∧ j ≤ n
  · rw [dual_apply_of_lt_of_le _ h.1 h.2, dual_apply_of_lt_of_le _ (by omega) h.2,
      show j - 1 - (j - 1 - i) = i by omega, neg_neg]
  · rw [dual_apply_of_not_lt_le _ h, P.entry_eq_zero (by omega)]

/-- `TauCeti.GTPattern.dual` is an involution on `TauCeti.GTPattern n`. -/
theorem dual_involutive : Function.Involutive (dual (n := n)) := dual_dual

/-- The $i$-th entry of the top row of $P^\vee$ equals $-\mathrm{top}(P)_{n - 1 - i}$. -/
theorem topRow_dual (P : GTPattern n) (i : Fin n) :
    P.dual.topRow i = -P.topRow i.rev := by
  rw [topRow_apply, topRow_apply, dual_apply_of_lt_of_le P i.isLt le_rfl, Fin.val_rev,
    show n - 1 - (i : ℕ) = n - ((i : ℕ) + 1) by omega]

/-- The top dominant weight of $P^\vee$ is the contragredient of the top dominant weight of $P$. -/
@[simp]
theorem topWeight_dual (P : GTPattern n) : P.dual.topWeight = P.topWeight.dual := by
  ext i; rw [topWeight_coe, DominantWeight.dual_apply, topWeight_coe, topRow_dual]

/-- Explicit bijection induced by `TauCeti.GTPattern.dual` between Gelfand–Tsetlin patterns of rank
$n$ with top weight $\lambda$ and those with top weight $\lambda^\vee$. -/
@[expose]
def dualTopWeightEquiv (l : DominantWeight n) :
    {P : GTPattern n // P.topWeight = l} ≃ {P : GTPattern n // P.topWeight = l.dual} where
  toFun P := ⟨P.val.dual, by rw [topWeight_dual, P.property]⟩
  invFun P := ⟨P.val.dual, by rw [topWeight_dual, P.property, DominantWeight.dual_dual]⟩
  left_inv P := Subtype.ext (dual_dual P.val)
  right_inv P := Subtype.ext (dual_dual P.val)

/-- The underlying pattern of `dualTopWeightEquiv l P` is `P.1.dual`. -/
@[simp]
theorem dualTopWeightEquiv_apply_coe (l : DominantWeight n)
    (P : {P : GTPattern n // P.topWeight = l}) : (dualTopWeightEquiv l P).val = P.val.dual := rfl

/-- The underlying pattern of `(dualTopWeightEquiv l).symm P` is `P.1.dual`. -/
@[simp]
theorem dualTopWeightEquiv_symm_apply_coe (l : DominantWeight n)
    (P : {P : GTPattern n // P.topWeight = l.dual}) :
    ((dualTopWeightEquiv l).symm P).val = P.val.dual := rfl

end GTPattern

/-! ### Weyl dimension invariance and rank-2 witnesses -/

section WeylDimension

open Finset

variable {n : ℕ}

/-- The Type A Weyl numerator $\prod_{0 \le i < j < n} (\lambda_i - \lambda_j + j - i)$ is
invariant under contragredient duality. -/
@[simp]
theorem weylDimensionNumerator_dual (l : DominantWeight n) :
    weylDimensionNumerator l.dual = weylDimensionNumerator l := by
  rw [weylDimensionNumerator_eq_prod_prod, weylDimensionNumerator_eq_prod_prod,
    Finset.prod_sigma' univ (fun i : Fin n ↦ Ioi i),
    Finset.prod_sigma' univ (fun i : Fin n ↦ Ioi i)]
  refine Finset.prod_nbij' (fun x ↦ ⟨x.2.rev, x.1.rev⟩) (fun x ↦ ⟨x.2.rev, x.1.rev⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx; simpa [Fin.rev_lt_rev] using hx
  · intro x hx; simpa [Fin.rev_lt_rev] using hx
  · intro x _; ext <;> simp
  · intro x _; ext <;> simp
  · intro ⟨i, j⟩ hx
    have : (i : ℕ) < n := i.isLt
    have : (j : ℕ) < n := j.isLt
    simp only [DominantWeight.dual_apply, Fin.val_rev]
    omega

/-- The Type A Weyl dimension $d_{\mathrm{A}}(\lambda)$ is invariant under contragredient duality:
$d_{\mathrm{A}}(\lambda^\vee) = d_{\mathrm{A}}(\lambda)$. -/
@[simp]
theorem weylDimension_dual (l : DominantWeight n) :
    weylDimension l.dual = weylDimension l := by
  have hsf : (0 : ℤ) < ((n - 1).superFactorial : ℤ) := by
    exact_mod_cast Nat.superFactorial_pos (n - 1)
  exact_mod_cast mul_right_cancel₀ hsf.ne' <|
    (weylDimension_mul_superFactorial l.dual).trans
      ((weylDimensionNumerator_dual l).trans (weylDimension_mul_superFactorial l).symm)

/-- Rank-$2$ positive witness: $\mu = (1, -1) \in X^+(T_2)$ is self-contragredient
($\mu^\vee = \mu$). -/
theorem exists_dominantWeight_dual_eq_self : ∃ l : DominantWeight 2, l.dual = l := by
  refine ⟨⟨![1, -1], Fin.antitone_iff_succ_le.mpr (by decide)⟩, ?_⟩
  ext i; fin_cases i <;> simp

/-- Rank-$2$ negative witness: $\lambda = (2, 0) \in X^+(T_2)$ is not self-contragredient
($\lambda^\vee = (0, -2) \ne \lambda$). -/
theorem exists_dominantWeight_dual_ne_self : ∃ l : DominantWeight 2, l.dual ≠ l := by
  refine ⟨⟨![2, 0], Fin.antitone_iff_succ_le.mpr (by decide)⟩, fun h ↦ ?_⟩
  have h0 := congrArg (fun x : DominantWeight 2 ↦ x.val 0) h
  simp at h0

end WeylDimension

/-! ### Closure of rational representations under contragredient duality -/

section RationalDual

open MvPolynomial _root_.TauCeti.Matrix.GeneralLinearGroup

/-- The direct product of rational representations of $\mathrm{GL}_n(\mathbb{C})$ is rational. -/
theorem IsRationalRep.prod {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} {σ : Representation ℂ (GL (Fin n) ℂ) W}
    (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ) :
    IsRationalRep (ρ.prod σ) := by
  have := hρ.finite; have := hσ.finite
  refine isRationalRep_iff_forall_dual_apply_mem_rationalFunctions.mpr fun f x ↦ ?_
  have heq : (fun g : GL (Fin n) ℂ ↦ f ((ρ.prod σ) g x)) =
      (fun g : GL (Fin n) ℂ ↦ (f ∘ₗ LinearMap.inl ℂ V W) (ρ g x.1)) +
        (fun g : GL (Fin n) ℂ ↦ (f ∘ₗ LinearMap.inr ℂ V W) (σ g x.2)) := by
    funext g
    have hx : (ρ.prod σ) g x = (ρ g x.1, 0) + (0, σ g x.2) := by ext <;> simp
    rw [hx, map_add]; rfl
  rw [heq]
  exact add_mem (hρ.dual_apply_mem_rationalFunctions _ _)
    (hσ.dual_apply_mem_rationalFunctions _ _)

end RationalDual

/-! ### Torus character inversion and weight-space duality -/

section WeightDuality

variable {K : Type*} [Field K] {n : ℕ}
variable {W : Type*} [AddCommGroup W] [Module K W]
variable {ρ : Representation K (GL (Fin n) K) W}

/-- On the diagonal torus, the character of the contragredient representation $\rho^*$ inverts
torus coordinates: $\chi_{\rho^*}(\mathrm{diag}(t)) = \chi_\rho(\mathrm{diag}(t^{-1}))$. -/
theorem char_dual_diagGL [FiniteDimensional K W] (t : Fin n → Kˣ) :
    ρ.dual.character (GeneralLinearGroup.diagonal t) =
      ρ.character (GeneralLinearGroup.diagonal t⁻¹) := by
  rw [Representation.char_dual, map_inv]

private theorem weightChar_inv {R : Type*} [CommRing R] (μ : Fin n → ℤ) (t : Fin n → Rˣ) :
    weightChar R μ t⁻¹ = weightChar R (-μ) t := by
  rw [weightChar_apply, weightChar_apply, torusCharacter_def, torusCharacter_def]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Pi.inv_apply, Pi.neg_apply, _root_.inv_zpow, _root_.zpow_neg]

private theorem apply_eq_zero_of_mem_weightSpace_dual_of_ne
    (hchar : Function.Injective (weightChar K (κ := Fin n)))
    {ν μ : Fin n → ℤ} (hμ : μ ≠ -ν) {φ : Module.Dual K W}
    (hφ : φ ∈ weightSpace ρ.dual ν) {w : W} (hw : w ∈ weightSpace ρ μ) : φ w = 0 := by
  obtain ⟨t, ht⟩ := DFunLike.ne_iff.mp (hchar.ne (fun h : ν = -μ ↦ hμ (by rw [h, neg_neg])))
  have hdual := congrArg (fun ψ : Module.Dual K W ↦ ψ w) (apply_of_mem_weightSpace hφ t)
  simp only [LinearMap.smul_apply, smul_eq_mul, Representation.dual_apply,
    Module.Dual.transpose_apply, LinearMap.comp_apply, ← map_inv,
    apply_of_mem_weightSpace hw t⁻¹, map_smul, weightChar_inv] at hdual
  have hsub : (((weightChar K (-μ) t : Kˣ) : K) - ((weightChar K ν t : Kˣ) : K)) * φ w = 0 := by
    rw [sub_mul, hdual, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left fun heq ↦ ht (Units.ext (sub_eq_zero.mp heq).symm)

/-- When torus weight characters separate $\mathbb{Z}^n$ and $W = \bigoplus_\mu W_\mu(\rho)$,
restricting linear functionals to $W_{-\nu}(\rho)$ gives a $K$-linear isomorphism
$W_\nu(\rho^*) \xrightarrow{\sim} (W_{-\nu}(\rho))^*$. -/
noncomputable def weightSpaceDualEquiv
    (hchar : Function.Injective (weightChar K (κ := Fin n)))
    (hint : DirectSum.IsInternal (weightSpace ρ)) (ν : Fin n → ℤ) :
    weightSpace ρ.dual ν ≃ₗ[K] Module.Dual K (weightSpace ρ (-ν)) := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace ρ)) hint
  let proj : W →ₗ[K] weightSpace ρ (-ν) :=
    (DirectSum.component K (Fin n → ℤ) (fun μ ↦ ↥(weightSpace ρ μ)) (-ν)).comp e.symm.toLinearMap
  have hproj_same : ∀ (w : W) (hw : w ∈ weightSpace ρ (-ν)), proj w = ⟨w, hw⟩ := fun _ hw ↦
    hint.ofBijective_coeLinearMap_of_mem hw
  have hproj_ne : ∀ {μ : Fin n → ℤ}, μ ≠ -ν → ∀ w ∈ weightSpace ρ μ, proj w = 0 := fun hμ _ hw ↦
    hint.ofBijective_coeLinearMap_of_mem_ne hμ hw
  refine LinearEquiv.ofLinearMap
    { toFun := fun φ ↦ φ.val.comp (weightSpace ρ (-ν)).subtype
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    { toFun := fun ψ ↦ ⟨ψ.comp proj, (mem_weightSpace_iff ρ.dual ν _).mpr fun t ↦ ?_⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } ?_ ?_
  · have hker : ⨆ μ : Fin n → ℤ, weightSpace ρ μ ≤
        LinearMap.ker (ρ.dual (GeneralLinearGroup.diagonal t) (ψ.comp proj) -
          ((weightChar K ν t : Kˣ) : K) • (ψ.comp proj)) :=
      iSup_le fun μ w hw ↦ LinearMap.mem_ker.mpr <| by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
          ← map_inv, apply_of_mem_weightSpace hw t⁻¹, map_smul, weightChar_inv]
        by_cases hμ : μ = -ν
        · subst hμ; rw [hproj_same w hw, neg_neg, sub_self]
        · rw [hproj_ne hμ w hw, map_zero, mul_zero, mul_zero, sub_zero]
    rwa [hint.submodule_iSup_eq_top, top_le_iff, LinearMap.ker_eq_top, sub_eq_zero] at hker
  · ext ψ w; exact congrArg ψ (hproj_same w.val w.property)
  · apply LinearMap.ext; intro φ; apply Subtype.ext
    have hker : ⨆ μ : Fin n → ℤ, weightSpace ρ μ ≤
        LinearMap.ker ((φ.val.comp (weightSpace ρ (-ν)).subtype).comp proj - φ.val) :=
      iSup_le fun μ w hw ↦ LinearMap.mem_ker.mpr <| by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply]
        by_cases hμ : μ = -ν
        · subst hμ; rw [hproj_same w hw, Submodule.coe_subtype, sub_self]
        · rw [hproj_ne hμ w hw, map_zero, map_zero,
            apply_eq_zero_of_mem_weightSpace_dual_of_ne hchar hμ φ.property hw, sub_zero]
    rwa [hint.submodule_iSup_eq_top, top_le_iff, LinearMap.ker_eq_top, sub_eq_zero] at hker

/-- Evaluation of `TauCeti.weightSpaceDualEquiv` restricts a functional $\varphi \in W_\nu(\rho^*)$
to vectors $w \in W_{-\nu}(\rho)$. -/
@[simp]
theorem weightSpaceDualEquiv_apply (hchar : Function.Injective (weightChar K (κ := Fin n)))
    (hint : DirectSum.IsInternal (weightSpace ρ)) (ν : Fin n → ℤ)
    (φ : weightSpace ρ.dual ν) (w : weightSpace ρ (-ν)) :
    (weightSpaceDualEquiv hchar hint ν φ) w = φ.val w.val := by simp [weightSpaceDualEquiv]

/-- Weight multiplicities of $\rho^*$ negate weights:
$\dim_K W_\nu(\rho^*) = \dim_K W_{-\nu}(\rho)$. -/
theorem finrank_weightSpace_dual (hchar : Function.Injective (weightChar K (κ := Fin n)))
    (hint : DirectSum.IsInternal (weightSpace ρ)) (ν : Fin n → ℤ) :
    Module.finrank K (weightSpace ρ.dual ν) = Module.finrank K (weightSpace ρ (-ν)) := by
  rw [(weightSpaceDualEquiv hchar hint ν).finrank_eq, Subspace.dual_finrank_eq]

/-- A weight $\nu$ occurs in $\rho^*$ if and only if $-\nu$ occurs in $\rho$. -/
theorem weightSpace_dual_eq_bot_iff
    (hchar : Function.Injective (weightChar K (κ := Fin n)))
    (hint : DirectSum.IsInternal (weightSpace ρ)) (ν : Fin n → ℤ) :
    weightSpace ρ.dual ν = ⊥ ↔ weightSpace ρ (-ν) = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot,
    (weightSpaceDualEquiv hchar hint ν).toEquiv.subsingleton_congr]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h ↦ ⟨fun f g ↦ LinearMap.ext fun x ↦ ?_⟩⟩
  · rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]; intro f
    rw [Subsingleton.elim f 0, LinearMap.zero_apply]
  · rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- If $W$ is finite-dimensional over $K$, torus characters separate $\mathbb{Z}^n$, and
$W = \bigoplus_\nu W_\nu(\rho)$, then $W^* = \bigoplus_\nu W_\nu(\rho^*)$ is also the internal
direct sum of its weight spaces. -/
theorem isInternal_weightSpace_dual [FiniteDimensional K W]
    (hchar : Function.Injective (weightChar K (κ := Fin n)))
    (hint : DirectSum.IsInternal (weightSpace ρ)) :
    DirectSum.IsInternal (weightSpace ρ.dual) := by
  classical
  refine isInternal_weightSpace_of_iSup_eq_top hchar ?_
  let b := hint.collectedBasis fun μ : Fin n → ℤ ↦ Module.Basis.ofVectorSpace K (weightSpace ρ μ)
  have : Finite ((μ : Fin n → ℤ) × _) := Module.Finite.finite_basis b
  rw [eq_top_iff, ← b.dualBasis.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine Submodule.mem_iSup_of_mem (-i.1) ((mem_weightSpace_iff ρ.dual (-i.1) _).mpr fun t ↦ ?_)
  refine b.ext fun j ↦ ?_
  have hj : b j ∈ weightSpace ρ j.1 := hint.collectedBasis_mem _ j
  simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    ← map_inv, apply_of_mem_weightSpace hj t⁻¹, map_smul, LinearMap.smul_apply,
    weightChar_inv, b.dualBasis_apply_self]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

end WeightDuality

/-! ### Contragredient identification of rational Weyl modules and standard duals -/

section WeylModuleDual

open MvPolynomial YoungDiagram

private theorem isIrreducible_dual_of_isIrreducible {K G W : Type*} [Field K] [Group G]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {ρ : Representation K G W} [hρ : ρ.IsIrreducible] : ρ.dual.IsIrreducible := by
  have : Nontrivial W := hρ.nontrivial
  have : Nontrivial (Module.Dual K W) :=
    Module.nontrivial_of_finrank_pos (R := K)
      (by rw [Subspace.dual_finrank_eq]; exact Module.finrank_pos)
  refine ⟨fun S ↦ ?_⟩
  let T : Subrepresentation ρ :=
    { toSubmodule := S.toSubmodule.dualCoannihilator
      apply_mem_toSubmodule g w hw := by
        rw [Submodule.mem_dualCoannihilator] at hw ⊢
        intro φ hφ
        simpa [Representation.dual_apply, Module.Dual.transpose_apply] using
          hw _ (S.apply_mem_toSubmodule g⁻¹ hφ) }
  rcases eq_bot_or_eq_top T with hbot | htop
  · right; apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_top]; apply Submodule.eq_top_of_finrank_eq
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (K := K) (V := W) S.toSubmodule
    rw [show S.toSubmodule.dualCoannihilator = ⊥ from congrArg Subrepresentation.toSubmodule hbot]
      at h
    simpa [Subspace.dual_finrank_eq] using h
  · left; apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_bot, eq_bot_iff]; intro φ hφ
    rw [Submodule.mem_bot]; ext w
    have hw : w ∈ S.toSubmodule.dualCoannihilator := by
      rw [show S.toSubmodule.dualCoannihilator = ⊤ from congrArg Subrepresentation.toSubmodule htop]
      trivial
    exact (Submodule.mem_dualCoannihilator w).mp hw φ hφ

private theorem sum_filter_lt_neg_le {n : ℕ} {ν lam : Fin n → ℤ} (m : ℕ)
    (hsum : ∑ i : Fin n, ν i = ∑ i : Fin n, lam i)
    (hdom : ∀ k : ℕ,
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), ν j.rev ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), lam j) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m), (-ν i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m), (-lam i.rev) := by
  have hrev_sum : ∀ f : Fin n → ℤ, ∑ i : Fin n, f i.rev = ∑ i : Fin n, f i :=
    fun f ↦ Equiv.sum_comp Fin.revPerm f
  by_cases hm : m ≤ n
  · have hsplit : ∀ f : Fin n → ℤ,
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m), f i +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - m), f j.rev =
        ∑ i : Fin n, f i := fun f ↦ by
      have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - m), f j.rev =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < m), f i := by
        refine Finset.sum_nbij' (fun j ↦ j.rev) (fun i ↦ i.rev) ?_ ?_
          (fun j _ ↦ Fin.rev_rev j) (fun i _ ↦ Fin.rev_rev i) (fun _ _ ↦ rfl) <;>
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hx ⊢
          have : (x : ℕ) < n := x.isLt; omega
      rw [hbij, Finset.sum_filter_add_sum_filter_not]
    have h1 := hsplit ν
    have h2 := hsplit (fun i ↦ lam i.rev)
    simp only [Fin.rev_rev] at h2; rw [hrev_sum] at h2
    have hd := hdom (n - m)
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]; linarith
  · have hall : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have : (i : ℕ) < n := i.isLt; omega
    rw [hall, Finset.sum_neg_distrib, Finset.sum_neg_distrib, hrev_sum, hsum]

/-- **Contragredient identification of rational Weyl modules**: for every dominant weight
$\lambda \in X^+(T_n)$, the contragredient of $V_\lambda(\mathbb{C})$ is equivalent as a
$\mathrm{GL}_n(\mathbb{C})$-representation to $V_{\lambda^\vee}(\mathbb{C})$. -/
theorem nonempty_equiv_dual_rationalWeylRep {n : ℕ} (l : DominantWeight n) :
    Nonempty ((rationalWeylRep ℂ n l).dual.Equiv (rationalWeylRep ℂ n l.dual)) := by
  let W := ↥(weylModuleOfShape ℂ n l.detShiftShape).toSubmodule
  let _ : AddCommGroup W := inferInstance; let ρ := rationalWeylRep ℂ n l
  have hrat : IsRationalRep ρ := isRationalRep_rationalWeylRep n l
  have : Module.Finite ℂ W := hrat.finite; have := isIrreducible_rationalWeylRep ℂ n l
  have : ρ.dual.IsIrreducible := isIrreducible_dual_of_isIrreducible (ρ := ρ)
  obtain ⟨κ, ⟨e⟩⟩ := hrat.dual.exists_nonempty_equiv_rationalWeylRep
  have hws_iff : ∀ ν : Fin n → ℤ, weightSpace ρ.dual ν = ⊥ ↔ weightSpace ρ (-ν) = ⊥ :=
    weightSpace_dual_eq_bot_iff weightChar_injective hrat.isInternal_weightSpace
  have hself_ne : weightSpace ρ l.val ≠ ⊥ := weightSpace_rationalWeylRep_self_ne_bot ℂ l
  have hldual_ne : weightSpace ρ.dual l.dual.val ≠ ⊥ := by
    refine (not_iff_not.mpr (hws_iff l.dual.val)).mpr ?_
    rw [show -l.dual.val =
        l.val ∘ ⇑Fin.revPerm from funext fun i ↦ by simp [DominantWeight.dual_apply]]
    exact (weightSpace_eq_bot_comp_perm_iff ρ Fin.revPerm l.val).not.mpr hself_ne
  have hdom_dual : ∀ α : Fin n → ℤ, weightSpace ρ.dual α ≠ ⊥ → ∀ m : ℕ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m), α i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m), l.dual.val i := fun α hα m ↦ by
    have hnegα : weightSpace ρ (-α) ≠ ⊥ := (not_iff_not.mpr (hws_iff α)).mp hα
    have hrev_ne : weightSpace ρ ((-α) ∘ ⇑Fin.revPerm) ≠ ⊥ :=
      (weightSpace_eq_bot_comp_perm_iff ρ Fin.revPerm (-α)).not.mpr hnegα
    simpa [DominantWeight.dual_apply] using sum_filter_lt_neg_le m
      (sum_eq_sum_of_weightSpace_ne_bot hnegα hself_ne)
      (fun k ↦ sum_le_sum_of_weightSpace_rationalWeylRep_ne_bot hrev_ne k)
  have hκ : l.dual = κ := Subtype.ext <|
    e.eq_of_forall_sum_filter_lt_le hldual_ne hdom_dual
      (weightSpace_rationalWeylRep_self_ne_bot ℂ κ)
      (fun _ ha ↦ sum_le_sum_of_weightSpace_rationalWeylRep_ne_bot ha)
  exact hκ ▸ ⟨e⟩

private theorem stdDualRep_eq_dual (k : Type*) [CommSemiring k] (n : ℕ) :
    stdDualRep k n = (stdRep k n).dual := by ext g φ v; simp

/-- The highest weight $(1, 0, \dots, 0) \in X^+(T_{n+1})$ of the standard representation of
$\mathrm{GL}_{n+1}$. -/
@[expose]
def stdDominantWeight (n : ℕ) : DominantWeight (n + 1) :=
  ⟨fun i : Fin (n + 1) ↦ if (i : ℕ) = 0 then 1 else 0,
    fun i j hij ↦ by have : (i : ℕ) ≤ j := hij; dsimp only; split_ifs <;> omega⟩

/-- Definitional unfolding of `TauCeti.stdDominantWeight`. -/
theorem stdDominantWeight_def (n : ℕ) :
    stdDominantWeight n =
      ⟨fun i : Fin (n + 1) ↦ if (i : ℕ) = 0 then 1 else 0, (stdDominantWeight n).property⟩ := rfl

/-- Entrywise formula for `TauCeti.stdDominantWeight n`: $1$ at index $0$ and $0$ elsewhere. -/
@[simp, grind =]
theorem stdDominantWeight_apply (n : ℕ) (i : Fin (n + 1)) :
    (stdDominantWeight n).val i = if (i : ℕ) = 0 then 1 else 0 := rfl

/-- The contragredient highest weight $(0, \dots, 0, -1) \in X^+(T_{n+1})$ of the dual standard
representation of $\mathrm{GL}_{n+1}$. -/
@[expose]
def stdDualDominantWeight (n : ℕ) : DominantWeight (n + 1) :=
  ⟨fun i : Fin (n + 1) ↦ if (i : ℕ) = n then -1 else 0, fun i j hij ↦ by
    have : (i : ℕ) ≤ j := hij; have : (j : ℕ) < n + 1 := j.isLt; dsimp only; split_ifs <;> omega⟩

/-- Definitional unfolding of `TauCeti.stdDualDominantWeight`. -/
theorem stdDualDominantWeight_def (n : ℕ) :
    stdDualDominantWeight n =
      ⟨fun i : Fin (n + 1) ↦ if (i : ℕ) =
          n then -1 else 0, (stdDualDominantWeight n).property⟩ := rfl

/-- Entrywise formula for `TauCeti.stdDualDominantWeight n`: $-1$ at index $n$ and $0$ elsewhere. -/
@[simp, grind =]
theorem stdDualDominantWeight_apply (n : ℕ) (i : Fin (n + 1)) :
    (stdDualDominantWeight n).val i = if (i : ℕ) = n then -1 else 0 := rfl

/-- The contragredient of the standard dominant weight $(1, 0, \dots, 0)$ is
$(0, \dots, 0, -1)$. -/
@[simp]
theorem dual_stdDominantWeight (n : ℕ) :
    (stdDominantWeight n).dual = stdDualDominantWeight n := by
  ext i
  rw [DominantWeight.dual_apply, stdDominantWeight_apply, stdDualDominantWeight_apply, Fin.val_rev]
  have : (i : ℕ) < n + 1 := i.isLt; split_ifs <;> omega

private theorem rowLen_ofPartition_ones_eq (k i : ℕ) :
    (ofPartition (Nat.Partition.ones k)).rowLen i = if i < k then 1 else 0 := by
  have hcol : (ofPartition (Nat.Partition.ones k)).colLen 0 = k := by
    rw [← YoungDiagram.card_eq_colLen_of_rowLen_le_one
      (YoungDiagram.rowLen_ofPartition_ones_le_one k 0), card_ofPartition]
  by_cases hik : i < k
  · have h1 := YoungDiagram.rowLen_ofPartition_ones_le_one k i
    have hpos : 0 < (ofPartition (Nat.Partition.ones k)).rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    rw [ite_eq_left hik]; omega
  · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (by omega), ite_eq_right hik]

private theorem stdDominantWeight_eq_weightOfShape (n : ℕ) :
    stdDominantWeight n = weightOfShape (n + 1) (ofPartition (Nat.Partition.ones 1)) := by
  ext i
  rw [stdDominantWeight_apply, weightOfShape_apply, rowLen_ofPartition_ones_eq]
  split_ifs <;> omega

private noncomputable def rationalWeylRepEquivOfEq {k : Type*} [CommRing k] [Algebra ℚ k]
    {n : ℕ} {l l' : DominantWeight n} (h : l = l') :
    (rationalWeylRep k n l).Equiv (rationalWeylRep k n l') :=
  h ▸ Representation.Equiv.refl _

/-- The standard representation $\mathbb{C}^{n+1}$ of $\mathrm{GL}_{n+1}(\mathbb{C})$ is equivalent
to the rational Weyl module $V_{(1, 0, \dots, 0)}(\mathbb{C})$. -/
theorem nonempty_equiv_stdRep_rationalWeylRep (n : ℕ) :
    Nonempty ((stdRep ℂ (n + 1)).Equiv (rationalWeylRep ℂ (n + 1) (stdDominantWeight n))) := by
  have heq : Nonempty ((stdRep ℂ (n + 1)).Equiv
      (rationalWeylRep ℂ (n + 1)
        (weightOfShape (n + 1) (ofPartition (Nat.Partition.ones 1))))) := by
    let _ : AddCommGroup ↥(weylModuleOfShape ℂ (n + 1)
        (weightOfShape (n + 1) (ofPartition (Nat.Partition.ones 1))).detShiftShape).toSubmodule :=
      inferInstance
    refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
      (isPolynomialRep_stdRep (n + 1)).isRationalRep
      (isRationalRep_rationalWeylRep (n + 1) _) fun t ↦ ?_
    have hcol : (ofPartition (Nat.Partition.ones 1)).colLen 0 ≤ n + 1 := by
      rw [← YoungDiagram.card_eq_colLen_of_rowLen_le_one
        (YoungDiagram.rowLen_ofPartition_ones_le_one 1 0), card_ofPartition]; omega
    rw [char_rationalWeylRep_weightOfShape_diagonal ℂ (n + 1) hcol,
      char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly,
      diagramSchurPoly_eq_esymm_of_rowLen_le_one
        (YoungDiagram.rowLen_ofPartition_ones_le_one 1 0),
      card_ofPartition, MvPolynomial.esymm_one, map_sum, char_stdRep, trace_diagGL]
    simp
  obtain ⟨e⟩ := heq
  exact ⟨e.trans (rationalWeylRepEquivOfEq (stdDominantWeight_eq_weightOfShape n).symm)⟩

/-- The contragredient standard representation $(\mathbb{C}^{n+1})^*$ of
$\mathrm{GL}_{n+1}(\mathbb{C})$ is equivalent to the rational Weyl module
$V_{(0, \dots, 0, -1)}(\mathbb{C})$. -/
theorem nonempty_equiv_stdDualRep_rationalWeylRep (n : ℕ) :
    Nonempty ((stdDualRep ℂ (n + 1)).Equiv
      (rationalWeylRep ℂ (n + 1) (stdDualDominantWeight n))) := by
  rw [stdDualRep_eq_dual]
  obtain ⟨e₁⟩ := nonempty_equiv_stdRep_rationalWeylRep n
  obtain ⟨e₂⟩ := nonempty_equiv_dual_rationalWeylRep (stdDominantWeight n)
  exact ⟨(e₁.dual.trans e₂).trans (rationalWeylRepEquivOfEq (dual_stdDominantWeight n))⟩

/-- Over any commutative $\mathbb{Q}$-algebra $k$, the rational Weyl module
$V_{(0, \dots, 0, -1)}(k)$ of $\mathrm{GL}_{n+1}(k)$ is canonically equivalent to
$\det^{-1} \otimes_k \bigwedge^n (k^{n+1})$. -/
noncomputable def rationalWeylRepStdDualEquiv (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    (rationalWeylRep k (n + 1) (stdDualDominantWeight n)).Equiv
      ((detPowerRep k (n + 1) (-1)).tprod (extPowerRep k (n + 1) n)) := by
  have hdet : (stdDualDominantWeight n).detShift = -1 := by
    rw [DominantWeight.detShift_succ, stdDualDominantWeight_apply, Fin.val_last]; simp
  have hshape : (stdDualDominantWeight n).detShiftShape = ofPartition (Nat.Partition.ones n) := by
    apply YoungDiagram.rowLen_injective; funext i
    rw [rowLen_ofPartition_ones_eq]
    by_cases hi : i < n + 1
    · have h := DominantWeight.rowLen_detShiftShape (stdDualDominantWeight n) ⟨i, hi⟩
      rw [hdet, stdDualDominantWeight_apply] at h; rw [h]; dsimp only; split_ifs <;> omega
    · rw [DominantWeight.rowLen_detShiftShape_eq_zero_of_le _ (by omega)]; split_ifs <;> omega
  have hrow1 : (stdDualDominantWeight n).detShiftShape.rowLen 0 ≤ 1 :=
    hshape ▸ YoungDiagram.rowLen_ofPartition_ones_le_one n 0
  have hcard : (stdDualDominantWeight n).detShiftShape.card = n := by rw [hshape, card_ofPartition]
  let edet : (detPowerRep k (n + 1) (stdDualDominantWeight n).detShift).Equiv
      (detPowerRep k (n + 1) (-1)) := hdet ▸ Representation.Equiv.refl _
  let eext : (extPowerRep k (n + 1) (stdDualDominantWeight n).detShiftShape.card).Equiv
      (extPowerRep k (n + 1) n) :=
    Eq.recOn (motive := fun d _ ↦
      (extPowerRep k (n + 1) (stdDualDominantWeight n).detShiftShape.card).Equiv
        (extPowerRep k (n + 1) d)) hcard (Representation.Equiv.refl _)
  exact (tprodEquivRationalWeylRep k (n + 1) (stdDualDominantWeight n)).symm.trans
    (edet.tprod ((weylRepOfShapeEquivExtPowerRep k (n + 1) _ hrow1).trans eext))

/-- For $n \in \mathbb{N}$, $(\mathbb{C}^{n+1})^*$ is equivalent to
$\det^{-1} \otimes_{\mathbb{C}} \bigwedge^n \mathbb{C}^{n+1}$. -/
theorem nonempty_equiv_stdDualRep_detPowerRep_tprod (n : ℕ) :
    Nonempty ((stdDualRep ℂ (n + 1)).Equiv
      ((detPowerRep ℂ (n + 1) (-1)).tprod (extPowerRep ℂ (n + 1) n))) :=
  let ⟨e⟩ := nonempty_equiv_stdDualRep_rationalWeylRep n
  ⟨e.trans (rationalWeylRepStdDualEquiv ℂ n)⟩

end WeylModuleDual

/-! ### Adjoint dominant weight and traceless adjoint tensor-product decomposition -/

section Adjoint

open MvPolynomial Finset YoungDiagram

/-- For every integer $n \ge 2$, the **adjoint dominant weight**
$\theta_n = (1, 0, \dots, 0, -1) \in X^+(T_n)$ of the traceless adjoint representation of
$\mathrm{GL}_n$. -/
@[expose]
def adjointDominantWeight (n : ℕ) (hn : 2 ≤ n) : DominantWeight n :=
  ⟨fun i : Fin n ↦ if (i : ℕ) = 0 then 1 else if (i : ℕ) = n - 1 then -1 else 0, fun i j hij ↦ by
    have : (i : ℕ) < n := i.isLt; have : (j : ℕ) < n := j.isLt; have : (i : ℕ) ≤ j := hij
    dsimp only; split_ifs <;> omega⟩

/-- Definitional unfolding of `TauCeti.adjointDominantWeight`. -/
theorem adjointDominantWeight_def (n : ℕ) (hn : 2 ≤ n) :
    adjointDominantWeight n hn =
      ⟨fun i : Fin n ↦ if (i : ℕ) = 0 then 1 else if (i : ℕ) = n - 1 then -1 else 0,
        (adjointDominantWeight n hn).property⟩ := rfl

/-- Entrywise formula for `TauCeti.adjointDominantWeight n hn`: $1$ at index $0$, $-1$ at index
$n - 1$, and $0$ elsewhere. -/
@[simp, grind =]
theorem adjointDominantWeight_apply (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    (adjointDominantWeight n hn).val i =
      if (i : ℕ) = 0 then 1 else if (i : ℕ) = n - 1 then -1 else 0 := rfl

/-- Proof-free specialization of `TauCeti.adjointDominantWeight` at rank $m + 2$. -/
abbrev adjointDominantWeightSucc (m : ℕ) : DominantWeight (m + 2) :=
  adjointDominantWeight (m + 2) (by omega)

/-- The adjoint dominant weight $\theta_n$ is self-contragredient ($\theta_n^\vee = \theta_n$). -/
@[simp]
theorem dual_adjointDominantWeight (n : ℕ) (hn : 2 ≤ n) :
    (adjointDominantWeight n hn).dual = adjointDominantWeight n hn := by
  ext i
  rw [DominantWeight.dual_apply, adjointDominantWeight_apply, adjointDominantWeight_apply,
    Fin.val_rev]
  have : (i : ℕ) < n := i.isLt; split_ifs <;> omega

/-- The determinant shift of the adjoint dominant weight $\theta_n$ ($n \ge 2$) is $-1$. -/
@[simp]
theorem detShift_adjointDominantWeight (n : ℕ) (hn : 2 ≤ n) :
    (adjointDominantWeight n hn).detShift = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [DominantWeight.detShift_succ, adjointDominantWeight_apply]; simp [Fin.val_last]

private theorem rowLen_detShiftShape_adjointDominantWeight (n : ℕ) (hn : 2 ≤ n) (i : ℕ) :
    (adjointDominantWeight n hn).detShiftShape.rowLen i =
      if i = 0 then 2 else if i + 1 < n then 1 else 0 := by
  by_cases hi : i < n
  · have h := DominantWeight.rowLen_detShiftShape (adjointDominantWeight n hn) ⟨i, hi⟩
    rw [detShift_adjointDominantWeight n hn, adjointDominantWeight_apply] at h
    rw [h]; dsimp only; split_ifs <;> omega
  · rw [DominantWeight.rowLen_detShiftShape_eq_zero_of_le _ (by omega)]; split_ifs <;> omega

private theorem card_detShiftShape_adjointDominantWeight (n : ℕ) (hn : 2 ≤ n) :
    (adjointDominantWeight n hn).detShiftShape.card = n := by
  rw [YoungDiagram.card_eq_sum_range_rowLen _ (DominantWeight.colLen_zero_detShiftShape_le _)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∑ x ∈ Finset.range m,
      (adjointDominantWeight (m + 2) hn).detShiftShape.rowLen (x + 1) = m := by
    trans ∑ x ∈ Finset.range m, 1
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      rw [rowLen_detShiftShape_adjointDominantWeight,
        ite_eq_right (by omega : x + 1 ≠ 0), ite_eq_left (by omega : x + 1 + 1 < m + 2)]
    · simp
  have h0 : (adjointDominantWeight (m + 2) hn).detShiftShape.rowLen 0 = 2 := by
    rw [rowLen_detShiftShape_adjointDominantWeight]; simp
  have hm1 : (adjointDominantWeight (m + 2) hn).detShiftShape.rowLen (m + 1) = 0 := by
    rw [rowLen_detShiftShape_adjointDominantWeight]; split_ifs <;> omega
  rw [hmid, h0, hm1]

private theorem esymm_one_mul_schur_ones_pred (n : ℕ) (hn : 2 ≤ n) :
    esymm (Fin n) ℂ 1 * diagramSchurPoly n ℂ (ofPartition (Nat.Partition.ones (n - 1))) =
      diagramSchurPoly n ℂ (ofPartition (Nat.Partition.ones n)) +
        diagramSchurPoly n ℂ (adjointDominantWeight n hn).detShiftShape := by
  classical
  have hpieri := esymm_mul_diagramSchurPoly (R := ℂ) (N := n)
    (ofPartition (Nat.Partition.ones (n - 1))) 1
  rw [card_ofPartition, show n - 1 + 1 = n by omega] at hpieri; rw [hpieri]
  set p₁ : n.Partition := Nat.Partition.ones n
  set p₂ := (adjointDominantWeight n hn).detShiftShape.toPartition
    (card_detShiftShape_adjointDominantWeight n hn)
  have hp_ne : p₁ ≠ p₂ := fun heq ↦ by
    have h0 := congrArg (fun p : n.Partition ↦ (ofPartition p).rowLen 0) heq
    simp only [p₁, p₂, ofPartition_toPartition, rowLen_ofPartition_ones_eq,
      rowLen_detShiftShape_adjointDominantWeight] at h0
    split_ifs at h0; omega
  have hfilter : (Finset.univ.filter fun μ : n.Partition ↦
      (ofPartition μ).IsVerticalStrip (ofPartition (Nat.Partition.ones (n - 1)))) = {p₁, p₂} := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hvs
      have hμcol : (ofPartition μ).colLen 0 ≤ n := by
        by_contra hgt
        have hmem := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hgt)
        have hle := Finset.card_le_card (show (Finset.range (n + 1)).map
            ⟨fun i ↦ (i, 0), fun _ _ h ↦ by simpa using h⟩ ⊆ (ofPartition μ).cells from
            fun c hc ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hc
          exact (YoungDiagram.mem_cells _).mpr
            ((ofPartition μ).up_left_mem (by linarith [Finset.mem_range.mp hi]) le_rfl hmem))
        have hcard_μ : (ofPartition μ).cells.card = n := card_ofPartition μ
        simp only [Finset.card_map, Finset.card_range] at hle; omega
      have hcard_len := hvs.card_eq_add_card_lengthenedRows (N := n) hμcol
      rw [card_ofPartition, card_ofPartition] at hcard_len
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (by omega :
        (YoungDiagram.lengthenedRows n (ofPartition μ)
          (ofPartition (Nat.Partition.ones (n - 1)))).card = 1)
      have hjmem : (ofPartition (Nat.Partition.ones (n - 1))).rowLen j < (ofPartition μ).rowLen j :=
        YoungDiagram.mem_lengthenedRows.mp (by simp [hj])
      have hj_cases : (j : ℕ) = 0 ∨ (j : ℕ) = n - 1 := by
        by_contra hne; push Not at hne
        have hjlt : (j : ℕ) < n := j.isLt
        let j_prev : Fin n := ⟨(j : ℕ) - 1, by omega⟩
        have hj_prev_val : (j_prev : ℕ) = (j : ℕ) - 1 := rfl
        have hprev_not : ¬ (ofPartition (Nat.Partition.ones (n - 1))).rowLen ((j : ℕ) - 1) <
            (ofPartition μ).rowLen ((j : ℕ) - 1) := by
          rw [← hj_prev_val, ← YoungDiagram.mem_lengthenedRows, hj, Finset.mem_singleton,
            Fin.ext_iff, hj_prev_val]; omega
        have h1 := hvs.rowLen_eq_add_ite (j : ℕ)
        have h2 := hvs.rowLen_eq_add_ite ((j : ℕ) - 1)
        have hanti := (ofPartition μ).rowLen_anti ((j : ℕ) - 1) (j : ℕ) (by omega)
        rw [ite_eq_left hjmem, rowLen_ofPartition_ones_eq, ite_eq_left (by omega)] at h1
        rw [ite_eq_right hprev_not, rowLen_ofPartition_ones_eq, ite_eq_left (by omega)] at h2
        omega
      have hrow_μ : ∀ i : ℕ, (ofPartition μ).rowLen i =
          (ofPartition (Nat.Partition.ones (n - 1))).rowLen i +
            if i = (j : ℕ) then 1 else 0 := fun i ↦ by
        by_cases hi : i < n
        · have h1 := hvs.rowLen_eq_add_ite i
          have hmem_iff : (ofPartition (Nat.Partition.ones (n - 1))).rowLen i <
              (ofPartition μ).rowLen i ↔ i = (j : ℕ) := by
            simpa [YoungDiagram.mem_lengthenedRows, Fin.ext_iff] using Finset.ext_iff.mp hj ⟨i, hi⟩
          simpa only [hmem_iff] using h1
        · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (hμcol.trans (by omega)),
            rowLen_ofPartition_ones_eq]
          have : (j : ℕ) < n := j.isLt; split_ifs <;> omega
      rcases hj_cases with hj0 | hjn
      · right; apply YoungDiagram.ofPartition_injective; rw [ofPartition_toPartition]
        apply YoungDiagram.rowLen_injective; funext i
        rw [hrow_μ, hj0, rowLen_ofPartition_ones_eq, rowLen_detShiftShape_adjointDominantWeight]
        split_ifs <;> omega
      · left; apply YoungDiagram.ofPartition_injective; apply YoungDiagram.rowLen_injective
        funext i; dsimp only [p₁]
        rw [hrow_μ, hjn, rowLen_ofPartition_ones_eq, rowLen_ofPartition_ones_eq]
        split_ifs <;> omega
    · rintro (rfl | rfl) <;> rw [YoungDiagram.isVerticalStrip_iff] <;> intro i
      · simp only [p₁, rowLen_ofPartition_ones_eq]; split_ifs <;> omega
      · simp only [p₂, ofPartition_toPartition, rowLen_ofPartition_ones_eq,
          rowLen_detShiftShape_adjointDominantWeight]; split_ifs <;> omega
  rw [hfilter, Finset.sum_pair hp_ne]
  simp [p₁, p₂, ofPartition_toPartition]

private theorem inv_det_mul_eval_esymm_pred {n : ℕ} (hn : 1 ≤ n) (t : Fin n → ℂˣ) :
    (((∏ i, t i) ^ (-1 : ℤ) : ℂˣ) : ℂ) *
      eval (fun i : Fin n ↦ (t i : ℂ)) (esymm (Fin n) ℂ (n - 1)) =
        ∑ j : Fin n, (t j : ℂ)⁻¹ := by
  rw [esymm, eval_sum, Finset.mul_sum]; symm
  refine Finset.sum_bij (fun j _ ↦ Finset.univ.erase j) ?_ ?_ ?_ ?_
  · intro j _; simp [Finset.mem_powersetCard, Finset.card_erase_of_mem]
  · intro j₁ _ j₂ _ h; by_contra hne
    exact Finset.notMem_erase j₁ Finset.univ
      (h ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩)
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (Finset.univ \ s).card = 1 by
      rw [Finset.card_sdiff_of_subset hs.1, Finset.card_fin, hs.2]; omega)
    refine ⟨j, Finset.mem_univ j, Finset.ext fun x ↦ ?_⟩
    have hxj := Finset.ext_iff.mp hj x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_erase] at hxj ⊢
    tauto
  · intro j _
    rw [eval_prod]; simp only [eval_X]
    have hprod :=
      (Finset.mul_prod_erase Finset.univ (fun x : Fin n ↦ (t x : ℂ)) (Finset.mem_univ j)).symm
    have hinv : (((∏ i, t i) ^ (-1 : ℤ) : ℂˣ) : ℂ) = (∏ i : Fin n, (t i : ℂ))⁻¹ := by
      rw [_root_.zpow_neg_one, Units.val_inv_eq_inv_val, Units.coe_prod]
    have hne : (∏ x ∈ Finset.univ.erase j, (t x : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x _ ↦ Units.ne_zero (t x)
    rw [hinv, hprod, mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- **Adjoint tensor-product decomposition**: for every integer $n \ge 2$, the tensor product
$\mathbb{C}^n \otimes_{\mathbb{C}} (\mathbb{C}^n)^*$ of the standard representation of
$\mathrm{GL}_n(\mathbb{C})$ with its contragredient splits as the direct sum of the trivial
representation $\mathbb{C}_{\mathrm{triv}}$ and the traceless adjoint Weyl module
$V_{\theta_n}(\mathbb{C})$. -/
theorem nonempty_equiv_stdRep_tprod_stdDualRep (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (((stdRep ℂ n).tprod (stdDualRep ℂ n)).Equiv
      ((Representation.trivial ℂ (GL (Fin n) ℂ) ℂ).prod
        (rationalWeylRep ℂ n (adjointDominantWeight n hn)))) := by
  let W := ↥(weylModuleOfShape ℂ n (adjointDominantWeight n hn).detShiftShape).toSubmodule
  let _ : AddCommGroup W := inferInstance
  let _ : AddCommGroup (TensorProduct ℂ (Fin n → ℂ) (Module.Dual ℂ (Fin n → ℂ))) :=
    TensorProduct.addCommGroup (R := ℂ) (M := Fin n → ℂ) (N := Module.Dual ℂ (Fin n → ℂ))
  have hstd : IsRationalRep (stdRep ℂ n) := (isPolynomialRep_stdRep n).isRationalRep
  have hdual : IsRationalRep (stdDualRep ℂ n) := by rw [stdDualRep_eq_dual]; exact hstd.dual
  have htriv : IsRationalRep (Representation.trivial ℂ (GL (Fin n) ℂ) ℂ) :=
    (isPolynomialRep_trivial n ℂ).isRationalRep
  have hadj : IsRationalRep (rationalWeylRep ℂ n (adjointDominantWeight n hn)) :=
    isRationalRep_rationalWeylRep n _
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (hstd.tprod hdual) (htriv.prod hadj) fun t ↦ ?_
  have hlhs : ((stdRep ℂ n).tprod (stdDualRep ℂ n)).character (GeneralLinearGroup.diagonal t) =
      (∑ i : Fin n, (t i : ℂ)) * ∑ j : Fin n, (t j : ℂ)⁻¹ := by
    refine (congrFun (Representation.char_tensor (V := Fin n → ℂ) (W := Module.Dual ℂ (Fin n → ℂ))
      (stdRep ℂ n) (stdDualRep ℂ n)) (GeneralLinearGroup.diagonal t)).trans ?_
    simp [char_stdRep, char_stdDualRep, ← map_inv]
  have hrhs : ((Representation.trivial ℂ (GL (Fin n) ℂ) ℂ).prod
        (rationalWeylRep ℂ n (adjointDominantWeight n hn))).character
          (GeneralLinearGroup.diagonal t) =
      1 + (((∏ i, t i) ^ (-1 : ℤ) : ℂˣ) : ℂ) * eval (fun i : Fin n ↦ (t i : ℂ))
        (diagramSchurPoly n ℂ (adjointDominantWeight n hn).detShiftShape) := by
    refine (Representation.char_prod (V := ℂ) (W := W)
      (Representation.trivial ℂ (GL (Fin n) ℂ) ℂ)
      (rationalWeylRep ℂ n (adjointDominantWeight n hn))
        (GeneralLinearGroup.diagonal t)).trans ?_
    rw [Representation.char_trivial, Module.finrank_self, Nat.cast_one,
      char_rationalWeylRep_diagonal_eq_eval_diagramSchurPoly, detShift_adjointDominantWeight]
  rw [hlhs, hrhs]
  have hpieri := congrArg (eval (fun i : Fin n ↦ (t i : ℂ))) (esymm_one_mul_schur_ones_pred n hn)
  rw [eval_mul, eval_add, diagramSchurPoly_eq_esymm_of_rowLen_le_one
      (YoungDiagram.rowLen_ofPartition_ones_le_one (n - 1) 0), card_ofPartition,
    diagramSchurPoly_eq_esymm_of_rowLen_le_one
      (YoungDiagram.rowLen_ofPartition_ones_le_one n 0), card_ofPartition, esymm_one,
    eval_sum] at hpieri
  simp only [eval_X] at hpieri
  have hesn : eval (fun i : Fin n ↦ (t i : ℂ)) (esymm (Fin n) ℂ n) = ∏ i : Fin n, (t i : ℂ) := by
    rw [esymm, eval_sum]
    have hpcard : (Finset.powersetCard n (Finset.univ : Finset (Fin n))) = {Finset.univ} := by
      ext s
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hs ↦ Finset.eq_univ_of_card s (by simpa using hs), fun hs ↦ by simp [hs]⟩
    rw [hpcard, Finset.sum_singleton, eval_prod]; simp
  rw [hesn] at hpieri
  have hmul : (((∏ i, t i) ^ (-1 : ℤ) : ℂˣ) : ℂ) *
      ((∑ x : Fin n, (t x : ℂ)) * eval (fun i : Fin n ↦ (t i : ℂ)) (esymm (Fin n) ℂ (n - 1))) =
    (((∏ i, t i) ^ (-1 : ℤ) : ℂˣ) : ℂ) *
      (∏ i : Fin n, (t i : ℂ) + eval (fun i : Fin n ↦ (t i : ℂ))
        (diagramSchurPoly n ℂ (adjointDominantWeight n hn).detShiftShape)) :=
    congrArg (fun x ↦ (((∏ i, t i) ^ (-1 : ℤ) : ℂˣ) : ℂ) * x) hpieri
  rw [mul_left_comm, inv_det_mul_eval_esymm_pred (by omega) t, mul_add] at hmul
  rw [_root_.zpow_neg_one, Units.val_inv_eq_inv_val, Units.coe_prod] at hmul ⊢
  rw [inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun x _ ↦ Units.ne_zero (t x))] at hmul
  exact hmul

/-- Subtraction-free Weyl dimension identity for the adjoint dominant weight $\theta_n$ ($n \ge 2$):
$d_{\mathrm{A}}(\theta_n) + 1 = n^2$. -/
theorem weylDimension_adjointDominantWeight_add_one (n : ℕ) (hn : 2 ≤ n) :
    weylDimension (adjointDominantWeight n hn) + 1 = n ^ 2 := by
  let W := ↥(weylModuleOfShape ℂ n (adjointDominantWeight n hn).detShiftShape).toSubmodule
  let _ : AddCommGroup W := inferInstance; have : Module.Free ℂ W := .of_divisionRing ℂ W
  have : Module.Finite ℂ W := (isPolynomialRep_weylRepOfShape n _).finite
  obtain ⟨e⟩ := nonempty_equiv_stdRep_tprod_stdDualRep n hn
  have hfr := e.toLinearEquiv.finrank_eq
  have hdim : Module.finrank ℂ W = weylDimension (adjointDominantWeight n hn) :=
    finrank_rationalWeylFDRep ℂ n (adjointDominantWeight n hn)
  rw [Module.finrank_tensorProduct, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fin_fun, Subspace.dual_finrank_eq, Module.finrank_fin_fun, hdim, ← sq] at hfr
  omega

/-- For $n \ge 2$, the Type A Weyl dimension of $\theta_n = (1, 0, \dots, 0, -1)$ is $n^2 - 1$. -/
@[simp]
theorem weylDimension_adjointDominantWeight (n : ℕ) (hn : 2 ≤ n) :
    weylDimension (adjointDominantWeight n hn) = n ^ 2 - 1 := by
  have := weylDimension_adjointDominantWeight_add_one n hn; omega

end Adjoint

end TauCeti
