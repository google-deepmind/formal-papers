module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Submodule Quotient Sections and Kernel-Intersection Equivalences

This module develops quotient-lift injectivity criteria, linear right inverses of quotient
projections onto projective quotient modules, preimage-to-intersection and kernel-to-intersection
linear equivalences together with their cardinal and finite rank identities, quotient-map range
identities, and a concrete non-degenerate witness over $\mathbb{Z}$.

## Main declarations

- `Submodule.comapEquivInfRange`: $k$-linear equivalence
  $\varphi^{-1}(W) \simeq_k W \cap \mathrm{im}(\varphi)$ for an injective $k$-linear map
  $\varphi : V \hookrightarrow U$ over a semiring $k$, with `Submodule.comapEquivInfRange_def`,
  `Submodule.coe_comapEquivInfRange_apply`, `Submodule.comapEquivInfRange_symm_apply`,
  `Submodule.apply_comapEquivInfRange_symm_apply`,
  `Submodule.lift_rank_comap_eq_lift_rank_inf_range`, `Submodule.rank_comap_eq_rank_inf_range`, and
  `Submodule.finrank_comap_eq_finrank_inf_range`.
- `Submodule.injective_liftQ_iff`, `Submodule.injective_liftQ_ker`: injectivity criteria for
  quotient lifts constructed via `Submodule.liftQ`.
- `Submodule.mkQSection`: $K_0$-linear right inverse $(U \mathbin{/\mkern-5mu/} K) \to U$ to
  `Submodule.mkQ` when $U / K$ is projective over a ring $K_0$, with `Submodule.mkQSection_def`,
  `Submodule.mkQ_comp_mkQSection`, `Submodule.mkQ_mkQSection_apply`,
  `Submodule.quotient_mk_mkQSection_apply`, and `Submodule.injective_mkQSection`.
- `Submodule.ker_mkQ_comp`, `Submodule.kerMkQCompEquivInfRange`: kernel characterization
  $\ker(\pi_W \circ \varphi) = \varphi^{-1}(W)$ over a ring $k$ (requiring additive group structure
  only on the codomain $U$) and $k$-linear equivalence
  $\ker(\pi_W \circ \varphi) \simeq_k W \cap \mathrm{im}(\varphi)$ for injective $\varphi$, with
  `Submodule.kerMkQCompEquivInfRange_def`, `Submodule.coe_kerMkQCompEquivInfRange_apply`,
  `Submodule.kerMkQCompEquivInfRange_symm_apply`,
  `Submodule.apply_kerMkQCompEquivInfRange_symm_apply`,
  `Submodule.lift_rank_ker_mkQ_comp_eq_lift_rank_inf_range`,
  `Submodule.rank_ker_mkQ_comp_eq_rank_inf_range`, and
  `Submodule.finrank_ker_mkQ_comp_eq_finrank_inf_range`.
- `Submodule.range_mapQ_eq_range_mkQ_comp`: equality of the range of `Submodule.mapQ` with the
  range of $\pi_W \circ \varphi$.
- `Submodule.intMulTwoKerMkQCompEquiv`, `Submodule.intThreeMemKerMkQCompMulTwo`,
  `Submodule.coe_intMulTwoKerMkQCompEquiv_three`,
  `Submodule.intMulTwoKerMkQCompEquiv_three_ne_zero`: non-degenerate witness over $\mathbb{Z}$.
-/

@[expose] public section

namespace Submodule

section ComapInfRange

universe w u v

variable {k : Type w} {V : Type u} {U : Type v} [Semiring k] [AddCommMonoid V] [AddCommMonoid U]
  [Module k V] [Module k U]

/-- Given an injective $k$-linear map $\varphi : V \hookrightarrow U$ between modules over a
semiring $k$ and a submodule $W \le U$, restricting $\varphi$ yields a $k$-linear equivalence
between the preimage $\varphi^{-1}(W)$ (`Submodule.comap`) and $W \cap \mathrm{im}(\varphi)$. -/
noncomputable def comapEquivInfRange (φ : V →ₗ[k] U) (hφ : Function.Injective φ)
    (W : Submodule k U) :
    W.comap φ ≃ₗ[k] ↥(W ⊓ LinearMap.range φ) :=
  (W.comap φ).equivMapOfInjective φ hφ ≪≫ₗ
    LinearEquiv.ofEq _ _ (by rw [Submodule.map_comap_eq, inf_comm])

/-- Definitional unfolding of `Submodule.comapEquivInfRange` as `Submodule.equivMapOfInjective`
followed by `LinearEquiv.ofEq`. -/
theorem comapEquivInfRange_def (φ : V →ₗ[k] U) (hφ : Function.Injective φ)
    (W : Submodule k U) :
    comapEquivInfRange φ hφ W =
      ((W.comap φ).equivMapOfInjective φ hφ ≪≫ₗ
        LinearEquiv.ofEq _ _ (by rw [Submodule.map_comap_eq, inf_comm])) :=
  rfl

/-- Applying `Submodule.comapEquivInfRange` to $x \in \varphi^{-1}(W)$ evaluates in $U$ to
$\varphi(x)$. -/
@[simp, grind =]
theorem coe_comapEquivInfRange_apply (φ : V →ₗ[k] U) (hφ : Function.Injective φ)
    (W : Submodule k U) (x : W.comap φ) :
    (comapEquivInfRange φ hφ W x : U) = φ x :=
  rfl

/-- Applying the inverse of `Submodule.comapEquivInfRange` to $\varphi(x) \in W \cap
\mathrm{im}(\varphi)$ for $x \in \varphi^{-1}(W)$ recovers $x$. -/
@[simp]
theorem comapEquivInfRange_symm_apply (φ : V →ₗ[k] U) (hφ : Function.Injective φ)
    (W : Submodule k U) (x : W.comap φ) (hx : φ x.val ∈ W ⊓ LinearMap.range φ) :
    (comapEquivInfRange φ hφ W).symm ⟨φ x.val, hx⟩ = x :=
  (comapEquivInfRange φ hφ W).symm_apply_apply x

/-- Applying $\varphi$ to the inverse of `Submodule.comapEquivInfRange` at any
$y \in W \cap \mathrm{im}(\varphi)$ recovers $y$. -/
@[simp, grind =]
theorem apply_comapEquivInfRange_symm_apply (φ : V →ₗ[k] U) (hφ : Function.Injective φ)
    (W : Submodule k U) (y : ↥(W ⊓ LinearMap.range φ)) :
    φ ((comapEquivInfRange φ hφ W).symm y : V) = y :=
  (coe_comapEquivInfRange_apply φ hφ W _).symm.trans
    (congrArg Subtype.val ((comapEquivInfRange φ hφ W).apply_symm_apply y))

/-- For an injective $k$-linear map $\varphi : V \hookrightarrow U$ over a semiring $k$ and a
submodule $W \le U$, `Module.rank` of $\varphi^{-1}(W)$ equals `Module.rank` of
$W \cap \mathrm{im}(\varphi)$ up to `Cardinal.lift`. -/
theorem lift_rank_comap_eq_lift_rank_inf_range (φ : V →ₗ[k] U) (hφ : Function.Injective φ)
    (W : Submodule k U) :
    Cardinal.lift.{v} (Module.rank k (W.comap φ)) =
      Cardinal.lift.{u} (Module.rank k ↥(W ⊓ LinearMap.range φ)) :=
  (comapEquivInfRange φ hφ W).lift_rank_eq

/-- For an injective $k$-linear map $\varphi : V_1 \hookrightarrow U_1$ between modules in the same
universe over a semiring $k$ and a submodule $W \le U_1$, `Module.rank` of $\varphi^{-1}(W)$ equals
`Module.rank` of $W \cap \mathrm{im}(\varphi)$. -/
theorem rank_comap_eq_rank_inf_range {V₁ U₁ : Type u} [AddCommMonoid V₁] [AddCommMonoid U₁]
    [Module k V₁] [Module k U₁] (φ : V₁ →ₗ[k] U₁) (hφ : Function.Injective φ)
    (W : Submodule k U₁) :
    Module.rank k (W.comap φ) = Module.rank k ↥(W ⊓ LinearMap.range φ) :=
  (comapEquivInfRange φ hφ W).rank_eq

/-- For an injective $k$-linear map $\varphi : V \hookrightarrow U$ over a semiring $k$ and a
submodule $W \le U$, `Module.finrank` of $\varphi^{-1}(W)$ equals `Module.finrank` of
$W \cap \mathrm{im}(\varphi)$; in particular, their finite ranks coincide whenever both submodules
are finite free $k$-modules, and both sides take the value $0$ when the common cardinal rank is
infinite. -/
theorem finrank_comap_eq_finrank_inf_range (φ : V →ₗ[k] U) (hφ : Function.Injective φ)
    (W : Submodule k U) :
    Module.finrank k (W.comap φ) = Module.finrank k ↥(W ⊓ LinearMap.range φ) :=
  (comapEquivInfRange φ hφ W).finrank_eq

end ComapInfRange

section QuotientLiftInjectivity

variable {k U W : Type*} [Ring k] [AddCommGroup U] [AddCommGroup W] [Module k U] [Module k W]

/-- For a submodule $K \le \ker(\varphi)$ of a left $k$-module $U$ over a ring $k$, the descended
$k$-linear map $U / K \to W$ constructed via `Submodule.liftQ` is injective if and only if
$\ker(\varphi) \le K$. -/
@[simp, grind =]
theorem injective_liftQ_iff (K : Submodule k U) (φ : U →ₗ[k] W) (hK : K ≤ LinearMap.ker φ) :
    Function.Injective (K.liftQ φ hK) ↔ LinearMap.ker φ ≤ K := by
  rw [← LinearMap.ker_eq_bot, ker_liftQ, ← le_bot_iff, map_le_iff_le_comap, comap_bot, ker_mkQ]

/-- Descending a $k$-linear map $\varphi : U \to W$ over a ring $k$ through the quotient by its
full kernel $\ker(\varphi)$ via `Submodule.liftQ` yields an injective $k$-linear map
$(U / \ker(\varphi)) \hookrightarrow W$. -/
theorem injective_liftQ_ker (φ : U →ₗ[k] W) :
    Function.Injective ((LinearMap.ker φ).liftQ φ le_rfl) :=
  (injective_liftQ_iff (LinearMap.ker φ) φ le_rfl).mpr le_rfl

end QuotientLiftInjectivity

section ProjectiveQuotientSection

variable {K₀ U : Type*} [Ring K₀] [AddCommGroup U] [Module K₀ U]
variable (K : Submodule K₀ U) [Module.Projective K₀ (U ⧸ K)]

/-- Over a ring $K_0$, any submodule $K \le U$ whose quotient module $U / K$ satisfies
`Module.Projective` admits a $K_0$-linear section $(U / K) \to U$ right-inverse to the canonical
quotient projection `Submodule.mkQ`. -/
noncomputable def mkQSection : (U ⧸ K) →ₗ[K₀] U :=
  Classical.choose (Module.projective_lifting_property K.mkQ LinearMap.id K.mkQ_surjective)

/-- Definitional unfolding of `Submodule.mkQSection` via `Module.projective_lifting_property`
applied to `Submodule.mkQ` and `LinearMap.id`. -/
theorem mkQSection_def :
    K.mkQSection =
      Classical.choose (Module.projective_lifting_property K.mkQ LinearMap.id K.mkQ_surjective) :=
  rfl

/-- `Submodule.mkQSection` is a right inverse to `Submodule.mkQ` under linear map composition. -/
@[simp]
theorem mkQ_comp_mkQSection : K.mkQ ∘ₗ K.mkQSection = LinearMap.id :=
  Classical.choose_spec (Module.projective_lifting_property K.mkQ LinearMap.id K.mkQ_surjective)

/-- Evaluating `Submodule.mkQ` on `Submodule.mkQSection` at $q \in U / K$ recovers $q$. -/
@[grind =]
theorem mkQ_mkQSection_apply (q : U ⧸ K) : K.mkQ (K.mkQSection q) = q :=
  DFunLike.congr_fun K.mkQ_comp_mkQSection q

/-- Taking the quotient class via `Submodule.Quotient.mk` of `Submodule.mkQSection` at
$q \in U / K$ recovers $q$. -/
@[simp, grind =]
theorem quotient_mk_mkQSection_apply (q : U ⧸ K) :
    Submodule.Quotient.mk (K.mkQSection q) = q :=
  K.mkQ_mkQSection_apply q

/-- The $K_0$-linear quotient section `Submodule.mkQSection` from $U / K$ to $U$ is injective. -/
theorem injective_mkQSection : Function.Injective K.mkQSection :=
  Function.RightInverse.injective K.mkQ_mkQSection_apply

end ProjectiveQuotientSection

section QuotientKernelIntersection

universe w u v

variable {k : Type w} {V : Type u} {U : Type v} [Ring k] [AddCommMonoid V] [AddCommGroup U]
  [Module k V] [Module k U]

/-- Given a $k$-linear map $\varphi : V \to U$ from an additive-monoid $k$-module $V$ to an
additive-group $k$-module $U$ over a ring $k$ and a submodule $W \le U$, the kernel of
`W.mkQ ∘ₗ φ` equals the preimage $\varphi^{-1}(W)$ (`Submodule.comap`). -/
@[simp, grind =]
theorem ker_mkQ_comp (φ : V →ₗ[k] U) (W : Submodule k U) :
    LinearMap.ker (W.mkQ ∘ₗ φ) = W.comap φ := by
  rw [LinearMap.ker_comp, Submodule.ker_mkQ]

/-- Given an injective $k$-linear map $\varphi : V \hookrightarrow U$ from an additive-monoid
$k$-module $V$ to an additive-group $k$-module $U$ over a ring $k$ and a submodule $W \le U$,
restricting $\varphi$ yields a $k$-linear equivalence between $\ker(\pi_W \circ \varphi)$ and
$W \cap \mathrm{im}(\varphi)$. -/
noncomputable def kerMkQCompEquivInfRange (φ : V →ₗ[k] U) (hφ : Function.Injective φ)
    (W : Submodule k U) :
    LinearMap.ker (W.mkQ ∘ₗ φ) ≃ₗ[k] ↥(W ⊓ LinearMap.range φ) :=
  LinearEquiv.ofEq _ _ (ker_mkQ_comp φ W) ≪≫ₗ comapEquivInfRange φ hφ W

/-- Definitional unfolding of `Submodule.kerMkQCompEquivInfRange` as `LinearEquiv.ofEq` along
`Submodule.ker_mkQ_comp` composed with `Submodule.comapEquivInfRange`. -/
theorem kerMkQCompEquivInfRange_def (φ : V →ₗ[k] U) (hφ : Function.Injective φ)
    (W : Submodule k U) :
    kerMkQCompEquivInfRange φ hφ W =
      (LinearEquiv.ofEq _ _ (ker_mkQ_comp φ W) ≪≫ₗ comapEquivInfRange φ hφ W) :=
  rfl

/-- Applying `Submodule.kerMkQCompEquivInfRange` to $x \in \ker(\pi_W \circ \varphi)$ evaluates in
$U$ to $\varphi(x)$. -/
@[simp, grind =]
theorem coe_kerMkQCompEquivInfRange_apply (φ : V →ₗ[k] U) (hφ : Function.Injective φ)
    (W : Submodule k U) (x : LinearMap.ker (W.mkQ ∘ₗ φ)) :
    (kerMkQCompEquivInfRange φ hφ W x : U) = φ x :=
  rfl

/-- Applying the inverse of `Submodule.kerMkQCompEquivInfRange` to $\varphi(x) \in W \cap
\mathrm{im}(\varphi)$ for $x \in \ker(\pi_W \circ \varphi)$ recovers $x$. -/
@[simp]
theorem kerMkQCompEquivInfRange_symm_apply (φ : V →ₗ[k] U) (hφ : Function.Injective φ)
    (W : Submodule k U) (x : LinearMap.ker (W.mkQ ∘ₗ φ))
    (hx : φ x.val ∈ W ⊓ LinearMap.range φ) :
    (kerMkQCompEquivInfRange φ hφ W).symm ⟨φ x.val, hx⟩ = x :=
  (kerMkQCompEquivInfRange φ hφ W).symm_apply_apply x

/-- Applying $\varphi$ to the inverse of `Submodule.kerMkQCompEquivInfRange` at any
$y \in W \cap \mathrm{im}(\varphi)$ recovers $y$. -/
@[simp, grind =]
theorem apply_kerMkQCompEquivInfRange_symm_apply (φ : V →ₗ[k] U) (hφ : Function.Injective φ)
    (W : Submodule k U) (y : ↥(W ⊓ LinearMap.range φ)) :
    φ ((kerMkQCompEquivInfRange φ hφ W).symm y : V) = y :=
  (coe_kerMkQCompEquivInfRange_apply φ hφ W _).symm.trans
    (congrArg Subtype.val ((kerMkQCompEquivInfRange φ hφ W).apply_symm_apply y))

/-- For an injective $k$-linear map $\varphi : V \hookrightarrow U$ from an additive-monoid
$k$-module $V$ to an additive-group $k$-module $U$ over a ring $k$ and a submodule $W \le U$,
`Module.rank` of $\ker(\pi_W \circ \varphi)$ equals `Module.rank` of
$W \cap \mathrm{im}(\varphi)$ up to `Cardinal.lift`. -/
theorem lift_rank_ker_mkQ_comp_eq_lift_rank_inf_range (φ : V →ₗ[k] U) (hφ : Function.Injective φ)
    (W : Submodule k U) :
    Cardinal.lift.{v} (Module.rank k (LinearMap.ker (W.mkQ ∘ₗ φ))) =
      Cardinal.lift.{u} (Module.rank k ↥(W ⊓ LinearMap.range φ)) :=
  (kerMkQCompEquivInfRange φ hφ W).lift_rank_eq

/-- For an injective $k$-linear map $\varphi : V_1 \hookrightarrow U_1$ from an additive-monoid
$k$-module $V_1$ to an additive-group $k$-module $U_1$ in the same universe over a ring $k$ and a
submodule $W \le U_1$, `Module.rank` of $\ker(\pi_W \circ \varphi)$ equals `Module.rank` of
$W \cap \mathrm{im}(\varphi)$. -/
theorem rank_ker_mkQ_comp_eq_rank_inf_range {V₁ U₁ : Type u} [AddCommMonoid V₁] [AddCommGroup U₁]
    [Module k V₁] [Module k U₁] (φ : V₁ →ₗ[k] U₁) (hφ : Function.Injective φ)
    (W : Submodule k U₁) :
    Module.rank k (LinearMap.ker (W.mkQ ∘ₗ φ)) =
      Module.rank k ↥(W ⊓ LinearMap.range φ) :=
  (kerMkQCompEquivInfRange φ hφ W).rank_eq

/-- For an injective $k$-linear map $\varphi : V \hookrightarrow U$ from an additive-monoid
$k$-module $V$ to an additive-group $k$-module $U$ over a ring $k$ and a submodule $W \le U$,
`Module.finrank` of $\ker(\pi_W \circ \varphi)$ equals `Module.finrank` of
$W \cap \mathrm{im}(\varphi)$; in particular, their finite ranks coincide whenever both submodules
are finite free $k$-modules, and both sides take the value $0$ when the common cardinal rank is
infinite. -/
theorem finrank_ker_mkQ_comp_eq_finrank_inf_range (φ : V →ₗ[k] U) (hφ : Function.Injective φ)
    (W : Submodule k U) :
    Module.finrank k (LinearMap.ker (W.mkQ ∘ₗ φ)) =
      Module.finrank k ↥(W ⊓ LinearMap.range φ) :=
  (kerMkQCompEquivInfRange φ hφ W).finrank_eq

end QuotientKernelIntersection

section QuotientMapRange

variable {k V U : Type*} [Ring k] [AddCommGroup V] [AddCommGroup U] [Module k V] [Module k U]

/-- Given submodules $\Lambda \le V$ and $W \le U$ of additive-group $k$-modules over a ring $k$
with $\Lambda \le \varphi^{-1}(W)$, the induced quotient linear map
$V / \Lambda \to U / W$ constructed via `Submodule.mapQ` has the same range as
`W.mkQ ∘ₗ φ`. -/
theorem range_mapQ_eq_range_mkQ_comp (Λ : Submodule k V) (W : Submodule k U)
    (φ : V →ₗ[k] U) (hΛ : Λ ≤ W.comap φ) :
    LinearMap.range (Λ.mapQ W φ hΛ) = LinearMap.range (W.mkQ ∘ₗ φ) := by
  rw [range_mapQ, ← LinearMap.range_comp]

end QuotientMapRange

section IntKernelIntersectionWitness

/-- Concrete non-degenerate instance of `Submodule.kerMkQCompEquivInfRange` over $\mathbb{Z}$ for
the injective scalar-multiplication map $\mu_2 : \mathbb{Z} \hookrightarrow \mathbb{Z}$,
$n \mapsto 2n$, and the submodule $W = 3\mathbb{Z}$, identifying
$\ker(\pi_{3\mathbb{Z}} \circ \mu_2)$ with $3\mathbb{Z} \cap 2\mathbb{Z}$. -/
noncomputable def intMulTwoKerMkQCompEquiv :
    LinearMap.ker
        ((LinearMap.range (LinearMap.lsmul ℤ ℤ (3 : ℤ))).mkQ ∘ₗ
          LinearMap.lsmul ℤ ℤ (2 : ℤ)) ≃ₗ[ℤ]
      ↥(LinearMap.range (LinearMap.lsmul ℤ ℤ (3 : ℤ)) ⊓
          LinearMap.range (LinearMap.lsmul ℤ ℤ (2 : ℤ))) :=
  kerMkQCompEquivInfRange (LinearMap.lsmul ℤ ℤ (2 : ℤ))
    (LinearMap.lsmul_injective (by decide : (2 : ℤ) ≠ 0))
    (LinearMap.range (LinearMap.lsmul ℤ ℤ (3 : ℤ)))

/-- Definitional unfolding of `Submodule.intMulTwoKerMkQCompEquiv` as a specialization of
`Submodule.kerMkQCompEquivInfRange`. -/
theorem intMulTwoKerMkQCompEquiv_def :
    intMulTwoKerMkQCompEquiv =
      kerMkQCompEquivInfRange (LinearMap.lsmul ℤ ℤ (2 : ℤ))
        (LinearMap.lsmul_injective (by decide : (2 : ℤ) ≠ 0))
        (LinearMap.range (LinearMap.lsmul ℤ ℤ (3 : ℤ))) :=
  rfl

/-- The nonzero integer $3$ belongs to $\ker(\pi_{3\mathbb{Z}} \circ \mu_2)$ because
$2 \cdot 3 = 3 \cdot 2 \in 3\mathbb{Z}$. -/
def intThreeMemKerMkQCompMulTwo :
    LinearMap.ker
      ((LinearMap.range (LinearMap.lsmul ℤ ℤ (3 : ℤ))).mkQ ∘ₗ
        LinearMap.lsmul ℤ ℤ (2 : ℤ)) :=
  ⟨3, by
    rw [ker_mkQ_comp, Submodule.mem_comap, LinearMap.mem_range]
    exact ⟨2, by decide⟩⟩

/-- Definitional unfolding of `Submodule.intThreeMemKerMkQCompMulTwo` as the subtype element with
underlying integer $3$. -/
theorem intThreeMemKerMkQCompMulTwo_def :
    intThreeMemKerMkQCompMulTwo =
      ⟨3, by
        rw [ker_mkQ_comp, Submodule.mem_comap, LinearMap.mem_range]
        exact ⟨2, by decide⟩⟩ :=
  rfl

/-- Coercing `Submodule.intThreeMemKerMkQCompMulTwo` to $\mathbb{Z}$ yields $3$. -/
@[simp, grind =]
theorem coe_intThreeMemKerMkQCompMulTwo :
    (intThreeMemKerMkQCompMulTwo : ℤ) = 3 :=
  rfl

/-- Evaluating `Submodule.intMulTwoKerMkQCompEquiv` on `Submodule.intThreeMemKerMkQCompMulTwo`
yields $6 \in 3\mathbb{Z} \cap 2\mathbb{Z}$. -/
@[simp, grind =]
theorem coe_intMulTwoKerMkQCompEquiv_three :
    (intMulTwoKerMkQCompEquiv intThreeMemKerMkQCompMulTwo : ℤ) = 6 := by
  rw [intMulTwoKerMkQCompEquiv_def, coe_kerMkQCompEquivInfRange_apply,
    coe_intThreeMemKerMkQCompMulTwo, LinearMap.lsmul_apply, smul_eq_mul]
  decide

/-- The image of `Submodule.intThreeMemKerMkQCompMulTwo` under
`Submodule.intMulTwoKerMkQCompEquiv` is nonzero in $3\mathbb{Z} \cap 2\mathbb{Z}$, witnessing
non-vacuity of the kernel-to-intersection equivalence. -/
theorem intMulTwoKerMkQCompEquiv_three_ne_zero :
    intMulTwoKerMkQCompEquiv intThreeMemKerMkQCompMulTwo ≠ 0 := by
  intro h
  have h6 : (intMulTwoKerMkQCompEquiv intThreeMemKerMkQCompMulTwo : ℤ) = 0 := by
    rw [h, Submodule.coe_zero]
  rw [coe_intMulTwoKerMkQCompEquiv_three] at h6
  omega

end IntKernelIntersectionWitness

end Submodule
