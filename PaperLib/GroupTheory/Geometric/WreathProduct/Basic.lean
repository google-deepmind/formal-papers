module

public import PaperLib.GroupTheory.Geometric.WreathProduct.Base
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Permutational and Standard Restricted Wreath Products

Given discrete groups `A` and `Γ` with a left action `MulAction Γ I`, this module defines the
permutational restricted wreath product `RestrictedWreathProduct A Γ I := (⨁_{i ∈ I} A) ⋊_σ Γ`
and the standard restricted wreath product `StandardRestrictedWreathProduct A Γ`, bridging
canonically to `TauCeti.PermutationWreathProduct`. It establishes coordinate inclusions,
conjugation formulas, normal-form decompositions, semidirect and coordinate-equivariant universal
properties, countability, nontriviality, finiteness/infiniteness criteria, finite-index cardinality
formulas, and degenerate base/index equivalences.

## Main declarations

- `RestrictedWreathProduct`, `StandardRestrictedWreathProduct`,
  `RestrictedWreathProduct.toPermutationWreathProduct`,
  `RestrictedWreathProduct.equivPermutationWreathProduct`, `RestrictedWreathProduct.single`.
- `RestrictedWreathProduct.inr_conj_inl`, `RestrictedWreathProduct.inr_conj_single`,
  `RestrictedWreathProduct.conj_eq`, `RestrictedWreathProduct.conj_single`,
  `RestrictedWreathProduct.single_conj_left`, `RestrictedWreathProduct.single_conj_right`.
- `RestrictedWreathProduct.existsUnique_inl_mul_inr`,
  `RestrictedWreathProduct.existsUnique_inr_mul_inl`,
  `RestrictedWreathProduct.noncommProd_single_mul_inr_eq_iff`,
  `RestrictedWreathProduct.semidirectHomEquiv`, `RestrictedWreathProduct.homEquiv`.
- `RestrictedWreathProduct.instCountable`, `RestrictedWreathProduct.finite_iff`,
  `RestrictedWreathProduct.infinite_iff`, `RestrictedWreathProduct.card`,
  `RestrictedWreathProduct.subsingletonBaseMulEquiv`,
  `RestrictedWreathProduct.emptyIndexMulEquiv`.

## References

* Bogdan Stankov, *Exact descriptions of F{\o}lner functions and sets on wreath products and
  Baumslag-Solitar groups*, arXiv:2111.09158 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Function

/-! ### 1. Permutational and Standard Restricted Wreath Products -/

/-- The permutational restricted wreath product `A ≀_I Γ := (⨁_{i ∈ I} A) ⋊_σ Γ` attached to a
left action `MulAction Γ I`. -/
abbrev RestrictedWreathProduct (A Γ I : Type*) [Group A] [Group Γ] [MulAction Γ I] :=
  SemidirectProduct (RestrictedBase A I) Γ (RestrictedBase.shiftHom A Γ I)

/-- The standard restricted wreath product `A ≀ Γ := A ≀_Γ Γ` under left translation. -/
abbrev StandardRestrictedWreathProduct (A Γ : Type*) [Group A] [Group Γ] :=
  RestrictedWreathProduct A Γ Γ

namespace RestrictedWreathProduct

section Structure

variable {A Γ I : Type*} [Group A] [Group Γ] [MulAction Γ I]

/-- Coordinate evaluation of multiplication in `RestrictedWreathProduct A Γ I`. -/
theorem mul_left_apply (w₁ w₂ : RestrictedWreathProduct A Γ I) (i : I) :
    ((w₁ * w₂).left : I → A) i = (w₁.left : I → A) i * (w₂.left : I → A) (w₁.right⁻¹ • i) := by
  simp [SemidirectProduct.mul_left]

/-- Coordinate evaluation of inversion in `RestrictedWreathProduct A Γ I`. -/
theorem inv_left_apply (w : RestrictedWreathProduct A Γ I) (i : I) :
    (w⁻¹.left : I → A) i = ((w.left : I → A) (w.right • i))⁻¹ := by
  simp [SemidirectProduct.inv_left]

/-- The canonical injective homomorphism into `TauCeti.PermutationWreathProduct A Γ I`. -/
def toPermutationWreathProduct :
    RestrictedWreathProduct A Γ I →* TauCeti.PermutationWreathProduct A Γ I :=
  SemidirectProduct.map (Subgroup.restrictedPi I A).subtype (MonoidHom.id Γ) fun _ ↦ by
    ext f i; exact RestrictedBase.shiftHom_apply_coe _ f i

/-- The base component of `toPermutationWreathProduct w` is the underlying function of `w.left`. -/
@[simp]
theorem toPermutationWreathProduct_left (w : RestrictedWreathProduct A Γ I) :
    (toPermutationWreathProduct w).left = (w.left : I → A) := by rfl

/-- The acting-group component of `toPermutationWreathProduct w` is `w.right`. -/
@[simp]
theorem toPermutationWreathProduct_right (w : RestrictedWreathProduct A Γ I) :
    (toPermutationWreathProduct w).right = w.right := by rfl

/-- `toPermutationWreathProduct` embeds `RestrictedWreathProduct A Γ I` injectively. -/
theorem toPermutationWreathProduct_injective :
    Function.Injective
      (toPermutationWreathProduct : RestrictedWreathProduct A Γ I →
        TauCeti.PermutationWreathProduct A Γ I) := fun _ _ h ↦
  SemidirectProduct.ext (Subtype.ext (by simpa using congrArg SemidirectProduct.left h))
    (by simpa using congrArg SemidirectProduct.right h)

/-- Over a finite index set `I`, `RestrictedWreathProduct A Γ I` is canonically isomorphic to
`TauCeti.PermutationWreathProduct A Γ I`. -/
def equivPermutationWreathProduct [Finite I] :
    RestrictedWreathProduct A Γ I ≃* TauCeti.PermutationWreathProduct A Γ I :=
  SemidirectProduct.congr RestrictedBase.equivFun (MulEquiv.refl Γ) fun _ ↦ by
    ext f i
    simp only [MulEquiv.trans_apply, RestrictedBase.equivFun_apply,
      RestrictedBase.shiftHom_apply_coe]
    rfl

/-- The base component of `equivPermutationWreathProduct w` is the underlying function of
`w.left`. -/
@[simp]
theorem equivPermutationWreathProduct_left [Finite I] (w : RestrictedWreathProduct A Γ I) :
    (equivPermutationWreathProduct w).left = (w.left : I → A) := by
  exact RestrictedBase.equivFun_apply w.left

/-- The acting-group component of `equivPermutationWreathProduct w` is `w.right`. -/
@[simp]
theorem equivPermutationWreathProduct_right [Finite I] (w : RestrictedWreathProduct A Γ I) :
    (equivPermutationWreathProduct w).right = w.right := by rfl

/-- The `j`-th coordinate inclusion homomorphism `κ_j : A →* RestrictedWreathProduct A Γ I`. -/
noncomputable def single (j : I) : A →* RestrictedWreathProduct A Γ I :=
  SemidirectProduct.inl.comp (RestrictedBase.single j)

/-- Definitional factorization of `RestrictedWreathProduct.single j`. -/
theorem single_def (j : I) :
    single (A := A) (Γ := Γ) j = SemidirectProduct.inl.comp (RestrictedBase.single j) := by rfl

/-- The base component of `single j a` is `RestrictedBase.single j a`. -/
@[simp, grind =]
theorem left_single (j : I) (a : A) :
    (single (Γ := Γ) j a).left = RestrictedBase.single j a := by rfl

/-- The acting-group component of `single j a` is `1`. -/
@[simp, grind =]
theorem right_single (j : I) (a : A) : (single (Γ := Γ) j a).right = 1 := by rfl

/-- Each coordinate inclusion `single j : A →* RestrictedWreathProduct A Γ I` is injective. -/
theorem single_injective (j : I) : Function.Injective (single (A := A) (Γ := Γ) j) :=
  SemidirectProduct.inl_injective.comp (RestrictedBase.single_injective j)

/-- Equality of coordinate inclusions at the same index reduces to equality of elements. -/
@[simp]
theorem single_inj {j : I} {a b : A} :
    (single (Γ := Γ) j a : RestrictedWreathProduct A Γ I) = single j b ↔ a = b :=
  (single_injective j).eq_iff

/-- `single j a = 1` iff `a = 1`. -/
@[simp]
theorem single_eq_one_iff {j : I} {a : A} :
    (single (Γ := Γ) j a : RestrictedWreathProduct A Γ I) = 1 ↔ a = 1 := by
  rw [← map_one (single j), single_inj]

/-- Coordinate inclusions at distinct indices commute in `RestrictedWreathProduct A Γ I`. -/
theorem commute_single_of_ne {i j : I} (hij : i ≠ j) (a b : A) :
    Commute (single (Γ := Γ) i a) (single (Γ := Γ) j b) :=
  (RestrictedBase.commute_single_of_ne hij a b).map SemidirectProduct.inl

/-- Pairwise commutativity of coordinate inclusions in `RestrictedWreathProduct A Γ I`. -/
theorem pairwise_commute_single (S : Finset I) (a : I → A) :
    (S : Set I).Pairwise (Commute on fun i ↦ single (Γ := Γ) i (a i)) :=
  fun _ _ _ _ hij ↦ commute_single_of_ne hij _ _

/-- Covariance relation `s_Γ(γ) j_B(f) s_Γ(γ)⁻¹ = j_B(σ_γ(f))`. -/
theorem inr_conj_inl (γ : Γ) (f : RestrictedBase A I) :
    (SemidirectProduct.inr γ * SemidirectProduct.inl f * (SemidirectProduct.inr γ)⁻¹ :
        RestrictedWreathProduct A Γ I) =
      SemidirectProduct.inl (RestrictedBase.shiftHom A Γ I γ f) := by
  rw [← map_inv, ← SemidirectProduct.inl_aut]

/-- Coordinate covariance relation `s_Γ(γ) κ_j(a) s_Γ(γ)⁻¹ = κ_{γ • j}(a)`. -/
@[simp]
theorem inr_conj_single (γ : Γ) (j : I) (a : A) :
    (SemidirectProduct.inr γ * single j a * (SemidirectProduct.inr γ)⁻¹ :
        RestrictedWreathProduct A Γ I) = single (γ • j) a := by
  rw [single_def, MonoidHom.comp_apply, inr_conj_inl, RestrictedBase.shiftHom_single, single_def,
    MonoidHom.comp_apply]

/-- Explicit conjugation formula in `RestrictedWreathProduct A Γ I`. -/
theorem conj_eq (u x : RestrictedWreathProduct A Γ I) :
    u * x * u⁻¹ =
      ⟨u.left * RestrictedBase.shiftHom A Γ I u.right x.left *
          (RestrictedBase.shiftHom A Γ I (u.right * x.right * u.right⁻¹) u.left)⁻¹,
        u.right * x.right * u.right⁻¹⟩ := by
  refine SemidirectProduct.ext ?_ rfl
  simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, map_mul, map_inv]

/-- Conjugating `single i a` by `u` shifts `i` to `u.right • i` and conjugates `a` by
`u.left (u.right • i)`. -/
theorem conj_single (u : RestrictedWreathProduct A Γ I) (i : I) (a : A) :
    u * single i a * u⁻¹ =
      single (u.right • i)
        ((u.left : I → A) (u.right • i) * a * ((u.left : I → A) (u.right • i))⁻¹) := by
  rw [conj_eq, left_single, right_single, mul_one, mul_inv_cancel, map_one, MulAut.one_apply,
    RestrictedBase.shiftHom_single, RestrictedBase.conj_single]; rfl

/-- Conjugating `x` by `single j a` modifies `x.left` at `j` and `x.right • j`. -/
theorem single_conj_left (j : I) (a : A) (x : RestrictedWreathProduct A Γ I) :
    (single j a * x * (single j a)⁻¹).left =
      RestrictedBase.single j a * x.left * RestrictedBase.single (x.right • j) a⁻¹ := by
  rw [conj_eq, left_single, right_single, one_mul, inv_one, mul_one, map_one, MulAut.one_apply,
    RestrictedBase.shiftHom_single, ← map_inv]

/-- Conjugating `x` by a coordinate element `single j a` preserves `x.right`. -/
theorem single_conj_right (j : I) (a : A) (x : RestrictedWreathProduct A Γ I) :
    (single j a * x * (single j a)⁻¹).right = x.right := by simp

end Structure

section Universal

variable {A Γ I : Type*} [Group A] [Group Γ] [MulAction Γ I]

/-- Every element of `RestrictedWreathProduct A Γ I` decomposes uniquely as `inl f * inr γ`. -/
theorem existsUnique_inl_mul_inr (g : RestrictedWreathProduct A Γ I) :
    ∃! p : RestrictedBase A I × Γ,
      (SemidirectProduct.inl p.1 * SemidirectProduct.inr p.2 : RestrictedWreathProduct A Γ I) =
        g := by
  refine ⟨(g.left, g.right), SemidirectProduct.inl_left_mul_inr_right g, fun ⟨_, _⟩ h ↦ ?_⟩
  exact Prod.ext (by simpa using congrArg SemidirectProduct.left h)
    (by simpa using congrArg SemidirectProduct.right h)

/-- Every element of `RestrictedWreathProduct A Γ I` decomposes uniquely as `inr γ * inl f'`. -/
theorem existsUnique_inr_mul_inl (g : RestrictedWreathProduct A Γ I) :
    ∃! p : Γ × RestrictedBase A I,
      (SemidirectProduct.inr p.1 * SemidirectProduct.inl p.2 : RestrictedWreathProduct A Γ I) =
        g := by
  refine ⟨(g.right, RestrictedBase.shiftHom A Γ I g.right⁻¹ g.left), ?_, ?_⟩
  · exact SemidirectProduct.ext (RestrictedBase.ext fun i ↦ by simp) (by simp)
  · rintro ⟨γ, f⟩ h
    have hγ : γ = g.right := by simpa using congrArg SemidirectProduct.right h
    subst hγ
    have hf : RestrictedBase.shiftHom A Γ I g.right f = g.left := by
      simpa using congrArg SemidirectProduct.left h
    refine Prod.ext rfl (RestrictedBase.ext fun i ↦ ?_)
    simpa [inv_smul_smul] using congrFun (congrArg Subtype.val hf) (g.right • i)

/-- Unordered finite coordinate normal-form representation and uniqueness in
`RestrictedWreathProduct A Γ I`. -/
theorem noncommProd_single_mul_inr_eq_iff {S : Finset I} {a : I → A} (ha : ∀ i ∈ S, a i ≠ 1)
    {γ : Γ} (g : RestrictedWreathProduct A Γ I) :
    S.noncommProd (fun i ↦ single (Γ := Γ) i (a i)) (pairwise_commute_single S a) *
        SemidirectProduct.inr γ = g ↔
      γ = g.right ∧ S = g.left.support ∧ ∀ i ∈ S, a i = (g.left : I → A) i := by
  have hmap : S.noncommProd (fun i ↦ single (Γ := Γ) i (a i)) (pairwise_commute_single S a) =
      SemidirectProduct.inl (S.noncommProd (fun i ↦ RestrictedBase.single i (a i))
        (RestrictedBase.pairwise_commute_single S a)) :=
    (Finset.map_noncommProd S (fun i ↦ RestrictedBase.single i (a i)) _
      SemidirectProduct.inl).symm
  rw [hmap, ← SemidirectProduct.mk_eq_inl_mul_inr, SemidirectProduct.ext_iff,
    RestrictedBase.noncommProd_single_eq_iff ha]
  tauto

/-- Semidirect universal property equivalence for `RestrictedWreathProduct A Γ I →* H`. -/
def semidirectHomEquiv (H : Type*) [Group H] :
    (RestrictedWreathProduct A Γ I →* H) ≃
      { p : (RestrictedBase A I →* H) × (Γ →* H) //
        ∀ (γ : Γ) (f : RestrictedBase A I),
          p.2 γ * p.1 f * (p.2 γ)⁻¹ = p.1 (RestrictedBase.shiftHom A Γ I γ f) } where
  toFun Ψ := ⟨(Ψ.comp SemidirectProduct.inl, Ψ.comp SemidirectProduct.inr), fun γ f ↦ by
    simp only [MonoidHom.comp_apply]; rw [← map_inv Ψ, ← map_mul Ψ, ← map_mul Ψ, inr_conj_inl]⟩
  invFun p := SemidirectProduct.lift p.val.1 p.val.2 fun γ ↦ by ext f; exact (p.property γ f).symm
  left_inv Ψ := by apply SemidirectProduct.hom_ext <;> simp
  right_inv p := by ext : 1; exact Prod.ext (by simp) (by simp)

/-- The base component of `semidirectHomEquiv H Ψ` is `Ψ.comp SemidirectProduct.inl`. -/
@[simp]
theorem semidirectHomEquiv_apply_fst {H : Type*} [Group H]
    (Ψ : RestrictedWreathProduct A Γ I →* H) :
    (semidirectHomEquiv H Ψ).val.1 = Ψ.comp SemidirectProduct.inl := by rfl

/-- The acting-group component of `semidirectHomEquiv H Ψ` is `Ψ.comp SemidirectProduct.inr`. -/
@[simp]
theorem semidirectHomEquiv_apply_snd {H : Type*} [Group H]
    (Ψ : RestrictedWreathProduct A Γ I →* H) :
    (semidirectHomEquiv H Ψ).val.2 = Ψ.comp SemidirectProduct.inr := by rfl

/-- Evaluation of the inverse `(semidirectHomEquiv H).symm p` on `w`. -/
@[simp]
theorem semidirectHomEquiv_symm_apply {H : Type*} [Group H]
    (p : { p : (RestrictedBase A I →* H) × (Γ →* H) //
      ∀ (γ : Γ) (f : RestrictedBase A I),
        p.2 γ * p.1 f * (p.2 γ)⁻¹ = p.1 (RestrictedBase.shiftHom A Γ I γ f) })
    (w : RestrictedWreathProduct A Γ I) :
    (semidirectHomEquiv H).symm p w = p.val.1 w.left * p.val.2 w.right := by rfl

/-- Coordinate-equivariant universal property bijection identifying
`RestrictedWreathProduct A Γ I →* H` with pairwise-commuting coordinate homomorphisms
`φ : I → A →* H` and an equivariant top-group homomorphism `ψ : Γ →* H`. -/
noncomputable def homEquiv (H : Type*) [Group H] :
    (RestrictedWreathProduct A Γ I →* H) ≃
      { p : (I → A →* H) × (Γ →* H) //
        (∀ ⦃i j : I⦄, i ≠ j → ∀ a b : A, Commute (p.1 i a) (p.1 j b)) ∧
          ∀ (γ : Γ) (i : I) (a : A), p.2 γ * p.1 i a * (p.2 γ)⁻¹ = p.1 (γ • i) a } where
  toFun Ψ := ⟨(fun i ↦ Ψ.comp (single i), Ψ.comp SemidirectProduct.inr),
    ⟨fun _ _ hij a b ↦ (commute_single_of_ne hij a b).map Ψ, fun γ i a ↦ by
      simp only [MonoidHom.comp_apply]
      rw [← map_inv Ψ, ← map_mul Ψ, ← map_mul Ψ, inr_conj_single]⟩⟩
  invFun p := SemidirectProduct.lift (RestrictedBase.lift p.val.1 p.property.1) p.val.2 fun γ ↦ by
    refine RestrictedBase.hom_ext fun i ↦ ?_; ext a
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, RestrictedBase.shiftHom_single,
      RestrictedBase.lift_single, MulAut.conj_apply]
    exact (p.property.2 γ i a).symm
  left_inv Ψ := by
    refine SemidirectProduct.hom_ext (RestrictedBase.hom_ext fun i ↦ ?_) (by simp)
    ext a; simp [single_def]
  right_inv p := by
    ext : 1; refine Prod.ext (funext fun i ↦ ?_) (by simp); ext a; simp [single_def]

/-- The `i`-th coordinate restriction under `homEquiv H Ψ` is `Ψ.comp (single i)`. -/
@[simp]
theorem homEquiv_apply_fst {H : Type*} [Group H]
    (Ψ : RestrictedWreathProduct A Γ I →* H) (i : I) :
    (homEquiv H Ψ).val.1 i = Ψ.comp (single i) := by rfl

/-- The acting-group restriction under `homEquiv H Ψ` is `Ψ.comp SemidirectProduct.inr`. -/
@[simp]
theorem homEquiv_apply_snd {H : Type*} [Group H] (Ψ : RestrictedWreathProduct A Γ I →* H) :
    (homEquiv H Ψ).val.2 = Ψ.comp SemidirectProduct.inr := by rfl

/-- Evaluation formula for `(homEquiv H).symm p` via `Finset.noncommProd` over `w.left.support`. -/
theorem homEquiv_symm_apply {H : Type*} [Group H]
    (p : { p : (I → A →* H) × (Γ →* H) //
      (∀ ⦃i j : I⦄, i ≠ j → ∀ a b : A, Commute (p.1 i a) (p.1 j b)) ∧
        ∀ (γ : Γ) (i : I) (a : A), p.2 γ * p.1 i a * (p.2 γ)⁻¹ = p.1 (γ • i) a })
    (w : RestrictedWreathProduct A Γ I) :
    (homEquiv H).symm p w =
      w.left.support.noncommProd (fun i ↦ p.val.1 i ((w.left : I → A) i))
        (fun ⦃_⦄ _ ⦃_⦄ _ hij ↦ p.property.1 hij _ _) * p.val.2 w.right :=
  congrArg (· * p.val.2 w.right) (RestrictedBase.lift_apply p.val.1 p.property.1 w.left)

/-- Evaluation of `(homEquiv H).symm p` on a coordinate inclusion `single i a`. -/
@[simp]
theorem homEquiv_symm_single {H : Type*} [Group H]
    (p : { p : (I → A →* H) × (Γ →* H) //
      (∀ ⦃i j : I⦄, i ≠ j → ∀ a b : A, Commute (p.1 i a) (p.1 j b)) ∧
        ∀ (γ : Γ) (i : I) (a : A), p.2 γ * p.1 i a * (p.2 γ)⁻¹ = p.1 (γ • i) a })
    (i : I) (a : A) :
    (homEquiv H).symm p (single i a) = p.val.1 i a := by simp [homEquiv, single_def]

/-- Evaluation of `(homEquiv H).symm p` on `SemidirectProduct.inr γ`. -/
@[simp]
theorem homEquiv_symm_inr {H : Type*} [Group H]
    (p : { p : (I → A →* H) × (Γ →* H) //
      (∀ ⦃i j : I⦄, i ≠ j → ∀ a b : A, Commute (p.1 i a) (p.1 j b)) ∧
        ∀ (γ : Γ) (i : I) (a : A), p.2 γ * p.1 i a * (p.2 γ)⁻¹ = p.1 (γ • i) a })
    (γ : Γ) :
    (homEquiv H).symm p (SemidirectProduct.inr γ) = p.val.2 γ := by simp [homEquiv]

end Universal

section CountabilityAndCard

variable {A Γ I : Type*} [Group A] [Group Γ] [MulAction Γ I]

/-- When `A`, `Γ`, and `I` are countable, `RestrictedWreathProduct A Γ I` is countable. -/
instance instCountable [Countable A] [Countable Γ] [Countable I] :
    Countable (RestrictedWreathProduct A Γ I) :=
  Function.Injective.countable SemidirectProduct.equivProd.injective

/-- When `A` is nontrivial and `I` is nonempty, `RestrictedWreathProduct A Γ I` is nontrivial. -/
instance instNontrivialOfBase [Nontrivial A] [Nonempty I] :
    Nontrivial (RestrictedWreathProduct A Γ I) :=
  SemidirectProduct.inl_injective.nontrivial

/-- When `Γ` is nontrivial, `RestrictedWreathProduct A Γ I` is nontrivial. -/
instance instNontrivialOfTop [Nontrivial Γ] :
    Nontrivial (RestrictedWreathProduct A Γ I) :=
  SemidirectProduct.inr_injective.nontrivial

/-- When `A`, `Γ`, and `I` are finite, `RestrictedWreathProduct A Γ I` is finite. -/
instance instFinite [Finite A] [Finite Γ] [Finite I] :
    Finite (RestrictedWreathProduct A Γ I) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

/-- Exact finiteness criterion for `RestrictedWreathProduct A Γ I`. -/
theorem finite_iff :
    Finite (RestrictedWreathProduct A Γ I) ↔
      Finite Γ ∧ (Subsingleton A ∨ IsEmpty I ∨ (Finite A ∧ Finite I)) := by
  rw [SemidirectProduct.equivProd.finite_iff, ← RestrictedBase.finite_iff]
  exact ⟨fun _ ↦ ⟨Finite.of_injective (fun γ : Γ ↦ ((1 : RestrictedBase A I), γ))
      fun _ _ h ↦ (Prod.mk.inj h).2,
    Finite.of_injective (fun b : RestrictedBase A I ↦ (b, (1 : Γ)))
      fun _ _ h ↦ (Prod.mk.inj h).1⟩, fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Exact infiniteness criterion for `RestrictedWreathProduct A Γ I`. -/
theorem infinite_iff :
    Infinite (RestrictedWreathProduct A Γ I) ↔
      Infinite Γ ∨ (Nontrivial A ∧ Nonempty I ∧ (Infinite A ∨ Infinite I)) := by
  rw [← not_finite_iff_infinite, finite_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hΓ : Finite Γ
    · right
      have hB : ¬ (Subsingleton A ∨ IsEmpty I ∨ Finite A ∧ Finite I) := fun h' ↦ h ⟨hΓ, h'⟩
      refine ⟨not_subsingleton_iff_nontrivial.1 fun hs ↦ hB (.inl hs),
        not_isEmpty_iff.1 fun he ↦ hB (.inr (.inl he)), ?_⟩
      by_contra! hfin; exact hB (.inr (.inr hfin))
    · exact .inl (not_finite_iff_infinite.1 hΓ)
  · rintro (hΓ | ⟨_, hI, hAI⟩) ⟨hfinΓ, hs | he | ⟨hfinA, hfinI⟩⟩
    · exact hΓ.not_finite hfinΓ
    · exact hΓ.not_finite hfinΓ
    · exact hΓ.not_finite hfinΓ
    · exact false_of_nontrivial_of_subsingleton A
    · exact hI.elim he.false
    · exact hAI.elim (fun h ↦ h.not_finite hfinA) (fun h ↦ h.not_finite hfinI)

/-- Over a finite index set `I`, `Nat.card (RestrictedWreathProduct A Γ I) = |A|^|I| * |Γ|`. -/
theorem card [Finite I] :
    Nat.card (RestrictedWreathProduct A Γ I) = Nat.card A ^ Nat.card I * Nat.card Γ := by
  rw [Nat.card_congr equivPermutationWreathProduct.toEquiv, TauCeti.PermutationWreathProduct.card]

/-- When `A` is trivial, `RestrictedWreathProduct A Γ I` is canonically isomorphic to `Γ`. -/
def subsingletonBaseMulEquiv [Subsingleton A] : RestrictedWreathProduct A Γ I ≃* Γ where
  toFun := SemidirectProduct.right
  invFun := SemidirectProduct.inr
  left_inv w := SemidirectProduct.ext (Subsingleton.elim _ w.left) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `subsingletonBaseMulEquiv` projects onto the acting-group component `w.right`. -/
@[simp]
theorem subsingletonBaseMulEquiv_apply [Subsingleton A] (w : RestrictedWreathProduct A Γ I) :
    subsingletonBaseMulEquiv w = w.right := by rfl

/-- Evaluation of `subsingletonBaseMulEquiv.symm` embeds `γ` via `SemidirectProduct.inr`. -/
@[simp]
theorem subsingletonBaseMulEquiv_symm_apply [Subsingleton A] (γ : Γ) :
    (subsingletonBaseMulEquiv.symm γ : RestrictedWreathProduct A Γ I) =
      SemidirectProduct.inr γ := by rfl

/-- Over an empty index type `I`, `RestrictedWreathProduct A Γ I` is canonically isomorphic to
`Γ`. -/
def emptyIndexMulEquiv [IsEmpty I] : RestrictedWreathProduct A Γ I ≃* Γ where
  toFun := SemidirectProduct.right
  invFun := SemidirectProduct.inr
  left_inv w := SemidirectProduct.ext (Subsingleton.elim _ w.left) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `emptyIndexMulEquiv` projects onto the acting-group component `w.right`. -/
@[simp]
theorem emptyIndexMulEquiv_apply [IsEmpty I] (w : RestrictedWreathProduct A Γ I) :
    emptyIndexMulEquiv w = w.right := by rfl

/-- Evaluation of `emptyIndexMulEquiv.symm` embeds `γ` via `SemidirectProduct.inr`. -/
@[simp]
theorem emptyIndexMulEquiv_symm_apply [IsEmpty I] (γ : Γ) :
    (emptyIndexMulEquiv.symm γ : RestrictedWreathProduct A Γ I) = SemidirectProduct.inr γ := by rfl

end CountabilityAndCard

end RestrictedWreathProduct
