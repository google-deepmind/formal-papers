module

public import PaperLib.RingTheory.FrobeniusSplitting.Basic
public import PaperLib.RingTheory.FrobeniusSplitting.BracketPower
public import PaperLib.RingTheory.Frobenius.Perfect.Etale
public import TauCeti.RingTheory.MvPolynomial.Cartier

/-!
# Cartier Coordinate Operators, Trace Duality, and Projective Local Lifting

Let `p` be a prime number, `k` be a `p`-perfect commutative ring of exponential characteristic `p`,
and `σ` be a finite variable type. On `MvPolynomial σ k`, the inverse-Frobenius Cartier operators
`MvPolynomial.inverseCartier` and the Frobenius trace `MvPolynomial.frobeniusTrace σ k p` furnish
the unique `p`-adic Cartier expansion, a global `PaperLib.FrobeniusBase` basis
`MvPolynomial.frobeniusBasis`, the `MvPolynomial σ k`-linear isomorphism
`MvPolynomial.frobeniusTraceLinearEquiv` onto `TauCeti.FrobeniusEnd`, Fedder's colon compatibility
criterion, and projective local lifting of quotient splittings over local rings.

1. **Cartier operators, Kronecker pairing, and Frobenius basis**: `MvPolynomial.inverseCartier`,
   `p⁻¹`-linearity, Kronecker trace pairing, unique `p`-adic Cartier expansion, and
   `MvPolynomial.frobeniusBasis`.
2. **Bundled `p⁻¹`-linear endomorphisms and polynomial trace duality**: `TauCeti.FrobeniusEnd`,
   `MvPolynomial.frobeniusTraceLinearEquiv`, `MvPolynomial.frobeniusSplittingTraceEquiv`, and
   `MvPolynomial.standardFrobeniusSplitting`.
3. **Fedder's colon compatibility criterion and projective local lifting**:
   `MvPolynomial.isCompatible_frobeniusSplittingOfTrace_iff`,
   `Ideal.colon_span_singleton_bracketPow`, and
   `IsLocalRing.exists_frobeniusSplitting_lift_of_projective`.

## Main declarations

* `MvPolynomial.inverseCartier`, `MvPolynomial.coeff_inverseCartier`,
  `MvPolynomial.inverseCartier_pow_mul`, `MvPolynomial.inverseCartier_pow_mul_monomial`,
  `MvPolynomial.frobeniusTrace_eq_inverseCartier`,
  `MvPolynomial.inverseCartier_eq_frobeniusTrace_mul`, `MvPolynomial.sum_pow_inverseCartier`,
  `MvPolynomial.frobeniusTrace_monomial_tsub_mul_monomial`,
  `MvPolynomial.frobeniusTrace_monomial_tsub_add_eq`,
  `MvPolynomial.eq_inverseCartier_of_sum_pow_mul_eq`,
  `MvPolynomial.existsUnique_sum_pow_mul_monomial`, `MvPolynomial.mvPolynomial_natCast_eq_zero`,
  `MvPolynomial.frobeniusBasis`, `MvPolynomial.frobeniusBasis_repr_apply`,
  `MvPolynomial.frobeniusBasis_apply`.
* `TauCeti.FrobeniusEnd`, `TauCeti.FrobeniusEnd.coe_toAddMonoidHom`, `TauCeti.FrobeniusEnd.ext`,
  `TauCeti.FrobeniusEnd.map_pow_mul`, `TauCeti.FrobeniusEnd.apply_pow_of_map_one`,
  `TauCeti.FrobeniusEnd.smul_apply`, `TauCeti.FrobeniusEnd.equivLinearMapFrobeniusBase`,
  `TauCeti.FrobeniusEnd.splittingEquiv`, `TauCeti.FrobeniusEnd.nontrivial_polynomial_zmod`.
* `MvPolynomial.frobeniusTraceLinearEquiv`, `MvPolynomial.frobeniusTraceLinearEquiv_apply`,
  `MvPolynomial.frobeniusTrace_frobeniusTraceLinearEquiv_symm_mul`,
  `MvPolynomial.frobeniusTraceLinearEquiv_symm_apply`,
  `MvPolynomial.frobeniusTraceLinearEquiv_symm_eq_sum`, `MvPolynomial.frobeniusSplittingOfTrace`,
  `MvPolynomial.frobeniusSplittingTraceEquiv`, `MvPolynomial.standardFrobeniusSplitting`,
  `MvPolynomial.coeff_standardFrobeniusSplitting`,
  `MvPolynomial.isCompatible_standardFrobeniusSplitting_span_X_image`,
  `MvPolynomial.isCompatible_standardFrobeniusSplitting_span_squarefree`,
  `MvPolynomial.isFrobeniusSplit_quotient_span_squarefree`.
* `MvPolynomial.frobeniusTrace_mem_of_mem_bracketPow`,
  `MvPolynomial.isCompatible_frobeniusSplittingOfTrace_iff`,
  `Ideal.colon_span_singleton_bracketPow`,
  `IsLocalRing.exists_frobeniusSplitting_lift_of_projective`.
-/

@[expose] public section

/-! ### 1. Inverse-Frobenius Cartier operators, Kronecker pairing, and global Frobenius basis -/

namespace MvPolynomial

section InverseCartier

variable (k : Type*) [CommSemiring k] (p : ℕ) [NeZero p] [ExpChar k p] [PerfectRing k p]

/-- **The `γ`-th inverse-Frobenius Cartier coordinate operator** `C_γ` on `MvPolynomial σ k` over
a `p`-perfect commutative semiring `k` of nonzero exponential characteristic `p`: it extracts
exponents `p • d + γ` via `MvPolynomial.cartier` and applies `(frobeniusEquiv k p)⁻¹`. -/
noncomputable def inverseCartier {σ : Type*} (γ : σ →₀ Fin p) :
    MvPolynomial σ k →+ MvPolynomial σ k :=
  (MvPolynomial.map (frobeniusEquiv k p).symm : MvPolynomial σ k →+* _).toAddMonoidHom.comp
    (MvPolynomial.cartier k p (γ.mapRange Fin.val (Fin.val_zero p))).toAddMonoidHom

/-- Definitional formula for `MvPolynomial.inverseCartier`. -/
theorem inverseCartier_def {σ : Type*} (γ : σ →₀ Fin p) (f : MvPolynomial σ k) :
    inverseCartier k p γ f =
      MvPolynomial.map (frobeniusEquiv k p).symm
        (MvPolynomial.cartier k p (γ.mapRange Fin.val (Fin.val_zero p)) f) := rfl

variable {k p}

/-- The `d`-th coefficient of `inverseCartier k p γ f` is the `p`-th root of the
`(p • d + γ)`-th coefficient of `f`. -/
@[simp, grind =]
theorem coeff_inverseCartier {σ : Type*} (γ : σ →₀ Fin p) (f : MvPolynomial σ k)
    (d : σ →₀ ℕ) :
    (inverseCartier k p γ f).coeff d =
      (frobeniusEquiv k p).symm (f.coeff (p • d + γ.mapRange Fin.val (Fin.val_zero p))) := by
  rw [inverseCartier_def, MvPolynomial.coeff_map, MvPolynomial.coeff_cartier]; rfl

/-- **`p⁻¹`-linearity of `inverseCartier`**: `C_γ (g ^ p * f) = g * C_γ f`. -/
@[simp, grind =]
theorem inverseCartier_pow_mul {σ : Type*} (γ : σ →₀ Fin p) (g f : MvPolynomial σ k) :
    inverseCartier k p γ (g ^ p * f) = g * inverseCartier k p γ f := by
  obtain ⟨g, rfl⟩ := MvPolynomial.map_surjective (f := ((frobeniusEquiv k p).symm : k →+* k))
    (frobeniusEquiv k p).symm.surjective g
  rw [inverseCartier_def, inverseCartier_def,
    ← MvPolynomial.expand_eq_map_frobeniusEquiv_symm_pow,
    MvPolynomial.cartier_expand_mul (fun i ↦ by simp), map_mul]

/-- Evaluating `inverseCartier k p γ` on `g ^ p * X ^ η` for `p`-bounded multi-indices `γ, η`
yields `g` when `η = γ` and `0` otherwise. -/
theorem inverseCartier_pow_mul_monomial {σ : Type*} [DecidableEq σ] (γ η : σ →₀ Fin p)
    (g : MvPolynomial σ k) :
    inverseCartier k p γ (g ^ p * MvPolynomial.monomial (η.mapRange Fin.val (Fin.val_zero p)) 1) =
      if η = γ then g else 0 := by
  have hmon : MvPolynomial.monomial (η.mapRange Fin.val (Fin.val_zero p)) (1 : k) =
      MvPolynomial.monomial
        (p • (0 : σ →₀ ℕ) + η.mapRange Fin.val (Fin.val_zero p)) 1 := by simp
  rw [inverseCartier_pow_mul, inverseCartier_def, hmon,
    TauCeti.MvPolynomial.cartier_monomial_nsmul_add (fun i ↦ by simp) (fun i ↦ by simp)]
  simp only [(Finsupp.mapRange_injective Fin.val (Fin.val_zero p) Fin.val_injective).eq_iff]
  split_ifs <;> simp

/-- Over a finite variable type `σ`, `MvPolynomial.frobeniusTrace σ k p` coincides with
`inverseCartier k p δ` at the maximal multi-index `δ = (p - 1, …, p - 1)`. -/
theorem frobeniusTrace_eq_inverseCartier {σ : Type*} [Finite σ] :
    MvPolynomial.frobeniusTrace σ k p =
      inverseCartier k p
        (Finsupp.equivFunOnFinite.symm fun _ ↦ ⟨p - 1, Nat.sub_one_lt (NeZero.ne p)⟩) := by
  refine AddMonoidHom.ext fun f ↦ MvPolynomial.ext _ _ fun d ↦ ?_
  rw [MvPolynomial.coeff_frobeniusTrace, coeff_inverseCartier]; congr 2; ext i; simp

/-- **Twisted Frobenius trace representation of `inverseCartier`**: over `[Finite σ]`,
`inverseCartier k p γ g = frobeniusTrace σ k p (X ^ (δ - γ) * g)`. -/
theorem inverseCartier_eq_frobeniusTrace_mul {σ : Type*} [Finite σ] (γ : σ →₀ Fin p)
    (g : MvPolynomial σ k) :
    inverseCartier k p γ g =
      MvPolynomial.frobeniusTrace σ k p
        (MvPolynomial.monomial
          ((Finsupp.equivFunOnFinite.symm fun _ ↦ p - 1) -
            γ.mapRange Fin.val (Fin.val_zero p)) 1 * g) := by
  ext d; rw [coeff_inverseCartier, MvPolynomial.coeff_frobeniusTrace]
  have hsub : p • d + (Finsupp.equivFunOnFinite.symm fun _ ↦ p - 1) =
      ((Finsupp.equivFunOnFinite.symm fun _ ↦ p - 1) - γ.mapRange Fin.val (Fin.val_zero p)) +
        (p • d + γ.mapRange Fin.val (Fin.val_zero p)) := by
    ext i; have hlt := (γ i).isLt
    simp only [FunLike.coe_add, Finsupp.coe_tsub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Finsupp.coe_equivFunOnFinite_symm, Finsupp.mapRange_apply]
    omega
  rw [hsub, MvPolynomial.coeff_monomial_mul, one_mul]

/-- **`p`-adic Cartier expansion**: `f = ∑ γ, (inverseCartier k p γ f) ^ p * monomial γ 1`. -/
theorem sum_pow_inverseCartier {σ : Type*} [Fintype σ] [DecidableEq σ] (f : MvPolynomial σ k) :
    f = ∑ γ : σ →₀ Fin p,
      (inverseCartier k p γ f) ^ p *
        MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero p)) 1 := by
  conv_lhs => rw [← MvPolynomial.sum_monomial_mul_expand_cartier (n := p) f]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [MvPolynomial.expand_eq_map_frobeniusEquiv_symm_pow, mul_comm, inverseCartier_def]

/-- **Kronecker trace pairing (product form)**: for `γ, η : σ →₀ Fin p`,
`frobeniusTrace σ k p (X ^ (δ - γ) * X ^ η) = if η = γ then 1 else 0`. -/
theorem frobeniusTrace_monomial_tsub_mul_monomial {σ : Type*} [Finite σ] [DecidableEq σ]
    (γ η : σ →₀ Fin p) :
    MvPolynomial.frobeniusTrace σ k p
      (MvPolynomial.monomial
        ((Finsupp.equivFunOnFinite.symm fun _ ↦ p - 1) -
          γ.mapRange Fin.val (Fin.val_zero p)) 1 *
        MvPolynomial.monomial (η.mapRange Fin.val (Fin.val_zero p)) 1) =
      if η = γ then 1 else 0 := by
  rw [← inverseCartier_eq_frobeniusTrace_mul]
  simpa using inverseCartier_pow_mul_monomial (k := k) (p := p) γ η 1

/-- **Kronecker trace pairing (summed-exponent form)**: for `γ, η : σ →₀ Fin p`,
`frobeniusTrace σ k p (monomial (δ - γ + η) 1) = if η = γ then 1 else 0`. -/
theorem frobeniusTrace_monomial_tsub_add_eq {σ : Type*} [Finite σ] [DecidableEq σ]
    (γ η : σ →₀ Fin p) :
    MvPolynomial.frobeniusTrace σ k p
      (MvPolynomial.monomial
        ((Finsupp.equivFunOnFinite.symm fun _ ↦ p - 1) -
          γ.mapRange Fin.val (Fin.val_zero p) +
          η.mapRange Fin.val (Fin.val_zero p)) 1) =
      if η = γ then 1 else 0 := by
  rw [← one_mul (1 : k), ← MvPolynomial.monomial_mul_monomial,
    frobeniusTrace_monomial_tsub_mul_monomial]

/-- **Uniqueness of Cartier coordinates**: if `f = ∑ γ, (g γ) ^ p * monomial γ 1`, then
`g γ = inverseCartier k p γ f` for every `γ : σ →₀ Fin p`. -/
theorem eq_inverseCartier_of_sum_pow_mul_eq {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f : MvPolynomial σ k} {g : (σ →₀ Fin p) → MvPolynomial σ k}
    (hf : f = ∑ γ : σ →₀ Fin p,
      (g γ) ^ p * MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero p)) 1)
    (γ : σ →₀ Fin p) :
    g γ = inverseCartier k p γ f := by
  rw [hf, map_sum]; simp_rw [inverseCartier_pow_mul_monomial]; simp

/-- **Existence and uniqueness of the `p`-adic Cartier expansion**: every `f : MvPolynomial σ k`
admits a unique `g : (σ →₀ Fin p) → MvPolynomial σ k` satisfying
`f = ∑ γ, (g γ) ^ p * monomial γ 1`. -/
theorem existsUnique_sum_pow_mul_monomial {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : MvPolynomial σ k) :
    ∃! g : (σ →₀ Fin p) → MvPolynomial σ k,
      f = ∑ γ : σ →₀ Fin p,
        (g γ) ^ p * MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero p)) 1 :=
  ⟨fun γ ↦ inverseCartier k p γ f, sum_pow_inverseCartier f,
    fun _ hg ↦ funext (eq_inverseCartier_of_sum_pow_mul_eq hg)⟩

end InverseCartier

section FrobeniusBasis

/-- Vanishing of `(p : MvPolynomial σ k)` when `p` is prime and `[ExpChar k p]`. -/
theorem mvPolynomial_natCast_eq_zero (σ k : Type*) [CommRing k] (p : ℕ) [hp : Fact p.Prime]
    [ExpChar k p] : (p : MvPolynomial σ k) = 0 := by
  have : CharP k p := (expChar_prime_iff k hp.out).mp ‹_›
  exact CharP.cast_eq_zero (MvPolynomial σ k) p

/-- **Global `FrobeniusBase` basis of `MvPolynomial σ k`**: over a `p`-perfect commutative ring `k`
of prime exponential characteristic `p` and `[Finite σ]`, the `p`-bounded monomials `{X ^ γ}` form
a basis over `PaperLib.FrobeniusBase (MvPolynomial σ k) p _`, with coordinates `inverseCartier`. -/
noncomputable def frobeniusBasis {σ k : Type*} [CommRing k] {p : ℕ} [hp : Fact p.Prime]
    [ExpChar k p] [PerfectRing k p] [Finite σ] :
    Module.Basis (σ →₀ Fin p)
      (PaperLib.FrobeniusBase (MvPolynomial σ k) p (mvPolynomial_natCast_eq_zero σ k p))
      (MvPolynomial σ k) :=
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Fintype σ := Fintype.ofFinite σ
  let _ : DecidableEq σ := Classical.decEq σ
  Module.Basis.ofRepr
    { toFun := fun f ↦ Finsupp.equivFunOnFinite.symm fun γ ↦
        PaperLib.toFrobeniusBase (MvPolynomial σ k) p (mvPolynomial_natCast_eq_zero σ k p)
          (inverseCartier k p γ f)
      map_add' := fun f g ↦ by ext γ; simp [map_add]
      map_smul' := fun c f ↦ by
        obtain ⟨a, rfl⟩ :=
          (PaperLib.toFrobeniusBase (MvPolynomial σ k) p
            (mvPolynomial_natCast_eq_zero σ k p)).surjective c
        ext γ
        rw [PaperLib.toFrobeniusBase_smul_self, RingHom.id_apply, smul_apply, smul_eq_mul,
          Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_equivFunOnFinite_symm,
          inverseCartier_pow_mul, map_mul]
      invFun := fun w ↦
        ∑ γ : σ →₀ Fin p,
          ((PaperLib.toFrobeniusBase (MvPolynomial σ k) p
            (mvPolynomial_natCast_eq_zero σ k p)).symm (w γ)) ^ p *
            MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero p)) 1
      left_inv := fun f ↦ by
        simp only [Finsupp.coe_equivFunOnFinite_symm, RingEquiv.symm_apply_apply]
        exact (sum_pow_inverseCartier f).symm
      right_inv := fun w ↦ by
        ext γ; simp only [Finsupp.coe_equivFunOnFinite_symm, map_sum]
        simp_rw [inverseCartier_pow_mul_monomial]
        rw [← map_sum, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ γ)).elim, RingEquiv.apply_symm_apply] }

/-- The `γ`-th coordinate of `f` in `frobeniusBasis` is the `FrobeniusBase` image of
`inverseCartier γ f`. -/
@[simp, grind =]
theorem frobeniusBasis_repr_apply {σ k : Type*} [CommRing k] {p : ℕ} [hp : Fact p.Prime]
    [ExpChar k p] [PerfectRing k p] [Finite σ] (f : MvPolynomial σ k) (γ : σ →₀ Fin p) :
    frobeniusBasis.repr f γ =
      PaperLib.toFrobeniusBase (MvPolynomial σ k) p (mvPolynomial_natCast_eq_zero σ k p)
        (@inverseCartier k _ p ⟨hp.out.ne_zero⟩ _ _ σ γ f) := by
  classical
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Fintype σ := Fintype.ofFinite σ
  change (Finsupp.equivFunOnFinite.symm _) γ = _; rw [Finsupp.coe_equivFunOnFinite_symm]

/-- The `γ`-th element of `frobeniusBasis` is the monomial `X ^ γ`. -/
@[simp, grind =]
theorem frobeniusBasis_apply {σ k : Type*} [CommRing k] {p : ℕ} [hp : Fact p.Prime]
    [ExpChar k p] [PerfectRing k p] [Finite σ] (γ : σ →₀ Fin p) :
    frobeniusBasis (σ := σ) (k := k) (p := p) γ =
      MvPolynomial.monomial (γ.mapRange Fin.val (@Fin.val_zero p ⟨hp.out.ne_zero⟩)) 1 := by
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  apply (frobeniusBasis (σ := σ) (k := k) (p := p)).repr.injective
  ext η; classical
  rw [Module.Basis.repr_self, Finsupp.single_apply, frobeniusBasis_repr_apply]
  have h1 : MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero p)) (1 : k) =
      (1 : MvPolynomial σ k) ^ p *
        MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero p)) 1 := by simp
  rw [h1, inverseCartier_pow_mul_monomial (k := k) (p := p)]
  by_cases hγη : γ = η
  · subst hγη; rw [ite_eq_left rfl, ite_eq_left rfl, map_one]
  · rw [ite_eq_right (Ne.symm hγη), ite_eq_right hγη, map_zero]

end FrobeniusBasis

end MvPolynomial

/-! ### 2. Bundled `p⁻¹`-linear endomorphisms and polynomial trace duality -/

namespace TauCeti

/-- **A `p⁻¹`-linear additive endomorphism** of a commutative ring `R` at exponent `p`: an
additive map `φ : R →+ R` satisfying `φ (a ^ p * b) = a * φ b` for all `a, b : R`. With the
premultiplication `R`-action `(r • φ) x := φ (r * x)`, `FrobeniusEnd R p` models
$\mathrm{End}_{p^{-1}}(R)$. -/
structure FrobeniusEnd (R : Type*) [CommRing R] (p : ℕ) where
  /-- The underlying additive endomorphism `R →+ R`. -/
  toAddMonoidHom : R →+ R
  /-- `p⁻¹`-linearity with respect to multiplication by `p`-th powers. -/
  map_pow_mul' (a b : R) : toAddMonoidHom (a ^ p * b) = a * toAddMonoidHom b

namespace FrobeniusEnd

variable {R : Type*} [CommRing R] {p : ℕ}

/-- Coercion from `FrobeniusEnd R p` to functions `R → R`. -/
instance instFunLike : FunLike (FrobeniusEnd R p) R R where
  coe φ := φ.toAddMonoidHom
  coe_injective φ ψ h := by cases φ; cases ψ; congr; exact DFunLike.coe_injective h

/-- Additive homomorphism class instance for `FrobeniusEnd R p`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (FrobeniusEnd R p) R R where
  map_zero φ := φ.toAddMonoidHom.map_zero
  map_add φ := φ.toAddMonoidHom.map_add

/-- Coercion of `φ.toAddMonoidHom` to a function agrees with coercing `φ` directly. -/
@[simp, grind =]
theorem coe_toAddMonoidHom (φ : FrobeniusEnd R p) : ⇑φ.toAddMonoidHom = φ := rfl

/-- Extensionality for `FrobeniusEnd R p`: two `p⁻¹`-linear maps agree if they agree pointwise. -/
@[ext]
theorem ext {φ ψ : FrobeniusEnd R p} (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext φ ψ h

/-- `p⁻¹`-linearity of `φ : FrobeniusEnd R p`: `φ (a ^ p * b) = a * φ b`. -/
@[simp, grind =]
theorem map_pow_mul (φ : FrobeniusEnd R p) (a b : R) : φ (a ^ p * b) = a * φ b :=
  φ.map_pow_mul' a b

/-- Any `φ : FrobeniusEnd R p` normalized by `φ 1 = 1` retracts `a ↦ a ^ p`. -/
theorem apply_pow_of_map_one {φ : FrobeniusEnd R p} (h1 : φ 1 = 1) (a : R) : φ (a ^ p) = a := by
  simpa only [mul_one, h1] using φ.map_pow_mul a 1

/-- Zero `p⁻¹`-linear endomorphism. -/
instance instZero : Zero (FrobeniusEnd R p) where zero := ⟨0, fun _ _ ↦ by simp⟩

/-- Evaluation of the zero `p⁻¹`-linear endomorphism at `x : R`. -/
@[simp, grind =]
theorem zero_apply (x : R) : (0 : FrobeniusEnd R p) x = 0 := rfl

/-- Pointwise addition on `FrobeniusEnd R p`. -/
instance instAdd : Add (FrobeniusEnd R p) where
  add φ ψ := ⟨φ.toAddMonoidHom + ψ.toAddMonoidHom, fun a b ↦ by
    change φ (a ^ p * b) + ψ (a ^ p * b) = a * (φ b + ψ b)
    rw [φ.map_pow_mul, ψ.map_pow_mul, mul_add]⟩

/-- Evaluation of the sum `φ + ψ` at `x : R`. -/
@[simp, grind =]
theorem add_apply (φ ψ : FrobeniusEnd R p) (x : R) : (φ + ψ) x = φ x + ψ x := rfl

/-- Pointwise negation on `FrobeniusEnd R p`. -/
instance instNeg : Neg (FrobeniusEnd R p) where
  neg φ := ⟨-φ.toAddMonoidHom, fun a b ↦ by
    change -φ (a ^ p * b) = a * (-φ b); rw [φ.map_pow_mul, mul_neg]⟩

/-- Evaluation of the negation `-φ` at `x : R`. -/
@[simp, grind =]
theorem neg_apply (φ : FrobeniusEnd R p) (x : R) : (-φ) x = -φ x := rfl

/-- Pointwise subtraction on `FrobeniusEnd R p`. -/
instance instSub : Sub (FrobeniusEnd R p) where
  sub φ ψ := ⟨φ.toAddMonoidHom - ψ.toAddMonoidHom, fun a b ↦ by
    change φ (a ^ p * b) - ψ (a ^ p * b) = a * (φ b - ψ b)
    rw [φ.map_pow_mul, ψ.map_pow_mul, mul_sub]⟩

/-- Evaluation of the difference `φ - ψ` at `x : R`. -/
@[simp, grind =]
theorem sub_apply (φ ψ : FrobeniusEnd R p) (x : R) : (φ - ψ) x = φ x - ψ x := rfl

/-- Natural-number scalar action on `FrobeniusEnd R p`. -/
instance instSMulNat : SMul ℕ (FrobeniusEnd R p) where
  smul n φ := ⟨n • φ.toAddMonoidHom, fun a b ↦ by
    change n • φ (a ^ p * b) = a * (n • φ b); rw [φ.map_pow_mul, mul_smul_comm]⟩

/-- Integer scalar action on `FrobeniusEnd R p`. -/
instance instSMulInt : SMul ℤ (FrobeniusEnd R p) where
  smul n φ := ⟨n • φ.toAddMonoidHom, fun a b ↦ by
    change n • φ (a ^ p * b) = a * (n • φ b); rw [φ.map_pow_mul, mul_smul_comm]⟩

/-- Abelian group structure on `FrobeniusEnd R p`. -/
instance instAddCommGroup : AddCommGroup (FrobeniusEnd R p) :=
  (show Function.Injective (toAddMonoidHom : FrobeniusEnd R p → (R →+ R)) from
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl).addCommGroup _ rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Premultiplication scalar action of `R` on `FrobeniusEnd R p`: `(r • φ) x = φ (r * x)`. -/
instance instSMul : SMul R (FrobeniusEnd R p) where
  smul r φ := ⟨φ.toAddMonoidHom.comp (AddMonoidHom.mulLeft r), fun a b ↦ by
    change φ (r * (a ^ p * b)) = a * φ (r * b); rw [mul_left_comm, φ.map_pow_mul]⟩

/-- Evaluation of the premultiplication scalar action `(r • φ) x = φ (r * x)`. -/
@[simp, grind =]
theorem smul_apply (r : R) (φ : FrobeniusEnd R p) (x : R) : (r • φ) x = φ (r * x) := rfl

/-- Premultiplication `R`-module structure on `FrobeniusEnd R p`. -/
instance instModule : Module R (FrobeniusEnd R p) where
  one_smul φ := ext fun x ↦ by rw [smul_apply, one_mul]
  mul_smul r s φ := ext fun x ↦ by
    rw [smul_apply, smul_apply, smul_apply]; exact congrArg φ (by ring)
  smul_zero _ := ext fun _ ↦ rfl
  smul_add _ _ _ := ext fun _ ↦ rfl
  add_smul r s φ := ext fun x ↦ by
    change φ ((r + s) * x) = φ (r * x) + φ (s * x); rw [add_mul, map_add]
  zero_smul φ := ext fun x ↦ by change φ (0 * x) = 0; rw [zero_mul, map_zero]

/-- **Additive equivalence with `FrobeniusBase`-linear forms**: when `p` is prime and `(p : R) = 0`,
`FrobeniusEnd R p` is additively isomorphic to
`R →ₗ[PaperLib.FrobeniusBase R p hp] PaperLib.FrobeniusBase R p hp`. -/
noncomputable def equivLinearMapFrobeniusBase [Fact p.Prime] (hp : (p : R) = 0) :
    FrobeniusEnd R p ≃+
      (R →ₗ[PaperLib.FrobeniusBase R p hp] PaperLib.FrobeniusBase R p hp) where
  toFun φ :=
    { toFun := fun r ↦ PaperLib.toFrobeniusBase R p hp (φ r)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun a₀ b ↦ by
        obtain ⟨a, rfl⟩ := (PaperLib.toFrobeniusBase R p hp).surjective a₀
        rw [PaperLib.toFrobeniusBase_smul_self hp, φ.map_pow_mul, map_mul, RingHom.id_apply,
          smul_eq_mul] }
  invFun ψ :=
    { toAddMonoidHom := (PaperLib.toFrobeniusBase R p hp).symm.toAddMonoidHom.comp ψ.toAddMonoidHom
      map_pow_mul' := fun a b ↦ by
        change (PaperLib.toFrobeniusBase R p hp).symm (ψ (a ^ p * b)) =
          a * (PaperLib.toFrobeniusBase R p hp).symm (ψ b)
        rw [← PaperLib.toFrobeniusBase_smul_self hp a b, map_smul, smul_eq_mul, map_mul,
          RingEquiv.symm_apply_apply] }
  left_inv φ := ext fun r ↦ (PaperLib.toFrobeniusBase R p hp).symm_apply_apply (φ r)
  right_inv ψ := LinearMap.ext fun r ↦ (PaperLib.toFrobeniusBase R p hp).apply_symm_apply (ψ r)
  map_add' φ ψ := LinearMap.ext fun r ↦ by simp [map_add]

/-- Forward evaluation of `equivLinearMapFrobeniusBase hp` at `φ` and `r`. -/
@[simp, grind =]
theorem equivLinearMapFrobeniusBase_apply [Fact p.Prime] (hp : (p : R) = 0)
    (φ : FrobeniusEnd R p) (r : R) :
    equivLinearMapFrobeniusBase hp φ r = PaperLib.toFrobeniusBase R p hp (φ r) := rfl

/-- Inverse evaluation of `equivLinearMapFrobeniusBase hp` at `ψ` and `r`. -/
@[simp, grind =]
theorem equivLinearMapFrobeniusBase_symm_apply [Fact p.Prime] (hp : (p : R) = 0)
    (ψ : R →ₗ[PaperLib.FrobeniusBase R p hp] PaperLib.FrobeniusBase R p hp) (r : R) :
    (equivLinearMapFrobeniusBase hp).symm ψ r =
      (PaperLib.toFrobeniusBase R p hp).symm (ψ r) := rfl

/-- **Equivalence between normalized `p⁻¹`-linear endomorphisms and Frobenius splittings**: when
`p` is prime and `(p : R) = 0`, `{φ : FrobeniusEnd R p // φ 1 = 1} ≃ FrobeniusSplitting R p`. -/
def splittingEquiv [Fact p.Prime] (hp : (p : R) = 0) :
    {φ : FrobeniusEnd R p // φ 1 = 1} ≃ FrobeniusSplitting R p where
  toFun φ := ⟨hp, φ.val.toAddMonoidHom, φ.val.map_pow_mul, φ.property⟩
  invFun σ := ⟨⟨σ.toAddMonoidHom, σ.map_pow_mul⟩, map_one σ⟩
  left_inv _ := Subtype.ext (ext fun _ ↦ rfl)
  right_inv _ := FrobeniusSplitting.ext fun _ ↦ rfl

/-- Forward evaluation of `splittingEquiv hp` at `φ` and `r`. -/
@[simp, grind =]
theorem splittingEquiv_apply [Fact p.Prime] (hp : (p : R) = 0)
    (φ : {φ : FrobeniusEnd R p // φ 1 = 1}) (r : R) :
    splittingEquiv hp φ r = φ.val r := rfl

/-- Inverse evaluation of `splittingEquiv hp` at `σ` and `r`. -/
@[simp, grind =]
theorem coe_splittingEquiv_symm_apply [Fact p.Prime] (hp : (p : R) = 0)
    (σ : FrobeniusSplitting R p) (r : R) :
    ((splittingEquiv hp).symm σ : FrobeniusEnd R p) r = σ r := rfl

/-- **`[Nontrivial]` separation witness for `FrobeniusEnd`**: on `Polynomial (ZMod p)` for any prime
`p`, `FrobeniusEnd (Polynomial (ZMod p)) p` is nontrivial and contains nonzero `p⁻¹`-linear
endomorphisms satisfying `φ 1 ≠ 1` (hence not Frobenius splittings). -/
theorem nontrivial_polynomial_zmod (p : ℕ) [Fact p.Prime] :
    Nontrivial (FrobeniusEnd (Polynomial (ZMod p)) p) ∧
      ∃ φ : FrobeniusEnd (Polynomial (ZMod p)) p, φ ≠ 0 ∧ φ 1 ≠ 1 := by
  let σ := Polynomial.zmodSplitting p
  let φ₁ : FrobeniusEnd _ p :=
    (Polynomial.X ^ (p - 1) : Polynomial (ZMod p)) • ⟨σ.toAddMonoidHom, σ.map_pow_mul⟩
  have h1 : φ₁ Polynomial.X = Polynomial.X := by
    change σ (Polynomial.X ^ (p - 1) * Polynomial.X) = Polynomial.X
    rw [pow_sub_one_mul (Fact.out : p.Prime).ne_zero, σ.apply_pow]
  have hne0 : φ₁ ≠ 0 := fun h0 ↦ Polynomial.X_ne_zero (h1.symm.trans (by rw [h0]; rfl))
  have hne1 : φ₁ 1 ≠ 1 := by
    change σ (Polynomial.X ^ (p - 1) * 1) ≠ 1; rw [mul_one]; intro hX
    have hc := congrArg (fun g : Polynomial (ZMod p) ↦ g.coeff 0) hX
    have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
    rw [Polynomial.coeff_zmodSplitting, mul_zero, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ (hp1 h.symm).elim, AddMonoidAlgebra.coeff_one_zero] at hc
    exact zero_ne_one hc
  exact ⟨⟨φ₁, 0, hne0⟩, φ₁, hne0, hne1⟩

end FrobeniusEnd

end TauCeti

namespace MvPolynomial

section FrobeniusTraceLinearEquiv

variable {σ k : Type*} [CommRing k] {p : ℕ} [ExpChar k p] [PerfectRing k p] [Finite σ]

/-- **Polynomial Frobenius trace duality ($S$-module isomorphism
$\Phi : S \xrightarrow{\sim} \mathrm{End}_{p^{-1}}(S)$)**: over a `p`-perfect commutative ring `k`
of exponential characteristic `p` and `[Finite σ]`, `h ↦ (f ↦ frobeniusTrace σ k p (h * f))`
is an `MvPolynomial σ k`-linear isomorphism onto `TauCeti.FrobeniusEnd (MvPolynomial σ k) p`. -/
noncomputable def frobeniusTraceLinearEquiv :
    MvPolynomial σ k ≃ₗ[MvPolynomial σ k] TauCeti.FrobeniusEnd (MvPolynomial σ k) p where
  toFun h :=
    { toAddMonoidHom := (MvPolynomial.frobeniusTrace σ k p).comp (AddMonoidHom.mulLeft h)
      map_pow_mul' := fun g f ↦ by
        change MvPolynomial.frobeniusTrace σ k p (h * (g ^ p * f)) =
          g * MvPolynomial.frobeniusTrace σ k p (h * f)
        exact MvPolynomial.frobeniusTrace_mul_pow_mul h g f }
  map_add' h₁ h₂ := TauCeti.FrobeniusEnd.ext fun f ↦ by
    change MvPolynomial.frobeniusTrace σ k p ((h₁ + h₂) * f) =
      MvPolynomial.frobeniusTrace σ k p (h₁ * f) + MvPolynomial.frobeniusTrace σ k p (h₂ * f)
    rw [add_mul, map_add]
  map_smul' a h := TauCeti.FrobeniusEnd.ext fun f ↦ by
    change MvPolynomial.frobeniusTrace σ k p ((a • h) * f) =
      MvPolynomial.frobeniusTrace σ k p (h * (a * f))
    rw [smul_eq_mul]; exact congrArg (MvPolynomial.frobeniusTrace σ k p) (by ring)
  invFun φ := TauCeti.MvPolynomial.frobeniusTraceDual p φ.toAddMonoidHom
  left_inv h := MvPolynomial.frobeniusTraceDual_frobeniusTrace_comp_mulLeft h
  right_inv φ := TauCeti.FrobeniusEnd.ext fun f ↦
    MvPolynomial.frobeniusTrace_frobeniusTraceDual_mul (p := p) φ.map_pow_mul f

/-- Definitional unfolding of `frobeniusTraceLinearEquiv h` as a function
`MvPolynomial σ k → MvPolynomial σ k`. -/
theorem frobeniusTraceLinearEquiv_def (h : MvPolynomial σ k) :
    ((frobeniusTraceLinearEquiv h : TauCeti.FrobeniusEnd (MvPolynomial σ k) p) :
      MvPolynomial σ k → MvPolynomial σ k) =
      fun f ↦ MvPolynomial.frobeniusTrace σ k p (h * f) := rfl

/-- Evaluation of `frobeniusTraceLinearEquiv h` on `f : MvPolynomial σ k`. -/
@[simp, grind =]
theorem frobeniusTraceLinearEquiv_apply (h f : MvPolynomial σ k) :
    (frobeniusTraceLinearEquiv h : TauCeti.FrobeniusEnd (MvPolynomial σ k) p) f =
      MvPolynomial.frobeniusTrace σ k p (h * f) := rfl

/-- Pairing `frobeniusTraceLinearEquiv.symm φ` with `f` under `frobeniusTrace` recovers `φ f`. -/
@[simp, grind =]
theorem frobeniusTrace_frobeniusTraceLinearEquiv_symm_mul
    (φ : TauCeti.FrobeniusEnd (MvPolynomial σ k) p) (f : MvPolynomial σ k) :
    MvPolynomial.frobeniusTrace σ k p (frobeniusTraceLinearEquiv.symm φ * f) = φ f := by
  rw [← frobeniusTraceLinearEquiv_apply, LinearEquiv.apply_symm_apply]

/-- `frobeniusTraceLinearEquiv.symm φ` equals
`TauCeti.MvPolynomial.frobeniusTraceDual p φ.toAddMonoidHom`. -/
@[simp, grind =]
theorem frobeniusTraceLinearEquiv_symm_apply
    (φ : TauCeti.FrobeniusEnd (MvPolynomial σ k) p) :
    (frobeniusTraceLinearEquiv (σ := σ) (k := k) (p := p)).symm φ =
      TauCeti.MvPolynomial.frobeniusTraceDual p φ.toAddMonoidHom := rfl

end FrobeniusTraceLinearEquiv

section FrobeniusTraceLinearEquivFintype

variable {τ k : Type*} [CommRing k] {p : ℕ} [ExpChar k p] [PerfectRing k p]
  [Fintype τ] [DecidableEq τ]

/-- **Explicit Cartier-dual sum formula for `frobeniusTraceLinearEquiv.symm`**: over `[Fintype τ]`
and `[DecidableEq τ]` with `[NeZero p]`, `frobeniusTraceLinearEquiv.symm φ` expands explicitly as
`∑ γ : τ →₀ Fin p, (φ (monomial γ 1)) ^ p * monomial (δ - γ) 1`. -/
theorem frobeniusTraceLinearEquiv_symm_eq_sum [NeZero p]
    (φ : TauCeti.FrobeniusEnd (MvPolynomial τ k) p) :
    (frobeniusTraceLinearEquiv (σ := τ) (k := k) (p := p)).symm φ =
      ∑ γ : τ →₀ Fin p,
        (φ (MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero p)) 1)) ^ p *
          MvPolynomial.monomial
            ((Finsupp.equivFunOnFinite.symm fun _ ↦ p - 1) -
              γ.mapRange Fin.val (Fin.val_zero p)) 1 := by
  refine TauCeti.MvPolynomial.eq_of_forall_frobeniusTrace_mul_eq (p := p) fun f ↦ ?_
  rw [frobeniusTrace_frobeniusTraceLinearEquiv_symm_mul]
  have hbase (η : τ →₀ Fin p) :
      MvPolynomial.frobeniusTrace τ k p
        ((∑ γ : τ →₀ Fin p,
          (φ (MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero p)) 1)) ^ p *
            MvPolynomial.monomial
              ((Finsupp.equivFunOnFinite.symm fun _ ↦ p - 1) -
                γ.mapRange Fin.val (Fin.val_zero p)) 1) *
          MvPolynomial.monomial (η.mapRange Fin.val (Fin.val_zero p)) 1) =
        φ (MvPolynomial.monomial (η.mapRange Fin.val (Fin.val_zero p)) 1) := by
    rw [Finset.sum_mul, map_sum]
    have hterm (γ : τ →₀ Fin p) :
        MvPolynomial.frobeniusTrace τ k p
          ((φ (MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero p)) 1)) ^ p *
            MvPolynomial.monomial
              ((Finsupp.equivFunOnFinite.symm fun _ ↦ p - 1) -
                γ.mapRange Fin.val (Fin.val_zero p)) 1 *
            MvPolynomial.monomial (η.mapRange Fin.val (Fin.val_zero p)) 1) =
          if η = γ then φ (MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero p)) 1)
          else 0 := by
      rw [mul_assoc, MvPolynomial.frobeniusTrace_pow_mul, frobeniusTrace_monomial_tsub_mul_monomial]
      split_ifs <;> simp
    simp_rw [hterm]; simp
  conv_lhs => rw [sum_pow_inverseCartier (p := p) f, map_sum]
  conv_rhs => rw [sum_pow_inverseCartier (p := p) f, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [φ.map_pow_mul, MvPolynomial.frobeniusTrace_mul_pow_mul, hbase]

end FrobeniusTraceLinearEquivFintype

section TraceClassification

variable {σ k : Type*} [CommRing k] {p : ℕ} [hp : Fact p.Prime] [ExpChar k p] [PerfectRing k p]
  [Finite σ]

/-- Construct a `TauCeti.FrobeniusSplitting (MvPolynomial σ k) p` from any polynomial
`h : MvPolynomial σ k` of Frobenius trace `1` via `f ↦ frobeniusTrace σ k p (h * f)`. -/
noncomputable def frobeniusSplittingOfTrace {h : MvPolynomial σ k}
    (hh : MvPolynomial.frobeniusTrace σ k p h = 1) :
    TauCeti.FrobeniusSplitting (MvPolynomial σ k) p where
  char_eq_zero := mvPolynomial_natCast_eq_zero σ k p
  toAddMonoidHom := (MvPolynomial.frobeniusTrace σ k p).comp (AddMonoidHom.mulLeft h)
  map_pow_mul' g f := MvPolynomial.frobeniusTrace_mul_pow_mul h g f
  map_one' := by change MvPolynomial.frobeniusTrace σ k p (h * 1) = 1; rw [mul_one, hh]

/-- Definitional unfolding of `frobeniusSplittingOfTrace hh` as a function
`MvPolynomial σ k → MvPolynomial σ k`. -/
theorem frobeniusSplittingOfTrace_def {h : MvPolynomial σ k}
    (hh : MvPolynomial.frobeniusTrace σ k p h = 1) :
    (frobeniusSplittingOfTrace hh : MvPolynomial σ k → MvPolynomial σ k) =
      fun f ↦ MvPolynomial.frobeniusTrace σ k p (h * f) := rfl

/-- Evaluation of `frobeniusSplittingOfTrace hh` at `f : MvPolynomial σ k`. -/
@[simp, grind =]
theorem frobeniusSplittingOfTrace_apply {h : MvPolynomial σ k}
    (hh : MvPolynomial.frobeniusTrace σ k p h = 1) (f : MvPolynomial σ k) :
    frobeniusSplittingOfTrace hh f = MvPolynomial.frobeniusTrace σ k p (h * f) := rfl

/-- **Trace classification of polynomial Frobenius splittings**: over a `p`-perfect commutative ring
`k` of prime exponential characteristic `p` and `[Finite σ]`, Frobenius splittings of
`MvPolynomial σ k` at `p` correspond bijectively to `{h // frobeniusTrace σ k p h = 1}`. -/
noncomputable def frobeniusSplittingTraceEquiv :
    {h : MvPolynomial σ k // MvPolynomial.frobeniusTrace σ k p h = 1} ≃
      TauCeti.FrobeniusSplitting (MvPolynomial σ k) p where
  toFun h := frobeniusSplittingOfTrace h.property
  invFun φ :=
    ⟨TauCeti.MvPolynomial.frobeniusTraceDual p φ.toAddMonoidHom, by
      simpa only [mul_one, TauCeti.FrobeniusSplitting.coe_toAddMonoidHom, map_one] using
        MvPolynomial.frobeniusTrace_frobeniusTraceDual_mul (p := p) φ.map_pow_mul 1⟩
  left_inv := fun ⟨h, _⟩ ↦ by
    ext1; exact MvPolynomial.frobeniusTraceDual_frobeniusTrace_comp_mulLeft h
  right_inv φ := by
    refine TauCeti.FrobeniusSplitting.ext fun f ↦ ?_
    rw [frobeniusSplittingOfTrace_apply]
    exact MvPolynomial.frobeniusTrace_frobeniusTraceDual_mul (p := p) φ.map_pow_mul f

/-- Definitional unfolding of `frobeniusSplittingTraceEquiv h`. -/
theorem frobeniusSplittingTraceEquiv_def
    (h : {h : MvPolynomial σ k // MvPolynomial.frobeniusTrace σ k p h = 1}) :
    frobeniusSplittingTraceEquiv h = frobeniusSplittingOfTrace h.property := rfl

/-- Evaluation of `frobeniusSplittingTraceEquiv h` on `f : MvPolynomial σ k`. -/
@[simp, grind =]
theorem frobeniusSplittingTraceEquiv_apply
    (h : {h : MvPolynomial σ k // MvPolynomial.frobeniusTrace σ k p h = 1})
    (f : MvPolynomial σ k) :
    frobeniusSplittingTraceEquiv h f = MvPolynomial.frobeniusTrace σ k p (h.val * f) := rfl

/-- Pairing `(frobeniusSplittingTraceEquiv.symm φ).1` with `f` under `frobeniusTrace` recovers
`φ f`. -/
@[simp, grind =]
theorem frobeniusTrace_frobeniusSplittingTraceEquiv_symm_mul
    (φ : TauCeti.FrobeniusSplitting (MvPolynomial σ k) p) (f : MvPolynomial σ k) :
    MvPolynomial.frobeniusTrace σ k p ((frobeniusSplittingTraceEquiv.symm φ).val * f) = φ f := by
  change frobeniusSplittingTraceEquiv (frobeniusSplittingTraceEquiv.symm φ) f = φ f
  rw [Equiv.apply_symm_apply]

/-- The underlying polynomial of `frobeniusSplittingTraceEquiv.symm φ` equals
`TauCeti.MvPolynomial.frobeniusTraceDual p φ.toAddMonoidHom`. -/
@[simp, grind =]
theorem coe_frobeniusSplittingTraceEquiv_symm_apply
    (φ : TauCeti.FrobeniusSplitting (MvPolynomial σ k) p) :
    ((frobeniusSplittingTraceEquiv (σ := σ) (k := k) (p := p)).symm φ : MvPolynomial σ k) =
      TauCeti.MvPolynomial.frobeniusTraceDual p φ.toAddMonoidHom := rfl

end TraceClassification

section StandardSplitting

/-- **The standard affine Frobenius splitting** on `MvPolynomial σ k` over a `p`-perfect
commutative ring `k` of prime exponential characteristic `p` and `[Finite σ]`, associated via
trace duality to `(∏ i, X i) ^ (p - 1)`. -/
noncomputable def standardFrobeniusSplitting (σ k : Type*) [Finite σ] [CommRing k] (p : ℕ)
    [Fact p.Prime] [ExpChar k p] [PerfectRing k p] :
    TauCeti.FrobeniusSplitting (MvPolynomial σ k) p :=
  let _ := Fintype.ofFinite σ
  frobeniusSplittingOfTrace
    (TauCeti.MvPolynomial.frobeniusTrace_prod_X_pow (σ := σ) (R := k) (p := p))

/-- Definitional unfolding of `standardFrobeniusSplitting σ k p`. -/
theorem standardFrobeniusSplitting_def (σ k : Type*) [Finite σ] [CommRing k] (p : ℕ)
    [Fact p.Prime] [ExpChar k p] [PerfectRing k p] :
    standardFrobeniusSplitting σ k p =
      let _ := Fintype.ofFinite σ
      frobeniusSplittingOfTrace
        (TauCeti.MvPolynomial.frobeniusTrace_prod_X_pow (σ := σ) (R := k) (p := p)) := rfl

section Properties

variable {σ k : Type*} [CommRing k] {p : ℕ} [Fact p.Prime] [ExpChar k p] [PerfectRing k p]

/-- Over `[Fintype σ]`, `standardFrobeniusSplitting` evaluates via `(∏ i, X i) ^ (p - 1)`. -/
theorem standardFrobeniusSplitting_apply_fintype [Fintype σ] (f : MvPolynomial σ k) :
    standardFrobeniusSplitting σ k p f =
      MvPolynomial.frobeniusTrace σ k p ((∏ i, MvPolynomial.X i) ^ (p - 1) * f) := by
  have hprod : (@Finset.univ σ (Fintype.ofFinite σ)).prod
      (MvPolynomial.X : σ → MvPolynomial σ k) = ∏ i, MvPolynomial.X i :=
    Finset.prod_congr (by ext i; simp) fun _ _ ↦ rfl
  change MvPolynomial.frobeniusTrace σ k p
    (((@Finset.univ σ (Fintype.ofFinite σ)).prod MvPolynomial.X) ^ (p - 1) * f) = _; rw [hprod]

/-- **Coefficient formula for `standardFrobeniusSplitting`**: the `d`-th coefficient of
`standardFrobeniusSplitting σ k p f` is `(frobeniusEquiv k p).symm (f.coeff (p • d))`. -/
@[simp, grind =]
theorem coeff_standardFrobeniusSplitting [Finite σ] (f : MvPolynomial σ k) (d : σ →₀ ℕ) :
    (standardFrobeniusSplitting σ k p f).coeff d =
      (frobeniusEquiv k p).symm (f.coeff (p • d)) := by
  let _ := Fintype.ofFinite σ
  rw [standardFrobeniusSplitting_apply_fintype, MvPolynomial.coeff_frobeniusTrace_prod_X_pow_mul]

/-- The standard affine Frobenius splitting is compatible with every coordinate subspace ideal
`Ideal.span (MvPolynomial.X '' s)`. -/
theorem isCompatible_standardFrobeniusSplitting_span_X_image [Finite σ] (s : Set σ) :
    (standardFrobeniusSplitting σ k p).IsCompatible
      (Ideal.span (MvPolynomial.X '' s : Set (MvPolynomial σ k))) := by
  let _ := Fintype.ofFinite σ
  rw [TauCeti.FrobeniusSplitting.isCompatible_iff]; intro f hf
  rw [standardFrobeniusSplitting_apply_fintype]
  exact TauCeti.MvPolynomial.frobeniusTrace_prod_X_pow_mul_mem_ideal_span_X_image hf

private lemma prod_finset_X_eq_monomial (T : Finset σ) :
    (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial σ k)) =
      MvPolynomial.monomial (∑ i ∈ T, Finsupp.single i 1) 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma sum_finset_single_one_le_iff {T : Finset σ} {d : σ →₀ ℕ} :
    (∑ i ∈ T, Finsupp.single i (1 : ℕ)) ≤ d ↔ ∀ i ∈ T, 1 ≤ d i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.forall_mem_insert]
    refine ⟨fun h ↦ ⟨?_, ih.mp fun i ↦ le_trans (Nat.le_add_left _ _) (h i)⟩,
      fun ⟨ha1, hs1⟩ i ↦ ?_⟩
    · have ha_le := h a; rw [add_apply, Finsupp.single_eq_same] at ha_le
      exact le_trans (Nat.le_add_right 1 _) ha_le
    · rw [add_apply]
      by_cases hia : i = a
      · subst hia; rw [Finsupp.single_eq_same]
        have hs0 : (∑ j ∈ s, Finsupp.single j (1 : ℕ)) i = 0 := by
          rw [sum_apply]
          exact Finset.sum_eq_zero fun j hj ↦
            Finsupp.single_eq_of_ne' (fun hja ↦ ha (hja ▸ hj))
        rwa [hs0, add_zero]
      · rw [Finsupp.single_eq_of_ne hia, zero_add]; exact ih.mpr hs1 i

/-- **Simultaneous compatibility with all squarefree monomial ideals**: for any family
`ℱ : Set (Finset σ)` of finite subsets of `σ`, the squarefree monomial ideal generated by
`{∏ i ∈ T, X i | T ∈ ℱ}` is compatible with `standardFrobeniusSplitting σ k p`. -/
theorem isCompatible_standardFrobeniusSplitting_span_squarefree [Finite σ]
    (ℱ : Set (Finset σ)) :
    (standardFrobeniusSplitting σ k p).IsCompatible
      (Ideal.span
        ((fun T : Finset σ ↦ ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial σ k)) '' ℱ)) := by
  have himg : ((fun T : Finset σ ↦ ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial σ k)) '' ℱ) =
      ((fun s : σ →₀ ℕ ↦ MvPolynomial.monomial s (1 : k)) ''
        ((fun T : Finset σ ↦ ∑ i ∈ T, Finsupp.single i 1) '' ℱ)) := by
    rw [Set.image_image]; ext g; simp only [Set.mem_image, prod_finset_X_eq_monomial]
  rw [TauCeti.FrobeniusSplitting.isCompatible_iff]; intro f hf
  rw [himg, MvPolynomial.mem_ideal_span_monomial_image] at hf ⊢
  intro d hd
  rw [MvPolynomial.mem_support_iff, coeff_standardFrobeniusSplitting, ne_eq,
    EmbeddingLike.map_eq_zero_iff, ← ne_eq, ← MvPolynomial.mem_support_iff] at hd
  obtain ⟨_, ⟨T, hT, rfl⟩, hle⟩ := hf (p • d) hd
  refine ⟨∑ i ∈ T, Finsupp.single i 1, ⟨T, hT, rfl⟩,
    sum_finset_single_one_le_iff.mpr fun i hi ↦ ?_⟩
  have hpi : 1 ≤ p * d i := by
    simpa [smul_apply, smul_eq_mul] using sum_finset_single_one_le_iff.mp hle i hi
  by_contra! h0; rw [Nat.lt_one_iff.mp h0, mul_zero] at hpi; omega

/-- Every quotient `MvPolynomial σ k ⧸ I` by a squarefree monomial ideal `I` over a `p`-perfect
commutative ring `k` of prime exponential characteristic `p` satisfies `Ring.IsFrobeniusSplit`. -/
theorem isFrobeniusSplit_quotient_span_squarefree [Finite σ] (ℱ : Set (Finset σ)) :
    Ring.IsFrobeniusSplit
      (MvPolynomial σ k ⧸
        Ideal.span
          ((fun T : Finset σ ↦ ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial σ k)) '' ℱ))
      p :=
  Ring.IsFrobeniusSplit.quotient (isCompatible_standardFrobeniusSplitting_span_squarefree ℱ)

end Properties

end StandardSplitting

/-! ### 3. Fedder's colon compatibility criterion and ambient projective local lifting -/

section ColonCompatibility

/-- **Frobenius trace contraction of bracket powers**: `MvPolynomial.frobeniusTrace σ k p` maps
`I.bracketPow p` into `I` for every ideal `I : Ideal (MvPolynomial σ k)`. -/
theorem frobeniusTrace_mem_of_mem_bracketPow {σ k : Type*} [CommRing k] {p : ℕ}
    [ExpChar k p] [PerfectRing k p] [Finite σ] (I : Ideal (MvPolynomial σ k))
    {a : MvPolynomial σ k} (ha : a ∈ I.bracketPow p) :
    MvPolynomial.frobeniusTrace σ k p a ∈ I := by
  rw [Ideal.bracketPow_def] at ha
  have h : ∀ r : MvPolynomial σ k, MvPolynomial.frobeniusTrace σ k p (r * a) ∈ I := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx; intro r
      simpa only [mul_comm r, MvPolynomial.frobeniusTrace_pow_mul] using
        I.mul_mem_right (MvPolynomial.frobeniusTrace σ k p r) hb
    | zero => intro _; simp
    | add x y _ _ hx hy => intro r; simpa only [mul_add, map_add] using I.add_mem (hx r) (hy r)
    | smul s x _ hx => intro r; simpa only [smul_eq_mul, ← mul_assoc] using hx (r * s)
  simpa only [one_mul] using h 1

/-- **Fedder's polynomial compatibility criterion**: for `hh : frobeniusTrace σ k p h = 1` and
`I : Ideal (MvPolynomial σ k)`, `(frobeniusSplittingOfTrace hh).IsCompatible I ↔
h ∈ (I.bracketPow p).colon I`. -/
@[simp, grind =]
theorem isCompatible_frobeniusSplittingOfTrace_iff {σ k : Type*} [CommRing k] {p : ℕ}
    [hp : Fact p.Prime] [ExpChar k p] [PerfectRing k p] [Finite σ] {h : MvPolynomial σ k}
    (hh : MvPolynomial.frobeniusTrace σ k p h = 1) (I : Ideal (MvPolynomial σ k)) :
    (frobeniusSplittingOfTrace hh).IsCompatible I ↔ h ∈ (I.bracketPow p).colon I := by
  classical
  let _ := Fintype.ofFinite σ
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [TauCeti.FrobeniusSplitting.isCompatible_iff, Submodule.mem_colon]
  refine ⟨fun hcompat f hf ↦ ?_, fun hcolon f hf ↦ ?_⟩
  · rw [smul_eq_mul, sum_pow_inverseCartier (p := p) (h * f)]
    refine Ideal.sum_mem _ fun γ _ ↦ Ideal.mul_mem_right _ _ (Ideal.pow_mem_bracketPow ?_ p)
    rw [inverseCartier_eq_frobeniusTrace_mul, mul_left_comm,
      ← frobeniusSplittingOfTrace_apply hh]
    exact hcompat _ (I.mul_mem_left _ hf)
  · rw [frobeniusSplittingOfTrace_apply]
    exact frobeniusTrace_mem_of_mem_bracketPow I (by simpa only [smul_eq_mul] using hcolon f hf)

end ColonCompatibility

end MvPolynomial

/-- **Principal non-zero-divisor bracket-power colon identity**: for any non-zero-divisor `f` in a
commutative ring `R` and any nonzero exponent `q ≠ 0`,
`((Ideal.span {f}).bracketPow q).colon (Ideal.span {f}) = Ideal.span {f ^ (q - 1)}`. -/
theorem Ideal.colon_span_singleton_bracketPow {R : Type*} [CommRing R] {f : R}
    (hf : f ∈ nonZeroDivisors R) {q : ℕ} (hq : q ≠ 0) :
    ((Ideal.span {f}).bracketPow q).colon (Ideal.span {f}) = Ideal.span {f ^ (q - 1)} := by
  rw [Ideal.span_singleton_bracketPow]
  apply le_antisymm
  · intro g hg
    have hgf : g * f ∈ Ideal.span {f ^ q} := by
      simpa only [smul_eq_mul] using Submodule.mem_colon.mp hg f (Ideal.mem_span_singleton_self f)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hgf
    have hfq : f ^ q * c = (f ^ (q - 1) * c) * f := by
      rw [← pow_sub_one_mul hq f]
      ring
    rw [hfq] at hc
    exact Ideal.mem_span_singleton.mpr ⟨c, (mul_cancel_right_mem_nonZeroDivisors hf).mp hc⟩
  · rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_colon]
    intro y hy; obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy; rw [smul_eq_mul]
    exact Ideal.mem_span_singleton.mpr ⟨c, by rw [← mul_assoc, pow_sub_one_mul hq f]⟩

/-- **Projective local lifting of quotient Frobenius splittings**: if `R` is a local commutative
ring with `hp : (p : R) = 0` projective over `PaperLib.FrobeniusBase R p hp`, and `J ≠ ⊤`, then
every Frobenius splitting `σbar` of `R ⧸ J` at `p` lifts to a `J`-compatible Frobenius splitting
`σ` of `R` at `p` with `hcompat.quotient = σbar`. -/
theorem IsLocalRing.exists_frobeniusSplitting_lift_of_projective {R : Type*} [CommRing R]
    [IsLocalRing R] {p : ℕ} [Fact p.Prime] (hp : (p : R) = 0)
    [Module.Projective (PaperLib.FrobeniusBase R p hp) R] {J : Ideal R} (hJ : J ≠ ⊤)
    (σbar : TauCeti.FrobeniusSplitting (R ⧸ J) p) :
    ∃ (σ : TauCeti.FrobeniusSplitting R p) (hcompat : σ.IsCompatible J),
      hcompat.quotient = σbar := by
  let hpJ : (p : R ⧸ J) = 0 := σbar.char_eq_zero
  let πp : PaperLib.FrobeniusBase R p hp →+* PaperLib.FrobeniusBase (R ⧸ J) p hpJ :=
    (PaperLib.toFrobeniusBase (R ⧸ J) p hpJ).toRingHom.comp
      ((Ideal.Quotient.mk J).comp (PaperLib.toFrobeniusBase R p hp).symm.toRingHom)
  let _ : Algebra (PaperLib.FrobeniusBase R p hp) (PaperLib.FrobeniusBase (R ⧸ J) p hpJ) :=
    πp.toAlgebra
  let πp_lin : PaperLib.FrobeniusBase R p hp →ₗ[PaperLib.FrobeniusBase R p hp]
      PaperLib.FrobeniusBase (R ⧸ J) p hpJ :=
    Algebra.linearMap (PaperLib.FrobeniusBase R p hp) (PaperLib.FrobeniusBase (R ⧸ J) p hpJ)
  have hπp_apply (x : PaperLib.FrobeniusBase R p hp) :
      (PaperLib.toFrobeniusBase (R ⧸ J) p hpJ).symm (πp_lin x) =
        Ideal.Quotient.mk J ((PaperLib.toFrobeniusBase R p hp).symm x) := by
    change (PaperLib.toFrobeniusBase (R ⧸ J) p hpJ).symm
      (algebraMap (PaperLib.FrobeniusBase R p hp) (PaperLib.FrobeniusBase (R ⧸ J) p hpJ) x) = _
    rw [RingHom.algebraMap_toAlgebra]; simp [πp]
  have hπp_surj : Function.Surjective πp_lin := fun y ↦ by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((PaperLib.toFrobeniusBase _ p hpJ).symm y)
    exact ⟨PaperLib.toFrobeniusBase R p hp r,
      (PaperLib.toFrobeniusBase (R ⧸ J) p hpJ).symm.injective
        (by rw [hπp_apply, RingEquiv.symm_apply_apply, hr])⟩
  let g : R →ₗ[PaperLib.FrobeniusBase R p hp] PaperLib.FrobeniusBase (R ⧸ J) p hpJ :=
    { toFun := fun r ↦ PaperLib.toFrobeniusBase (R ⧸ J) p hpJ (σbar (Ideal.Quotient.mk J r))
      map_add' := fun r₁ r₂ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun x r ↦ by
        obtain ⟨a, rfl⟩ := (PaperLib.toFrobeniusBase R p hp).surjective x
        apply (PaperLib.toFrobeniusBase (R ⧸ J) p hpJ).symm.injective
        rw [RingHom.id_apply, RingEquiv.symm_apply_apply, PaperLib.toFrobeniusBase_smul_self,
          map_mul, map_pow, σbar.map_pow_mul, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
          map_mul, RingEquiv.symm_apply_apply]
        simp [πp] }
  obtain ⟨τ, hτ⟩ := Module.projective_lifting_property πp_lin g hπp_surj
  have hτ_apply (r : R) :
      Ideal.Quotient.mk J ((PaperLib.toFrobeniusBase R p hp).symm (τ r)) =
        σbar (Ideal.Quotient.mk J r) := by
    rw [← hπp_apply]
    simpa [g] using congrArg (PaperLib.toFrobeniusBase _ p hpJ).symm (DFunLike.congr_fun hτ r)
  let u : R := (PaperLib.toFrobeniusBase R p hp).symm (τ 1)
  have hπu : Ideal.Quotient.mk J u = 1 := by simpa only [u, map_one] using hτ_apply 1
  have hu_mem : u - 1 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]; exact sub_eq_zero.mpr hπu
  have hu_not_max : u ∉ IsLocalRing.maximalIdeal R := fun hu_max ↦ by
    have h1_max : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      rw [← sub_sub_cancel u 1]
      exact (IsLocalRing.maximalIdeal R).sub_mem hu_max (IsLocalRing.le_maximalIdeal hJ hu_mem)
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1_max)
  obtain ⟨u₀, hu₀⟩ := IsLocalRing.notMem_maximalIdeal.mp hu_not_max
  let v : R := ↑u₀⁻¹
  have hvu : v * u = 1 := hu₀ ▸ Units.inv_mul u₀
  have hπv : Ideal.Quotient.mk J v = 1 := by
    have h1 : Ideal.Quotient.mk J v * Ideal.Quotient.mk J u = 1 := by rw [← map_mul, hvu, map_one]
    rwa [hπu, mul_one] at h1
  let σ : TauCeti.FrobeniusSplitting R p :=
    { char_eq_zero := hp
      toAddMonoidHom :=
        { toFun := fun r ↦ v * (PaperLib.toFrobeniusBase R p hp).symm (τ r)
          map_zero' := by simp
          map_add' := fun x y ↦ by rw [map_add, map_add, mul_add] }
      map_pow_mul' := fun a b ↦ by
        change v * (PaperLib.toFrobeniusBase R p hp).symm (τ (a ^ p * b)) =
          a * (v * (PaperLib.toFrobeniusBase R p hp).symm (τ b))
        rw [← PaperLib.toFrobeniusBase_smul_self hp a b, τ.map_smul, smul_eq_mul, map_mul,
          RingEquiv.symm_apply_apply, mul_left_comm]
      map_one' := hvu }
  have hσ_proj (r : R) : Ideal.Quotient.mk J (σ r) = σbar (Ideal.Quotient.mk J r) := by
    change Ideal.Quotient.mk J (v * (PaperLib.toFrobeniusBase R p hp).symm (τ r)) = _
    rw [map_mul, hπv, one_mul, hτ_apply]
  have hcompat : σ.IsCompatible J := by
    rw [σ.isCompatible_iff]; intro r hr; rw [← Ideal.Quotient.eq_zero_iff_mem] at hr ⊢
    rw [hσ_proj, hr, map_zero]
  refine ⟨σ, hcompat, TauCeti.FrobeniusSplitting.ext fun q ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q; rw [hcompat.quotient_mk, hσ_proj]
