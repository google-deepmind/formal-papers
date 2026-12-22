module

public import PaperLib.RepresentationTheory.ProjectiveRepresentation.Maschke
public import PaperLib.RepresentationTheory.ProjectiveRepresentation.RegularElement

/-!
# Abelian Skew-Pairings, Cyclic Triviality, and the Klein Four-Group Pauli Realization

Building on `TauCeti.RepresentationTheory.ProjectiveRepresentation`,
`PaperLib.RepresentationTheory.ProjectiveRepresentation.Submodule`,
`PaperLib.RepresentationTheory.ProjectiveRepresentation.Maschke`, and
`PaperLib.RepresentationTheory.ProjectiveRepresentation.RegularElement`, this module develops
the abelian theory of factor sets, twisted group algebras, Schur cohomology of finite cyclic
groups, and the Klein four-group Pauli projective representation:

1. **Antisymmetric bicharacter pairing (`TauCeti.skewPairing`)**: for `α : G → G → kˣ` on an
   abelian monoid or group `G`, `ω_α(x, y) = α(x, y) α(y, x)⁻¹` is alternating, skew-symmetric,
   bimultiplicative (`TauCeti.skewPairingHom`), coboundary- and cohomology-invariant, and cuts out
   the radical subgroup `TauCeti.skewPairingRadical α` coinciding with `IsAlphaRegular α` and
   governing commutativity of `twistedMonoidAlgebra k G α`.
2. **Central simplicity (`TauCeti.TwistedMonoidAlgebra.isSimpleRing_of_skewPairingRadical_eq_bot`,
   `TauCeti.TwistedMonoidAlgebra.isSimpleRing_iff_skewPairingRadical_eq_bot`)**: over any field `k`
   and abelian group `G`, `skewPairingRadical α = ⊥` forces trivial center and simplicity of
   `k_α[G]`, with the converse holding when `G` is finite and `k` is algebraically closed.
3. **Cyclic triviality (`TauCeti.IsFactorSet.exists_coboundary_of_isCyclic`,
   `TauCeti.schurMultiplier_eq_zero_of_isCyclic`,
   `TauCeti.IsProjectiveRep.exists_monoidHom_of_isCyclic`)**: over an algebraically closed field,
   every normalized factor set on a finite cyclic group is a normalized coboundary, trivializing
   `schurMultiplier k G` and linearizing every projective representation up to scalar rescaling.
4. **Klein four-group Pauli realization (`TauCeti.KleinFour`, `TauCeti.kleinFourCocycle`,
   `TauCeti.pauliX`, `TauCeti.pauliZ`, `TauCeti.kleinPauliRep`, `TauCeti.kleinTwistedAlgEquivEnd`,
   `TauCeti.kleinRescale`)**: over any commutative ring `k`, `kleinPauliRep k` realizes
   `kleinFourCocycle k` on `k × k`; over any field `k` with `ringChar k ≠ 2`, it is irreducible,
   represents a nonzero `2`-torsion class in `schurMultiplier k KleinFour`, induces
   `k_α[V₄] ≃ₐ[k] Module.End k (k × k)`, and separates projective from linear equivalence.

## Main declarations

* `TauCeti.skewPairing`, `TauCeti.skewPairingHom`, `TauCeti.skewPairingRadical`,
  `TauCeti.mem_skewPairingRadical_iff_isAlphaRegular`,
  `TauCeti.FactorSet.skewPairing_eq_of_cohomologyClass_eq`,
  `TauCeti.TwistedMonoidAlgebra.mul_comm_iff_forall_eq`,
  `TauCeti.forall_eq_swap_iff_skewPairingRadical_eq_top`,
  `TauCeti.TwistedMonoidAlgebra.mul_comm_iff_skewPairingRadical_eq_top`.
* `TauCeti.TwistedMonoidAlgebra.center_eq_bot_of_skewPairingRadical_eq_bot`,
  `TauCeti.TwistedMonoidAlgebra.isSimpleRing_of_skewPairingRadical_eq_bot`,
  `TauCeti.TwistedMonoidAlgebra.isSimpleRing_iff_skewPairingRadical_eq_bot`.
* `TauCeti.IsFactorSet.exists_coboundary_of_isCyclic`,
  `TauCeti.schurMultiplier_eq_zero_of_isCyclic`,
  `TauCeti.schurMultiplier_subsingleton_of_isCyclic`,
  `TauCeti.IsProjectiveRep.exists_monoidHom_of_isCyclic`.
* `TauCeti.KleinFour`, `TauCeti.kleinFourCocycle`, `TauCeti.pauliX`, `TauCeti.pauliZ`,
  `TauCeti.kleinPauliRep`, `TauCeti.instIsFactorSetKleinFourCocycle`,
  `TauCeti.isProjectiveRep_kleinPauliRep`, `TauCeti.isIrreducibleProjectiveRep_kleinPauliRep`,
  `TauCeti.skewPairingRadical_kleinFourCocycle`,
  `TauCeti.two_nsmul_cohomologyClass_kleinPauliRep`,
  `TauCeti.cohomologyClass_kleinPauliRep_ne_zero`, `TauCeti.kleinTwistedAlgEquivEnd`,
  `TauCeti.kleinRescale`, `TauCeti.areProjectivelyEquiv_kleinPauliRep_rescale`,
  `TauCeti.not_isLinearlyProjectiveEquiv_kleinPauliRep_rescale`,
  `TauCeti.exists_nontrivial_kleinPauli_separation_rat`.

## References

* Justin Kaidi, Kantaro Ohmori, Yunqin Zheng, *Symmetry TFTs for Non-invertible Defects*,
  arXiv:2209.11062 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

/-! ### Section 1: Antisymmetric Bicharacter Pairing on Abelian Groups -/

section SkewPairingBasic

variable {k G : Type*} [CommSemiring k]

/-- The **antisymmetric commutator ratio** `ω_α(x, y) = α(x, y) * (α(y, x))⁻¹` attached to a
unit-valued two-variable map `α : G → G → kˣ`. -/
def skewPairing (α : G → G → kˣ) (x y : G) : kˣ := α x y * (α y x)⁻¹

/-- Definitional unfolding of `TauCeti.skewPairing`. -/
theorem skewPairing_def (α : G → G → kˣ) (x y : G) :
    skewPairing α x y = α x y * (α y x)⁻¹ := (rfl)

/-- `skewPairing` is alternating: `ω_α(x, x) = 1` for all `x : G`. -/
@[simp, grind =] theorem skewPairing_self (α : G → G → kˣ) (x : G) : skewPairing α x x = 1 :=
  mul_inv_cancel (α x x)

/-- `skewPairing` is skew-symmetric: `ω_α(y, x) = (ω_α(x, y))⁻¹` for all `x, y : G`. -/
theorem skewPairing_swap (α : G → G → kˣ) (x y : G) :
    skewPairing α y x = (skewPairing α x y)⁻¹ := by
  rw [skewPairing_def, skewPairing_def, mul_inv_rev, inv_inv]

/-- For the trivial factor set `1`, the antisymmetric commutator ratio is identically `1`. -/
@[simp, grind =] theorem skewPairing_trivial (x y : G) :
    skewPairing (1 : G → G → kˣ) x y = 1 := by simp [skewPairing_def]

end SkewPairingBasic

section SkewPairingCommMonoid

variable {k G : Type*} [CommSemiring k] [CommMonoid G]

/-- **Coboundary invariance of `skewPairing`.** On a commutative monoid `G`, rescaling `α` by the
symmetric coboundary `(g₁, g₂) ↦ c g₁ * c g₂ * (c (g₁ * g₂))⁻¹` leaves `skewPairing` unchanged. -/
@[simp] theorem skewPairing_rescale (α : G → G → kˣ) (c : G → kˣ) :
    skewPairing (fun g₁ g₂ ↦ c g₁ * c g₂ * (c (g₁ * g₂))⁻¹ * α g₁ g₂) = skewPairing α := by
  funext x y; simp only [skewPairing_def, mul_comm x y]
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]; abel

section FactorSet

variable (α : G → G → kˣ) [IsFactorSet α]

/-- Left multiplicativity of `skewPairing` for a normalized factor set `α` on a commutative monoid
`G`: `ω_α(x * y, z) = ω_α(x, z) * ω_α(y, z)`. -/
theorem skewPairing_mul_left (x y z : G) :
    skewPairing α (x * y) z = skewPairing α x z * skewPairing α y z := by
  have hc₁ := Additive.ofMul.congr_arg (IsFactorSet.cocycle (α := α) x y z)
  have hc₂ := Additive.ofMul.congr_arg (IsFactorSet.cocycle (α := α) x z y)
  have hc₃ := Additive.ofMul.congr_arg (IsFactorSet.cocycle (α := α) z x y)
  rw [mul_comm z y] at hc₂; rw [mul_comm z x] at hc₃
  apply Additive.ofMul.injective
  simp only [skewPairing_def, ofMul_mul, ofMul_inv] at hc₁ hc₂ hc₃ ⊢
  let f (a b : G) := Additive.ofMul (α a b)
  change f (x * y) z + -f z (x * y) = (f x z + -f z x) + (f y z + -f z y)
  calc f (x * y) z + -f z (x * y)
      = (f (x * y) z + f x y) - (f (x * z) y + f x z) + (f (x * z) y + f z x) -
          (f x y + f z (x * y)) + (f x z + -f z x) := by abel
    _ = (f y z + f x (y * z)) - (f z y + f x (y * z)) + (f x y + f z (x * y)) -
          (f x y + f z (x * y)) + (f x z + -f z x) := by rw [hc₁, hc₂, hc₃]
    _ = (f x z + -f z x) + (f y z + -f z y) := by abel

/-- Right multiplicativity of `skewPairing` for a normalized factor set `α` on a commutative monoid
`G`: `ω_α(x, y * z) = ω_α(x, y) * ω_α(x, z)`. -/
theorem skewPairing_mul_right (x y z : G) :
    skewPairing α x (y * z) = skewPairing α x y * skewPairing α x z :=
  inv_injective <| by
    rw [← skewPairing_swap α x (y * z), skewPairing_mul_left, mul_inv,
      ← skewPairing_swap α x y, ← skewPairing_swap α x z]

variable {α} in
/-- Evaluating `skewPairing α` at `1` in the first slot yields `1` for any normalized factor set. -/
@[simp, grind =] theorem skewPairing_one_left (y : G) : skewPairing α 1 y = 1 := by
  simp [skewPairing_def, IsFactorSet.one_left (α := α), IsFactorSet.one_right (α := α)]

variable {α} in
/-- Evaluating `skewPairing α` at `1` in the second slot yields `1` for any normalized factor
set. -/
@[simp, grind =] theorem skewPairing_one_right (x : G) : skewPairing α x 1 = 1 := by
  simp [skewPairing_def, IsFactorSet.one_left (α := α), IsFactorSet.one_right (α := α)]

/-- The **antisymmetric bicharacter** `G →* G →* kˣ` attached to a normalized factor set `α` on a
commutative monoid `G`. -/
def skewPairingHom : G →* G →* kˣ where
  toFun x := { toFun y := skewPairing α x y, map_one' := skewPairing_one_right x,
               map_mul' := skewPairing_mul_right α x }
  map_one' := MonoidHom.ext skewPairing_one_left
  map_mul' x y := MonoidHom.ext (skewPairing_mul_left α x y)

variable {α} in
/-- Evaluation of `skewPairingHom α` at `x, y : G` recovers `skewPairing α x y`. -/
@[simp, grind =] theorem skewPairingHom_apply (x y : G) :
    skewPairingHom α x y = skewPairing α x y := (rfl)

end FactorSet

/-- Over any commutative semiring `k` and commutative monoid `G`, the twisted monoid algebra
`twistedMonoidAlgebra k G α` is commutative if and only if the factor set `α` is symmetric. -/
theorem TwistedMonoidAlgebra.mul_comm_iff_forall_eq {α : G → G → kˣ} [IsFactorSet α] :
    (∀ a b : twistedMonoidAlgebra k G α, a * b = b * a) ↔ ∀ x y : G, α x y = α y x := by
  refine ⟨fun hcomm x y ↦ (TwistedMonoidAlgebra.commute_of_iff_of_commute (Commute.all x y)).mp
      (hcomm (TwistedMonoidAlgebra.of x) (TwistedMonoidAlgebra.of y)), fun hsym a b ↦ ?_⟩
  have hof (x : G) :
      LinearMap.mulLeft k (TwistedMonoidAlgebra.of x : twistedMonoidAlgebra k G α) =
        LinearMap.mulRight k (TwistedMonoidAlgebra.of x) :=
    (TwistedMonoidAlgebra.basis k G α).ext fun y ↦ by
      simp [TwistedMonoidAlgebra.of_mul_of, hsym x y, mul_comm x y]
  have hall : LinearMap.mulRight k b = LinearMap.mulLeft k b :=
    (TwistedMonoidAlgebra.basis k G α).ext fun x ↦ by simpa using DFunLike.congr_fun (hof x) b
  exact DFunLike.congr_fun hall a

end SkewPairingCommMonoid

section SkewPairingCommGroup

variable {k G : Type*} [CommSemiring k] [CommGroup G] {α : G → G → kˣ} [IsFactorSet α]

/-- Inverting the first argument of `skewPairing α` inverts its value in `kˣ`. -/
@[simp, grind =] theorem skewPairing_inv_left (x y : G) :
    skewPairing α x⁻¹ y = (skewPairing α x y)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← skewPairing_mul_left, inv_mul_cancel, skewPairing_one_left]

/-- Inverting the second argument of `skewPairing α` inverts its value in `kˣ`. -/
@[simp, grind =] theorem skewPairing_inv_right (x y : G) :
    skewPairing α x y⁻¹ = (skewPairing α x y)⁻¹ := (skewPairingHom α x).map_inv y

/-- On an abelian group `G`, the twisted conjugation scalar `twistedConjScalar α x g` coincides
with `skewPairing α x g`. -/
theorem twistedConjScalar_eq_skewPairing (x g : G) :
    twistedConjScalar α x g = skewPairing α x g :=
  twistedConjScalar_of_commute (Commute.all x g)

variable (α) in
/-- The **radical subgroup** `R_α = {g ∈ G | ∀ x : G, ω_α(x, g) = 1}` of `skewPairing α` on an
abelian group `G`. -/
def skewPairingRadical : Subgroup G where
  carrier := {g : G | ∀ x : G, skewPairing α x g = 1}
  one_mem' := skewPairing_one_right
  mul_mem' {g h} hg hh x := by rw [skewPairing_mul_right, hg x, hh x, mul_one]
  inv_mem' {g} hg x := by rw [skewPairing_inv_right, hg x, inv_one]

variable (α) in
/-- Underlying carrier set of `skewPairingRadical α`. -/
theorem skewPairingRadical_def :
    (skewPairingRadical α : Set G) = {g : G | ∀ x : G, skewPairing α x g = 1} := (rfl)

/-- Membership in `skewPairingRadical α` holds iff `skewPairing α x g = 1` for all `x : G`. -/
@[simp, grind =] theorem mem_skewPairingRadical {g : G} :
    g ∈ skewPairingRadical α ↔ ∀ x : G, skewPairing α x g = 1 := Iff.rfl

/-- `skewPairingRadical α` is the kernel of `(skewPairingHom α).flip`. -/
theorem skewPairingRadical_eq_ker : skewPairingRadical α = (skewPairingHom α).flip.ker := by
  ext g; simp [MonoidHom.mem_ker, DFunLike.ext_iff]

/-- The radical subgroup of the trivial factor set `1` is the whole group `⊤`. -/
@[simp] theorem skewPairingRadical_trivial : skewPairingRadical (1 : G → G → kˣ) = ⊤ := by
  ext g; simp

/-- **Characterization of the radical via $\alpha$-regularity.** On an abelian group `G`, an
element lies in `skewPairingRadical α` if and only if it is $\alpha$-regular. -/
theorem mem_skewPairingRadical_iff_isAlphaRegular {g : G} :
    g ∈ skewPairingRadical α ↔ IsAlphaRegular α g := by
  rw [mem_skewPairingRadical, isAlphaRegular_iff]
  exact forall_congr' fun x ↦ by
    rw [skewPairing_def, mul_inv_eq_one]; exact ⟨fun h _ ↦ h, fun h ↦ h (Commute.all x g)⟩

/-- On an abelian group `G`, `α` is symmetric if and only if `skewPairingRadical α = ⊤`. -/
theorem forall_eq_swap_iff_skewPairingRadical_eq_top :
    (∀ x y : G, α x y = α y x) ↔ skewPairingRadical α = ⊤ := by
  rw [Subgroup.eq_top_iff']
  simp only [mem_skewPairingRadical, skewPairing_def, mul_inv_eq_one]
  exact forall_comm

/-- **Commutativity criterion for abelian twisted group algebras.** Over any commutative semiring
`k` and abelian group `G`, `twistedMonoidAlgebra k G α` is commutative if and only if
`skewPairingRadical α = ⊤`. -/
theorem TwistedMonoidAlgebra.mul_comm_iff_skewPairingRadical_eq_top :
    (∀ a b : twistedMonoidAlgebra k G α, a * b = b * a) ↔ skewPairingRadical α = ⊤ :=
  TwistedMonoidAlgebra.mul_comm_iff_forall_eq.trans forall_eq_swap_iff_skewPairingRadical_eq_top

end SkewPairingCommGroup

section SkewPairingCohomology

attribute [local instance] trivialMulDistribMulAction

variable {k G : Type} [CommSemiring k] [CommGroup G]

/-- **Cohomology-class invariance of `skewPairing`.** Two cohomologous factor sets in
`FactorSet G kˣ` on an abelian group `G` induce identical antisymmetric bicharacters. -/
theorem FactorSet.skewPairing_eq_of_cohomologyClass_eq {α₁ α₂ : FactorSet G kˣ}
    (h : α₁.cohomologyClass = α₂.cohomologyClass) :
    skewPairing (Function.curry ⇑α₁) = skewPairing (Function.curry ⇑α₂) := by
  obtain ⟨c, hc⟩ := (FactorSet.cohomologyClass_eq_iff α₁ α₂).mp h
  have hα : Function.curry ⇑α₁ =
      fun g₁ g₂ ↦ c g₁ * c g₂ * (c (g₁ * g₂))⁻¹ * Function.curry ⇑α₂ g₁ g₂ := by
    funext g₁ g₂; have hc' := hc g₁ g₂
    simp only [trivialMulDistribMulAction_smul, Function.curry_apply] at hc' ⊢
    rw [eq_comm, div_eq_iff_eq_mul] at hc'; rw [hc']; simp [div_eq_mul_inv, mul_comm, mul_assoc]
  rw [hα, skewPairing_rescale]

end SkewPairingCohomology

/-! ### Section 2: Central Simplicity Criterion for Abelian Twisted Group Algebras -/

namespace TwistedMonoidAlgebra

section CenterBot

variable {k G : Type*} [CommRing k] [IsDomain k] [CommGroup G] {α : G → G → kˣ} [IsFactorSet α]

/-- Over an integral domain `k` and an abelian group `G`, if `skewPairingRadical α = ⊥` then the
center of `twistedMonoidAlgebra k G α` consists solely of scalar multiples of `1`. -/
theorem center_eq_bot_of_skewPairingRadical_eq_bot (hR : skewPairingRadical α = ⊥) :
    Subalgebra.center k (twistedMonoidAlgebra k G α) = ⊥ := by
  refine eq_bot_iff.mpr fun z hz ↦ Algebra.mem_bot.mpr ⟨(basis k G α).repr z 1, ?_⟩
  apply (basis k G α).repr.injective; ext g
  rw [Algebra.algebraMap_eq_smul_one, ← of_one (α := α), ← basis_apply, map_smul,
    Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  by_cases hg : g = 1
  · subst hg; simp
  · rw [Finsupp.single_eq_of_ne' (Ne.symm hg)]
    refine (basis_repr_eq_zero_of_mem_center_of_not_isAlphaRegular hz ?_).symm
    rwa [← mem_skewPairingRadical_iff_isAlphaRegular, hR, Subgroup.mem_bot]

end CenterBot

section SimpleRing

private theorem basis_repr_linearMap_of_single {k G : Type*} [CommSemiring k] [Monoid G]
    {α : G → G → kˣ} [IsFactorSet α]
    (f : twistedMonoidAlgebra k G α →ₗ[k] twistedMonoidAlgebra k G α)
    (a : twistedMonoidAlgebra k G α) (g h : G) (s : k) (hf : f (of g) = s • of h)
    (hne : ∀ g' ≠ g, (basis k G α).repr (f (of g')) h = 0) :
    (basis k G α).repr (f a) h = (basis k G α).repr a g * s := by
  let b := basis k G α
  let evalH : twistedMonoidAlgebra k G α →ₗ[k] k := b.coord h
  have heval := congrArg (fun y ↦ evalH (f y)) (b.linearCombination_repr a)
  rw [Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum] at heval
  have hsingle : (b.repr a).sum (fun g' c ↦ evalH (f (c • b g'))) =
      evalH (f ((b.repr a g) • b g)) :=
    Finsupp.sum_eq_single g (fun g' _ hg' ↦ by
      rw [map_smul, map_smul, basis_apply]; simp [evalH, b, hne g' hg']) (by simp)
  have hdiag : evalH (f ((b.repr a g) • b g)) = b.repr a g * s := by
    rw [map_smul, map_smul, basis_apply, hf]; simp [evalH, b]
  exact heval.symm.trans (hsingle.trans hdiag)

private theorem basis_repr_mul_inv_ofUnit {k G : Type*} [CommSemiring k] [CommGroup G]
    {α : G → G → kˣ} [IsFactorSet α] (a : twistedMonoidAlgebra k G α) (g₀ h : G) :
    (basis k G α).repr (a * Units.val (ofUnit (k := k) (α := α) g₀)⁻¹) h =
      (basis k G α).repr a (h * g₀) * (α (h * g₀) g₀⁻¹ * (α g₀ g₀⁻¹)⁻¹ : kˣ) := by
  refine basis_repr_linearMap_of_single
    (LinearMap.mulRight k (Units.val (ofUnit (k := k) (α := α) g₀)⁻¹)) a (h * g₀) h
    (α (h * g₀) g₀⁻¹ * (α g₀ g₀⁻¹)⁻¹ : kˣ) ?_ fun g hg ↦ ?_
  · simp [val_inv_ofUnit, Algebra.mul_smul_comm, of_mul_of, smul_smul, Units.val_mul, mul_comm]
  · have hmul_ne : g * g₀⁻¹ ≠ h := fun heq ↦ hg (eq_mul_of_mul_inv_eq heq)
    rw [LinearMap.mulRight_apply, val_inv_ofUnit, Algebra.mul_smul_comm, of_mul_of, smul_smul,
      map_smul, ← basis_apply, Module.Basis.repr_self, FunLike.coe_smul, Pi.smul_apply,
      Finsupp.single_eq_of_ne' hmul_ne, smul_zero]

private theorem basis_repr_ofUnit_conj {k G : Type*} [CommSemiring k] [CommGroup G]
    {α : G → G → kˣ} [IsFactorSet α] (d : twistedMonoidAlgebra k G α) (x h : G) :
    (basis k G α).repr
      (Units.val (ofUnit (k := k) (α := α) x) * d * Units.val (ofUnit (k := k) (α := α) x)⁻¹) h =
      (skewPairing α x h : k) * (basis k G α).repr d h := by
  let ux : (twistedMonoidAlgebra k G α)ˣ := ofUnit x
  let conjX : twistedMonoidAlgebra k G α →ₗ[k] twistedMonoidAlgebra k G α :=
    { toFun y := ux.val * y * (ux⁻¹).val
      map_add' y₁ y₂ := by simp [mul_add, add_mul]
      map_smul' r y := by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
  rw [mul_comm (skewPairing α x h : k)]
  refine basis_repr_linearMap_of_single conjX d h h (skewPairing α x h : k) ?_ fun g hg ↦ ?_
  · simpa [conjX, ux, twistedConjScalar_eq_skewPairing, mul_comm x h] using
      ofUnit_conj_of (k := k) (α := α) x h
  · have hc : conjX (of g) = (skewPairing α x g : k) • of g := by
      simpa [conjX, ux, twistedConjScalar_eq_skewPairing, mul_comm x g] using
        ofUnit_conj_of (k := k) (α := α) x g
    rw [hc, map_smul, ← basis_apply, Module.Basis.repr_self, FunLike.coe_smul, Pi.smul_apply,
      Finsupp.single_eq_of_ne' hg, smul_zero]

variable {k G : Type*} [Field k] [CommGroup G] {α : G → G → kˣ} [IsFactorSet α]

/-- **Sufficiency for central simplicity in arbitrary characteristic and group cardinality.**
Over any field `k` and abelian group `G`, if `skewPairingRadical α = ⊥` then
`twistedMonoidAlgebra k G α` is a simple ring. -/
theorem isSimpleRing_of_skewPairingRadical_eq_bot (hR : skewPairingRadical α = ⊥) :
    IsSimpleRing (twistedMonoidAlgebra k G α) := by
  classical
  let A := twistedMonoidAlgebra k G α
  let b := basis k G α
  have : Nontrivial A := ⟨1, 0, fun h10 ↦ one_ne_zero (α := k) <| by
    have h := congrArg (fun z : A ↦ b.repr z 1) h10
    rwa [← of_one (α := α), basis_repr_of_self, map_zero, FunLike.coe_zero, Pi.zero_apply] at h⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ or_iff_not_imp_left.mpr fun hI ↦ ?_
  rw [← I.one_mem_iff]
  obtain ⟨a₀, ha₀I, ha₀0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
  have hex : ∃ m : ℕ, ∃ a ∈ I, a ≠ 0 ∧ (b.repr a).support.card = m :=
    ⟨(b.repr a₀).support.card, a₀, ha₀I, ha₀0, rfl⟩
  let m : ℕ := Nat.find hex
  obtain ⟨a, haI, ha0, hcard⟩ := Nat.find_spec hex
  have hmin (a' : A) (ha'I : a' ∈ I) (ha'0 : a' ≠ 0) : m ≤ (b.repr a').support.card :=
    Nat.find_min' hex ⟨a', ha'I, ha'0, rfl⟩
  obtain ⟨g₀, hg₀⟩ := Finsupp.support_nonempty_iff.mpr
    fun hr ↦ ha0 (b.repr.injective (hr.trans (map_zero b.repr).symm))
  let cg₀ : k := b.repr a g₀
  have hcg₀ : cg₀ ≠ 0 := Finsupp.mem_support_iff.mp hg₀
  let d : A := cg₀⁻¹ • (a * Units.val (ofUnit (k := k) (α := α) g₀)⁻¹)
  have hdI : d ∈ I := by
    change cg₀⁻¹ • (a * Units.val (ofUnit g₀)⁻¹) ∈ I
    rw [Algebra.smul_def]; exact I.mul_mem_left _ _ (I.mul_mem_right _ _ haI)
  have hd_repr (h : G) :
      b.repr d h = cg₀⁻¹ * (b.repr a (h * g₀) * (α (h * g₀) g₀⁻¹ * (α g₀ g₀⁻¹)⁻¹ : kˣ)) := by
    change b.repr (cg₀⁻¹ • (a * Units.val (ofUnit g₀)⁻¹)) h = _
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, basis_repr_mul_inv_ofUnit]
  have hd_one : b.repr d 1 = 1 := by
    rw [hd_repr 1, one_mul, mul_inv_cancel, Units.val_one, mul_one]; exact inv_mul_cancel₀ hcg₀
  have hd_supp : (b.repr d).support =
      (b.repr a).support.map ⟨fun g ↦ g * g₀⁻¹, mul_left_injective g₀⁻¹⟩ := by
    ext h; simp only [Finsupp.mem_support_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨fun hdh ↦ ⟨h * g₀, fun hz ↦ hdh ?_, mul_inv_cancel_right h g₀⟩, ?_⟩
    · rw [hd_repr h, hz, zero_mul, mul_zero]
    · rintro ⟨g, hg, rfl⟩; rw [hd_repr, inv_mul_cancel_right]
      exact mul_ne_zero (inv_ne_zero hcg₀) (mul_ne_zero hg (Units.ne_zero _))
  have hd_card : (b.repr d).support.card = m := by rw [hd_supp, Finset.card_map, hcard]
  by_cases hsub : ∀ h ∈ (b.repr d).support, h = 1
  · suffices hd_eq_one : d = 1 from hd_eq_one ▸ hdI
    apply b.repr.injective; ext h
    rw [← of_one (α := α), ← basis_apply, Module.Basis.repr_self]
    by_cases hh : h = 1
    · subst hh; simpa using hd_one
    · rw [Finsupp.single_eq_of_ne' (Ne.symm hh)]
      exact Finsupp.notMem_support_iff.mp fun hmem ↦ hh (hsub h hmem)
  · push Not at hsub; obtain ⟨h₀, hh₀_mem, hh₀_ne⟩ := hsub
    have hh₀_not_rad : h₀ ∉ skewPairingRadical α := by rwa [hR, Subgroup.mem_bot]
    rw [mem_skewPairingRadical] at hh₀_not_rad; push Not at hh₀_not_rad
    obtain ⟨x, hx⟩ := hh₀_not_rad
    let ux : Aˣ := ofUnit x
    let d' : A := d - ux.val * d * (ux⁻¹).val
    have hd'I : d' ∈ I := I.sub_mem hdI (I.mul_mem_right _ _ (I.mul_mem_left _ _ hdI))
    have hd'_repr (h : G) : b.repr d' h = (1 - (skewPairing α x h : k)) * b.repr d h := by
      change b.repr (d - ux.val * d * (ux⁻¹).val) h = _
      rw [map_sub, FunLike.coe_sub, Pi.sub_apply, basis_repr_ofUnit_conj]; ring
    have hscalar_ne : (1 : k) - (skewPairing α x h₀ : k) ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hx (Units.ext heq.symm)
    have hd'0 : d' ≠ 0 := fun hz ↦
      mul_ne_zero hscalar_ne (Finsupp.mem_support_iff.mp hh₀_mem)
        (by simpa [hz] using (hd'_repr h₀).symm)
    have hd'_sub : (b.repr d').support ⊆ (b.repr d).support.erase 1 := fun h hh ↦ by
      rw [Finset.mem_erase, Finsupp.mem_support_iff]
      rw [Finsupp.mem_support_iff, hd'_repr h] at hh
      exact ⟨fun h1 ↦ hh (by subst h1; simp), right_ne_zero_of_mul hh⟩
    have hone_mem : (1 : G) ∈ (b.repr d).support :=
      Finsupp.mem_support_iff.mpr (hd_one.symm ▸ one_ne_zero)
    have hlt : (b.repr d').support.card < m :=
      (Finset.card_le_card hd'_sub).trans_lt (hd_card ▸ Finset.card_erase_lt_of_mem hone_mem)
    exact (not_le_of_gt hlt (hmin d' hd'I hd'0)).elim

/-- **Exact simplicity criterion for finite abelian groups over algebraically closed fields.**
Over an algebraically closed field `k` and a finite abelian group `G`, the twisted group algebra
`twistedMonoidAlgebra k G α` is a simple ring if and only if `skewPairingRadical α = ⊥`. -/
theorem isSimpleRing_iff_skewPairingRadical_eq_bot [IsAlgClosed k] [Finite G] :
    IsSimpleRing (twistedMonoidAlgebra k G α) ↔ skewPairingRadical α = ⊥ := by
  refine ⟨fun hsimple ↦ ?_, isSimpleRing_of_skewPairingRadical_eq_bot⟩
  let A := twistedMonoidAlgebra k G α
  let Z := Subalgebra.center k A
  have : Finite (ConjClasses G) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  have : Module.Finite k Z := Module.Finite.of_basis (centerBasis k G α)
  have : Algebra.IsIntegral k Z := Algebra.IsIntegral.of_finite k Z
  have : IsDomain Z := by
    refine @NoZeroDivisors.to_isDomain Z _ ⟨1, 0, Subtype.coe_ne_coe.mp one_ne_zero⟩
      ⟨fun {z₁ z₂} hz ↦ or_iff_not_imp_left.mpr fun hz₁ ↦ ?_⟩
    have hz₁A : (z₁ : A) ≠ 0 := Subtype.coe_ne_coe.mpr hz₁
    let J : TwoSidedIdeal A := TwoSidedIdeal.mk' {x : A | ∃ y : A, x = (z₁ : A) * y}
      ⟨0, (mul_zero _).symm⟩
      (fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ⟨y₁ + y₂, by rw [mul_add, ← hy₁, ← hy₂]⟩)
      (fun ⟨y, hy⟩ ↦ ⟨-y, by rw [mul_neg, ← hy]⟩)
      (fun {x _} ⟨y, hy⟩ ↦ ⟨x * y, by
        rw [hy, ← mul_assoc, Subalgebra.mem_center_iff.mp z₁.property x, mul_assoc]⟩)
      (fun {_ x} ⟨y, hy⟩ ↦ ⟨y * x, by rw [hy, mul_assoc]⟩)
    have hzJ : (z₁ : A) ∈ J := by rw [TwoSidedIdeal.mem_mk']; exact ⟨1, (mul_one _).symm⟩
    have honeJ : (1 : A) ∈ J := IsSimpleRing.one_mem_of_ne_zero_mem J hz₁A hzJ
    rw [TwoSidedIdeal.mem_mk'] at honeJ; obtain ⟨u, hu⟩ := honeJ; apply Subtype.ext
    calc (z₂ : A) = 1 * (z₂ : A) := (one_mul _).symm
      _ = u * ((z₁ : A) * (z₂ : A)) := by
          rw [hu, ← Subalgebra.mem_center_iff.mp z₁.property u, mul_assoc]
      _ = 0 := by rw [show (z₁ : A) * (z₂ : A) = 0 from congrArg Subtype.val hz, mul_zero]
  have hbij : Function.Bijective (algebraMap k Z) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Z)
  have hfinZ : Module.finrank k Z = 1 := by
    rw [← (LinearEquiv.ofBijective (Algebra.linearMap k Z) hbij).finrank_eq, Module.finrank_self]
  have hequiv : skewPairingRadical α ≃ {q : ConjClasses G // IsAlphaRegularClass α q} :=
    Equiv.ofBijective
      (fun g ↦ ⟨ConjClasses.mk g.val,
        (isAlphaRegularClass_mk_iff g.val).mpr
            (mem_skewPairingRadical_iff_isAlphaRegular.mp g.property)⟩)
      ⟨fun g₁ g₂ hq ↦ Subtype.ext <| by
        obtain ⟨c, hc⟩ :=
          isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val hq))
        rwa [mul_comm c g₁.val, mul_inv_cancel_right] at hc,
       fun ⟨q, hq⟩ ↦ by
        obtain ⟨g, rfl⟩ := ConjClasses.exists_rep q
        exact ⟨⟨g, mem_skewPairingRadical_iff_isAlphaRegular.mpr
          ((isAlphaRegularClass_mk_iff g).mp hq)⟩, rfl⟩⟩
  have hcard1 : Nat.card (skewPairingRadical α) = 1 := by
    rw [Nat.card_congr hequiv, ← finrank_center k G α, hfinZ]
  have huniq := (Nat.card_eq_one_iff_unique.mp hcard1).1
  ext g; rw [Subgroup.mem_bot]
  exact ⟨fun hg ↦ congrArg Subtype.val (huniq.elim ⟨g, hg⟩ 1),
    fun hg ↦ hg ▸ (skewPairingRadical α).one_mem⟩

end SimpleRing

end TwistedMonoidAlgebra

/-! ### Section 3: Triviality of Schur Cohomology for Finite Cyclic Groups -/

section CyclicTriviality

/-- **Triviality of normalized factor sets on finite cyclic groups.** Every normalized factor set
`α : G → G → kˣ` on a finite cyclic group `G` over an algebraically closed field `k` is the
coboundary of a normalized cochain `c : G → kˣ` (`c 1 = 1`). -/
theorem IsFactorSet.exists_coboundary_of_isCyclic {k G : Type*} [Field k] [IsAlgClosed k]
    [Group G] [Finite G] [IsCyclic G] (α : G → G → kˣ) [IsFactorSet α] :
    ∃ c : G → kˣ, c 1 = 1 ∧ ∀ g h : G, α g h = c g * c h * (c (g * h))⁻¹ := by
  classical
  have hn_pos : 0 < Nat.card G := Nat.card_pos
  obtain ⟨g₀, hg₀_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have hg₀_pow_n : g₀ ^ Nat.card G = 1 := hg₀_ord ▸ pow_orderOf_eq_one g₀
  let A := twistedMonoidAlgebra k G α
  let d : ℕ → kˣ := Nat.rec 1 fun m dm ↦ dm * α (g₀ ^ m) g₀
  have hof_pow (m : ℕ) :
      (TwistedMonoidAlgebra.of g₀ : A) ^ m = (d m).val • TwistedMonoidAlgebra.of (g₀ ^ m) := by
    induction m with
    | zero => simp [d]
    | succ m ih =>
      rw [pow_succ, ih, Algebra.smul_mul_assoc, TwistedMonoidAlgebra.of_mul_of, smul_smul, pow_succ]
      rfl
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (d (Nat.card G)).val hn_pos
  have hμ0 : μ ≠ 0 := fun hz ↦
    (d (Nat.card G)).ne_zero (by simpa [hz, zero_pow hn_pos.ne'] using hμ.symm)
  let lam : kˣ := Units.mk0 μ hμ0
  let v : A := (lam⁻¹).val • TwistedMonoidAlgebra.of g₀
  have hv_pow (m : ℕ) : v ^ m = (lam⁻¹ ^ m * d m).val • TwistedMonoidAlgebra.of (g₀ ^ m) := by
    dsimp only [v]
    rw [Algebra.smul_def, Commute.mul_pow (Algebra.commutes _ _), ← map_pow, hof_pow,
      Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul]
  have hv_n : v ^ Nat.card G = 1 := by
    rw [hv_pow, inv_pow,
      show lam ^ Nat.card G = d (Nat.card G) from Units.ext (by simpa [lam] using hμ),
      inv_mul_cancel, Units.val_one, one_smul, hg₀_pow_n, TwistedMonoidAlgebra.of_one]
  have hzpow_top : Subgroup.zpowers g₀ = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hg₀_ord])
  have hpow_surj (g : G) : ∃ r : ℕ, g₀ ^ r = g :=
    mem_powers_iff_mem_zpowers.mpr (hzpow_top ▸ Subgroup.mem_top g)
  have hv_eq {r₁ r₂ : ℕ} (h : g₀ ^ r₁ = g₀ ^ r₂) : v ^ r₁ = v ^ r₂ := by
    have hmod : r₁ % Nat.card G = r₂ % Nat.card G := hg₀_ord ▸ pow_eq_pow_iff_modEq.mp h
    have hdiv (m : ℕ) : v ^ m = v ^ (m % Nat.card G) := by
      conv_lhs => rw [← Nat.div_add_mod m (Nat.card G), pow_add, pow_mul, hv_n, one_pow, one_mul]
    rw [hdiv r₁, hdiv r₂, hmod]
  let r (g : G) : ℕ := (hpow_surj g).choose
  have hr (g : G) : g₀ ^ r g = g := (hpow_surj g).choose_spec
  let b (g : G) : kˣ := lam⁻¹ ^ r g * d (r g)
  have hb_of (g : G) : v ^ r g = (b g).val • TwistedMonoidAlgebra.of g := by rw [hv_pow, hr]
  have hb_one : b 1 = 1 := Units.ext <| TwistedMonoidAlgebra.eq_of_smul_of_eq <| by
    rw [← hb_of 1, hv_eq ((hr 1).trans (pow_zero g₀).symm), pow_zero,
      ← TwistedMonoidAlgebra.of_one (α := α), Units.val_one, one_smul]
  have hb_mul (g h : G) : b (g * h) = b g * b h * α g h :=
    Units.ext <| TwistedMonoidAlgebra.eq_of_smul_of_eq <| by
      calc (b (g * h)).val • (TwistedMonoidAlgebra.of (g * h) : A)
          = v ^ (r g + r h) := by
            rw [← hb_of (g * h), hv_eq ((hr (g * h)).trans (by rw [← hr g, ← hr h, ← pow_add]))]
        _ = (b g).val • TwistedMonoidAlgebra.of g * ((b h).val • TwistedMonoidAlgebra.of h) := by
            rw [pow_add, hb_of, hb_of]
        _ = (b g * b h * α g h).val • TwistedMonoidAlgebra.of (g * h) := by
            rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, TwistedMonoidAlgebra.of_mul_of,
              smul_smul, smul_smul, Units.val_mul, Units.val_mul]
            congr 1; simp only [b, Units.val_mul]; ring
  refine ⟨fun g ↦ (b g)⁻¹, by simp [hb_one], fun g h ↦ ?_⟩
  dsimp only; rw [inv_inv, hb_mul g h]
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]; abel

/-- **Linearization of projective representations of finite cyclic groups.** Over an algebraically
closed field `k`, every projective representation `ρ : G → V ≃ₗ[k] V` of a finite cyclic group `G`
is a normalized unit-scalar rescaling of a group homomorphism `σ : G →* (V ≃ₗ[k] V)`. -/
theorem IsProjectiveRep.exists_monoidHom_of_isCyclic {k G V : Type*} [Field k] [IsAlgClosed k]
    [Group G] [Finite G] [IsCyclic G] [AddCommMonoid V] [Module k V]
    {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ} (hρ : IsProjectiveRep ρ α) :
    ∃ (c : G → kˣ) (σ : G →* (V ≃ₗ[k] V)),
      c 1 = 1 ∧ ∀ g : G, ρ g = (σ g).trans (LinearEquiv.smulOfUnit (c g)) := by
  let := hρ.isFactorSet
  obtain ⟨c, hc1, hc⟩ := IsFactorSet.exists_coboundary_of_isCyclic α
  have hrs := hρ.rescale c⁻¹ (by simp [hc1])
  have htriv : (fun g₁ g₂ ↦ (c⁻¹ : G → kˣ) g₁ * (c⁻¹ : G → kˣ) g₂ *
      ((c⁻¹ : G → kˣ) (g₁ * g₂))⁻¹ * α g₁ g₂) = (1 : G → G → kˣ) := by
    funext g₁ g₂; simp only [Pi.inv_apply, inv_inv, Pi.one_apply, hc g₁ g₂]
    apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel
  rw [htriv] at hrs
  refine ⟨c, hrs.toMonoidHom, hc1, fun g ↦ LinearEquiv.ext fun v ↦ ?_⟩
  have hg : hrs.toMonoidHom g = (ρ g).trans (LinearEquiv.smulOfUnit (c g)⁻¹) :=
    congrFun hrs.coe_toMonoidHom g
  simp [hg, smul_smul]

section SchurMultiplierCyclic

attribute [local instance] trivialMulDistribMulAction

variable {k G : Type} [Field k] [IsAlgClosed k] [Group G] [Finite G] [IsCyclic G]

/-- Over an algebraically closed field `k`, every class in `schurMultiplier k G` of a finite cyclic
group `G` vanishes. -/
theorem schurMultiplier_eq_zero_of_isCyclic (ξ : schurMultiplier k G) : ξ = 0 := by
  obtain ⟨γ, rfl⟩ := FactorSet.exists_cohomologyClass_eq (G := G) (M := kˣ) ξ
  let := γ.isFactorSet_curry trivialMulDistribMulAction_smul
  obtain ⟨c, _, hc⟩ := IsFactorSet.exists_coboundary_of_isCyclic (Function.curry ⇑γ)
  refine (FactorSet.cohomologyClass_eq_zero_iff γ).mpr ⟨c, fun g h ↦ ?_⟩
  have hgh := hc g h; simp only [Function.curry_apply] at hgh
  rw [trivialMulDistribMulAction_smul, hgh]; simp [div_eq_mul_inv, mul_comm, mul_assoc]

/-- Over an algebraically closed field `k`, the Schur multiplier `schurMultiplier k G` of a finite
cyclic group `G` is a subsingleton. -/
theorem schurMultiplier_subsingleton_of_isCyclic : Subsingleton (schurMultiplier k G) :=
  ⟨fun ξ₁ ξ₂ ↦ (schurMultiplier_eq_zero_of_isCyclic ξ₁).trans
    (schurMultiplier_eq_zero_of_isCyclic ξ₂).symm⟩

end SchurMultiplierCyclic

end CyclicTriviality

/-! ### Section 4: Klein Four-Group Pauli Realization and Separation Witnesses -/

/-- Multiplicative Klein four-group `Multiplicative (ZMod 2 × ZMod 2)`. -/
abbrev KleinFour : Type := Multiplicative (ZMod 2 × ZMod 2)

section KleinPauliCommRing

private def kleinSign (k : Type*) [CommRing k] (x : ZMod 2) : kˣ := if x = 1 then -1 else 1

private theorem kleinSign_add (k : Type*) [CommRing k] (x y : ZMod 2) :
    kleinSign k (x + y) = kleinSign k x * kleinSign k y := by
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl <;> simp +decide [kleinSign]

/-- The **Klein four-group bicharacter cocycle** `α_Klein((a₁, b₁), (a₂, b₂)) = (-1)^{b₁ a₂}`
valued in `kˣ` over any commutative ring `k`. -/
def kleinFourCocycle (k : Type*) [CommRing k] (g₁ g₂ : KleinFour) : kˣ :=
  if g₁.toAdd.2 = 1 ∧ g₂.toAdd.1 = 1 then -1 else 1

/-- Definitional unfolding of `TauCeti.kleinFourCocycle`. -/
theorem kleinFourCocycle_def (k : Type*) [CommRing k] (g₁ g₂ : KleinFour) :
    kleinFourCocycle k g₁ g₂ = if g₁.toAdd.2 = 1 ∧ g₂.toAdd.1 = 1 then -1 else 1 := (rfl)

/-- Explicit evaluation of `kleinFourCocycle k` on pairs of `ZMod 2` coordinates. -/
@[simp, grind =] theorem kleinFourCocycle_ofAdd (k : Type*) [CommRing k] (a₁ b₁ a₂ b₂ : ZMod 2) :
    kleinFourCocycle k (Multiplicative.ofAdd (a₁, b₁)) (Multiplicative.ofAdd (a₂, b₂)) =
      if b₁ = 1 ∧ a₂ = 1 then -1 else 1 := (rfl)

/-- Every value of `kleinFourCocycle k` squares to `1` in `kˣ`. -/
@[simp, grind =] theorem kleinFourCocycle_sq (k : Type*) [CommRing k] (g₁ g₂ : KleinFour) :
    kleinFourCocycle k g₁ g₂ ^ 2 = 1 := by rw [kleinFourCocycle_def]; split_ifs <;> simp

/-- `kleinFourCocycle k` is a normalized factor set on `KleinFour` over any commutative ring `k`. -/
instance instIsFactorSetKleinFourCocycle (k : Type*) [CommRing k] :
    IsFactorSet (kleinFourCocycle k) where
  cocycle g₁ g₂ g₃ := by
    have hmul (x y : KleinFour) : kleinFourCocycle k x y = kleinSign k (x.toAdd.2 * y.toAdd.1) := by
      have hm : ∀ b a : ZMod 2, (b = 1 ∧ a = 1) ↔ b * a = 1 := by decide
      simp only [kleinFourCocycle_def, kleinSign, hm]
    simp only [hmul, toAdd_mul, Prod.fst_add, Prod.snd_add, ← kleinSign_add]
    congr 1; ring
  one_left g := by simp [kleinFourCocycle_def]

/-- The **Pauli bit-flip automorphism** `X(u, v) = (v, u)` on `k × k`. -/
def pauliX (k : Type*) [CommRing k] : (k × k) ≃ₗ[k] (k × k) where
  toFun p := (p.2, p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := (p.2, p.1)
  left_inv _ := Prod.ext rfl rfl
  right_inv _ := Prod.ext rfl rfl

/-- Coordinate formula for `pauliX k` on `p : k × k`. -/
theorem pauliX_def (k : Type*) [CommRing k] (p : k × k) : pauliX k p = (p.2, p.1) := (rfl)

/-- Evaluation of `pauliX k` on an ordered pair `(u, v)`. -/
@[simp, grind =] theorem pauliX_apply (k : Type*) [CommRing k] (u v : k) :
    pauliX k (u, v) = (v, u) := (rfl)

/-- `pauliX k` is its own inverse linear equivalence. -/
@[simp, grind =] theorem pauliX_symm (k : Type*) [CommRing k] : (pauliX k).symm = pauliX k := (rfl)

/-- Multiplying `pauliX k` by itself gives the identity automorphism. -/
@[simp, grind =] theorem pauliX_mul_pauliX (k : Type*) [CommRing k] : pauliX k * pauliX k = 1 := by
  ext ⟨u, v⟩ <;> rfl

/-- The square of `pauliX k` is the identity automorphism. -/
@[simp, grind =] theorem pauliX_sq (k : Type*) [CommRing k] : pauliX k ^ 2 = 1 := by
  rw [sq, pauliX_mul_pauliX]

/-- The **Pauli phase-flip automorphism** `Z(u, v) = (u, -v)` on `k × k`. -/
def pauliZ (k : Type*) [CommRing k] : (k × k) ≃ₗ[k] (k × k) where
  toFun p := (p.1, -p.2)
  map_add' p q := Prod.ext rfl (neg_add p.2 q.2)
  map_smul' r p := Prod.ext rfl (smul_neg r p.2).symm
  invFun p := (p.1, -p.2)
  left_inv p := Prod.ext rfl (neg_neg p.2)
  right_inv p := Prod.ext rfl (neg_neg p.2)

/-- Coordinate formula for `pauliZ k` on `p : k × k`. -/
theorem pauliZ_def (k : Type*) [CommRing k] (p : k × k) : pauliZ k p = (p.1, -p.2) := (rfl)

/-- Evaluation of `pauliZ k` on an ordered pair `(u, v)`. -/
@[simp, grind =] theorem pauliZ_apply (k : Type*) [CommRing k] (u v : k) :
    pauliZ k (u, v) = (u, -v) := (rfl)

/-- `pauliZ k` is its own inverse linear equivalence. -/
@[simp, grind =] theorem pauliZ_symm (k : Type*) [CommRing k] : (pauliZ k).symm = pauliZ k := (rfl)

/-- Multiplying `pauliZ k` by itself gives the identity automorphism. -/
@[simp, grind =] theorem pauliZ_mul_pauliZ (k : Type*) [CommRing k] : pauliZ k * pauliZ k = 1 := by
  ext ⟨u, v⟩ <;> simp

/-- The square of `pauliZ k` is the identity automorphism. -/
@[simp, grind =] theorem pauliZ_sq (k : Type*) [CommRing k] : pauliZ k ^ 2 = 1 := by
  rw [sq, pauliZ_mul_pauliZ]

/-- Anticommutation of `pauliZ k` and `pauliX k`: `Z(X(p)) = -X(Z(p))` for all `p : k × k`. -/
theorem pauliZ_mul_pauliX_apply (k : Type*) [CommRing k] (p : k × k) :
    (pauliZ k * pauliX k) p = -((pauliX k * pauliZ k) p) := by rcases p with ⟨u, v⟩; ext <;> simp

/-- The **Pauli projective lift** `ρ_Pauli(a, b) = X^a Z^b` of `KleinFour` on `k × k`. -/
def kleinPauliRep (k : Type*) [CommRing k] (g : KleinFour) : (k × k) ≃ₗ[k] (k × k) :=
  (if g.toAdd.1 = 1 then pauliX k else 1) * (if g.toAdd.2 = 1 then pauliZ k else 1)

/-- Definitional unfolding of `TauCeti.kleinPauliRep`. -/
theorem kleinPauliRep_def (k : Type*) [CommRing k] (g : KleinFour) :
    kleinPauliRep k g =
      (if g.toAdd.1 = 1 then pauliX k else 1) * (if g.toAdd.2 = 1 then pauliZ k else 1) := (rfl)

/-- At the identity `1 : KleinFour`, `kleinPauliRep k` is the identity automorphism. -/
@[simp, grind =] theorem kleinPauliRep_one (k : Type*) [CommRing k] : kleinPauliRep k 1 = 1 := by
  simp [kleinPauliRep_def]

/-- At `(1, 0) : KleinFour`, `kleinPauliRep k` acts as `pauliX k`. -/
@[simp, grind =] theorem kleinPauliRep_ofAdd_one_zero (k : Type*) [CommRing k] :
    kleinPauliRep k (Multiplicative.ofAdd (1, 0)) = pauliX k := by simp [kleinPauliRep_def]

/-- At `(0, 1) : KleinFour`, `kleinPauliRep k` acts as `pauliZ k`. -/
@[simp, grind =] theorem kleinPauliRep_ofAdd_zero_one (k : Type*) [CommRing k] :
    kleinPauliRep k (Multiplicative.ofAdd (0, 1)) = pauliZ k := by simp [kleinPauliRep_def]

/-- At `(1, 1) : KleinFour`, `kleinPauliRep k` acts as `pauliX k * pauliZ k`. -/
@[simp, grind =] theorem kleinPauliRep_ofAdd_one_one (k : Type*) [CommRing k] :
    kleinPauliRep k (Multiplicative.ofAdd (1, 1)) = pauliX k * pauliZ k := by
  simp [kleinPauliRep_def]

private theorem inv_cond_mul {M : Type*} [Monoid M] {u : M} (hu : u * u = 1) (a₁ a₂ : ZMod 2) :
    (if a₁ = 1 then u else 1) * (if a₂ = 1 then u else 1) = if a₁ + a₂ = 1 then u else 1 := by
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h2 a₁ with rfl | rfl <;> rcases h2 a₂ with rfl | rfl <;> simp +decide [hu]

private theorem pauliZ_cond_mul_pauliX_cond_apply (k : Type*) [CommRing k] (b₁ a₂ : ZMod 2)
    (p : k × k) :
    ((if b₁ = 1 then pauliZ k else 1) * (if a₂ = 1 then pauliX k else 1)) p =
      (((if b₁ = 1 ∧ a₂ = 1 then (-1 : kˣ) else 1) : kˣ) : k) •
        ((if a₂ = 1 then pauliX k else 1) * (if b₁ = 1 then pauliZ k else 1)) p := by
  have hanti := pauliZ_mul_pauliX_apply k p
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h2 b₁ with rfl | rfl <;> rcases h2 a₂ with rfl | rfl <;>
    first | (simp +decide; done) | simpa +decide using hanti

/-- Over any commutative ring `k`, `kleinPauliRep k` is a projective representation of `KleinFour`
on `k × k` with factor set `kleinFourCocycle k`. -/
theorem isProjectiveRep_kleinPauliRep (k : Type*) [CommRing k] :
    IsProjectiveRep (kleinPauliRep k) (kleinFourCocycle k) where
  isFactorSet := inferInstance
  map_one := kleinPauliRep_one k
  mul_apply g₁ g₂ p := by
    let X₁ := if g₁.toAdd.1 = 1 then pauliX k else 1
    let Z₁ := if g₁.toAdd.2 = 1 then pauliZ k else 1
    let X₂ := if g₂.toAdd.1 = 1 then pauliX k else 1
    let Z₂ := if g₂.toAdd.2 = 1 then pauliZ k else 1
    calc (X₁ * Z₁) ((X₂ * Z₂) p) = X₁ ((Z₁ * X₂) (Z₂ p)) := rfl
      _ = X₁ ((kleinFourCocycle k g₁ g₂ : k) • (X₂ * Z₁) (Z₂ p)) := by
          dsimp only [Z₁, X₂]; rw [pauliZ_cond_mul_pauliX_cond_apply, ← kleinFourCocycle_def]
      _ = (kleinFourCocycle k g₁ g₂ : k) • ((X₁ * X₂) * (Z₁ * Z₂)) p := by rw [map_smul]; rfl
      _ = (kleinFourCocycle k g₁ g₂ : k) • kleinPauliRep k (g₁ * g₂) p := by
          dsimp only [X₁, X₂, Z₁, Z₂]
          rw [inv_cond_mul (pauliX_mul_pauliX k), inv_cond_mul (pauliZ_mul_pauliZ k),
            kleinPauliRep_def, toAdd_mul, Prod.fst_add, Prod.snd_add]

/-- Normalized scalar map `kleinRescale k : KleinFour → kˣ` sending `(1, 0)` to `-1` and the
remaining three elements of `KleinFour` to `1`. -/
def kleinRescale (k : Type*) [CommRing k] (g : KleinFour) : kˣ :=
  if g = Multiplicative.ofAdd (1, 0) then -1 else 1

/-- Definitional unfolding of `TauCeti.kleinRescale`. -/
theorem kleinRescale_def (k : Type*) [CommRing k] (g : KleinFour) :
    kleinRescale k g = if g = Multiplicative.ofAdd (1, 0) then -1 else 1 := (rfl)

/-- `kleinRescale k` evaluates to `1` at the identity `1 : KleinFour`. -/
@[simp, grind =] theorem kleinRescale_one (k : Type*) [CommRing k] : kleinRescale k 1 = 1 := by
  have hne : (1 : KleinFour) ≠ Multiplicative.ofAdd (1, 0) := by decide
  simp [kleinRescale_def, hne]

/-- `kleinRescale k` evaluates to `-1` at `(1, 0) : KleinFour`. -/
@[simp, grind =] theorem kleinRescale_ofAdd_one_zero (k : Type*) [CommRing k] :
    kleinRescale k (Multiplicative.ofAdd (1, 0)) = -1 := by simp [kleinRescale_def]

/-- `kleinRescale k` evaluates to `1` at `(0, 1) : KleinFour`. -/
@[simp, grind =] theorem kleinRescale_ofAdd_zero_one (k : Type*) [CommRing k] :
    kleinRescale k (Multiplicative.ofAdd (0, 1)) = 1 := by
  have hne : Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)) ≠ Multiplicative.ofAdd (1, 0) := by
    decide
  simp [kleinRescale_def, hne]

/-- `kleinRescale k` evaluates to `1` at `(1, 1) : KleinFour`. -/
@[simp, grind =] theorem kleinRescale_ofAdd_one_one (k : Type*) [CommRing k] :
    kleinRescale k (Multiplicative.ofAdd (1, 1)) = 1 := by
  have hne : Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2)) ≠ Multiplicative.ofAdd (1, 0) := by
    decide
  simp [kleinRescale_def, hne]

/-- Rescaling `kleinPauliRep k` by `kleinRescale k` yields a projectively equivalent lift over any
commutative ring `k`. -/
theorem areProjectivelyEquiv_kleinPauliRep_rescale (k : Type*) [CommRing k] :
    AreProjectivelyEquiv
      (fun g ↦ (kleinPauliRep k g).trans (LinearEquiv.smulOfUnit (kleinRescale k g)))
      (kleinPauliRep k) :=
  IsProjectiveRep.areProjectivelyEquiv_rescale (kleinRescale k) (kleinRescale_one k)

section KleinCohomologyTorsion
attribute [local instance] trivialMulDistribMulAction

/-- The Schur-multiplier cohomology class of `kleinPauliRep k` is `2`-torsion over any commutative
ring `k`. -/
theorem two_nsmul_cohomologyClass_kleinPauliRep (k : Type) [CommRing k] :
    2 • (isProjectiveRep_kleinPauliRep k).cohomologyClass = 0 :=
  (congrArg (2 • ·) (isProjectiveRep_kleinPauliRep k).cohomologyClass_def).trans <|
    (FactorSet.nsmul_cohomologyClass_eq_zero_iff (isProjectiveRep_kleinPauliRep k).factorSet 2).mpr
      ⟨fun _ ↦ 1, fun _ _ ↦ by simp⟩
end KleinCohomologyTorsion

end KleinPauliCommRing

section KleinPauliField

private theorem units_neg_one_ne_one_of_char_ne_two {k : Type*} [Field k]
    (hchar : ringChar k ≠ 2) : (-1 : kˣ) ≠ 1 := fun h ↦
  Ring.neg_one_ne_one_of_char_ne_two hchar (congrArg Units.val h)

/-- Over any field `k` with `ringChar k ≠ 2`, the Pauli projective representation `kleinPauliRep k`
on `k × k` is irreducible. -/
theorem isIrreducibleProjectiveRep_kleinPauliRep {k : Type*} [Field k] (hchar : ringChar k ≠ 2) :
    IsIrreducibleProjectiveRep (kleinPauliRep k) := by
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hchar
  refine isIrreducibleProjectiveRep_iff.mpr ⟨inferInstance, fun W hW ↦
    or_iff_not_imp_left.mpr fun hW_ne ↦ ?_⟩
  obtain ⟨⟨u, v⟩, huvW, huv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  have hinv := isProjectiveSubmodule_iff.mp hW
  have hZuv : (u, -v) ∈ W := by simpa using hinv (Multiplicative.ofAdd (0, 1)) (u, v) huvW
  have hu0 : (u, (0 : k)) ∈ W := by
    convert W.smul_mem (2 : k)⁻¹ (W.add_mem huvW hZuv) using 1
    ext <;> simp [← two_mul, inv_mul_cancel_left₀ h2]
  have hv0 : ((0 : k), v) ∈ W := by
    convert W.smul_mem (2 : k)⁻¹ (W.sub_mem huvW hZuv) using 1
    ext <;> simp [← two_mul, inv_mul_cancel_left₀ h2]
  have he12 : ((1 : k), (0 : k)) ∈ W ∧ ((0 : k), (1 : k)) ∈ W := by
    by_cases hu : u = 0
    · have hv : v ≠ 0 := fun hv ↦ huv0 (Prod.ext hu hv)
      have he2 : ((0 : k), (1 : k)) ∈ W := by simpa [inv_mul_cancel₀ hv] using W.smul_mem v⁻¹ hv0
      exact ⟨by simpa using hinv (Multiplicative.ofAdd (1, 0)) (0, 1) he2, he2⟩
    · have he1 : ((1 : k), (0 : k)) ∈ W := by simpa [inv_mul_cancel₀ hu] using W.smul_mem u⁻¹ hu0
      exact ⟨he1, by simpa using hinv (Multiplicative.ofAdd (1, 0)) (1, 0) he1⟩
  refine Submodule.eq_top_iff'.mpr fun ⟨x, y⟩ ↦ ?_
  have hlin : (x, y) = x • ((1 : k), (0 : k)) + y • ((0 : k), (1 : k)) := by ext <;> simp
  exact hlin ▸ W.add_mem (W.smul_mem x he12.1) (W.smul_mem y he12.2)

/-- Over any field `k` with `ringChar k ≠ 2`, the antisymmetric bicharacter of `kleinFourCocycle k`
is nondegenerate: `skewPairingRadical (kleinFourCocycle k) = ⊥`. -/
theorem skewPairingRadical_kleinFourCocycle {k : Type*} [Field k] (hchar : ringChar k ≠ 2) :
    skewPairingRadical (kleinFourCocycle k) = ⊥ := by
  have hneg1 : (-1 : kˣ) ≠ 1 := units_neg_one_ne_one_of_char_ne_two hchar
  ext g; rw [mem_skewPairingRadical, Subgroup.mem_bot]
  refine ⟨fun hg ↦ ?_, fun hg ↦ by subst hg; exact skewPairing_one_right⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h2 b with rfl | rfl
  · rcases h2 a with rfl | rfl
    · rfl
    · exact (hneg1 (by simpa [skewPairing_def] using hg (Multiplicative.ofAdd (0, 1)))).elim
  · exact (hneg1 (by simpa [skewPairing_def] using hg (Multiplicative.ofAdd (1, 0)))).elim

section KleinCohomologyNeZero
attribute [local instance] trivialMulDistribMulAction

/-- Over any field `k` with `ringChar k ≠ 2`, the Schur-multiplier class of `kleinPauliRep k` in
`schurMultiplier k KleinFour` is nonzero. -/
theorem cohomologyClass_kleinPauliRep_ne_zero {k : Type} [Field k] (hchar : ringChar k ≠ 2) :
    (isProjectiveRep_kleinPauliRep k).cohomologyClass ≠ 0 := fun h0 ↦ by
  have htriv := (isProjectiveRep_kleinPauliRep k).cohomologyClass_def.symm.trans
    (h0.trans FactorSet.cohomologyClass_trivial.symm)
  have hskew := congrFun (congrFun (FactorSet.skewPairing_eq_of_cohomologyClass_eq htriv)
    (Multiplicative.ofAdd (0, 1))) (Multiplicative.ofAdd (1, 0))
  exact units_neg_one_ne_one_of_char_ne_two hchar
    (by simpa [skewPairing_def, Function.curry_apply] using hskew)
end KleinCohomologyNeZero

/-- Over any field `k` with `ringChar k ≠ 2`, the twisted group algebra
`twistedMonoidAlgebra k KleinFour (kleinFourCocycle k)` is non-commutative. -/
theorem exists_mul_ne_mul_kleinFourCocycle {k : Type*} [Field k] (hchar : ringChar k ≠ 2) :
    ∃ a b : twistedMonoidAlgebra k KleinFour (kleinFourCocycle k), a * b ≠ b * a := by
  by_contra! hcomm
  have htop := TwistedMonoidAlgebra.mul_comm_iff_skewPairingRadical_eq_top.mp hcomm
  rw [skewPairingRadical_kleinFourCocycle hchar] at htop
  have hmem : Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) ∈ (⊥ : Subgroup KleinFour) :=
    htop ▸ Subgroup.mem_top _
  rw [Subgroup.mem_bot] at hmem; exact absurd hmem (by decide)

/-- Over any field `k` with `ringChar k ≠ 2`,
`twistedMonoidAlgebra k KleinFour (kleinFourCocycle k)` is a simple ring. -/
theorem isSimpleRing_kleinFourCocycle {k : Type*} [Field k] (hchar : ringChar k ≠ 2) :
    IsSimpleRing (twistedMonoidAlgebra k KleinFour (kleinFourCocycle k)) :=
  TwistedMonoidAlgebra.isSimpleRing_of_skewPairingRadical_eq_bot
    (skewPairingRadical_kleinFourCocycle hchar)

/-- Over any field `k` with `ringChar k ≠ 2`, the center of
`twistedMonoidAlgebra k KleinFour (kleinFourCocycle k)` is trivial (`⊥`). -/
theorem center_kleinFourCocycle_eq_bot {k : Type*} [Field k] (hchar : ringChar k ≠ 2) :
    Subalgebra.center k (twistedMonoidAlgebra k KleinFour (kleinFourCocycle k)) = ⊥ :=
  TwistedMonoidAlgebra.center_eq_bot_of_skewPairingRadical_eq_bot
    (skewPairingRadical_kleinFourCocycle hchar)

private def endProdProdLinearEquiv (k : Type*) [CommRing k] :
    Module.End k (k × k) ≃ₗ[k] (k × k) × (k × k) where
  toFun f := (f (1, 0), f (0, 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q :=
    { toFun p := (p.1 * q.1.1 + p.2 * q.2.1, p.1 * q.1.2 + p.2 * q.2.2)
      map_add' _ _ := by ext <;> simp <;> ring
      map_smul' _ _ := by ext <;> simp <;> ring }
  left_inv f := LinearMap.ext fun ⟨u, v⟩ ↦ by
    have huv : (u, v) = u • ((1 : k), (0 : k)) + v • ((0 : k), (1 : k)) := by ext <;> simp
    conv_rhs => rw [huv, map_add, map_smul, map_smul]
    ext <;> simp
  right_inv q := by rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩; ext <;> simp

/-- **Pauli Wedderburn isomorphism for `KleinFour`.** Over any field `k` with `ringChar k ≠ 2`, the
`k`-algebra homomorphism `(isProjectiveRep_kleinPauliRep k).toAlgHom` upgrades to an explicit
`k`-algebra isomorphism
`twistedMonoidAlgebra k KleinFour (kleinFourCocycle k) ≃ₐ[k] Module.End k (k × k)`. -/
noncomputable def kleinTwistedAlgEquivEnd {k : Type*} [Field k] (hchar : ringChar k ≠ 2) :
    twistedMonoidAlgebra k KleinFour (kleinFourCocycle k) ≃ₐ[k] Module.End k (k × k) := by
  let A := twistedMonoidAlgebra k KleinFour (kleinFourCocycle k)
  let E := Module.End k (k × k)
  have : IsSimpleRing A := isSimpleRing_kleinFourCocycle hchar
  have : Nontrivial E := ⟨1, 0, fun h ↦
    one_ne_zero (congrArg Prod.fst (DFunLike.congr_fun h (1, 0)))⟩
  let φ : A →ₐ[k] E := (isProjectiveRep_kleinPauliRep k).toAlgHom
  have hinjL : Function.Injective φ.toLinearMap := fun _ _ h ↦ φ.toRingHom.injective h
  have : Module.Finite k A := Module.Finite.of_basis (TwistedMonoidAlgebra.basis k KleinFour _)
  have : Module.Finite k E := Module.Finite.equiv (endProdProdLinearEquiv k).symm
  have hcard : Nat.card KleinFour = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have hdim : Module.finrank k A = Module.finrank k E := by
    rw [TwistedMonoidAlgebra.finrank_eq_natCard, hcard, (endProdProdLinearEquiv k).finrank_eq,
      Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  have hsurjL : Function.Surjective φ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinjL
  exact AlgEquiv.ofBijective φ ⟨fun _ _ h ↦ hinjL h, fun y ↦ hsurjL y⟩

/-- Evaluation of `kleinTwistedAlgEquivEnd` via `(isProjectiveRep_kleinPauliRep k).toAlgHom`. -/
@[simp, grind =] theorem kleinTwistedAlgEquivEnd_apply {k : Type*} [Field k]
    (hchar : ringChar k ≠ 2) (a : twistedMonoidAlgebra k KleinFour (kleinFourCocycle k)) :
    kleinTwistedAlgEquivEnd hchar a = (isProjectiveRep_kleinPauliRep k).toAlgHom a := (rfl)

/-- Underlying `AlgHom` of `kleinTwistedAlgEquivEnd`. -/
theorem kleinTwistedAlgEquivEnd_toAlgHom {k : Type*} [Field k] (hchar : ringChar k ≠ 2) :
    (kleinTwistedAlgEquivEnd hchar :
        twistedMonoidAlgebra k KleinFour (kleinFourCocycle k) →ₐ[k] Module.End k (k × k)) =
      (isProjectiveRep_kleinPauliRep k).toAlgHom :=
  AlgHom.ext (kleinTwistedAlgEquivEnd_apply hchar)

/-- Evaluation of `kleinTwistedAlgEquivEnd` on a basis element `TwistedMonoidAlgebra.of g`. -/
@[grind =] theorem kleinTwistedAlgEquivEnd_of {k : Type*} [Field k]
    (hchar : ringChar k ≠ 2) (g : KleinFour) :
    kleinTwistedAlgEquivEnd hchar (TwistedMonoidAlgebra.of g) =
      (kleinPauliRep k g : Module.End k (k × k)) := by
  rw [kleinTwistedAlgEquivEnd_apply, (isProjectiveRep_kleinPauliRep k).toAlgHom_of]

/-- **Separation of projective equivalence from linear equivalence.** Over any field `k` with
`ringChar k ≠ 2`, rescaling `kleinPauliRep k` by `kleinRescale k` produces a projectively
equivalent projective representation that is NOT linearly equivalent to `kleinPauliRep k`. -/
theorem not_isLinearlyProjectiveEquiv_kleinPauliRep_rescale {k : Type*} [Field k]
    (hchar : ringChar k ≠ 2) :
    ¬ IsLinearlyProjectiveEquiv
      (fun g ↦ (kleinPauliRep k g).trans (LinearEquiv.smulOfUnit (kleinRescale k g)))
      (kleinPauliRep k) := by
  have : FaithfulSMul kˣ (k × k) :=
    ⟨fun {u₁ u₂} h ↦ Units.ext <| by simpa [Units.smul_def] using congrArg Prod.fst (h (1, 0))⟩
  intro hlin
  have hfac := hlin.factorSet_eq
    ((isProjectiveRep_kleinPauliRep k).rescale (kleinRescale k) (kleinRescale_one k))
    (isProjectiveRep_kleinPauliRep k)
  have heval := congrFun (congrFun hfac (Multiplicative.ofAdd (1, 0)))
    (Multiplicative.ofAdd (0, 1))
  have hprod : Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) * Multiplicative.ofAdd (0, 1) =
      Multiplicative.ofAdd (1, 1) := rfl
  exact units_neg_one_ne_one_of_char_ne_two hchar (by simpa [hprod] using heval)

/-- Concrete `[Nontrivial]` rational witness (`k = ℚ`, `ringChar ℚ = 0 ≠ 2`) simultaneously
demonstrating non-vacuity and non-tautology of irreducibility, central simplicity, and the strict
gap between projective equivalence and linear equivalence on `ℚ × ℚ`. -/
theorem exists_nontrivial_kleinPauli_separation_rat :
    Nontrivial (ℚ × ℚ) ∧
      IsIrreducibleProjectiveRep (kleinPauliRep ℚ) ∧
      (∃ ρ₀ : KleinFour → ((ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)),
        IsProjectiveRep ρ₀ (1 : KleinFour → KleinFour → ℚˣ) ∧ ¬ IsIrreducibleProjectiveRep ρ₀) ∧
      IsSimpleRing (twistedMonoidAlgebra ℚ KleinFour (kleinFourCocycle ℚ)) ∧
      ¬ IsSimpleRing (twistedMonoidAlgebra ℚ KleinFour (1 : KleinFour → KleinFour → ℚˣ)) ∧
      AreProjectivelyEquiv
        (fun g ↦ (kleinPauliRep ℚ g).trans (LinearEquiv.smulOfUnit (kleinRescale ℚ g)))
        (kleinPauliRep ℚ) ∧
      ¬ IsLinearlyProjectiveEquiv
        (fun g ↦ (kleinPauliRep ℚ g).trans (LinearEquiv.smulOfUnit (kleinRescale ℚ g)))
        (kleinPauliRep ℚ) := by
  have hchar : ringChar ℚ ≠ 2 := by simp
  refine ⟨inferInstance, isIrreducibleProjectiveRep_kleinPauliRep hchar,
    ⟨fun _ ↦ LinearEquiv.refl ℚ (ℚ × ℚ), IsProjectiveRep.of_monoidHom 1, ?_⟩,
    isSimpleRing_kleinFourCocycle hchar, ?_,
    areProjectivelyEquiv_kleinPauliRep_rescale ℚ,
    not_isLinearlyProjectiveEquiv_kleinPauliRep_rescale hchar⟩
  · rw [isIrreducibleProjectiveRep_iff]
    rintro ⟨_, hsub⟩
    let W : Submodule ℚ (ℚ × ℚ) := LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)
    rcases hsub W (isProjectiveSubmodule_iff.mpr fun _ _ hw ↦ hw) with hbot | htop
    · have hmem : ((1 : ℚ), (0 : ℚ)) ∈ W := by simp [W]
      rw [hbot, Submodule.mem_bot] at hmem; exact one_ne_zero (congrArg Prod.fst hmem)
    · have hmem : ((0 : ℚ), (1 : ℚ)) ∈ W := htop ▸ Submodule.mem_top; simp [W] at hmem
  · intro hsimple
    let α₁ : KleinFour → KleinFour → ℚˣ := 1
    let aug : twistedMonoidAlgebra ℚ KleinFour α₁ →ₐ[ℚ] ℚ :=
      TwistedMonoidAlgebra.lift (fun _ ↦ (1 : ℚ)) rfl (fun _ _ ↦ by simp [α₁])
    have hinj : Function.Injective aug := fun _ _ h ↦ aug.toRingHom.injective h
    have hg : (1 : KleinFour) ≠ Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) := by decide
    have heq : TwistedMonoidAlgebra.of (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) =
        (TwistedMonoidAlgebra.of (1 : KleinFour) : twistedMonoidAlgebra ℚ KleinFour α₁) :=
      hinj (by rw [TwistedMonoidAlgebra.lift_of, TwistedMonoidAlgebra.lift_of])
    have hcoord := congrArg
      (fun z ↦ (TwistedMonoidAlgebra.basis ℚ KleinFour α₁).repr z (1 : KleinFour)) heq
    rw [TwistedMonoidAlgebra.basis_repr_of_self, ← TwistedMonoidAlgebra.basis_apply,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne' hg.symm] at hcoord
    exact one_ne_zero hcoord.symm

end KleinPauliField

end TauCeti
