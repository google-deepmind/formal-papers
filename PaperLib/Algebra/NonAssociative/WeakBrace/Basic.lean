module

public import PaperLib.Algebra.SkewBrace.Basic
public import PaperLib.Algebra.YangBaxter.SetTheoretic
public import PaperLib.GroupTheory.Semigroup.CliffordNormal

/-!
# Weak Left Braces, Additive Clifford Structure, and Completely Regular Yang--Baxter Solutions

Theory of **weak left braces** $(S, +, \cdot)$, coupling an additive inverse semigroup $(S, +)$ and
a multiplicative inverse semigroup $(S, \cdot)$ via $a \cdot (b + c) = a \cdot b - a + a \cdot c$
and $a \cdot a^* = -a + a$: idempotent coincidence ($E_+(S) = E_\cdot(S)$, $e_1 + e_2 = e_1 e_2$),
the additive Clifford theorem (`WeakLeftBrace.isAddCliffordSemigroup`), the $\lambda$-action and
$\rho$-anti-action, morphisms and canonical constructions, completely regular set-theoretic
Yang--Baxter solutions (`WeakLeftBrace.isYBESolution_toBraidSolution`,
`WeakLeftBrace.memSubgroup_toBraidSolution`), and the non-dual five-element Brandt weak left brace
`BrandtFiveWeakBrace`.

## Main declarations

- `PaperLib.WeakLeftBrace`, `PaperLib.WeakLeftBrace.idempotents_add_eq_mul`,
  `PaperLib.WeakLeftBrace.add_eq_mul_of_mem_idempotents`,
  `PaperLib.WeakLeftBrace.isAddCliffordSemigroup`.
- `PaperLib.WeakLeftBrace.lambdaFun`, `PaperLib.WeakLeftBrace.lambdaAddHom`,
  `PaperLib.WeakLeftBrace.lambdaEndHom`, `PaperLib.WeakLeftBraceHom`,
  `PaperLib.WeakLeftBraceEquiv`, `PaperLib.SkewLeftBrace.AsWeakBrace`,
  `PaperLib.TrivialWeakLeftBrace`, `PaperLib.AlmostTrivialWeakLeftBrace`,
  `PaperLib.AddTrivialWeakLeftBrace`, `PaperLib.AddAlmostTrivialWeakLeftBrace`,
  `PaperLib.OppositeWeakLeftBrace`.
- `PaperLib.Semigroup.memSubgroup_iff_exists_comm_inverse`, `PaperLib.WeakLeftBrace.rhoFun`,
  `PaperLib.WeakLeftBrace.rhoAntiHom`, `PaperLib.WeakLeftBrace.toBraidSolution`,
  `PaperLib.WeakLeftBrace.isYBESolution_toBraidSolution`, `PaperLib.WeakLeftBraceEquiv.solEquiv`,
  `PaperLib.WeakLeftBrace.toBraidSolutionOp`, `PaperLib.WeakLeftBrace.memSubgroup_toBraidSolution`,
  `PaperLib.BrandtFiveWeakBrace`.

## References

* Francesco Catino, Marzia Mazzotta, Paola Stefanelli, *Rota-Baxter operators on Clifford
  semigroups and the Yang-Baxter equation*, arXiv:2204.05004 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib

/-! ### 1. Core Class and the Additive Clifford Theorem -/

/-- A **weak left brace** equips $S$ with additive and multiplicative inverse semigroup structures
satisfying $a \cdot (b + c) = a \cdot b - a + a \cdot c$ and $a \cdot a^* = -a + a$. -/
class WeakLeftBrace (S : Type*) extends AddInverseSemigroup S, InverseSemigroup S where
  /-- Weak left distributivity law $a \cdot (b + c) = a \cdot b - a + a \cdot c$. -/
  mul_add : ∀ a b c : S, a * (b + c) = a * b - a + a * c
  /-- Compatibility of multiplicative and additive idempotents: $a \cdot a^* = -a + a$. -/
  mul_star_self : ∀ a : S, a * star a = -a + a

namespace AddInverseSemigroup
section IdempotentHelpers
open _root_.AddInverseSemigroup
variable {S : Type*} [AddInverseSemigroup S]
/-- Every additive idempotent in an additive inverse semigroup satisfies $-e = e$. -/
theorem neg_eq_self_of_mem_idempotents {e : S} (he : e ∈ idempotents S) : -e = e :=
  congrArg Multiplicative.toAdd <| InverseSemigroup.star_eq_self_of_mem_idempotents
    (S := Multiplicative S)
    (InverseSemigroup.mem_idempotents_iff.mpr (Multiplicative.ext (mem_idempotents_iff.mp he)))
/-- In an additive inverse semigroup, $-a + a$ is an additive idempotent. -/
theorem neg_add_self_mem_idempotents (a : S) : -a + a ∈ idempotents S := by
  rw [mem_idempotents_iff, ← add_assoc, neg_add_add_self]
/-- The sum of two additive idempotents in an additive inverse semigroup is idempotent. -/
theorem add_mem_idempotents {e₁ e₂ : S} (he₁ : e₁ ∈ idempotents S) (he₂ : e₂ ∈ idempotents S) :
    e₁ + e₂ ∈ idempotents S :=
  mem_idempotents_iff.mpr <| congrArg Multiplicative.toAdd <|
    InverseSemigroup.mem_idempotents_iff.mp <| InverseSemigroup.mul_mem_idempotents
      (S := Multiplicative S)
      (InverseSemigroup.mem_idempotents_iff.mpr (Multiplicative.ext (mem_idempotents_iff.mp he₁)))
      (InverseSemigroup.mem_idempotents_iff.mpr (Multiplicative.ext (mem_idempotents_iff.mp he₂)))
end IdempotentHelpers
end AddInverseSemigroup

namespace WeakLeftBrace
section IdempotentsAndClifford
variable {S : Type*} [WeakLeftBrace S]
/-- Pointwise coincidence of additive and multiplicative idempotents in a weak left brace. -/
theorem mem_add_idempotents_iff_mem_mul_idempotents {e : S} :
    e ∈ AddInverseSemigroup.idempotents S ↔ e ∈ InverseSemigroup.idempotents S := by
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · have hmul : e * star e = e := by
      rw [mul_star_self, AddInverseSemigroup.neg_eq_self_of_mem_idempotents he,
        AddInverseSemigroup.mem_idempotents_iff.mp he]
    exact hmul ▸ InverseSemigroup.mul_star_self_mem_idempotents e
  · have hadd : -e + e = e := by
      rw [← mul_star_self, InverseSemigroup.star_eq_self_of_mem_idempotents he,
        InverseSemigroup.mem_idempotents_iff.mp he]
    exact hadd ▸ AddInverseSemigroup.neg_add_self_mem_idempotents e
/-- Equality of idempotent sets $E_+(S) = E_\cdot(S)$ in any weak left brace $S$. -/
theorem idempotents_add_eq_mul :
    AddInverseSemigroup.idempotents S = InverseSemigroup.idempotents S :=
  Set.ext fun _ ↦ mem_add_idempotents_iff_mem_mul_idempotents
private lemma mul_self_add_of_mem_idempotents {u v : S} (hu : u ∈ InverseSemigroup.idempotents S) :
    u * (u + v) = u + u * v := by
  have hu_add := mem_add_idempotents_iff_mem_mul_idempotents.mpr hu
  rw [mul_add, InverseSemigroup.mem_idempotents_iff.mp hu, AddInverseSemigroup.sub_eq_add_neg,
    AddInverseSemigroup.neg_eq_self_of_mem_idempotents hu_add,
    AddInverseSemigroup.mem_idempotents_iff.mp hu_add]
private lemma add_mul_eq_mul_of_mem_idempotents {e₁ e₂ : S}
    (he₁ : e₁ ∈ InverseSemigroup.idempotents S) (he₂ : e₂ ∈ InverseSemigroup.idempotents S) :
    e₁ + e₁ * e₂ = e₁ * e₂ := by
  have he₁_a := mem_add_idempotents_iff_mem_mul_idempotents.mpr he₁
  have he₂_a := mem_add_idempotents_iff_mem_mul_idempotents.mpr he₂
  have hp_a := mem_add_idempotents_iff_mem_mul_idempotents.mpr
    (InverseSemigroup.mul_mem_idempotents he₁ he₂)
  have hpe₁ : (e₁ * e₂) * e₁ = e₁ * e₂ := by
    rw [InverseSemigroup.comm_of_idempotent (InverseSemigroup.mem_idempotents_iff.mp he₁)
      (InverseSemigroup.mem_idempotents_iff.mp he₂), mul_assoc,
      InverseSemigroup.mem_idempotents_iff.mp he₁]
  have hps : (e₁ * e₂) * (e₁ + e₂) = e₁ * e₂ := by
    rw [mul_add, hpe₁, mul_assoc, InverseSemigroup.mem_idempotents_iff.mp he₂,
      AddInverseSemigroup.sub_eq_add_neg, AddInverseSemigroup.add_neg_add_self]
  calc e₁ + e₁ * e₂
    _ = e₁ + ((e₁ * e₂) + (e₁ * e₂)) := by rw [AddInverseSemigroup.mem_idempotents_iff.mp hp_a]
    _ = (e₁ * e₂) + e₁ + (e₁ * e₂) := by
      rw [← add_assoc, AddInverseSemigroup.add_comm_of_idempotent
        (AddInverseSemigroup.mem_idempotents_iff.mp he₁_a)
        (AddInverseSemigroup.mem_idempotents_iff.mp hp_a)]
    _ = e₁ * e₂ - e₁ + e₁ * (e₁ * e₂) := by
      rw [AddInverseSemigroup.sub_eq_add_neg,
        AddInverseSemigroup.neg_eq_self_of_mem_idempotents he₁_a, ← mul_assoc,
        InverseSemigroup.mem_idempotents_iff.mp he₁]
    _ = e₁ * (e₂ + e₁ * e₂) := (mul_add e₁ e₂ (e₁ * e₂)).symm
    _ = (e₁ * e₂) * (e₁ + e₂) := by
      rw [InverseSemigroup.comm_of_idempotent (InverseSemigroup.mem_idempotents_iff.mp he₁)
        (InverseSemigroup.mem_idempotents_iff.mp he₂), ← mul_self_add_of_mem_idempotents he₂,
        ← mul_assoc, AddInverseSemigroup.add_comm_of_idempotent
          (AddInverseSemigroup.mem_idempotents_iff.mp he₂_a)
          (AddInverseSemigroup.mem_idempotents_iff.mp he₁_a),
        InverseSemigroup.comm_of_idempotent (InverseSemigroup.mem_idempotents_iff.mp he₁)
          (InverseSemigroup.mem_idempotents_iff.mp he₂)]
    _ = e₁ * e₂ := hps
/-- On idempotents of a weak left brace, addition and multiplication coincide. -/
theorem add_eq_mul_of_mem_idempotents {e₁ e₂ : S}
    (he₁ : e₁ ∈ InverseSemigroup.idempotents S) (he₂ : e₂ ∈ InverseSemigroup.idempotents S) :
    e₁ + e₂ = e₁ * e₂ := by
  have he₁_a := mem_add_idempotents_iff_mem_mul_idempotents.mpr he₁
  have he₂_a := mem_add_idempotents_iff_mem_mul_idempotents.mpr he₂
  have hs_a := AddInverseSemigroup.add_mem_idempotents he₁_a he₂_a
  have hs := mem_add_idempotents_iff_mem_mul_idempotents.mp hs_a
  have hp_a := mem_add_idempotents_iff_mem_mul_idempotents.mpr
    (InverseSemigroup.mul_mem_idempotents he₁ he₂)
  have hse₁ : (e₁ + e₂) * e₁ = e₁ * e₂ := by
    rw [InverseSemigroup.comm_of_idempotent (InverseSemigroup.mem_idempotents_iff.mp hs)
      (InverseSemigroup.mem_idempotents_iff.mp he₁), mul_self_add_of_mem_idempotents he₁,
      add_mul_eq_mul_of_mem_idempotents he₁ he₂]
  have hse₂ : (e₁ + e₂) * e₂ = e₁ * e₂ := by
    rw [InverseSemigroup.comm_of_idempotent (InverseSemigroup.mem_idempotents_iff.mp hs)
      (InverseSemigroup.mem_idempotents_iff.mp he₂), AddInverseSemigroup.add_comm_of_idempotent
        (AddInverseSemigroup.mem_idempotents_iff.mp he₁_a)
        (AddInverseSemigroup.mem_idempotents_iff.mp he₂_a),
      mul_self_add_of_mem_idempotents he₂, add_mul_eq_mul_of_mem_idempotents he₂ he₁,
      InverseSemigroup.comm_of_idempotent (InverseSemigroup.mem_idempotents_iff.mp he₂)
        (InverseSemigroup.mem_idempotents_iff.mp he₁)]
  calc e₁ + e₂
    _ = (e₁ + e₂) * e₁ - (e₁ + e₂) + (e₁ + e₂) * e₂ := by
      conv_lhs => rw [← InverseSemigroup.mem_idempotents_iff.mp hs]
      exact mul_add (e₁ + e₂) e₁ e₂
    _ = (e₁ * e₂) + (e₁ + e₂) + (e₁ * e₂) := by
      rw [hse₁, hse₂, AddInverseSemigroup.sub_eq_add_neg,
        AddInverseSemigroup.neg_eq_self_of_mem_idempotents hs_a]
    _ = e₁ + (e₂ + e₁ * e₂) := by
      rw [AddInverseSemigroup.add_comm_of_idempotent
        (AddInverseSemigroup.mem_idempotents_iff.mp hp_a)
        (AddInverseSemigroup.mem_idempotents_iff.mp hs_a), add_assoc (e₁ + e₂),
        AddInverseSemigroup.mem_idempotents_iff.mp hp_a, add_assoc]
    _ = e₁ + e₁ * e₂ := by
      rw [InverseSemigroup.comm_of_idempotent (InverseSemigroup.mem_idempotents_iff.mp he₁)
        (InverseSemigroup.mem_idempotents_iff.mp he₂),
        add_mul_eq_mul_of_mem_idempotents he₂ he₁,
        InverseSemigroup.comm_of_idempotent (InverseSemigroup.mem_idempotents_iff.mp he₂)
          (InverseSemigroup.mem_idempotents_iff.mp he₁)]
    _ = e₁ * e₂ := add_mul_eq_mul_of_mem_idempotents he₁ he₂
private lemma neg_add_self_add_self (a : S) : (-a + a) + a = a := by
  have hx : -a + a ∈ InverseSemigroup.idempotents S := by
    rw [← mul_star_self]; exact InverseSemigroup.mul_star_self_mem_idempotents a
  have hx_a := AddInverseSemigroup.neg_add_self_mem_idempotents a
  have hy_a := AddInverseSemigroup.idem_mem_idempotents a
  have hy := mem_add_idempotents_iff_mem_mul_idempotents.mp hy_a
  have hxa : (-a + a) * a = a := by rw [← mul_star_self, InverseSemigroup.mul_star_mul_self]
  have hya : AddInverseSemigroup.idem a + a = a := AddInverseSemigroup.idem_add_self a
  calc (-a + a) + a
    _ = (-a + a) + (AddInverseSemigroup.idem a + a) := congrArg ((-a + a) + ·) hya.symm
    _ = ((-a + a) + (-a + a)) + AddInverseSemigroup.idem a + a := by
      rw [AddInverseSemigroup.mem_idempotents_iff.mp hx_a,
        add_assoc (-a + a) (AddInverseSemigroup.idem a) a]
    _ = ((-a + a) + AddInverseSemigroup.idem a - (-a + a)) + (-a + a) * a := by
      rw [AddInverseSemigroup.sub_eq_add_neg,
        AddInverseSemigroup.neg_eq_self_of_mem_idempotents hx_a,
        add_assoc (-a + a) (AddInverseSemigroup.idem a) (-a + a),
        AddInverseSemigroup.add_comm_of_idempotent
          (AddInverseSemigroup.mem_idempotents_iff.mp hy_a)
          (AddInverseSemigroup.mem_idempotents_iff.mp hx_a),
        ← add_assoc (-a + a) (-a + a) (AddInverseSemigroup.idem a), hxa]
    _ = (-a + a) * (AddInverseSemigroup.idem a + a) := by
      rw [add_eq_mul_of_mem_idempotents hx hy, ← mul_add]
    _ = a := by rw [hya, hxa]
variable (S) in
/-- **Additive Clifford theorem**: $(S, +)$ is an additive Clifford semigroup for every weak left
brace $S$. -/
theorem isAddCliffordSemigroup : AddInverseSemigroup.IsAddCliffordSemigroup S := by
  have hcomm : ∀ a : S, a + -a = -a + a := fun a ↦ by
    have h1 : a + -a = (-a + a) + (a + -a) := by
      calc a + -a = ((-a + a) + a) + -a := by rw [neg_add_self_add_self]
        _ = (-a + a) + (a + -a) := add_assoc _ _ _
    have h2 : -a + a = (a + -a) + (-a + a) := by
      simpa only [AddInverseSemigroup.neg_neg] using
        (calc -a + -(-a) = ((-(-a) + -a) + -a) + -(-a) := by rw [neg_add_self_add_self (-a)]
          _ = (-(-a) + -a) + (-a + -(-a)) := add_assoc _ _ _)
    have he₁ := AddInverseSemigroup.neg_add_self_mem_idempotents a
    have he₂ : a + -a ∈ AddInverseSemigroup.idempotents S :=
      AddInverseSemigroup.idem_eq_add_neg a ▸ AddInverseSemigroup.idem_mem_idempotents a
    rw [h1, AddInverseSemigroup.add_comm_of_idempotent
      (AddInverseSemigroup.mem_idempotents_iff.mp he₁)
      (AddInverseSemigroup.mem_idempotents_iff.mp he₂), ← h2]
  rw [AddInverseSemigroup.isAddCliffordSemigroup_iff_multiplicative]
  exact ((Semigroup.isCliffordSemigroup_tfae (Multiplicative S)).out 1 2 :
    Semigroup.IsCliffordSemigroup (Multiplicative S) ↔
      ∀ q : Multiplicative S, q * star q = star q * q).mpr fun q ↦
    Multiplicative.ext (hcomm q.toAdd)
/-- In a weak left brace, `AddInverseSemigroup.idem a = -a + a`. -/
theorem idem_eq_neg_add (a : S) : AddInverseSemigroup.idem a = -a + a :=
  (isAddCliffordSemigroup S).idem_eq_neg_add a
/-- Coincidence of additive and multiplicative associated idempotents. -/
theorem idem_eq_mul_star_self (a : S) : AddInverseSemigroup.idem a = InverseSemigroup.idem a := by
  rw [idem_eq_neg_add, InverseSemigroup.idem_def, mul_star_self]
/-- Left multiplication by `AddInverseSemigroup.idem a` fixes $a$. -/
@[simp, grind =] theorem idem_mul_self (a : S) : AddInverseSemigroup.idem a * a = a := by
  rw [idem_eq_mul_star_self, InverseSemigroup.idem_mul_self]
/-- Right addition of `AddInverseSemigroup.idem a` fixes $a$. -/
@[simp, grind =] theorem add_idem_self (a : S) : a + AddInverseSemigroup.idem a = a :=
  (isAddCliffordSemigroup S).add_idem_self a
/-- Additivity of `AddInverseSemigroup.idem` in a weak left brace. -/
theorem idem_add (a b : S) :
    AddInverseSemigroup.idem (a + b) =
      AddInverseSemigroup.idem a + AddInverseSemigroup.idem b := by
  have hC := AddInverseSemigroup.isAddCliffordSemigroup_iff_multiplicative.mp
    (isAddCliffordSemigroup S)
  simpa only [AddInverseSemigroup.toAdd_idem, toAdd_mul, toAdd_ofAdd] using
    congrArg Multiplicative.toAdd (hC.idem_mul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b))
/-- Negation invariance of `AddInverseSemigroup.idem`. -/
@[simp, grind =] theorem idem_neg (a : S) :
    AddInverseSemigroup.idem (-a) = AddInverseSemigroup.idem a := by
  rw [AddInverseSemigroup.idem_eq_add_neg, AddInverseSemigroup.neg_neg, ← idem_eq_neg_add]
end IdempotentsAndClifford

/-! ### 2. Left Action $\lambda$ and Basic Weak Brace Calculus -/

section LambdaCalculus
variable {S : Type*} [WeakLeftBrace S]
/-- Left translation map $\lambda_a(b) = -a + a \cdot b$ of a weak left brace $S$. -/
def lambdaFun (a b : S) : S := -a + a * b
/-- Definitional equality for `WeakLeftBrace.lambdaFun`. -/
theorem lambdaFun_def (a : S) : lambdaFun a = fun b ↦ -a + a * b := by rfl
@[grind =] theorem lambdaFun_apply (a b : S) : lambdaFun a b = -a + a * b := by rfl
private lemma idem_add_idem_mul (a b : S) :
    AddInverseSemigroup.idem a + AddInverseSemigroup.idem (a * b) =
      AddInverseSemigroup.idem (a * b) := by
  rw [idem_eq_mul_star_self a, idem_eq_mul_star_self (a * b),
    add_eq_mul_of_mem_idempotents (InverseSemigroup.idem_mem_idempotents a)
      (InverseSemigroup.idem_mem_idempotents (a * b)),
    InverseSemigroup.idem_def, InverseSemigroup.idem_def, ← mul_assoc, ← mul_assoc,
    InverseSemigroup.mul_star_mul_self]
private lemma idem_add_mul_self_left (a b : S) :
    AddInverseSemigroup.idem a + a * b = a * b := by
  calc AddInverseSemigroup.idem a + a * b
    _ = (AddInverseSemigroup.idem a + AddInverseSemigroup.idem (a * b)) + a * b := by
      conv_lhs => rw [← AddInverseSemigroup.idem_add_self (a * b), ← add_assoc]
    _ = a * b := by rw [idem_add_idem_mul, AddInverseSemigroup.idem_add_self]
/-- Fundamental additive-multiplicative relation $a \cdot b = a + \lambda_a(b)$. -/
theorem mul_eq_add_lambdaFun (a b : S) : a * b = a + lambdaFun a b := by
  rw [lambdaFun_apply, ← add_assoc, ← AddInverseSemigroup.idem_eq_add_neg, idem_add_mul_self_left]
/-- Multiplicative formula $\lambda_a(b) = a \cdot (a^* + b)$ for `WeakLeftBrace.lambdaFun`. -/
theorem lambdaFun_eq_mul_star_add (a b : S) : lambdaFun a b = a * (star a + b) := by
  rw [mul_add, mul_star_self, AddInverseSemigroup.sub_eq_add_neg,
    AddInverseSemigroup.neg_add_add_self, lambdaFun_apply]
/-- Additivity $\lambda_a(b + c) = \lambda_a(b) + \lambda_a(c)$ of `WeakLeftBrace.lambdaFun`. -/
@[grind =] theorem lambdaFun_add (a b c : S) :
    lambdaFun a (b + c) = lambdaFun a b + lambdaFun a c := by
  simp only [lambdaFun_apply, mul_add, AddInverseSemigroup.sub_eq_add_neg, add_assoc]
/-- `WeakLeftBrace.lambdaFun a` bundled as an `AddHom S S`. -/
def lambdaAddHom (a : S) : AddHom S S := ⟨lambdaFun a, lambdaFun_add a⟩
/-- Definitional equality for `WeakLeftBrace.lambdaAddHom`. -/
theorem lambdaAddHom_def (a : S) : lambdaAddHom a = ⟨lambdaFun a, lambdaFun_add a⟩ := by rfl
@[simp, grind =] theorem lambdaAddHom_apply (a b : S) : lambdaAddHom a b = lambdaFun a b := by rfl
/-- `WeakLeftBrace.lambdaFun a` commutes with negation: $\lambda_a(-b) = -\lambda_a(b)$. -/
@[grind =] theorem lambdaFun_neg (a b : S) : lambdaFun a (-b) = -lambdaFun a b :=
  AddInverseSemigroup.map_neg (lambdaAddHom a) b
/-- `WeakLeftBrace.lambdaFun a` preserves subtraction. -/
@[grind =] theorem lambdaFun_sub (a b c : S) :
    lambdaFun a (b - c) = lambdaFun a b - lambdaFun a c := by
  rw [AddInverseSemigroup.sub_eq_add_neg, lambdaFun_add, lambdaFun_neg,
    ← AddInverseSemigroup.sub_eq_add_neg]
/-- `WeakLeftBrace.lambdaFun a` commutes with `AddInverseSemigroup.idem`. -/
@[grind =] theorem lambdaFun_idem (a b : S) :
    lambdaFun a (AddInverseSemigroup.idem b) = AddInverseSemigroup.idem (lambdaFun a b) := by
  rw [AddInverseSemigroup.idem_def, lambdaFun_sub, ← AddInverseSemigroup.idem_def]
/-- Associated idempotent identity $(\lambda_a(b))^\circ = (a \cdot b)^\circ$. -/
@[simp, grind =] theorem idem_lambdaFun_eq_idem_mul (a b : S) :
    AddInverseSemigroup.idem (lambdaFun a b) = AddInverseSemigroup.idem (a * b) := by
  rw [lambdaFun_apply, idem_add, idem_neg, idem_add_idem_mul]
/-- Right negation law $a \cdot (-b) = a - a \cdot b + a$. -/
theorem mul_neg (a b : S) : a * (-b) = a - a * b + a := by
  rw [mul_eq_add_lambdaFun, lambdaFun_neg, lambdaFun_apply, AddInverseSemigroup.neg_add_rev,
    AddInverseSemigroup.neg_neg, ← add_assoc, ← AddInverseSemigroup.sub_eq_add_neg]
/-- Right subtraction law $a \cdot (b - c) = a \cdot b - a \cdot c + a$. -/
theorem mul_sub (a b c : S) : a * (b - c) = a * b - a * c + a := by
  rw [mul_eq_add_lambdaFun, lambdaFun_sub, AddInverseSemigroup.sub_eq_add_neg, ← add_assoc,
    ← mul_eq_add_lambdaFun, lambdaFun_apply, AddInverseSemigroup.neg_add_rev,
    AddInverseSemigroup.neg_neg, ← add_assoc, ← AddInverseSemigroup.sub_eq_add_neg]
/-- Action of $\lambda_a$ on $a^*$: $\lambda_a(a^*) = -a$. -/
@[simp, grind =] theorem lambdaFun_star_self (a : S) : lambdaFun a (star a) = -a := by
  rw [lambdaFun_apply, mul_star_self, ← idem_eq_neg_add, ← idem_neg, add_idem_self]
/-- Semigroup action law $\lambda_{a \cdot b}(c) = \lambda_a(\lambda_b(c))$. -/
@[grind =] theorem lambdaFun_mul (a b c : S) :
    lambdaFun (a * b) c = lambdaFun a (lambdaFun b c) := by
  let w := lambdaFun a (lambdaFun b c); let z := star a + lambdaFun b c
  have habc : (a * b) * c = a * b + w := by
    calc (a * b) * c = a * (b + lambdaFun b c) := by rw [mul_assoc, ← mul_eq_add_lambdaFun b c]
      _ = a * b + w := by rw [mul_add, AddInverseSemigroup.sub_eq_add_neg, add_assoc]; rfl
  have hz_idem : AddInverseSemigroup.idem z = (star a * a) * ((b * c) * star (b * c)) := by
    rw [idem_add, idem_lambdaFun_eq_idem_mul, idem_eq_mul_star_self, idem_eq_mul_star_self,
      add_eq_mul_of_mem_idempotents (InverseSemigroup.idem_mem_idempotents _)
        (InverseSemigroup.idem_mem_idempotents _),
      InverseSemigroup.idem_def, InverseSemigroup.idem_def, star_star]
  have hw_fac : w = (a * b) * (c * star (b * c) * z) := by
    calc w = a * z := lambdaFun_eq_mul_star_add a (lambdaFun b c)
      _ = a * (AddInverseSemigroup.idem z * z) := by rw [idem_mul_self]
      _ = (a * star a * a) * ((b * c) * star (b * c)) * z := by
          rw [hz_idem]; simp only [mul_assoc]
      _ = (a * b) * (c * star (b * c) * z) := by
          rw [InverseSemigroup.mul_star_mul_self]; simp only [mul_assoc]
  have hidem_w : InverseSemigroup.idem (a * b) * w = w := by
    conv_lhs => rw [hw_fac]
    rw [← mul_assoc, InverseSemigroup.idem_mul_self, ← hw_fac]
  have hidem_add : AddInverseSemigroup.idem (a * b) + AddInverseSemigroup.idem w =
      AddInverseSemigroup.idem w := by
    rw [idem_eq_mul_star_self, idem_eq_mul_star_self,
      add_eq_mul_of_mem_idempotents (InverseSemigroup.idem_mem_idempotents _)
        (InverseSemigroup.idem_mem_idempotents _),
      InverseSemigroup.idem_def w, ← mul_assoc, hidem_w]
  calc lambdaFun (a * b) c
    _ = AddInverseSemigroup.idem (a * b) + w := by
      rw [lambdaFun_apply, habc, ← add_assoc, ← idem_eq_neg_add]
    _ = (AddInverseSemigroup.idem (a * b) + AddInverseSemigroup.idem w) + w := by
      conv_lhs => rw [← AddInverseSemigroup.idem_add_self w, ← add_assoc]
    _ = w := by rw [hidem_add, AddInverseSemigroup.idem_add_self]
variable (S) in
/-- Semigroup homomorphism $\lambda : S \to_{\mathrm{n}*} \mathrm{End}(S)$. -/
def lambdaEndHom : S →ₙ* Function.End S := ⟨lambdaFun, fun a b ↦ funext (lambdaFun_mul a b)⟩
variable (S) in
/-- Definitional equality for `WeakLeftBrace.lambdaEndHom`. -/
theorem lambdaEndHom_def :
    lambdaEndHom S = ⟨lambdaFun, fun a b ↦ funext (lambdaFun_mul a b)⟩ := by rfl
@[simp, grind =] theorem lambdaEndHom_apply (a b : S) : lambdaEndHom S a b = lambdaFun a b := by rfl
end LambdaCalculus
end WeakLeftBrace

/-! ### 3. Morphisms, Equivalences, and Canonical Constructions -/

section MorphismsAndConstructions
/-- Bundled **weak left brace homomorphism** preserving both addition and multiplication. -/
@[ext] structure WeakLeftBraceHom (S T : Type*) [WeakLeftBrace S] [WeakLeftBrace T] extends
    AddHom S T, S →ₙ* T
/-- Reinterpret a `WeakLeftBraceHom` as an `AddHom`. -/
add_decl_doc WeakLeftBraceHom.toAddHom
/-- Reinterpret a `WeakLeftBraceHom` as a `MulHom`. -/
add_decl_doc WeakLeftBraceHom.toMulHom

namespace WeakLeftBraceHom
variable {S T U V : Type*} [WeakLeftBrace S] [WeakLeftBrace T] [WeakLeftBrace U] [WeakLeftBrace V]
/-- `FunLike` instance on `WeakLeftBraceHom S T`. -/
instance instFunLike : FunLike (WeakLeftBraceHom S T) S T where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
/-- `AddHomClass` instance on `WeakLeftBraceHom S T`. -/
instance instAddHomClass : AddHomClass (WeakLeftBraceHom S T) S T where map_add f := f.map_add'
/-- `MulHomClass` instance on `WeakLeftBraceHom S T`. -/
instance instMulHomClass : MulHomClass (WeakLeftBraceHom S T) S T where map_mul f := f.map_mul'
@[simp, grind =] theorem toAddHom_apply (f : WeakLeftBraceHom S T) (a : S) : f.toAddHom a = f a :=
  rfl
@[simp, grind =] theorem toMulHom_apply (f : WeakLeftBraceHom S T) (a : S) : f.toMulHom a = f a :=
  rfl
/-- Preservation of addition by a `WeakLeftBraceHom`. -/
protected theorem map_add (f : WeakLeftBraceHom S T) (a b : S) : f (a + b) = f a + f b :=
  _root_.map_add f a b
/-- Preservation of multiplication by a `WeakLeftBraceHom`. -/
protected theorem map_mul (f : WeakLeftBraceHom S T) (a b : S) : f (a * b) = f a * f b :=
  _root_.map_mul f a b
/-- Preservation of additive negation by a `WeakLeftBraceHom`. -/
@[simp, grind =] theorem map_neg (f : WeakLeftBraceHom S T) (a : S) : f (-a) = -f a :=
  AddInverseSemigroup.map_neg f.toAddHom a
/-- Preservation of subtraction by a `WeakLeftBraceHom`. -/
@[simp, grind =] theorem map_sub (f : WeakLeftBraceHom S T) (a b : S) : f (a - b) = f a - f b := by
  rw [AddInverseSemigroup.sub_eq_add_neg, AddInverseSemigroup.sub_eq_add_neg, f.map_add, map_neg]
/-- Preservation of `star` by a `WeakLeftBraceHom`. -/
@[simp, grind =] theorem map_star (f : WeakLeftBraceHom S T) (a : S) : f (star a) = star (f a) :=
  InverseSemigroup.map_star f.toMulHom a
/-- Preservation of `AddInverseSemigroup.idem` by a `WeakLeftBraceHom`. -/
@[simp, grind =] theorem map_add_idem (f : WeakLeftBraceHom S T) (a : S) :
    f (AddInverseSemigroup.idem a) = AddInverseSemigroup.idem (f a) := by
  rw [AddInverseSemigroup.idem_def, AddInverseSemigroup.idem_def, map_sub]
/-- Preservation of `InverseSemigroup.idem` by a `WeakLeftBraceHom`. -/
@[simp, grind =] theorem map_mul_idem (f : WeakLeftBraceHom S T) (a : S) :
    f (InverseSemigroup.idem a) = InverseSemigroup.idem (f a) :=
  InverseSemigroup.map_idem f.toMulHom a
/-- Intertwining of `WeakLeftBrace.lambdaFun` by a `WeakLeftBraceHom`. -/
@[simp, grind =] theorem map_lambdaFun (f : WeakLeftBraceHom S T) (a b : S) :
    f (WeakLeftBrace.lambdaFun a b) = WeakLeftBrace.lambdaFun (f a) (f b) := by
  rw [WeakLeftBrace.lambdaFun_apply, WeakLeftBrace.lambdaFun_apply, f.map_add, map_neg, f.map_mul]
variable (S) in
/-- Identity homomorphism on a weak left brace $S$. -/
def id : WeakLeftBraceHom S S := ⟨⟨fun a ↦ a, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
variable (S) in
/-- Definitional equality for `WeakLeftBraceHom.id`. -/
theorem id_def : WeakLeftBraceHom.id S = ⟨⟨fun a ↦ a, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ := by rfl
@[simp, grind =] theorem id_apply (a : S) : WeakLeftBraceHom.id S a = a := by rfl
/-- Composition of weak left brace homomorphisms. -/
def comp (g : WeakLeftBraceHom T U) (f : WeakLeftBraceHom S T) : WeakLeftBraceHom S U :=
  ⟨⟨fun a ↦ g (f a), fun a b ↦ (congrArg g (f.map_add a b)).trans (g.map_add (f a) (f b))⟩,
    fun a b ↦ (congrArg g (f.map_mul a b)).trans (g.map_mul (f a) (f b))⟩
/-- Definitional equality for `WeakLeftBraceHom.comp`. -/
theorem comp_def (g : WeakLeftBraceHom T U) (f : WeakLeftBraceHom S T) :
    g.comp f = ⟨⟨fun a ↦ g (f a),
      fun a b ↦ (congrArg g (f.map_add a b)).trans (g.map_add (f a) (f b))⟩,
      fun a b ↦ (congrArg g (f.map_mul a b)).trans (g.map_mul (f a) (f b))⟩ := by rfl
@[simp, grind =] theorem comp_apply (g : WeakLeftBraceHom T U) (f : WeakLeftBraceHom S T) (a : S) :
    (g.comp f) a = g (f a) := by rfl
@[simp, grind =] theorem comp_id (f : WeakLeftBraceHom S T) : f.comp (WeakLeftBraceHom.id S) = f :=
  DFunLike.ext _ _ fun _ ↦ rfl
@[simp, grind =] theorem id_comp (f : WeakLeftBraceHom S T) : (WeakLeftBraceHom.id T).comp f = f :=
  DFunLike.ext _ _ fun _ ↦ rfl
/-- Associativity of composition for `WeakLeftBraceHom`. -/
theorem comp_assoc (h : WeakLeftBraceHom U V) (g : WeakLeftBraceHom T U)
    (f : WeakLeftBraceHom S T) : h.comp (g.comp f) = (h.comp g).comp f :=
  DFunLike.ext _ _ fun _ ↦ rfl
end WeakLeftBraceHom

/-- Bundled **weak left brace isomorphism** preserving both addition and multiplication. -/
structure WeakLeftBraceEquiv (S T : Type*) [WeakLeftBrace S] [WeakLeftBrace T] extends S ≃ T where
  /-- Preservation of addition. -/
  map_add' : ∀ a b : S, toFun (a + b) = toFun a + toFun b
  /-- Preservation of multiplication. -/
  map_mul' : ∀ a b : S, toFun (a * b) = toFun a * toFun b
/-- Reinterpret a `WeakLeftBraceEquiv` as a bijection `Equiv`. -/
add_decl_doc WeakLeftBraceEquiv.toEquiv

namespace WeakLeftBraceEquiv
variable {S T U : Type*} [WeakLeftBrace S] [WeakLeftBrace T] [WeakLeftBrace U]
/-- `EquivLike` instance on `WeakLeftBraceEquiv S T`. -/
instance instEquivLike : EquivLike (WeakLeftBraceEquiv S T) S T where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.ext (congr_fun h₁)
/-- `AddEquivClass` instance on `WeakLeftBraceEquiv S T`. -/
instance instAddEquivClass : AddEquivClass (WeakLeftBraceEquiv S T) S T where
  map_add e := e.map_add'
/-- `MulEquivClass` instance on `WeakLeftBraceEquiv S T`. -/
instance instMulEquivClass : MulEquivClass (WeakLeftBraceEquiv S T) S T where
  map_mul e := e.map_mul'
/-- Pointwise extensionality for weak left brace isomorphisms. -/
@[ext] theorem ext {e₁ e₂ : WeakLeftBraceEquiv S T} (h : ∀ a : S, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Underlying additive isomorphism `S ≃+ T` of a `WeakLeftBraceEquiv`. -/
def toAddEquiv (e : WeakLeftBraceEquiv S T) : S ≃+ T := ⟨e.toEquiv, e.map_add'⟩
/-- Underlying multiplicative isomorphism `S ≃* T` of a `WeakLeftBraceEquiv`. -/
def toMulEquiv (e : WeakLeftBraceEquiv S T) : S ≃* T := ⟨e.toEquiv, e.map_mul'⟩
/-- Underlying `WeakLeftBraceHom S T` of a `WeakLeftBraceEquiv`. -/
def toWeakLeftBraceHom (e : WeakLeftBraceEquiv S T) : WeakLeftBraceHom S T :=
  ⟨⟨e, e.map_add'⟩, e.map_mul'⟩
@[simp, grind =] theorem toAddEquiv_apply (e : WeakLeftBraceEquiv S T) (a : S) :
    e.toAddEquiv a = e a := by rfl
@[simp, grind =] theorem toMulEquiv_apply (e : WeakLeftBraceEquiv S T) (a : S) :
    e.toMulEquiv a = e a := by rfl
@[simp, grind =] theorem toWeakLeftBraceHom_apply (e : WeakLeftBraceEquiv S T) (a : S) :
    e.toWeakLeftBraceHom a = e a := by rfl
/-- Preservation of addition by a `WeakLeftBraceEquiv`. -/
protected theorem map_add (e : WeakLeftBraceEquiv S T) (a b : S) : e (a + b) = e a + e b :=
  _root_.map_add e a b
/-- Preservation of multiplication by a `WeakLeftBraceEquiv`. -/
protected theorem map_mul (e : WeakLeftBraceEquiv S T) (a b : S) : e (a * b) = e a * e b :=
  _root_.map_mul e a b
/-- Preservation of additive negation by a `WeakLeftBraceEquiv`. -/
@[simp, grind =] theorem map_neg (e : WeakLeftBraceEquiv S T) (a : S) : e (-a) = -e a :=
  e.toWeakLeftBraceHom.map_neg a
/-- Preservation of subtraction by a `WeakLeftBraceEquiv`. -/
@[simp, grind =] theorem map_sub (e : WeakLeftBraceEquiv S T) (a b : S) : e (a - b) = e a - e b :=
  e.toWeakLeftBraceHom.map_sub a b
/-- Preservation of `star` by a `WeakLeftBraceEquiv`. -/
@[simp, grind =] theorem map_star (e : WeakLeftBraceEquiv S T) (a : S) : e (star a) = star (e a) :=
  e.toWeakLeftBraceHom.map_star a
/-- Intertwining of `WeakLeftBrace.lambdaFun` by a `WeakLeftBraceEquiv`. -/
@[simp, grind =] theorem map_lambdaFun (e : WeakLeftBraceEquiv S T) (a b : S) :
    e (WeakLeftBrace.lambdaFun a b) = WeakLeftBrace.lambdaFun (e a) (e b) :=
  e.toWeakLeftBraceHom.map_lambdaFun a b
variable (S) in
/-- Reflexive weak left brace isomorphism on $S$. -/
def refl : WeakLeftBraceEquiv S S := ⟨Equiv.refl S, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem refl_apply (a : S) : WeakLeftBraceEquiv.refl S a = a := by rfl
/-- Inverse of a weak left brace isomorphism. -/
def symm (e : WeakLeftBraceEquiv S T) : WeakLeftBraceEquiv T S :=
  ⟨e.toEquiv.symm, e.toAddEquiv.symm.map_add', e.toMulEquiv.symm.map_mul'⟩
@[simp, grind =] theorem apply_symm_apply (e : WeakLeftBraceEquiv S T) (b : T) :
    e (e.symm b) = b := e.toEquiv.apply_symm_apply b
@[simp, grind =] theorem symm_apply_apply (e : WeakLeftBraceEquiv S T) (a : S) :
    e.symm (e a) = a := e.toEquiv.symm_apply_apply a
@[simp, grind =] theorem symm_symm (e : WeakLeftBraceEquiv S T) : e.symm.symm = e :=
  ext fun _ ↦ rfl
/-- Composition of weak left brace isomorphisms. -/
def trans (e₁ : WeakLeftBraceEquiv S T) (e₂ : WeakLeftBraceEquiv T U) : WeakLeftBraceEquiv S U :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, (e₁.toAddEquiv.trans e₂.toAddEquiv).map_add',
    (e₁.toMulEquiv.trans e₂.toMulEquiv).map_mul'⟩
@[simp, grind =] theorem trans_apply (e₁ : WeakLeftBraceEquiv S T) (e₂ : WeakLeftBraceEquiv T U)
    (a : S) : (e₁.trans e₂) a = e₂ (e₁ a) := by rfl
@[simp, grind =] theorem trans_symm_apply (e₁ : WeakLeftBraceEquiv S T)
    (e₂ : WeakLeftBraceEquiv T U) (u : U) : (e₁.trans e₂).symm u = e₁.symm (e₂.symm u) := by rfl
end WeakLeftBraceEquiv

namespace SkewLeftBrace
/-- Type wrapper equipping a skew left brace $A$ with its canonical `WeakLeftBrace` structure
where $a^* = a^{-1}$. -/
@[ext] structure AsWeakBrace (A : Type*) where
  /-- Underlying element of $A$. -/
  val : A

namespace AsWeakBrace
variable {A : Type*}
variable (A) in
/-- Canonical equivalence between `SkewLeftBrace.AsWeakBrace A` and $A$. -/
def equiv : AsWeakBrace A ≃ A := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem equiv_apply (x : AsWeakBrace A) : equiv A x = x.val := by rfl
@[simp, grind =] theorem equiv_symm_apply (a : A) : (equiv A).symm a = ⟨a⟩ := by rfl
/-- `AsWeakBrace A` inherits `Nontrivial` from $A$. -/
instance instNontrivial [Nontrivial A] : Nontrivial (AsWeakBrace A) :=
  (equiv A).symm.injective.nontrivial
/-- `AsWeakBrace A` inherits `Fintype` from $A$. -/
instance instFintype [Fintype A] : Fintype (AsWeakBrace A) := Fintype.ofEquiv A (equiv A).symm
/-- `AsWeakBrace A` inherits `Finite` from $A$. -/
instance instFinite [Finite A] : Finite (AsWeakBrace A) := Finite.of_equiv A (equiv A).symm
/-- Additive group structure on `AsWeakBrace A` inherited from $A$. -/
instance instAddGroup [AddGroup A] : AddGroup (AsWeakBrace A) where
  zero := ⟨0⟩; add x y := ⟨x.val + y.val⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := AsWeakBrace.ext (add_assoc x.val y.val z.val)
  zero_add x := AsWeakBrace.ext (zero_add x.val); add_zero x := AsWeakBrace.ext (add_zero x.val)
  neg_add_cancel x := AsWeakBrace.ext (neg_add_cancel x.val)
  sub_eq_add_neg x y := AsWeakBrace.ext (sub_eq_add_neg x.val y.val)
  nsmul_zero x := AsWeakBrace.ext (zero_nsmul x.val)
  nsmul_succ n x := AsWeakBrace.ext (succ_nsmul x.val n)
  zsmul_zero' x := AsWeakBrace.ext (zero_zsmul x.val)
  zsmul_succ' n x := AsWeakBrace.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := AsWeakBrace.ext (SubNegMonoid.zsmul_neg' n x.val)
/-- Multiplicative group structure on `AsWeakBrace A` inherited from $A$. -/
instance instGroup [Group A] : Group (AsWeakBrace A) where
  one := ⟨1⟩; mul x y := ⟨x.val * y.val⟩; inv x := ⟨x.val⁻¹⟩
  mul_assoc x y z := AsWeakBrace.ext (mul_assoc x.val y.val z.val)
  one_mul x := AsWeakBrace.ext (one_mul x.val); mul_one x := AsWeakBrace.ext (mul_one x.val)
  inv_mul_cancel x := AsWeakBrace.ext (inv_mul_cancel x.val)
/-- Multiplicative `InverseSemigroup` structure on `AsWeakBrace A` with `star x = ⟨x.val⁻¹⟩`. -/
instance instInverseSemigroup [Group A] : InverseSemigroup (AsWeakBrace A) where
  star x := ⟨x.val⁻¹⟩; star_involutive x := AsWeakBrace.ext (inv_inv x.val)
  star_mul x y := AsWeakBrace.ext (mul_inv_rev x.val y.val)
  mul_star_mul_self x := AsWeakBrace.ext (by change x.val * x.val⁻¹ * x.val = x.val; simp)
  comm_of_idempotent {e f} he hf := by
    rw [mul_left_cancel (he.trans (mul_one e).symm), mul_left_cancel (hf.trans (mul_one f).symm)]
@[simp, grind =] theorem val_zero [AddGroup A] : (0 : AsWeakBrace A).val = 0 := rfl
@[simp, grind =] theorem val_add [AddGroup A] (x y : AsWeakBrace A) :
    (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg [AddGroup A] (x : AsWeakBrace A) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub [AddGroup A] (x y : AsWeakBrace A) :
    (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_one [Group A] : (1 : AsWeakBrace A).val = 1 := rfl
@[simp, grind =] theorem val_mul [Group A] (x y : AsWeakBrace A) :
    (x * y).val = x.val * y.val := rfl
@[simp, grind =] theorem val_inv [Group A] (x : AsWeakBrace A) : x⁻¹.val = x.val⁻¹ := rfl
@[simp, grind =] theorem val_star [Group A] (x : AsWeakBrace A) : (Star.star x).val = x.val⁻¹ :=
  rfl
/-- Canonical `WeakLeftBrace` instance on `SkewLeftBrace.AsWeakBrace A`. -/
instance instWeakLeftBrace [SkewLeftBrace A] : WeakLeftBrace (AsWeakBrace A) where
  mul_add x y z := AsWeakBrace.ext (SkewLeftBrace.mul_add x.val y.val z.val)
  mul_star_self x := AsWeakBrace.ext <| by
    change x.val * x.val⁻¹ = -x.val + x.val
    rw [mul_inv_cancel, SkewLeftBrace.one_eq_zero, neg_add_cancel]
@[simp, grind =] theorem val_lambdaFun [SkewLeftBrace A] (x y : AsWeakBrace A) :
    (WeakLeftBrace.lambdaFun x y).val = SkewLeftBrace.lambdaFun x.val y.val := by rfl
end AsWeakBrace
end SkewLeftBrace

/-- Functorial lift of a `SkewLeftBraceHom A B` to `WeakLeftBraceHom` on `AsWeakBrace`. -/
def SkewLeftBraceHom.toWeakLeftBraceHom {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (f : SkewLeftBraceHom A B) :
    WeakLeftBraceHom (SkewLeftBrace.AsWeakBrace A) (SkewLeftBrace.AsWeakBrace B) :=
  ⟨⟨fun x ↦ ⟨f x.val⟩, fun x y ↦ SkewLeftBrace.AsWeakBrace.ext (f.map_add x.val y.val)⟩,
    fun x y ↦ SkewLeftBrace.AsWeakBrace.ext (f.map_mul x.val y.val)⟩
@[simp, grind =] theorem SkewLeftBraceHom.val_toWeakLeftBraceHom_apply {A B : Type*}
    [SkewLeftBrace A] [SkewLeftBrace B] (f : SkewLeftBraceHom A B)
    (x : SkewLeftBrace.AsWeakBrace A) :
    (SkewLeftBraceHom.toWeakLeftBraceHom f x).val = f x.val := by rfl

/-- Wrapper equipping a multiplicative Clifford semigroup $S$ with the **trivial weak left brace**
structure $a + b = a \cdot b$, $-a = a^*$. -/
@[ext] structure TrivialWeakLeftBrace (S : Type*) where
  /-- Underlying element of $S$. -/
  val : S

namespace TrivialWeakLeftBrace
variable {S : Type*}
variable (S) in
/-- Canonical equivalence between `TrivialWeakLeftBrace S` and $S$. -/
def equiv : TrivialWeakLeftBrace S ≃ S := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem equiv_apply (x : TrivialWeakLeftBrace S) : equiv S x = x.val := by rfl
@[simp, grind =] theorem equiv_symm_apply (s : S) : (equiv S).symm s = ⟨s⟩ := by rfl
/-- `TrivialWeakLeftBrace S` inherits `Nontrivial` from $S$. -/
instance instNontrivial [Nontrivial S] : Nontrivial (TrivialWeakLeftBrace S) :=
  (equiv S).symm.injective.nontrivial
section Ops
variable [InverseSemigroup S]
/-- Additive inverse semigroup structure $x + y = x \cdot y$, $-x = x^*$. -/
instance instAddInverseSemigroup : AddInverseSemigroup (TrivialWeakLeftBrace S) where
  add x y := ⟨x.val * y.val⟩; neg x := ⟨star x.val⟩; sub x y := ⟨x.val * star y.val⟩
  add_assoc x y z := TrivialWeakLeftBrace.ext (mul_assoc x.val y.val z.val)
  sub_eq_add_neg _ _ := rfl; neg_neg x := TrivialWeakLeftBrace.ext (star_star x.val)
  neg_add_rev x y := TrivialWeakLeftBrace.ext (star_mul x.val y.val)
  add_neg_add_self x := TrivialWeakLeftBrace.ext (InverseSemigroup.mul_star_mul_self x.val)
  add_comm_of_idempotent {_ _} he hf := TrivialWeakLeftBrace.ext <|
    InverseSemigroup.comm_of_idempotent (congrArg val he) (congrArg val hf)
/-- Multiplicative inverse semigroup structure inherited from $S$. -/
instance instInverseSemigroup : InverseSemigroup (TrivialWeakLeftBrace S) where
  mul x y := ⟨x.val * y.val⟩; star x := ⟨star x.val⟩
  mul_assoc x y z := TrivialWeakLeftBrace.ext (mul_assoc x.val y.val z.val)
  star_involutive x := TrivialWeakLeftBrace.ext (star_star x.val)
  star_mul x y := TrivialWeakLeftBrace.ext (star_mul x.val y.val)
  mul_star_mul_self x := TrivialWeakLeftBrace.ext (InverseSemigroup.mul_star_mul_self x.val)
  comm_of_idempotent {_ _} he hf := TrivialWeakLeftBrace.ext <|
    InverseSemigroup.comm_of_idempotent (congrArg val he) (congrArg val hf)
@[simp, grind =] theorem val_add (x y : TrivialWeakLeftBrace S) : (x + y).val = x.val * y.val := rfl
@[simp, grind =] theorem val_neg (x : TrivialWeakLeftBrace S) : (-x).val = star x.val := rfl
@[simp, grind =] theorem val_sub (x y : TrivialWeakLeftBrace S) :
    (x - y).val = x.val * star y.val := rfl
@[simp, grind =] theorem val_mul (x y : TrivialWeakLeftBrace S) : (x * y).val = x.val * y.val := rfl
@[simp, grind =] theorem val_star (x : TrivialWeakLeftBrace S) : (star x).val = star x.val := rfl
/-- Trivial `WeakLeftBrace` structure on any multiplicative Clifford semigroup $S$. -/
@[expose, instance_reducible]
def weakLeftBrace (hC : Semigroup.IsCliffordSemigroup S) :
    WeakLeftBrace (TrivialWeakLeftBrace S) where
  mul_add a b c := TrivialWeakLeftBrace.ext <| by
    simp only [val_mul, val_add, val_sub]
    calc a.val * (b.val * c.val)
      _ = (a.val * InverseSemigroup.idem a.val) * (b.val * c.val) := by rw [hC.mul_idem_self]
      _ = a.val * b.val * star a.val * (a.val * c.val) := by
        rw [mul_assoc a.val (InverseSemigroup.idem a.val),
          ← mul_assoc (InverseSemigroup.idem a.val) b.val c.val, hC.idem_comm a.val b.val,
          hC.idem_eq_star_mul a.val]; simp only [mul_assoc]
  mul_star_self a := TrivialWeakLeftBrace.ext (hC.mul_star_eq_star_mul a.val)
end Ops
end TrivialWeakLeftBrace

/-- Wrapper equipping a multiplicative Clifford semigroup $S$ with the **almost trivial weak left
brace** structure $a + b = b \cdot a$, $-a = a^*$, $a \cdot b = a \cdot b$. -/
@[ext] structure AlmostTrivialWeakLeftBrace (S : Type*) where
  /-- Underlying element of $S$. -/
  val : S

namespace AlmostTrivialWeakLeftBrace
variable {S : Type*}
variable (S) in
/-- Canonical equivalence between `AlmostTrivialWeakLeftBrace S` and $S$. -/
def equiv : AlmostTrivialWeakLeftBrace S ≃ S := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem equiv_apply (x : AlmostTrivialWeakLeftBrace S) :
    equiv S x = x.val := by rfl
@[simp, grind =] theorem equiv_symm_apply (s : S) : (equiv S).symm s = ⟨s⟩ := by rfl
/-- `AlmostTrivialWeakLeftBrace S` inherits `Nontrivial` from $S$. -/
instance instNontrivial [Nontrivial S] : Nontrivial (AlmostTrivialWeakLeftBrace S) :=
  (equiv S).symm.injective.nontrivial
section Ops
variable [InverseSemigroup S]
/-- Opposite additive inverse semigroup structure $x + y = y \cdot x$, $-x = x^*$. -/
instance instAddInverseSemigroup : AddInverseSemigroup (AlmostTrivialWeakLeftBrace S) where
  add x y := ⟨y.val * x.val⟩; neg x := ⟨star x.val⟩; sub x y := ⟨star y.val * x.val⟩
  add_assoc x y z := AlmostTrivialWeakLeftBrace.ext (mul_assoc z.val y.val x.val).symm
  sub_eq_add_neg _ _ := rfl; neg_neg x := AlmostTrivialWeakLeftBrace.ext (star_star x.val)
  neg_add_rev x y := AlmostTrivialWeakLeftBrace.ext (star_mul y.val x.val)
  add_neg_add_self x := AlmostTrivialWeakLeftBrace.ext <| by
    change x.val * (star x.val * x.val) = x.val
    rw [← mul_assoc, InverseSemigroup.mul_star_mul_self]
  add_comm_of_idempotent {_ _} he hf := AlmostTrivialWeakLeftBrace.ext <|
    InverseSemigroup.comm_of_idempotent (congrArg val hf) (congrArg val he)
/-- Multiplicative inverse semigroup structure inherited from $S$. -/
instance instInverseSemigroup : InverseSemigroup (AlmostTrivialWeakLeftBrace S) where
  mul x y := ⟨x.val * y.val⟩; star x := ⟨star x.val⟩
  mul_assoc x y z := AlmostTrivialWeakLeftBrace.ext (mul_assoc x.val y.val z.val)
  star_involutive x := AlmostTrivialWeakLeftBrace.ext (star_star x.val)
  star_mul x y := AlmostTrivialWeakLeftBrace.ext (star_mul x.val y.val)
  mul_star_mul_self x := AlmostTrivialWeakLeftBrace.ext (InverseSemigroup.mul_star_mul_self x.val)
  comm_of_idempotent {_ _} he hf := AlmostTrivialWeakLeftBrace.ext <|
    InverseSemigroup.comm_of_idempotent (congrArg val he) (congrArg val hf)
@[simp, grind =] theorem val_add (x y : AlmostTrivialWeakLeftBrace S) :
    (x + y).val = y.val * x.val := rfl
@[simp, grind =] theorem val_neg (x : AlmostTrivialWeakLeftBrace S) : (-x).val = star x.val := rfl
@[simp, grind =] theorem val_sub (x y : AlmostTrivialWeakLeftBrace S) :
    (x - y).val = star y.val * x.val := rfl
@[simp, grind =] theorem val_mul (x y : AlmostTrivialWeakLeftBrace S) :
    (x * y).val = x.val * y.val := rfl
@[simp, grind =] theorem val_star (x : AlmostTrivialWeakLeftBrace S) :
    (star x).val = star x.val := rfl
/-- Almost trivial `WeakLeftBrace` structure on any multiplicative Clifford semigroup $S$. -/
@[expose, instance_reducible]
def weakLeftBrace (hC : Semigroup.IsCliffordSemigroup S) :
    WeakLeftBrace (AlmostTrivialWeakLeftBrace S) where
  mul_add a b c := AlmostTrivialWeakLeftBrace.ext <| by
    simp only [val_mul, val_add, val_sub]
    calc a.val * (c.val * b.val)
      _ = (a.val * InverseSemigroup.idem a.val) * (c.val * b.val) := by rw [hC.mul_idem_self]
      _ = a.val * c.val * (star a.val * (a.val * b.val)) := by
        rw [mul_assoc a.val (InverseSemigroup.idem a.val),
          ← mul_assoc (InverseSemigroup.idem a.val) c.val b.val, hC.idem_comm a.val c.val,
          hC.idem_eq_star_mul a.val]; simp only [mul_assoc]
  mul_star_self _ := rfl
end Ops
end AlmostTrivialWeakLeftBrace

/-- Wrapper equipping an additive Clifford semigroup $S$ with the **additive trivial weak left
brace** structure $a \cdot b = a + b$, $a^* = -a$. -/
@[ext] structure AddTrivialWeakLeftBrace (S : Type*) where
  /-- Underlying element of $S$. -/
  val : S
  deriving DecidableEq

namespace AddTrivialWeakLeftBrace
variable {S : Type*}
variable (S) in
/-- Canonical equivalence between `AddTrivialWeakLeftBrace S` and $S$. -/
def equiv : AddTrivialWeakLeftBrace S ≃ S := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem equiv_apply (x : AddTrivialWeakLeftBrace S) : equiv S x = x.val := by rfl
@[simp, grind =] theorem equiv_symm_apply (s : S) : (equiv S).symm s = ⟨s⟩ := by rfl
/-- `AddTrivialWeakLeftBrace S` inherits `Nontrivial` from $S$. -/
instance instNontrivial [Nontrivial S] : Nontrivial (AddTrivialWeakLeftBrace S) :=
  (equiv S).symm.injective.nontrivial
section Ops
variable [AddInverseSemigroup S]
/-- Additive inverse semigroup structure inherited from $S$. -/
instance instAddInverseSemigroup : AddInverseSemigroup (AddTrivialWeakLeftBrace S) where
  add x y := ⟨x.val + y.val⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  add_assoc x y z := AddTrivialWeakLeftBrace.ext (add_assoc x.val y.val z.val)
  sub_eq_add_neg x y := AddTrivialWeakLeftBrace.ext (AddInverseSemigroup.sub_eq_add_neg x.val y.val)
  neg_neg x := AddTrivialWeakLeftBrace.ext (AddInverseSemigroup.neg_neg x.val)
  neg_add_rev x y := AddTrivialWeakLeftBrace.ext (AddInverseSemigroup.neg_add_rev x.val y.val)
  add_neg_add_self x := AddTrivialWeakLeftBrace.ext (AddInverseSemigroup.add_neg_add_self x.val)
  add_comm_of_idempotent {_ _} he hf := AddTrivialWeakLeftBrace.ext <|
    AddInverseSemigroup.add_comm_of_idempotent (congrArg val he) (congrArg val hf)
/-- Multiplicative inverse semigroup structure $x \cdot y = x + y$, $x^* = -x$. -/
instance instInverseSemigroup : InverseSemigroup (AddTrivialWeakLeftBrace S) where
  mul x y := ⟨x.val + y.val⟩; star x := ⟨-x.val⟩
  mul_assoc x y z := AddTrivialWeakLeftBrace.ext (add_assoc x.val y.val z.val)
  star_involutive x := AddTrivialWeakLeftBrace.ext (AddInverseSemigroup.neg_neg x.val)
  star_mul x y := AddTrivialWeakLeftBrace.ext (AddInverseSemigroup.neg_add_rev x.val y.val)
  mul_star_mul_self x := AddTrivialWeakLeftBrace.ext (AddInverseSemigroup.add_neg_add_self x.val)
  comm_of_idempotent {_ _} he hf := AddTrivialWeakLeftBrace.ext <|
    AddInverseSemigroup.add_comm_of_idempotent (congrArg val he) (congrArg val hf)
@[simp, grind =] theorem val_add (x y : AddTrivialWeakLeftBrace S) : (x + y).val = x.val + y.val :=
  rfl
@[simp, grind =] theorem val_neg (x : AddTrivialWeakLeftBrace S) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub (x y : AddTrivialWeakLeftBrace S) : (x - y).val = x.val - y.val :=
  rfl
@[simp, grind =] theorem val_mul (x y : AddTrivialWeakLeftBrace S) : (x * y).val = x.val + y.val :=
  rfl
@[simp, grind =] theorem val_star (x : AddTrivialWeakLeftBrace S) : (star x).val = -x.val := rfl
/-- Trivial `WeakLeftBrace` structure on any additive Clifford semigroup $S$. -/
@[expose, instance_reducible]
def weakLeftBrace (hC : AddInverseSemigroup.IsAddCliffordSemigroup S) :
    WeakLeftBrace (AddTrivialWeakLeftBrace S) where
  mul_add a b c := AddTrivialWeakLeftBrace.ext <| by
    simp only [val_mul, val_add, AddInverseSemigroup.sub_eq_add_neg]
    calc a.val + (b.val + c.val)
      _ = (a.val + AddInverseSemigroup.idem a.val) + (b.val + c.val) := by rw [hC.add_idem_self]
      _ = a.val + b.val + -a.val + (a.val + c.val) := by
        rw [add_assoc a.val (AddInverseSemigroup.idem a.val),
          ← add_assoc (AddInverseSemigroup.idem a.val) b.val c.val,
          AddInverseSemigroup.isAddCliffordSemigroup_iff.mp hC _
            (AddInverseSemigroup.idem_mem_idempotents a.val) b.val, hC.idem_eq_neg_add a.val]
        simp only [add_assoc]
  mul_star_self a := AddTrivialWeakLeftBrace.ext <| by
    simp only [val_mul, val_star, val_add, val_neg, ← AddInverseSemigroup.idem_eq_add_neg]
    exact hC.idem_eq_neg_add a.val
end Ops
end AddTrivialWeakLeftBrace

/-- Wrapper equipping an additive Clifford semigroup $S$ with the **additive almost trivial weak
left brace** structure $a + b = a + b$, $a \cdot b = b + a$, $a^* = -a$. -/
@[ext] structure AddAlmostTrivialWeakLeftBrace (S : Type*) where
  /-- Underlying element of $S$. -/
  val : S

namespace AddAlmostTrivialWeakLeftBrace
variable {S : Type*}
variable (S) in
/-- Canonical equivalence between `AddAlmostTrivialWeakLeftBrace S` and $S$. -/
def equiv : AddAlmostTrivialWeakLeftBrace S ≃ S := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem equiv_apply (x : AddAlmostTrivialWeakLeftBrace S) : equiv S x = x.val :=
  by rfl
@[simp, grind =] theorem equiv_symm_apply (s : S) : (equiv S).symm s = ⟨s⟩ := by rfl
/-- `AddAlmostTrivialWeakLeftBrace S` inherits `Nontrivial` from $S$. -/
instance instNontrivial [Nontrivial S] : Nontrivial (AddAlmostTrivialWeakLeftBrace S) :=
  (equiv S).symm.injective.nontrivial
section Ops
variable [AddInverseSemigroup S]
/-- Additive inverse semigroup structure inherited from $S$. -/
instance instAddInverseSemigroup : AddInverseSemigroup (AddAlmostTrivialWeakLeftBrace S) where
  add x y := ⟨x.val + y.val⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  add_assoc x y z := AddAlmostTrivialWeakLeftBrace.ext (add_assoc x.val y.val z.val)
  sub_eq_add_neg x y :=
    AddAlmostTrivialWeakLeftBrace.ext (AddInverseSemigroup.sub_eq_add_neg x.val y.val)
  neg_neg x := AddAlmostTrivialWeakLeftBrace.ext (AddInverseSemigroup.neg_neg x.val)
  neg_add_rev x y := AddAlmostTrivialWeakLeftBrace.ext (AddInverseSemigroup.neg_add_rev x.val y.val)
  add_neg_add_self x :=
    AddAlmostTrivialWeakLeftBrace.ext (AddInverseSemigroup.add_neg_add_self x.val)
  add_comm_of_idempotent {_ _} he hf := AddAlmostTrivialWeakLeftBrace.ext <|
    AddInverseSemigroup.add_comm_of_idempotent (congrArg val he) (congrArg val hf)
/-- Opposite multiplicative inverse semigroup structure $x \cdot y = y + x$, $x^* = -x$. -/
instance instInverseSemigroup : InverseSemigroup (AddAlmostTrivialWeakLeftBrace S) where
  mul x y := ⟨y.val + x.val⟩; star x := ⟨-x.val⟩
  mul_assoc x y z := AddAlmostTrivialWeakLeftBrace.ext (add_assoc z.val y.val x.val).symm
  star_involutive x := AddAlmostTrivialWeakLeftBrace.ext (AddInverseSemigroup.neg_neg x.val)
  star_mul x y := AddAlmostTrivialWeakLeftBrace.ext (AddInverseSemigroup.neg_add_rev y.val x.val)
  mul_star_mul_self x := AddAlmostTrivialWeakLeftBrace.ext <| by
    change x.val + (-x.val + x.val) = x.val
    rw [← add_assoc, AddInverseSemigroup.add_neg_add_self]
  comm_of_idempotent {_ _} he hf := AddAlmostTrivialWeakLeftBrace.ext <|
    AddInverseSemigroup.add_comm_of_idempotent (congrArg val hf) (congrArg val he)
@[simp, grind =] theorem val_add (x y : AddAlmostTrivialWeakLeftBrace S) :
    (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg (x : AddAlmostTrivialWeakLeftBrace S) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub (x y : AddAlmostTrivialWeakLeftBrace S) :
    (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_mul (x y : AddAlmostTrivialWeakLeftBrace S) :
    (x * y).val = y.val + x.val := rfl
@[simp, grind =] theorem val_star (x : AddAlmostTrivialWeakLeftBrace S) : (star x).val = -x.val :=
  rfl
/-- Almost trivial `WeakLeftBrace` structure on any additive Clifford semigroup $S$. -/
@[expose, instance_reducible]
def weakLeftBrace (hC : AddInverseSemigroup.IsAddCliffordSemigroup S) :
    WeakLeftBrace (AddAlmostTrivialWeakLeftBrace S) where
  mul_add a b c := AddAlmostTrivialWeakLeftBrace.ext <| by
    simp only [val_mul, val_add, val_sub]
    calc b.val + c.val + a.val
      _ = b.val + c.val + (AddInverseSemigroup.idem a.val + a.val) := by
        rw [AddInverseSemigroup.idem_add_self]
      _ = b.val + a.val - a.val + (c.val + a.val) := by
        rw [← add_assoc (b.val + c.val), add_assoc b.val c.val,
          ← AddInverseSemigroup.isAddCliffordSemigroup_iff.mp hC _
            (AddInverseSemigroup.idem_mem_idempotents a.val) c.val, AddInverseSemigroup.idem_def]
        simp only [AddInverseSemigroup.sub_eq_add_neg, add_assoc]
  mul_star_self _ := rfl
end Ops
end AddAlmostTrivialWeakLeftBrace

/-- The **opposite weak left brace** $S^{\mathrm{op}}$ of $S$, with $x +_{\mathrm{op}} y = y + x$
and original multiplication $x \cdot y$. -/
@[ext] structure OppositeWeakLeftBrace (S : Type*) where
  /-- Underlying element of $S$. -/
  val : S

namespace OppositeWeakLeftBrace
variable {S : Type*}
variable (S) in
/-- Canonical equivalence between `OppositeWeakLeftBrace S` and $S$. -/
def equiv : OppositeWeakLeftBrace S ≃ S := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem equiv_apply (x : OppositeWeakLeftBrace S) : equiv S x = x.val := by rfl
@[simp, grind =] theorem equiv_symm_apply (s : S) : (equiv S).symm s = ⟨s⟩ := by rfl
/-- `OppositeWeakLeftBrace S` inherits `Nontrivial` from $S$. -/
instance instNontrivial [Nontrivial S] : Nontrivial (OppositeWeakLeftBrace S) :=
  (equiv S).symm.injective.nontrivial
/-- Opposite additive inverse semigroup structure $x + y = y + x$, $-x = -x$. -/
instance instAddInverseSemigroup [AddInverseSemigroup S] :
    AddInverseSemigroup (OppositeWeakLeftBrace S) where
  add x y := ⟨y.val + x.val⟩; neg x := ⟨-x.val⟩; sub x y := ⟨-y.val + x.val⟩
  add_assoc x y z := OppositeWeakLeftBrace.ext (add_assoc z.val y.val x.val).symm
  sub_eq_add_neg _ _ := rfl
  neg_neg x := OppositeWeakLeftBrace.ext (AddInverseSemigroup.neg_neg x.val)
  neg_add_rev x y := OppositeWeakLeftBrace.ext (AddInverseSemigroup.neg_add_rev y.val x.val)
  add_neg_add_self x := OppositeWeakLeftBrace.ext <| by
    change x.val + (-x.val + x.val) = x.val; rw [← add_assoc, AddInverseSemigroup.add_neg_add_self]
  add_comm_of_idempotent {_ _} he hf := OppositeWeakLeftBrace.ext <|
    AddInverseSemigroup.add_comm_of_idempotent (congrArg val hf) (congrArg val he)
/-- Multiplicative inverse semigroup structure inherited from $S$. -/
instance instInverseSemigroup [InverseSemigroup S] :
    InverseSemigroup (OppositeWeakLeftBrace S) where
  mul x y := ⟨x.val * y.val⟩; star x := ⟨star x.val⟩
  mul_assoc x y z := OppositeWeakLeftBrace.ext (mul_assoc x.val y.val z.val)
  star_involutive x := OppositeWeakLeftBrace.ext (star_star x.val)
  star_mul x y := OppositeWeakLeftBrace.ext (star_mul x.val y.val)
  mul_star_mul_self x := OppositeWeakLeftBrace.ext (InverseSemigroup.mul_star_mul_self x.val)
  comm_of_idempotent {_ _} he hf := OppositeWeakLeftBrace.ext <|
    InverseSemigroup.comm_of_idempotent (congrArg val he) (congrArg val hf)
@[simp, grind =] theorem val_add [AddInverseSemigroup S] (x y : OppositeWeakLeftBrace S) :
    (x + y).val = y.val + x.val := rfl
@[simp, grind =] theorem val_neg [AddInverseSemigroup S] (x : OppositeWeakLeftBrace S) :
    (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub [AddInverseSemigroup S] (x y : OppositeWeakLeftBrace S) :
    (x - y).val = -y.val + x.val := rfl
@[simp, grind =] theorem val_mul [InverseSemigroup S] (x y : OppositeWeakLeftBrace S) :
    (x * y).val = x.val * y.val := rfl
@[simp, grind =] theorem val_star [InverseSemigroup S] (x : OppositeWeakLeftBrace S) :
    (star x).val = star x.val := rfl
/-- Unconditional `WeakLeftBrace` instance on `OppositeWeakLeftBrace S`. -/
instance instWeakLeftBrace [WeakLeftBrace S] : WeakLeftBrace (OppositeWeakLeftBrace S) where
  mul_add a b c := OppositeWeakLeftBrace.ext <| by
    simp only [val_mul, val_add, val_sub]
    rw [WeakLeftBrace.mul_add, AddInverseSemigroup.sub_eq_add_neg, add_assoc]
  mul_star_self a := OppositeWeakLeftBrace.ext <| by
    simp only [val_mul, val_star, val_add, val_neg, WeakLeftBrace.mul_star_self,
      ← AddInverseSemigroup.idem_eq_add_neg, WeakLeftBrace.idem_eq_neg_add]
@[simp, grind =] theorem val_lambdaFun [WeakLeftBrace S] (x y : OppositeWeakLeftBrace S) :
    (WeakLeftBrace.lambdaFun x y).val = x.val * y.val - x.val :=
  (AddInverseSemigroup.sub_eq_add_neg (x.val * y.val) x.val).symm
end OppositeWeakLeftBrace
end MorphismsAndConstructions

/-! ### 4. Yang--Baxter Solutions and Complete Regularity -/

namespace Semigroup
section CommInverse
open _root_.Semigroup
/-- An element $x$ of a semigroup $M$ belongs to a subgroup of $M$ iff $x$ admits a commuting
semigroup inverse $y \in M$. -/
theorem memSubgroup_iff_exists_comm_inverse {M : Type*} [Semigroup M] {x : M} :
    Semigroup.MemSubgroup x ↔ ∃ y : M, x * y * x = x ∧ y * x * y = y ∧ x * y = y * x := by
  refine ⟨fun hx ↦ ?_, fun ⟨y, hxyx, _, hcomm⟩ ↦ ?_⟩
  · obtain ⟨G, ⟨e, _, _, hid, _, hinv⟩, hxG⟩ := memSubgroup_iff.mp hx
    obtain ⟨y, hyG, hxy, hyx⟩ := hinv x hxG
    exact ⟨y, by rw [hxy, (hid x hxG).1], by rw [hyx, (hid y hyG).1], hxy.trans hyx.symm⟩
  · refine memSubgroup_iff_exists_idempotent_greenH.mpr ⟨x * y, ?_, ?_⟩
    · refine greenH_iff.mpr ⟨greenL_iff.mpr ⟨?_, ?_⟩, greenR_iff.mpr ⟨?_, ?_⟩⟩
      · exact greenLLE_iff.mpr ⟨x, by rw [← WithOne.coe_mul, hcomm, ← mul_assoc, hxyx]⟩
      · exact greenLLE_iff.mpr ⟨y, by rw [← WithOne.coe_mul, ← hcomm]⟩
      · exact greenRLE_iff.mpr ⟨x, by rw [← WithOne.coe_mul, hxyx]⟩
      · exact greenRLE_iff.mpr ⟨y, (WithOne.coe_mul x y).symm⟩
    · change (x * y) * (x * y) = x * y; rw [← mul_assoc, hxyx]
end CommInverse
end Semigroup

namespace WeakLeftBrace
section YangBaxter
variable {S : Type*} [WeakLeftBrace S]
/-- Right translation map $\rho_b(a) = (\lambda_a(b))^* \cdot a \cdot b$ of a weak left brace
$S$. -/
def rhoFun (b a : S) : S := star (lambdaFun a b) * a * b
/-- Definitional equality for `WeakLeftBrace.rhoFun`. -/
theorem rhoFun_def (b : S) : rhoFun b = fun a ↦ star (lambdaFun a b) * a * b := by rfl
@[grind =] theorem rhoFun_apply (b a : S) : rhoFun b a = star (lambdaFun a b) * a * b := by rfl
/-- Fundamental multiplicative factorization $\lambda_a(b) \cdot \rho_b(a) = a \cdot b$. -/
theorem lambdaFun_mul_rhoFun (a b : S) : lambdaFun a b * rhoFun b a = a * b := by
  have hidem : InverseSemigroup.idem (lambdaFun a b) = InverseSemigroup.idem (a * b) := by
    rw [← idem_eq_mul_star_self, idem_lambdaFun_eq_idem_mul, idem_eq_mul_star_self]
  calc lambdaFun a b * rhoFun b a
    _ = InverseSemigroup.idem (lambdaFun a b) * (a * b) := by
      rw [rhoFun_apply, InverseSemigroup.idem_def]; simp only [mul_assoc]
    _ = a * b := by rw [hidem, InverseSemigroup.idem_mul_self]
/-- Right-product expansion $\lambda_a(b \cdot c) = \lambda_a(b) \cdot \lambda_{\rho_b(a)}(c)$. -/
theorem lambdaFun_mul_right (a b c : S) :
    lambdaFun a (b * c) = lambdaFun a b * lambdaFun (rhoFun b a) c := by
  let u := lambdaFun a b; let v := rhoFun b a; let w := lambdaFun v c
  have habc : a * (b * c) = a + u * w := by
    calc a * (b * c) = u * (v + w) := by
          rw [← mul_assoc, ← lambdaFun_mul_rhoFun a b, mul_assoc, ← mul_eq_add_lambdaFun v c]
      _ = (a + u) + -u + u * w := by
          rw [mul_add, lambdaFun_mul_rhoFun, mul_eq_add_lambdaFun a b,
            AddInverseSemigroup.sub_eq_add_neg]
      _ = a + u * w := by
          rw [add_assoc a u (-u), add_assoc, ← AddInverseSemigroup.idem_eq_add_neg,
            idem_add_mul_self_left]
  have hidem_au : AddInverseSemigroup.idem a + AddInverseSemigroup.idem u =
      AddInverseSemigroup.idem u := by rw [idem_lambdaFun_eq_idem_mul a b, idem_add_idem_mul]
  calc lambdaFun a (b * c)
    _ = AddInverseSemigroup.idem a + u * w := by
      rw [lambdaFun_apply, habc, ← add_assoc, ← idem_eq_neg_add]
    _ = (AddInverseSemigroup.idem a + AddInverseSemigroup.idem u) + u * w := by
      conv_lhs => rw [← idem_add_mul_self_left u w, ← add_assoc]
    _ = u * w := by rw [hidem_au, idem_add_mul_self_left]
/-- Anti-action law $\rho_{b \cdot c}(a) = \rho_c(\rho_b(a))$ in any weak left brace. -/
@[grind =] theorem rhoFun_mul (a b c : S) : rhoFun (b * c) a = rhoFun c (rhoFun b a) := by
  calc rhoFun (b * c) a
    _ = star (lambdaFun a b * lambdaFun (rhoFun b a) c) * a * (b * c) := by
      rw [rhoFun_apply, lambdaFun_mul_right]
    _ = star (lambdaFun (rhoFun b a) c) * (star (lambdaFun a b) * a * b) * c := by
      rw [star_mul]; simp only [mul_assoc]
    _ = rhoFun c (rhoFun b a) := by rw [← rhoFun_apply b a, ← rhoFun_apply]
variable (S) in
/-- Semigroup anti-homomorphism $\rho : S^{\mathrm{op}} \to_{\mathrm{n}*} \mathrm{End}(S)$. -/
def rhoAntiHom : MulOpposite S →ₙ* Function.End S :=
  ⟨fun x ↦ rhoFun x.unop, fun x y ↦ funext fun a ↦ rhoFun_mul a y.unop x.unop⟩
variable (S) in
/-- Definitional equality for `WeakLeftBrace.rhoAntiHom`. -/
theorem rhoAntiHom_def :
    rhoAntiHom S = ⟨fun x ↦ rhoFun x.unop, fun x y ↦ funext fun a ↦ rhoFun_mul a y.unop x.unop⟩ :=
  by rfl
@[simp, grind =] theorem rhoAntiHom_apply (x : MulOpposite S) (a : S) :
    rhoAntiHom S x a = rhoFun x.unop a := by rfl
private lemma idempotent_mul_lambdaFun_of_mul_eq {e q y : S}
    (he : e ∈ InverseSemigroup.idempotents S) (heq : e * q = q) :
    e * lambdaFun q y = lambdaFun q y := by
  have he_add := mem_add_idempotents_iff_mem_mul_idempotents.mpr he
  have he_neg := AddInverseSemigroup.neg_eq_self_of_mem_idempotents he_add
  have he_comm : ∀ x : S, e + x = x + e :=
    AddInverseSemigroup.isAddCliffordSemigroup_iff.mp (isAddCliffordSemigroup S) e
      (AddInverseSemigroup.mem_idempotents_iff.mp he_add)
  have hef : e + AddInverseSemigroup.idem q = AddInverseSemigroup.idem q := by
    rw [idem_eq_mul_star_self, add_eq_mul_of_mem_idempotents he
      (InverseSemigroup.idem_mem_idempotents q), InverseSemigroup.idem_def, ← mul_assoc, heq]
  have he_add_neg_q : e + -q = -q := by
    calc e + -q = (e + AddInverseSemigroup.idem q) + -q := by
          conv_lhs => rw [← AddInverseSemigroup.idem_add_self (-q), idem_neg, ← add_assoc]
      _ = -q := by rw [hef, ← idem_neg, AddInverseSemigroup.idem_add_self]
  have he_mul_neg_q : e * (-q) = -q := by
    rw [mul_neg, heq, AddInverseSemigroup.sub_eq_add_neg, add_assoc, ← he_comm (-q), ← add_assoc,
      AddInverseSemigroup.mem_idempotents_iff.mp he_add, he_add_neg_q]
  calc e * lambdaFun q y
    _ = (-q + e) + q * y := by
      rw [lambdaFun_apply, mul_add, he_mul_neg_q, AddInverseSemigroup.sub_eq_add_neg, he_neg,
        ← mul_assoc, heq]
    _ = lambdaFun q y := by rw [← he_comm (-q), he_add_neg_q, lambdaFun_apply]
variable (S) in
/-- Braid map $r_S(a, b) = (\lambda_a(b), \rho_b(a))$ of a weak left brace $S$. -/
def toBraidSolution : S × S → S × S := fun p ↦ (lambdaFun p.1 p.2, rhoFun p.2 p.1)
variable (S) in
/-- Definitional equality for `WeakLeftBrace.toBraidSolution`. -/
theorem toBraidSolution_def : toBraidSolution S = fun p ↦ (lambdaFun p.1 p.2, rhoFun p.2 p.1) :=
  by rfl
@[simp, grind =] theorem toBraidSolution_apply (a b : S) :
    toBraidSolution S (a, b) = (lambdaFun a b, rhoFun b a) := by rfl
/-- Left component map of `WeakLeftBrace.toBraidSolution`. -/
@[simp, grind =] theorem ybeLeft_toBraidSolution (a : S) :
    YangBaxter.ybeLeft (toBraidSolution S) a = lambdaFun a := by rfl
/-- Right component map of `WeakLeftBrace.toBraidSolution`. -/
@[simp, grind =] theorem ybeRight_toBraidSolution (b : S) :
    YangBaxter.ybeRight (toBraidSolution S) b = rhoFun b := by rfl
/-- **Yang--Baxter theorem**: `WeakLeftBrace.toBraidSolution S` satisfies the braid equation. -/
theorem isYBESolution_toBraidSolution : YangBaxter.IsYBESolution (toBraidSolution S) := by
  rw [YangBaxter.isYBESolution_iff_forall]; intro a b c
  simp only [YangBaxter.map12_apply, YangBaxter.map23_apply, toBraidSolution_apply]
  have h1 : lambdaFun (lambdaFun a b) (lambdaFun (rhoFun b a) c) = lambdaFun a (lambdaFun b c) := by
    rw [← lambdaFun_mul, lambdaFun_mul_rhoFun, lambdaFun_mul]
  have h3 : rhoFun c (rhoFun b a) = rhoFun (rhoFun c b) (rhoFun (lambdaFun b c) a) := by
    rw [← rhoFun_mul, ← lambdaFun_mul_rhoFun b c, rhoFun_mul]
  let x := lambdaFun b c; let y := rhoFun c b; let e := star (lambdaFun a x) * lambdaFun a x
  have he : e ∈ InverseSemigroup.idempotents S :=
    InverseSemigroup.star_mul_self_mem_idempotents (lambdaFun a x)
  have heq : e * rhoFun x a = rhoFun x a := by
    dsimp only [e]
    rw [rhoFun_apply, ← mul_assoc, ← mul_assoc, InverseSemigroup.star_mul_self_mul_star]
  have h2 : rhoFun (lambdaFun (rhoFun b a) c) (lambdaFun a b) = lambdaFun (rhoFun x a) y := by
    calc rhoFun (lambdaFun (rhoFun b a) c) (lambdaFun a b)
      _ = star (lambdaFun a x) * lambdaFun a (x * y) := by
        rw [rhoFun_apply, h1, mul_assoc, ← lambdaFun_mul_right a b c, ← lambdaFun_mul_rhoFun b c]
      _ = lambdaFun (rhoFun x a) y := by
        rw [lambdaFun_mul_right a x y, ← mul_assoc]
        exact idempotent_mul_lambdaFun_of_mul_eq he heq
  exact Prod.ext h1 (Prod.ext h2 h3)
end YangBaxter
end WeakLeftBrace

namespace WeakLeftBraceHom
/-- Intertwining of `WeakLeftBrace.rhoFun` by a `WeakLeftBraceHom`. -/
@[simp, grind =] theorem map_rhoFun {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (f : WeakLeftBraceHom S T) (b a : S) :
    f (WeakLeftBrace.rhoFun b a) = WeakLeftBrace.rhoFun (f b) (f a) := by
  rw [WeakLeftBrace.rhoFun_apply, WeakLeftBrace.rhoFun_apply, f.map_mul, f.map_mul, map_star,
    map_lambdaFun]
end WeakLeftBraceHom

namespace WeakLeftBraceEquiv
/-- Intertwining of `WeakLeftBrace.rhoFun` by a `WeakLeftBraceEquiv`. -/
@[simp, grind =] theorem map_rhoFun {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (e : WeakLeftBraceEquiv S T) (b a : S) :
    e (WeakLeftBrace.rhoFun b a) = WeakLeftBrace.rhoFun (e b) (e a) :=
  e.toWeakLeftBraceHom.map_rhoFun b a
/-- Equivalence of braid solutions induced by a `WeakLeftBraceEquiv`. -/
def solEquiv {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T] (e : WeakLeftBraceEquiv S T) :
    YangBaxter.SolEquiv (WeakLeftBrace.toBraidSolution S) (WeakLeftBrace.toBraidSolution T) where
  toEquiv := e.toEquiv
  map_sol a b := Prod.ext (e.map_lambdaFun a b).symm (e.map_rhoFun b a).symm
@[simp, grind =] theorem solEquiv_apply {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (e : WeakLeftBraceEquiv S T) (a : S) : e.solEquiv a = e a := by rfl
end WeakLeftBraceEquiv

namespace OppositeWeakLeftBrace
@[simp, grind =] theorem val_rhoFun {S : Type*} [WeakLeftBrace S] (y x : OppositeWeakLeftBrace S) :
    (WeakLeftBrace.rhoFun y x).val = star (x.val * y.val - x.val) * (x.val * y.val) := by
  rw [WeakLeftBrace.rhoFun_apply, val_mul, val_mul, val_star, val_lambdaFun, mul_assoc]
end OppositeWeakLeftBrace

namespace WeakLeftBrace
section OppositeBraidAndCompleteRegularity
variable {S : Type*} [WeakLeftBrace S]
variable (S) in
/-- Opposite braid map
$r^{\mathrm{op}}_S(x, y) = (x \cdot y - x,\; (x \cdot y - x)^* \cdot (x \cdot y))$. -/
def toBraidSolutionOp : S × S → S × S :=
  fun p ↦ (p.1 * p.2 - p.1, star (p.1 * p.2 - p.1) * (p.1 * p.2))
variable (S) in
/-- Definitional equality for `WeakLeftBrace.toBraidSolutionOp`. -/
theorem toBraidSolutionOp_def :
    toBraidSolutionOp S = fun p ↦ (p.1 * p.2 - p.1, star (p.1 * p.2 - p.1) * (p.1 * p.2)) := by rfl
@[simp, grind =] theorem toBraidSolutionOp_apply (x y : S) :
    toBraidSolutionOp S (x, y) = (x * y - x, star (x * y - x) * (x * y)) := by rfl
/-- Identification of `toBraidSolutionOp S` with `toBraidSolution (OppositeWeakLeftBrace S)`. -/
theorem toBraidSolutionOp_eq_opposite :
    toBraidSolutionOp S =
      Prod.map (OppositeWeakLeftBrace.equiv S) (OppositeWeakLeftBrace.equiv S) ∘
        toBraidSolution (OppositeWeakLeftBrace S) ∘
          Prod.map (OppositeWeakLeftBrace.equiv S).symm (OppositeWeakLeftBrace.equiv S).symm :=
  funext fun ⟨x, y⟩ ↦ Prod.ext (OppositeWeakLeftBrace.val_lambdaFun ⟨x⟩ ⟨y⟩).symm
    (OppositeWeakLeftBrace.val_rhoFun ⟨y⟩ ⟨x⟩).symm
variable (S) in
/-- Solution equivalence between `toBraidSolution (OppositeWeakLeftBrace S)` and
`toBraidSolutionOp S`. -/
def oppositeBraidSolEquiv :
    YangBaxter.SolEquiv (toBraidSolution (OppositeWeakLeftBrace S)) (toBraidSolutionOp S) where
  toEquiv := OppositeWeakLeftBrace.equiv S
  map_sol x y := Prod.ext (OppositeWeakLeftBrace.val_lambdaFun x y).symm
    (OppositeWeakLeftBrace.val_rhoFun y x).symm
/-- `WeakLeftBrace.toBraidSolutionOp S` satisfies the set-theoretic braid equation. -/
theorem isYBESolution_toBraidSolutionOp : YangBaxter.IsYBESolution (toBraidSolutionOp S) :=
  (oppositeBraidSolEquiv S).isYBESolution_iff.mp isYBESolution_toBraidSolution
/-- Closed-form formula for $(r^{\mathrm{op}}_S \circ r_S)(a, b)$ via $(a \cdot b)^\circ$. -/
theorem toBraidSolutionOp_comp_toBraidSolution_apply (a b : S) :
    (toBraidSolutionOp S ∘ toBraidSolution S) (a, b) =
      (a + AddInverseSemigroup.idem (a * b),
        star (a + AddInverseSemigroup.idem (a * b)) * (a * b)) := by
  simp only [Function.comp_apply, toBraidSolution_apply, toBraidSolutionOp_apply,
    lambdaFun_mul_rhoFun]
  have h1 : a * b - lambdaFun a b = a + AddInverseSemigroup.idem (a * b) := by
    rw [mul_eq_add_lambdaFun a b, AddInverseSemigroup.sub_eq_add_neg, add_assoc,
      ← AddInverseSemigroup.idem_eq_add_neg, ← mul_eq_add_lambdaFun, idem_lambdaFun_eq_idem_mul]
  rw [h1]
/-- Closed-form formula for $(r_S \circ r^{\mathrm{op}}_S)(a, b)$ via $(a \cdot b)^\circ$. -/
theorem toBraidSolution_comp_toBraidSolutionOp_apply (a b : S) :
    (toBraidSolution S ∘ toBraidSolutionOp S) (a, b) =
      (a + AddInverseSemigroup.idem (a * b),
        star (a + AddInverseSemigroup.idem (a * b)) * (a * b)) := by
  have huv : (a * b - a) * (star (a * b - a) * (a * b)) = a * b := by
    simpa only [OppositeWeakLeftBrace.val_mul, OppositeWeakLeftBrace.val_lambdaFun,
      OppositeWeakLeftBrace.val_rhoFun] using
      congrArg OppositeWeakLeftBrace.val (lambdaFun_mul_rhoFun (⟨a⟩ : OppositeWeakLeftBrace S) ⟨b⟩)
  have h1 : lambdaFun (a * b - a) (star (a * b - a) * (a * b)) =
      a + AddInverseSemigroup.idem (a * b) := by
    rw [lambdaFun_apply, huv, AddInverseSemigroup.sub_eq_add_neg,
      AddInverseSemigroup.neg_add_rev, AddInverseSemigroup.neg_neg, add_assoc, ← idem_eq_neg_add]
  simp only [Function.comp_apply, toBraidSolutionOp_apply, toBraidSolution_apply]
  exact Prod.ext h1 (by rw [rhoFun_apply, h1, mul_assoc, huv])
/-- `toBraidSolution` and `toBraidSolutionOp` commute under composition. -/
theorem toBraidSolution_comp_op_comm :
    toBraidSolution S ∘ toBraidSolutionOp S = toBraidSolutionOp S ∘ toBraidSolution S :=
  funext fun ⟨a, b⟩ ↦ (toBraidSolution_comp_toBraidSolutionOp_apply a b).trans
    (toBraidSolutionOp_comp_toBraidSolution_apply a b).symm
/-- First semigroup inverse identity $r_S \circ r^{\mathrm{op}}_S \circ r_S = r_S$. -/
theorem toBraidSolution_comp_op_comp_self :
    toBraidSolution S ∘ toBraidSolutionOp S ∘ toBraidSolution S = toBraidSolution S := by
  funext ⟨a, b⟩
  change ((toBraidSolution S ∘ toBraidSolutionOp S) (toBraidSolution S (a, b))) =
    toBraidSolution S (a, b)
  rw [toBraidSolution_apply, toBraidSolution_comp_toBraidSolutionOp_apply]
  have hfst : lambdaFun a b + AddInverseSemigroup.idem (lambdaFun a b * rhoFun b a) =
      lambdaFun a b := by
    rw [lambdaFun_mul_rhoFun, ← idem_lambdaFun_eq_idem_mul, add_idem_self]
  exact Prod.ext hfst (by rw [hfst, lambdaFun_mul_rhoFun, ← mul_assoc, ← rhoFun_apply])
/-- Second semigroup inverse identity
$r^{\mathrm{op}}_S \circ r_S \circ r^{\mathrm{op}}_S = r^{\mathrm{op}}_S$. -/
theorem op_comp_toBraidSolution_comp_op :
    toBraidSolutionOp S ∘ toBraidSolution S ∘ toBraidSolutionOp S = toBraidSolutionOp S := by
  funext ⟨a, b⟩
  change ((toBraidSolutionOp S ∘ toBraidSolution S) (toBraidSolutionOp S (a, b))) =
    toBraidSolutionOp S (a, b)
  rw [toBraidSolutionOp_apply, toBraidSolutionOp_comp_toBraidSolution_apply]
  have huv : (a * b - a) * (star (a * b - a) * (a * b)) = a * b := by
    simpa only [OppositeWeakLeftBrace.val_mul, OppositeWeakLeftBrace.val_lambdaFun,
      OppositeWeakLeftBrace.val_rhoFun] using
      congrArg OppositeWeakLeftBrace.val (lambdaFun_mul_rhoFun (⟨a⟩ : OppositeWeakLeftBrace S) ⟨b⟩)
  have hidem : AddInverseSemigroup.idem (a * b - a) = AddInverseSemigroup.idem (a * b) := by
    rw [AddInverseSemigroup.sub_eq_add_neg, idem_add, idem_neg,
      AddInverseSemigroup.add_comm_of_idempotent (AddInverseSemigroup.idem_mem_idempotents _)
        (AddInverseSemigroup.idem_mem_idempotents _), idem_add_idem_mul]
  have hfst : (a * b - a) + AddInverseSemigroup.idem ((a * b - a) * (star (a * b - a) * (a * b))) =
      a * b - a := by rw [huv, ← hidem, add_idem_self]
  exact Prod.ext hfst (by rw [hfst, huv])
/-- **Complete regularity**: `toBraidSolution S` belongs to a subgroup of `Function.End (S × S)`. -/
theorem memSubgroup_toBraidSolution :
    Semigroup.MemSubgroup (S := Function.End (S × S)) (toBraidSolution S) :=
  Semigroup.memSubgroup_iff_exists_comm_inverse.mpr
    ⟨toBraidSolutionOp S,
      funext fun p ↦ congr_fun toBraidSolution_comp_op_comp_self p,
      funext fun p ↦ congr_fun op_comp_toBraidSolution_comp_op p,
      toBraidSolution_comp_op_comm⟩
end OppositeBraidAndCompleteRegularity
end WeakLeftBrace

/-! ### 5. Concrete `[Nontrivial]` Non-Dual Brandt Witness and Separation Theorems -/

/-- Five-element Brandt weak left brace $B_2$ on `Fin 5` (`0` = zero, `1, 2` = nonzero orthogonal
idempotents, `3, 4` = mutually inverse off-diagonal elements; additive fibers `{0}`, `{1, 3}`,
`{2, 4}`). -/
@[ext] structure BrandtFiveWeakBrace where
  /-- Underlying `Fin 5` index. -/
  val : Fin 5
  deriving DecidableEq

namespace BrandtFiveWeakBrace
/-- Canonical equivalence between `BrandtFiveWeakBrace` and `Fin 5`. -/
def equiv : BrandtFiveWeakBrace ≃ Fin 5 := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- `Fintype` instance on `BrandtFiveWeakBrace` of cardinality $5$. -/
instance instFintype : Fintype BrandtFiveWeakBrace := Fintype.ofEquiv (Fin 5) equiv.symm
/-- `BrandtFiveWeakBrace` is `[Nontrivial]`. -/
instance instNontrivial : Nontrivial BrandtFiveWeakBrace := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩
/-- Fiberwise $\mathbb{Z}/2\mathbb{Z}$ addition on `Fin 5` for `BrandtFiveWeakBrace`. -/
def addFin : Fin 5 → Fin 5 → Fin 5
  | 1, 1 => 1 | 1, 3 => 3 | 3, 1 => 3 | 3, 3 => 1
  | 2, 2 => 2 | 2, 4 => 4 | 4, 2 => 4 | 4, 4 => 2
  | _, _ => 0
/-- Brandt $B_2$ multiplication on `Fin 5`. -/
def mulFin : Fin 5 → Fin 5 → Fin 5
  | 1, 1 => 1 | 2, 2 => 2 | 1, 3 => 3 | 3, 2 => 3
  | 2, 4 => 4 | 4, 1 => 4 | 3, 4 => 1 | 4, 3 => 2
  | _, _ => 0
/-- Brandt $B_2$ involution on `Fin 5`, swapping $3$ and $4$. -/
def starFin : Fin 5 → Fin 5 | 3 => 4 | 4 => 3 | x => x
/-- `AddInverseSemigroup` structure on `BrandtFiveWeakBrace`. -/
instance instAddInverseSemigroup : AddInverseSemigroup BrandtFiveWeakBrace where
  add x y := ⟨addFin x.val y.val⟩; neg x := x; sub x y := ⟨addFin x.val y.val⟩
  add_assoc x y z := BrandtFiveWeakBrace.ext <|
    (by decide : ∀ a b c : Fin 5, addFin (addFin a b) c = addFin a (addFin b c)) x.val y.val z.val
  sub_eq_add_neg _ _ := rfl; neg_neg _ := rfl
  neg_add_rev x y := BrandtFiveWeakBrace.ext <|
    (by decide : ∀ a b : Fin 5, addFin a b = addFin b a) x.val y.val
  add_neg_add_self x := BrandtFiveWeakBrace.ext <|
    (by decide : ∀ a : Fin 5, addFin (addFin a a) a = a) x.val
  add_comm_of_idempotent {e f} he hf := BrandtFiveWeakBrace.ext <|
    (by decide : ∀ a b : Fin 5, addFin a a = a → addFin b b = b → addFin a b = addFin b a)
      e.val f.val (congrArg val he) (congrArg val hf)
/-- `InverseSemigroup` structure on `BrandtFiveWeakBrace`. -/
instance instInverseSemigroup : InverseSemigroup BrandtFiveWeakBrace where
  mul x y := ⟨mulFin x.val y.val⟩; star x := ⟨starFin x.val⟩
  mul_assoc x y z := BrandtFiveWeakBrace.ext <|
    (by decide : ∀ a b c : Fin 5, mulFin (mulFin a b) c = mulFin a (mulFin b c)) x.val y.val z.val
  star_involutive x := BrandtFiveWeakBrace.ext <|
    (by decide : ∀ a : Fin 5, starFin (starFin a) = a) x.val
  star_mul x y := BrandtFiveWeakBrace.ext <|
    (by decide : ∀ a b : Fin 5, starFin (mulFin a b) = mulFin (starFin b) (starFin a)) x.val y.val
  mul_star_mul_self x := BrandtFiveWeakBrace.ext <|
    (by decide : ∀ a : Fin 5, mulFin (mulFin a (starFin a)) a = a) x.val
  comm_of_idempotent {e f} he hf := BrandtFiveWeakBrace.ext <|
    (by decide : ∀ a b : Fin 5, mulFin a a = a → mulFin b b = b → mulFin a b = mulFin b a)
      e.val f.val (congrArg val he) (congrArg val hf)
/-- `WeakLeftBrace` structure on `BrandtFiveWeakBrace`. -/
instance instWeakLeftBrace : WeakLeftBrace BrandtFiveWeakBrace where
  mul_add a b c := BrandtFiveWeakBrace.ext <|
    (by decide : ∀ x y z : Fin 5,
      mulFin x (addFin y z) = addFin (addFin (mulFin x y) x) (mulFin x z)) a.val b.val c.val
  mul_star_self a := BrandtFiveWeakBrace.ext <|
    (by decide : ∀ x : Fin 5, mulFin x (starFin x) = addFin x x) a.val
/-- `(BrandtFiveWeakBrace, *)` is **not** a Clifford semigroup. -/
theorem not_isCliffordSemigroup : ¬ Semigroup.IsCliffordSemigroup BrandtFiveWeakBrace := by
  intro hC
  have h := congrArg val (hC.mul_star_eq_star_mul (⟨3⟩ : BrandtFiveWeakBrace))
  revert h; decide
private lemma not_memSubgroup_end_of_sq_eq {X : Type*} (f : Function.End X) {u v : X}
    (hsq : f (f u) = f (f v)) (hne : f u ≠ f v) : ¬ Semigroup.MemSubgroup f := by
  intro hmem
  obtain ⟨g, hfgf, -, hcomm⟩ := Semigroup.memSubgroup_iff_exists_comm_inverse.mp hmem
  have hfg2 : f = g * (f * f) := by rw [← mul_assoc, ← hcomm, hfgf]
  exact hne ((congr_fun hfg2 u).trans ((congrArg g hsq).trans (congr_fun hfg2 v).symm))
/-- In `BrandtFiveWeakBrace`, $\lambda_{\langle 3 \rangle}$ does **not** belong to any subgroup of
`Function.End BrandtFiveWeakBrace`. -/
theorem not_memSubgroup_lambdaFun_three :
    ¬ Semigroup.MemSubgroup (S := Function.End BrandtFiveWeakBrace)
        (WeakLeftBrace.lambdaFun (⟨3⟩ : BrandtFiveWeakBrace)) :=
  not_memSubgroup_end_of_sq_eq (WeakLeftBrace.lambdaFun (⟨3⟩ : BrandtFiveWeakBrace))
    (u := ⟨4⟩) (v := ⟨0⟩) (by decide) (by decide)
/-- In `BrandtFiveWeakBrace`, $\rho_{\langle 3 \rangle}$ does **not** belong to any subgroup of
`Function.End BrandtFiveWeakBrace`. -/
theorem not_memSubgroup_rhoFun_three :
    ¬ Semigroup.MemSubgroup (S := Function.End BrandtFiveWeakBrace)
        (WeakLeftBrace.rhoFun (⟨3⟩ : BrandtFiveWeakBrace)) :=
  not_memSubgroup_end_of_sq_eq (WeakLeftBrace.rhoFun (⟨3⟩ : BrandtFiveWeakBrace))
    (u := ⟨4⟩) (v := ⟨0⟩) (by decide) (by decide)
end BrandtFiveWeakBrace

namespace WeakLeftBrace
/-- Nontrivial witness of a non-dual weak left brace (whose multiplication is not Clifford). -/
theorem exists_nontrivial_not_isCliffordSemigroup :
    ∃ (S : Type) (inst : WeakLeftBrace S),
      Nontrivial S ∧ ¬ @Semigroup.IsCliffordSemigroup S inst.toInverseSemigroup :=
  ⟨BrandtFiveWeakBrace, inferInstance, inferInstance, BrandtFiveWeakBrace.not_isCliffordSemigroup⟩
/-- Nontrivial witness of a dual weak left brace with multiple idempotents (not a skew brace). -/
theorem exists_nontrivial_isCliffordSemigroup_multiple_idempotents :
    ∃ (S : Type) (inst : WeakLeftBrace S),
      Nontrivial S ∧ @Semigroup.IsCliffordSemigroup S inst.toInverseSemigroup ∧
        ∃ e₁ e₂ : S, e₁ ≠ e₂ ∧
          e₁ ∈ @InverseSemigroup.idempotents S inst.toSemigroup ∧
          e₂ ∈ @InverseSemigroup.idempotents S inst.toSemigroup := by
  let S := AddTrivialWeakLeftBrace BrandtFiveWeakBrace
  let inst : WeakLeftBrace S :=
    AddTrivialWeakLeftBrace.weakLeftBrace (isAddCliffordSemigroup BrandtFiveWeakBrace)
  refine ⟨S, inst, inferInstance, ?_, ⟨⟨0⟩⟩, ⟨⟨1⟩⟩, by decide, ?_, ?_⟩
  · exact ((Semigroup.isCliffordSemigroup_tfae S).out 1 2 :
      Semigroup.IsCliffordSemigroup S ↔ ∀ x : S, x * star x = star x * x).mpr fun x ↦
      AddTrivialWeakLeftBrace.ext <| by
        change x.val + -x.val = -x.val + x.val
        rw [← AddInverseSemigroup.idem_eq_add_neg, idem_eq_neg_add]
  · exact InverseSemigroup.mem_idempotents_iff.mpr (by decide)
  · exact InverseSemigroup.mem_idempotents_iff.mpr (by decide)
/-- Non-existence witness: `Additive BicyclicMonoid` admits no `WeakLeftBrace` extension. -/
theorem not_exists_weakLeftBrace_additive_bicyclicMonoid :
    ¬ ∃ (inst : WeakLeftBrace (Additive Semigroup.BicyclicMonoid)),
        inst.toAddInverseSemigroup =
          (inferInstance : AddInverseSemigroup (Additive Semigroup.BicyclicMonoid)) := by
  rintro ⟨inst, hEq⟩
  have hC := @isAddCliffordSemigroup (Additive Semigroup.BicyclicMonoid) inst
  rw [hEq] at hC
  exact Semigroup.BicyclicMonoid.not_isCliffordSemigroup
    (AddInverseSemigroup.isAddCliffordSemigroup_additive_iff.mp hC)
end WeakLeftBrace

end PaperLib
