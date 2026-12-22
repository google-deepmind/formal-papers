module

public import PaperLib.Algebra.SkewBrace.Basic
public import PaperLib.GroupTheory.Semigroup.CliffordNormal
public import PaperLib.GroupTheory.Semigroup.RelativeInverse
public import PaperLib.GroupTheory.Semigroup.Stability

/-!
# Weak Braces and Set-Theoretic Yang--Baxter Solutions

This module formalizes **weak braces** (`YangBaxter.WeakBrace`,
Catino--Mazzotta--Miccoli--Stefanelli) and **dual weak braces** (`YangBaxter.DualWeakBrace`,
Catino--Mazzotta--Stefanelli), their core structure theory, canonical and opposite braid solutions,
commuting relative inverse relations, the embedding of skew left braces
(`YangBaxter.SkewLeftBraceAsWeakBrace`), and a Brandt semigroup witness separating weak braces from
dual weak braces.

## Main declarations

- `YangBaxter.WeakBrace`, `YangBaxter.WeakBrace.IsDual`, `YangBaxter.DualWeakBrace`,
  `YangBaxter.WeakBrace.addIdempotents_eq_idempotents`,
  `YangBaxter.WeakBrace.mul_eq_add_of_mem_idempotents`, `YangBaxter.WeakBrace.isAddClifford`,
  `YangBaxter.WeakBrace.add_neg_eq_neg_add`, `YangBaxter.WeakBrace.idempotent_add_comm`,
  `YangBaxter.WeakBrace.idempotent_mul_eq_add`.
- `YangBaxter.WeakBrace.lambdaFun`, `YangBaxter.WeakBrace.lambdaFun_add`,
  `YangBaxter.WeakBrace.lambdaFun_neg`, `YangBaxter.WeakBrace.add_lambdaFun`,
  `YangBaxter.WeakBrace.lambdaFun_mul`, `YangBaxter.WeakBrace.rhoFun`,
  `YangBaxter.WeakBrace.rhoFun_eq_star_add_mul`, `YangBaxter.WeakBrace.lambdaFun_mul_rhoFun`,
  `YangBaxter.WeakBrace.lambdaFun_mul_right`, `YangBaxter.WeakBrace.rhoFun_mul`.
- `YangBaxter.WeakBrace.toBraidSolution`, `YangBaxter.WeakBrace.isYBESolution_toBraidSolution`,
  `YangBaxter.WeakBrace.AddOp`, `YangBaxter.WeakBrace.toBraidSolutionOp`,
  `YangBaxter.WeakBrace.isYBESolution_toBraidSolutionOp`,
  `YangBaxter.WeakBrace.toBraidSolutionOp_comp_toBraidSolution`,
  `YangBaxter.WeakBrace.toBraidSolution_comp_toBraidSolutionOp`,
  `YangBaxter.WeakBrace.toBraidSolution_comp_op_eq`,
  `YangBaxter.WeakBrace.toBraidSolution_comp_op_comp_self`,
  `YangBaxter.WeakBrace.op_comp_toBraidSolution_comp_op`,
  `YangBaxter.WeakBrace.isRelInv_toBraidSolution_toBraidSolutionOp`,
  `YangBaxter.WeakBrace.hasRelInv_toBraidSolution`.
- `YangBaxter.SkewLeftBraceAsWeakBrace`, `YangBaxter.WeakBrace.exists_not_isDual`.

## References

* Marzia Mazzotta, Paola Stefanelli, Magdalena Wiertel, *Quasi racks, quasi bijective and quasi
  non-degenerate set-theoretic solutions of the Yang-Baxter equation*, arXiv:2512.04215 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace YangBaxter

/-! ### 1. Weak Braces and Dual Weak Braces -/

section WeakBraceDefs

/-- A **weak brace** is a type $S$ carrying both an additive inverse semigroup $(S, +)$ and a
multiplicative inverse semigroup $(S, \cdot)$ satisfying $x \cdot (y + z) = x \cdot y + (-x) +
x \cdot z$ and $x \cdot x^* = -x + x$. -/
class WeakBrace (S : Type*) extends AddInverseSemigroup S, InverseSemigroup S where
  /-- Left weak distributivity: $x \cdot (y + z) = x \cdot y + (-x) + x \cdot z$. -/
  mul_add : ∀ x y z : S, x * (y + z) = x * y + (-x) + x * z
  /-- Compatibility of additive and multiplicative idempotents: $x \cdot x^* = -x + x$. -/
  mul_star_eq_neg_add : ∀ x : S, x * star x = -x + x

/-- A weak brace $S$ is **dual** if its multiplicative inverse semigroup is Clifford. -/
@[expose] def WeakBrace.IsDual (S : Type*) [WeakBrace S] : Prop :=
  Semigroup.IsCliffordSemigroup S

lemma WeakBrace.isDual_def (S : Type*) [WeakBrace S] :
    WeakBrace.IsDual S = Semigroup.IsCliffordSemigroup S := rfl

@[simp, grind =] theorem WeakBrace.isDual_iff (S : Type*) [WeakBrace S] :
    WeakBrace.IsDual S ↔ Semigroup.IsCliffordSemigroup S := Iff.rfl

/-- A weak brace $S$ is dual if and only if $x \cdot x^* = x^* \cdot x$ for every $x \in S$. -/
theorem WeakBrace.isDual_iff_mul_star_eq_star_mul (S : Type*) [WeakBrace S] :
    WeakBrace.IsDual S ↔ ∀ x : S, x * star x = star x * x :=
  (Semigroup.isCliffordSemigroup_tfae S).out 1 2

/-- A **dual weak brace** is a weak brace whose multiplicative inverse semigroup is Clifford. -/
class DualWeakBrace (S : Type*) extends WeakBrace S where
  /-- The multiplicative inverse semigroup is Clifford (all idempotents are central). -/
  isClifford_mul : Semigroup.IsCliffordSemigroup S

/-- Every `DualWeakBrace` satisfies `WeakBrace.IsDual`. -/
theorem DualWeakBrace.isDual (S : Type*) [DualWeakBrace S] : WeakBrace.IsDual S :=
  DualWeakBrace.isClifford_mul

/-- Promote a weak brace satisfying `WeakBrace.IsDual` to a `DualWeakBrace` instance. -/
@[expose, instance_reducible]
def WeakBrace.IsDual.toDualWeakBrace {S : Type*} [WeakBrace S] (h : WeakBrace.IsDual S) :
    DualWeakBrace S where isClifford_mul := h
end WeakBraceDefs

/-! ### 2. Core Structure Theorems for Weak Braces -/

section WeakBraceStructure
namespace WeakBrace
variable {S : Type*} [WeakBrace S]

/-- In any weak brace $S$, additive and multiplicative idempotents coincide: $E_+(S) = E(S)$. -/
theorem addIdempotents_eq_idempotents :
    AddInverseSemigroup.idempotents S = InverseSemigroup.idempotents S := by
  ext e; refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · have hmul : e * star e = e := by
      rw [WeakBrace.mul_star_eq_neg_add,
        AddInverseSemigroup.neg_eq_self_of_mem_idempotents he,
        AddInverseSemigroup.mem_idempotents_iff.mp he]
    exact hmul ▸ InverseSemigroup.mul_star_self_mem_idempotents e
  · have hadd : -e + e = e := by
      rw [← WeakBrace.mul_star_eq_neg_add, InverseSemigroup.star_eq_self_of_mem_idempotents he,
        InverseSemigroup.mem_idempotents_iff.mp he]
    exact hadd ▸ AddInverseSemigroup.neg_add_mem_idempotents e

/-- An element of a weak brace is additively idempotent iff it is multiplicatively idempotent. -/
theorem mem_addIdempotents_iff_mem_idempotents {e : S} :
    e ∈ AddInverseSemigroup.idempotents S ↔ e ∈ InverseSemigroup.idempotents S := by
  rw [addIdempotents_eq_idempotents]

/-- Every idempotent in a weak brace satisfies $-e = e$. -/
theorem neg_eq_self_of_mem_idempotents {e : S} (he : e ∈ InverseSemigroup.idempotents S) :
    -e = e :=
  AddInverseSemigroup.neg_eq_self_of_mem_idempotents
    (mem_addIdempotents_iff_mem_idempotents.mpr he)

/-- Every idempotent in a weak brace satisfies $e + e = e$. -/
theorem add_self_of_mem_idempotents {e : S} (he : e ∈ InverseSemigroup.idempotents S) : e + e = e :=
  AddInverseSemigroup.mem_idempotents_iff.mp (mem_addIdempotents_iff_mem_idempotents.mpr he)

/-- The sum of two idempotents in a weak brace is an idempotent. -/
theorem add_mem_idempotents {e f : S} (he : e ∈ InverseSemigroup.idempotents S)
    (hf : f ∈ InverseSemigroup.idempotents S) : e + f ∈ InverseSemigroup.idempotents S :=
  mem_addIdempotents_iff_mem_idempotents.mp <| AddInverseSemigroup.add_mem_idempotents
    (mem_addIdempotents_iff_mem_idempotents.mpr he) (mem_addIdempotents_iff_mem_idempotents.mpr hf)

/-- In any weak brace, $-x + x \in E(S)$. -/
theorem neg_add_mem_idempotents (x : S) : -x + x ∈ InverseSemigroup.idempotents S :=
  mem_addIdempotents_iff_mem_idempotents.mp (AddInverseSemigroup.neg_add_mem_idempotents x)

/-- In any weak brace, $x + (-x) \in E(S)$. -/
theorem add_neg_mem_idempotents (x : S) : x + -x ∈ InverseSemigroup.idempotents S :=
  mem_addIdempotents_iff_mem_idempotents.mp (AddInverseSemigroup.add_neg_mem_idempotents x)

/-- Multiplication and addition coincide on idempotents: $e \cdot f = e + f$ for $e, f \in E(S)$. -/
theorem mul_eq_add_of_mem_idempotents {e f : S}
    (he : e ∈ InverseSemigroup.idempotents S) (hf : f ∈ InverseSemigroup.idempotents S) :
    e * f = e + f := by
  have he_add := add_self_of_mem_idempotents he; have hf_add := add_self_of_mem_idempotents hf
  have he_neg := neg_eq_self_of_mem_idempotents he; have hf_neg := neg_eq_self_of_mem_idempotents hf
  have hef_add := add_self_of_mem_idempotents (InverseSemigroup.mul_mem_idempotents he hf)
  have hg := add_mem_idempotents he hf
  have hleft : e + e * f = e * f := by
    calc e + e * f = e + (e * f + e * f) := by rw [hef_add]
      _ = e * f + (-e) + e * f := by
          rw [← add_assoc, AddInverseSemigroup.add_comm_of_idempotent he_add hef_add, he_neg]
      _ = e * f := by rw [← WeakBrace.mul_add, hf_add]
  have hright : f + e * f = e * f := by
    have hcomm := InverseSemigroup.comm_of_idempotent he hf
    rw [hcomm]
    calc f + f * e = f + (f * e + f * e) := by rw [← hcomm, hef_add]
      _ = f * e + (-f) + f * e := by
          rw [← add_assoc, AddInverseSemigroup.add_comm_of_idempotent hf_add (hcomm ▸ hef_add),
            hf_neg]
      _ = f * e := by rw [← WeakBrace.mul_add, he_add]
  have hge : (e + f) * e = e * f := by
    rw [InverseSemigroup.comm_of_idempotent hg he, WeakBrace.mul_add,
      InverseSemigroup.mem_idempotents_iff.mp he, he_neg, he_add, hleft]
  have hgf : (e + f) * f = e * f := by
    rw [InverseSemigroup.comm_of_idempotent hg hf,
      AddInverseSemigroup.add_comm_of_idempotent he_add hf_add, WeakBrace.mul_add,
      InverseSemigroup.mem_idempotents_iff.mp hf, hf_neg, hf_add,
      InverseSemigroup.comm_of_idempotent hf he, hright]
  calc e * f = (e + f) + (e * f + e * f) := by rw [hef_add, add_assoc, hright, hleft]
    _ = e * f + -(e + f) + e * f := by
      rw [← add_assoc,
        AddInverseSemigroup.add_comm_of_idempotent (add_self_of_mem_idempotents hg) hef_add,
        neg_eq_self_of_mem_idempotents hg]
    _ = (e + f) * (e + f) := by rw [WeakBrace.mul_add, hge, hgf]
    _ = e + f := InverseSemigroup.mem_idempotents_iff.mp hg

private lemma add_neg_eq_neg_add_add_self (a : S) : a + -a = (-a + a) + (a + -a) := by
  set e : S := -a + a
  have he_mul : a * star a = e := WeakBrace.mul_star_eq_neg_add a
  have he : e ∈ InverseSemigroup.idempotents S :=
    he_mul ▸ InverseSemigroup.mul_star_self_mem_idempotents a
  have he_add := add_self_of_mem_idempotents he; have he_neg := neg_eq_self_of_mem_idempotents he
  have he_idem : e * e = e := InverseSemigroup.mem_idempotents_iff.mp he
  have he_mul_a : e * a = a := by rw [← he_mul, InverseSemigroup.mul_star_mul_self]
  set u : S := e * (-a)
  have he_add_u : e + u = u := by
    calc e + u = e * e + (-e) + e * (-a) := by rw [he_idem, he_neg, he_add]
      _ = u := by rw [← WeakBrace.mul_add, AddInverseSemigroup.neg_add_add_self]
  have ha_add_u : a + u = e + (a + -a) := by
    calc a + u = a + (e + u) := by rw [he_add_u]
      _ = e * a + (-e) + e * (-a) := by rw [← add_assoc, he_mul_a, he_neg]
      _ = e + (a + -a) := by
        rw [← WeakBrace.mul_add, mul_eq_add_of_mem_idempotents he (add_neg_mem_idempotents a)]
  have ha_add_u' : a + u = (a + -a) + e :=
    ha_add_u.trans (AddInverseSemigroup.add_comm_of_idempotent he_add
      (AddInverseSemigroup.add_neg_mem_idempotents a))
  have hu_e_a : u + e + a = e := by
    calc u + e + a = e * (-a) + (-e) + e * a := by rw [he_neg, he_mul_a]
      _ = e := by rw [← WeakBrace.mul_add, he_idem]
  have h1 : a + u + a = a := by
    calc a + u + a = ((a + -a) + (e + e)) + a := by rw [ha_add_u', he_add]
      _ = (a + u) + e + a := by rw [← add_assoc (a + -a) e e, ← ha_add_u']
      _ = a + (u + e + a) := by simp only [add_assoc]
      _ = a := by rw [hu_e_a, ← add_assoc, AddInverseSemigroup.add_neg_add_self]
  have h2 : u + a + u = u := by
    have hna : -a + (a + -a) = -a := by rw [← add_assoc, AddInverseSemigroup.neg_add_add_self]
    calc u + a + u = u + ((e + e) + (a + -a)) := by rw [add_assoc, ha_add_u, he_add]
      _ = (u + -e) + (e + (a + -a)) := by rw [he_neg]; simp only [add_assoc]
      _ = e * (-a) + (-e) + e * (a + -a) := by
        rw [mul_eq_add_of_mem_idempotents he (add_neg_mem_idempotents a)]
      _ = u := by rw [← WeakBrace.mul_add, hna]
  rwa [AddInverseSemigroup.eq_neg_of_addInverse h1 h2] at ha_add_u

/-- In every weak brace, $a + (-a) = -a + a$ for all $a \in S$. -/
theorem add_neg_eq_neg_add (a : S) : a + -a = -a + a := by
  have h1 := add_neg_eq_neg_add_add_self a
  have h2 := add_neg_eq_neg_add_add_self (-a)
  rw [AddInverseSemigroup.neg_neg] at h2
  rw [h1, AddInverseSemigroup.add_comm_of_idempotent
    (AddInverseSemigroup.neg_add_mem_idempotents a)
    (AddInverseSemigroup.add_neg_mem_idempotents a), ← h2]

/-- Every weak brace has a Clifford additive inverse semigroup $(S, +)$. -/
theorem isAddClifford : AddInverseSemigroup.IsAddCliffordSemigroup S :=
  (AddInverseSemigroup.isAddCliffordSemigroup_iff_add_neg_eq_neg_add S).mpr add_neg_eq_neg_add

/-- Every idempotent in a weak brace is additively central: $e + x = x + e$. -/
theorem idempotent_add_comm {e : S} (he : e ∈ InverseSemigroup.idempotents S) (x : S) :
    e + x = x + e := isAddClifford e (add_self_of_mem_idempotents he) x

/-- In any weak brace, $(-x + x) + x = x$. -/
theorem add_neg_add_left (x : S) : (-x + x) + x = x := by
  rw [← add_neg_eq_neg_add, AddInverseSemigroup.add_neg_add_self]

/-- Left multiplication by an idempotent coincides with left addition: $e \cdot x = e + x$. -/
theorem idempotent_mul_eq_add {e : S} (he : e ∈ InverseSemigroup.idempotents S) (x : S) :
    e * x = e + x := by
  set u : S := e + x; set f : S := -x + x
  have hf_eq : x * star x = f := WeakBrace.mul_star_eq_neg_add x
  have hf : f ∈ InverseSemigroup.idempotents S :=
    hf_eq ▸ InverseSemigroup.mul_star_self_mem_idempotents x
  have he_add := add_self_of_mem_idempotents he; have he_neg := neg_eq_self_of_mem_idempotents he
  have he_idem : e * e = e := InverseSemigroup.mem_idempotents_iff.mp he
  have hu_idem : u * star u = e * f := by
    calc u * star u = (-x + e) + x := by
          rw [WeakBrace.mul_star_eq_neg_add, AddInverseSemigroup.neg_add_rev, he_neg, add_assoc,
            ← add_assoc e e x, he_add, ← add_assoc]
      _ = e * f := by
          rw [← idempotent_add_comm he (-x), add_assoc, mul_eq_add_of_mem_idempotents he hf]
  have he_mul_u : e * u = u := by
    calc e * u = (e * (e * f)) * u := by
          rw [← hu_idem, mul_assoc, InverseSemigroup.mul_star_mul_self]
      _ = u := by rw [← mul_assoc, he_idem, ← hu_idem, InverseSemigroup.mul_star_mul_self]
  have he_add_ex : e + e * x = u := by
    calc e + e * x = e * e + (-e) + e * x := by rw [he_idem, he_neg, he_add]
      _ = u := by rw [← WeakBrace.mul_add, he_mul_u]
  have hex_idem : -(e * x) + e * x = e + f := by
    calc -(e * x) + e * x = e * (x * star x) * star e := by
          rw [← WeakBrace.mul_star_eq_neg_add, star_mul]; simp only [mul_assoc]
      _ = (e * e) * f := by
          rw [hf_eq, InverseSemigroup.star_eq_self_of_mem_idempotents he, mul_assoc,
            InverseSemigroup.comm_of_idempotent hf he, ← mul_assoc]
      _ = e + f := by rw [he_idem, mul_eq_add_of_mem_idempotents he hf]
  calc e * x = ((e + e) + f) + e * x := by rw [he_add, ← hex_idem, add_neg_add_left]
    _ = e + ((-(e * x) + e * x) + e * x) := by rw [hex_idem]; simp only [add_assoc]
    _ = e + x := by rw [add_neg_add_left, he_add_ex]

end WeakBrace
end WeakBraceStructure

/-! ### 3. Maps $\lambda$ and $\rho$, Opposite Weak Brace, and Yang--Baxter Solutions -/

section WeakBraceYBE
namespace WeakBrace
variable {S : Type*} [WeakBrace S]

/-- The left map $\lambda_x(y) = -x + x \cdot y$ of a weak brace $S$. -/
@[expose] def lambdaFun (x y : S) : S := -x + x * y

lemma lambdaFun_def (x : S) : lambdaFun x = fun y ↦ -x + x * y := rfl

@[simp, grind =] lemma lambdaFun_apply (x y : S) : lambdaFun x y = -x + x * y := rfl

/-- Alternative multiplicative formula $\lambda_x(y) = x \cdot (x^* + y)$. -/
theorem lambdaFun_eq_mul_star_add (x y : S) : lambdaFun x y = x * (star x + y) := by
  rw [WeakBrace.mul_add, WeakBrace.mul_star_eq_neg_add,
    AddInverseSemigroup.neg_add_add_self, lambdaFun_apply]

/-- For each $x \in S$, `WeakBrace.lambdaFun x` is an additive endomorphism of $(S, +)$. -/
theorem lambdaFun_add (x y z : S) : lambdaFun x (y + z) = lambdaFun x y + lambdaFun x z := by
  simp only [lambdaFun_apply, WeakBrace.mul_add, add_assoc]

/-- For each $x \in S$, `WeakBrace.lambdaFun x` preserves negation. -/
theorem lambdaFun_neg (x y : S) : lambdaFun x (-y) = -lambdaFun x y :=
  AddInverseSemigroup.eq_neg_of_addInverse
    (by rw [← lambdaFun_add, ← lambdaFun_add, AddInverseSemigroup.add_neg_add_self])
    (by rw [← lambdaFun_add, ← lambdaFun_add, AddInverseSemigroup.neg_add_add_self])

/-- Fundamental additive-multiplicative identity $x + \lambda_x(y) = x \cdot y$. -/
theorem add_lambdaFun (x y : S) : x + lambdaFun x y = x * y := by
  calc x + lambdaFun x y = (x * star x) * (x * y) := by
        rw [lambdaFun_apply, ← add_assoc, add_neg_eq_neg_add, ← WeakBrace.mul_star_eq_neg_add,
          idempotent_mul_eq_add (InverseSemigroup.mul_star_self_mem_idempotents x)]
    _ = x * y := by rw [← mul_assoc, InverseSemigroup.mul_star_mul_self]

/-- Image of $-y + y$ under $\lambda_x$: $\lambda_x(-y + y) = -(x \cdot y) + x \cdot y$. -/
theorem lambdaFun_neg_add_self (x y : S) : lambdaFun x (-y + y) = -(x * y) + x * y := by
  have hg : lambdaFun x (-y + y) ∈ InverseSemigroup.idempotents S :=
    mem_addIdempotents_iff_mem_idempotents.mp <| AddInverseSemigroup.mem_idempotents_iff.mpr <|
      by rw [← lambdaFun_add, AddInverseSemigroup.mem_idempotents_iff.mp
        (AddInverseSemigroup.neg_add_mem_idempotents y)]
  have hgx_idem : lambdaFun x (-y + y) + (-x + x) = lambdaFun x (-y + y) := by
    rw [idempotent_add_comm hg (-x + x), lambdaFun_apply, ← add_assoc,
      AddInverseSemigroup.neg_add_add_self]
  have hgx : lambdaFun x (-y + y) * x = (x * y) * star y := by
    calc lambdaFun x (-y + y) * x = x + lambdaFun x (-y + y) :=
          (idempotent_mul_eq_add hg x).trans (idempotent_add_comm hg x)
      _ = (x * y) * star y := by rw [add_lambdaFun, ← WeakBrace.mul_star_eq_neg_add, ← mul_assoc]
  calc lambdaFun x (-y + y) = lambdaFun x (-y + y) + (-x + x) := hgx_idem.symm
    _ = lambdaFun x (-y + y) + x * star x := by rw [WeakBrace.mul_star_eq_neg_add x]
    _ = (lambdaFun x (-y + y) * x) * star x := by
        rw [← mul_eq_add_of_mem_idempotents hg (InverseSemigroup.mul_star_self_mem_idempotents x),
          mul_assoc]
    _ = -(x * y) + x * y := by rw [hgx, mul_assoc, ← star_mul, WeakBrace.mul_star_eq_neg_add]

/-- In any weak brace, $\lambda_x(y) \cdot (\lambda_x(y))^* = (x \cdot y) \cdot (x \cdot y)^*$. -/
theorem lambdaFun_mul_star_self (x y : S) :
    lambdaFun x y * star (lambdaFun x y) = (x * y) * star (x * y) := by
  rw [WeakBrace.mul_star_eq_neg_add, WeakBrace.mul_star_eq_neg_add, ← lambdaFun_neg,
    ← lambdaFun_add, lambdaFun_neg_add_self]

/-- Homomorphism law for `WeakBrace.lambdaFun`:
$\lambda_{x \cdot y}(z) = \lambda_x(\lambda_y(z))$. -/
theorem lambdaFun_mul (x y z : S) : lambdaFun (x * y) z = lambdaFun x (lambdaFun y z) := by
  have h1 : x * (y * z) = x * y + lambdaFun x (lambdaFun y z) := by
    calc x * (y * z) = x * y + (-x) + x * lambdaFun y z := by
          rw [← add_lambdaFun y z, WeakBrace.mul_add]
      _ = x * y + lambdaFun x (lambdaFun y z) := by rw [add_assoc]; rfl
  have h2 : (-y + y) + lambdaFun y z = lambdaFun y z := by
    rw [lambdaFun_apply, ← add_assoc, AddInverseSemigroup.neg_add_add_self]
  calc lambdaFun (x * y) z = lambdaFun x (-y + y) + lambdaFun x (lambdaFun y z) := by
        rw [lambdaFun_apply, mul_assoc, h1, ← add_assoc, lambdaFun_neg_add_self]
    _ = lambdaFun x (lambdaFun y z) := by rw [← lambdaFun_add, h2]

/-- The right map $\rho_y(x) = (\lambda_x(y))^* \cdot x \cdot y$ of a weak brace $S$. -/
@[expose] def rhoFun (y x : S) : S := star (lambdaFun x y) * x * y

lemma rhoFun_def (y : S) : rhoFun y = fun x ↦ star (lambdaFun x y) * x * y := rfl

@[grind =] lemma rhoFun_apply (y x : S) : rhoFun y x = star (lambdaFun x y) * x * y := rfl

/-- Alternative formula $\rho_y(x) = (x^* + y)^* \cdot y$ in any weak brace. -/
theorem rhoFun_eq_star_add_mul (x y : S) : rhoFun y x = star (star x + y) * y := by
  have hsx : star x * x = -star x + star x := by
    simpa only [star_star] using WeakBrace.mul_star_eq_neg_add (star x)
  have h_abs : (star x * x) * (star x + y) = star x + y := by
    rw [idempotent_mul_eq_add (InverseSemigroup.star_mul_self_mem_idempotents x), hsx,
      ← add_assoc, add_neg_add_left]
  have h_star : star (star x + y) * (star x * x) = star (star x + y) := by
    have h := congrArg star h_abs
    rwa [star_mul, InverseSemigroup.star_eq_self_of_mem_idempotents
      (InverseSemigroup.star_mul_self_mem_idempotents x)] at h
  calc rhoFun y x = (star (star x + y) * (star x * x)) * y := by
        rw [rhoFun_apply, lambdaFun_eq_mul_star_add]; simp only [star_mul, mul_assoc]
    _ = star (star x + y) * y := by rw [h_star]

/-- Factorization identity $\lambda_x(y) \cdot \rho_y(x) = x \cdot y$ in any weak brace. -/
theorem lambdaFun_mul_rhoFun (x y : S) : lambdaFun x y * rhoFun y x = x * y := by
  calc lambdaFun x y * rhoFun y x = (lambdaFun x y * star (lambdaFun x y)) * (x * y) := by
        simp only [rhoFun_apply, mul_assoc]
    _ = x * y := by rw [lambdaFun_mul_star_self, InverseSemigroup.mul_star_mul_self]

/-- Right-multiplicative interaction law
$\lambda_a(b \cdot c) = \lambda_a(b) \cdot \lambda_{\rho_b(a)}(c)$. -/
theorem lambdaFun_mul_right (a b c : S) :
    lambdaFun a (b * c) = lambdaFun a b * lambdaFun (rhoFun b a) c := by
  set u : S := lambdaFun a b; set v : S := lambdaFun (rhoFun b a) c
  have hu_abs : (u + -u) + u * v = u * v := by
    rw [add_neg_eq_neg_add, ← WeakBrace.mul_star_eq_neg_add,
      ← idempotent_mul_eq_add (InverseSemigroup.mul_star_self_mem_idempotents u),
      ← mul_assoc, InverseSemigroup.mul_star_mul_self]
  have ha_abs : (-a + a) + u * v = u * v := by
    have hau : (-a + a) + u = u := by
      change (-a + a) + (-a + a * b) = -a + a * b
      rw [← add_assoc, AddInverseSemigroup.neg_add_add_self]
    calc (-a + a) + u * v = (a * star a) * (u * v) := by
          rw [← WeakBrace.mul_star_eq_neg_add,
            ← idempotent_mul_eq_add (InverseSemigroup.mul_star_self_mem_idempotents a)]
      _ = ((a * star a) * u) * v := (mul_assoc _ u v).symm
      _ = u * v := by
          rw [idempotent_mul_eq_add (InverseSemigroup.mul_star_self_mem_idempotents a),
            WeakBrace.mul_star_eq_neg_add, hau]
  have h1 : a * (b * c) = a + u * v := by
    calc a * (b * c) = (u * rhoFun b a) * c := by rw [← mul_assoc, lambdaFun_mul_rhoFun]
      _ = u * (rhoFun b a + v) := by rw [mul_assoc, add_lambdaFun]
      _ = (a + u) + (-u) + u * v := by
          rw [WeakBrace.mul_add, lambdaFun_mul_rhoFun, add_lambdaFun]
      _ = a + u * v := by rw [add_assoc a u (-u), add_assoc a (u + -u) (u * v), hu_abs]
  rw [lambdaFun_apply, h1, ← add_assoc, ha_abs]

/-- Anti-homomorphism law for `WeakBrace.rhoFun`: $\rho_{b \cdot c}(a) = \rho_c(\rho_b(a))$. -/
theorem rhoFun_mul (b c a : S) : rhoFun (b * c) a = rhoFun c (rhoFun b a) := by
  calc rhoFun (b * c) a = star (lambdaFun a b * lambdaFun (rhoFun b a) c) * a * (b * c) := by
        rw [rhoFun_apply, lambdaFun_mul_right]
    _ = rhoFun c (rhoFun b a) := by simp only [rhoFun_apply, star_mul, mul_assoc]

variable (S) in
/-- The canonical set-theoretic Yang--Baxter (braid) map
$r_S(a, b) = (\lambda_a(b), \rho_b(a))$ associated to a weak brace $S$. -/
@[expose] def toBraidSolution (p : S × S) : S × S := (lambdaFun p.1 p.2, rhoFun p.2 p.1)

variable (S) in
lemma toBraidSolution_def : toBraidSolution S = fun p ↦ (lambdaFun p.1 p.2, rhoFun p.2 p.1) := rfl

@[simp, grind =] lemma toBraidSolution_apply (a b : S) :
    toBraidSolution S (a, b) = (lambdaFun a b, rhoFun b a) := rfl

/-- The left component map of `WeakBrace.toBraidSolution` is `WeakBrace.lambdaFun`. -/
@[grind =] theorem ybeLeft_toBraidSolution (a : S) : ybeLeft (toBraidSolution S) a = lambdaFun a :=
  rfl

/-- The right component map of `WeakBrace.toBraidSolution` is `WeakBrace.rhoFun`. -/
@[grind =] theorem ybeRight_toBraidSolution (b : S) : ybeRight (toBraidSolution S) b = rhoFun b :=
  rfl

private lemma idempotent_mul_lambdaFun_of_mul_eq {e v : S}
    (he : e ∈ InverseSemigroup.idempotents S) (hev : e * v = v) (w : S) :
    e * lambdaFun v w = lambdaFun v w := by
  have hneg : e + -v = -v := by
    calc e + -v = -v + -e := by rw [idempotent_add_comm he (-v), neg_eq_self_of_mem_idempotents he]
      _ = -v := by rw [← AddInverseSemigroup.neg_add_rev, ← idempotent_mul_eq_add he, hev]
  rw [idempotent_mul_eq_add he, lambdaFun_apply, ← add_assoc, hneg]

/-- For every weak brace $S$, `WeakBrace.toBraidSolution S` satisfies the set-theoretic
Yang--Baxter (braid) equation. -/
theorem isYBESolution_toBraidSolution : IsYBESolution (toBraidSolution S) := by
  rw [isYBESolution_iff_forall]; intro a b c
  simp only [map12_apply, map23_apply, toBraidSolution_apply]
  have h1 : lambdaFun (lambdaFun a b) (lambdaFun (rhoFun b a) c) =
      lambdaFun a (lambdaFun b c) := by
    rw [← lambdaFun_mul, lambdaFun_mul_rhoFun, lambdaFun_mul]
  have h3 : rhoFun c (rhoFun b a) = rhoFun (rhoFun c b) (rhoFun (lambdaFun b c) a) := by
    rw [← rhoFun_mul, ← lambdaFun_mul_rhoFun b c, rhoFun_mul]
  have h2 : rhoFun (lambdaFun (rhoFun b a) c) (lambdaFun a b) =
      lambdaFun (rhoFun (lambdaFun b c) a) (rhoFun c b) := by
    set u : S := lambdaFun a (lambdaFun b c)
    have heu : (star u * u) * rhoFun (lambdaFun b c) a = rhoFun (lambdaFun b c) a := by
      rw [rhoFun_apply, ← mul_assoc, ← mul_assoc, InverseSemigroup.star_mul_self_mul_star]
    calc rhoFun (lambdaFun (rhoFun b a) c) (lambdaFun a b)
        = (star u * u) * lambdaFun (rhoFun (lambdaFun b c) a) (rhoFun c b) := by
          rw [rhoFun_apply, mul_assoc, h1, ← lambdaFun_mul_right, ← lambdaFun_mul_rhoFun b c,
            lambdaFun_mul_right, ← mul_assoc]
      _ = lambdaFun (rhoFun (lambdaFun b c) a) (rhoFun c b) :=
          idempotent_mul_lambdaFun_of_mul_eq (InverseSemigroup.star_mul_self_mem_idempotents u)
            heu (rhoFun c b)
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- The **opposite weak brace** $S^{\mathrm{op}}$, with reversed addition $x +_{\mathrm{op}} y =
y + x$ and unchanged multiplication, star, and negation. -/
@[ext] structure AddOp (S : Type*) where
  /-- The underlying element of $S$. -/
  val : S

namespace AddOp
/-- Wrap an element of `T` into `WeakBrace.AddOp T`. -/
@[expose] def of {T : Type*} (x : T) : AddOp T := ⟨x⟩

lemma of_def {T : Type*} (x : T) : of x = ⟨x⟩ := rfl

@[simp, grind =] lemma val_of {T : Type*} (x : T) : (of x).val = x := rfl

@[simp, grind =] lemma of_val {T : Type*} (x : AddOp T) : of x.val = x := rfl

/-- Canonical equivalence between `WeakBrace.AddOp T` and `T`. -/
@[expose] def equiv (T : Type*) : AddOp T ≃ T := ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma equiv_def (T : Type*) : equiv T = ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma equiv_apply {T : Type*} (x : AddOp T) : equiv T x = x.val := rfl

@[simp, grind =] lemma equiv_symm_apply {T : Type*} (x : T) : (equiv T).symm x = of x := rfl

/-- Opposite additive inverse semigroup structure on `AddOp T`. -/
instance instAddInverseSemigroup {T : Type*} [AddInverseSemigroup T] :
    AddInverseSemigroup (AddOp T) where
  add x y := ⟨y.val + x.val⟩
  add_assoc x y z := AddOp.ext (add_assoc z.val y.val x.val).symm
  neg x := ⟨-x.val⟩; sub x y := ⟨-y.val + x.val⟩
  sub_eq_add_neg _ _ := rfl
  neg_neg x := AddOp.ext (AddInverseSemigroup.neg_neg x.val)
  neg_add_rev x y := AddOp.ext (AddInverseSemigroup.neg_add_rev y.val x.val)
  add_neg_add_self x := AddOp.ext <| by
    change x.val + (-x.val + x.val) = x.val; rw [← add_assoc, AddInverseSemigroup.add_neg_add_self]
  add_comm_of_idempotent he hf := AddOp.ext <|
    AddInverseSemigroup.add_comm_of_idempotent (congrArg val hf) (congrArg val he)

/-- Multiplicative inverse semigroup structure on `AddOp T` inherited from `T`. -/
instance instInverseSemigroup {T : Type*} [InverseSemigroup T] :
    InverseSemigroup (AddOp T) where
  mul x y := ⟨x.val * y.val⟩; mul_assoc x y z := AddOp.ext (mul_assoc x.val y.val z.val)
  star x := ⟨star x.val⟩; star_involutive x := AddOp.ext (star_star x.val)
  star_mul x y := AddOp.ext (star_mul x.val y.val)
  mul_star_mul_self x := AddOp.ext (InverseSemigroup.mul_star_mul_self x.val)
  comm_of_idempotent he hf := AddOp.ext <|
    InverseSemigroup.comm_of_idempotent (congrArg val he) (congrArg val hf)

@[simp, grind =] lemma val_add {T : Type*} [AddInverseSemigroup T] (x y : AddOp T) :
    (x + y).val = y.val + x.val := rfl

@[simp, grind =] lemma val_neg {T : Type*} [AddInverseSemigroup T] (x : AddOp T) :
    (-x).val = -x.val := rfl

@[simp, grind =] lemma val_sub {T : Type*} [AddInverseSemigroup T] (x y : AddOp T) :
    (x - y).val = -y.val + x.val := rfl

@[simp, grind =] lemma val_mul {T : Type*} [InverseSemigroup T] (x y : AddOp T) :
    (x * y).val = x.val * y.val := rfl

@[simp, grind =] lemma val_star {T : Type*} [InverseSemigroup T] (x : AddOp T) :
    (star x).val = star x.val := rfl

/-- Every weak brace $S$ induces the opposite weak brace structure on `WeakBrace.AddOp S`. -/
instance instWeakBrace : WeakBrace (AddOp S) where
  mul_add x y z := AddOp.ext <| by
    change x.val * (z.val + y.val) = x.val * z.val + (-x.val + x.val * y.val)
    rw [WeakBrace.mul_add, add_assoc]
  mul_star_eq_neg_add x := AddOp.ext <| by
    change x.val * star x.val = x.val + -x.val
    rw [WeakBrace.mul_star_eq_neg_add, WeakBrace.add_neg_eq_neg_add]

/-- Every dual weak brace $T$ induces a dual weak brace structure on `WeakBrace.AddOp T`. -/
instance instDualWeakBrace {T : Type*} [DualWeakBrace T] : DualWeakBrace (AddOp T) where
  isClifford_mul e he x := AddOp.ext <| DualWeakBrace.isClifford_mul e.val (congrArg val he) x.val
end AddOp

variable (S) in
/-- The opposite Yang--Baxter solution $r_S^{\mathrm{op}}$ transported from `AddOp S`. -/
@[expose] def toBraidSolutionOp (p : S × S) : S × S :=
  let q := toBraidSolution (AddOp S) (AddOp.of p.1, AddOp.of p.2); (q.1.val, q.2.val)

variable (S) in
lemma toBraidSolutionOp_def : toBraidSolutionOp S =
    fun p ↦ ((toBraidSolution (AddOp S) (AddOp.of p.1, AddOp.of p.2)).1.val,
      (toBraidSolution (AddOp S) (AddOp.of p.1, AddOp.of p.2)).2.val) := rfl

@[simp, grind =] lemma toBraidSolutionOp_apply (a b : S) :
    toBraidSolutionOp S (a, b) = (a * b + -a, star (a * b + -a) * a * b) := rfl

/-- For every weak brace $S$, `WeakBrace.toBraidSolutionOp S` is a Yang--Baxter solution. -/
theorem isYBESolution_toBraidSolutionOp : IsYBESolution (toBraidSolutionOp S) := by
  rw [isYBESolution_iff_forall]; intro a b c
  have h := (isYBESolution_iff_forall _).mp
    (isYBESolution_toBraidSolution (S := AddOp S)) (AddOp.of a) (AddOp.of b) (AddOp.of c)
  exact Prod.ext (congrArg (fun t : AddOp S × AddOp S × AddOp S ↦ t.1.val) h)
    (Prod.ext (congrArg (fun t : AddOp S × AddOp S × AddOp S ↦ t.2.1.val) h)
      (congrArg (fun t : AddOp S × AddOp S × AddOp S ↦ t.2.2.val) h))

private lemma add_mul_star_self_eq (a b : S) :
    a + (a * b) * star (a * b) = a * b * star b := by
  have he := InverseSemigroup.mul_star_self_mem_idempotents (a * b)
  calc a + (a * b) * star (a * b) = ((a * b) * star (a * b)) + a := (idempotent_add_comm he a).symm
    _ = ((a * b) * star (a * b)) * a := (idempotent_mul_eq_add he a).symm
    _ = a * ((b * star b) * (star a * a)) := by simp only [star_mul, mul_assoc]
    _ = (a * star a * a) * (b * star b) := by
        rw [InverseSemigroup.comm_of_idempotent (InverseSemigroup.mul_star_self_mem_idempotents b)
          (InverseSemigroup.star_mul_self_mem_idempotents a)]; simp only [mul_assoc]
    _ = a * b * star b := by rw [InverseSemigroup.mul_star_mul_self, ← mul_assoc]

/-- Composition $r_S^{\mathrm{op}}(r_S(a, b)) = (a b b^*, a^* a b)$ in any weak brace $S$. -/
theorem toBraidSolutionOp_comp_toBraidSolution (a b : S) :
    toBraidSolutionOp S (toBraidSolution S (a, b)) = (a * b * star b, star a * a * b) := by
  set u : S := lambdaFun a b; set v : S := rhoFun b a
  have huv : u * v = a * b := lambdaFun_mul_rhoFun a b
  have h1 : u * v + -u = a * b * star b := by
    calc u * v + -u = (a + u) + -u := by rw [huv, add_lambdaFun]
      _ = a + (a * b) * star (a * b) := by
          rw [add_assoc, add_neg_eq_neg_add, ← WeakBrace.mul_star_eq_neg_add,
            lambdaFun_mul_star_self]
      _ = a * b * star b := add_mul_star_self_eq a b
  have h2 : star (u * v + -u) * u * v = star a * a * b := by
    calc star (u * v + -u) * u * v = ((b * star b) * (star a * a)) * b := by
          rw [h1, mul_assoc, huv, mul_assoc a b (star b), star_mul,
            InverseSemigroup.star_eq_self_of_mem_idempotents
              (InverseSemigroup.mul_star_self_mem_idempotents b)]; simp only [mul_assoc]
      _ = (star a * a) * (b * star b * b) := by
          rw [InverseSemigroup.comm_of_idempotent (InverseSemigroup.mul_star_self_mem_idempotents b)
            (InverseSemigroup.star_mul_self_mem_idempotents a)]; simp only [mul_assoc]
      _ = star a * a * b := by rw [InverseSemigroup.mul_star_mul_self]
  exact Prod.ext h1 h2

/-- Composition $r_S(r_S^{\mathrm{op}}(a, b)) = (a b b^*, a^* a b)$ in any weak brace $S$. -/
theorem toBraidSolution_comp_toBraidSolutionOp (a b : S) :
    toBraidSolution S (toBraidSolutionOp S (a, b)) = (a * b * star b, star a * a * b) := by
  have h := toBraidSolutionOp_comp_toBraidSolution (S := AddOp S) (AddOp.of a) (AddOp.of b)
  exact Prod.ext (congrArg (fun p : AddOp S × AddOp S ↦ p.1.val) h)
    (congrArg (fun p : AddOp S × AddOp S ↦ p.2.val) h)

/-- The braid solution `toBraidSolution S` and its opposite `toBraidSolutionOp S` commute. -/
theorem toBraidSolution_comp_op_eq :
    toBraidSolution S ∘ toBraidSolutionOp S = toBraidSolutionOp S ∘ toBraidSolution S :=
  funext fun ⟨a, b⟩ ↦ (toBraidSolution_comp_toBraidSolutionOp a b).trans
    (toBraidSolutionOp_comp_toBraidSolution a b).symm

/-- Relative inverse identity $r_S \circ r_S^{\mathrm{op}} \circ r_S = r_S$. -/
theorem toBraidSolution_comp_op_comp_self :
    toBraidSolution S ∘ toBraidSolutionOp S ∘ toBraidSolution S = toBraidSolution S := by
  funext ⟨a, b⟩
  change toBraidSolution S (toBraidSolutionOp S (toBraidSolution S (a, b))) =
    toBraidSolution S (a, b)
  rw [toBraidSolutionOp_comp_toBraidSolution]
  set a' : S := a * b * star b; set b' : S := star a * a * b
  have hab' : a' * b' = a * b := by
    calc a' * b' = a * ((b * star b) * (star a * a)) * b := by simp only [a', b', mul_assoc]
      _ = (a * star a * a) * (b * star b * b) := by
          rw [InverseSemigroup.comm_of_idempotent (InverseSemigroup.mul_star_self_mem_idempotents b)
            (InverseSemigroup.star_mul_self_mem_idempotents a)]; simp only [mul_assoc]
      _ = a * b := by rw [InverseSemigroup.mul_star_mul_self, InverseSemigroup.mul_star_mul_self]
  have h1 : lambdaFun a' b' = lambdaFun a b := by
    have he := InverseSemigroup.mul_star_self_mem_idempotents (a * b)
    have ha' : a' = a + (a * b) * star (a * b) := (add_mul_star_self_eq a b).symm
    calc lambdaFun a' b' = (a * b) * star (a * b) + lambdaFun a b := by
          rw [lambdaFun_apply, hab', ha', AddInverseSemigroup.neg_add_rev,
            neg_eq_self_of_mem_idempotents he, add_assoc, lambdaFun_apply]
      _ = lambdaFun a b := by
          rw [← lambdaFun_mul_star_self a b, WeakBrace.mul_star_eq_neg_add, add_neg_add_left]
  exact Prod.ext h1 (by change rhoFun b' a' = rhoFun b a; rw [rhoFun_apply, rhoFun_apply, h1,
    mul_assoc, hab', ← mul_assoc])

/-- Relative inverse identity $r_S^{\mathrm{op}} \circ r_S \circ r_S^{\mathrm{op}} =
r_S^{\mathrm{op}}$. -/
theorem op_comp_toBraidSolution_comp_op :
    toBraidSolutionOp S ∘ toBraidSolution S ∘ toBraidSolutionOp S = toBraidSolutionOp S := by
  funext ⟨a, b⟩
  have h := congrFun (toBraidSolution_comp_op_comp_self (S := AddOp S)) (AddOp.of a, AddOp.of b)
  exact Prod.ext (congrArg (fun p : AddOp S × AddOp S ↦ p.1.val) h)
    (congrArg (fun p : AddOp S × AddOp S ↦ p.2.val) h)

variable (S) in
/-- In any weak brace $S$, the opposite braid solution `toBraidSolutionOp S` is the commuting
relative inverse of `toBraidSolution S`. -/
theorem isRelInv_toBraidSolution_toBraidSolutionOp :
    Function.IsRelInv (toBraidSolution S) (toBraidSolutionOp S) :=
  ⟨toBraidSolution_comp_op_comp_self, op_comp_toBraidSolution_comp_op, toBraidSolution_comp_op_eq⟩

variable (S) in
/-- Every weak brace braid solution `toBraidSolution S` admits a commuting relative inverse. -/
theorem hasRelInv_toBraidSolution : Function.HasRelInv (toBraidSolution S) :=
  ⟨toBraidSolutionOp S, isRelInv_toBraidSolution_toBraidSolutionOp S⟩

end WeakBrace
end WeakBraceYBE

/-! ### 4. Skew Left Braces as Weak Braces and Separation from Dual Weak Braces -/

section SkewLeftBraceAndBrandt
/-- Wrapper equipping any `SkewLeftBrace A` with its canonical `DualWeakBrace` structure. -/
@[ext] structure SkewLeftBraceAsWeakBrace (A : Type*) where
  /-- The underlying element of the skew left brace $A$. -/
  val : A

namespace SkewLeftBraceAsWeakBrace
/-- Canonical equivalence between `SkewLeftBraceAsWeakBrace A` and `A`. -/
@[expose] def equiv (A : Type*) : SkewLeftBraceAsWeakBrace A ≃ A :=
  ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma equiv_def (A : Type*) : equiv A = ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma equiv_apply {A : Type*} (x : SkewLeftBraceAsWeakBrace A) :
    equiv A x = x.val := rfl

@[simp, grind =] lemma equiv_symm_apply {A : Type*} (a : A) : (equiv A).symm a = ⟨a⟩ := rfl

/-- `SkewLeftBraceAsWeakBrace A` inherits `Nontrivial` from `A`. -/
instance instNontrivial {A : Type*} [Nontrivial A] :
    Nontrivial (SkewLeftBraceAsWeakBrace A) :=
  (equiv A).symm.injective.nontrivial

section SkewLeftBrace
variable {A : Type*} [SkewLeftBrace A]
/-- Additive inverse semigroup structure on `SkewLeftBraceAsWeakBrace A`. -/
instance instAddInverseSemigroup :
    AddInverseSemigroup (SkewLeftBraceAsWeakBrace A) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := SkewLeftBraceAsWeakBrace.ext (add_assoc x.val y.val z.val)
  neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg x y := SkewLeftBraceAsWeakBrace.ext (sub_eq_add_neg x.val y.val)
  neg_neg x := SkewLeftBraceAsWeakBrace.ext (_root_.neg_neg x.val)
  neg_add_rev x y := SkewLeftBraceAsWeakBrace.ext (neg_add_rev x.val y.val)
  add_neg_add_self x := SkewLeftBraceAsWeakBrace.ext <| by
    change x.val + -x.val + x.val = x.val; rw [add_neg_cancel, zero_add]
  add_comm_of_idempotent {e f} he hf := SkewLeftBraceAsWeakBrace.ext <| by
    change e.val + f.val = f.val + e.val
    rw [add_left_cancel ((congrArg val he).trans (add_zero e.val).symm),
      add_left_cancel ((congrArg val hf).trans (add_zero f.val).symm)]

/-- Multiplicative inverse semigroup structure on `SkewLeftBraceAsWeakBrace A`. -/
instance instInverseSemigroup : InverseSemigroup (SkewLeftBraceAsWeakBrace A) where
  mul x y := ⟨x.val * y.val⟩
  mul_assoc x y z := SkewLeftBraceAsWeakBrace.ext (mul_assoc x.val y.val z.val)
  star x := ⟨x.val⁻¹⟩; star_involutive x := SkewLeftBraceAsWeakBrace.ext (inv_inv x.val)
  star_mul x y := SkewLeftBraceAsWeakBrace.ext (mul_inv_rev x.val y.val)
  mul_star_mul_self x := SkewLeftBraceAsWeakBrace.ext <| by
    change x.val * x.val⁻¹ * x.val = x.val; rw [mul_inv_cancel, one_mul]
  comm_of_idempotent {e f} he hf := SkewLeftBraceAsWeakBrace.ext <| by
    change e.val * f.val = f.val * e.val
    rw [mul_left_cancel ((congrArg val he).trans (mul_one e.val).symm),
      mul_left_cancel ((congrArg val hf).trans (mul_one f.val).symm)]

@[simp, grind =] lemma val_add (x y : SkewLeftBraceAsWeakBrace A) :
    (x + y).val = x.val + y.val := rfl

@[simp, grind =] lemma val_neg (x : SkewLeftBraceAsWeakBrace A) : (-x).val = -x.val := rfl

@[simp, grind =] lemma val_sub (x y : SkewLeftBraceAsWeakBrace A) :
    (x - y).val = x.val - y.val := rfl

@[simp, grind =] lemma val_mul (x y : SkewLeftBraceAsWeakBrace A) :
    (x * y).val = x.val * y.val := rfl

@[simp, grind =] lemma val_star (x : SkewLeftBraceAsWeakBrace A) : (star x).val = x.val⁻¹ := rfl

/-- Every skew left brace gives a canonical dual weak brace via `SkewLeftBraceAsWeakBrace`. -/
instance instDualWeakBrace : DualWeakBrace (SkewLeftBraceAsWeakBrace A) where
  mul_add x y z := SkewLeftBraceAsWeakBrace.ext <| by
    change x.val * (y.val + z.val) = x.val * y.val + (-x.val) + x.val * z.val
    rw [SkewLeftBrace.mul_add, sub_eq_add_neg]
  mul_star_eq_neg_add x := SkewLeftBraceAsWeakBrace.ext <| by
    change x.val * x.val⁻¹ = -x.val + x.val
    rw [mul_inv_cancel, neg_add_cancel, SkewLeftBrace.one_eq_zero]
  isClifford_mul :=
    ((Semigroup.isCliffordSemigroup_tfae (SkewLeftBraceAsWeakBrace A)).out 1 2).mpr fun x ↦
      SkewLeftBraceAsWeakBrace.ext <| by
        change x.val * x.val⁻¹ = x.val⁻¹ * x.val; rw [mul_inv_cancel, inv_mul_cancel]

/-- The weak-brace $\lambda$-map on `SkewLeftBraceAsWeakBrace A` agrees with
`SkewLeftBrace.lambdaFun`. -/
theorem val_lambdaFun (x y : SkewLeftBraceAsWeakBrace A) :
    (WeakBrace.lambdaFun x y).val = SkewLeftBrace.lambdaFun x.val y.val := rfl

/-- The weak-brace $\rho$-map on `SkewLeftBraceAsWeakBrace A` agrees with
`SkewLeftBrace.rhoFun`. -/
theorem val_rhoFun (y x : SkewLeftBraceAsWeakBrace A) :
    (WeakBrace.rhoFun y x).val = SkewLeftBrace.rhoFun y.val x.val := rfl
end SkewLeftBrace
end SkewLeftBraceAsWeakBrace

namespace WeakBrace
private inductive B2 | zero | e00 | e01 | e10 | e11 deriving DecidableEq

private def b2Mul : B2 → B2 → B2
  | .e00, .e00 => .e00 | .e00, .e01 => .e01 | .e01, .e10 => .e00 | .e01, .e11 => .e01
  | .e10, .e00 => .e10 | .e10, .e01 => .e11 | .e11, .e10 => .e10 | .e11, .e11 => .e11
  | _, _ => .zero

private def b2Star : B2 → B2
  | .zero => .zero | .e00 => .e00 | .e01 => .e10 | .e10 => .e01 | .e11 => .e11

private def b2Add : B2 → B2 → B2
  | .e00, .e00 => .e00 | .e01, .e01 => .e00 | .e00, .e01 => .e01 | .e01, .e00 => .e01
  | .e11, .e11 => .e11 | .e10, .e10 => .e11 | .e11, .e10 => .e10 | .e10, .e11 => .e10
  | _, _ => .zero

private instance instWeakBraceB2 : WeakBrace B2 where
  add := b2Add; add_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  neg := id; sub := b2Add; sub_eq_add_neg _ _ := rfl
  neg_neg _ := rfl; neg_add_rev x y := by cases x <;> cases y <;> rfl
  add_neg_add_self x := by cases x <;> rfl
  add_comm_of_idempotent {e f} _ _ := by cases e <;> cases f <;> rfl
  mul := b2Mul; mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  star := b2Star; star_involutive x := by cases x <;> rfl
  star_mul x y := by cases x <;> cases y <;> rfl
  mul_star_mul_self x := by cases x <;> rfl
  comm_of_idempotent {e f} he hf := by cases e <;> cases f <;> cases he <;> cases hf <;> rfl
  mul_add x y z := by cases x <;> cases y <;> cases z <;> rfl
  mul_star_eq_neg_add x := by cases x <;> rfl

/-- Negative separation witness: there exists a nontrivial weak brace (the $5$-element Brandt
semigroup $B_2$) that is not a dual weak brace (`¬ WeakBrace.IsDual`). -/
theorem exists_not_isDual :
    ∃ (S : Type) (inst : WeakBrace S), Nontrivial S ∧ ¬ @WeakBrace.IsDual S inst := by
  refine ⟨B2, instWeakBraceB2, ⟨⟨.zero, .e00, by decide⟩⟩, fun hD ↦ ?_⟩
  have h := (WeakBrace.isDual_iff_mul_star_eq_star_mul B2).mp hD .e01
  exact B2.noConfusion (h : B2.e00 = B2.e11)
end WeakBrace
end SkewLeftBraceAndBrandt

end YangBaxter
