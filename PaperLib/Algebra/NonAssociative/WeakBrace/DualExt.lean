module

public import PaperLib.Algebra.NonAssociative.WeakBrace.Basic
public import PaperLib.Algebra.SkewBrace.Subbrace
public import PaperLib.Algebra.SkewBrace.Series

/-!
# Dual Weak Left Braces, Ideals, Quotients, and Strong Semilattices of Skew Braces

Structural theory of **dual weak left braces** $(S, +, \cdot)$—weak left braces whose
multiplicative inverse semigroup $(S, \cdot)$ is also a Clifford semigroup—together with general
weak left brace prerequisites, sub-structures, quotients by ideals, and strong semilattices of
skew left braces:

1. **General `WeakLeftBrace` prerequisites**: `PaperLib.WeakLeftBrace.lambdaFun_idem_eq_mul`,
   `PaperLib.WeakLeftBrace.lambdaFun_idem_eq_add`, `PaperLib.WeakLeftBrace.rhoFun_idem_eq_mul`, and
   `PaperLib.WeakLeftBrace.add_eq_mul_lambdaFun_star`.
2. **Dual weak left braces (`PaperLib.WeakLeftBrace.IsDual`)**: multiplicative Clifford predicate,
   idempotent-star calculus, constructions (`PaperLib.OppositeWeakLeftBrace`, trivial weak braces,
   `PaperLib.SkewLeftBrace.AsWeakBrace`), and non-duality of `PaperLib.BrandtFiveWeakBrace`.
3. **Sub-structures and ideals**: `PaperLib.WeakLeftBrace.WeakSubbrace`,
   `PaperLib.WeakLeftBrace.LeftIdeal`, `PaperLib.WeakLeftBrace.StrongLeftIdeal`,
   `PaperLib.WeakLeftBrace.Ideal` (`SetLike` and `CompleteLattice` APIs, normality bridges,
   $I \sqcup J = I + J = I \cdot J$), and `PaperLib.WeakLeftBrace.socle`.
4. **Quotients and kernels**: `PaperLib.WeakLeftBraceHom.ker`,
   `PaperLib.WeakLeftBrace.Ideal.addCon`, `PaperLib.WeakLeftBrace.Ideal.con`,
   `PaperLib.WeakLeftBrace.Ideal.Quotient`, `PaperLib.WeakLeftBrace.Ideal.Quotient.mk`,
   `PaperLib.WeakLeftBrace.Ideal.Quotient.lift`, `PaperLib.WeakLeftBrace.Ideal.Quotient.isDual`,
   and $E(S) \simeq_o E(S / I)$.
5. **Strong semilattices of skew left braces**:
   `PaperLib.WeakLeftBrace.StrongSemilatticeBundle`, `PaperLib.WeakLeftBrace.StrongSemilattice`,
   induced `WeakLeftBrace` and `IsDual` structures, $E(S) \simeq_o Y$, `idealOrderIso`,
   socle characterization, and non-degenerate witnesses.

## References

* Francesco Catino, Marzia Mazzotta, Paola Stefanelli, *Solutions of the Yang-Baxter equation
  and strong semilattices of skew braces*, arXiv:2307.03540 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib
open scoped Pointwise
namespace WeakLeftBrace

/-! ### 1. Missing General `WeakLeftBrace` Prerequisites -/
section Prerequisites
variable {S : Type*} [WeakLeftBrace S]
open PaperLib.AddInverseSemigroup (neg_eq_self_of_mem_idempotents)
open _root_.AddInverseSemigroup (idem_eq_add_neg add_neg_add_self)

private lemma add_idem_mem_mul_idempotents (a : S) :
    AddInverseSemigroup.idem a ∈ InverseSemigroup.idempotents S :=
  mem_add_idempotents_iff_mem_mul_idempotents.mp (AddInverseSemigroup.idem_mem_idempotents a)

private lemma mem_add_idem {e : S} (he : e ∈ InverseSemigroup.idempotents S) : e + e = e :=
  AddInverseSemigroup.mem_idempotents_iff.mp (mem_add_idempotents_iff_mem_mul_idempotents.mpr he)

private lemma add_idem_comm (a b : S) :
    AddInverseSemigroup.idem a + b = b + AddInverseSemigroup.idem a :=
  AddInverseSemigroup.isAddCliffordSemigroup_iff.mp (isAddCliffordSemigroup S) _
    (AddInverseSemigroup.idem_mem_idempotents a) b

private lemma mem_idem_add_comm {e : S} (he : e ∈ InverseSemigroup.idempotents S) (b : S) :
    e + b = b + e :=
  AddInverseSemigroup.isAddCliffordSemigroup_iff.mp (isAddCliffordSemigroup S) _
    (mem_add_idem he) b

private lemma idem_add_idem_mem {e₁ e₂ : S} (h₁ : e₁ ∈ InverseSemigroup.idempotents S)
    (h₂ : e₂ ∈ InverseSemigroup.idempotents S) : e₁ + e₂ ∈ InverseSemigroup.idempotents S := by
  rw [← mem_add_idempotents_iff_mem_mul_idempotents] at *
  exact AddInverseSemigroup.add_mem_idempotents h₁ h₂

private lemma idem_neg_mem {e : S} (he : e ∈ InverseSemigroup.idempotents S) :
    -e ∈ InverseSemigroup.idempotents S :=
  (neg_eq_self_of_mem_idempotents (mem_add_idempotents_iff_mem_mul_idempotents.mpr he)).symm ▸ he

private lemma idem_star_mem {e : S} (he : e ∈ InverseSemigroup.idempotents S) :
    star e ∈ InverseSemigroup.idempotents S :=
  (InverseSemigroup.star_eq_self_of_mem_idempotents he).symm ▸ he

private lemma add_idem_of_mem_mul_idem {e : S} (he : e ∈ InverseSemigroup.idempotents S) :
    AddInverseSemigroup.idem e = e := by
  rw [idem_eq_mul_star_self, InverseSemigroup.idem_def,
    InverseSemigroup.star_eq_self_of_mem_idempotents he,
    InverseSemigroup.mem_idempotents_iff.mp he]

/-- Every multiplicative idempotent $e \in E(S)$ satisfies $\lambda_e(a) = e \cdot a$. -/
theorem lambdaFun_idem_eq_mul {e : S} (he : e ∈ InverseSemigroup.idempotents S) (a : S) :
    lambdaFun e a = e * a := by
  have hea := mem_add_idempotents_iff_mem_mul_idempotents.mpr he
  rw [lambdaFun_apply, neg_eq_self_of_mem_idempotents hea,
    mul_eq_add_lambdaFun e a, ← add_assoc, mem_add_idem he, ← mul_eq_add_lambdaFun e a]

/-- Every multiplicative idempotent $e \in E(S)$ satisfies $\lambda_e(a) = e + a$. -/
theorem lambdaFun_idem_eq_add {e : S} (he : e ∈ InverseSemigroup.idempotents S) (a : S) :
    lambdaFun e a = e + a := by
  have hid : AddInverseSemigroup.idem (e + a) = e * AddInverseSemigroup.idem a := by
    rw [idem_add, add_idem_of_mem_mul_idem he,
      add_eq_mul_of_mem_idempotents he (add_idem_mem_mul_idempotents a)]
  have hee := InverseSemigroup.mem_idempotents_iff.mp he; have h1 : e * a = e * (e + a) := by
    rw [mul_add, hee, AddInverseSemigroup.sub_eq_add_neg, add_assoc, ← lambdaFun_apply,
      ← mul_eq_add_lambdaFun]
  rw [lambdaFun_idem_eq_mul he, h1]
  conv_lhs => rw [← idem_mul_self (e + a), hid, ← mul_assoc, ← mul_assoc, hee, ← hid,
    idem_mul_self]

/-- On any multiplicative idempotent $e \in E(S)$, $e + a = e \cdot a$. -/
theorem idem_add_eq_mul {e : S} (he : e ∈ InverseSemigroup.idempotents S) (a : S) :
    e + a = e * a := (lambdaFun_idem_eq_add he a).symm.trans (lambdaFun_idem_eq_mul he a)

/-- In any weak left brace $S$, $a + b = a \cdot \lambda_{a^*}(b)$. -/
theorem add_eq_mul_lambdaFun_star (a b : S) : a + b = a * lambdaFun (star a) b := by
  rw [mul_eq_add_lambdaFun, ← lambdaFun_mul,
    lambdaFun_idem_eq_add (InverseSemigroup.mul_star_self_mem_idempotents a) b,
    mul_star_self, ← add_assoc, ← add_assoc, add_neg_add_self]

/-- In any weak left brace $S$, $a^* = \lambda_{a^*}(-a)$. -/
theorem star_eq_lambdaFun_star_neg (a : S) : star a = lambdaFun (star a) (-a) := by
  rw [lambdaFun_eq_mul_star_add, star_star, ← idem_eq_add_neg, idem_eq_mul_star_self,
    InverseSemigroup.idem_def, ← mul_assoc, InverseSemigroup.star_mul_self_mul_star]

/-- For every $a \in S$, `star (AddInverseSemigroup.idem a) = AddInverseSemigroup.idem a`. -/
@[simp, grind =] theorem star_idem (a : S) :
    star (AddInverseSemigroup.idem a) = AddInverseSemigroup.idem a := by
  rw [idem_eq_mul_star_self, InverseSemigroup.star_idem]

/-- For every $a \in S$ and $e \in E(S)$, $\lambda_a(e) \in E(S)$. -/
theorem lambdaFun_mem_idempotents (a : S) {e : S} (he : e ∈ InverseSemigroup.idempotents S) :
    lambdaFun a e ∈ InverseSemigroup.idempotents S :=
  mem_add_idempotents_iff_mem_mul_idempotents.mp <| by
    rw [AddInverseSemigroup.mem_idempotents_iff, ← lambdaFun_add, mem_add_idem he]

/-- Every multiplicative idempotent $e \in E(S)$ satisfies $\rho_e(a) = a \cdot e$. -/
theorem rhoFun_idem_eq_mul {e : S} (he : e ∈ InverseSemigroup.idempotents S) (a : S) :
    rhoFun e a = a * e := by
  have hf := InverseSemigroup.star_mul_self_mem_idempotents a
  have hsi : AddInverseSemigroup.idem (star a) = star a * a := by
    rw [idem_eq_mul_star_self, InverseSemigroup.idem_def, star_star]
  have hsl : star a * lambdaFun a e = star a + e := by
    rw [lambdaFun_apply, mul_add, mul_neg (star a) a, ← mul_assoc,
      ← add_eq_mul_of_mem_idempotents hf he, AddInverseSemigroup.sub_eq_add_neg,
      AddInverseSemigroup.sub_eq_add_neg,
      neg_eq_self_of_mem_idempotents (mem_add_idempotents_iff_mem_mul_idempotents.mpr hf),
      add_assoc (star a + star a * a), ← idem_eq_add_neg, hsi,
      add_assoc (star a) (star a * a), mem_add_idem hf, add_assoc (star a), ← add_assoc _ _ e,
      mem_add_idem hf, ← add_assoc (star a), ← hsi, add_idem_self]
  have hsr : star (rhoFun e a) = e * star a := by
    rw [rhoFun_apply, star_mul, star_mul, star_star,
      InverseSemigroup.star_eq_self_of_mem_idempotents he, hsl, ← idem_add_eq_mul he,
      ← mem_idem_add_comm he (star a), ← add_assoc, mem_add_idem he, idem_add_eq_mul he]
  rw [← star_star (rhoFun e a), hsr, star_mul, star_star,
    InverseSemigroup.star_eq_self_of_mem_idempotents he]
end Prerequisites

/-! ### 2. Dual Weak Left Braces and Idempotent-Star Calculus -/
section DualWeakBrace
/-- A weak left brace $(S, +, \cdot)$ is **dual** if $(S, \cdot)$ is a Clifford semigroup. -/
def IsDual (S : Type*) [WeakLeftBrace S] : Prop := Semigroup.IsCliffordSemigroup S

lemma isDual_def (S : Type*) [WeakLeftBrace S] :
    IsDual S = Semigroup.IsCliffordSemigroup S := by rfl

@[simp, grind =] theorem isDual_iff {S : Type*} [WeakLeftBrace S] :
    IsDual S ↔ Semigroup.IsCliffordSemigroup S := by rfl

theorem isDual_iff_mul_star_eq_star_mul {S : Type*} [WeakLeftBrace S] :
    IsDual S ↔ ∀ a : S, a * star a = star a * a := (Semigroup.isCliffordSemigroup_tfae S).out 1 2
namespace IsDual
variable {S : Type*} [WeakLeftBrace S]
theorem toClifford (hD : IsDual S) : Semigroup.IsCliffordSemigroup S := hD

theorem mul_star_eq_star_mul (hD : IsDual S) (a : S) : a * star a = star a * a :=
  (isDual_iff_mul_star_eq_star_mul.mp hD) a

theorem idem_eq_star_mul (hD : IsDual S) (a : S) : AddInverseSemigroup.idem a = star a * a := by
  rw [idem_eq_mul_star_self, InverseSemigroup.idem_def, hD.mul_star_eq_star_mul]

@[grind =] theorem mul_idem_self (hD : IsDual S) (a : S) : a * AddInverseSemigroup.idem a = a :=
  by rw [idem_eq_mul_star_self]; exact hD.toClifford.mul_idem_self a

theorem idem_comm (hD : IsDual S) (a b : S) :
    AddInverseSemigroup.idem a * b = b * AddInverseSemigroup.idem a := by
  rw [idem_eq_mul_star_self]; exact hD.toClifford.idem_comm a b

theorem idem_mul (hD : IsDual S) (a b : S) : AddInverseSemigroup.idem (a * b) =
    AddInverseSemigroup.idem a * AddInverseSemigroup.idem b := by
  simp only [idem_eq_mul_star_self]; exact hD.toClifford.idem_mul a b

theorem idem_mul_eq_add (hD : IsDual S) (a b : S) : AddInverseSemigroup.idem (a * b) =
    AddInverseSemigroup.idem a + AddInverseSemigroup.idem b := by
  rw [hD.idem_mul, idem_add_eq_mul (add_idem_mem_mul_idempotents a)]

theorem idem_add_eq_mul (a b : S) : AddInverseSemigroup.idem (a + b) =
    AddInverseSemigroup.idem a * AddInverseSemigroup.idem b := by
  rw [idem_add, WeakLeftBrace.idem_add_eq_mul (add_idem_mem_mul_idempotents a)]

theorem star_idem (a : S) : star (AddInverseSemigroup.idem a) = AddInverseSemigroup.idem a :=
  WeakLeftBrace.star_idem a

@[grind =] theorem idem_star (hD : IsDual S) (a : S) :
    AddInverseSemigroup.idem (star a) = AddInverseSemigroup.idem a := by
  rw [idem_eq_mul_star_self, idem_eq_mul_star_self]; exact hD.toClifford.idem_star a

theorem mul_add_idem_right (hD : IsDual S) (a b : S) :
    a * b + AddInverseSemigroup.idem b = a * b := by
  rw [← add_idem_comm b (a * b), WeakLeftBrace.idem_add_eq_mul (add_idem_mem_mul_idempotents b),
    hD.idem_comm, mul_assoc, hD.mul_idem_self]

theorem lambdaFun_add_idem_right (hD : IsDual S) (a b : S) :
    lambdaFun a b + AddInverseSemigroup.idem b = lambdaFun a b := by
  rw [lambdaFun_apply, add_assoc, hD.mul_add_idem_right]
end IsDual
end DualWeakBrace
end WeakLeftBrace
theorem OppositeWeakLeftBrace.isDual_iff {S : Type*} [WeakLeftBrace S] :
    WeakLeftBrace.IsDual (OppositeWeakLeftBrace S) ↔ WeakLeftBrace.IsDual S := by
  simp only [WeakLeftBrace.isDual_iff_mul_star_eq_star_mul]
  exact ⟨fun h a ↦ congrArg val (h ⟨a⟩), fun h ⟨a⟩ ↦ OppositeWeakLeftBrace.ext (h a)⟩

theorem TrivialWeakLeftBrace.isDual {S : Type*} [InverseSemigroup S]
    (hC : Semigroup.IsCliffordSemigroup S) :
    let _ := weakLeftBrace hC; WeakLeftBrace.IsDual (TrivialWeakLeftBrace S) :=
  let _ := weakLeftBrace hC; WeakLeftBrace.isDual_iff_mul_star_eq_star_mul.mpr fun ⟨a⟩ ↦
    TrivialWeakLeftBrace.ext (hC.mul_star_eq_star_mul a)

theorem AlmostTrivialWeakLeftBrace.isDual {S : Type*} [InverseSemigroup S]
    (hC : Semigroup.IsCliffordSemigroup S) :
    let _ := weakLeftBrace hC; WeakLeftBrace.IsDual (AlmostTrivialWeakLeftBrace S) :=
  let _ := weakLeftBrace hC; WeakLeftBrace.isDual_iff_mul_star_eq_star_mul.mpr fun ⟨a⟩ ↦
    AlmostTrivialWeakLeftBrace.ext (hC.mul_star_eq_star_mul a)

theorem AddTrivialWeakLeftBrace.isDual {S : Type*} [AddInverseSemigroup S]
    (hC : AddInverseSemigroup.IsAddCliffordSemigroup S) :
    let _ := weakLeftBrace hC; WeakLeftBrace.IsDual (AddTrivialWeakLeftBrace S) :=
  let _ := weakLeftBrace hC; WeakLeftBrace.isDual_iff_mul_star_eq_star_mul.mpr fun ⟨a⟩ ↦
    AddTrivialWeakLeftBrace.ext <|
      (AddInverseSemigroup.idem_eq_add_neg a).symm.trans (hC.idem_eq_neg_add a)

theorem AddAlmostTrivialWeakLeftBrace.isDual {S : Type*} [AddInverseSemigroup S]
    (hC : AddInverseSemigroup.IsAddCliffordSemigroup S) :
    let _ := weakLeftBrace hC; WeakLeftBrace.IsDual (AddAlmostTrivialWeakLeftBrace S) :=
  let _ := weakLeftBrace hC; WeakLeftBrace.isDual_iff_mul_star_eq_star_mul.mpr fun ⟨a⟩ ↦
    AddAlmostTrivialWeakLeftBrace.ext <|
      ((AddInverseSemigroup.idem_eq_add_neg a).symm.trans (hC.idem_eq_neg_add a)).symm

theorem SkewLeftBrace.AsWeakBrace.isDual (A : Type*) [SkewLeftBrace A] :
    WeakLeftBrace.IsDual (AsWeakBrace A) := WeakLeftBrace.isDual_iff_mul_star_eq_star_mul.mpr
  fun ⟨a⟩ ↦ AsWeakBrace.ext ((mul_inv_cancel a).trans (inv_mul_cancel a).symm)

theorem BrandtFiveWeakBrace.not_isDual : ¬ WeakLeftBrace.IsDual BrandtFiveWeakBrace :=
  not_isCliffordSemigroup
namespace WeakLeftBrace

/-! ### 3. Weak Sub-braces, Left Ideals, Strong Left Ideals, Ideals, and Socle -/
section Substructures
open PaperLib.AddInverseSemigroup (neg_add_self_mem_idempotents add_mem_idempotents
  neg_eq_self_of_mem_idempotents)
open _root_.AddInverseSemigroup (add_neg_add_self add_comm_of_idempotent idem_eq_add_neg
  idem_add_self idem_idem neg_idem neg_add_add_self idem_mem_idempotents idem_add_idem
  isAddCliffordSemigroup_iff isNormalSubset_iff_multiplicative)
open InverseSemigroup (idempotents mul_mem_idempotents star_eq_self_of_mem_idempotents
  mul_star_mul_self comm_of_idempotent conj_mem_idempotents)
open Set (mem_iInter₂)
/-- A **weak sub-brace** of $S$ contains $E(S)$ and is an additive and multiplicative inverse
subsemigroup. -/
structure WeakSubbrace (S : Type*) [WeakLeftBrace S] where
  /-- Underlying set. -/ carrier : Set S
  idempotents_subset' : idempotents S ⊆ carrier
  add_mem' : ∀ ⦃a b : S⦄, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  neg_mem' : ∀ ⦃a : S⦄, a ∈ carrier → -a ∈ carrier
  mul_mem' : ∀ ⦃a b : S⦄, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  star_mem' : ∀ ⦃a : S⦄, a ∈ carrier → star a ∈ carrier
namespace WeakSubbrace
variable {S : Type*} [WeakLeftBrace S]
instance instSetLike : SetLike (WeakSubbrace S) S where
  coe H := H.carrier; coe_injective H K h := by cases H; cases K; congr

instance instPartialOrder : PartialOrder (WeakSubbrace S) :=
  PartialOrder.ofSetLike (WeakSubbrace S)

@[ext] theorem ext {H K : WeakSubbrace S} (h : ∀ a : S, a ∈ H ↔ a ∈ K) : H = K := SetLike.ext h

theorem idempotents_subset (H : WeakSubbrace S) : idempotents S ⊆ H := H.idempotents_subset'

theorem idempotent_mem (H : WeakSubbrace S) {e} (he : e ∈ idempotents S) : e ∈ H :=
  H.idempotents_subset' he

theorem add_mem (H : WeakSubbrace S) {a b} (ha : a ∈ H) (hb : b ∈ H) : a + b ∈ H :=
  H.add_mem' ha hb

theorem neg_mem (H : WeakSubbrace S) {a} (ha : a ∈ H) : -a ∈ H := H.neg_mem' ha

theorem sub_mem (H : WeakSubbrace S) {a b} (ha : a ∈ H) (hb : b ∈ H) : a - b ∈ H :=
  AddInverseSemigroup.sub_eq_add_neg a b ▸ H.add_mem ha (H.neg_mem hb)

theorem mul_mem (H : WeakSubbrace S) {a b} (ha : a ∈ H) (hb : b ∈ H) : a * b ∈ H :=
  H.mul_mem' ha hb

theorem star_mem (H : WeakSubbrace S) {a} (ha : a ∈ H) : star a ∈ H := H.star_mem' ha

theorem lambdaFun_mem (H : WeakSubbrace S) {a b} (ha : a ∈ H) (hb : b ∈ H) : lambdaFun a b ∈ H :=
  lambdaFun_apply a b ▸ H.add_mem (H.neg_mem ha) (H.mul_mem ha hb)

theorem rhoFun_mem (H : WeakSubbrace S) {a b} (ha : a ∈ H) (hb : b ∈ H) : rhoFun b a ∈ H :=
  rhoFun_apply b a ▸ H.mul_mem (H.mul_mem (H.star_mem (H.lambdaFun_mem ha hb)) ha) hb

/-- Canonical `WeakLeftBrace` instance on any weak sub-brace subtype `↥H`. -/
instance instWeakLeftBraceSubtype (H : WeakSubbrace S) : WeakLeftBrace H where
  add x y := ⟨x.val + y.val, H.add_mem x.property y.property⟩; neg x :=
      ⟨-x.val, H.neg_mem x.property⟩
  sub x y := ⟨x.val - y.val, H.sub_mem x.property y.property⟩; mul x y :=
      ⟨x.val * y.val, H.mul_mem x.property y.property⟩
  star x := ⟨star x.val, H.star_mem x.property⟩; add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  sub_eq_add_neg _ _ := Subtype.ext (AddInverseSemigroup.sub_eq_add_neg _ _)
  neg_neg _ := Subtype.ext (AddInverseSemigroup.neg_neg _)
  neg_add_rev _ _ := Subtype.ext (AddInverseSemigroup.neg_add_rev _ _)
  add_neg_add_self _ := Subtype.ext (add_neg_add_self _)
  add_comm_of_idempotent {_ _} he hf :=
    Subtype.ext <| add_comm_of_idempotent (congrArg Subtype.val he) (congrArg Subtype.val hf)
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  star_involutive _ := Subtype.ext (star_star _); star_mul _ _ := Subtype.ext (star_mul _ _)
  mul_star_mul_self _ := Subtype.ext (mul_star_mul_self _)
  comm_of_idempotent {_ _} he hf :=
    Subtype.ext <| comm_of_idempotent (congrArg Subtype.val he) (congrArg Subtype.val hf)
  mul_add _ _ _ := Subtype.ext (WeakLeftBrace.mul_add _ _ _)
  mul_star_self _ := Subtype.ext (WeakLeftBrace.mul_star_self _)

@[simp, grind =] theorem coe_add {H : WeakSubbrace S} (x y : H) : ((x + y : H) : S) = x + y := rfl

@[simp, grind =] theorem coe_neg {H : WeakSubbrace S} (x : H) : ((-x : H) : S) = -x := rfl

@[simp, grind =] theorem coe_sub {H : WeakSubbrace S} (x y : H) : ((x - y : H) : S) = x - y := rfl

@[simp, grind =] theorem coe_mul {H : WeakSubbrace S} (x y : H) : ((x * y : H) : S) = x * y := rfl

@[simp, grind =] theorem coe_star {H : WeakSubbrace S} (x : H) :
    ((star x : H) : S) = star (x : S) := rfl

/-- Canonical inclusion homomorphism `H → S` of a weak sub-brace. -/
def subtype (H : WeakSubbrace S) : WeakLeftBraceHom H S :=
  ⟨⟨Subtype.val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem subtype_apply (H : WeakSubbrace S) (x : H) : H.subtype x = x.val := by rfl

theorem subtype_injective (H : WeakSubbrace S) : Function.Injective H.subtype :=
  Subtype.coe_injective

theorem isDual_subtype (hD : IsDual S) (H : WeakSubbrace S) : IsDual H :=
  isDual_iff_mul_star_eq_star_mul.mpr fun x ↦ Subtype.ext (hD.mul_star_eq_star_mul x.val)

instance instBot : Bot (WeakSubbrace S) :=
  ⟨⟨idempotents S, Set.Subset.rfl, fun {_ _} h₁ h₂ ↦ by exact idem_add_idem_mem h₁ h₂,
    fun {_} h ↦ by exact idem_neg_mem h, fun {_ _} ↦ mul_mem_idempotents,
    fun {_} h ↦ by exact idem_star_mem h⟩⟩

instance instTop : Top (WeakSubbrace S) :=
  ⟨⟨Set.univ, Set.subset_univ _, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩⟩

instance instInf : Min (WeakSubbrace S) :=
  ⟨fun H K ↦ ⟨H ∩ K, Set.subset_inter H.idempotents_subset K.idempotents_subset,
    fun _ _ hx hy ↦ ⟨H.add_mem hx.1 hy.1, K.add_mem hx.2 hy.2⟩,
    fun _ hx ↦ ⟨H.neg_mem hx.1, K.neg_mem hx.2⟩,
    fun _ _ hx hy ↦ ⟨H.mul_mem hx.1 hy.1, K.mul_mem hx.2 hy.2⟩,
    fun _ hx ↦ ⟨H.star_mem hx.1, K.star_mem hx.2⟩⟩⟩

instance instInfSet : InfSet (WeakSubbrace S) :=
  ⟨fun ℋ ↦ ⟨⋂ H ∈ ℋ, (H : Set S), fun _ he ↦ mem_iInter₂.mpr fun H _ ↦ H.idempotent_mem he,
    fun {_ _} hx hy ↦ mem_iInter₂.mpr fun H h ↦ H.add_mem (mem_iInter₂.mp hx _ h)
      (mem_iInter₂.mp hy _ h),
    fun {_} hx ↦ mem_iInter₂.mpr fun H h ↦ H.neg_mem (mem_iInter₂.mp hx _ h),
    fun {_ _} hx hy ↦ mem_iInter₂.mpr fun H h ↦ H.mul_mem (mem_iInter₂.mp hx _ h)
      (mem_iInter₂.mp hy _ h),
    fun {_} hx ↦ mem_iInter₂.mpr fun H h ↦ H.star_mem (mem_iInter₂.mp hx _ h)⟩⟩

instance instInhabited : Inhabited (WeakSubbrace S) := ⟨⊥⟩

@[simp, grind =] theorem mem_bot {a : S} : a ∈ (⊥ : WeakSubbrace S) ↔ a ∈ idempotents S := by rfl

@[simp, grind =] theorem coe_bot : ((⊥ : WeakSubbrace S) : Set S) = idempotents S := by rfl

@[simp] theorem mem_top (a : S) : a ∈ (⊤ : WeakSubbrace S) := trivial

@[simp, grind =] theorem coe_top : ((⊤ : WeakSubbrace S) : Set S) = Set.univ := by rfl

@[simp, grind =] theorem mem_inf {H K : WeakSubbrace S} {a} : a ∈ H ⊓ K ↔ a ∈ H ∧ a ∈ K := by rfl

@[simp, grind =] theorem mem_sInf {ℋ : Set (WeakSubbrace S)} {a : S} :
    a ∈ sInf ℋ ↔ ∀ H ∈ ℋ, a ∈ H := mem_iInter₂

noncomputable instance instCompleteLattice : CompleteLattice (WeakSubbrace S) :=
  { completeLatticeOfInf (WeakSubbrace S) fun _ ↦
      ⟨fun _ hH _ ha ↦ mem_sInf.mp ha _ hH, fun _ hK _ ha ↦ mem_sInf.mpr fun _ hH ↦ hK hH ha⟩ with
    bot := ⊥, bot_le := fun H _ ha ↦ H.idempotent_mem ha, top := ⊤, le_top := fun _ _ _ ↦ trivial,
    inf := (· ⊓ ·), le_inf := fun _ _ _ h1 h2 _ hx ↦ ⟨h1 hx, h2 hx⟩,
    inf_le_left := fun _ _ _ hx ↦ hx.1, inf_le_right := fun _ _ _ hx ↦ hx.2 }

/-- Weak sub-brace generated by a subset `X : Set S`. -/
def closure (X : Set S) : WeakSubbrace S := sInf {H : WeakSubbrace S | X ⊆ H}

theorem closure_def (X : Set S) : closure X = sInf {H : WeakSubbrace S | X ⊆ H} := by rfl

theorem subset_closure {X : Set S} : X ⊆ closure X := fun _ hx ↦ mem_sInf.mpr fun _ hH ↦ hH hx

@[simp, grind =] theorem closure_le {X : Set S} {H : WeakSubbrace S} : closure X ≤ H ↔ X ⊆ H :=
  ⟨fun h ↦ subset_closure.trans h, fun h ↦ sInf_le (s := {K : WeakSubbrace S | X ⊆ K}) h⟩
end WeakSubbrace
/-- A **left ideal** of $S$ is a full additive inverse subsemigroup closed under $\lambda_a$. -/
structure LeftIdeal (S : Type*) [WeakLeftBrace S] where
  /-- Underlying set. -/ carrier : Set S
  idempotents_subset' : idempotents S ⊆ carrier
  add_mem' : ∀ ⦃a b : S⦄, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  neg_mem' : ∀ ⦃a : S⦄, a ∈ carrier → -a ∈ carrier
  lambda_mem' : ∀ (a : S) ⦃x : S⦄, x ∈ carrier → lambdaFun a x ∈ carrier
namespace LeftIdeal
variable {S : Type*} [WeakLeftBrace S]
instance instSetLike : SetLike (LeftIdeal S) S where
  coe L := L.carrier; coe_injective L M h := by cases L; cases M; congr

instance instPartialOrder : PartialOrder (LeftIdeal S) := PartialOrder.ofSetLike (LeftIdeal S)

@[ext] theorem ext {L M : LeftIdeal S} (h : ∀ a : S, a ∈ L ↔ a ∈ M) : L = M := SetLike.ext h

theorem idempotent_mem (L : LeftIdeal S) {e} (he : e ∈ idempotents S) : e ∈ L :=
  L.idempotents_subset' he

theorem add_mem (L : LeftIdeal S) {a b} (ha : a ∈ L) (hb : b ∈ L) : a + b ∈ L := L.add_mem' ha hb

theorem neg_mem (L : LeftIdeal S) {a} (ha : a ∈ L) : -a ∈ L := L.neg_mem' ha

theorem sub_mem (L : LeftIdeal S) {a b} (ha : a ∈ L) (hb : b ∈ L) : a - b ∈ L :=
  AddInverseSemigroup.sub_eq_add_neg a b ▸ L.add_mem ha (L.neg_mem hb)

theorem lambdaFun_mem (L : LeftIdeal S) (a : S) {x} (hx : x ∈ L) : lambdaFun a x ∈ L :=
  L.lambda_mem' a hx

theorem mul_mem (L : LeftIdeal S) {a b} (ha : a ∈ L) (hb : b ∈ L) : a * b ∈ L :=
  mul_eq_add_lambdaFun a b ▸ L.add_mem ha (L.lambdaFun_mem a hb)

theorem star_mem (L : LeftIdeal S) {a} (ha : a ∈ L) : star a ∈ L :=
  star_eq_lambdaFun_star_neg a ▸ L.lambdaFun_mem (star a) (L.neg_mem ha)

/-- Reinterpret a left ideal as a weak sub-brace. -/
def toWeakSubbrace (L : LeftIdeal S) : WeakSubbrace S :=
  ⟨L.carrier, L.idempotents_subset', L.add_mem', L.neg_mem',
    fun {_ _} ha hb ↦ L.mul_mem ha hb, fun {_} ha ↦ L.star_mem ha⟩

@[simp, grind =] theorem mem_toWeakSubbrace (L : LeftIdeal S) {a} :
    a ∈ L.toWeakSubbrace ↔ a ∈ L := by rfl

@[simp, grind =] theorem coe_toWeakSubbrace (L : LeftIdeal S) :
    (L.toWeakSubbrace : Set S) = (L : Set S) := by rfl

instance instWeakLeftBraceSubtype (L : LeftIdeal S) : WeakLeftBrace L :=
  inferInstanceAs (WeakLeftBrace L.toWeakSubbrace)

theorem isDual_subtype (hD : IsDual S) (L : LeftIdeal S) : IsDual L :=
  isDual_iff_mul_star_eq_star_mul.mpr fun x ↦ Subtype.ext (hD.mul_star_eq_star_mul x.val)

/-- Equality $(L : \mathrm{Set}\, S) + M = L \cdot M$ for left ideals $L, M$ of $S$. -/
theorem add_eq_mul_set (L M : LeftIdeal S) :
    (L : Set S) + (M : Set S) = (L : Set S) * (M : Set S) := by
  ext x; simp only [Set.mem_add, Set.mem_mul, SetLike.mem_coe]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha, lambdaFun (star a) b, M.lambdaFun_mem (star a) hb,
      h ▸ (add_eq_mul_lambdaFun_star a b).symm⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha, lambdaFun a b, M.lambdaFun_mem a hb,
      h ▸ (mul_eq_add_lambdaFun a b).symm⟩⟩
end LeftIdeal
/-- A **strong left ideal** of $S$ is a left ideal additively normal in $(S, +)$. -/
structure StrongLeftIdeal (S : Type*) [WeakLeftBrace S] extends LeftIdeal S where
  add_normal' : ∀ (a : S) ⦃x : S⦄, x ∈ carrier → -a + x + a ∈ carrier
namespace StrongLeftIdeal
variable {S : Type*} [WeakLeftBrace S]
theorem toLeftIdeal_injective :
    Function.Injective (toLeftIdeal : StrongLeftIdeal S → LeftIdeal S) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl

instance instSetLike : SetLike (StrongLeftIdeal S) S where
  coe L := L.carrier; coe_injective _ _ h := toLeftIdeal_injective (SetLike.coe_injective h)

instance instPartialOrder : PartialOrder (StrongLeftIdeal S) :=
  PartialOrder.ofSetLike (StrongLeftIdeal S)

@[ext] theorem ext {L M : StrongLeftIdeal S} (h : ∀ a : S, a ∈ L ↔ a ∈ M) : L = M := SetLike.ext h

/-- Reinterpret a strong left ideal as a weak sub-brace. -/
def toWeakSubbrace (L : StrongLeftIdeal S) : WeakSubbrace S := L.toLeftIdeal.toWeakSubbrace

@[simp, grind =] theorem mem_toLeftIdeal (L : StrongLeftIdeal S) {a} :
    a ∈ L.toLeftIdeal ↔ a ∈ L := by rfl

@[simp, grind =] theorem coe_toLeftIdeal (L : StrongLeftIdeal S) :
    (L.toLeftIdeal : Set S) = (L : Set S) := by rfl

@[simp, grind =] theorem mem_toWeakSubbrace (L : StrongLeftIdeal S) {a} :
    a ∈ L.toWeakSubbrace ↔ a ∈ L := by rfl

@[simp, grind =] theorem coe_toWeakSubbrace (L : StrongLeftIdeal S) :
    (L.toWeakSubbrace : Set S) = (L : Set S) := by rfl

theorem idempotent_mem (L : StrongLeftIdeal S) {e} (he : e ∈ idempotents S) : e ∈ L :=
  L.idempotents_subset' he

theorem add_mem (L : StrongLeftIdeal S) {a b} (ha : a ∈ L) (hb : b ∈ L) : a + b ∈ L :=
  L.add_mem' ha hb

theorem neg_mem (L : StrongLeftIdeal S) {a} (ha : a ∈ L) : -a ∈ L := L.neg_mem' ha

theorem conj_add_mem (L : StrongLeftIdeal S) (a) {x} (hx : x ∈ L) : a + x + -a ∈ L := by
  have h := L.add_normal' (-a) hx; rwa [AddInverseSemigroup.neg_neg] at h

/-- For a full additive inverse subsemigroup $N$ of $S$, `AddInverseSemigroup.IsNormalSubset N`
holds iff $-a + x + a \in N$ for all $a \in S, x \in N$. -/
theorem isAddNormalSubset_iff_conj {N : Set S} (hE : AddInverseSemigroup.idempotents S ⊆ N)
    (hadd : ∀ ⦃a b : S⦄, a ∈ N → b ∈ N → a + b ∈ N) (hneg : ∀ ⦃a : S⦄, a ∈ N → -a ∈ N) :
    AddInverseSemigroup.IsNormalSubset N ↔ ∀ (a : S) ⦃x : S⦄, x ∈ N → -a + x + a ∈ N := by
  have hC := AddInverseSemigroup.isAddCliffordSemigroup_iff_multiplicative.mp
    (isAddCliffordSemigroup S)
  rw [isNormalSubset_iff_multiplicative, hC.isNormalSubset_iff]
  exact ⟨fun ⟨_, _, hconj⟩ a x hx ↦ hconj hx (Multiplicative.ofAdd a), fun h ↦
    ⟨fun e he ↦ hE (congrArg Multiplicative.toAdd he),
      ⟨fun {_ _} ha hb ↦ hadd ha hb, fun {_} ha ↦ hneg ha⟩, fun n hn a ↦ h a.toAdd hn⟩⟩

theorem isAddNormalSubset (L : StrongLeftIdeal S) :
    AddInverseSemigroup.IsNormalSubset (L : Set S) := (isAddNormalSubset_iff_conj
      (fun _ he ↦ L.idempotent_mem (mem_add_idempotents_iff_mem_mul_idempotents.mp he))
      L.add_mem' L.neg_mem').mpr L.add_normal'
end StrongLeftIdeal
/-- A **(two-sided) ideal** of $S$ is a strong left ideal closed under $x \mapsto a^* x a$. -/
structure Ideal (S : Type*) [WeakLeftBrace S] extends StrongLeftIdeal S where
  mul_normal' : ∀ (a : S) ⦃x : S⦄, x ∈ carrier → star a * x * a ∈ carrier
namespace Ideal
variable {S : Type*} [WeakLeftBrace S]
theorem toStrongLeftIdeal_injective :
    Function.Injective (toStrongLeftIdeal : Ideal S → StrongLeftIdeal S) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl

instance instSetLike : SetLike (Ideal S) S where
  coe I := I.carrier; coe_injective _ _ h := toStrongLeftIdeal_injective (SetLike.coe_injective h)

instance instPartialOrder : PartialOrder (Ideal S) := PartialOrder.ofSetLike (Ideal S)

@[ext] theorem ext {I J : Ideal S} (h : ∀ a : S, a ∈ I ↔ a ∈ J) : I = J := SetLike.ext h

/-- Reinterpret an ideal as a weak sub-brace. -/
def toWeakSubbrace (I : Ideal S) : WeakSubbrace S := I.toStrongLeftIdeal.toWeakSubbrace

@[simp, grind =] theorem mem_toStrongLeftIdeal (I : Ideal S) {a} :
    a ∈ I.toStrongLeftIdeal ↔ a ∈ I := by rfl

@[simp, grind =] theorem coe_toStrongLeftIdeal (I : Ideal S) :
    (I.toStrongLeftIdeal : Set S) = I := by rfl

@[grind =] theorem mem_toLeftIdeal (I : Ideal S) {a} :
    a ∈ I.toLeftIdeal ↔ a ∈ I := by rfl

@[simp, grind =] theorem coe_toLeftIdeal (I : Ideal S) : (I.toLeftIdeal : Set S) = I := rfl

@[simp, grind =] theorem mem_toWeakSubbrace (I : Ideal S) {a} :
    a ∈ I.toWeakSubbrace ↔ a ∈ I := by rfl

@[simp, grind =] theorem coe_toWeakSubbrace (I : Ideal S) :
    (I.toWeakSubbrace : Set S) = I := by rfl

theorem idempotents_subset (I : Ideal S) : idempotents S ⊆ I := I.idempotents_subset'

theorem idempotent_mem (I : Ideal S) {e} (he : e ∈ idempotents S) : e ∈ I :=
  I.idempotents_subset' he

theorem add_mem (I : Ideal S) {a b} (ha : a ∈ I) (hb : b ∈ I) : a + b ∈ I := I.add_mem' ha hb

theorem neg_mem (I : Ideal S) {a} (ha : a ∈ I) : -a ∈ I := I.neg_mem' ha

theorem sub_mem (I : Ideal S) {a b} (ha : a ∈ I) (hb : b ∈ I) : a - b ∈ I :=
  I.toLeftIdeal.sub_mem ha hb

theorem mul_mem (I : Ideal S) {a b} (ha : a ∈ I) (hb : b ∈ I) : a * b ∈ I :=
  I.toLeftIdeal.mul_mem ha hb

theorem star_mem (I : Ideal S) {a} (ha : a ∈ I) : star a ∈ I := I.toLeftIdeal.star_mem ha

theorem lambdaFun_mem (I : Ideal S) (a) {x} (hx : x ∈ I) : lambdaFun a x ∈ I := I.lambda_mem' a hx

theorem add_conj_mem (I : Ideal S) {x} (hx : x ∈ I) (a) : -a + x + a ∈ I := I.add_normal' a hx

theorem conj_add_mem (I : Ideal S) (a) {x} (hx : x ∈ I) : a + x + -a ∈ I :=
  I.toStrongLeftIdeal.conj_add_mem a hx

theorem mul_conj_mem (I : Ideal S) {x} (hx : x ∈ I) (a) : star a * x * a ∈ I := I.mul_normal' a hx

theorem conj_mul_mem (I : Ideal S) (a) {x} (hx : x ∈ I) : a * x * star a ∈ I := by
  have h := I.mul_normal' (star a) hx; rwa [star_star] at h

theorem addNormalSubset (I : Ideal S) : AddInverseSemigroup.IsNormalSubset (I : Set S) :=
  I.toStrongLeftIdeal.isAddNormalSubset

theorem mulNormalSubset (hD : IsDual S) (I : Ideal S) :
    InverseSemigroup.IsNormalSubset (I : Set S) := hD.toClifford.isNormalSubset_iff.mpr
    ⟨I.idempotents_subset, ⟨fun {_ _} ha hb ↦ I.mul_mem ha hb, fun {_} ha ↦ I.star_mem ha⟩,
      fun _ hn a ↦ I.mul_conj_mem hn a⟩

theorem isIdeal_iff_isNormalSubset (hD : IsDual S) (N : Set S) :
    (∃ I : Ideal S, (I : Set S) = N) ↔ AddInverseSemigroup.IsNormalSubset N ∧
      (∀ (a : S) ⦃x : S⦄, x ∈ N → lambdaFun a x ∈ N) ∧ InverseSemigroup.IsNormalSubset N := by
  refine ⟨fun ⟨I, hEq⟩ ↦ hEq ▸ ⟨I.addNormalSubset, I.lambda_mem', I.mulNormalSubset hD⟩,
    fun ⟨hAdd, hLam, hMul⟩ ↦ ?_⟩
  have hAddM := isNormalSubset_iff_multiplicative.mp hAdd
  refine ⟨⟨⟨⟨N, fun e he ↦ hAdd.1 (mem_add_idempotents_iff_mem_mul_idempotents.mpr he),
    fun _ _ ha hb ↦ hAddM.mul_mem ha hb, fun _ ha ↦ hAdd.2.1 ha, hLam⟩,
    fun a _ hx ↦ hAddM.star_conj_mem hx (Multiplicative.ofAdd a)⟩,
    fun a _ hx ↦ hMul.star_conj_mem hx a⟩, rfl⟩

instance instWeakLeftBraceSubtype (I : Ideal S) : WeakLeftBrace I :=
  inferInstanceAs (WeakLeftBrace I.toWeakSubbrace)

/-- Canonical inclusion homomorphism `I → S` of an ideal. -/
def subtype (I : Ideal S) : WeakLeftBraceHom I S := ⟨⟨Subtype.val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem subtype_apply (I : Ideal S) (x : I) : I.subtype x = x.val := by rfl

theorem isDual_subtype (hD : IsDual S) (I : Ideal S) : IsDual I :=
  isDual_iff_mul_star_eq_star_mul.mpr fun x ↦ Subtype.ext (hD.mul_star_eq_star_mul x.val)

instance instBot : Bot (Ideal S) :=
  ⟨⟨⟨⟨idempotents S, Set.Subset.rfl, fun {_ _} h₁ h₂ ↦ by exact idem_add_idem_mem h₁ h₂,
      fun {_} h ↦ by exact idem_neg_mem h, fun a _ hx ↦ lambdaFun_mem_idempotents a hx⟩,
    fun a x hx ↦ by
      rw [add_assoc (-a) x a, mem_idem_add_comm hx a, ← add_assoc, ← idem_eq_neg_add]
      exact idem_add_idem_mem (add_idem_mem_mul_idempotents a) hx⟩,
    fun a _ hx ↦ conj_mem_idempotents a hx⟩⟩

instance instTop : Top (Ideal S) :=
  ⟨⟨⟨⟨Set.univ, Set.subset_univ _, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ _ ↦ trivial⟩, fun _ _ _ ↦ trivial⟩, fun _ _ _ ↦ trivial⟩⟩

instance instInf : Min (Ideal S) :=
  ⟨fun I J ↦ ⟨⟨⟨I ∩ J, Set.subset_inter I.idempotents_subset J.idempotents_subset,
      fun _ _ hx hy ↦ ⟨I.add_mem hx.1 hy.1, J.add_mem hx.2 hy.2⟩,
      fun _ hx ↦ ⟨I.neg_mem hx.1, J.neg_mem hx.2⟩,
      fun a _ hx ↦ ⟨I.lambdaFun_mem a hx.1, J.lambdaFun_mem a hx.2⟩⟩,
    fun a _ hx ↦ ⟨I.add_conj_mem hx.1 a, J.add_conj_mem hx.2 a⟩⟩,
    fun a _ hx ↦ ⟨I.mul_conj_mem hx.1 a, J.mul_conj_mem hx.2 a⟩⟩⟩

instance instInfSet : InfSet (Ideal S) :=
  ⟨fun ℐ ↦ ⟨⟨⟨⋂ I ∈ ℐ, (I : Set S), fun _ he ↦ mem_iInter₂.mpr fun I _ ↦ I.idempotent_mem he,
      fun {_ _} hx hy ↦ mem_iInter₂.mpr fun I h ↦ I.add_mem (mem_iInter₂.mp hx _ h)
        (mem_iInter₂.mp hy _ h),
      fun {_} hx ↦ mem_iInter₂.mpr fun I h ↦ I.neg_mem (mem_iInter₂.mp hx _ h),
      fun a {_} hx ↦ mem_iInter₂.mpr fun I h ↦ I.lambdaFun_mem a (mem_iInter₂.mp hx _ h)⟩,
    fun a {_} hx ↦ mem_iInter₂.mpr fun I h ↦ I.add_conj_mem (mem_iInter₂.mp hx _ h) a⟩,
    fun a {_} hx ↦ mem_iInter₂.mpr fun I h ↦ I.mul_conj_mem (mem_iInter₂.mp hx _ h) a⟩⟩

instance instInhabited : Inhabited (Ideal S) := ⟨⊥⟩

@[simp, grind =] theorem mem_bot {a : S} : a ∈ (⊥ : Ideal S) ↔ a ∈ idempotents S := by rfl

@[simp, grind =] theorem coe_bot : ((⊥ : Ideal S) : Set S) = idempotents S := by rfl

@[simp] theorem mem_top (a : S) : a ∈ (⊤ : Ideal S) := trivial

@[simp, grind =] theorem coe_top : ((⊤ : Ideal S) : Set S) = Set.univ := by rfl

@[simp, grind =] theorem mem_inf {I J : Ideal S} {a} : a ∈ I ⊓ J ↔ a ∈ I ∧ a ∈ J := by rfl

@[simp, grind =] theorem mem_sInf {ℐ : Set (Ideal S)} {a : S} :
    a ∈ sInf ℐ ↔ ∀ I ∈ ℐ, a ∈ I := mem_iInter₂

noncomputable instance instCompleteLattice : CompleteLattice (Ideal S) :=
  { completeLatticeOfInf (Ideal S) fun _ ↦
      ⟨fun _ hI _ ha ↦ mem_sInf.mp ha _ hI, fun _ hK _ ha ↦ mem_sInf.mpr fun _ hI ↦ hK hI ha⟩ with
    bot := ⊥, bot_le := fun I _ ha ↦ I.idempotent_mem ha, top := ⊤, le_top := fun _ _ _ ↦ trivial,
    inf := (· ⊓ ·), le_inf := fun _ _ _ h1 h2 _ hx ↦ ⟨h1 hx, h2 hx⟩,
    inf_le_left := fun _ _ _ hx ↦ hx.1, inf_le_right := fun _ _ _ hx ↦ hx.2 }

private lemma swap_sum_mem (I J : Ideal S) {v u : S} (hv : v ∈ J) (hu : u ∈ I) :
    v + u ∈ (I : Set S) + (J : Set S) := by
  have heq : (v + u - v) + v = v + u := by
    rw [AddInverseSemigroup.sub_eq_add_neg, add_assoc, ← idem_eq_neg_add, add_assoc,
      ← add_idem_comm v u, ← add_assoc, add_idem_self]
  exact ⟨_, AddInverseSemigroup.sub_eq_add_neg (v + u) v ▸ I.conj_add_mem v hu, v, hv, heq⟩

private lemma add_set_comm (I J : Ideal S) :
    (I : Set S) + (J : Set S) = (J : Set S) + (I : Set S) := Set.ext fun _ ↦
    ⟨fun hx ↦ let ⟨_, hu, _, hv, h⟩ := Set.mem_add.mp hx; h ▸ swap_sum_mem J I hu hv,
     fun hx ↦ let ⟨_, hv, _, hu, h⟩ := Set.mem_add.mp hx; h ▸ swap_sum_mem I J hv hu⟩

/-- In a dual weak left brace, the sum `(I : Set S) + (J : Set S)` forms an ideal. -/
def sumIdeal (hD : IsDual S) (I J : Ideal S) : Ideal S where
  carrier := (I : Set S) + (J : Set S)
  idempotents_subset' e he :=
    Set.mem_add.mpr ⟨e, I.idempotent_mem he, e, J.idempotent_mem he, mem_add_idem he⟩
  add_mem' {_ _} hx hy := by
    obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := Set.mem_add.mp hx
    obtain ⟨u₂, hu₂, v₂, hv₂, rfl⟩ := Set.mem_add.mp hy
    obtain ⟨u', hu', v', hv', hvu⟩ := Set.mem_add.mp (swap_sum_mem I J hv₁ hu₂)
    exact Set.mem_add.mpr ⟨u₁ + u', I.add_mem hu₁ hu', v' + v₂, J.add_mem hv' hv₂,
      by simp only [add_assoc]; rw [← add_assoc u', hvu]; simp only [add_assoc]⟩
  neg_mem' {_} hx := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hx
    rw [AddInverseSemigroup.neg_add_rev, add_set_comm I J]
    exact Set.mem_add.mpr ⟨-v, J.neg_mem hv, -u, I.neg_mem hu, rfl⟩
  lambda_mem' a {_} hx := by
    obtain ⟨_, hu, _, hv, rfl⟩ := Set.mem_add.mp hx; rw [lambdaFun_add]
    exact Set.mem_add.mpr ⟨_, I.lambdaFun_mem a hu, _, J.lambdaFun_mem a hv, rfl⟩
  add_normal' a {_} hx := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hx
    refine Set.mem_add.mpr ⟨-a + u + a, I.add_conj_mem hu a, -a + v + a, J.add_conj_mem hv a, ?_⟩
    simp only [add_assoc]; rw [← add_assoc a (-a) (v + a), ← idem_eq_add_neg,
      ← add_assoc (AddInverseSemigroup.idem a) v, add_idem_comm a v, add_assoc v, idem_add_self]
  mul_normal' a {x} hx := by
    rw [← I.coe_toLeftIdeal, ← J.coe_toLeftIdeal, LeftIdeal.add_eq_mul_set] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hx
    have hc := hD.toClifford (a * star a) (InverseSemigroup.mul_star_self_mem_idempotents a) v
    rw [← I.coe_toLeftIdeal, ← J.coe_toLeftIdeal, LeftIdeal.add_eq_mul_set]
    refine Set.mem_mul.mpr ⟨_, I.mul_conj_mem hu a, _, J.mul_conj_mem hv a, ?_⟩
    calc (star a * u * a) * (star a * v * a)
        = star a * u * ((a * star a) * v * a) := by simp only [mul_assoc]
      _ = star a * (u * v) * a := by
          rw [hc, mul_assoc v (a * star a) a, mul_star_mul_self]; simp only [mul_assoc]

@[simp, grind =] theorem coe_sumIdeal (hD : IsDual S) (I J : Ideal S) :
    (sumIdeal hD I J : Set S) = (I : Set S) + (J : Set S) := by rfl

@[simp, grind =] theorem mem_sumIdeal_iff (hD : IsDual S) (I J : Ideal S) {x : S} :
    x ∈ sumIdeal hD I J ↔ x ∈ (I : Set S) + (J : Set S) := by rfl

theorem sup_eq_sumIdeal (hD : IsDual S) (I J : Ideal S) : I ⊔ J = sumIdeal hD I J := by
  refine le_antisymm (sup_le
    (fun u hu ↦ Set.mem_add.mpr ⟨u, hu, _, J.idempotent_mem (add_idem_mem_mul_idempotents u),
      add_idem_self u⟩)
    (fun v hv ↦ Set.mem_add.mpr ⟨_, I.idempotent_mem (add_idem_mem_mul_idempotents v), v, hv,
      idem_add_self v⟩))
    (fun _ hx ↦ let ⟨_, hu, _, hv, h⟩ := Set.mem_add.mp hx
      h ▸ (I ⊔ J).add_mem ((le_sup_left : I ≤ I ⊔ J) hu) ((le_sup_right : J ≤ I ⊔ J) hv))

theorem coe_sup_add (hD : IsDual S) (I J : Ideal S) :
    ((I ⊔ J : Ideal S) : Set S) = (I : Set S) + (J : Set S) := by
  rw [sup_eq_sumIdeal hD, coe_sumIdeal]

theorem coe_sup_mul (hD : IsDual S) (I J : Ideal S) :
    ((I ⊔ J : Ideal S) : Set S) = (I : Set S) * (J : Set S) := by
  rw [coe_sup_add hD, ← I.coe_toLeftIdeal, ← J.coe_toLeftIdeal, LeftIdeal.add_eq_mul_set]
end Ideal
section SocleAux
variable {S : Type*} [WeakLeftBrace S]
private lemma add_idem_lambdaFun (c a : S) :
    AddInverseSemigroup.idem c + lambdaFun c a = lambdaFun c a := by
  rw [idem_eq_neg_add, lambdaFun_apply, ← add_assoc (-c + c) (-c), neg_add_add_self]

private theorem socle_star_eq_neg (hD : IsDual S) {a : S}
    (ha : ∀ b : S, a + b = a * b ∧ a + b = b + a) : star a = -a := by
  rw [← idem_add_self (star a), hD.idem_star a, idem_eq_neg_add, add_assoc, (ha (star a)).1,
    ← lambdaFun_apply, lambdaFun_star_self]

private lemma socle_lambdaFun_comm {a : S} (ha : ∀ b : S, a + b = a * b ∧ a + b = b + a)
    (c b : S) : lambdaFun c a + b = b + lambdaFun c a := by
  have hcb : AddInverseSemigroup.idem c + b = lambdaFun c (lambdaFun (star c) b) := by
    rw [← lambdaFun_mul, lambdaFun_idem_eq_add (InverseSemigroup.mul_star_self_mem_idempotents c),
      mul_star_self, ← idem_eq_neg_add]
  have hlam : lambdaFun c a + (AddInverseSemigroup.idem c + b) =
      (AddInverseSemigroup.idem c + b) + lambdaFun c a := by
    rw [hcb, ← lambdaFun_add, (ha _).2, lambdaFun_add]
  calc lambdaFun c a + b = lambdaFun c a + (AddInverseSemigroup.idem c + b) := by
        rw [← add_assoc, ← add_idem_comm c, add_idem_lambdaFun]
    _ = b + lambdaFun c a := by rw [hlam, add_idem_comm c b, add_assoc, add_idem_lambdaFun]

private lemma socle_conj_eq_lambdaFun {a : S} (ha : ∀ b : S, a + b = a * b ∧ a + b = b + a)
    (c : S) : c * a * star c = lambdaFun c a := by
  rw [mul_assoc, ← (ha (star c)).1, mul_add, mul_eq_add_lambdaFun,
    (socle_lambdaFun_comm ha c c).symm, mul_star_self, ← idem_eq_neg_add,
    AddInverseSemigroup.sub_eq_add_neg, add_assoc (lambdaFun c a) c (-c), ← idem_eq_add_neg,
    add_assoc, idem_add_idem, ← add_idem_comm, add_idem_lambdaFun]

private lemma socle_lambdaFun_mem (hD : IsDual S) {a : S}
    (ha : ∀ b : S, a + b = a * b ∧ a + b = b + a) (c b : S) :
    lambdaFun c a + b = lambdaFun c a * b ∧ lambdaFun c a + b = b + lambdaFun c a := by
  refine ⟨?_, socle_lambdaFun_comm ha c b⟩; have hc := add_idem_mem_mul_idempotents c
  have hid_lam : AddInverseSemigroup.idem (lambdaFun c a) =
      AddInverseSemigroup.idem (lambdaFun c a) + AddInverseSemigroup.idem c := by
    rw [idem_lambdaFun_eq_idem_mul, hD.idem_mul,
      add_eq_mul_of_mem_idempotents (mul_mem_idempotents hc (add_idem_mem_mul_idempotents a)) hc,
      mul_assoc, hD.idem_comm a (AddInverseSemigroup.idem c), ← mul_assoc,
      InverseSemigroup.mem_idempotents_iff.mp hc, ← hD.idem_mul]
  have hlam_b : lambdaFun (lambdaFun c a) b = AddInverseSemigroup.idem (lambdaFun c a) + b := by
    conv_lhs => rw [← socle_conj_eq_lambdaFun ha c]
    rw [lambdaFun_mul, lambdaFun_mul, lambdaFun_apply a, ← (ha _).1, ← add_assoc,
      ← idem_eq_neg_add, lambdaFun_add, ← lambdaFun_mul,
      lambdaFun_idem_eq_add (InverseSemigroup.mul_star_self_mem_idempotents c), mul_star_self,
      ← idem_eq_neg_add, lambdaFun_idem, ← add_assoc, ← hid_lam]
  rw [mul_eq_add_lambdaFun, hlam_b, ← add_assoc, add_idem_self]
end SocleAux
section Socle
variable (S : Type*) [WeakLeftBrace S]
/-- The **socle** $\mathrm{Soc}(S) = \{a \in S \mid \forall b \in S,\, a + b = a \cdot b \land
a + b = b + a\}$ of a dual weak left brace $S$, bundled as an `Ideal S`. -/
def socle (hD : IsDual S) : Ideal S where
  carrier := {a : S | ∀ b : S, a + b = a * b ∧ a + b = b + a}
  idempotents_subset' e he b := ⟨idem_add_eq_mul he b, mem_idem_add_comm he b⟩
  add_mem' {a c} ha hc b := ⟨by rw [add_assoc, (hc b).1, (ha (c * b)).1, (ha c).1, mul_assoc],
      by rw [add_assoc, (hc b).2, ← add_assoc, (ha b).2, add_assoc]⟩
  neg_mem' {a} ha b := by
    have ha_id := add_idem_mem_mul_idempotents a
    refine ⟨?_, by simpa only [AddInverseSemigroup.neg_add_rev, AddInverseSemigroup.neg_neg] using
      (congrArg (fun x ↦ -x) (ha (-b)).2).symm⟩
    calc -a + b = (-a + AddInverseSemigroup.idem a) + b := by rw [← idem_neg a, add_idem_self]
      _ = -a * b := by
          rw [add_assoc, idem_add_eq_mul ha_id, idem_eq_mul_star_self, InverseSemigroup.idem_def,
            mul_assoc, ← (ha (star a * b)).1, ← add_assoc, ← idem_eq_neg_add,
            idem_add_eq_mul ha_id, hD.idem_eq_star_mul a, ← mul_assoc (star a * a) (star a) b,
            InverseSemigroup.star_mul_self_mul_star, socle_star_eq_neg hD ha]
  add_normal' c {a} ha b := by
    rw [add_assoc (-c) a c, (ha c).2, ← add_assoc, ← idem_eq_neg_add c]
    refine ⟨?_, by rw [add_assoc, (ha b).2, ← add_assoc, add_idem_comm c b, add_assoc]⟩
    rw [add_assoc, (ha b).1, idem_add_eq_mul (add_idem_mem_mul_idempotents c), ← mul_assoc,
      idem_add_eq_mul (add_idem_mem_mul_idempotents c)]
  lambda_mem' c {_} ha := socle_lambdaFun_mem hD ha c
  mul_normal' c {x} ha := (by simpa only [star_star] using socle_conj_eq_lambdaFun ha (star c) :
      star c * x * c = lambdaFun (star c) x) ▸ socle_lambdaFun_mem hD ha (star c)

@[grind =] theorem mem_socle_iff (hD : IsDual S) {a : S} :
    a ∈ socle S hD ↔ ∀ b : S, a + b = a * b ∧ a + b = b + a := by rfl
end Socle
end Substructures
end WeakLeftBrace

/-! ### 4. Kernels, Congruences, and Quotients by Ideals -/
section Quotients
namespace WeakLeftBraceHom
section
open WeakLeftBrace
/-- The **kernel** of $f : S \to T$ is the ideal $\{a \in S \mid f(a) \in E(T)\}$. -/
def ker {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T] (f : WeakLeftBraceHom S T) :
    Ideal S where
  carrier := {a : S | f a ∈ InverseSemigroup.idempotents T}
  idempotents_subset' _ he := InverseSemigroup.mem_idempotents_iff.mpr <| by
    rw [← f.map_mul, InverseSemigroup.mem_idempotents_iff.mp he]
  add_mem' {_ _} ha hb := by dsimp; rw [f.map_add]; exact idem_add_idem_mem ha hb
  neg_mem' {_} ha := by dsimp; rw [f.map_neg]; exact idem_neg_mem ha
  lambda_mem' c {_} ha := by dsimp; rw [f.map_lambdaFun]; exact lambdaFun_mem_idempotents _ ha
  add_normal' c {_} ha := by
    dsimp; rw [f.map_add, f.map_add, f.map_neg, add_assoc, mem_idem_add_comm ha (f c),
      ← add_assoc, ← idem_eq_neg_add]; exact idem_add_idem_mem (add_idem_mem_mul_idempotents _) ha
  mul_normal' c {_} ha := by
    dsimp; rw [f.map_mul, f.map_mul, f.map_star]
    exact InverseSemigroup.conj_mem_idempotents (f c) ha

@[simp, grind =] theorem mem_ker {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (f : WeakLeftBraceHom S T) {a : S} :
    a ∈ f.ker ↔ f a ∈ InverseSemigroup.idempotents T := by rfl
end
end WeakLeftBraceHom
namespace WeakLeftBrace.Ideal
variable {S : Type*} [WeakLeftBrace S]
open _root_.AddInverseSemigroup (add_neg_add_self idem_eq_add_neg idem_add_self idem_idem neg_idem)
theorem neg_add_mem_iff_star_mul_mem (I : Ideal S) {a b : S}
    (h : AddInverseSemigroup.idem a = AddInverseSemigroup.idem b) : -a + b ∈ I ↔ star a * b ∈ I :=
  ⟨fun hab ↦ (by rw [lambdaFun_add, ← star_eq_lambdaFun_star_neg, ← mul_eq_add_lambdaFun] :
      lambdaFun (star a) (-a + b) = star a * b) ▸ I.lambdaFun_mem (star a) hab,
   fun hab ↦ (by
      rw [lambdaFun_apply, ← mul_assoc, ← InverseSemigroup.idem_def, ← idem_eq_mul_star_self,
        ← idem_add_eq_mul (add_idem_mem_mul_idempotents a), h, idem_add_self] :
      lambdaFun a (star a * b) = -a + b) ▸ I.lambdaFun_mem a hab⟩

/-- Additive congruence on $S$ induced by an ideal $I$. -/
def addCon (I : Ideal S) : AddCon S where
  r a b := AddInverseSemigroup.idem a = AddInverseSemigroup.idem b ∧ -a + b ∈ I
  iseqv :=
    { refl := fun a ↦ ⟨rfl, idem_eq_neg_add a ▸ I.idempotent_mem (add_idem_mem_mul_idempotents a)⟩
      symm := fun {a b} h ↦ ⟨h.1.symm, by
        have hn := I.neg_mem h.2
        rwa [AddInverseSemigroup.neg_add_rev, AddInverseSemigroup.neg_neg] at hn⟩
      trans := fun {a b c} h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, by
        simpa only [add_assoc (-a) b, ← add_assoc b (-b), ← idem_eq_add_neg, h₂.1,
          idem_add_self] using I.add_mem h₁.2 h₂.2⟩ }
  add' {a₁ a₂ b₁ b₂} h₁ h₂ := ⟨by rw [idem_add, idem_add, h₁.1, h₂.1], by
    have heq : (-b₁ + (-a₁ + a₂) + b₁) + (-b₁ + b₂) = -(a₁ + b₁) + (a₂ + b₂) := by
      rw [add_assoc (-b₁ + (-a₁ + a₂)) b₁, ← add_assoc b₁ (-b₁), ← idem_eq_add_neg, h₂.1,
        idem_add_self, AddInverseSemigroup.neg_add_rev]; simp only [add_assoc]
    exact heq ▸ I.add_mem (I.add_conj_mem h₁.2 b₁) h₂.2⟩

@[simp, grind =] theorem addCon_rel_iff (I : Ideal S) {a b : S} :
    addCon I a b ↔ AddInverseSemigroup.idem a = AddInverseSemigroup.idem b ∧ -a + b ∈ I := by rfl

/-- Multiplicative congruence on a dual weak left brace $S$ induced by an ideal $I$. -/
def con (hD : IsDual S) (I : Ideal S) : Con S :=
  InverseSemigroup.normalCon hD.toClifford (I.mulNormalSubset hD)

theorem con_eq_normalCon (hD : IsDual S) (I : Ideal S) :
    con hD I = InverseSemigroup.normalCon hD.toClifford (I.mulNormalSubset hD) := by rfl

@[simp, grind =] theorem con_rel_iff (hD : IsDual S) (I : Ideal S) {a b : S} :
    con hD I a b ↔ AddInverseSemigroup.idem a = AddInverseSemigroup.idem b ∧ -a + b ∈ I := by
  rw [con_eq_normalCon, InverseSemigroup.normalCon_rel_iff,
    ← idem_eq_mul_star_self a, ← idem_eq_mul_star_self b]
  exact ⟨fun ⟨h, hm⟩ ↦ ⟨h, (I.neg_add_mem_iff_star_mul_mem h).mpr hm⟩,
    fun ⟨h, ha⟩ ↦ ⟨h, (I.neg_add_mem_iff_star_mul_mem h).mp ha⟩⟩

theorem con_rel_iff_addCon (hD : IsDual S) (I : Ideal S) {a b : S} :
    con hD I a b ↔ addCon I a b := (con_rel_iff hD I).trans (addCon_rel_iff I).symm

theorem con_neg (hD : IsDual S) (I : Ideal S) {a b : S} (h : con hD I a b) :
    con hD I (-a) (-b) := by
  rw [con_rel_iff] at h ⊢; refine ⟨by rw [idem_neg, idem_neg, h.1], ?_⟩
  have h1 : -b + a ∈ I := by
    have hn := I.neg_mem h.2
    rwa [AddInverseSemigroup.neg_add_rev, AddInverseSemigroup.neg_neg] at hn
  have heq : a + (-b + a) + -a = -(-a) + -b := by
    rw [← add_assoc a (-b) a, add_assoc (a + -b) a (-a), ← idem_eq_add_neg, h.1, ← idem_neg b,
      add_assoc, add_idem_self, AddInverseSemigroup.neg_neg]
  exact heq ▸ I.conj_add_mem a h1

/-- Setoid on $S$ underlying the ideal congruence `con hD I`. -/
def setoid (hD : IsDual S) (I : Ideal S) : Setoid S := (con hD I).toSetoid

theorem setoid_iff (hD : IsDual S) (I : Ideal S) {a b : S} : (setoid hD I).r a b ↔
    AddInverseSemigroup.idem a = AddInverseSemigroup.idem b ∧ -a + b ∈ I := con_rel_iff hD I

/-- Quotient dual weak left brace $S / I$, wrapping `(con hD I).Quotient`. -/
@[ext] structure Quotient (hD : IsDual S) (I : Ideal S) where ofConQuotient ::
  /-- Underlying congruence quotient. -/ toConQuotient : (con hD I).Quotient
namespace Quotient
variable (hD : IsDual S) (I : Ideal S)
instance instAdd : Add (Quotient hD I) := ⟨fun x y ↦ ⟨Con.liftOn₂ x.toConQuotient y.toConQuotient
  (fun a b ↦ ((a + b : S) : (con hD I).Quotient)) fun _ _ _ _ h₁ h₂ ↦ (con hD I).eq.mpr
    ((con_rel_iff_addCon hD I).mpr ((addCon I).add ((con_rel_iff_addCon hD I).mp h₁)
      ((con_rel_iff_addCon hD I).mp h₂)))⟩⟩

instance instNeg : Neg (Quotient hD I) :=
  ⟨fun x ↦ ⟨Con.liftOn x.toConQuotient (fun a ↦ ((-a : S) : (con hD I).Quotient))
    fun _ _ h ↦ (con hD I).eq.mpr (con_neg hD I h)⟩⟩

instance instSub : Sub (Quotient hD I) := ⟨fun x y ↦ ⟨Con.liftOn₂ x.toConQuotient y.toConQuotient
  (fun a b ↦ ((a - b : S) : (con hD I).Quotient)) fun _ _ _ _ h₁ h₂ ↦ (con hD I).eq.mpr <| by
    rw [AddInverseSemigroup.sub_eq_add_neg, AddInverseSemigroup.sub_eq_add_neg]
    exact (con_rel_iff_addCon hD I).mpr ((addCon I).add ((con_rel_iff_addCon hD I).mp h₁)
      ((con_rel_iff_addCon hD I).mp (con_neg hD I h₂)))⟩⟩

instance instMul : Mul (Quotient hD I) := ⟨fun x y ↦ ⟨x.toConQuotient * y.toConQuotient⟩⟩

instance instStar : Star (Quotient hD I) := ⟨fun x ↦ ⟨Star.star x.toConQuotient⟩⟩

private def mkRaw (a : S) : Quotient hD I := ⟨(a : (con hD I).Quotient)⟩

private lemma mkRaw_surj : Function.Surjective (mkRaw hD I) := fun ⟨q⟩ ↦
  Con.induction_on q fun a ↦ ⟨a, rfl⟩

private lemma ind₁ {P : Quotient hD I → Prop} (h : ∀ a, P (mkRaw hD I a)) (x) : P x :=
  let ⟨a, ha⟩ := mkRaw_surj hD I x; ha ▸ h a

private lemma ind₂ {P : Quotient hD I → Quotient hD I → Prop}
    (h : ∀ a b, P (mkRaw hD I a) (mkRaw hD I b)) (x y) : P x y :=
  ind₁ hD I (P := fun a ↦ P a y) (fun a ↦ ind₁ hD I (h a) y) x

private lemma ind₃ {P : Quotient hD I → Quotient hD I → Quotient hD I → Prop}
    (h : ∀ a b c, P (mkRaw hD I a) (mkRaw hD I b) (mkRaw hD I c)) (x y z) : P x y z :=
  ind₂ hD I (P := fun a b ↦ P a b z) (fun a b ↦ ind₁ hD I (h a b) z) x y

instance instAddInverseSemigroup : AddInverseSemigroup (Quotient hD I) where
  add_assoc := by exact ind₃ hD I fun _ _ _ ↦ congrArg (mkRaw hD I) (add_assoc _ _ _)
  sub_eq_add_neg := by
    exact ind₂ hD I fun _ _ ↦ congrArg (mkRaw hD I) (AddInverseSemigroup.sub_eq_add_neg _ _)
  neg_neg := by exact ind₁ hD I fun _ ↦ congrArg (mkRaw hD I) (AddInverseSemigroup.neg_neg _)
  neg_add_rev := by
    exact ind₂ hD I fun _ _ ↦ congrArg (mkRaw hD I) (AddInverseSemigroup.neg_add_rev _ _)
  add_neg_add_self := by exact ind₁ hD I fun _ ↦ congrArg (mkRaw hD I) (add_neg_add_self _)
  add_comm_of_idempotent {e f} he _ := by
    rcases mkRaw_surj hD I e, mkRaw_surj hD I f with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    have hm := ((con_rel_iff hD I).mp ((con hD I).eq.mp (congrArg toConQuotient he))).2
    rw [AddInverseSemigroup.neg_add_rev, add_assoc, ← idem_eq_neg_add, ← idem_neg,
      add_idem_self] at hm
    have ham : a ∈ I := by have h := I.neg_mem hm; rwa [AddInverseSemigroup.neg_neg] at h
    have hid : mkRaw hD I (AddInverseSemigroup.idem a) = mkRaw hD I a :=
      Quotient.ext <| (con hD I).eq.mpr <| (con_rel_iff hD I).mpr
        ⟨idem_idem a, by rwa [neg_idem, idem_add_self]⟩
    rw [← hid]; exact congrArg (mkRaw hD I) (add_idem_comm a b)

instance instInverseSemigroup : InverseSemigroup (Quotient hD I) where
  mul_assoc x y z := Quotient.ext (mul_assoc x.toConQuotient y.toConQuotient z.toConQuotient)
  star_involutive x := Quotient.ext (star_star x.toConQuotient)
  star_mul x y := Quotient.ext (star_mul x.toConQuotient y.toConQuotient)
  mul_star_mul_self x := Quotient.ext (InverseSemigroup.mul_star_mul_self x.toConQuotient)
  comm_of_idempotent {_ _} he hf := Quotient.ext <|
    InverseSemigroup.comm_of_idempotent (congrArg toConQuotient he) (congrArg toConQuotient hf)

instance instWeakLeftBrace : WeakLeftBrace (Quotient hD I) where
  mul_add := by exact ind₃ hD I fun _ _ _ ↦ congrArg (mkRaw hD I) (WeakLeftBrace.mul_add _ _ _)
  mul_star_self := by
    exact ind₁ hD I fun _ ↦ congrArg (mkRaw hD I) (WeakLeftBrace.mul_star_self _)

/-- Canonical surjective weak left brace homomorphism `S → Quotient hD I`. -/
def mk : WeakLeftBraceHom S (Quotient hD I) :=
  ⟨⟨fun a ↦ ⟨(a : (con hD I).Quotient)⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem mk_toConQuotient (a : S) :
    (mk hD I a).toConQuotient = (a : (con hD I).Quotient) := by rfl

theorem mk_surjective : Function.Surjective (mk hD I) := fun ⟨q⟩ ↦
  Con.induction_on q fun a ↦ ⟨a, rfl⟩

@[simp, grind =] theorem mk_eq_mk_iff {a b : S} : mk hD I a = mk hD I b ↔
    AddInverseSemigroup.idem a = AddInverseSemigroup.idem b ∧ -a + b ∈ I := by
  rw [Quotient.ext_iff, mk_toConQuotient, mk_toConQuotient, (con hD I).eq, con_rel_iff]

theorem isDual : IsDual (Quotient hD I) := isDual_iff_mul_star_eq_star_mul.mpr <|
  ind₁ hD I fun a ↦ congrArg (mk hD I) (hD.mul_star_eq_star_mul a)

theorem ker_mk : (mk hD I).ker = I := by
  ext a; rw [WeakLeftBraceHom.mem_ker, InverseSemigroup.mem_idempotents_iff]
  refine ⟨fun h ↦ ?_, fun ha ↦ ?_⟩
  · have hidem : mk hD I (AddInverseSemigroup.idem a) = mk hD I a := by
      rw [idem_eq_mul_star_self, InverseSemigroup.idem_def, (mk hD I).map_mul,
        (mk hD I).map_star, ← InverseSemigroup.idem_def]
      exact InverseSemigroup.idem_eq_self_of_mem_idempotents
        (InverseSemigroup.mem_idempotents_iff.mpr h)
    have hmem := ((mk_eq_mk_iff hD I).mp hidem).2; rwa [neg_idem, idem_add_self] at hmem
  · have hidem : mk hD I (AddInverseSemigroup.idem a) = mk hD I a :=
      (mk_eq_mk_iff hD I).mpr ⟨idem_idem a, by rwa [neg_idem, idem_add_self]⟩
    rw [← hidem, ← (mk hD I).map_mul, idem_eq_mul_star_self, InverseSemigroup.idem_mul_idem]

/-- Universal property of `Ideal.Quotient hD I` for homomorphisms with `I ≤ f.ker`. -/
def lift {T : Type*} [WeakLeftBrace T] (f : WeakLeftBraceHom S T) (hf : I ≤ f.ker) :
    WeakLeftBraceHom (Quotient hD I) T where
  toFun x := Con.liftOn x.toConQuotient f fun a b hab ↦ by
    obtain ⟨hid, hmem⟩ := (con_rel_iff hD I).mp hab
    have hfi : f (AddInverseSemigroup.idem (-a + b)) = f (-a + b) := by
      rw [f.map_add_idem, add_idem_of_mem_mul_idem (hf hmem)]
    have hidi : AddInverseSemigroup.idem (-a + b) = AddInverseSemigroup.idem a := by
      rw [idem_add, idem_neg, ← hid,
        AddInverseSemigroup.mem_idempotents_iff.mp (AddInverseSemigroup.idem_mem_idempotents a)]
    rw [← add_idem_self a, f.map_add, ← hidi, hfi, ← f.map_add, ← add_assoc,
      ← idem_eq_add_neg, hid, idem_add_self]
  map_add' := ind₂ hD I fun a b ↦ f.map_add a b
  map_mul' := ind₂ hD I fun a b ↦ f.map_mul a b

@[simp, grind =] theorem lift_mk {T : Type*} [WeakLeftBrace T] (f : WeakLeftBraceHom S T)
    (hf : I ≤ f.ker) (a : S) : lift hD I f hf (mk hD I a) = f a := by rfl

/-- Canonical idempotent poset order isomorphism $E(S) \simeq_o E(S / I)$. -/
def idempotentOrderIso :
    Semigroup.IdempotentPoset S ≃o Semigroup.IdempotentPoset (Quotient hD I) :=
  (InverseSemigroup.normalConIdempotentOrderIso hD.toClifford (I.mulNormalSubset hD)).trans
    { toFun := fun q ↦ ⟨⟨q.val⟩, Quotient.ext q.isIdempotent.eq⟩
      invFun := fun q ↦ ⟨q.val.toConQuotient, congrArg toConQuotient q.isIdempotent.eq⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl
      map_rel_iff' := fun {_ _} ↦ by
        simp only [Semigroup.IdempotentPoset.le_iff_mul_eq_left, Quotient.ext_iff]; rfl }

@[simp, grind =] theorem idempotentOrderIso_apply_val (e : Semigroup.IdempotentPoset S) :
    (idempotentOrderIso hD I e).val = mk hD I e.val := by rfl
end Quotient
end WeakLeftBrace.Ideal
end Quotients

/-! ### 5. Strong Semilattices of Skew Left Braces -/
section StrongSemilattice
namespace WeakLeftBrace
/-- A functorial bundle of skew left braces $(B_\alpha)_{\alpha \in Y}$ over $Y$. -/
structure StrongSemilatticeBundle (Y : Type*) [SemilatticeInf Y] (B : Y → Type*)
    [∀ α, SkewLeftBrace (B α)] where
  /-- Connecting map. -/ map : ∀ ⦃α β : Y⦄, β ≤ α → SkewLeftBraceHom (B α) (B β)
  map_refl : ∀ (α : Y) (x : B α), map le_rfl x = x
  map_comp : ∀ ⦃α β γ : Y⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : B α),
    map h₂ (map h₁ x) = map (h₂.trans h₁) x
namespace StrongSemilatticeBundle
/-- Constant strong semilattice bundle over $Y$ with constant fiber $A$. -/
def const (Y A : Type*) [SemilatticeInf Y] [SkewLeftBrace A] :
    StrongSemilatticeBundle Y (fun _ ↦ A) :=
  ⟨fun _ _ _ ↦ SkewLeftBraceHom.id A, fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩

@[simp, grind =] theorem const_map_apply {Y A : Type*} [SemilatticeInf Y] [SkewLeftBrace A]
    {α β : Y} (h : β ≤ α) (x : A) : (const Y A).map h x = x := by rfl
end StrongSemilatticeBundle
/-- Total space $\mathcal{S}(Y; B_\alpha; \phi_{\alpha,\beta})$ of a strong semilattice of skew
left braces. -/
@[ext] structure StrongSemilattice {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) where
  /-- Semilattice index. -/ idx : Y
  /-- Fiber element. -/ val : B idx
namespace StrongSemilattice
section Structure
private lemma heq_of_heq_eq.{u} {α β : Sort u} {a : α} {b c : β} (h₁ : HEq a b) (h₂ : b = c) :
    HEq a c := h₂ ▸ h₁

private lemma op_heq {Y : Type*} {B : Y → Type*} (op : ∀ γ, B γ → B γ → B γ) {α β : Y}
    (h : α = β) {a₁ a₂ : B α} {b₁ b₂ : B β} (h₁ : HEq a₁ b₁) (h₂ : HEq a₂ b₂) :
    HEq (op α a₁ a₂) (op β b₁ b₂) := by subst h; cases h₁; cases h₂; rfl

private lemma const_heq {Y : Type*} {B : Y → Type*} (c : ∀ γ, B γ) {α β : Y} (h : α = β) :
    HEq (c α) (c β) := by subst h; rfl
variable {Y : Type*} [SemilatticeInf Y] {B : Y → Type*} [∀ α, SkewLeftBrace (B α)]
variable {ℬ : StrongSemilatticeBundle Y B}
private lemma map_heq {α β γ : Y} (h₁ : β ≤ α) (h₂ : γ ≤ α) (h : β = γ) (x : B α) :
    HEq (ℬ.map h₁ x) (ℬ.map h₂ x) := by subst h; rfl

private lemma map_heq_self {α β : Y} (h₁ : β ≤ α) (h : β = α) (x : B α) :
    HEq (ℬ.map h₁ x) x := by subst h; rw [ℬ.map_refl]

private lemma op_map_heq (op : ∀ γ, B γ → B γ → B γ) {α β : Y} (h : α = β) {α₁ α₂ : Y}
    {h₁ : α ≤ α₁} {h₂ : β ≤ α₁} {h₃ : α ≤ α₂} {h₄ : β ≤ α₂} (x : B α₁) (y : B α₂) :
    HEq (op α (ℬ.map h₁ x) (ℬ.map h₃ y)) (op β (ℬ.map h₂ x) (ℬ.map h₄ y)) :=
  op_heq op h (map_heq h₁ h₂ h x) (map_heq h₃ h₄ h y)

theorem mk_inj_iff {α : Y} {a b : B α} : (⟨α, a⟩ : StrongSemilattice ℬ) = ⟨α, b⟩ ↔ a = b :=
  ⟨fun h ↦ by injection h, fun h ↦ congrArg (mk α) h⟩

instance instAdd : Add (StrongSemilattice ℬ) :=
  ⟨fun x y ↦ ⟨x.idx ⊓ y.idx, ℬ.map inf_le_left x.val + ℬ.map inf_le_right y.val⟩⟩

instance instNeg : Neg (StrongSemilattice ℬ) := ⟨fun x ↦ ⟨x.idx, -x.val⟩⟩

instance instSub : Sub (StrongSemilattice ℬ) :=
  ⟨fun x y ↦ ⟨x.idx ⊓ y.idx, ℬ.map inf_le_left x.val - ℬ.map inf_le_right y.val⟩⟩

instance instMul : Mul (StrongSemilattice ℬ) :=
  ⟨fun x y ↦ ⟨x.idx ⊓ y.idx, ℬ.map inf_le_left x.val * ℬ.map inf_le_right y.val⟩⟩

instance instStar : Star (StrongSemilattice ℬ) := ⟨fun x ↦ ⟨x.idx, x.val⁻¹⟩⟩

@[simp, grind =] lemma add_idx (x y : StrongSemilattice ℬ) : (x + y).idx = x.idx ⊓ y.idx := rfl

@[simp, grind =] lemma add_val (x y : StrongSemilattice ℬ) :
    (x + y).val = ℬ.map inf_le_left x.val + ℬ.map inf_le_right y.val := rfl

@[simp, grind =] lemma neg_idx (x : StrongSemilattice ℬ) : (-x).idx = x.idx := rfl

@[simp, grind =] lemma neg_val (x : StrongSemilattice ℬ) : (-x).val = -x.val := rfl

@[simp, grind =] lemma sub_idx (x y : StrongSemilattice ℬ) : (x - y).idx = x.idx ⊓ y.idx := rfl

@[simp, grind =] lemma sub_val (x y : StrongSemilattice ℬ) :
    (x - y).val = ℬ.map inf_le_left x.val - ℬ.map inf_le_right y.val := rfl

@[simp, grind =] lemma mul_idx (x y : StrongSemilattice ℬ) : (x * y).idx = x.idx ⊓ y.idx := rfl

@[simp, grind =] lemma mul_val (x y : StrongSemilattice ℬ) :
    (x * y).val = ℬ.map inf_le_left x.val * ℬ.map inf_le_right y.val := rfl

@[simp, grind =] lemma star_idx (x : StrongSemilattice ℬ) : (star x).idx = x.idx := rfl

@[simp, grind =] lemma star_val (x : StrongSemilattice ℬ) : (star x).val = x.val⁻¹ := rfl

private lemma add_same {α : Y} (a b : B α) :
    (⟨α, a⟩ : StrongSemilattice ℬ) + ⟨α, b⟩ = ⟨α, a + b⟩ :=
  StrongSemilattice.ext (inf_idem α) <| op_heq (fun _ ↦ (· + ·)) (inf_idem α)
    (map_heq_self inf_le_left (inf_idem α) a) (map_heq_self inf_le_right (inf_idem α) b)

private lemma mul_same {α : Y} (a b : B α) :
    (⟨α, a⟩ : StrongSemilattice ℬ) * ⟨α, b⟩ = ⟨α, a * b⟩ :=
  StrongSemilattice.ext (inf_idem α) <| op_heq (fun _ ↦ (· * ·)) (inf_idem α)
    (map_heq_self inf_le_left (inf_idem α) a) (map_heq_self inf_le_right (inf_idem α) b)

instance instAddInverseSemigroup : AddInverseSemigroup (StrongSemilattice ℬ) where
  add_assoc x y z := StrongSemilattice.ext (inf_assoc _ _ _) <| by
    simp only [add_val, map_add, ℬ.map_comp, add_assoc]
    exact op_heq (fun _ ↦ (· + ·)) (inf_assoc _ _ _) (map_heq _ _ (inf_assoc _ _ _) x.val)
      (op_map_heq (fun _ ↦ (· + ·)) (inf_assoc _ _ _) y.val z.val)
  sub_eq_add_neg x y := StrongSemilattice.ext rfl <| by
    simp only [sub_val, add_val, neg_val, map_neg, sub_eq_add_neg]; rfl
  neg_neg := fun ⟨α, a⟩ ↦ congrArg (mk α) (_root_.neg_neg a)
  neg_add_rev x y := StrongSemilattice.ext (inf_comm _ _) <| by
    simp only [neg_val, add_val, neg_add_rev, ← map_neg]
    exact op_map_heq (fun _ ↦ (· + ·)) (inf_comm _ _) (-y.val) (-x.val)
  add_neg_add_self := fun ⟨α, a⟩ ↦ by
    change (⟨α, a⟩ : StrongSemilattice ℬ) + ⟨α, -a⟩ + ⟨α, a⟩ = ⟨α, a⟩
    rw [add_same, add_same, add_neg_cancel, zero_add]
  add_comm_of_idempotent {e f} he hf := by
    rcases e, f with ⟨⟨α, a⟩, ⟨β, b⟩⟩
    obtain rfl : a = 0 := add_eq_right.mp (mk_inj_iff.mp (add_same a a ▸ he))
    obtain rfl : b = 0 := add_eq_right.mp (mk_inj_iff.mp (add_same b b ▸ hf))
    exact StrongSemilattice.ext (inf_comm _ _) <| by
      simpa only [add_val, map_zero, add_zero] using const_heq (fun γ ↦ (0 : B γ)) (inf_comm _ _)

instance instInverseSemigroup : InverseSemigroup (StrongSemilattice ℬ) where
  mul_assoc x y z := StrongSemilattice.ext (inf_assoc _ _ _) <| by
    simp only [mul_val, map_mul, ℬ.map_comp, mul_assoc]
    exact op_heq (fun _ ↦ (· * ·)) (inf_assoc _ _ _) (map_heq _ _ (inf_assoc _ _ _) x.val)
      (op_map_heq (fun _ ↦ (· * ·)) (inf_assoc _ _ _) y.val z.val)
  star_involutive := fun ⟨α, a⟩ ↦ congrArg (mk α) (inv_inv a)
  star_mul x y := StrongSemilattice.ext (inf_comm _ _) <| by
    simp only [star_val, mul_val, mul_inv_rev, ← map_inv]
    exact op_map_heq (fun _ ↦ (· * ·)) (inf_comm _ _) y.val⁻¹ x.val⁻¹
  mul_star_mul_self := fun ⟨α, a⟩ ↦ by
    change (⟨α, a⟩ : StrongSemilattice ℬ) * ⟨α, a⁻¹⟩ * ⟨α, a⟩ = ⟨α, a⟩
    rw [mul_same, mul_same, mul_inv_cancel, one_mul]
  comm_of_idempotent {e f} he hf := by
    rcases e, f with ⟨⟨α, a⟩, ⟨β, b⟩⟩
    obtain rfl : a = 1 := mul_eq_right.mp (mk_inj_iff.mp (mul_same a a ▸ he))
    obtain rfl : b = 1 := mul_eq_right.mp (mk_inj_iff.mp (mul_same b b ▸ hf))
    exact StrongSemilattice.ext (inf_comm _ _) <| by
      simpa only [mul_val, map_one, mul_one] using const_heq (fun γ ↦ (1 : B γ)) (inf_comm _ _)

instance instWeakLeftBrace : WeakLeftBrace (StrongSemilattice ℬ) where
  mul_add x y z := by
    have hidx : x.idx ⊓ (y.idx ⊓ z.idx) = (x.idx ⊓ y.idx ⊓ x.idx) ⊓ (x.idx ⊓ z.idx) := by
      simp only [inf_assoc, inf_left_comm, inf_left_idem]
    refine StrongSemilattice.ext hidx ?_
    simp only [mul_val, add_val, sub_val, map_mul, map_add, map_sub, ℬ.map_comp,
      SkewLeftBrace.mul_add]; exact op_heq (fun _ ↦ (· + ·)) hidx
      (op_heq (fun _ ↦ (· - ·)) hidx (op_map_heq (fun _ ↦ (· * ·)) hidx x.val y.val)
        (map_heq _ _ hidx x.val)) (op_map_heq (fun _ ↦ (· * ·)) hidx x.val z.val)
  mul_star_self := fun ⟨α, a⟩ ↦ by
    change (⟨α, a⟩ : StrongSemilattice ℬ) * ⟨α, a⁻¹⟩ = ⟨α, -a⟩ + ⟨α, a⟩
    rw [mul_same, add_same, mul_inv_cancel, neg_add_cancel, SkewLeftBrace.one_eq_zero]

@[simp, grind =] theorem neg_mk {α : Y} (a : B α) :
    -(⟨α, a⟩ : StrongSemilattice ℬ) = ⟨α, -a⟩ := rfl

@[simp, grind =] theorem star_mk {α : Y} (a : B α) :
    star (⟨α, a⟩ : StrongSemilattice ℬ) = ⟨α, a⁻¹⟩ := rfl

@[simp, grind =] theorem mk_add_mk {α : Y} (a b : B α) :
    (⟨α, a⟩ : StrongSemilattice ℬ) + ⟨α, b⟩ = ⟨α, a + b⟩ := add_same a b

@[simp, grind =] theorem mk_mul_mk {α : Y} (a b : B α) :
    (⟨α, a⟩ : StrongSemilattice ℬ) * ⟨α, b⟩ = ⟨α, a * b⟩ := mul_same a b

theorem add_of_le {α β : Y} (h : β ≤ α) (a : B α) (b : B β) :
    (⟨α, a⟩ : StrongSemilattice ℬ) + ⟨β, b⟩ = ⟨β, ℬ.map h a + b⟩ :=
  StrongSemilattice.ext (inf_eq_right.mpr h) <| op_heq (fun _ ↦ (· + ·)) (inf_eq_right.mpr h)
    (map_heq inf_le_left h (inf_eq_right.mpr h) a)
    (map_heq_self inf_le_right (inf_eq_right.mpr h) b)

theorem mul_of_le {α β : Y} (h : β ≤ α) (a : B α) (b : B β) :
    (⟨α, a⟩ : StrongSemilattice ℬ) * ⟨β, b⟩ = ⟨β, ℬ.map h a * b⟩ :=
  StrongSemilattice.ext (inf_eq_right.mpr h) <| op_heq (fun _ ↦ (· * ·)) (inf_eq_right.mpr h)
    (map_heq inf_le_left h (inf_eq_right.mpr h) a)
    (map_heq_self inf_le_right (inf_eq_right.mpr h) b)

theorem isDual (ℬ : StrongSemilatticeBundle Y B) : IsDual (StrongSemilattice ℬ) :=
  isDual_iff_mul_star_eq_star_mul.mpr fun ⟨_, _⟩ ↦ by
    rw [star_mk, mk_mul_mk, mk_mul_mk, mul_inv_cancel, inv_mul_cancel]

@[simp, grind =] theorem idem_eq (x : StrongSemilattice ℬ) :
    AddInverseSemigroup.idem x = ⟨x.idx, (1 : B x.idx)⟩ := by
  rcases x with ⟨α, a⟩
  rw [idem_eq_mul_star_self, InverseSemigroup.idem_def, star_mk, mk_mul_mk, mul_inv_cancel]

@[grind =] theorem mem_idempotents_iff {x : StrongSemilattice ℬ} :
    x ∈ InverseSemigroup.idempotents (StrongSemilattice ℬ) ↔ x.val = 1 := by
  rcases x with ⟨α, a⟩
  rw [InverseSemigroup.mem_idempotents_iff, mk_mul_mk, mk_inj_iff, mul_eq_right]

@[grind =] theorem lambdaFun_apply (x y : StrongSemilattice ℬ) :
    WeakLeftBrace.lambdaFun x y = ⟨x.idx ⊓ y.idx,
      SkewLeftBrace.lambdaFun (ℬ.map inf_le_left x.val) (ℬ.map inf_le_right y.val)⟩ := by
  have hidx : x.idx ⊓ (x.idx ⊓ y.idx) = x.idx ⊓ y.idx := by rw [← inf_assoc, inf_idem]
  rw [WeakLeftBrace.lambdaFun_apply]
  refine StrongSemilattice.ext hidx ?_; change HEq (ℬ.map inf_le_left (-x.val) +
      ℬ.map inf_le_right (ℬ.map inf_le_left x.val * ℬ.map inf_le_right y.val))
    (SkewLeftBrace.lambdaFun (ℬ.map inf_le_left x.val) (ℬ.map inf_le_right y.val))
  simp only [map_neg, map_mul, ℬ.map_comp, SkewLeftBrace.lambdaFun_apply]
  exact op_heq (fun _ ↦ (· + ·)) hidx
    (by simpa only [map_neg] using map_heq (ℬ := ℬ) inf_le_left inf_le_left hidx (-x.val))
    (op_map_heq (fun _ ↦ (· * ·)) hidx x.val y.val)

@[simp, grind =] theorem mk_lambdaFun_mk {α : Y} (a b : B α) :
    WeakLeftBrace.lambdaFun (⟨α, a⟩ : StrongSemilattice ℬ) ⟨α, b⟩ =
      ⟨α, SkewLeftBrace.lambdaFun a b⟩ := by
  rw [WeakLeftBrace.lambdaFun_apply, neg_mk, mk_mul_mk, mk_add_mk, SkewLeftBrace.lambdaFun_apply]

/-- Canonical order isomorphism $E(\mathcal{S}(Y; B_\alpha; \phi_{\alpha,\beta})) \simeq_o Y$. -/
def idempotentOrderIso (ℬ : StrongSemilatticeBundle Y B) :
    Semigroup.IdempotentPoset (StrongSemilattice ℬ) ≃o Y where
  toFun e := e.val.idx; invFun α := ⟨⟨α, 1⟩, mem_idempotents_iff.mpr rfl⟩
  left_inv := fun ⟨⟨_, a⟩, ha⟩ ↦ by obtain rfl : a = 1 := mem_idempotents_iff.mp ha; rfl
  right_inv _ := rfl
  map_rel_iff' {e f} := by
    change e.val.idx ≤ f.val.idx ↔ e ≤ f; rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left]
    rcases e, f with ⟨⟨⟨_, a⟩, ha⟩, ⟨⟨_, b⟩, hb⟩⟩; obtain rfl : a = 1 := mem_idempotents_iff.mp ha
    obtain rfl : b = 1 := mem_idempotents_iff.mp hb
    refine ⟨fun h ↦ StrongSemilattice.ext (inf_eq_left.mpr h) ?_,
      fun h ↦ by simpa only [mul_idx, inf_eq_left] using congrArg idx h⟩
    simp only [mul_val, map_one, mul_one]; exact const_heq (fun γ ↦ (1 : B γ)) (inf_eq_left.mpr h)

@[simp, grind =] theorem idempotentOrderIso_apply (ℬ : StrongSemilatticeBundle Y B)
    (e : Semigroup.IdempotentPoset (StrongSemilattice ℬ)) :
    idempotentOrderIso ℬ e = e.val.idx := by rfl

@[simp, grind =] theorem idempotentOrderIso_symm_apply (ℬ : StrongSemilatticeBundle Y B)
    (α : Y) : ((idempotentOrderIso ℬ).symm α).val = ⟨α, 1⟩ := by rfl

/-- Canonical embedding of the fiber $B_\alpha$ into `StrongSemilattice ℬ`. -/
def of (ℬ : StrongSemilatticeBundle Y B) (α : Y) :
    WeakLeftBraceHom (SkewLeftBrace.AsWeakBrace (B α)) (StrongSemilattice ℬ) where
  toFun x := ⟨α, x.val⟩
  map_add' x y := by rw [SkewLeftBrace.AsWeakBrace.val_add, mk_add_mk]
  map_mul' x y := by rw [SkewLeftBrace.AsWeakBrace.val_mul, mk_mul_mk]

@[simp, grind =] theorem of_apply (ℬ : StrongSemilatticeBundle Y B) (α : Y)
    (x : SkewLeftBrace.AsWeakBrace (B α)) : of ℬ α x = ⟨α, x.val⟩ := by rfl

theorem of_injective (ℬ : StrongSemilatticeBundle Y B) (α : Y) :
    Function.Injective (of ℬ α) := fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ (mk_inj_iff.mp h)

/-- Compatibility of fiber ideals $(K_\alpha)_{\alpha \in Y}$ with $\phi_{\alpha,\beta}$. -/
def IsInvariantIdealFamily (ℬ : StrongSemilatticeBundle Y B)
    (K : ∀ α : Y, SkewLeftBrace.Ideal (B α)) : Prop :=
  ∀ ⦃α β : Y⦄ (h : β ≤ α) ⦃a : B α⦄, a ∈ K α → ℬ.map h a ∈ K β

/-- Order isomorphism between ideals of `StrongSemilattice ℬ` and invariant families of fiber
ideals $(K_\alpha \trianglelefteq B_\alpha)_{\alpha \in Y}$. -/
def idealOrderIso (ℬ : StrongSemilatticeBundle Y B) : Ideal (StrongSemilattice ℬ) ≃o
    {K : ∀ α : Y, SkewLeftBrace.Ideal (B α) // IsInvariantIdealFamily ℬ K} where
  toFun I := ⟨fun α ↦
      { carrier := {a : B α | (⟨α, a⟩ : StrongSemilattice ℬ) ∈ I}
        zero_mem' := by simpa [SkewLeftBrace.one_eq_zero] using
          I.idempotent_mem ((mem_idempotents_iff (x := ⟨α, 1⟩)).mpr rfl)
        add_mem' := fun ha hb ↦ by simpa [mk_add_mk] using I.add_mem ha hb
        neg_mem' := fun ha ↦ by simpa [neg_mk] using I.neg_mem ha
        mul_mem' := fun ha hb ↦ by simpa [mk_mul_mk] using I.mul_mem ha hb
        inv_mem' := fun ha ↦ by simpa [star_mk] using I.star_mem ha
        add_normal' := fun _ hn g ↦ by simpa [neg_mk, mk_add_mk] using I.conj_add_mem ⟨α, g⟩ hn
        lambda_mem' := fun a _ hx ↦ by simpa [mk_lambdaFun_mk] using I.lambdaFun_mem ⟨α, a⟩ hx
        star_right_mem' := fun u hu a ↦ by
          have h := I.add_mem (I.neg_mem hu) (I.conj_add_mem ⟨α, a⟩
            (I.lambdaFun_mem ⟨α, a⟩ (I.mul_conj_mem hu ⟨α, a⟩)))
          simp only [neg_mk, star_mk, mk_mul_mk, mk_add_mk, mk_lambdaFun_mk] at h
          change (⟨α, SkewLeftBrace.star u a⟩ : StrongSemilattice ℬ) ∈ I
          rwa [SkewLeftBrace.star_apply, sub_eq_add_neg,
            show u * a = a * (a⁻¹ * u * a) by simp only [← mul_assoc, mul_inv_cancel, one_mul],
            SkewLeftBrace.mul_eq_add_lambdaFun, add_assoc] },
    fun {α β} h {a} ha ↦ by
      have hz : (⟨β, 0⟩ : StrongSemilattice ℬ) ∈ InverseSemigroup.idempotents _ :=
        mem_idempotents_iff.mpr SkewLeftBrace.one_eq_zero.symm
      have hs := I.add_mem ha (I.idempotent_mem hz); rwa [add_of_le h, add_zero] at hs⟩
  invFun K :=
    { carrier := {x : StrongSemilattice ℬ | x.val ∈ K.val x.idx}
      idempotents_subset' := fun _ hx ↦ by
        dsimp; rw [mem_idempotents_iff.mp hx, SkewLeftBrace.one_eq_zero]; exact zero_mem _
      add_mem' := fun {x y} hx hy ↦ add_mem (K.property inf_le_left hx) (K.property inf_le_right hy)
      neg_mem' := fun {x} hx ↦ neg_mem hx
      lambda_mem' := fun c {_} hx ↦ by
        rw [lambdaFun_apply]; exact SkewLeftBrace.Ideal.lambdaFun_mem _ (K.property inf_le_right hx)
      add_normal' := fun c {_} hx ↦ by
        simpa [add_val, neg_val, map_add, map_neg, ℬ.map_comp] using
          SkewLeftBrace.Ideal.add_conj_mem (K.property _ hx) (-(ℬ.map inf_le_right c.val))
      mul_normal' := fun c {_} hx ↦ by
        simpa [mul_val, star_val, map_mul, map_inv, ℬ.map_comp] using
          SkewLeftBrace.Ideal.mul_conj_mem (K.property _ hx) (ℬ.map inf_le_right c.val)⁻¹ }
  left_inv _ := Ideal.ext fun ⟨_, _⟩ ↦ Iff.rfl
  right_inv _ := Subtype.ext <| funext fun _ ↦ SkewLeftBrace.Ideal.ext fun _ ↦ Iff.rfl
  map_rel_iff' {_ _} := ⟨fun h ⟨_, _⟩ hx ↦ h _ hx, fun h _ _ hx ↦ h hx⟩

@[simp, grind =] theorem mem_idealOrderIso_iff (ℬ : StrongSemilatticeBundle Y B)
    (I : Ideal (StrongSemilattice ℬ)) (α : Y) (a : B α) :
    a ∈ (idealOrderIso ℬ I).val α ↔ (⟨α, a⟩ : StrongSemilattice ℬ) ∈ I := by rfl

@[simp, grind =] theorem mem_idealOrderIso_symm_iff (ℬ : StrongSemilatticeBundle Y B)
    (K : {K : ∀ α : Y, SkewLeftBrace.Ideal (B α) // IsInvariantIdealFamily ℬ K})
    (x : StrongSemilattice ℬ) : x ∈ (idealOrderIso ℬ).symm K ↔ x.val ∈ K.val x.idx := by rfl

/-- Characterization of the socle of a strong semilattice of skew left braces. -/
theorem mem_socle_iff (ℬ : StrongSemilatticeBundle Y B) {x : StrongSemilattice ℬ} :
    x ∈ socle (StrongSemilattice ℬ) (isDual ℬ) ↔
      ∀ ⦃β : Y⦄ (h : β ≤ x.idx), ℬ.map h x.val ∈ SkewLeftBrace.socle (B β) := by
  rcases x with ⟨α, a⟩; rw [WeakLeftBrace.mem_socle_iff]
  refine ⟨fun h β hle ↦ SkewLeftBrace.mem_socle_iff_mul_eq_add.mpr fun b ↦ ?_, fun h ⟨β, b⟩ ↦ ?_⟩
  · have hy := h ⟨β, b⟩; have h1 := hy.1; rw [add_of_le hle, mul_of_le hle] at h1
    have hcomm : (⟨β, b⟩ : StrongSemilattice ℬ) + ⟨α, a⟩ = ⟨β, b + ℬ.map hle a⟩ :=
      StrongSemilattice.ext (inf_eq_left.mpr hle) <| op_heq (fun _ ↦ (· + ·))
        (inf_eq_left.mpr hle) (map_heq_self inf_le_left (inf_eq_left.mpr hle) b)
        (map_heq inf_le_right hle (inf_eq_left.mpr hle) a)
    exact ⟨(mk_inj_iff.mp h1).symm,
      mk_inj_iff.mp ((add_of_le hle a b).symm.trans (hy.2.trans hcomm))⟩
  · have hs := SkewLeftBrace.mem_socle_iff_mul_eq_add.mp (h inf_le_left) (ℬ.map inf_le_right b)
    refine ⟨StrongSemilattice.ext rfl (heq_of_heq_eq HEq.rfl hs.1.symm),
      StrongSemilattice.ext (inf_comm _ _) ?_⟩
    change HEq (ℬ.map inf_le_left a + ℬ.map inf_le_right b)
      (ℬ.map inf_le_left b + ℬ.map inf_le_right a)
    rw [hs.2]; exact op_map_heq (fun _ ↦ (· + ·)) (inf_comm _ _) b a

theorem mem_socle_iff_of_surjective (ℬ : StrongSemilatticeBundle Y B)
    (hsurj : ∀ ⦃α β : Y⦄ (h : β ≤ α), Function.Surjective (ℬ.map h)) {x : StrongSemilattice ℬ} :
    x ∈ socle (StrongSemilattice ℬ) (isDual ℬ) ↔ x.val ∈ SkewLeftBrace.socle (B x.idx) :=
  ⟨fun h ↦ by have h0 := (mem_socle_iff ℬ).mp h le_rfl; rwa [ℬ.map_refl] at h0,
   fun hx ↦ (mem_socle_iff ℬ).mpr fun β hle ↦
     SkewLeftBrace.map_socle_le (hsurj hle) ⟨x.val, hx, rfl⟩⟩
end Structure
end StrongSemilattice

/-! ### 6. Non-Degenerate Witnesses -/
section Witnesses
/-- Existence of a nontrivial dual weak left brace that is not a trivial skew brace, together
with a nontrivial non-dual weak left brace. -/
theorem exists_nontrivial_isDual_and_not_isDual :
    (Nontrivial (SkewLeftBrace.AsWeakBrace ZMod4LeftBrace) ∧
      IsDual (SkewLeftBrace.AsWeakBrace ZMod4LeftBrace) ∧
      ¬ SkewLeftBrace.IsTrivial ZMod4LeftBrace) ∧
    (Nontrivial BrandtFiveWeakBrace ∧ ¬ IsDual BrandtFiveWeakBrace) :=
  ⟨⟨inferInstance, SkewLeftBrace.AsWeakBrace.isDual ZMod4LeftBrace, fun h ↦ absurd
    (congrArg ZMod4LeftBrace.val
      (SkewLeftBrace.isTrivial_iff.mp h (ZMod4LeftBrace.mk 1) (ZMod4LeftBrace.mk 1)))
    (by decide)⟩, ⟨inferInstance, BrandtFiveWeakBrace.not_isDual⟩⟩

/-- Concrete nontrivial witness of a dual weak left brace over `Bool` with `⊥ < socle < ⊤`,
a nontrivial non-injective dual quotient, and `IdempotentPoset ≃o Bool`. -/
private theorem exists_nontrivial_dual_ideal_quotient_strongSemilattice_witness :
    let ℬ := StrongSemilatticeBundle.const Bool ZMod4LeftBrace; let S := StrongSemilattice ℬ
    let hD := StrongSemilattice.isDual ℬ; let I := socle S hD
    IsDual S ∧ (⊥ : Ideal S) < I ∧ I < ⊤ ∧ IsDual (Ideal.Quotient hD I) ∧
      Nontrivial (Ideal.Quotient hD I) ∧ ¬ Function.Injective (Ideal.Quotient.mk hD I) ∧
      Function.Surjective (Ideal.Quotient.mk hD I) ∧
      Nonempty (Semigroup.IdempotentPoset S ≃o Bool) := by
  intro ℬ S hD I
  have h2_mem : (⟨true, ZMod4LeftBrace.mk 2⟩ : S) ∈ I := by
    rw [StrongSemilattice.mem_socle_iff]; intro _ _
    rw [StrongSemilatticeBundle.const_map_apply, SkewLeftBrace.mem_socle_iff_mul_eq_add]; intro b
    refine ⟨ZMod4LeftBrace.ext ?_,
      ZMod4LeftBrace.ext (by simp only [ZMod4LeftBrace.val_add]; ring)⟩
    simp only [ZMod4LeftBrace.val_mul, ZMod4LeftBrace.val_add]
    rw [show (1 + 2 * (ZMod4LeftBrace.mk 2).val : ZMod 4) = 1 from by decide, one_mul]
  have h2_nbot : (⟨true, ZMod4LeftBrace.mk 2⟩ : S) ∉ (⊥ : Ideal S) := fun h ↦
    absurd (congrArg ZMod4LeftBrace.val (StrongSemilattice.mem_idempotents_iff.mp h)) (by decide)
  have h1_nI : (⟨true, ZMod4LeftBrace.mk 1⟩ : S) ∉ I := fun h ↦ absurd
    (congrArg ZMod4LeftBrace.val (SkewLeftBrace.mem_socle_iff_mul_eq_add.mp
      ((StrongSemilattice.mem_socle_iff ℬ).mp h le_rfl) (ZMod4LeftBrace.mk 1)).1) (by decide)
  have hq_nt : Nontrivial (Ideal.Quotient hD I) :=
    ⟨⟨Ideal.Quotient.mk hD I ⟨false, 1⟩, Ideal.Quotient.mk hD I ⟨true, 1⟩, fun heq ↦ by
      have hid := ((Ideal.Quotient.mk_eq_mk_iff hD I).mp heq).1
      rw [StrongSemilattice.idem_eq, StrongSemilattice.idem_eq] at hid
      exact Bool.false_ne_true (congrArg StrongSemilattice.idx hid)⟩⟩
  have hq_ninj : ¬ Function.Injective (Ideal.Quotient.mk hD I) := fun hinj ↦ by
    have heq : Ideal.Quotient.mk hD I ⟨true, ZMod4LeftBrace.mk 2⟩ =
        Ideal.Quotient.mk hD I ⟨true, 1⟩ := by
      rw [Ideal.Quotient.mk_eq_mk_iff, StrongSemilattice.idem_eq, StrongSemilattice.idem_eq]
      exact ⟨rfl, I.add_mem (I.neg_mem h2_mem)
        (I.idempotent_mem (StrongSemilattice.mem_idempotents_iff.mpr rfl))⟩
    exact absurd (congrArg (fun x : S ↦ ZMod4LeftBrace.val x.val) (hinj heq)) (by decide)
  exact ⟨hD, lt_of_le_of_ne bot_le fun h ↦ h2_nbot (h ▸ h2_mem),
    lt_of_le_of_ne le_top fun h ↦ h1_nI (h ▸ Ideal.mem_top _), Ideal.Quotient.isDual hD I, hq_nt,
    hq_ninj, Ideal.Quotient.mk_surjective hD I, ⟨StrongSemilattice.idempotentOrderIso ℬ⟩⟩
end Witnesses
end WeakLeftBrace
end StrongSemilattice

end PaperLib
