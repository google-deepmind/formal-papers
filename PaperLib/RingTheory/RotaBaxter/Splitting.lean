module

public import PaperLib.RingTheory.RotaBaxter.Basic
public import PaperLib.RingTheory.RotaBaxter.Tridendriform

/-!
# Aguiar–Uchino–Ebrahimi-Fard–Loday–Ronco Splitting Functors

This module develops the product-splitting functors connecting relative and weighted Rota–Baxter
operators to dendriform, Zinbiel, and tridendriform algebras over commutative semirings and rings:
relative Aguiar–Uchino dendriform structures on associative bimodules, Loday–Ronco weighted
tridendriform structures, Aguiar–Ebrahimi-Fard weighted dendriform foldings, the double Rota–Baxter
identity on `P.dendriformAlgebra.Assoc`, tridendriform and dendriform functoriality, the induced
left pre-Lie bracket, negation of `totalMul` under conjugate duality, commutative weight-$0$ Zinbiel
specialization, and `[Nontrivial]` realizations on `DualNumber R` and $R \times R$.

## Main declarations

- `RotaBaxter.Bimodule.dendriformPrec`, `RotaBaxter.Bimodule.dendriformSucc`,
  `IsRelRotaBaxterOperator.dendriformAlgebra`, `RelRotaBaxterOperator.dendriformAlgebra`,
  `RelRotaBaxterOperator.toAssocMulHom`: relative Aguiar–Uchino dendriform construction.
- `RotaBaxter.dendriformPrec`, `RotaBaxter.dendriformSucc`, `RotaBaxter.tridendriformDot`,
  `IsRotaBaxterOperator.tridendriformAlgebra`, `RotaBaxterOperator.tridendriformAlgebra`:
  Loday–Ronco weighted tridendriform construction.
- `RotaBaxter.weightedDendriformPrec`, `IsRotaBaxterOperator.dendriformAlgebra`,
  `IsRotaBaxterOperator.weightedDendriformAlgebra`, `RotaBaxterOperator.dendriformAlgebra`,
  `RotaBaxterOperator.assocLinearMap`, `RotaBaxterOperator.isRotaBaxterOperator_assocLinearMap`,
  `RotaBaxterOperator.onAssoc`: Aguiar–Ebrahimi-Fard dendriform functors and double Rota–Baxter law.
- `IsTridendriformHom`, `IsRotaBaxterHom.isTridendriformHom`, `RotaBaxterHom.toDendriformHom`,
  `RotaBaxterOperator.dendriformAlgebra_preLie_apply`,
  `RotaBaxterOperator.conj_dendriformAlgebra_totalMul_apply`: functoriality, pre-Lie bracket, and
  conjugate total-product negation.
- `IsRotaBaxterOperator.isSymmetric_dendriformAlgebra`, `IsRotaBaxterOperator.zinbielAlgebra`,
  `RotaBaxterOperator.zinbielAlgebra`: commutative weight-$0$ specialization to Zinbiel algebras.

## References

* Apurba Das, Nishant Rathee, *A unified extension theory of Rota-Baxter algebras, dendriform
  algebras, and a fundamental sequence of Wells*, arXiv:2206.09019 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

section RelativeAguiarDendriform

variable {R A M : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [AddCommMonoid M] [Module R M]

namespace RotaBaxter.Bimodule

/-- Left Aguiar–Uchino bilinear operation $m \prec_T m' = m \cdot_M T(m')$ on an associative
$A$-bimodule $B$ associated to $T : M \to_R A$. -/
def dendriformPrec (B : Bimodule R A M) (T : M →ₗ[R] A) : M →ₗ[R] M →ₗ[R] M :=
  (B.rsmul.flip.comp T).flip

lemma dendriformPrec_def (B : Bimodule R A M) (T : M →ₗ[R] A) :
    B.dendriformPrec T = (B.rsmul.flip.comp T).flip := rfl

@[simp, grind =] lemma dendriformPrec_apply (B : Bimodule R A M) (T : M →ₗ[R] A) (m m' : M) :
    B.dendriformPrec T m m' = B.rsmul m (T m') := rfl

/-- Right Aguiar–Uchino bilinear operation $m \succ_T m' = T(m) \cdot_M m'$ on an associative
$A$-bimodule $B$ associated to $T : M \to_R A$. -/
def dendriformSucc (B : Bimodule R A M) (T : M →ₗ[R] A) : M →ₗ[R] M →ₗ[R] M := B.lsmul.comp T

lemma dendriformSucc_def (B : Bimodule R A M) (T : M →ₗ[R] A) :
    B.dendriformSucc T = B.lsmul.comp T := rfl

@[simp, grind =] lemma dendriformSucc_apply (B : Bimodule R A M) (T : M →ₗ[R] A) (m m' : M) :
    B.dendriformSucc T m m' = B.lsmul (T m) m' := rfl

end RotaBaxter.Bimodule

namespace IsRelRotaBaxterOperator

variable {B : RotaBaxter.Bimodule R A M} {T : M →ₗ[R] A}

/-- Aguiar–Uchino theorem: if $T : M \to_R A$ is a relative Rota–Baxter operator on an associative
$A$-bimodule $B$, then $(m \prec_T m', m \succ_T m') = (m \cdot_M T(m'), T(m) \cdot_M m')$ satisfies
Loday's three dendriform identities on $M$. -/
theorem isDendriformPair (hT : IsRelRotaBaxterOperator B T) :
    IsDendriformPair (B.dendriformPrec T) (B.dendriformSucc T) := by
  rw [isDendriformPair_iff]
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [RotaBaxter.Bimodule.dendriformPrec_apply, RotaBaxter.Bimodule.dendriformSucc_apply,
      B.rsmul_mul, hT.map_mul_map, add_comm (B.lsmul (T y) z)]
  · simp only [RotaBaxter.Bimodule.dendriformPrec_apply, RotaBaxter.Bimodule.dendriformSucc_apply,
      B.rsmul_lsmul]
  · simp only [RotaBaxter.Bimodule.dendriformPrec_apply, RotaBaxter.Bimodule.dendriformSucc_apply,
      ← B.lsmul_mul, hT.map_mul_map, add_comm (B.rsmul x (T y))]

/-- Bundled `DendriformAlgebra` on $M$ induced by a relative Rota–Baxter operator $T$. -/
def dendriformAlgebra (hT : IsRelRotaBaxterOperator B T) : DendriformAlgebra R M :=
  DendriformAlgebra.ofIsDendriformPair (B.dendriformPrec T) (B.dendriformSucc T) hT.isDendriformPair

lemma dendriformAlgebra_def (hT : IsRelRotaBaxterOperator B T) :
    hT.dendriformAlgebra =
      DendriformAlgebra.ofIsDendriformPair (B.dendriformPrec T) (B.dendriformSucc T)
        hT.isDendriformPair := rfl

@[simp, grind =] lemma dendriformAlgebra_prec_apply (hT : IsRelRotaBaxterOperator B T) (m m' : M) :
    hT.dendriformAlgebra.prec m m' = B.rsmul m (T m') := rfl

@[simp, grind =] lemma dendriformAlgebra_succ_apply (hT : IsRelRotaBaxterOperator B T) (m m' : M) :
    hT.dendriformAlgebra.succ m m' = B.lsmul (T m) m' := rfl

/-- Every relative Rota–Baxter operator $T : M \to_R A$ intertwines the total dendriform product
$m *_T m' = m \cdot_M T(m') + T(m) \cdot_M m'$ on $M$ with multiplication in $A$. -/
theorem map_totalMul (hT : IsRelRotaBaxterOperator B T) (m m' : M) :
    T (hT.dendriformAlgebra.totalMul m m') = T m * T m' := by
  rw [DendriformAlgebra.totalMul_apply, dendriformAlgebra_prec_apply, dendriformAlgebra_succ_apply,
    add_comm, ← hT.map_mul_map m m']

end IsRelRotaBaxterOperator

namespace RelRotaBaxterOperator

variable {B : RotaBaxter.Bimodule R A M}

/-- Bundled `DendriformAlgebra` on $M$ induced by a bundled relative Rota–Baxter operator $T$. -/
def dendriformAlgebra (T : RelRotaBaxterOperator B) : DendriformAlgebra R M :=
  T.isRelRotaBaxterOperator.dendriformAlgebra

lemma dendriformAlgebra_def (T : RelRotaBaxterOperator B) :
    T.dendriformAlgebra = T.isRelRotaBaxterOperator.dendriformAlgebra := rfl

@[simp, grind =] lemma dendriformAlgebra_prec_apply (T : RelRotaBaxterOperator B) (m m' : M) :
    T.dendriformAlgebra.prec m m' = B.rsmul m (T m') := rfl

@[simp, grind =] lemma dendriformAlgebra_succ_apply (T : RelRotaBaxterOperator B) (m m' : M) :
    T.dendriformAlgebra.succ m m' = B.lsmul (T m) m' := rfl

/-- The zero relative Rota–Baxter operator induces the zero dendriform algebra on $M$. -/
@[simp, grind =] theorem zero_dendriformAlgebra :
    (0 : RelRotaBaxterOperator B).dendriformAlgebra = 0 := by
  ext m m' <;>
    simp only [dendriformAlgebra_prec_apply, dendriformAlgebra_succ_apply, zero_apply, map_zero,
      LinearMap.zero_apply, DendriformAlgebra.zero_prec, DendriformAlgebra.zero_succ]

/-- A bundled relative Rota–Baxter operator $T$ satisfies $T(m *_T m') = T(m) T(m')$. -/
theorem map_totalMul (T : RelRotaBaxterOperator B) (m m' : M) :
    T (T.dendriformAlgebra.totalMul m m') = T m * T m' :=
  T.isRelRotaBaxterOperator.map_totalMul m m'

/-- Bundled non-unital ring homomorphism from `T.dendriformAlgebra.Assoc` to $A$ induced by $T$. -/
def toAssocMulHom (T : RelRotaBaxterOperator B) : T.dendriformAlgebra.Assoc →ₙ+* A where
  toFun x := T x.val
  map_mul' x y := T.map_totalMul x.val y.val
  map_zero' := map_zero T
  map_add' x y := map_add T x.val y.val

lemma toAssocMulHom_def (T : RelRotaBaxterOperator B) :
    T.toAssocMulHom = ⟨⟨fun x ↦ T x.val, fun x y ↦ T.map_totalMul x.val y.val⟩, map_zero T,
      fun x y ↦ map_add T x.val y.val⟩ := rfl

@[simp, grind =] lemma toAssocMulHom_apply (T : RelRotaBaxterOperator B)
    (x : T.dendriformAlgebra.Assoc) : T.toAssocMulHom x = T x.val := rfl

end RelRotaBaxterOperator

end RelativeAguiarDendriform

section LodayRoncoTridendriform

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

namespace RotaBaxter

/-- Aguiar's left dendriform operation $x \prec_P y = x P(y)$ on $A$ associated to $P : A \to_R A$.
-/
def dendriformPrec (P : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A := (Bimodule.adjoint R A).dendriformPrec P

lemma dendriformPrec_def (P : A →ₗ[R] A) :
    dendriformPrec P = (Bimodule.adjoint R A).dendriformPrec P := rfl

@[simp, grind =] lemma dendriformPrec_apply (P : A →ₗ[R] A) (x y : A) :
    dendriformPrec P x y = x * P y := rfl

/-- Aguiar's right dendriform operation $x \succ_P y = P(x) y$ on $A$ associated to $P : A \to_R A$.
-/
def dendriformSucc (P : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A := (Bimodule.adjoint R A).dendriformSucc P

lemma dendriformSucc_def (P : A →ₗ[R] A) :
    dendriformSucc P = (Bimodule.adjoint R A).dendriformSucc P := rfl

@[simp, grind =] lemma dendriformSucc_apply (P : A →ₗ[R] A) (x y : A) :
    dendriformSucc P x y = P x * y := rfl

/-- Loday–Ronco middle tridendriform operation $x \odot_w y = w \cdot (x y)$ on $A$. -/
def tridendriformDot (w : R) : A →ₗ[R] A →ₗ[R] A := w • LinearMap.mul R A

lemma tridendriformDot_def (w : R) : tridendriformDot (A := A) w = w • LinearMap.mul R A := rfl

@[simp, grind =] lemma tridendriformDot_apply (w : R) (x y : A) :
    tridendriformDot w x y = w • (x * y) := rfl

@[simp, grind =] lemma tridendriformDot_zero : tridendriformDot (A := A) (0 : R) = 0 :=
  zero_smul R (LinearMap.mul R A)

end RotaBaxter

namespace IsRotaBaxterOperator

variable {w : R} {P : A →ₗ[R] A}

/-- Loday–Ronco theorem: if $P : A \to_R A$ is a Rota–Baxter operator of weight $w \in R$, then
$x \prec_P y = x P(y)$, $x \succ_P y = P(x) y$, and $x \odot_w y = w \cdot (x y)$ form a
tridendriform triple on $A$. -/
theorem isTridendriformTriple (hP : IsRotaBaxterOperator w P) :
    IsTridendriformTriple (RotaBaxter.dendriformPrec P) (RotaBaxter.dendriformSucc P)
      (RotaBaxter.tridendriformDot (A := A) w) := by
  rw [isTridendriformTriple_iff]
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_,
    fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [RotaBaxter.dendriformPrec_apply, RotaBaxter.dendriformSucc_apply,
      RotaBaxter.tridendriformDot_apply]
    rw [mul_assoc, hP.map_mul_map y z, add_comm (P y * z) (y * P z)]
  · simp only [RotaBaxter.dendriformPrec_apply, RotaBaxter.dendriformSucc_apply, mul_assoc]
  · simp only [RotaBaxter.dendriformPrec_apply, RotaBaxter.dendriformSucc_apply,
      RotaBaxter.tridendriformDot_apply]
    rw [← mul_assoc, hP.map_mul_map x y, add_comm (P x * y) (x * P y)]
  · simp only [RotaBaxter.dendriformSucc_apply, RotaBaxter.tridendriformDot_apply,
      mul_assoc, mul_smul_comm]
  · simp only [RotaBaxter.dendriformPrec_apply, RotaBaxter.dendriformSucc_apply,
      RotaBaxter.tridendriformDot_apply, mul_assoc]
  · simp only [RotaBaxter.dendriformPrec_apply, RotaBaxter.tridendriformDot_apply,
      smul_mul_assoc, mul_assoc]
  · simp only [RotaBaxter.tridendriformDot_apply, smul_mul_assoc, mul_smul_comm, mul_assoc]

/-- Bundled `TridendriformAlgebra` on $A$ induced by a Rota–Baxter operator $P$ of weight $w$. -/
def tridendriformAlgebra (hP : IsRotaBaxterOperator w P) : TridendriformAlgebra R A :=
  TridendriformAlgebra.ofIsTridendriformTriple (RotaBaxter.dendriformPrec P)
    (RotaBaxter.dendriformSucc P) (RotaBaxter.tridendriformDot w) hP.isTridendriformTriple

lemma tridendriformAlgebra_def (hP : IsRotaBaxterOperator w P) :
    hP.tridendriformAlgebra =
      TridendriformAlgebra.ofIsTridendriformTriple (RotaBaxter.dendriformPrec P)
        (RotaBaxter.dendriformSucc P) (RotaBaxter.tridendriformDot w)
        hP.isTridendriformTriple := rfl

@[simp, grind =] lemma tridendriformAlgebra_prec_apply (hP : IsRotaBaxterOperator w P) (x y : A) :
    hP.tridendriformAlgebra.prec x y = x * P y := rfl

@[simp, grind =] lemma tridendriformAlgebra_succ_apply (hP : IsRotaBaxterOperator w P) (x y : A) :
    hP.tridendriformAlgebra.succ x y = P x * y := rfl

@[simp, grind =] lemma tridendriformAlgebra_dot_apply (hP : IsRotaBaxterOperator w P) (x y : A) :
    hP.tridendriformAlgebra.dot x y = w • (x * y) := rfl

@[grind =] lemma tridendriformAlgebra_totalMul_apply (hP : IsRotaBaxterOperator w P) (x y : A) :
    hP.tridendriformAlgebra.totalMul x y = x * P y + P x * y + w • (x * y) := rfl

/-- Every Rota–Baxter operator $P$ of weight $w$ intertwines its induced tridendriform total
product $x *_{P,w} y = x P(y) + P(x) y + w \cdot (x y)$ with multiplication in $A$. -/
theorem map_tridendriformTotalMul (hP : IsRotaBaxterOperator w P) (x y : A) :
    P (hP.tridendriformAlgebra.totalMul x y) = P x * P y := by
  rw [tridendriformAlgebra_totalMul_apply, add_comm (x * P y) (P x * y), ← hP.map_mul_map x y]

end IsRotaBaxterOperator

namespace RotaBaxterOperator

variable {w : R}

/-- Bundled `TridendriformAlgebra` on $A$ induced by a bundled Rota–Baxter operator $P$. -/
def tridendriformAlgebra (P : RotaBaxterOperator w A) : TridendriformAlgebra R A :=
  P.isRotaBaxterOperator.tridendriformAlgebra

lemma tridendriformAlgebra_def (P : RotaBaxterOperator w A) :
    P.tridendriformAlgebra = P.isRotaBaxterOperator.tridendriformAlgebra := rfl

@[simp, grind =] lemma tridendriformAlgebra_prec_apply (P : RotaBaxterOperator w A) (x y : A) :
    P.tridendriformAlgebra.prec x y = x * P y := rfl

@[simp, grind =] lemma tridendriformAlgebra_succ_apply (P : RotaBaxterOperator w A) (x y : A) :
    P.tridendriformAlgebra.succ x y = P x * y := rfl

@[simp, grind =] lemma tridendriformAlgebra_dot_apply (P : RotaBaxterOperator w A) (x y : A) :
    P.tridendriformAlgebra.dot x y = w • (x * y) := rfl

@[grind =] lemma tridendriformAlgebra_totalMul_apply (P : RotaBaxterOperator w A) (x y : A) :
    P.tridendriformAlgebra.totalMul x y = x * P y + P x * y + w • (x * y) := rfl

@[simp, grind =] lemma zero_tridendriformAlgebra :
    (0 : RotaBaxterOperator (0 : R) A).tridendriformAlgebra = 0 := by
  ext x y <;>
    simp only [tridendriformAlgebra_prec_apply, tridendriformAlgebra_succ_apply,
      tridendriformAlgebra_dot_apply, zero_apply, mul_zero, zero_mul, zero_smul,
      TridendriformAlgebra.zero_prec, TridendriformAlgebra.zero_succ,
      TridendriformAlgebra.zero_dot, LinearMap.zero_apply]

/-- Every bundled Rota–Baxter operator $P$ of weight $w$ satisfies $P(x *_{P,w} y) = P(x) P(y)$ on
its induced tridendriform total product. -/
theorem map_tridendriformTotalMul (P : RotaBaxterOperator w A) (x y : A) :
    P (P.tridendriformAlgebra.totalMul x y) = P x * P y :=
  P.isRotaBaxterOperator.map_tridendriformTotalMul x y

end RotaBaxterOperator

end LodayRoncoTridendriform

section WeightedAguiarDendriform

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

namespace RotaBaxter

/-- Ebrahimi-Fard's weighted left dendriform operation $x \prec_{P,w} y = x P(y) + w \cdot (x y)$.
-/
def weightedDendriformPrec (w : R) (P : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  dendriformPrec P + tridendriformDot w

lemma weightedDendriformPrec_def (w : R) (P : A →ₗ[R] A) :
    weightedDendriformPrec w P = dendriformPrec P + tridendriformDot w := rfl

@[simp, grind =] lemma weightedDendriformPrec_apply (w : R) (P : A →ₗ[R] A) (x y : A) :
    weightedDendriformPrec w P x y = x * P y + w • (x * y) := rfl

/-- At weight $0$, `RotaBaxter.weightedDendriformPrec` reduces to `RotaBaxter.dendriformPrec`. -/
@[simp, grind =] theorem weightedDendriformPrec_zero (P : A →ₗ[R] A) :
    weightedDendriformPrec (0 : R) P = dendriformPrec P := by
  rw [weightedDendriformPrec_def, tridendriformDot_zero, add_zero]

end RotaBaxter

namespace IsRotaBaxterOperator

variable {w : R} {P : A →ₗ[R] A}

/-- Aguiar's theorem: if $P : A \to_R A$ is a Rota–Baxter operator of weight $0$, then
$x \prec_P y = x P(y)$ and $x \succ_P y = P(x) y$ form a dendriform pair on $A$. -/
theorem isDendriformPair (hP : IsRotaBaxterOperator (0 : R) P) :
    IsDendriformPair (RotaBaxter.dendriformPrec P) (RotaBaxter.dendriformSucc P) :=
  ((isRelRotaBaxterOperator_adjoint_iff P).mpr hP).isDendriformPair

/-- Aguiar's bundled `DendriformAlgebra` on $A$ induced by a weight-$0$ Rota–Baxter operator $P$. -/
def dendriformAlgebra (hP : IsRotaBaxterOperator (0 : R) P) : DendriformAlgebra R A :=
  DendriformAlgebra.ofIsDendriformPair (RotaBaxter.dendriformPrec P)
    (RotaBaxter.dendriformSucc P) hP.isDendriformPair

lemma dendriformAlgebra_def (hP : IsRotaBaxterOperator (0 : R) P) :
    hP.dendriformAlgebra =
      DendriformAlgebra.ofIsDendriformPair (RotaBaxter.dendriformPrec P)
        (RotaBaxter.dendriformSucc P) hP.isDendriformPair := rfl

@[simp, grind =] lemma dendriformAlgebra_prec_apply (hP : IsRotaBaxterOperator (0 : R) P)
    (x y : A) : hP.dendriformAlgebra.prec x y = x * P y := rfl

@[simp, grind =] lemma dendriformAlgebra_succ_apply (hP : IsRotaBaxterOperator (0 : R) P)
    (x y : A) : hP.dendriformAlgebra.succ x y = P x * y := rfl

/-- Associativity of $x *_P y = x P(y) + P(x) y$ for a weight-$0$ Rota–Baxter operator $P$. -/
theorem totalMul_assoc (hP : IsRotaBaxterOperator (0 : R) P) (x y z : A) :
    hP.dendriformAlgebra.totalMul (hP.dendriformAlgebra.totalMul x y) z =
      hP.dendriformAlgebra.totalMul x (hP.dendriformAlgebra.totalMul y z) :=
  hP.dendriformAlgebra.totalMul_assoc x y z

/-- Multiplicative homomorphism law $P(x *_P y) = P(x) P(y)$ in weight $0$. -/
theorem map_totalMul (hP : IsRotaBaxterOperator (0 : R) P) (x y : A) :
    P (hP.dendriformAlgebra.totalMul x y) = P x * P y :=
  ((isRelRotaBaxterOperator_adjoint_iff P).mpr hP).map_totalMul x y

/-- Double Rota–Baxter identity in weight $0$: $P(x) *_P P(y) = P(P(x) *_P y + x *_P P(y))$. -/
theorem isRotaBaxterOperator_on_totalMul (hP : IsRotaBaxterOperator (0 : R) P) (x y : A) :
    hP.dendriformAlgebra.totalMul (P x) (P y) =
      P (hP.dendriformAlgebra.totalMul (P x) y + hP.dendriformAlgebra.totalMul x (P y)) := by
  rw [map_add, hP.map_totalMul (P x) y, hP.map_totalMul x (P y),
    DendriformAlgebra.totalMul_apply, dendriformAlgebra_prec_apply, dendriformAlgebra_succ_apply,
    add_comm]

/-- Ebrahimi-Fard's theorem: if $P : A \to_R A$ is a Rota–Baxter operator of weight $w$, then the
left folding $(x P(y) + w \cdot (x y), P(x) y)$ forms a dendriform pair on $A$. -/
theorem isDendriformPair_weighted (hP : IsRotaBaxterOperator w P) :
    IsDendriformPair (RotaBaxter.weightedDendriformPrec w P) (RotaBaxter.dendriformSucc P) :=
  hP.isTridendriformTriple.leftDendriform

/-- Ebrahimi-Fard's bundled `DendriformAlgebra` on $A$ induced by $P$ of weight $w$. -/
def weightedDendriformAlgebra (hP : IsRotaBaxterOperator w P) : DendriformAlgebra R A :=
  DendriformAlgebra.ofIsDendriformPair (RotaBaxter.weightedDendriformPrec w P)
    (RotaBaxter.dendriformSucc P) hP.isDendriformPair_weighted

lemma weightedDendriformAlgebra_def (hP : IsRotaBaxterOperator w P) :
    hP.weightedDendriformAlgebra =
      DendriformAlgebra.ofIsDendriformPair (RotaBaxter.weightedDendriformPrec w P)
        (RotaBaxter.dendriformSucc P) hP.isDendriformPair_weighted := rfl

@[simp, grind =] lemma weightedDendriformAlgebra_prec_apply (hP : IsRotaBaxterOperator w P)
    (x y : A) : hP.weightedDendriformAlgebra.prec x y = x * P y + w • (x * y) := rfl

@[simp, grind =] lemma weightedDendriformAlgebra_succ_apply (hP : IsRotaBaxterOperator w P)
    (x y : A) : hP.weightedDendriformAlgebra.succ x y = P x * y := rfl

/-- Left folding of `IsRotaBaxterOperator.tridendriformAlgebra` coincides with
`IsRotaBaxterOperator.weightedDendriformAlgebra`. -/
@[simp, grind =] theorem toLeftDendriform_tridendriformAlgebra (hP : IsRotaBaxterOperator w P) :
    hP.tridendriformAlgebra.toLeftDendriform = hP.weightedDendriformAlgebra := rfl

/-- At weight $0$, `IsRotaBaxterOperator.weightedDendriformAlgebra` coincides with
`IsRotaBaxterOperator.dendriformAlgebra`. -/
@[simp, grind =] theorem weightedDendriformAlgebra_zero (hP : IsRotaBaxterOperator (0 : R) P) :
    hP.weightedDendriformAlgebra = hP.dendriformAlgebra := by
  ext x y
  · simp only [weightedDendriformAlgebra_prec_apply, dendriformAlgebra_prec_apply, zero_smul,
      add_zero]
  · rfl

/-- Multiplicative homomorphism law $P(x *_{P,w} y) = P(x) P(y)$ in arbitrary weight $w$. -/
theorem map_weightedTotalMul (hP : IsRotaBaxterOperator w P) (x y : A) :
    P (hP.weightedDendriformAlgebra.totalMul x y) = P x * P y := by
  rw [← hP.toLeftDendriform_tridendriformAlgebra, TridendriformAlgebra.toLeftDendriform_totalMul]
  exact hP.map_tridendriformTotalMul x y

/-- Double Rota–Baxter identity in arbitrary weight $w$:
$P(x) *_{P,w} P(y) = P(P(x) *_{P,w} y + x *_{P,w} P(y) + w \cdot (x *_{P,w} y))$. -/
theorem isRotaBaxterOperator_on_weightedTotalMul (hP : IsRotaBaxterOperator w P) (x y : A) :
    hP.weightedDendriformAlgebra.totalMul (P x) (P y) =
      P (hP.weightedDendriformAlgebra.totalMul (P x) y +
        hP.weightedDendriformAlgebra.totalMul x (P y) +
        w • hP.weightedDendriformAlgebra.totalMul x y) := by
  rw [map_add, map_add, map_smul, hP.map_weightedTotalMul (P x) y,
    hP.map_weightedTotalMul x (P y), hP.map_weightedTotalMul x y,
    DendriformAlgebra.totalMul_apply, weightedDendriformAlgebra_prec_apply,
    weightedDendriformAlgebra_succ_apply]
  abel

end IsRotaBaxterOperator

namespace RotaBaxterOperator

variable {w : R}

/-- Bundled `DendriformAlgebra` on $A$ induced by a bundled Rota–Baxter operator $P$. -/
def dendriformAlgebra (P : RotaBaxterOperator w A) : DendriformAlgebra R A :=
  P.isRotaBaxterOperator.weightedDendriformAlgebra

lemma dendriformAlgebra_def (P : RotaBaxterOperator w A) :
    P.dendriformAlgebra = P.isRotaBaxterOperator.weightedDendriformAlgebra := rfl

@[simp, grind =] lemma dendriformAlgebra_prec_apply (P : RotaBaxterOperator w A) (x y : A) :
    P.dendriformAlgebra.prec x y = x * P y + w • (x * y) := rfl

@[simp, grind =] lemma dendriformAlgebra_succ_apply (P : RotaBaxterOperator w A) (x y : A) :
    P.dendriformAlgebra.succ x y = P x * y := rfl

/-- Left folding of `P.tridendriformAlgebra` coincides with `P.dendriformAlgebra`. -/
@[simp, grind =] theorem toLeftDendriform_tridendriformAlgebra (P : RotaBaxterOperator w A) :
    P.tridendriformAlgebra.toLeftDendriform = P.dendriformAlgebra := rfl

/-- The zero weight-$0$ Rota–Baxter operator induces the zero dendriform algebra on $A$. -/
@[simp, grind =] theorem zero_dendriformAlgebra :
    (0 : RotaBaxterOperator (0 : R) A).dendriformAlgebra = 0 := by
  ext x y <;>
    simp only [dendriformAlgebra_prec_apply, dendriformAlgebra_succ_apply, zero_apply, mul_zero,
      zero_mul, zero_smul, add_zero, DendriformAlgebra.zero_prec, DendriformAlgebra.zero_succ,
      LinearMap.zero_apply]

/-- At weight $0$, `P.dendriformAlgebra` agrees with `P.isRotaBaxterOperator.dendriformAlgebra`. -/
theorem zero_weight_dendriformAlgebra_eq (P : RotaBaxterOperator (0 : R) A) :
    P.dendriformAlgebra = P.isRotaBaxterOperator.dendriformAlgebra := by
  rw [dendriformAlgebra_def, IsRotaBaxterOperator.weightedDendriformAlgebra_zero]

/-- Every bundled Rota–Baxter operator $P$ satisfies $P(x *_{P,w} y) = P(x) P(y)$. -/
theorem map_totalMul (P : RotaBaxterOperator w A) (x y : A) :
    P (P.dendriformAlgebra.totalMul x y) = P x * P y :=
  P.isRotaBaxterOperator.map_weightedTotalMul x y

/-- Bundled non-unital ring homomorphism from `P.dendriformAlgebra.Assoc` to $A$ induced by $P$. -/
def toAssocMulHom (P : RotaBaxterOperator w A) : P.dendriformAlgebra.Assoc →ₙ+* A where
  toFun x := P x.val
  map_mul' x y := P.map_totalMul x.val y.val
  map_zero' := map_zero P
  map_add' x y := map_add P x.val y.val

lemma toAssocMulHom_def (P : RotaBaxterOperator w A) :
    P.toAssocMulHom = ⟨⟨fun x ↦ P x.val, fun x y ↦ P.map_totalMul x.val y.val⟩, map_zero P,
      fun x y ↦ map_add P x.val y.val⟩ := rfl

@[simp, grind =] lemma toAssocMulHom_apply (P : RotaBaxterOperator w A)
    (x : P.dendriformAlgebra.Assoc) : P.toAssocMulHom x = P x.val := rfl

/-- Pointwise double Rota–Baxter identity of weight $w$ on `P.dendriformAlgebra.totalMul`. -/
theorem isRotaBaxterOperator_on_totalMul (P : RotaBaxterOperator w A) (x y : A) :
    P.dendriformAlgebra.totalMul (P x) (P y) =
      P (P.dendriformAlgebra.totalMul (P x) y + P.dendriformAlgebra.totalMul x (P y) +
        w • P.dendriformAlgebra.totalMul x y) :=
  P.isRotaBaxterOperator.isRotaBaxterOperator_on_weightedTotalMul x y

/-- $R$-linear endomorphism `Assoc.ofAssoc ∘ P ∘ Assoc.val` on `P.dendriformAlgebra.Assoc`. -/
def assocLinearMap (P : RotaBaxterOperator w A) :
    P.dendriformAlgebra.Assoc →ₗ[R] P.dendriformAlgebra.Assoc where
  toFun x := .ofAssoc (P x.val)
  map_add' x y := DendriformAlgebra.Assoc.ext (map_add P x.val y.val)
  map_smul' r x := DendriformAlgebra.Assoc.ext (map_smul P r x.val)

lemma assocLinearMap_def (P : RotaBaxterOperator w A) :
    P.assocLinearMap = ⟨⟨fun x ↦ .ofAssoc (P x.val),
      fun x y ↦ DendriformAlgebra.Assoc.ext (map_add P x.val y.val)⟩,
      fun r x ↦ DendriformAlgebra.Assoc.ext (map_smul P r x.val)⟩ := rfl

lemma coe_assocLinearMap (P : RotaBaxterOperator w A) :
    ⇑P.assocLinearMap = DendriformAlgebra.Assoc.ofAssoc ∘ P ∘ DendriformAlgebra.Assoc.val := rfl

@[simp, grind =] lemma assocLinearMap_val (P : RotaBaxterOperator w A)
    (x : P.dendriformAlgebra.Assoc) : (P.assocLinearMap x).val = P x.val := rfl

/-- Double Rota–Baxter theorem: `P.assocLinearMap` satisfies `IsRotaBaxterOperator w` on the total
associative $R$-algebra `P.dendriformAlgebra.Assoc`. -/
theorem isRotaBaxterOperator_assocLinearMap (P : RotaBaxterOperator w A) :
    IsRotaBaxterOperator w P.assocLinearMap := by
  rw [isRotaBaxterOperator_iff]
  intro x y; ext
  exact P.isRotaBaxterOperator_on_totalMul x.val y.val

/-- Bundled double Rota–Baxter operator of weight $w$ on `P.dendriformAlgebra.Assoc`. -/
def onAssoc (P : RotaBaxterOperator w A) : RotaBaxterOperator w P.dendriformAlgebra.Assoc :=
  ⟨P.assocLinearMap, P.isRotaBaxterOperator_assocLinearMap⟩

lemma onAssoc_def (P : RotaBaxterOperator w A) :
    P.onAssoc = ⟨P.assocLinearMap, P.isRotaBaxterOperator_assocLinearMap⟩ := rfl

@[simp, grind =] lemma onAssoc_val (P : RotaBaxterOperator w A) (x : P.dendriformAlgebra.Assoc) :
    (P.onAssoc x).val = P x.val := rfl

@[simp, grind =] lemma toLinearMap_onAssoc (P : RotaBaxterOperator w A) :
    P.onAssoc.toLinearMap = P.assocLinearMap := rfl

/-- Passing across `RelRotaBaxterOperator.adjointEquiv` preserves `dendriformAlgebra`. -/
@[simp, grind =] theorem adjointEquiv_dendriformAlgebra
    (T : RelRotaBaxterOperator (RotaBaxter.Bimodule.adjoint R A)) :
    (RelRotaBaxterOperator.adjointEquiv R A T).dendriformAlgebra = T.dendriformAlgebra := by
  ext x y <;>
    simp only [dendriformAlgebra_prec_apply, dendriformAlgebra_succ_apply,
      RelRotaBaxterOperator.adjointEquiv_apply, RelRotaBaxterOperator.dendriformAlgebra_prec_apply,
      RelRotaBaxterOperator.dendriformAlgebra_succ_apply, RotaBaxter.Bimodule.adjoint_rsmul_apply,
      RotaBaxter.Bimodule.adjoint_lsmul_apply, zero_smul, add_zero]

end RotaBaxterOperator

end WeightedAguiarDendriform

section TridendriformMorphisms

variable {R A B C : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]

/-- Predicate asserting that an $R$-linear map $f : A \to_R B$ intertwines two triples of
$R$-bilinear operations `(prec₁, succ₁, dot₁)` and `(prec₂, succ₂, dot₂)`. -/
def IsTridendriformHom (prec₁ succ₁ dot₁ : A →ₗ[R] A →ₗ[R] A)
    (prec₂ succ₂ dot₂ : B →ₗ[R] B →ₗ[R] B) (f : A →ₗ[R] B) : Prop :=
  (∀ x y : A, f (prec₁ x y) = prec₂ (f x) (f y)) ∧
    (∀ x y : A, f (succ₁ x y) = succ₂ (f x) (f y)) ∧ ∀ x y : A, f (dot₁ x y) = dot₂ (f x) (f y)

theorem isTridendriformHom_def (prec₁ succ₁ dot₁ : A →ₗ[R] A →ₗ[R] A)
    (prec₂ succ₂ dot₂ : B →ₗ[R] B →ₗ[R] B) (f : A →ₗ[R] B) :
    IsTridendriformHom prec₁ succ₁ dot₁ prec₂ succ₂ dot₂ f =
      ((∀ x y : A, f (prec₁ x y) = prec₂ (f x) (f y)) ∧
        (∀ x y : A, f (succ₁ x y) = succ₂ (f x) (f y)) ∧
        ∀ x y : A, f (dot₁ x y) = dot₂ (f x) (f y)) := rfl

/-- Definitional characterization of `IsTridendriformHom`. -/
@[simp, grind =] lemma isTridendriformHom_iff {prec₁ succ₁ dot₁ : A →ₗ[R] A →ₗ[R] A}
    {prec₂ succ₂ dot₂ : B →ₗ[R] B →ₗ[R] B} {f : A →ₗ[R] B} :
    IsTridendriformHom prec₁ succ₁ dot₁ prec₂ succ₂ dot₂ f ↔
      (∀ x y : A, f (prec₁ x y) = prec₂ (f x) (f y)) ∧
        (∀ x y : A, f (succ₁ x y) = succ₂ (f x) (f y)) ∧
        ∀ x y : A, f (dot₁ x y) = dot₂ (f x) (f y) := Iff.rfl

/-- The identity $R$-linear map satisfies `IsTridendriformHom` for any operation triple. -/
theorem isTridendriformHom_id (prec succ dot : A →ₗ[R] A →ₗ[R] A) :
    IsTridendriformHom prec succ dot prec succ dot (LinearMap.id : A →ₗ[R] A) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Composition of $R$-linear maps preserves `IsTridendriformHom`. -/
theorem IsTridendriformHom.comp {prec₁ succ₁ dot₁ : A →ₗ[R] A →ₗ[R] A}
    {prec₂ succ₂ dot₂ : B →ₗ[R] B →ₗ[R] B} {prec₃ succ₃ dot₃ : C →ₗ[R] C →ₗ[R] C}
    {g : B →ₗ[R] C} {f : A →ₗ[R] B}
    (hg : IsTridendriformHom prec₂ succ₂ dot₂ prec₃ succ₃ dot₃ g)
    (hf : IsTridendriformHom prec₁ succ₁ dot₁ prec₂ succ₂ dot₂ f) :
    IsTridendriformHom prec₁ succ₁ dot₁ prec₃ succ₃ dot₃ (g.comp f) :=
  ⟨fun x y ↦ by rw [LinearMap.comp_apply, hf.1 x y, hg.1 (f x) (f y)]; rfl,
    fun x y ↦ by rw [LinearMap.comp_apply, hf.2.1 x y, hg.2.1 (f x) (f y)]; rfl,
    fun x y ↦ by rw [LinearMap.comp_apply, hf.2.2 x y, hg.2.2 (f x) (f y)]; rfl⟩

/-- Every tridendriform homomorphism induces a dendriform homomorphism on left foldings. -/
theorem IsTridendriformHom.leftDendriform {prec₁ succ₁ dot₁ : A →ₗ[R] A →ₗ[R] A}
    {prec₂ succ₂ dot₂ : B →ₗ[R] B →ₗ[R] B} {f : A →ₗ[R] B}
    (hf : IsTridendriformHom prec₁ succ₁ dot₁ prec₂ succ₂ dot₂ f) :
    IsDendriformHom (prec₁ + dot₁) succ₁ (prec₂ + dot₂) succ₂ f := by
  rw [isDendriformHom_iff]
  exact ⟨fun x y ↦ by simp only [LinearMap.add_apply, map_add, hf.1 x y, hf.2.2 x y], hf.2.1⟩

end TridendriformMorphisms

section AguiarDendriformFunctoriality

variable {R A B C : Type*} [CommSemiring R]
  [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalSemiring B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
  [NonUnitalSemiring C] [Module R C] [IsScalarTower R C C] [SMulCommClass R C C]

namespace IsRotaBaxterHom

variable {P₁ : A →ₗ[R] A} {P₂ : B →ₗ[R] B} {f : A →ₗ[R] B}

/-- Functoriality of the Loday–Ronco construction: every Rota–Baxter morphism preserves the
tridendriform operations of weight $w \in R$. -/
theorem isTridendriformHom (w : R) (hf : IsRotaBaxterHom P₁ P₂ f) :
    IsTridendriformHom (RotaBaxter.dendriformPrec P₁) (RotaBaxter.dendriformSucc P₁)
      (RotaBaxter.tridendriformDot (A := A) w) (RotaBaxter.dendriformPrec P₂)
      (RotaBaxter.dendriformSucc P₂) (RotaBaxter.tridendriformDot (A := B) w) f := by
  rw [isTridendriformHom_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [RotaBaxter.dendriformPrec_apply, hf.map_mul, hf.map_op]
  · simp only [RotaBaxter.dendriformSucc_apply, hf.map_mul, hf.map_op]
  · simp only [RotaBaxter.tridendriformDot_apply, map_smul, hf.map_mul]

/-- Functoriality of the weighted Aguiar–Ebrahimi-Fard construction on Rota–Baxter morphisms. -/
theorem isDendriformHom_weighted (w : R) (hf : IsRotaBaxterHom P₁ P₂ f) :
    IsDendriformHom (RotaBaxter.weightedDendriformPrec w P₁) (RotaBaxter.dendriformSucc P₁)
      (RotaBaxter.weightedDendriformPrec w P₂) (RotaBaxter.dendriformSucc P₂) f :=
  (hf.isTridendriformHom w).leftDendriform

/-- Functoriality of Aguiar's weight-$0$ dendriform construction on Rota–Baxter morphisms. -/
theorem isDendriformHom (hf : IsRotaBaxterHom P₁ P₂ f) :
    IsDendriformHom (RotaBaxter.dendriformPrec P₁) (RotaBaxter.dendriformSucc P₁)
      (RotaBaxter.dendriformPrec P₂) (RotaBaxter.dendriformSucc P₂) f := by
  have h0 := hf.isDendriformHom_weighted (0 : R)
  rwa [RotaBaxter.weightedDendriformPrec_zero, RotaBaxter.weightedDendriformPrec_zero] at h0

end IsRotaBaxterHom

namespace RotaBaxterHom

/-- Every bundled `RotaBaxterHom` preserves Loday–Ronco's tridendriform operations of weight $w$. -/
theorem isTridendriformHom {P₁ : A →ₗ[R] A} {P₂ : B →ₗ[R] B} (w : R) (f : RotaBaxterHom P₁ P₂) :
    IsTridendriformHom (RotaBaxter.dendriformPrec P₁) (RotaBaxter.dendriformSucc P₁)
      (RotaBaxter.tridendriformDot (A := A) w) (RotaBaxter.dendriformPrec P₂)
      (RotaBaxter.dendriformSucc P₂) (RotaBaxter.tridendriformDot (A := B) w) f.toLinearMap :=
  f.isRotaBaxterHom.isTridendriformHom w

/-- Every bundled `RotaBaxterHom` preserves weighted dendriform operations of weight $w$. -/
theorem isDendriformHom_weighted {P₁ : A →ₗ[R] A} {P₂ : B →ₗ[R] B} (w : R)
    (f : RotaBaxterHom P₁ P₂) :
    IsDendriformHom (RotaBaxter.weightedDendriformPrec w P₁) (RotaBaxter.dendriformSucc P₁)
      (RotaBaxter.weightedDendriformPrec w P₂) (RotaBaxter.dendriformSucc P₂) f.toLinearMap :=
  f.isRotaBaxterHom.isDendriformHom_weighted w

/-- Every bundled `RotaBaxterHom` preserves Aguiar's weight-$0$ dendriform operations. -/
theorem isDendriformHom {P₁ : A →ₗ[R] A} {P₂ : B →ₗ[R] B} (f : RotaBaxterHom P₁ P₂) :
    IsDendriformHom (RotaBaxter.dendriformPrec P₁) (RotaBaxter.dendriformSucc P₁)
      (RotaBaxter.dendriformPrec P₂) (RotaBaxter.dendriformSucc P₂) f.toLinearMap :=
  f.isRotaBaxterHom.isDendriformHom

/-- Bundled `DendriformHom` between induced `DendriformAlgebra` structures associated to $f$. -/
def toDendriformHom {w : R} (P₁ : RotaBaxterOperator w A) (P₂ : RotaBaxterOperator w B)
    (f : RotaBaxterHom P₁.toLinearMap P₂.toLinearMap) :
    DendriformHom P₁.dendriformAlgebra P₂.dendriformAlgebra :=
  DendriformHom.ofIsDendriformHom f.toLinearMap (f.isDendriformHom_weighted w)

lemma toDendriformHom_def {w : R} (P₁ : RotaBaxterOperator w A) (P₂ : RotaBaxterOperator w B)
    (f : RotaBaxterHom P₁.toLinearMap P₂.toLinearMap) :
    f.toDendriformHom P₁ P₂ =
      DendriformHom.ofIsDendriformHom f.toLinearMap (f.isDendriformHom_weighted w) := rfl

@[simp, grind =] lemma toDendriformHom_apply {w : R} (P₁ : RotaBaxterOperator w A)
    (P₂ : RotaBaxterOperator w B) (f : RotaBaxterHom P₁.toLinearMap P₂.toLinearMap) (x : A) :
    f.toDendriformHom P₁ P₂ x = f x := rfl

/-- `RotaBaxterHom.toDendriformHom` preserves identity morphisms. -/
@[simp, grind =] theorem toDendriformHom_id {w : R} (P : RotaBaxterOperator w A) :
    (RotaBaxterHom.id P.toLinearMap).toDendriformHom P P =
      DendriformHom.id P.dendriformAlgebra := by
  ext x; rfl

/-- `RotaBaxterHom.toDendriformHom` preserves composition of Rota–Baxter morphisms. -/
@[simp, grind =] theorem toDendriformHom_comp {w : R} (P₁ : RotaBaxterOperator w A)
    (P₂ : RotaBaxterOperator w B) (P₃ : RotaBaxterOperator w C)
    (g : RotaBaxterHom P₂.toLinearMap P₃.toLinearMap)
    (f : RotaBaxterHom P₁.toLinearMap P₂.toLinearMap) :
    (g.comp f).toDendriformHom P₁ P₃ =
      (g.toDendriformHom P₂ P₃).comp (f.toDendriformHom P₁ P₂) := by
  ext x; rfl

end RotaBaxterHom

end AguiarDendriformFunctoriality

section WeightedDendriformPreLieAndConj

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Over a commutative ring $R$, the left pre-Lie product of the weighted dendriform algebra
induced by $P$ equals $P(x) y - y P(x) - w \cdot (y x)$. -/
@[grind =] theorem IsRotaBaxterOperator.weightedDendriformAlgebra_preLie_apply {w : R}
    {P : A →ₗ[R] A} (hP : IsRotaBaxterOperator w P) (x y : A) :
    hP.weightedDendriformAlgebra.preLie x y = P x * y - y * P x - w • (y * x) := by
  rw [DendriformAlgebra.preLie_apply, weightedDendriformAlgebra_succ_apply,
    weightedDendriformAlgebra_prec_apply, sub_sub]

/-- Over a commutative ring $R$, passing from $P$ to $\widetilde{P}_w = -w\,\mathrm{id}_A - P$
negates the total associative product. -/
@[grind =] theorem IsRotaBaxterOperator.conj_weightedDendriformAlgebra_totalMul_apply {w : R}
    {P : A →ₗ[R] A} (hP : IsRotaBaxterOperator w P) (x y : A) :
    hP.conj.weightedDendriformAlgebra.totalMul x y =
      -(hP.weightedDendriformAlgebra.totalMul x y) := by
  simp only [DendriformAlgebra.totalMul_apply, weightedDendriformAlgebra_prec_apply,
    weightedDendriformAlgebra_succ_apply, RotaBaxter.conj_apply, sub_eq_add_neg, mul_add, add_mul,
    mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
  abel

namespace RotaBaxterOperator

variable {w : R}

/-- Over a commutative ring $R$, the left pre-Lie bracket of `P.dendriformAlgebra` is
$P(x) y - y P(x) - w \cdot (y x)$. -/
@[grind =] theorem dendriformAlgebra_preLie_apply (P : RotaBaxterOperator w A) (x y : A) :
    P.dendriformAlgebra.preLie x y = P x * y - y * P x - w • (y * x) :=
  P.isRotaBaxterOperator.weightedDendriformAlgebra_preLie_apply x y

/-- Over a commutative ring $R$, passing from $P$ to `P.conj` negates the total associative
product: $x *_{\widetilde{P}_w, w} y = -(x *_{P, w} y)$. -/
@[grind =] theorem conj_dendriformAlgebra_totalMul_apply (P : RotaBaxterOperator w A) (x y : A) :
    P.conj.dendriformAlgebra.totalMul x y = -(P.dendriformAlgebra.totalMul x y) :=
  P.isRotaBaxterOperator.conj_weightedDendriformAlgebra_totalMul_apply x y

/-- Bilinear equality expressing that conjugate Rota–Baxter duality negates `totalMul`. -/
@[simp, grind =] theorem conj_dendriformAlgebra_totalMul (P : RotaBaxterOperator w A) :
    P.conj.dendriformAlgebra.totalMul = -P.dendriformAlgebra.totalMul :=
  LinearMap.ext₂ P.conj_dendriformAlgebra_totalMul_apply

end RotaBaxterOperator

end WeightedDendriformPreLieAndConj

section CommutativeAguiarZinbiel

variable {R A : Type*} [CommSemiring R] [NonUnitalCommSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Over a non-unital commutative associative $R$-algebra $A$, $x \succ_P y = y \prec_P x$. -/
theorem RotaBaxter.dendriformSucc_eq_flip_dendriformPrec (P : A →ₗ[R] A) :
    RotaBaxter.dendriformSucc P = (RotaBaxter.dendriformPrec P).flip := by
  ext x y
  simp only [RotaBaxter.dendriformSucc_apply, LinearMap.flip_apply,
    RotaBaxter.dendriformPrec_apply, mul_comm]

namespace IsRotaBaxterOperator

variable {P : A →ₗ[R] A}

/-- Over a non-unital commutative associative $R$-algebra $A$, a weight-$0$ Rota–Baxter operator $P$
induces a symmetric dendriform algebra. -/
theorem isSymmetric_dendriformAlgebra (hP : IsRotaBaxterOperator (0 : R) P) :
    hP.dendriformAlgebra.IsSymmetric := by
  rw [DendriformAlgebra.isSymmetric_iff]
  intro x y
  simp only [dendriformAlgebra_succ_apply, dendriformAlgebra_prec_apply, mul_comm]

/-- Aguiar–Loday theorem: over a non-unital commutative associative $R$-algebra $A$, a weight-$0$
Rota–Baxter operator $P$ induces a Zinbiel operation $x \prec_P y = x P(y)$. -/
theorem isZinbielOp (hP : IsRotaBaxterOperator (0 : R) P) :
    IsZinbielOp (RotaBaxter.dendriformPrec P) :=
  hP.isSymmetric_dendriformAlgebra.isZinbielOp_prec

/-- Bundled `ZinbielAlgebra` on a commutative $R$-algebra $A$ induced by a weight-$0$ operator $P$.
-/
def zinbielAlgebra (hP : IsRotaBaxterOperator (0 : R) P) : ZinbielAlgebra R A :=
  ZinbielAlgebra.ofIsZinbielOp (RotaBaxter.dendriformPrec P) hP.isZinbielOp

lemma zinbielAlgebra_def (hP : IsRotaBaxterOperator (0 : R) P) :
    hP.zinbielAlgebra =
      ZinbielAlgebra.ofIsZinbielOp (RotaBaxter.dendriformPrec P) hP.isZinbielOp := rfl

@[simp, grind =] lemma zinbielAlgebra_prec_apply (hP : IsRotaBaxterOperator (0 : R) P) (x y : A) :
    hP.zinbielAlgebra.prec x y = x * P y := rfl

@[grind =] lemma zinbielAlgebra_totalMul_apply (hP : IsRotaBaxterOperator (0 : R) P) (x y : A) :
    hP.zinbielAlgebra.totalMul x y = x * P y + y * P x := rfl

/-- Converting `IsRotaBaxterOperator.zinbielAlgebra` to a symmetric dendriform algebra recovers
`IsRotaBaxterOperator.dendriformAlgebra`. -/
@[simp, grind =] theorem toDendriformAlgebra_zinbielAlgebra (hP : IsRotaBaxterOperator (0 : R) P) :
    hP.zinbielAlgebra.toDendriformAlgebra = hP.dendriformAlgebra := by
  ext x y
  · rfl
  · simp only [ZinbielAlgebra.toDendriformAlgebra_succ_apply, zinbielAlgebra_prec_apply,
      dendriformAlgebra_succ_apply, mul_comm]

end IsRotaBaxterOperator

namespace RotaBaxterOperator

/-- A bundled weight-$0$ Rota–Baxter operator $P$ on a commutative $R$-algebra $A$ induces a
symmetric `DendriformAlgebra`. -/
theorem isSymmetric_dendriformAlgebra (P : RotaBaxterOperator (0 : R) A) :
    P.dendriformAlgebra.IsSymmetric := by
  rw [P.zero_weight_dendriformAlgebra_eq]
  exact P.isRotaBaxterOperator.isSymmetric_dendriformAlgebra

/-- Bundled `ZinbielAlgebra` on a commutative $R$-algebra $A$ induced by $P$ of weight $0$. -/
def zinbielAlgebra (P : RotaBaxterOperator (0 : R) A) : ZinbielAlgebra R A :=
  P.isRotaBaxterOperator.zinbielAlgebra

lemma zinbielAlgebra_def (P : RotaBaxterOperator (0 : R) A) :
    P.zinbielAlgebra = P.isRotaBaxterOperator.zinbielAlgebra := rfl

@[simp, grind =] lemma zinbielAlgebra_prec_apply (P : RotaBaxterOperator (0 : R) A) (x y : A) :
    P.zinbielAlgebra.prec x y = x * P y := rfl

@[grind =] lemma zinbielAlgebra_totalMul_apply (P : RotaBaxterOperator (0 : R) A) (x y : A) :
    P.zinbielAlgebra.totalMul x y = x * P y + y * P x := rfl

/-- The zero weight-$0$ Rota–Baxter operator induces the zero Zinbiel algebra on $A$. -/
@[simp, grind =] theorem zero_zinbielAlgebra :
    (0 : RotaBaxterOperator (0 : R) A).zinbielAlgebra = 0 := by
  ext x y
  simp only [zinbielAlgebra_prec_apply, zero_apply, mul_zero, ZinbielAlgebra.zero_prec,
    LinearMap.zero_apply]

/-- Converting `P.zinbielAlgebra` to a symmetric dendriform algebra recovers `P.dendriformAlgebra`.
-/
@[simp, grind =] theorem toDendriformAlgebra_zinbielAlgebra (P : RotaBaxterOperator (0 : R) A) :
    P.zinbielAlgebra.toDendriformAlgebra = P.dendriformAlgebra := by
  rw [zinbielAlgebra_def, P.zero_weight_dendriformAlgebra_eq,
    IsRotaBaxterOperator.toDendriformAlgebra_zinbielAlgebra]

end RotaBaxterOperator

end CommutativeAguiarZinbiel

section AguiarDendriformExamples

namespace RotaBaxter

/-- On `DualNumber R`, `(dualEpsOperator R).zinbielAlgebra` equals `DualNumber.zinbielAlgebra R`. -/
@[simp, grind =] theorem dualEpsOperator_zinbielAlgebra (R : Type*) [CommSemiring R] :
    (dualEpsOperator R).zinbielAlgebra = DualNumber.zinbielAlgebra R := by
  apply ZinbielAlgebra.ext; intro x y; apply TrivSqZeroExt.ext
  · simp only [RotaBaxterOperator.zinbielAlgebra_prec_apply, TrivSqZeroExt.fst_mul,
      dualEpsOperator_apply, dualEpsOp_fst, mul_zero, DualNumber.zinbielAlgebra_prec_apply,
      TrivSqZeroExt.fst_inr]
  · simp only [RotaBaxterOperator.zinbielAlgebra_prec_apply, TrivSqZeroExt.snd_mul,
      dualEpsOperator_apply, dualEpsOp_fst, dualEpsOp_snd, smul_eq_mul, MulOpposite.op_zero,
      zero_smul, add_zero, DualNumber.zinbielAlgebra_prec_apply, TrivSqZeroExt.snd_inr]

/-- On `DualNumber R`, `(dualEpsOperator R).dendriformAlgebra` equals
`DualNumber.dendriformAlgebra R`. -/
@[simp, grind =] theorem dualEpsOperator_dendriformAlgebra (R : Type*) [CommSemiring R] :
    (dualEpsOperator R).dendriformAlgebra = DualNumber.dendriformAlgebra R := by
  rw [← (dualEpsOperator R).toDendriformAlgebra_zinbielAlgebra, dualEpsOperator_zinbielAlgebra,
    DualNumber.dendriformAlgebra_def]

/-- On `DualNumber R`, `(dualEpsOperator R).tridendriformAlgebra` equals
`DualNumber.tridendriformAlgebra R`. -/
@[simp, grind =] theorem dualEpsOperator_tridendriformAlgebra (R : Type*) [CommSemiring R] :
    (dualEpsOperator R).tridendriformAlgebra = DualNumber.tridendriformAlgebra R := by
  rw [DualNumber.tridendriformAlgebra_def, ← dualEpsOperator_dendriformAlgebra]
  apply TridendriformAlgebra.ext <;> intro x y
  · simp only [RotaBaxterOperator.tridendriformAlgebra_prec_apply,
      DendriformAlgebra.toTridendriformAlgebra_prec_apply,
      RotaBaxterOperator.dendriformAlgebra_prec_apply, zero_smul, add_zero]
  · rfl
  · simp only [RotaBaxterOperator.tridendriformAlgebra_dot_apply, zero_smul,
      DendriformAlgebra.toTridendriformAlgebra_dot_apply]

/-- Over a nontrivial commutative semiring $R$, `(dualEpsOperator R).zinbielAlgebra.prec 1 1`
is nonzero. -/
theorem dualEpsOperator_zinbielAlgebra_prec_one_one_ne_zero (R : Type*) [CommSemiring R]
    [Nontrivial R] : (dualEpsOperator R).zinbielAlgebra.prec 1 1 ≠ 0 := by
  intro h
  have hsnd := congr_arg TrivSqZeroExt.snd h
  simp only [RotaBaxterOperator.zinbielAlgebra_prec_apply, one_mul, dualEpsOperator_apply,
    dualEpsOp_snd, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_zero] at hsnd
  exact one_ne_zero hsnd

/-- Over a nontrivial commutative semiring $R$, `(dualEpsOperator R).dendriformAlgebra.prec 1 1`
is nonzero. -/
theorem dualEpsOperator_dendriformAlgebra_prec_one_one_ne_zero (R : Type*) [CommSemiring R]
    [Nontrivial R] : (dualEpsOperator R).dendriformAlgebra.prec 1 1 ≠ 0 := by
  rw [← (dualEpsOperator R).toDendriformAlgebra_zinbielAlgebra,
    ZinbielAlgebra.toDendriformAlgebra_prec_apply]
  exact dualEpsOperator_zinbielAlgebra_prec_one_one_ne_zero R

/-- Over a nontrivial commutative semiring $R$, `(dualEpsOperator R).tridendriformAlgebra.prec 1 1`
is nonzero. -/
theorem dualEpsOperator_tridendriformAlgebra_prec_one_one_ne_zero (R : Type*) [CommSemiring R]
    [Nontrivial R] : (dualEpsOperator R).tridendriformAlgebra.prec 1 1 ≠ 0 := by
  change (dualEpsOperator R).zinbielAlgebra.prec 1 1 ≠ 0
  exact dualEpsOperator_zinbielAlgebra_prec_one_one_ne_zero R

/-- On $R \times R$, `(fstProjOperator R).dendriformAlgebra` equals
`Prod.fstProjDendriformAlgebra R`. -/
@[simp, grind =] theorem fstProjOperator_dendriformAlgebra (R : Type*) [CommRing R] :
    (fstProjOperator R).dendriformAlgebra = Prod.fstProjDendriformAlgebra R := by
  apply DendriformAlgebra.ext <;> intro x y
  · rw [Prod.fstProjDendriformAlgebra_def, DendriformAlgebra.ofIsDendriformPair_prec_apply,
      Prod.fstProjPrec_eq_mul_sub, RotaBaxterOperator.dendriformAlgebra_prec_apply,
      fstProjOperator_apply, neg_one_smul, ← sub_eq_add_neg]
  · rw [Prod.fstProjDendriformAlgebra_def, DendriformAlgebra.ofIsDendriformPair_succ_apply,
      Prod.fstProjSucc_eq_mul, RotaBaxterOperator.dendriformAlgebra_succ_apply,
      fstProjOperator_apply]

/-- Over a nontrivial commutative ring $R$, `(fstProjOperator R).dendriformAlgebra` is not
symmetric. -/
theorem not_isSymmetric_fstProjOperator_dendriformAlgebra (R : Type*) [CommRing R]
    [Nontrivial R] : ¬ (fstProjOperator R).dendriformAlgebra.IsSymmetric := by
  rw [fstProjOperator_dendriformAlgebra]
  exact Prod.not_isSymmetric_fstProjDendriformAlgebra R

/-- `RotaBaxter.fstProjProd` is a tridendriform endomorphism of the weight-$-1$ structure on
$R \times R$. -/
theorem isTridendriformHom_fstProjProd (R : Type*) [CommRing R] :
    IsTridendriformHom (dendriformPrec (fstProjProd R)) (dendriformSucc (fstProjProd R))
      (tridendriformDot (A := R × R) (-1 : R)) (dendriformPrec (fstProjProd R))
      (dendriformSucc (fstProjProd R)) (tridendriformDot (A := R × R) (-1 : R))
      (fstProjProd R) :=
  (isRotaBaxterHom_fstProjProd R).isTridendriformHom (-1 : R)

/-- `RotaBaxter.fstProjProd` is a dendriform endomorphism of the weight-$-1$ structure on
$R \times R$. -/
theorem isDendriformHom_fstProjProd (R : Type*) [CommRing R] :
    IsDendriformHom (weightedDendriformPrec (-1 : R) (fstProjProd R))
      (dendriformSucc (fstProjProd R)) (weightedDendriformPrec (-1 : R) (fstProjProd R))
      (dendriformSucc (fstProjProd R)) (fstProjProd R) :=
  (isRotaBaxterHom_fstProjProd R).isDendriformHom_weighted (-1 : R)

/-- Bundled dendriform endomorphism of `(fstProjOperator R).dendriformAlgebra` induced by
`RotaBaxter.fstProjHom`. -/
def fstProjDendriformHom (R : Type*) [CommRing R] :
    DendriformHom (fstProjOperator R).dendriformAlgebra (fstProjOperator R).dendriformAlgebra :=
  (fstProjHom R).toDendriformHom (fstProjOperator R) (fstProjOperator R)

lemma fstProjDendriformHom_def (R : Type*) [CommRing R] :
    fstProjDendriformHom R =
      (fstProjHom R).toDendriformHom (fstProjOperator R) (fstProjOperator R) := rfl

@[simp, grind =] lemma fstProjDendriformHom_apply {R : Type*} [CommRing R] (x : R × R) :
    fstProjDendriformHom R x = (x.1, 0) := rfl

/-- Over a nontrivial commutative ring $R$, `RotaBaxter.fstProjDendriformHom` is nonzero. -/
theorem fstProjDendriformHom_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    fstProjDendriformHom R ≠ 0 := by
  intro h
  have h1 := congr_arg (fun f ↦ (f (1, 0)).1) h
  simp only [fstProjDendriformHom_apply, DendriformHom.zero_apply, Prod.fst_zero] at h1
  exact one_ne_zero h1

/-- Over a nontrivial commutative ring $R$, `RotaBaxter.fstProjDendriformHom` is distinct from
`DendriformHom.id`. -/
theorem fstProjDendriformHom_ne_id (R : Type*) [CommRing R] [Nontrivial R] :
    fstProjDendriformHom R ≠ DendriformHom.id (fstProjOperator R).dendriformAlgebra := by
  intro h
  have h1 := congr_arg (fun f ↦ (f (0, 1)).2) h
  simp only [fstProjDendriformHom_apply, DendriformHom.id_apply] at h1
  exact zero_ne_one h1

end RotaBaxter

/-- Scaling by $2$ on `DualNumber ℤ` is linear and nonzero, but fails `IsTridendriformHom` for
`DualNumber.tridendriformAlgebra ℤ`. -/
theorem not_isTridendriformHom_two_smul_id_dualNumber :
    ¬ IsTridendriformHom
      (DualNumber.tridendriformAlgebra ℤ).prec (DualNumber.tridendriformAlgebra ℤ).succ
      (DualNumber.tridendriformAlgebra ℤ).dot (DualNumber.tridendriformAlgebra ℤ).prec
      (DualNumber.tridendriformAlgebra ℤ).succ (DualNumber.tridendriformAlgebra ℤ).dot
      ((2 : ℤ) • (LinearMap.id : DualNumber ℤ →ₗ[ℤ] DualNumber ℤ)) := by
  intro h
  exact not_isDendriformHom_two_smul_id_dualNumber ⟨h.1, h.2.1⟩

end AguiarDendriformExamples
