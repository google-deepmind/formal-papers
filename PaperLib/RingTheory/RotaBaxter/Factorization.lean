module

public import PaperLib.RingTheory.RotaBaxter.Basic
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Subalgebra Factorization, Modified Yang–Baxter Identity, and Differential Duality

This module develops the internal subring structure, affine Yang–Baxter shifts, differential
duality, unital obstructions, and non-commutative matrix realizations of Rota–Baxter algebras:

- **Image and kernel subalgebras and Atkinson's additive decomposition**: for any Rota–Baxter
  operator $P$ of weight $w$, $\mathrm{im}(P)$ is a non-unital subsemiring, $R$-subalgebra, and
  (over rings) subring of $A$; conjugation $\widetilde{P}_w = -w\,\mathrm{id}_A - P$ satisfies
  $-w x = P(x) + \widetilde{P}_w(x)$, and whenever $w \in R^\times$, $\ker(P)$ is also a
  non-unital subalgebra and subring and $A = \mathrm{im}(P) + \mathrm{im}(\widetilde{P}_w)$.
- **Idempotent weight-$-1$ splitting characterization**: an idempotent $R$-linear endomorphism $P$
  has weight $-1$ if and only if both $\mathrm{im}(P)$ and $\ker(P)$ are closed under
  multiplication, with $\mathrm{im}(\widetilde{P}_{-1}) = \ker(P)$ and
  $A = \mathrm{im}(P) \oplus \ker(P)$.
- **Modified associative Yang–Baxter shift**: $K = 2 P + w\,\mathrm{id}_A$ satisfies the universal
  factor-$4$ defect identity, yielding an explicit bijection between weight-$w$ Rota–Baxter
  operators and modified associative Yang–Baxter operators whenever $2 \in R^\times$.
- **Weighted derivation duality and weight-$0$ unital obstruction**: an $R$-linear equivalence $e$
  is a Rota–Baxter operator of weight $w$ if and only if $e^{-1}$ is a weighted derivation of
  weight $w$; on any nontrivial unital associative ring, no weight-$0$ Rota–Baxter operator hits
  $1$ (with sharpness over additively idempotent semirings).
- **Upper-triangular $2 \times 2$ matrix realization and $\mathbb{Z}$ counterexamples**: the
  upper-triangular projection on $M_2(R)$ is an idempotent weight-$-1$ Rota–Baxter operator that
  is not multiplicative when $R$ is nontrivial.

## Main declarations

- `RotaBaxterOperator.rangeSubsemiring`, `RotaBaxterOperator.rangeSubalgebra`,
  `RotaBaxterOperator.rangeSubring`, `RotaBaxterOperator.kerSubalgebra`,
  `RotaBaxterOperator.kerSubring`, `RotaBaxterOperator.exists_add_mem_rangeSubring_conj`.
- `isRotaBaxterOperator_neg_one_iff_mulClosed_range_ker`, `RotaBaxter.range_conj_neg_one_eq_ker`,
  `RotaBaxter.isCompl_range_ker_of_idempotent`.
- `IsModifiedYangBaxter`, `RotaBaxter.yangBaxterShift`, `RotaBaxter.yangBaxterUnshift`,
  `RotaBaxter.yangBaxterShift_sub_eq_four_smul`, `RotaBaxter.yangBaxterEquiv`.
- `IsWeightedDerivation`, `Derivation.isWeightedDerivation_zero`,
  `isRotaBaxterOperator_toLinearMap_iff_isWeightedDerivation_symm`,
  `IsRotaBaxterOperator.one_notMem_range`, `IsRotaBaxterOperator.not_surjective`.
- `RotaBaxter.upperTriProj`, `RotaBaxter.upperTriOperator`, `RotaBaxter.not_map_mul_upperTriProj`.

## References

* Jianjun Qiu, *Gr\"obner-Shirshov Bases for Commutative Algebras with Multiple Operators and
  Free Commutative Rota-Baxter Algebras*, arXiv:1301.5018 (2013) (source licensed under CC BY
  3.0).
-/

@[expose] public section

section ImageAndKernelSubsemirings

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A] {w : R}

namespace IsRotaBaxterOperator

/-- The image `LinearMap.range P` of any Rota–Baxter operator $P : A \to_R A$ of weight $w$ is
closed under multiplication in $A$. -/
theorem mul_mem_range {P : A →ₗ[R] A} (hP : IsRotaBaxterOperator w P) {y₁ y₂ : A}
    (hy₁ : y₁ ∈ LinearMap.range P) (hy₂ : y₂ ∈ LinearMap.range P) :
    y₁ * y₂ ∈ LinearMap.range P := by
  rcases hy₁ with ⟨x₁, rfl⟩
  rcases hy₂ with ⟨x₂, rfl⟩
  exact ⟨P x₁ * x₂ + x₁ * P x₂ + w • (x₁ * x₂), (hP.map_mul_map x₁ x₂).symm⟩

/-- If $P : A \to_R A$ is a Rota–Baxter operator whose weight $w \in R^\times$ is a unit, then
$P(x) = 0$ and $P(y) = 0$ imply $P(x y) = 0$. -/
theorem mul_mem_ker_of_isUnit {P : A →ₗ[R] A} (hP : IsRotaBaxterOperator w P) (hw : IsUnit w)
    {x y : A} (hx : P x = 0) (hy : P y = 0) : P (x * y) = 0 := by
  have h0 : w • P (x * y) = 0 := by
    have h := hP.map_mul_map x y
    simp only [hx, hy, zero_mul, mul_zero, add_zero, zero_add, map_smul] at h
    exact h.symm
  rcases hw with ⟨u, rfl⟩
  calc P (x * y)
      = ((u⁻¹ : Rˣ) : R) • ((u : R) • P (x * y)) := by rw [smul_smul, Units.inv_mul, one_smul]
    _ = 0 := by rw [h0, smul_zero]

end IsRotaBaxterOperator

namespace RotaBaxterOperator

/-- The image of a bundled Rota–Baxter operator is closed under multiplication in $A$. -/
theorem mul_mem_range (P : RotaBaxterOperator w A) {y₁ y₂ : A}
    (hy₁ : y₁ ∈ LinearMap.range P.toLinearMap) (hy₂ : y₂ ∈ LinearMap.range P.toLinearMap) :
    y₁ * y₂ ∈ LinearMap.range P.toLinearMap :=
  P.isRotaBaxterOperator.mul_mem_range hy₁ hy₂

/-- The image $\mathrm{im}(P) = \{P(x) \mid x \in A\}$ of a Rota–Baxter operator $P$ of weight $w$
as a `NonUnitalSubsemiring` of $A$. -/
def rangeSubsemiring (P : RotaBaxterOperator w A) : NonUnitalSubsemiring A where
  toAddSubmonoid := (LinearMap.range P.toLinearMap).toAddSubmonoid
  mul_mem' hy₁ hy₂ := P.mul_mem_range hy₁ hy₂

lemma rangeSubsemiring_def (P : RotaBaxterOperator w A) :
    P.rangeSubsemiring = ⟨(LinearMap.range P.toLinearMap).toAddSubmonoid,
      fun hy₁ hy₂ ↦ P.mul_mem_range hy₁ hy₂⟩ := rfl

@[simp, grind =] lemma mem_rangeSubsemiring_iff (P : RotaBaxterOperator w A) {y : A} :
    y ∈ P.rangeSubsemiring ↔ ∃ x : A, P x = y := Iff.rfl

@[simp, grind =] lemma coe_rangeSubsemiring (P : RotaBaxterOperator w A) :
    (P.rangeSubsemiring : Set A) = Set.range P := rfl

lemma apply_mem_rangeSubsemiring (P : RotaBaxterOperator w A) (x : A) :
    P x ∈ P.rangeSubsemiring := ⟨x, rfl⟩

/-- The image $\mathrm{im}(P) = \{P(x) \mid x \in A\}$ of a Rota–Baxter operator $P$ of weight $w$
as a `NonUnitalSubalgebra` of $A$ over $R$. -/
def rangeSubalgebra (P : RotaBaxterOperator w A) : NonUnitalSubalgebra R A where
  toNonUnitalSubsemiring := P.rangeSubsemiring
  smul_mem' c _ hy := (LinearMap.range P.toLinearMap).smul_mem c hy

lemma rangeSubalgebra_def (P : RotaBaxterOperator w A) :
    P.rangeSubalgebra =
      ⟨P.rangeSubsemiring, fun c _ hy ↦ (LinearMap.range P.toLinearMap).smul_mem c hy⟩ := rfl

@[simp, grind =] lemma mem_rangeSubalgebra_iff (P : RotaBaxterOperator w A) {y : A} :
    y ∈ P.rangeSubalgebra ↔ ∃ x : A, P x = y := Iff.rfl

@[simp, grind =] lemma rangeSubalgebra_toSubmodule (P : RotaBaxterOperator w A) :
    P.rangeSubalgebra.toSubmodule = LinearMap.range P.toLinearMap := rfl

@[simp, grind =] lemma rangeSubalgebra_toNonUnitalSubsemiring (P : RotaBaxterOperator w A) :
    P.rangeSubalgebra.toNonUnitalSubsemiring = P.rangeSubsemiring := rfl

/-- If $w \in R^\times$ is a unit, then $P(x) = 0$ and $P(y) = 0$ imply $P(x y) = 0$ for a bundled
Rota–Baxter operator $P$ of weight $w$. -/
theorem mul_mem_ker_of_isUnit (P : RotaBaxterOperator w A) (hw : IsUnit w) {x y : A}
    (hx : P x = 0) (hy : P y = 0) : P (x * y) = 0 :=
  P.isRotaBaxterOperator.mul_mem_ker_of_isUnit hw hx hy

/-- When $w \in R^\times$ is a unit, the kernel $\ker(P) = \{x \in A \mid P(x) = 0\}$ of a
Rota–Baxter operator $P$ of weight $w$ forms a `NonUnitalSubalgebra` of $A$ over $R$. -/
def kerSubalgebra (P : RotaBaxterOperator w A) (hw : IsUnit w) : NonUnitalSubalgebra R A where
  toSubmodule := LinearMap.ker P.toLinearMap
  mul_mem' hx hy := P.mul_mem_ker_of_isUnit hw hx hy

lemma kerSubalgebra_def (P : RotaBaxterOperator w A) (hw : IsUnit w) :
    P.kerSubalgebra hw =
      { toSubmodule := LinearMap.ker P.toLinearMap
        mul_mem' := fun hx hy ↦ P.mul_mem_ker_of_isUnit hw hx hy } := rfl

@[simp, grind =] lemma mem_kerSubalgebra_iff (P : RotaBaxterOperator w A) (hw : IsUnit w) {x : A} :
    x ∈ P.kerSubalgebra hw ↔ P x = 0 := Iff.rfl

@[simp, grind =] lemma kerSubalgebra_toSubmodule (P : RotaBaxterOperator w A) (hw : IsUnit w) :
    (P.kerSubalgebra hw).toSubmodule = LinearMap.ker P.toLinearMap := rfl

end RotaBaxterOperator

end ImageAndKernelSubsemirings

section ImageAndKernelSubrings

variable {R A : Type*} [CommSemiring R] [NonUnitalRing A] [Module R A] {w : R}

namespace RotaBaxterOperator

/-- Over a non-unital ring $A$, the image $\mathrm{im}(P) = \{P(x) \mid x \in A\}$ of a Rota–Baxter
operator $P$ of weight $w$ forms a `NonUnitalSubring` of $A$. -/
def rangeSubring (P : RotaBaxterOperator w A) : NonUnitalSubring A where
  toNonUnitalSubsemiring := P.rangeSubsemiring
  neg_mem' := fun ⟨x, hx⟩ ↦ ⟨-x, by rw [map_neg, hx]⟩

lemma rangeSubring_def (P : RotaBaxterOperator w A) :
    P.rangeSubring =
      ⟨P.rangeSubsemiring, fun ⟨x, hx⟩ ↦ ⟨-x, by rw [map_neg, hx]⟩⟩ := rfl

@[simp, grind =] lemma mem_rangeSubring_iff (P : RotaBaxterOperator w A) {y : A} :
    y ∈ P.rangeSubring ↔ ∃ x : A, P x = y := Iff.rfl

@[simp, grind =] lemma rangeSubring_toNonUnitalSubsemiring (P : RotaBaxterOperator w A) :
    P.rangeSubring.toNonUnitalSubsemiring = P.rangeSubsemiring := rfl

lemma apply_mem_rangeSubring (P : RotaBaxterOperator w A) (x : A) :
    P x ∈ P.rangeSubring := ⟨x, rfl⟩

/-- Over a non-unital ring $A$, when $w \in R^\times$ is a unit, the kernel
$\ker(P) = \{x \in A \mid P(x) = 0\}$ of a Rota–Baxter operator $P$ of weight $w$ forms a
`NonUnitalSubring` of $A$. -/
def kerSubring (P : RotaBaxterOperator w A) (hw : IsUnit w) : NonUnitalSubring A where
  toNonUnitalSubsemiring := (P.kerSubalgebra hw).toNonUnitalSubsemiring
  neg_mem' hx := by change P (-_) = 0; rw [map_neg, neg_eq_zero]; exact hx

lemma kerSubring_def (P : RotaBaxterOperator w A) (hw : IsUnit w) :
    P.kerSubring hw = ⟨(P.kerSubalgebra hw).toNonUnitalSubsemiring,
      fun hx ↦ by change P (-_) = 0; rw [map_neg, neg_eq_zero]; exact hx⟩ := rfl

@[simp, grind =] lemma mem_kerSubring_iff (P : RotaBaxterOperator w A) (hw : IsUnit w) {x : A} :
    x ∈ P.kerSubring hw ↔ P x = 0 := Iff.rfl

@[simp, grind =]
lemma kerSubring_toNonUnitalSubsemiring (P : RotaBaxterOperator w A) (hw : IsUnit w) :
    (P.kerSubring hw).toNonUnitalSubsemiring = (P.kerSubalgebra hw).toNonUnitalSubsemiring := rfl

end RotaBaxterOperator

end ImageAndKernelSubrings

section AtkinsonDecomposition

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A] {w : R}

/-- Pointwise Atkinson additive identity $P(x) + \widetilde{P}_w(x) = -w x$ for an $R$-linear
endomorphism $P : A \to_R A$ and its conjugate $\widetilde{P}_w = -w\,\mathrm{id}_A - P$. -/
theorem RotaBaxter.add_conj_apply (w : R) (P : A →ₗ[R] A) (x : A) :
    P x + RotaBaxter.conj w P x = -(w • x) := by
  rw [RotaBaxter.conj_apply, add_sub_cancel]

namespace RotaBaxterOperator

variable [IsScalarTower R A A] [SMulCommClass R A A]

/-- Pointwise Atkinson additive identity $P(x) + \widetilde{P}(x) = -w x$ for a bundled
Rota–Baxter operator $P$ of weight $w$ and its conjugate $\widetilde{P}$. -/
theorem add_conj_apply (P : RotaBaxterOperator w A) (x : A) :
    P x + P.conj x = -(w • x) := by
  rw [conj_apply, add_sub_cancel]

/-- Symmetric form $-w x = P(x) + \widetilde{P}(x)$ of Atkinson's additive decomposition. -/
theorem neg_smul_eq_add_conj (P : RotaBaxterOperator w A) (x : A) :
    -(w • x) = P x + P.conj x :=
  (P.add_conj_apply x).symm

/-- For every $x \in A$, $-w x$ lies in the supremum of the $R$-submodules $\mathrm{im}(P)$ and
$\mathrm{im}(\widetilde{P})$. -/
theorem neg_smul_mem_range_sup (P : RotaBaxterOperator w A) (x : A) :
    -(w • x) ∈ LinearMap.range P.toLinearMap ⊔ LinearMap.range P.conj.toLinearMap := by
  rw [P.neg_smul_eq_add_conj x]
  exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

/-- For every $x \in A$, $-w x$ lies in the supremum of the underlying additive subgroups of the
non-unital subrings $\mathrm{im}(P)$ and $\mathrm{im}(\widetilde{P})$. -/
theorem neg_smul_mem_rangeSubring_sup (P : RotaBaxterOperator w A) (x : A) :
    -(w • x) ∈ P.rangeSubring.toAddSubgroup ⊔ P.conj.rangeSubring.toAddSubgroup := by
  rw [P.neg_smul_eq_add_conj x]
  exact AddSubgroup.add_mem_sup (P.apply_mem_rangeSubring x) (P.conj.apply_mem_rangeSubring x)

/-- Global Atkinson spanning: when $w \in R^\times$ is a unit, the $R$-submodules $\mathrm{im}(P)$
and $\mathrm{im}(\widetilde{P})$ span $A$. -/
theorem range_sup_range_conj_eq_top (P : RotaBaxterOperator w A) (hw : IsUnit w) :
    LinearMap.range P.toLinearMap ⊔ LinearMap.range P.conj.toLinearMap = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rcases hw with ⟨u, rfl⟩
  have hx : x = -((u : R) • -(((u⁻¹ : Rˣ) : R) • x)) := by
    rw [smul_neg, neg_neg, smul_smul, Units.mul_inv, one_smul]
  rw [hx]
  exact P.neg_smul_mem_range_sup (-(((u⁻¹ : Rˣ) : R) • x))

/-- Global Atkinson spanning at the additive-subgroup level: when $w \in R^\times$ is a unit, the
non-unital subrings $\mathrm{im}(P)$ and $\mathrm{im}(\widetilde{P})$ generate $A$ additively. -/
theorem rangeSubring_sup_conj_eq_top (P : RotaBaxterOperator w A) (hw : IsUnit w) :
    P.rangeSubring.toAddSubgroup ⊔ P.conj.rangeSubring.toAddSubgroup = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rcases hw with ⟨u, rfl⟩
  have hx : x = -((u : R) • -(((u⁻¹ : Rˣ) : R) • x)) := by
    rw [smul_neg, neg_neg, smul_smul, Units.mul_inv, one_smul]
  rw [hx]
  exact P.neg_smul_mem_rangeSubring_sup (-(((u⁻¹ : Rˣ) : R) • x))

/-- Global Atkinson additive decomposition into subrings: when $w \in R^\times$ is a unit, every
$x \in A$ decomposes as $x = u + v$ with $u \in \mathrm{im}(P)$ and $v \in
\mathrm{im}(\widetilde{P})$. -/
theorem exists_add_mem_rangeSubring_conj (P : RotaBaxterOperator w A) (hw : IsUnit w) (x : A) :
    ∃ u ∈ P.rangeSubring, ∃ v ∈ P.conj.rangeSubring, x = u + v := by
  rcases hw with ⟨u_w, rfl⟩
  refine ⟨P (-(((u_w⁻¹ : Rˣ) : R) • x)), P.apply_mem_rangeSubring _,
    P.conj (-(((u_w⁻¹ : Rˣ) : R) • x)), P.conj.apply_mem_rangeSubring _, ?_⟩
  rw [← P.neg_smul_eq_add_conj, smul_neg, neg_neg, smul_smul, Units.mul_inv, one_smul]

end RotaBaxterOperator

end AtkinsonDecomposition

section IdempotentSplitting

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

namespace RotaBaxter

/-- At weight $-1$, the conjugate operator $\widetilde{P}_{-1}$ evaluates to $x - P(x)$. -/
theorem conj_neg_one_apply (P : A →ₗ[R] A) (x : A) :
    conj (-1 : R) P x = x - P x := by
  rw [conj_apply, neg_one_smul, neg_neg]

/-- For an idempotent $R$-linear endomorphism $P : A \to_R A$, the image of the weight-$-1$
conjugate operator $\widetilde{P}_{-1} = \mathrm{id}_A - P$ equals $\ker(P)$. -/
theorem range_conj_neg_one_eq_ker {P : A →ₗ[R] A} (hP : ∀ x : A, P (P x) = P x) :
    LinearMap.range (conj (-1 : R) P) = LinearMap.ker P := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨?_, fun hy ↦ ⟨y, by rw [conj_neg_one_apply, hy, sub_zero]⟩⟩
  rintro ⟨x, rfl⟩
  rw [conj_neg_one_apply, map_sub, hP x, sub_self]

/-- For an idempotent $R$-linear endomorphism $P : A \to_R A$, the submodules $\mathrm{im}(P)$ and
$\ker(P)$ are complementary in $A$ ($A = \mathrm{im}(P) \oplus \ker(P)$). -/
theorem isCompl_range_ker_of_idempotent {P : A →ₗ[R] A} (hP : ∀ x : A, P (P x) = P x) :
    IsCompl (LinearMap.range P) (LinearMap.ker P) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    rintro y ⟨⟨x, rfl⟩, hy⟩
    change P (P x) = 0 at hy
    rw [Submodule.mem_bot, ← hP x, hy]
  · rw [eq_top_iff]
    intro y _
    have hsub : y - P y ∈ LinearMap.ker P := by
      change P (y - P y) = 0; rw [map_sub, hP y, sub_self]
    have hy : P y + (y - P y) = y := add_sub_cancel (P y) y
    rw [← hy]
    exact Submodule.add_mem_sup ⟨y, rfl⟩ hsub

end RotaBaxter

/-- Sharp characterization of idempotent weight-$-1$ Rota–Baxter operators: an idempotent $R$-linear
endomorphism $P : A \to_R A$ ($P \circ P = P$) is a Rota–Baxter operator of weight $-1$ if and only
if both $\mathrm{im}(P)$ and $\ker(P)$ are closed under multiplication in $A$. -/
theorem isRotaBaxterOperator_neg_one_iff_mulClosed_range_ker {P : A →ₗ[R] A}
    (hP : ∀ x : A, P (P x) = P x) :
    IsRotaBaxterOperator (-1 : R) P ↔
      (∀ x y : A, x ∈ LinearMap.range P → y ∈ LinearMap.range P → x * y ∈ LinearMap.range P) ∧
        (∀ x y : A, x ∈ LinearMap.ker P → y ∈ LinearMap.ker P → x * y ∈ LinearMap.ker P) := by
  constructor
  · intro hRB
    exact ⟨fun _ _ hx hy ↦ hRB.mul_mem_range hx hy,
      fun _ _ hx hy ↦ hRB.mul_mem_ker_of_isUnit isUnit_one.neg hx hy⟩
  · rintro ⟨hrange, hker⟩ x y
    obtain ⟨z, hz⟩ := hrange (P x) (P y) ⟨x, rfl⟩ ⟨y, rfl⟩
    have hPxy : P (P x * P y) = P x * P y := by rw [← hz, hP z]
    have hx_ker : x - P x ∈ LinearMap.ker P := by
      change P (x - P x) = 0; rw [map_sub, hP x, sub_self]
    have hy_ker : y - P y ∈ LinearMap.ker P := by
      change P (y - P y) = 0; rw [map_sub, hP y, sub_self]
    have hprod_ker : P ((x - P x) * (y - P y)) = 0 := hker (x - P x) (y - P y) hx_ker hy_ker
    have hexpand : (x - P x) * (y - P y) =
        P x * P y - (P x * y + x * P y + (-1 : R) • (x * y)) := by
      rw [neg_one_smul, sub_mul, mul_sub, mul_sub]; grind
    rw [hexpand, map_sub, hPxy, sub_eq_zero] at hprod_ker
    exact hprod_ker

/-- `IsIdempotentElem` form of `isRotaBaxterOperator_neg_one_iff_mulClosed_range_ker`: an
idempotent element $P \in \mathrm{End}_R(A)$ is a Rota–Baxter operator of weight $-1$ if and only
if both $\mathrm{im}(P)$ and $\ker(P)$ are closed under multiplication. -/
theorem isRotaBaxterOperator_neg_one_iff_of_isIdempotentElem {P : A →ₗ[R] A}
    (hP : IsIdempotentElem P) :
    IsRotaBaxterOperator (-1 : R) P ↔
      (∀ x y : A, x ∈ LinearMap.range P → y ∈ LinearMap.range P → x * y ∈ LinearMap.range P) ∧
        (∀ x y : A, x ∈ LinearMap.ker P → y ∈ LinearMap.ker P → x * y ∈ LinearMap.ker P) :=
  isRotaBaxterOperator_neg_one_iff_mulClosed_range_ker fun x ↦ LinearMap.congr_fun hP x

/-- For an idempotent bundled Rota–Baxter operator $P$ of weight $-1$, the image subring of the
conjugate operator $\widetilde{P}_{-1}$ coincides with the kernel subring $\ker(P)$. -/
theorem RotaBaxterOperator.conj_rangeSubring_eq_kerSubring [IsScalarTower R A A]
    [SMulCommClass R A A] (P : RotaBaxterOperator (-1 : R) A) (hP : ∀ x : A, P (P x) = P x) :
    P.conj.rangeSubring = P.kerSubring isUnit_one.neg := by
  ext y
  have hrange := SetLike.ext_iff.mp (RotaBaxter.range_conj_neg_one_eq_ker (P := P.toLinearMap) hP) y
  simpa only [RotaBaxterOperator.mem_rangeSubring_iff, RotaBaxterOperator.mem_kerSubring_iff,
    LinearMap.mem_range, LinearMap.mem_ker, RotaBaxterOperator.toLinearMap_apply,
    RotaBaxterOperator.conj_apply, RotaBaxter.conj_apply] using hrange

end IdempotentSplitting

section ModifiedYangBaxter

section ModifiedYangBaxterPredicate

variable {R A : Type*} [CommSemiring R] [NonUnitalRing A] [Module R A]

/-- An $R$-linear endomorphism $K : A \to_R A$ satisfies the modified associative Yang–Baxter
equation of weight $w \in R$ if $K(x) K(y) = K(K(x) y + x K(y)) - w^2 (x y)$ for all
$x, y \in A$. -/
def IsModifiedYangBaxter (w : R) (K : A →ₗ[R] A) : Prop :=
  ∀ x y : A, K x * K y = K (K x * y + x * K y) - (w * w) • (x * y)

lemma isModifiedYangBaxter_def (w : R) (K : A →ₗ[R] A) :
    IsModifiedYangBaxter w K =
      ∀ x y : A, K x * K y = K (K x * y + x * K y) - (w * w) • (x * y) := rfl

@[simp, grind =] lemma isModifiedYangBaxter_iff (w : R) (K : A →ₗ[R] A) :
    IsModifiedYangBaxter w K ↔
      ∀ x y : A, K x * K y = K (K x * y + x * K y) - (w * w) • (x * y) := Iff.rfl

lemma IsModifiedYangBaxter.map_mul_map {w : R} {K : A →ₗ[R] A}
    (hK : IsModifiedYangBaxter w K) (x y : A) :
    K x * K y = K (K x * y + x * K y) - (w * w) • (x * y) := hK x y

/-- At weight $0$, `IsModifiedYangBaxter` reduces to the associative Yang–Baxter identity
$K(x) K(y) = K(K(x) y + x K(y))$. -/
@[grind =] theorem isModifiedYangBaxter_zero_weight_iff (K : A →ₗ[R] A) :
    IsModifiedYangBaxter (0 : R) K ↔ ∀ x y : A, K x * K y = K (K x * y + x * K y) := by
  simp only [isModifiedYangBaxter_iff, zero_mul, zero_smul, sub_zero]

/-- If $K$ satisfies the modified associative Yang–Baxter equation of weight $w$, then so does
$-K$. -/
theorem IsModifiedYangBaxter.neg {w : R} {K : A →ₗ[R] A} (hK : IsModifiedYangBaxter w K) :
    IsModifiedYangBaxter w (-K) := by
  intro x y
  simp only [LinearMap.neg_apply, neg_mul, mul_neg, ← neg_add, map_neg, neg_neg]
  exact hK.map_mul_map x y

end ModifiedYangBaxterPredicate

namespace RotaBaxter

section ShiftSemiring

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]

/-- Semenov-Tian-Shansky's affine Yang–Baxter shift $K = 2 P + w\,\mathrm{id}_A$ of an $R$-linear
endomorphism $P : A \to_R A$ at weight $w \in R$. -/
def yangBaxterShift (w : R) (P : A →ₗ[R] A) : A →ₗ[R] A := (2 : R) • P + w • LinearMap.id

lemma yangBaxterShift_def (w : R) (P : A →ₗ[R] A) :
    yangBaxterShift w P = (2 : R) • P + w • LinearMap.id := rfl

@[simp, grind =] lemma yangBaxterShift_apply (w : R) (P : A →ₗ[R] A) (x : A) :
    yangBaxterShift w P x = (2 : R) • P x + w • x := rfl

end ShiftSemiring

section ShiftRing

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

/-- Applying `RotaBaxter.yangBaxterShift` to the conjugate operator $\widetilde{P}_w$ negates
`RotaBaxter.yangBaxterShift`. -/
theorem yangBaxterShift_conj (w : R) (P : A →ₗ[R] A) :
    yangBaxterShift w (conj w P) = -yangBaxterShift w P := by
  ext x; simp only [yangBaxterShift_apply, conj_apply, LinearMap.neg_apply, two_smul]; grind

/-- Inverse affine shift $P = 2^{-1}(K - w\,\mathrm{id}_A)$ recovering $P$ from $K$ when
$2 \in R^\times$ is a unit in $R$. -/
noncomputable def yangBaxterUnshift (w : R) (h2 : IsUnit (2 : R)) (K : A →ₗ[R] A) : A →ₗ[R] A :=
  ((h2.unit⁻¹ : Rˣ) : R) • (K - w • LinearMap.id)

lemma yangBaxterUnshift_def (w : R) (h2 : IsUnit (2 : R)) (K : A →ₗ[R] A) :
    yangBaxterUnshift w h2 K = ((h2.unit⁻¹ : Rˣ) : R) • (K - w • LinearMap.id) := rfl

@[simp, grind =]
lemma yangBaxterUnshift_apply (w : R) (h2 : IsUnit (2 : R)) (K : A →ₗ[R] A) (x : A) :
    yangBaxterUnshift w h2 K x = ((h2.unit⁻¹ : Rˣ) : R) • (K x - w • x) := rfl

@[simp, grind =]
theorem yangBaxterUnshift_yangBaxterShift (w : R) (h2 : IsUnit (2 : R)) (P : A →ₗ[R] A) :
    yangBaxterUnshift w h2 (yangBaxterShift w P) = P := by
  ext x
  have hinv : ((h2.unit⁻¹ : Rˣ) : R) * (2 : R) = 1 := h2.val_inv_mul
  simp only [yangBaxterUnshift_apply, yangBaxterShift_apply, add_sub_cancel_right, smul_smul,
    hinv, one_smul]

@[simp, grind =]
theorem yangBaxterShift_yangBaxterUnshift (w : R) (h2 : IsUnit (2 : R)) (K : A →ₗ[R] A) :
    yangBaxterShift w (yangBaxterUnshift w h2 K) = K := by
  ext x
  have hinv : (2 : R) * ((h2.unit⁻¹ : Rˣ) : R) = 1 := h2.mul_val_inv
  simp only [yangBaxterShift_apply, yangBaxterUnshift_apply, smul_smul, hinv, one_smul,
    sub_add_cancel]

/-- Universal algebraic defect identity relating the modified associative Yang–Baxter defect of
$K = 2 P + w\,\mathrm{id}_A$ to $4$ times the Rota–Baxter defect of $P$. -/
theorem yangBaxterShift_sub_eq_four_smul [IsScalarTower R A A] [SMulCommClass R A A]
    (w : R) (P : A →ₗ[R] A) (x y : A) :
    yangBaxterShift w P x * yangBaxterShift w P y -
      (yangBaxterShift w P (yangBaxterShift w P x * y + x * yangBaxterShift w P y) -
        (w * w) • (x * y)) =
      (4 : R) • (P x * P y - P (P x * y + x * P y + w • (x * y))) := by
  set u : A := P x * y + x * P y + w • (x * y)
  have hxy : yangBaxterShift w P x * y + x * yangBaxterShift w P y = (2 : R) • u := by
    simp only [yangBaxterShift_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, u,
      smul_add, two_smul]
    grind
  have h22 : (2 : R) * (2 : R) = (4 : R) := by grind
  rw [hxy, map_smul]
  simp only [yangBaxterShift_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul, h22, u]
  rw [two_mul w, mul_two w, two_mul (w * w)]
  simp only [add_smul]
  grind

end ShiftRing

end RotaBaxter

section YangBaxterEquivalence

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Every Rota–Baxter operator $P$ of weight $w$ yields a solution
$K = 2 P + w\,\mathrm{id}_A$ of the modified associative Yang–Baxter equation of weight $w$. -/
theorem IsRotaBaxterOperator.isModifiedYangBaxter_yangBaxterShift {w : R} {P : A →ₗ[R] A}
    (hP : IsRotaBaxterOperator w P) :
    IsModifiedYangBaxter w (RotaBaxter.yangBaxterShift w P) := by
  intro x y
  have h := RotaBaxter.yangBaxterShift_sub_eq_four_smul w P x y
  rw [hP.map_mul_map x y, sub_self, smul_zero, sub_eq_zero] at h
  exact h

/-- When $2 \in R^\times$ is a unit in $R$, $K = 2 P + w\,\mathrm{id}_A$ satisfies the modified
associative Yang–Baxter equation of weight $w$ if and only if $P$ is a Rota–Baxter operator of
weight $w$. -/
theorem isModifiedYangBaxter_yangBaxterShift_iff {w : R} (h2 : IsUnit (2 : R)) (P : A →ₗ[R] A) :
    IsModifiedYangBaxter w (RotaBaxter.yangBaxterShift w P) ↔ IsRotaBaxterOperator w P := by
  refine ⟨fun hK x y ↦ ?_, IsRotaBaxterOperator.isModifiedYangBaxter_yangBaxterShift⟩
  have h4 : IsUnit (4 : R) := by
    have h22 : (2 : R) * (2 : R) = (4 : R) := by grind
    exact h22 ▸ h2.mul h2
  have hdef := RotaBaxter.yangBaxterShift_sub_eq_four_smul w P x y
  rw [hK.map_mul_map x y, sub_self] at hdef
  rcases h4 with ⟨u4, hu4⟩
  rw [← hu4] at hdef
  apply sub_eq_zero.mp
  calc P x * P y - P (P x * y + x * P y + w • (x * y))
      = ((u4⁻¹ : Rˣ) : R) •
          ((u4 : R) • (P x * P y - P (P x * y + x * P y + w • (x * y)))) := by
          rw [smul_smul, Units.inv_mul, one_smul]
    _ = 0 := by rw [← hdef, smul_zero]

/-- When $2 \in R^\times$ is a unit in $R$ and $K$ satisfies `IsModifiedYangBaxter w K`, its
inverse shift $2^{-1}(K - w\,\mathrm{id}_A)$ is a Rota–Baxter operator of weight $w$. -/
theorem IsModifiedYangBaxter.isRotaBaxterOperator_yangBaxterUnshift {w : R} (h2 : IsUnit (2 : R))
    {K : A →ₗ[R] A} (hK : IsModifiedYangBaxter w K) :
    IsRotaBaxterOperator w (RotaBaxter.yangBaxterUnshift w h2 K) := by
  rw [← isModifiedYangBaxter_yangBaxterShift_iff h2,
    RotaBaxter.yangBaxterShift_yangBaxterUnshift]
  exact hK

/-- Explicit bijection $P \mapsto 2 P + w\,\mathrm{id}_A$ between Rota–Baxter operators of weight
$w$ and solutions of the modified associative Yang–Baxter equation of weight $w$ when
$2 \in R^\times$ is a unit. -/
noncomputable def RotaBaxter.yangBaxterEquiv (w : R) (h2 : IsUnit (2 : R)) :
    {P : A →ₗ[R] A // IsRotaBaxterOperator w P} ≃
      {K : A →ₗ[R] A // IsModifiedYangBaxter w K} where
  toFun P := ⟨RotaBaxter.yangBaxterShift w P.val, P.property.isModifiedYangBaxter_yangBaxterShift⟩
  invFun K := ⟨RotaBaxter.yangBaxterUnshift w h2 K.val,
      K.property.isRotaBaxterOperator_yangBaxterUnshift h2⟩
  left_inv P := Subtype.ext (RotaBaxter.yangBaxterUnshift_yangBaxterShift w h2 P.val)
  right_inv K := Subtype.ext (RotaBaxter.yangBaxterShift_yangBaxterUnshift w h2 K.val)

lemma RotaBaxter.yangBaxterEquiv_def (w : R) (h2 : IsUnit (2 : R)) :
    RotaBaxter.yangBaxterEquiv (A := A) w h2 =
      ⟨fun P ↦ ⟨RotaBaxter.yangBaxterShift w P.val,
          P.property.isModifiedYangBaxter_yangBaxterShift⟩,
       fun K ↦ ⟨RotaBaxter.yangBaxterUnshift w h2 K.val,
         K.property.isRotaBaxterOperator_yangBaxterUnshift h2⟩,
       fun P ↦ Subtype.ext (RotaBaxter.yangBaxterUnshift_yangBaxterShift w h2 P.val),
       fun K ↦ Subtype.ext (RotaBaxter.yangBaxterShift_yangBaxterUnshift w h2 K.val)⟩ := rfl

@[simp, grind =] lemma RotaBaxter.yangBaxterEquiv_coe_apply (w : R) (h2 : IsUnit (2 : R))
    (P : {P : A →ₗ[R] A // IsRotaBaxterOperator w P}) :
    (RotaBaxter.yangBaxterEquiv w h2 P).val = RotaBaxter.yangBaxterShift w P.val := rfl

@[simp, grind =] lemma RotaBaxter.yangBaxterEquiv_symm_coe_apply (w : R) (h2 : IsUnit (2 : R))
    (K : {K : A →ₗ[R] A // IsModifiedYangBaxter w K}) :
    ((RotaBaxter.yangBaxterEquiv w h2).symm K).val = RotaBaxter.yangBaxterUnshift w h2 K.val := rfl

end YangBaxterEquivalence

end ModifiedYangBaxter

section WeightedDerivationAndObstruction

section WeightedDerivationSemiring

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]

/-- An $R$-linear endomorphism $D : A \to_R A$ is a weighted derivation (or difference-Leibniz
operator) of weight $w \in R$ if $D(a b) = D(a) b + a D(b) + w \cdot (D(a) D(b))$ for all
$a, b \in A$. -/
def IsWeightedDerivation (w : R) (D : A →ₗ[R] A) : Prop :=
  ∀ a b : A, D (a * b) = D a * b + a * D b + w • (D a * D b)

lemma isWeightedDerivation_def (w : R) (D : A →ₗ[R] A) :
    IsWeightedDerivation w D =
      ∀ a b : A, D (a * b) = D a * b + a * D b + w • (D a * D b) := rfl

@[simp, grind =] lemma isWeightedDerivation_iff (w : R) (D : A →ₗ[R] A) :
    IsWeightedDerivation w D ↔
      ∀ a b : A, D (a * b) = D a * b + a * D b + w • (D a * D b) := Iff.rfl

lemma IsWeightedDerivation.map_mul {w : R} {D : A →ₗ[R] A}
    (hD : IsWeightedDerivation w D) (a b : A) :
    D (a * b) = D a * b + a * D b + w • (D a * D b) := hD a b

/-- At weight $0$, `IsWeightedDerivation` reduces to the classical Leibniz derivation rule
$D(a b) = D(a) b + a D(b)$. -/
@[grind =] theorem isWeightedDerivation_zero_iff (D : A →ₗ[R] A) :
    IsWeightedDerivation (0 : R) D ↔ ∀ a b : A, D (a * b) = D a * b + a * D b := by
  simp only [isWeightedDerivation_iff, zero_smul, add_zero]

/-- Weighted derivation duality: an $R$-linear equivalence $e : A \simeq_R A$ is a Rota–Baxter
operator of weight $w$ if and only if its inverse $e^{-1} : A \simeq_R A$ is a weighted derivation
of weight $w$. -/
theorem isRotaBaxterOperator_toLinearMap_iff_isWeightedDerivation_symm
    (w : R) (e : A ≃ₗ[R] A) :
    IsRotaBaxterOperator w e.toLinearMap ↔ IsWeightedDerivation w e.symm.toLinearMap := by
  rw [isRotaBaxterOperator_iff, isWeightedDerivation_iff]
  constructor
  · intro hRB a b
    have h := hRB (e.symm a) (e.symm b)
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
    calc e.symm (a * b)
        = e.symm (e (a * e.symm b + e.symm a * b + w • (e.symm a * e.symm b))) := by rw [← h]
      _ = a * e.symm b + e.symm a * b + w • (e.symm a * e.symm b) := e.symm_apply_apply _
      _ = e.symm a * b + a * e.symm b + w • (e.symm a * e.symm b) := by
          rw [add_comm (a * e.symm b) (e.symm a * b)]
  · intro hD x y
    have h := hD (e x) (e y)
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at h ⊢
    calc e x * e y
        = e (e.symm (e x * e y)) := (e.apply_symm_apply _).symm
      _ = e (x * e y + e x * y + w • (x * y)) := by rw [h]
      _ = e (e x * y + x * e y + w • (x * y)) := by rw [add_comm (x * e y) (e x * y)]

/-- Dual orientation of weighted derivation duality: an $R$-linear equivalence $e : A \simeq_R A$
is a weighted derivation of weight $w$ if and only if its inverse $e^{-1}$ is a Rota–Baxter
operator of weight $w$. -/
theorem isWeightedDerivation_toLinearMap_iff_isRotaBaxterOperator_symm
    (w : R) (e : A ≃ₗ[R] A) :
    IsWeightedDerivation w e.toLinearMap ↔ IsRotaBaxterOperator w e.symm.toLinearMap :=
  (isRotaBaxterOperator_toLinearMap_iff_isWeightedDerivation_symm w e.symm).symm

end WeightedDerivationSemiring

section MathlibDerivationBridge

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Every Mathlib $R$-derivation `D : Derivation R A A` on a commutative $R$-algebra $A$ satisfies
`IsWeightedDerivation (0 : R) D.toLinearMap`. -/
theorem Derivation.isWeightedDerivation_zero (D : Derivation R A A) :
    IsWeightedDerivation (0 : R) D.toLinearMap := by
  rw [isWeightedDerivation_zero_iff]
  intro a b
  change D (a * b) = D a * b + a * D b
  rw [D.leibniz a b, smul_eq_mul, smul_eq_mul, mul_comm b (D a), add_comm]

end MathlibDerivationBridge

section UnitalObstruction

variable {R A : Type*} [CommSemiring R] [Ring A] [Nontrivial A] [Module R A]

/-- On a nontrivial unital associative ring $A$, no Rota–Baxter operator $P : A \to_R A$ of weight
$0$ maps any element $x \in A$ to $1$. -/
theorem IsRotaBaxterOperator.apply_ne_one {P : A →ₗ[R] A}
    (hP : IsRotaBaxterOperator (0 : R) P) (x : A) : P x ≠ 1 := by
  intro hx
  have h : (1 : A) = 1 + 1 := by
    calc (1 : A)
        = P x * P x := by rw [hx, one_mul]
      _ = P (P x * x + x * P x) := (isRotaBaxterOperator_zero_weight_iff P).mp hP x x
      _ = P (x + x) := by rw [hx, one_mul, mul_one]
      _ = 1 + 1 := by rw [map_add, hx]
  have h10 : (1 : A) = 0 := by grind
  exact one_ne_zero h10

/-- Weight-$0$ unital obstruction: on a nontrivial unital associative ring $A$, $1$ never lies in
the image of a Rota–Baxter operator of weight $0$. -/
theorem IsRotaBaxterOperator.one_notMem_range {P : A →ₗ[R] A}
    (hP : IsRotaBaxterOperator (0 : R) P) : (1 : A) ∉ LinearMap.range P :=
  fun ⟨x, hx⟩ ↦ hP.apply_ne_one x hx

/-- On a nontrivial unital associative ring $A$, no Rota–Baxter operator of weight $0$ is
surjective. -/
theorem IsRotaBaxterOperator.not_surjective {P : A →ₗ[R] A}
    (hP : IsRotaBaxterOperator (0 : R) P) : ¬ Function.Surjective P :=
  fun hsurj ↦ let ⟨x, hx⟩ := hsurj 1; hP.apply_ne_one x hx

namespace RotaBaxterOperator

/-- A bundled weight-$0$ Rota–Baxter operator on a nontrivial unital ring $A$ never evaluates to
$1$. -/
theorem apply_ne_one (P : RotaBaxterOperator (0 : R) A) (x : A) : P x ≠ 1 :=
  P.isRotaBaxterOperator.apply_ne_one x

/-- The multiplicative identity $1$ of a nontrivial unital ring $A$ never belongs to the image
subring of a bundled weight-$0$ Rota–Baxter operator. -/
theorem one_notMem_rangeSubring (P : RotaBaxterOperator (0 : R) A) :
    (1 : A) ∉ P.rangeSubring :=
  fun ⟨x, hx⟩ ↦ P.apply_ne_one x hx

/-- No bundled weight-$0$ Rota–Baxter operator on a nontrivial unital ring $A$ is surjective. -/
theorem not_surjective (P : RotaBaxterOperator (0 : R) A) : ¬ Function.Surjective P :=
  P.isRotaBaxterOperator.not_surjective

end RotaBaxterOperator

end UnitalObstruction

section AddIdemSharpness

/-- Sharpness of additive cancellation in the weight-$0$ unital obstruction: on any unital
semiring $A$ whose addition is idempotent ($x + x = x$), the identity endomorphism $\mathrm{id}_A$
is a surjective Rota–Baxter operator of weight $0$ hitting $1$. -/
theorem isRotaBaxterOperator_zero_id_of_add_idem {R A : Type*} [CommSemiring R] [Semiring A]
    [Module R A] (h_idem : ∀ x : A, x + x = x) :
    IsRotaBaxterOperator (0 : R) (LinearMap.id : A →ₗ[R] A) := by
  rw [isRotaBaxterOperator_zero_weight_iff]
  intro x y
  simp only [LinearMap.id_apply, h_idem]

namespace RotaBaxter

/-- Concrete nontrivial additively idempotent semiring realization: on `MinTropical (WithTop ℕ)`,
the identity linear map is a Rota–Baxter operator of weight $0$. -/
theorem isRotaBaxterOperator_zero_id_minTropical :
    IsRotaBaxterOperator (0 : MinTropical (WithTop ℕ))
      (LinearMap.id : MinTropical (WithTop ℕ) →ₗ[MinTropical (WithTop ℕ)]
        MinTropical (WithTop ℕ)) :=
  isRotaBaxterOperator_zero_id_of_add_idem MinTropical.add_self

/-- On the nontrivial additively idempotent commutative semiring `MinTropical (WithTop ℕ)`, there
exists a surjective bundled weight-$0$ Rota–Baxter operator whose image contains $1 \neq 0$,
witnessing the necessity of additive cancellation in `IsRotaBaxterOperator.one_notMem_range`. -/
theorem surjective_zero_rotaBaxter_minTropical :
    ∃ P : RotaBaxterOperator (0 : MinTropical (WithTop ℕ)) (MinTropical (WithTop ℕ)),
      Function.Surjective P ∧ (1 : MinTropical (WithTop ℕ)) ∈ P.rangeSubsemiring :=
  ⟨RotaBaxterOperator.ofIsRotaBaxterOperator LinearMap.id isRotaBaxterOperator_zero_id_minTropical,
   Function.surjective_id, ⟨1, rfl⟩⟩

end RotaBaxter

end AddIdemSharpness

end WeightedDerivationAndObstruction

section UpperTriangularMatrixAndCounterexamples

namespace RotaBaxter

section UpperTriangular

variable (R : Type*) [CommRing R]

/-- The $R$-linear upper-triangular projection $\Pi_+ : M_2(R) \to_R M_2(R)$ sending
$\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ to $\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}$. -/
def upperTriProj : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R where
  toFun M := Matrix.of fun i j ↦ if i ≤ j then M i j else 0
  map_add' M N := by
    ext i j; simp only [Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp only [add_zero]
  map_smul' c M := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply]
    split_ifs <;> simp only [smul_zero]

lemma upperTriProj_def :
    upperTriProj R =
      { toFun := fun M ↦ Matrix.of fun i j ↦ if i ≤ j then M i j else 0
        map_add' := fun _ _ ↦ by
          ext; simp only [Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp only [add_zero]
        map_smul' := fun _ _ ↦ by
          ext; simp only [Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply]
          split_ifs <;> simp only [smul_zero] } := rfl

@[simp, grind =] lemma upperTriProj_apply (M : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    upperTriProj R M i j = if i ≤ j then M i j else 0 := rfl

/-- The upper-triangular projection $\Pi_+$ on $M_2(R)$ is idempotent ($\Pi_+ \circ \Pi_+ =
\Pi_+$). -/
@[simp, grind =] theorem upperTriProj_idem (M : Matrix (Fin 2) (Fin 2) R) :
    upperTriProj R (upperTriProj R M) = upperTriProj R M := by
  ext i j; simp only [upperTriProj_apply]; split_ifs <;> rfl

/-- `IsIdempotentElem` form of `RotaBaxter.upperTriProj_idem` in $\mathrm{End}_R(M_2(R))$. -/
theorem isIdempotentElem_upperTriProj : IsIdempotentElem (upperTriProj R) :=
  LinearMap.ext (upperTriProj_idem R)

/-- A $2 \times 2$ matrix $M \in M_2(R)$ lies in $\mathrm{im}(\Pi_+)$ if and only if its $(1, 0)$
entry vanishes. -/
theorem mem_range_upperTriProj_iff (M : Matrix (Fin 2) (Fin 2) R) :
    M ∈ LinearMap.range (upperTriProj R) ↔ M 1 0 = 0 := by
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨N, rfl⟩
    have h10 : ¬ ((1 : Fin 2) ≤ (0 : Fin 2)) := by decide
    simp only [upperTriProj_apply, h10, ↓reduceIte]
  · intro hM
    refine ⟨M, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [upperTriProj_apply, hM]

/-- A $2 \times 2$ matrix $M \in M_2(R)$ lies in $\ker(\Pi_+)$ if and only if its $(0, 0)$,
$(0, 1)$, and $(1, 1)$ entries all vanish. -/
theorem mem_ker_upperTriProj_iff (M : Matrix (Fin 2) (Fin 2) R) :
    M ∈ LinearMap.ker (upperTriProj R) ↔ M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 1 = 0 := by
  simp only [LinearMap.mem_ker]
  constructor
  · intro hM
    have h00 := congr_fun (congr_fun hM 0) 0
    have h01 := congr_fun (congr_fun hM 0) 1
    have h11 := congr_fun (congr_fun hM 1) 1
    simp only [upperTriProj_apply, Matrix.zero_apply, le_refl, Fin.zero_le, ↓reduceIte]
      at h00 h01 h11
    exact ⟨h00, h01, h11⟩
  · rintro ⟨h00, h01, h11⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [upperTriProj_apply, h00, h01, h11]

/-- The image $\mathrm{im}(\Pi_+)$ of upper-triangular $2 \times 2$ matrices is closed under matrix
multiplication. -/
theorem mul_mem_range_upperTriProj {X Y : Matrix (Fin 2) (Fin 2) R}
    (hX : X ∈ LinearMap.range (upperTriProj R)) (hY : Y ∈ LinearMap.range (upperTriProj R)) :
    X * Y ∈ LinearMap.range (upperTriProj R) := by
  rw [mem_range_upperTriProj_iff] at hX hY ⊢
  rw [Matrix.mul_apply, Fin.sum_univ_two, hX, hY, zero_mul, mul_zero, add_zero]

/-- The kernel $\ker(\Pi_+)$ of strictly lower-triangular $2 \times 2$ matrices is closed under
matrix multiplication (with product zero). -/
theorem mul_mem_ker_upperTriProj {X Y : Matrix (Fin 2) (Fin 2) R}
    (hX : X ∈ LinearMap.ker (upperTriProj R)) (hY : Y ∈ LinearMap.ker (upperTriProj R)) :
    X * Y ∈ LinearMap.ker (upperTriProj R) := by
  rw [mem_ker_upperTriProj_iff] at hX hY ⊢
  rcases hX with ⟨_, hX01, hX11⟩
  rcases hY with ⟨hY00, hY01, _⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hX01, hX11, hY00, hY01,
      mul_zero, zero_mul, add_zero]

/-- Over any commutative ring $R$, the upper-triangular projection $\Pi_+$ on $M_2(R)$ is a
Rota–Baxter operator of weight $-1$. -/
theorem isRotaBaxterOperator_upperTriProj :
    IsRotaBaxterOperator (-1 : R) (upperTriProj R) :=
  (isRotaBaxterOperator_neg_one_iff_mulClosed_range_ker (upperTriProj_idem R)).mpr
    ⟨fun _ _ hX hY ↦ mul_mem_range_upperTriProj R hX hY,
     fun _ _ hX hY ↦ mul_mem_ker_upperTriProj R hX hY⟩

/-- Bundled weight-$-1$ Rota–Baxter operator $\Pi_+$ on $M_2(R)$. -/
def upperTriOperator : RotaBaxterOperator (-1 : R) (Matrix (Fin 2) (Fin 2) R) :=
  RotaBaxterOperator.ofIsRotaBaxterOperator (upperTriProj R) (isRotaBaxterOperator_upperTriProj R)

lemma upperTriOperator_def :
    upperTriOperator R =
      RotaBaxterOperator.ofIsRotaBaxterOperator
        (upperTriProj R) (isRotaBaxterOperator_upperTriProj R) := rfl

@[simp, grind =] lemma upperTriOperator_apply (M : Matrix (Fin 2) (Fin 2) R) :
    upperTriOperator R M = upperTriProj R M := rfl

@[simp, grind =] lemma toLinearMap_upperTriOperator :
    (upperTriOperator R).toLinearMap = upperTriProj R := rfl

/-- The affine shift $K = 2 \Pi_+ - \mathrm{id}_{M_2(R)}$ satisfies the modified associative
Yang–Baxter equation of weight $-1$ on $M_2(R)$. -/
theorem isModifiedYangBaxter_yangBaxterShift_upperTriProj :
    IsModifiedYangBaxter (-1 : R) (yangBaxterShift (-1 : R) (upperTriProj R)) :=
  (isRotaBaxterOperator_upperTriProj R).isModifiedYangBaxter_yangBaxterShift

/-- Over a nontrivial commutative ring $R$, $\Pi_+(E_{12} E_{21}) \neq \Pi_+(E_{12}) \Pi_+(E_{21})$
for the elementary matrices $E_{12} = e_{0,1}$ and $E_{21} = e_{1,0}$ in $M_2(R)$. -/
theorem upperTriProj_single_mul_ne [Nontrivial R] :
    upperTriProj R (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R) *
        Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : R)) ≠
      upperTriProj R (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R)) *
        upperTriProj R (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : R)) := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  have h10_not_le : ¬ ((1 : Fin 2) ≤ (0 : Fin 2)) := by decide
  simp only [upperTriProj_apply, le_refl, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.zero_le, h10_not_le, Matrix.single_apply_same, mul_one, mul_zero, add_zero] at h00
  have h10 : (1 : R) = 0 := by grind
  exact one_ne_zero h10

/-- Over a nontrivial commutative ring $R$, the weight-$-1$ Rota–Baxter operator $\Pi_+$ on
$M_2(R)$ is not a multiplicative homomorphism. -/
theorem not_map_mul_upperTriProj [Nontrivial R] :
    ¬ ∀ X Y : Matrix (Fin 2) (Fin 2) R,
      upperTriProj R (X * Y) = upperTriProj R X * upperTriProj R Y :=
  fun h ↦ upperTriProj_single_mul_ne R
    (h (Matrix.single 0 1 (1 : R)) (Matrix.single 1 0 (1 : R)))

/-- Over a nontrivial commutative ring $R$, `RotaBaxter.upperTriOperator` is nonzero. -/
theorem upperTriOperator_ne_zero [Nontrivial R] :
    upperTriOperator R ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun (DFunLike.congr_fun h (1 : Matrix (Fin 2) (Fin 2) R)) 0) 0
  simp only [upperTriOperator_apply, upperTriProj_apply, le_refl, ↓reduceIte, Matrix.one_apply_eq,
    RotaBaxterOperator.zero_apply, Matrix.zero_apply] at h00
  exact one_ne_zero h00

/-- Over a nontrivial commutative ring $R$, the modified associative Yang–Baxter operator
$2 \Pi_+ - \mathrm{id}_{M_2(R)}$ on $M_2(R)$ is nonzero. -/
theorem yangBaxterShift_upperTriProj_ne_zero [Nontrivial R] :
    yangBaxterShift (-1 : R) (upperTriProj R) ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun (LinearMap.congr_fun h (1 : Matrix (Fin 2) (Fin 2) R)) 0) 0
  simp only [yangBaxterShift_apply, Matrix.add_apply, Matrix.smul_apply, upperTriProj_apply,
    le_refl, ↓reduceIte, Matrix.one_apply_eq, LinearMap.zero_apply, Matrix.zero_apply,
    smul_eq_mul, mul_one] at h00
  have h10 : (1 : R) = 0 := by grind
  exact one_ne_zero h10

end UpperTriangular

section WitnessesAndCounterexamples

/-- By weighted derivation duality applied to the involutive equivalence $-\mathrm{id}_A$, the
negated identity map $-\mathrm{id}_A : A \to_R A$ is a weighted derivation of weight $1$ on any
non-unital associative $R$-algebra $A$ with $R$-bilinear multiplication. -/
theorem isWeightedDerivation_one_neg_id (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] :
    IsWeightedDerivation (1 : R) (-LinearMap.id : A →ₗ[R] A) := by
  let negIdEquiv : A ≃ₗ[R] A :=
    { toLinearMap := -LinearMap.id, invFun := fun x ↦ -x
      left_inv := neg_neg, right_inv := neg_neg }
  have hRB : IsRotaBaxterOperator (1 : R) negIdEquiv.symm.toLinearMap := by
    have heq : negIdEquiv.symm.toLinearMap = (-1 : R) • (LinearMap.id : A →ₗ[R] A) := by
      ext x; change -x = (-1 : R) • x; rw [neg_one_smul]
    exact heq ▸ isRotaBaxterOperator_neg_smul_id (1 : R)
  exact (isWeightedDerivation_toLinearMap_iff_isRotaBaxterOperator_symm (1 : R) negIdEquiv).mpr hRB

/-- Over any commutative semiring $R$, formal polynomial differentiation
`Polynomial.derivative : Polynomial R →ₗ[R] Polynomial R` is a weight-$0$ weighted derivation. -/
theorem isWeightedDerivation_zero_polynomial_derivative (R : Type*) [CommSemiring R] :
    IsWeightedDerivation (0 : R) (Polynomial.derivative : Polynomial R →ₗ[R] Polynomial R) := by
  rw [isWeightedDerivation_zero_iff]
  intro p q
  rw [Polynomial.derivative_mul, add_comm]

/-- The identity linear map $\mathrm{id}_{\mathbb{Z}}$ does not satisfy the modified associative
Yang–Baxter equation of weight $0$ on $\mathbb{Z}$. -/
theorem not_isModifiedYangBaxter_zero_id_int :
    ¬ IsModifiedYangBaxter (0 : ℤ) (LinearMap.id : ℤ →ₗ[ℤ] ℤ) := by
  rw [isModifiedYangBaxter_zero_weight_iff]
  intro h; have h1 : (1 : ℤ) = 2 := h 1 1; omega

/-- The identity linear map $\mathrm{id}_{\mathbb{Z}}$ is not a weighted derivation of weight $0$
on $\mathbb{Z}$. -/
theorem not_isWeightedDerivation_zero_id_int :
    ¬ IsWeightedDerivation (0 : ℤ) (LinearMap.id : ℤ →ₗ[ℤ] ℤ) := by
  rw [isWeightedDerivation_zero_iff]
  intro h; have h1 : (1 : ℤ) = 2 := h 1 1; omega

/-- The identity map $\mathrm{id}_{\mathbb{Z}}$ is not a Rota–Baxter morphism from
$(\mathbb{Z}, \mathrm{id}_{\mathbb{Z}})$ to $(\mathbb{Z}, 0)$. -/
theorem not_isRotaBaxterHom_id_zero_int :
    ¬ IsRotaBaxterHom (LinearMap.id : ℤ →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] ℤ) LinearMap.id := by
  rw [isRotaBaxterHom_iff]
  rintro ⟨_, hop⟩; have h1 : (1 : ℤ) = 0 := hop 1; omega

end WitnessesAndCounterexamples

end RotaBaxter

end UpperTriangularMatrixAndCounterexamples
