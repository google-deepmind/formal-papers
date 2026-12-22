module

public import PaperLib.NumberTheory.MultipleZeta.HarmonicRegularization

/-!
# Harmonic Regularization Homomorphism, List Evaluation, and Euler's Depth-Two Formula

This module constructs the Ihara--Kaneko--Zagier harmonic regularization polynomial homomorphism
$\zeta^*(\cdot; T) : \mathfrak{H}^1 \to \mathcal{Z}[T]$, its constant-term specialization
$\zeta^* : \mathfrak{H}^1 \to \mathcal{Z}$, the list-indexed evaluation
$\zeta^*(k_1, \dots, k_r)$, and Euler's depth-two linear reduction formula:

1. **Canonical stuffle-polynomial coefficients** (`MultipleZeta.hoffmanStuffleCoeffs`):
   the unique $\mathbb{Q}$-linear decomposition $f = \sum_j w_j * y^{*j}$ ($w_j \in \mathfrak{H}^0$)
   for $f \in \mathfrak{H}^1$.
2. **Harmonic regularization maps**:
   - `MultipleZeta.harmonicRegPoly`: $\zeta^*(\cdot; T) : \mathfrak{H} \to \mathcal{Z}[T]$,
     agreeing with $\zeta(f)$ on $\mathfrak{H}^0$, sending $y \mapsto T$, and multiplicative for
     `hoffmanStuffle` on $\mathfrak{H}^1$ (`MultipleZeta.harmonicRegPoly_stuffle`).
   - `MultipleZeta.harmonicReg`: constant-term evaluation $\zeta^*(f) = \zeta^*(f; 0)$, satisfying
     `MultipleZeta.harmonicReg_stuffle` and uniqueness (`MultipleZeta.harmonicReg_unique`).
   - `MultipleZeta.harmonicRegList`: list-indexed evaluation $\zeta^*(k_1, \dots, k_r)$, agreeing
     with `mzv` on admissible indices (`MultipleZeta.coe_harmonicRegList_of_admissible`) and with
     `harmonicReg` via `hoffmanEval` (`MultipleZeta.hoffmanEval_harmonicRegList`).
3. **Euler's depth-two linear reduction formula**
   (`MultipleZeta.two_mul_mzv_one_sub_one_add_mzv`,
   `MultipleZeta.two_mul_harmonicRegList_one_sub_one_add`):
   for $n \ge 3$,
   $2\,\zeta(1, n - 1) + \zeta(n) = n\,\zeta(n) - \sum_{j=2}^{n-2} \zeta(j)\,\zeta(n - j)$.

## Main declarations

- `MultipleZeta.hoffmanStuffleCoeffs`
- `MultipleZeta.harmonicRegPoly`, `MultipleZeta.harmonicRegPoly_def`,
  `MultipleZeta.harmonicRegPoly_of_mem_hoffmanZero`, `MultipleZeta.harmonicRegPoly_one`,
  `MultipleZeta.harmonicRegPoly_hoffmanY`, `MultipleZeta.harmonicRegPoly_stuffle`
- `MultipleZeta.harmonicReg`, `MultipleZeta.harmonicReg_def`,
  `MultipleZeta.harmonicReg_of_mem_hoffmanZero`, `MultipleZeta.harmonicReg_one`,
  `MultipleZeta.harmonicReg_hoffmanY`, `MultipleZeta.harmonicReg_stuffle`,
  `MultipleZeta.harmonicReg_unique`
- `MultipleZeta.harmonicRegList`, `MultipleZeta.harmonicRegList_def`,
  `MultipleZeta.harmonicRegList_nil`, `MultipleZeta.harmonicRegList_singleton_one`,
  `MultipleZeta.coe_harmonicRegList_of_admissible`, `MultipleZeta.hoffmanEval_harmonicRegList`
- `MultipleZeta.two_mul_mzv_one_sub_one_add_mzv`,
  `MultipleZeta.two_mul_harmonicRegList_one_sub_one_add`
-/

@[expose] public section

namespace MultipleZeta

open Filter Finset
open scoped Topology

section Regularization

private lemma finsupp_sum_add {α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (u v : α →₀ M) (h : α → M → N)
    (hzero : ∀ a, h a 0 = 0) (hadd : ∀ a m₁ m₂, h a (m₁ + m₂) = h a m₁ + h a m₂) :
    (u + v).sum h = u.sum h + v.sum h := by
  classical
  exact Finsupp.sum_add_index (fun a _ ↦ hzero a) (fun a _ ↦ hadd a)

private lemma finsupp_sum_smul {α R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] (c : R) (u : α →₀ M) (h : α → M → N)
    (hzero : ∀ a, h a 0 = 0) :
    (c • u).sum h = u.sum fun a m ↦ h a (c • m) :=
  Finsupp.sum_smul_index' (fun a ↦ hzero a)

private lemma finsupp_sum_single {α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (a : α) (m : M) (h : α → M → N) (hzero : h a 0 = 0) :
    (Finsupp.single a m).sum h = h a m :=
  Finsupp.sum_single_index hzero

private lemma sum_finset_sum_finsupp_single {α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {ι : Type*} (s : Finset ι) (f : ι → α) (g : ι → M) (h : α → M → N)
    (hzero : ∀ a, h a 0 = 0) (hadd : ∀ a m₁ m₂, h a (m₁ + m₂) = h a m₁ + h a m₂) :
    (∑ i ∈ s, Finsupp.single (f i) (g i)).sum h = ∑ i ∈ s, h (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx,
      finsupp_sum_add _ _ h hzero hadd, finsupp_sum_single _ _ h (hzero _), ih]

private lemma sum_finset_finsupp_sum {α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {ι : Type*} (s : Finset ι) (F : ι → α →₀ M) (h : α → M → N)
    (hzero : ∀ a, h a 0 = 0) (hadd : ∀ a m₁ m₂, h a (m₁ + m₂) = h a m₁ + h a m₂) :
    (∑ i ∈ s, F i).sum h = ∑ i ∈ s, (F i).sum h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, finsupp_sum_add _ _ h hzero hadd, ih]

private lemma finsupp_sum_finsupp_sum {α β M N : Type*} [Zero β] [AddCommMonoid M]
    [AddCommMonoid N] (u : α →₀ β) (F : α → β → ℕ →₀ M) (h : ℕ → M → N)
    (hzero : ∀ a, h a 0 = 0) (hadd : ∀ a m₁ m₂, h a (m₁ + m₂) = h a m₁ + h a m₂) :
    (u.sum F).sum h = u.sum fun i bi ↦ (F i bi).sum h := by
  rw [Finsupp.sum, Finsupp.sum]
  exact sum_finset_finsupp_sum u.support (fun i ↦ F i (u i)) h hzero hadd

/-- Canonical stuffle-polynomial coefficients of $f \in \mathfrak{H}^1$ in $\mathfrak{H}^0[y]$;
returns $0$ outside $\mathfrak{H}^1$. -/
noncomputable def hoffmanStuffleCoeffs (f : HoffmanAlgebra) : ℕ →₀ HoffmanAlgebra := by
  classical
  exact if hf : f ∈ HoffmanOne then
    Classical.choose (exists_unique_hoffmanOne_stuffle_decomp hf).exists
  else 0

lemma hoffmanStuffleCoeffs_spec {f : HoffmanAlgebra} (hf : f ∈ HoffmanOne) :
    (∀ j, hoffmanStuffleCoeffs f j ∈ HoffmanZero) ∧
      f = (hoffmanStuffleCoeffs f).sum fun j wj ↦ hoffmanStuffle wj (hoffmanStufflePowY j) := by
  classical
  rw [hoffmanStuffleCoeffs, dite_eq_left hf]
  exact Classical.choose_spec (exists_unique_hoffmanOne_stuffle_decomp hf).exists

private lemma hoffmanStuffleCoeffs_eq {f : HoffmanAlgebra} (hf : f ∈ HoffmanOne)
    {w : ℕ →₀ HoffmanAlgebra} (hw0 : ∀ j, w j ∈ HoffmanZero)
    (hwEq : f = w.sum fun j wj ↦ hoffmanStuffle wj (hoffmanStufflePowY j)) :
    hoffmanStuffleCoeffs f = w := by
  have hspec := hoffmanStuffleCoeffs_spec hf
  exact (exists_unique_hoffmanOne_stuffle_decomp hf).unique ⟨hspec.1, hspec.2⟩ ⟨hw0, hwEq⟩

private lemma hoffmanStuffleCoeffs_add {f g : HoffmanAlgebra} (hf : f ∈ HoffmanOne)
    (hg : g ∈ HoffmanOne) :
    hoffmanStuffleCoeffs (f + g) = hoffmanStuffleCoeffs f + hoffmanStuffleCoeffs g := by
  have hsf := hoffmanStuffleCoeffs_spec hf
  have hsg := hoffmanStuffleCoeffs_spec hg
  refine hoffmanStuffleCoeffs_eq (HoffmanOne.add_mem hf hg)
    (fun j ↦ HoffmanZero.add_mem (hsf.1 j) (hsg.1 j)) ?_
  rw [finsupp_sum_add _ _ (fun j wj ↦ hoffmanStuffle wj (hoffmanStufflePowY j))
    (fun _ ↦ LinearMap.map_zero₂ _ _) (fun _ _ _ ↦ LinearMap.map_add₂ _ _ _ _),
    ← hsf.2, ← hsg.2]

private lemma hoffmanStuffleCoeffs_smul (c : ℚ) {f : HoffmanAlgebra} (hf : f ∈ HoffmanOne) :
    hoffmanStuffleCoeffs (c • f) = c • hoffmanStuffleCoeffs f := by
  have hsf := hoffmanStuffleCoeffs_spec hf
  refine hoffmanStuffleCoeffs_eq (HoffmanOne.smul_mem c hf)
    (fun j ↦ HoffmanZero.smul_mem c (hsf.1 j)) ?_
  rw [finsupp_sum_smul c _ (fun j wj ↦ hoffmanStuffle wj (hoffmanStufflePowY j))
    (fun _ ↦ LinearMap.map_zero₂ _ _)]
  conv_lhs => rw [hsf.2, Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (LinearMap.map_smul₂ _ _ _ _).symm

private lemma hoffmanStuffleCoeffs_of_mem_hoffmanZero {f : HoffmanAlgebra}
    (hf : f ∈ HoffmanZero) :
    hoffmanStuffleCoeffs f = Finsupp.single 0 f := by
  refine hoffmanStuffleCoeffs_eq (hoffmanZero_le_hoffmanOne hf) (fun j ↦ ?_) ?_
  · rw [Finsupp.single_apply]; split_ifs <;> [exact hf; exact HoffmanZero.zero_mem]
  · rw [finsupp_sum_single 0 f (fun j wj ↦ hoffmanStuffle wj (hoffmanStufflePowY j))
      (LinearMap.map_zero₂ _ _), hoffmanStufflePowY_zero,
      hoffmanStuffle_one_right (hoffmanZero_le_hoffmanOne hf)]

private lemma hoffmanStuffleCoeffs_hoffmanY :
    hoffmanStuffleCoeffs hoffmanY = Finsupp.single 1 1 := by
  refine hoffmanStuffleCoeffs_eq hoffmanY_mem_hoffmanOne (fun j ↦ ?_) ?_
  · rw [Finsupp.single_apply]; split_ifs <;> [exact one_mem_hoffmanZero; exact HoffmanZero.zero_mem]
  · rw [finsupp_sum_single 1 1 (fun j wj ↦ hoffmanStuffle wj (hoffmanStufflePowY j))
      (LinearMap.map_zero₂ _ _), hoffmanStufflePowY_one,
      hoffmanStuffle_one_left hoffmanY_mem_hoffmanOne]

/-- $\mathbb{Q}$-linear projection from $\mathfrak{H}$ onto $\mathfrak{H}^1$ killing words
not starting with $y$ (other than $1$). -/
noncomputable def hoffmanOneProj : HoffmanAlgebra →ₗ[ℚ] HoffmanOne :=
  hoffmanLinearLift fun w : HoffmanWord ↦
    if hw : IsHoffmanOneWord w then ⟨MonoidAlgebra.single w 1, single_mem_hoffmanOne hw 1⟩ else 0

private lemma hoffmanOneProj_eq_self {f : HoffmanAlgebra} (hf : f ∈ HoffmanOne) :
    (hoffmanOneProj f : HoffmanAlgebra) = f := by
  conv_lhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum, Submodule.coe_sum]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw1 := mem_hoffmanOne_iff.mp hf w (Finsupp.mem_support_iff.mp hw)
  have hsmul : MonoidAlgebra.single w (f.coeff w) = f.coeff w • MonoidAlgebra.single w (1 : ℚ) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, hoffmanOneProj, hoffmanLinearLift_single, dite_eq_left hw1,
    SetLike.val_smul, SetLike.val_smul, one_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- The Ihara--Kaneko--Zagier harmonic regularization polynomial map
$\zeta^*(\cdot; T) : \mathfrak{H} \to \mathcal{Z}[T]$, coinciding on $\mathfrak{H}^1$ with
$\sum_j \zeta(w_j) T^j$ for the unique decomposition $f = \sum_j w_j * y^{*j}$ ($w_j \in
\mathfrak{H}^0$), and vanishing on words outside $\mathfrak{H}^1$. -/
noncomputable def harmonicRegPoly : HoffmanAlgebra →ₗ[ℚ] Polynomial mzvSubalgebra where
  toFun f :=
    (hoffmanStuffleCoeffs (hoffmanOneProj f).val).sum fun j wj ↦
      Polynomial.C (mzvEvalSubalg wj) * Polynomial.X ^ j
  map_add' f g := by
    rw [map_add, Submodule.coe_add,
      hoffmanStuffleCoeffs_add (hoffmanOneProj f).property (hoffmanOneProj g).property]
    exact finsupp_sum_add _ _ (fun j wj ↦ Polynomial.C (mzvEvalSubalg wj) * Polynomial.X ^ j)
      (fun _ ↦ by simp) (fun j a b ↦ by simp [map_add, add_mul])
  map_smul' c f := by
    rw [map_smul, SetLike.val_smul, hoffmanStuffleCoeffs_smul c (hoffmanOneProj f).property,
      finsupp_sum_smul c _ (fun j wj ↦ Polynomial.C (mzvEvalSubalg wj) * Polynomial.X ^ j)
        (fun _ ↦ by simp),
      RingHom.id_apply, Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    rw [map_smul, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    rfl

/-- Definitional expansion of `harmonicRegPoly` on $\mathfrak{H}^1$. -/
lemma harmonicRegPoly_def {f : HoffmanAlgebra} (hf : f ∈ HoffmanOne) :
    harmonicRegPoly f =
      (hoffmanStuffleCoeffs f).sum fun j wj ↦
        Polynomial.C (mzvEvalSubalg wj) * Polynomial.X ^ j := by
  dsimp only [harmonicRegPoly, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hoffmanOneProj_eq_self hf]

/-- On $f \in \mathfrak{H}^0$, $\zeta^*(f; T)$ is the constant polynomial $\zeta(f)$. -/
@[simp, grind =]
theorem harmonicRegPoly_of_mem_hoffmanZero {f : HoffmanAlgebra} (hf : f ∈ HoffmanZero) :
    harmonicRegPoly f = Polynomial.C (mzvEvalSubalg f) := by
  rw [harmonicRegPoly_def (hoffmanZero_le_hoffmanOne hf),
    hoffmanStuffleCoeffs_of_mem_hoffmanZero hf,
    finsupp_sum_single 0 f (fun j wj ↦ Polynomial.C (mzvEvalSubalg wj) * Polynomial.X ^ j)
      (by simp)]
  simp

/-- At $1 \in \mathfrak{H}$, $\zeta^*(1; T) = 1$. -/
@[simp, grind =]
theorem harmonicRegPoly_one : harmonicRegPoly 1 = 1 := by
  rw [harmonicRegPoly_of_mem_hoffmanZero one_mem_hoffmanZero, mzvEvalSubalg_one, map_one]

/-- At $y \in \mathfrak{H}^1$, $\zeta^*(y; T) = T$. -/
@[simp, grind =]
theorem harmonicRegPoly_hoffmanY : harmonicRegPoly hoffmanY = Polynomial.X := by
  rw [harmonicRegPoly_def hoffmanY_mem_hoffmanOne, hoffmanStuffleCoeffs_hoffmanY,
    finsupp_sum_single 1 1 (fun j wj ↦ Polynomial.C (mzvEvalSubalg wj) * Polynomial.X ^ j)
      (by simp)]
  simp

/-- **Stuffle multiplicativity of $\zeta^*(\cdot; T)$**: for all $f, g \in \mathfrak{H}^1$,
$\zeta^*(f * g; T) = \zeta^*(f; T)\,\zeta^*(g; T)$. -/
theorem harmonicRegPoly_stuffle {f g : HoffmanAlgebra} (hf : f ∈ HoffmanOne)
    (hg : g ∈ HoffmanOne) :
    harmonicRegPoly (hoffmanStuffle f g) = harmonicRegPoly f * harmonicRegPoly g := by
  classical
  have hsf := hoffmanStuffleCoeffs_spec hf
  have hsg := hoffmanStuffleCoeffs_spec hg
  let cf := hoffmanStuffleCoeffs f
  let cg := hoffmanStuffleCoeffs g
  let h : ℕ →₀ HoffmanAlgebra :=
    cf.sum fun i wi ↦ cg.sum fun j wj ↦ Finsupp.single (i + j) (hoffmanStuffle wi wj)
  have hsum_apply (s : Finset ℕ) (F : ℕ → (ℕ →₀ HoffmanAlgebra)) (n : ℕ) :
      (∑ i ∈ s, F i) n = ∑ i ∈ s, (F i) n := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  have hh0 : ∀ n, h n ∈ HoffmanZero := fun n ↦ by
    dsimp only [h, Finsupp.sum]
    rw [hsum_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [hsum_apply]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [Finsupp.single_apply]; split_ifs
    · exact hoffmanStuffle_mem_hoffmanZero (hsf.1 i) (hsg.1 j)
    · exact HoffmanZero.zero_mem
  have hhEq : hoffmanStuffle f g =
      h.sum fun n wn ↦ hoffmanStuffle wn (hoffmanStufflePowY n) := by
    let G : ℕ → HoffmanAlgebra → HoffmanAlgebra :=
      fun n wn ↦ hoffmanStuffle wn (hoffmanStufflePowY n)
    have hsum_single (s : Finset ℕ) (a : ℕ → ℕ) (b : ℕ → HoffmanAlgebra) :
        (∑ x ∈ s, Finsupp.single (a x) (b x)).sum G = ∑ x ∈ s, G (a x) (b x) :=
      sum_finset_sum_finsupp_single s a b G
        (fun _ ↦ LinearMap.map_zero₂ _ _) (fun _ _ _ ↦ LinearMap.map_add₂ _ _ _ _)
    symm
    change h.sum G = hoffmanStuffle f g
    dsimp only [h]
    rw [finsupp_sum_finsupp_sum _ _ G (fun _ ↦ LinearMap.map_zero₂ _ _)
      (fun _ _ _ ↦ LinearMap.map_add₂ _ _ _ _)]
    have hinner : ∀ i ∈ cf.support,
        (cg.sum fun j wj ↦ Finsupp.single (i + j) (hoffmanStuffle (cf i) wj)).sum G =
          cg.sum fun j wj ↦
            hoffmanStuffle (hoffmanStuffle (cf i) wj) (hoffmanStufflePowY (i + j)) :=
      fun i _ ↦ hsum_single cg.support (fun j ↦ i + j) (fun j ↦ hoffmanStuffle (cf i) (cg j))
    rw [Finsupp.sum, Finset.sum_congr rfl hinner]
    conv_rhs => rw [hsf.2, hsg.2]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hoffmanStufflePowY_add i j, ← hoffmanStuffle_assoc,
      hoffmanStuffle_assoc (cf i) (cg j) (hoffmanStufflePowY i),
      hoffmanStuffle_comm (cg j) (hoffmanStufflePowY i),
      ← hoffmanStuffle_assoc (cf i) (hoffmanStufflePowY i) (cg j),
      hoffmanStuffle_assoc]
  rw [harmonicRegPoly_def (hoffmanStuffle_mem_hoffmanOne _ _),
    hoffmanStuffleCoeffs_eq (hoffmanStuffle_mem_hoffmanOne _ _) hh0 hhEq,
    harmonicRegPoly_def hf, harmonicRegPoly_def hg]
  let P : ℕ → HoffmanAlgebra → Polynomial mzvSubalgebra :=
    fun n wn ↦ Polynomial.C (mzvEvalSubalg wn) * Polynomial.X ^ n
  have hpoly_single (s : Finset ℕ) (a : ℕ → ℕ) (b : ℕ → HoffmanAlgebra) :
      (∑ x ∈ s, Finsupp.single (a x) (b x)).sum P = ∑ x ∈ s, P (a x) (b x) :=
    sum_finset_sum_finsupp_single s a b P
      (fun _ ↦ by simp [P]) (fun _ _ _ ↦ by simp [P, map_add, add_mul])
  have hlhs : h.sum P =
      ∑ i ∈ cf.support, ∑ j ∈ cg.support,
        Polynomial.C (mzvEvalSubalg (hoffmanStuffle (cf i) (cg j))) * Polynomial.X ^ (i + j) := by
    dsimp only [h]
    rw [finsupp_sum_finsupp_sum _ _ P (fun _ ↦ by simp [P])
      (fun _ _ _ ↦ by simp [P, map_add, add_mul]), Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hpoly_single cg.support (fun j ↦ i + j) (fun j ↦ hoffmanStuffle (cf i) (cg j))
  rw [hlhs, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mzvEvalSubalg_stuffle (hsf.1 i) (hsg.1 j), map_mul, pow_add]
  ring

/-- The constant-term harmonic regularization homomorphism $\zeta^* : \mathfrak{H} \to \mathcal{Z}$,
defined by $\zeta^*(f) = \zeta^*(f; 0)$. -/
noncomputable def harmonicReg : HoffmanAlgebra →ₗ[ℚ] mzvSubalgebra where
  toFun f := (harmonicRegPoly f).eval 0
  map_add' f g := by rw [map_add, Polynomial.eval_add]
  map_smul' c f := by
    rw [map_smul, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
    have hC : algebraMap ℚ (Polynomial mzvSubalgebra) c =
        Polynomial.C (algebraMap ℚ mzvSubalgebra c) := rfl
    rw [hC, Polynomial.eval_mul, Polynomial.eval_C]

/-- Definitional expansion of `harmonicReg` as evaluation of `harmonicRegPoly` at $0$. -/
lemma harmonicReg_def (f : HoffmanAlgebra) :
    harmonicReg f = (harmonicRegPoly f).eval 0 := rfl

/-- On $f \in \mathfrak{H}^0$, $\zeta^*(f) = \zeta(f)$. -/
@[simp, grind =]
theorem harmonicReg_of_mem_hoffmanZero {f : HoffmanAlgebra} (hf : f ∈ HoffmanZero) :
    harmonicReg f = mzvEvalSubalg f := by
  rw [harmonicReg_def, harmonicRegPoly_of_mem_hoffmanZero hf, Polynomial.eval_C]

/-- At $1 \in \mathfrak{H}$, $\zeta^*(1) = 1$. -/
@[simp, grind =]
theorem harmonicReg_one : harmonicReg 1 = 1 := by
  rw [harmonicReg_def, harmonicRegPoly_one, Polynomial.eval_one]

/-- At $y \in \mathfrak{H}^1$, $\zeta^*(y) = 0$. -/
@[simp, grind =]
theorem harmonicReg_hoffmanY : harmonicReg hoffmanY = 0 := by
  rw [harmonicReg_def, harmonicRegPoly_hoffmanY, Polynomial.eval_X]

/-- **Stuffle multiplicativity of $\zeta^*$**: for all $f, g \in \mathfrak{H}^1$,
$\zeta^*(f * g) = \zeta^*(f)\,\zeta^*(g)$. -/
theorem harmonicReg_stuffle {f g : HoffmanAlgebra} (hf : f ∈ HoffmanOne) (hg : g ∈ HoffmanOne) :
    harmonicReg (hoffmanStuffle f g) = harmonicReg f * harmonicReg g := by
  rw [harmonicReg_def, harmonicRegPoly_stuffle hf hg, Polynomial.eval_mul,
    harmonicReg_def, harmonicReg_def]

/-- **Uniqueness of harmonic regularization**: any $\mathbb{Q}$-linear map
$F : \mathfrak{H} \to \mathcal{Z}$ extending `mzvEvalSubalg` on $\mathfrak{H}^0$, vanishing at
$y$, and satisfying $F(f * g) = F(f)\,F(g)$ on $\mathfrak{H}^1$ agrees with `harmonicReg` on
all of $\mathfrak{H}^1$. -/
theorem harmonicReg_unique (F : HoffmanAlgebra →ₗ[ℚ] mzvSubalgebra)
    (hzero : ∀ w ∈ HoffmanZero, F w = mzvEvalSubalg w) (hY : F hoffmanY = 0)
    (hst : ∀ f g, f ∈ HoffmanOne → g ∈ HoffmanOne → F (hoffmanStuffle f g) = F f * F g)
    {f : HoffmanAlgebra} (hf : f ∈ HoffmanOne) :
    F f = harmonicReg f := by
  have hpow : ∀ j : ℕ, F (hoffmanStufflePowY j) = if j = 0 then 1 else 0 := fun j ↦ by
    cases j with
    | zero => simpa using hzero 1 one_mem_hoffmanZero
    | succ j =>
      rw [hoffmanStufflePowY_succ, hst _ _ (hoffmanStufflePowY_mem_hoffmanOne j)
        hoffmanY_mem_hoffmanOne, hY, mul_zero]
      simp
  have hspec := hoffmanStuffleCoeffs_spec hf
  have hF_eq : F f = mzvEvalSubalg (hoffmanStuffleCoeffs f 0) := by
    conv_lhs => rw [hspec.2, Finsupp.sum, map_sum]
    have hterm : ∀ j ∈ (hoffmanStuffleCoeffs f).support,
        F (hoffmanStuffle (hoffmanStuffleCoeffs f j) (hoffmanStufflePowY j)) =
          if j = 0 then mzvEvalSubalg (hoffmanStuffleCoeffs f 0) else 0 := fun j _ ↦ by
      rw [hst _ _ (hoffmanZero_le_hoffmanOne (hspec.1 j)) (hoffmanStufflePowY_mem_hoffmanOne j),
        hzero _ (hspec.1 j), hpow j]
      split_ifs with hj
      · subst hj; rw [mul_one]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases h0 : 0 ∈ (hoffmanStuffleCoeffs f).support
    · rw [Finset.sum_eq_single 0 (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj)
        (fun h ↦ absurd h0 h), ite_eq_left rfl]
    · have hc0 : hoffmanStuffleCoeffs f 0 = 0 := Finsupp.notMem_support_iff.mp h0
      rw [Finset.sum_eq_zero (fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' ↦ by subst h'; exact h0 hj)),
        hc0, map_zero]
  have hH_eq : harmonicReg f = mzvEvalSubalg (hoffmanStuffleCoeffs f 0) := by
    rw [harmonicReg_def, harmonicRegPoly_def hf, Finsupp.sum]
    have hsum_eval :
        (∑ x ∈ (hoffmanStuffleCoeffs f).support,
          Polynomial.C (mzvEvalSubalg (hoffmanStuffleCoeffs f x)) * Polynomial.X ^ x).eval 0 =
        ∑ x ∈ (hoffmanStuffleCoeffs f).support,
          (Polynomial.C (mzvEvalSubalg (hoffmanStuffleCoeffs f x)) * Polynomial.X ^ x).eval 0 := by
      induction (hoffmanStuffleCoeffs f).support using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]
    rw [hsum_eval]
    have hterm : ∀ j ∈ (hoffmanStuffleCoeffs f).support,
        (Polynomial.C (mzvEvalSubalg (hoffmanStuffleCoeffs f j)) * Polynomial.X ^ j).eval 0 =
          if j = 0 then mzvEvalSubalg (hoffmanStuffleCoeffs f 0) else 0 := fun j _ ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      split_ifs with hj
      · subst hj; rw [pow_zero, mul_one]
      · rw [zero_pow hj, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases h0 : 0 ∈ (hoffmanStuffleCoeffs f).support
    · rw [Finset.sum_eq_single 0 (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj)
        (fun h ↦ absurd h0 h), ite_eq_left rfl]
    · have hc0 : hoffmanStuffleCoeffs f 0 = 0 := Finsupp.notMem_support_iff.mp h0
      rw [Finset.sum_eq_zero (fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' ↦ by subst h'; exact h0 hj)),
        hc0, map_zero]
  exact hF_eq.trans hH_eq.symm

/-- List-indexed harmonic regularization $\zeta^*(k_1, \dots, k_r) \in \mathcal{Z}$ for any
index list $k : \mathrm{List}\,\mathbb{N}$, defined by evaluating `harmonicReg` on the word
$y x^{k_1 - 1} \cdots y x^{k_r - 1}$ when all $k_j \ge 1$ (and $0$ otherwise). -/
noncomputable def harmonicRegList (k : List ℕ) : mzvSubalgebra :=
  if ∀ c ∈ k, 1 ≤ c then harmonicReg (MonoidAlgebra.single (hoffmanWordOfIndex k) 1) else 0

/-- Definitional expansion of `harmonicRegList`. -/
lemma harmonicRegList_def (k : List ℕ) :
    harmonicRegList k =
      if ∀ c ∈ k, 1 ≤ c then harmonicReg (MonoidAlgebra.single (hoffmanWordOfIndex k) 1)
      else 0 := rfl

@[simp, grind =]
theorem harmonicRegList_nil : harmonicRegList [] = 1 := by
  rw [harmonicRegList_def, ite_eq_left (by simp), hoffmanWordOfIndex_nil]
  change harmonicReg 1 = 1
  exact harmonicReg_one

@[simp, grind =]
theorem harmonicRegList_singleton_one : harmonicRegList [1] = 0 := by
  rw [harmonicRegList_def, ite_eq_left (by simp), hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil,
    Nat.sub_self, pow_zero, mul_one, mul_one, ← hoffmanY_def]
  exact harmonicReg_hoffmanY

private lemma map_val_pmap_pnat' {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c) :
    (k.pmap (fun c hc ↦ (⟨c, hc⟩ : ℕ+)) hk).map PNat.val = k := by
  induction k with
  | nil => rfl
  | cons a as ih =>
    change a :: (as.pmap (fun c hc ↦ (⟨c, hc⟩ : ℕ+))
      (fun c hc ↦ hk c (List.mem_cons_of_mem a hc))).map PNat.val = a :: as
    rw [ih]

/-- On any admissible index $k$ (all entries $\ge 1$ and last entry $\ge 2$ when nonempty),
`harmonicRegList k` coerces in $\mathbb{R}$ to `mzv k`. -/
theorem coe_harmonicRegList_of_admissible {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    (hlast : ∀ hne : k ≠ [], 2 ≤ k.getLast hne) :
    ((harmonicRegList k : mzvSubalgebra) : ℝ) = mzv k := by
  rw [harmonicRegList_def, ite_eq_left hk]
  have hw0 : IsHoffmanZeroWord (hoffmanWordOfIndex k) := by
    let pk : List ℕ+ := k.pmap (fun c hc ↦ ⟨c, hc⟩) hk
    have hpk : pk.map PNat.val = k := map_val_pmap_pnat' hk
    rw [← hpk]
    cases hpk_eq : pk with
    | nil => simp
    | cons a as =>
      have hne_pk : pk ≠ [] := by rw [hpk_eq]; exact List.cons_ne_nil a as
      have hne_k : k ≠ [] := fun h0 ↦ hne_pk (by subst h0; rfl)
      have hlast_pk : 2 ≤ (pk.getLast hne_pk).val := by
        have hgl : (pk.getLast hne_pk).val = (pk.map PNat.val).getLast
            (by intro h0; exact hne_pk (List.map_eq_nil_iff.mp h0)) := by
          rw [List.getLast_map]
        have hgl' : (pk.map PNat.val).getLast
            (by intro h0; exact hne_pk (List.map_eq_nil_iff.mp h0)) = k.getLast hne_k := by
          congr 1
        rw [hgl, hgl']; exact hlast hne_k
      have hsplit : pk = pk.dropLast ++ [pk.getLast hne_pk] :=
        (List.dropLast_append_getLast hne_pk).symm
      rw [← hpk_eq, hsplit, List.map_append, List.map_singleton, hoffmanWordOfIndex_append,
        hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil, mul_one]
      have hy0 : (hoffmanWordOfIndex ((pk.dropLast).map PNat.val) *
          (FreeMonoid.of HoffmanLetter.y *
            FreeMonoid.of HoffmanLetter.x ^ ((pk.getLast hne_pk).val - 1))).toList.head? =
          some .y := by
        cases hdl : (pk.dropLast).map PNat.val with
        | nil => simp [hoffmanWordOfIndex_nil, FreeMonoid.toList_mul]
        | cons b bs =>
          simp only [hoffmanWordOfIndex_cons, FreeMonoid.toList_mul, FreeMonoid.toList_of,
            List.singleton_append, List.append_assoc]
          rfl
      have hx0 : (hoffmanWordOfIndex ((pk.dropLast).map PNat.val) *
          (FreeMonoid.of HoffmanLetter.y *
            FreeMonoid.of HoffmanLetter.x ^ ((pk.getLast hne_pk).val - 1))).toList.getLast? =
          some .x := by
        obtain ⟨m, hm⟩ : ∃ m : ℕ, (pk.getLast hne_pk).val - 1 = m + 1 :=
          ⟨(pk.getLast hne_pk).val - 2, by omega⟩
        rw [hm, pow_succ, FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
          List.getLast?_append_of_ne_nil, List.getLast?_append_of_ne_nil,
          List.getLast?_append_of_ne_nil]
        · simp [FreeMonoid.toList_of]
        · simp [FreeMonoid.toList_of]
        · simp [FreeMonoid.toList_of]
        · simp [FreeMonoid.toList_of]
      exact Or.inr ⟨hy0, hx0⟩
  rw [harmonicReg_of_mem_hoffmanZero (single_mem_hoffmanZero hw0 1),
    coe_mzvEvalSubalg (single_mem_hoffmanZero hw0 1), hoffmanEval_wordOfIndex mzv hk]

/-- On $\mathfrak{H}^1$, `harmonicReg f` agrees with `hoffmanEval harmonicRegList f`. -/
theorem hoffmanEval_harmonicRegList {f : HoffmanAlgebra} (hf : f ∈ HoffmanOne) :
    hoffmanEval harmonicRegList f = harmonicReg f := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw1 := mem_hoffmanOne_iff.mp hf w (Finsupp.mem_support_iff.mp hw)
  have hsmul : MonoidAlgebra.single w (f.coeff w) = f.coeff w • MonoidAlgebra.single w (1 : ℚ) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, map_smul]; congr 1
  let ks := hoffmanPosIndexEquiv.symm ⟨w, hw1⟩
  have hks : hoffmanWordOfIndex (ks.map PNat.val) = w :=
    congrArg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨w, hw1⟩)
  have hpos : ∀ c ∈ ks.map PNat.val, 1 ≤ c := fun c hc ↦ by
    rcases List.mem_map.mp hc with ⟨p, _, rfl⟩; exact p.pos
  rw [← hks, hoffmanEval_wordOfIndex harmonicRegList hpos, harmonicRegList_def, ite_eq_left hpos]

end Regularization

/-! ### Section 2: Euler's Depth-Two Linear Reduction Formula -/

section EulerDepthTwo

private lemma partial_fraction_diff_pow {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hx_ne_y : x ≠ y)
    (m : ℕ) :
    (1 / y ^ (m + 1)) * (1 / (x - y)) + (1 / x ^ (m + 1)) * (1 / (y - x)) =
      ∑ p ∈ Finset.range (m + 1), (1 / x ^ (p + 1)) * (1 / y ^ (m + 1 - p)) := by
  induction m with
  | zero =>
    simp only [zero_add, pow_one, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr hx_ne_y
    have hyx : y - x ≠ 0 := sub_ne_zero.mpr hx_ne_y.symm
    field_simp
    ring
  | succ m ih =>
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr hx_ne_y
    have hyx : y - x ≠ 0 := sub_ne_zero.mpr hx_ne_y.symm
    have hstep :
        (1 / y ^ (m + 2)) * (1 / (x - y)) + (1 / x ^ (m + 2)) * (1 / (y - x)) =
          ((1 / y ^ (m + 1)) * (1 / (x - y)) + (1 / x ^ (m + 1)) * (1 / (y - x))) * (1 / y) +
            (1 / x ^ (m + 2)) * (1 / y) := by
      field_simp
      ring
    rw [hstep, ih, Finset.sum_mul]
    symm
    rw [Finset.sum_range_succ]
    have hlast : m + 1 + 1 - (m + 1) = 1 := by omega
    rw [hlast, pow_one]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_range] at hp
    have hsub : m + 1 + 1 - p = (m + 1 - p) + 1 := by omega
    rw [hsub]
    field_simp
    ring

private lemma finite_euler_depth_two_sum (m N : ℕ) :
    2 * intervalMultipleHarmonicSum ℝ 0 (N + 1) [1, m + 2] +
        intervalMultipleHarmonicSum ℝ 0 (N + 1) [m + 3] =
      ((m + 3 : ℕ) : ℝ) * intervalMultipleHarmonicSum ℝ 0 (N + 1) [m + 3] -
        (∑ p ∈ Finset.range m,
          intervalMultipleHarmonicSum ℝ 0 (N + 1) [p + 2] *
            intervalMultipleHarmonicSum ℝ 0 (N + 1) [m + 1 - p]) -
        2 * ∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
          ∑ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ) := by
  have hs1 (k : ℕ) : intervalMultipleHarmonicSum ℝ 0 (N + 1) [k] =
      ∑ a ∈ Finset.range N, 1 / (a + 1 : ℝ) ^ k := by
    rw [intervalMultipleHarmonicSum_zero_succ_eq_sum_finStrictAnti]
    let e : Fin N ≃ {u : Fin ([k].reverse.length) → Fin N // StrictAnti u} :=
      { toFun a := ⟨fun _ ↦ a, fun i j hij ↦ by
          change i < j at hij
          have hi : i.val = 0 := by have := i.isLt; simp at this; omega
          have hj : j.val = 0 := by have := j.isLt; simp at this; omega
          omega⟩
        invFun u := u.val ⟨0, by simp⟩
        left_inv _ := rfl
        right_inv u := Subtype.ext (funext fun i ↦ by
          have hi : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at this; omega)
          rw [hi]) }
    rw [← Fintype.sum_equiv e]
    · rw [Fin.sum_univ_eq_sum_range]
    · intro a
      change 1 / (((a : ℕ) + 1 : ℝ) ^ k) =
        ∏ i : Fin 1, 1 / (((a : ℕ) + 1 : ℝ) ^ [k][i])
      rw [Fin.prod_univ_one]; rfl
  have hs2 : intervalMultipleHarmonicSum ℝ 0 (N + 1) [1, m + 2] =
      ∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
        ∑ c ∈ Finset.range b, 1 / (c + 1 : ℝ) := by
    rw [intervalMultipleHarmonicSum_zero_succ_eq_sum_finStrictAnti]
    change (∑ u : {u : Fin 2 → Fin N // StrictAnti u},
        ∏ i : Fin 2, 1 / (((u.val i : ℕ) + 1 : ℝ) ^ [m + 2, 1][i])) = _
    let S : Finset (Fin N × Fin N) := Finset.univ.filter (fun q ↦ q.2.val < q.1.val)
    let e2 : {q : Fin N × Fin N // q ∈ S} ≃ {u : Fin 2 → Fin N // StrictAnti u} :=
      { toFun q := ⟨![q.val.1, q.val.2], fun i j hij ↦ by
          have hq : q.val.2 < q.val.1 := (Finset.mem_filter.mp q.property).2
          fin_cases i <;> fin_cases j
          · simp at hij
          · simpa only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              Fin.zero_eta, Matrix.cons_val_zero] using hq
          · simp at hij
          · simp at hij⟩
        invFun u := ⟨(u.val 0, u.val 1), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, u.property (by decide : (0 : Fin 2) < 1)⟩⟩
        left_inv q := by apply Subtype.ext; ext <;> rfl
        right_inv u := by
          apply Subtype.ext; funext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv e2]
    · rw [Finset.sum_coe_sort S (fun q ↦ (1 / ((q.1 : ℕ) + 1 : ℝ) ^ (m + 2)) *
          (1 / ((q.2 : ℕ) + 1 : ℝ)))]
      have hprod_sum :
          (∑ q ∈ S, (1 / ((q.1 : ℕ) + 1 : ℝ) ^ (m + 2)) * (1 / ((q.2 : ℕ) + 1 : ℝ))) =
            ∑ b : Fin N, ∑ c ∈ Finset.univ.filter (fun c : Fin N ↦ c.val < b.val),
              (1 / ((b : ℕ) + 1 : ℝ) ^ (m + 2)) * (1 / ((c : ℕ) + 1 : ℝ)) := by
        dsimp only [S]
        rw [← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_filter]
      rw [hprod_sum,
        Fin.sum_univ_eq_sum_range (fun b : ℕ ↦
          ∑ c ∈ Finset.univ.filter (fun c : Fin N ↦ c.val < b),
            (1 / ((b : ℕ) + 1 : ℝ) ^ (m + 2)) * (1 / ((c : ℕ) + 1 : ℝ)))]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [Finset.mem_range] at hb
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun (c : Fin N) _ ↦ c.val) ?_ ?_ ?_ ?_
      · intro c hc
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
      · intro c₁ _ c₂ _ h; exact Fin.ext h
      · intro c hc
        rw [Finset.mem_range] at hc
        exact ⟨⟨c, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩
      · intro c _; rfl
    · intro q
      rw [Fin.prod_univ_two]
      simp only [e2, Equiv.coe_fn_mk, Fin.isValue, Fin.getElem_fin, Fin.val_zero,
        List.getElem_cons_zero, Fin.val_one, List.getElem_cons_succ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_one]
  rw [hs2, hs1 (m + 3)]
  simp_rw [hs1]
  have hoff_diag :
      (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
          if a = b then (0 : ℝ)
          else ((1 / (b + 1 : ℝ) ^ (m + 2)) * (1 / ((a + 1 : ℝ) - (b + 1 : ℝ))) +
            (1 / (a + 1 : ℝ) ^ (m + 2)) * (1 / ((b + 1 : ℝ) - (a + 1 : ℝ))))) =
        2 * (∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
            ∑ c ∈ Finset.range N, 1 / (c + 1 : ℝ)) +
          (∑ p ∈ Finset.range m,
            (∑ a ∈ Finset.range N, 1 / (a + 1 : ℝ) ^ (p + 2)) *
              (∑ b ∈ Finset.range N, 1 / (b + 1 : ℝ) ^ (m + 1 - p))) -
          ((m + 2 : ℕ) : ℝ) * (∑ a ∈ Finset.range N, 1 / (a + 1 : ℝ) ^ (m + 3)) := by
    have hcell : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N,
        (if a = b then (0 : ℝ)
          else ((1 / (b + 1 : ℝ) ^ (m + 2)) * (1 / ((a + 1 : ℝ) - (b + 1 : ℝ))) +
            (1 / (a + 1 : ℝ) ^ (m + 2)) * (1 / ((b + 1 : ℝ) - (a + 1 : ℝ))))) =
          (∑ q ∈ Finset.range (m + 2),
            (1 / (a + 1 : ℝ) ^ (q + 1)) * (1 / (b + 1 : ℝ) ^ (m + 2 - q))) -
            (if a = b then ((m + 2 : ℕ) : ℝ) * (1 / (a + 1 : ℝ) ^ (m + 3)) else 0) := by
      intro a _ b _
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        have hdiag_q :
            ∑ q ∈ Finset.range (m + 2),
                (1 / (a + 1 : ℝ) ^ (q + 1)) * (1 / (a + 1 : ℝ) ^ (m + 2 - q)) =
              ((m + 2 : ℕ) : ℝ) * (1 / (a + 1 : ℝ) ^ (m + 3)) := by
          calc
            ∑ q ∈ Finset.range (m + 2),
                (1 / (a + 1 : ℝ) ^ (q + 1)) * (1 / (a + 1 : ℝ) ^ (m + 2 - q))
              = ∑ q ∈ Finset.range (m + 2), 1 / (a + 1 : ℝ) ^ (m + 3) := by
                  refine Finset.sum_congr rfl fun q hq ↦ ?_
                  rw [Finset.mem_range] at hq
                  rw [one_div_mul_one_div, ← pow_add, show q + 1 + (m + 2 - q) = m + 3 by omega]
            _ = ((m + 2 : ℕ) : ℝ) * (1 / (a + 1 : ℝ) ^ (m + 3)) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hdiag_q, sub_self]
      · rw [ite_eq_right hab, ite_eq_right hab, sub_zero]
        exact partial_fraction_diff_pow (by positivity) (by positivity)
          (fun h ↦ hab (by exact_mod_cast (by linarith : (a : ℝ) = b))) (m + 1)
    rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hcell a ha b hb]
    simp only [Finset.sum_sub_distrib]
    have hdiag_sum :
        (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
            if a = b then ((m + 2 : ℕ) : ℝ) * (1 / (a + 1 : ℝ) ^ (m + 3)) else 0) =
          ((m + 2 : ℕ) : ℝ) * ∑ a ∈ Finset.range N, 1 / (a + 1 : ℝ) ^ (m + 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.sum_ite_eq, ite_eq_left ha]
    have hfull_sum :
        (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
            ∑ q ∈ Finset.range (m + 2),
              (1 / (a + 1 : ℝ) ^ (q + 1)) * (1 / (b + 1 : ℝ) ^ (m + 2 - q))) =
          2 * (∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
              ∑ c ∈ Finset.range N, 1 / (c + 1 : ℝ)) +
            ∑ p ∈ Finset.range m,
              (∑ a ∈ Finset.range N, 1 / (a + 1 : ℝ) ^ (p + 2)) *
                (∑ b ∈ Finset.range N, 1 / (b + 1 : ℝ) ^ (m + 1 - p)) := by
      trans ∑ q ∈ Finset.range (m + 2),
          (∑ a ∈ Finset.range N, 1 / (a + 1 : ℝ) ^ (q + 1)) *
            (∑ b ∈ Finset.range N, 1 / (b + 1 : ℝ) ^ (m + 2 - q))
      · symm
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      · rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hq0 : m + 2 - 0 = m + 2 := by omega
        have hqlast : m + 2 - (m + 1) = 1 := by omega
        rw [hq0, hqlast]
        simp_rw [zero_add, pow_one]
        have hfirst_eq :
            (∑ a ∈ Finset.range N, 1 / (a + 1 : ℝ)) *
                (∑ b ∈ Finset.range N, 1 / (b + 1 : ℝ) ^ (m + 2)) =
              ∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
                ∑ c ∈ Finset.range N, 1 / (c + 1 : ℝ) := by
          rw [mul_comm, Finset.sum_mul]
        have hlast_eq :
            (∑ a ∈ Finset.range N, 1 / (a + 1 : ℝ) ^ (m + 1 + 1)) *
                (∑ b ∈ Finset.range N, 1 / (b + 1 : ℝ)) =
              ∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
                ∑ c ∈ Finset.range N, 1 / (c + 1 : ℝ) :=
          Finset.sum_mul _ _ _
        have hmid_eq :
            (∑ p ∈ Finset.range m,
                (∑ a ∈ Finset.range N, 1 / (a + 1 : ℝ) ^ (p + 1 + 1)) *
                  (∑ b ∈ Finset.range N, 1 / (b + 1 : ℝ) ^ (m + 2 - (p + 1)))) =
              ∑ p ∈ Finset.range m,
                (∑ a ∈ Finset.range N, 1 / (a + 1 : ℝ) ^ (p + 2)) *
                  (∑ b ∈ Finset.range N, 1 / (b + 1 : ℝ) ^ (m + 1 - p)) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.mem_range] at hp
          have hsub : m + 2 - (p + 1) = m + 1 - p := by omega
          rw [hsub]
        rw [hfirst_eq, hlast_eq, hmid_eq]
        ring
    rw [hdiag_sum, hfull_sum]
  have hoff_lhs :
      (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
          if a = b then (0 : ℝ)
          else ((1 / (b + 1 : ℝ) ^ (m + 2)) * (1 / ((a + 1 : ℝ) - (b + 1 : ℝ))) +
            (1 / (a + 1 : ℝ) ^ (m + 2)) * (1 / ((b + 1 : ℝ) - (a + 1 : ℝ))))) =
        2 * ∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
          ((∑ c ∈ Finset.range (N - 1 - b), 1 / (c + 1 : ℝ)) -
            ∑ c ∈ Finset.range b, 1 / (c + 1 : ℝ)) := by
    have hsymm :
        (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
            if a = b then (0 : ℝ)
            else (1 / (a + 1 : ℝ) ^ (m + 2)) * (1 / ((b + 1 : ℝ) - (a + 1 : ℝ)))) =
          ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
            if a = b then (0 : ℝ)
            else (1 / (b + 1 : ℝ) ^ (m + 2)) * (1 / ((a + 1 : ℝ) - (b + 1 : ℝ))) := by
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hab : b = a
      · subst hab; simp
      · have hab' : a ≠ b := Ne.symm hab
        rw [ite_eq_right hab, ite_eq_right hab']
    have hsplit_two :
        (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
            if a = b then (0 : ℝ)
            else ((1 / (b + 1 : ℝ) ^ (m + 2)) * (1 / ((a + 1 : ℝ) - (b + 1 : ℝ))) +
              (1 / (a + 1 : ℝ) ^ (m + 2)) * (1 / ((b + 1 : ℝ) - (a + 1 : ℝ))))) =
          2 * ∑ b ∈ Finset.range N, ∑ a ∈ Finset.range N,
            if a = b then (0 : ℝ)
            else (1 / (b + 1 : ℝ) ^ (m + 2)) * (1 / ((a + 1 : ℝ) - (b + 1 : ℝ))) := by
      have hite_add : ∀ a b : ℕ,
          (if a = b then (0 : ℝ)
            else ((1 / (b + 1 : ℝ) ^ (m + 2)) * (1 / ((a + 1 : ℝ) - (b + 1 : ℝ))) +
              (1 / (a + 1 : ℝ) ^ (m + 2)) * (1 / ((b + 1 : ℝ) - (a + 1 : ℝ))))) =
          (if a = b then (0 : ℝ)
            else (1 / (b + 1 : ℝ) ^ (m + 2)) * (1 / ((a + 1 : ℝ) - (b + 1 : ℝ)))) +
          (if a = b then (0 : ℝ)
            else (1 / (a + 1 : ℝ) ^ (m + 2)) * (1 / ((b + 1 : ℝ) - (a + 1 : ℝ)))) := fun a b ↦ by
        split_ifs <;> ring
      simp_rw [hite_add, Finset.sum_add_distrib, hsymm]
      rw [← two_mul, Finset.sum_comm]
    rw [hsplit_two]
    congr 1
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_range] at hb
    have hrange_split : Finset.range N =
        Finset.range b ∪ ({b} ∪ Finset.Ico (b + 1) N) := by
      ext a
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      omega
    have hdisj1 : Disjoint (Finset.range b) ({b} ∪ Finset.Ico (b + 1) N) := by
      rw [Finset.disjoint_left]
      intro a ha
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at ha ⊢
      omega
    have hdisj2 : Disjoint ({b} : Finset ℕ) (Finset.Ico (b + 1) N) := by
      rw [Finset.disjoint_left]
      intro a ha
      simp only [Finset.mem_singleton, Finset.mem_Ico] at ha ⊢
      omega
    rw [hrange_split, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton,
      ite_eq_left rfl, zero_add]
    have hlt_sum :
        (∑ a ∈ Finset.range b,
            if a = b then (0 : ℝ)
            else (1 / (b + 1 : ℝ) ^ (m + 2)) * (1 / ((a + 1 : ℝ) - (b + 1 : ℝ)))) =
          -(1 / (b + 1 : ℝ) ^ (m + 2)) * ∑ c ∈ Finset.range b, 1 / (c + 1 : ℝ) := by
      rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun a _ ↦ b - 1 - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
      · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_range] at ha₁ ha₂; omega
      · intro c hc; rw [Finset.mem_range] at hc
        exact ⟨b - 1 - c, Finset.mem_range.mpr (by omega), by omega⟩
      · intro a ha; rw [Finset.mem_range] at ha
        rw [ite_eq_right (by omega : a ≠ b)]
        have hdiff_cast : ((a + 1 : ℝ) - (b + 1 : ℝ)) = -(((b - 1 - a : ℕ) : ℝ) + 1) := by
          have : b = a + (b - 1 - a) + 1 := by omega
          conv_lhs => rw [this]
          push_cast; ring
        rw [hdiff_cast, div_neg, mul_neg]
    have hgt_sum :
        (∑ a ∈ Finset.Ico (b + 1) N,
            if a = b then (0 : ℝ)
            else (1 / (b + 1 : ℝ) ^ (m + 2)) * (1 / ((a + 1 : ℝ) - (b + 1 : ℝ)))) =
          (1 / (b + 1 : ℝ) ^ (m + 2)) * ∑ c ∈ Finset.range (N - 1 - b), 1 / (c + 1 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun a _ ↦ a - b - 1) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega
      · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_Ico] at ha₁ ha₂; omega
      · intro c hc; rw [Finset.mem_range] at hc
        exact ⟨b + 1 + c, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a ha; rw [Finset.mem_Ico] at ha
        rw [ite_eq_right (by omega : a ≠ b)]
        have hdiff_cast : ((a + 1 : ℝ) - (b + 1 : ℝ)) = ((a - b - 1 : ℕ) : ℝ) + 1 := by
          have : a = b + (a - b - 1) + 1 := by omega
          conv_lhs => rw [this]
          push_cast; ring
        rw [hdiff_cast]
    rw [hlt_sum, hgt_sum]
    ring
  have heq := hoff_lhs.symm.trans hoff_diag
  have hdiff_H :
      (∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
          ∑ c ∈ Finset.range N, 1 / (c + 1 : ℝ)) -
        (∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
          ∑ c ∈ Finset.range (N - 1 - b), 1 / (c + 1 : ℝ)) =
        ∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
          ∑ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_range] at hb
    rw [← mul_sub]
    congr 1
    have hsplit_c : Finset.range N = Finset.range (N - 1 - b) ∪ Finset.Ico (N - 1 - b) N := by
      ext c; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj_c : Disjoint (Finset.range (N - 1 - b)) (Finset.Ico (N - 1 - b) N) := by
      rw [Finset.disjoint_left]
      intro c hc; simp only [Finset.mem_range, Finset.mem_Ico] at hc ⊢; omega
    conv_lhs => rw [hsplit_c, Finset.sum_union hdisj_c]
    ring
  have hsub_lhs :
      (∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
        ((∑ c ∈ Finset.range (N - 1 - b), 1 / (c + 1 : ℝ)) -
          ∑ c ∈ Finset.range b, 1 / (c + 1 : ℝ))) =
        (∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
          ∑ c ∈ Finset.range (N - 1 - b), 1 / (c + 1 : ℝ)) -
        (∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
          ∑ c ∈ Finset.range b, 1 / (c + 1 : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
  rw [hsub_lhs] at heq
  have hcast_m : ((m + 3 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hcast_m]
  linarith

private lemma harmonic_sum_le_two_mul_sqrt (N : ℕ) :
    (∑ c ∈ Finset.range N, 1 / (c + 1 : ℝ)) ≤ 2 * Real.sqrt N := by
  have hstep : ∀ c : ℕ, 1 / (c + 1 : ℝ) ≤ 2 * (Real.sqrt (c + 1 : ℕ) - Real.sqrt c) := fun c ↦ by
    have h1 : 1 ≤ (c + 1 : ℝ) := by linarith
    have hsqrt_le : Real.sqrt (c + 1 : ℝ) ≤ (c + 1 : ℝ) := by
      have hsq : Real.sqrt (c + 1 : ℝ) * Real.sqrt (c + 1 : ℝ) = (c + 1 : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      nlinarith [Real.sqrt_le_sqrt h1, Real.sqrt_one]
    have hprod :
        (Real.sqrt ((c + 1 : ℕ) : ℝ) - Real.sqrt (c : ℝ)) *
          (Real.sqrt ((c + 1 : ℕ) : ℝ) + Real.sqrt (c : ℝ)) = 1 := by
      have hsq1 : Real.sqrt ((c + 1 : ℕ) : ℝ) * Real.sqrt ((c + 1 : ℕ) : ℝ) = (c : ℝ) + 1 := by
        push_cast; exact Real.mul_self_sqrt (by positivity)
      have hsq0 : Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ) = (c : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      linarith [show (Real.sqrt ((c + 1 : ℕ) : ℝ) - Real.sqrt (c : ℝ)) *
          (Real.sqrt ((c + 1 : ℕ) : ℝ) + Real.sqrt (c : ℝ)) =
          Real.sqrt ((c + 1 : ℕ) : ℝ) * Real.sqrt ((c + 1 : ℕ) : ℝ) -
            Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ) by ring]
    have hsum_le : Real.sqrt ((c + 1 : ℕ) : ℝ) + Real.sqrt (c : ℝ) ≤ 2 * (c + 1 : ℝ) := by
      have hmono : Real.sqrt (c : ℝ) ≤ Real.sqrt ((c + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have hcast : ((c + 1 : ℕ) : ℝ) = (c + 1 : ℝ) := by push_cast; rfl
      linarith [hcast ▸ hsqrt_le]
    have hpos : 0 < 2 * (c + 1 : ℝ) := by positivity
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (c + 1 : ℝ))]
    have hnn : 0 ≤ Real.sqrt ((c + 1 : ℕ) : ℝ) - Real.sqrt (c : ℝ) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by push_cast; linarith))
    nlinarith
  calc
    ∑ c ∈ Finset.range N, 1 / (c + 1 : ℝ)
      ≤ ∑ c ∈ Finset.range N, 2 * (Real.sqrt ((c + 1 : ℕ) : ℝ) - Real.sqrt (c : ℝ)) :=
        Finset.sum_le_sum fun c _ ↦ hstep c
    _ = 2 * ∑ c ∈ Finset.range N, (Real.sqrt ((c + 1 : ℕ) : ℝ) - Real.sqrt (c : ℝ)) := by
        rw [Finset.mul_sum]
    _ = 2 * (Real.sqrt (N : ℝ) - Real.sqrt ((0 : ℕ) : ℝ)) := by
        rw [Finset.sum_range_sub (fun k : ℕ ↦ Real.sqrt (k : ℝ))]
    _ = 2 * Real.sqrt N := by simp

private lemma tendsto_euler_depth_two_remainder (m : ℕ) :
    Tendsto
      (fun N : ℕ ↦ ∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
        ∑ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ))
      atTop (𝓝 0) := by
  let R : ℕ → ℝ := fun N ↦
    ∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
      ∑ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ)
  have hnn : ∀ N : ℕ, 0 ≤ R N := fun N ↦
    Finset.sum_nonneg fun b _ ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun c _ ↦ by positivity)
  have hbound : ∀ N : ℕ, 4 ≤ N → R N ≤ 12 / Real.sqrt N := fun N hN ↦ by
    let K := N / 2
    have hK_pos : 0 < K := by omega
    have h2K : (N : ℝ) / 2 ≤ (K + 1 : ℝ) := by
      have : N ≤ 2 * (K + 1) := by omega
      have hcast : (N : ℝ) ≤ 2 * (K + 1 : ℝ) := by exact_mod_cast this
      linarith
    have hsplit : Finset.range N = Finset.range K ∪ Finset.Ico K N := by
      ext b; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range K) (Finset.Ico K N) := by
      rw [Finset.disjoint_left]
      intro b hb; simp only [Finset.mem_range, Finset.mem_Ico] at hb ⊢; omega
    dsimp only [R]
    rw [hsplit, Finset.sum_union hdisj]
    have hpart1 :
        (∑ b ∈ Finset.range K, (1 / (b + 1 : ℝ) ^ (m + 2)) *
            ∑ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ)) ≤
          4 / Real.sqrt N := by
      have hterm1 : ∀ b ∈ Finset.range K,
          (1 / (b + 1 : ℝ) ^ (m + 2)) *
              (∑ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ)) ≤
            (2 / (N : ℝ)) * (1 / (b + 1 : ℝ)) := by
        intro b hb
        rw [Finset.mem_range] at hb
        have hc_sum :
            (∑ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ)) ≤
              (b + 1 : ℝ) * (2 / (N : ℝ)) := by
          have hc_le : ∀ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ) ≤ 2 / (N : ℝ) := by
            intro c hc
            rw [Finset.mem_Ico] at hc
            have hN_le : N ≤ 2 * (c + 1) := by omega
            have hN_cast : (N : ℝ) ≤ 2 * (c + 1 : ℝ) := by exact_mod_cast hN_le
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          calc
            ∑ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ)
              ≤ ∑ _ ∈ Finset.Ico (N - 1 - b) N, 2 / (N : ℝ) := Finset.sum_le_sum hc_le
            _ = ((Finset.Ico (N - 1 - b) N).card : ℝ) * (2 / (N : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (b + 1 : ℝ) * (2 / (N : ℝ)) := by
                rw [Nat.card_Ico]
                have hcard : N - (N - 1 - b) = b + 1 := by omega
                rw [hcard]; push_cast; linarith
        have hpow_ge : (b + 1 : ℝ) ^ 2 ≤ (b + 1 : ℝ) ^ (m + 2) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        have hinv_pow : 1 / (b + 1 : ℝ) ^ (m + 2) ≤ 1 / (b + 1 : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) hpow_ge
        calc
          (1 / (b + 1 : ℝ) ^ (m + 2)) * (∑ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ))
            ≤ (1 / (b + 1 : ℝ) ^ 2) * ((b + 1 : ℝ) * (2 / (N : ℝ))) :=
              mul_le_mul hinv_pow hc_sum (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = (2 / (N : ℝ)) * (1 / (b + 1 : ℝ)) := by
              have hb1 : (b + 1 : ℝ) ≠ 0 := by positivity
              field_simp
      calc
        ∑ b ∈ Finset.range K, (1 / (b + 1 : ℝ) ^ (m + 2)) *
            ∑ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ)
          ≤ ∑ b ∈ Finset.range K, (2 / (N : ℝ)) * (1 / (b + 1 : ℝ)) :=
            Finset.sum_le_sum hterm1
        _ = (2 / (N : ℝ)) * ∑ b ∈ Finset.range K, 1 / (b + 1 : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (2 / (N : ℝ)) * ∑ b ∈ Finset.range N, 1 / (b + 1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega)) (fun _ _ _ ↦ by positivity)
        _ ≤ (2 / (N : ℝ)) * (2 * Real.sqrt N) :=
            mul_le_mul_of_nonneg_left (harmonic_sum_le_two_mul_sqrt N) (by positivity)
        _ = 4 / Real.sqrt N := by
            have hN0 : (N : ℝ) ≠ 0 := by positivity
            have hsq0 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (by positivity)
            field_simp; nlinarith
    have hpart2 :
        (∑ b ∈ Finset.Ico K N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
            ∑ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ)) ≤
          8 / Real.sqrt N := by
      have hterm2 : ∀ b ∈ Finset.Ico K N,
          (1 / (b + 1 : ℝ) ^ (m + 2)) *
              (∑ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ)) ≤
            (4 / (N : ℝ) ^ 2) * (2 * Real.sqrt N) := by
        intro b hb
        rw [Finset.mem_Ico] at hb
        have hb_ge : (N : ℝ) / 2 ≤ (b + 1 : ℝ) := by
          have : (K + 1 : ℝ) ≤ (b + 1 : ℝ) := by exact_mod_cast (Nat.succ_le_succ hb.1)
          linarith
        have hpow_ge : ((N : ℝ) / 2) ^ 2 ≤ (b + 1 : ℝ) ^ (m + 2) := by
          have h1 : ((N : ℝ) / 2) ^ 2 ≤ (b + 1 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hb_ge 2
          have h2 : (b + 1 : ℝ) ^ 2 ≤ (b + 1 : ℝ) ^ (m + 2) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          exact h1.trans h2
        have hinv_b : 1 / (b + 1 : ℝ) ^ (m + 2) ≤ 4 / (N : ℝ) ^ 2 := by
          have hrew : 1 / ((N : ℝ) / 2) ^ 2 = 4 / (N : ℝ) ^ 2 := by ring
          rw [← hrew]
          exact one_div_le_one_div_of_le (by positivity) hpow_ge
        have hc_sub : Finset.Ico (N - 1 - b) N ⊆ Finset.range N := fun c hc ↦
          Finset.mem_range.mpr (Finset.mem_Ico.mp hc).2
        have hc_le :
            (∑ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ)) ≤ 2 * Real.sqrt N :=
          (Finset.sum_le_sum_of_subset_of_nonneg hc_sub (fun _ _ _ ↦ by positivity)).trans
            (harmonic_sum_le_two_mul_sqrt N)
        exact mul_le_mul hinv_b hc_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      calc
        ∑ b ∈ Finset.Ico K N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
            ∑ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ)
          ≤ ∑ _ ∈ Finset.Ico K N, (4 / (N : ℝ) ^ 2) * (2 * Real.sqrt N) :=
            Finset.sum_le_sum hterm2
        _ = ((Finset.Ico K N).card : ℝ) * ((4 / (N : ℝ) ^ 2) * (2 * Real.sqrt N)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * ((4 / (N : ℝ) ^ 2) * (2 * Real.sqrt N)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Nat.card_Ico]
            exact_mod_cast Nat.sub_le N K
        _ = 8 / Real.sqrt N := by
            have hN0 : (N : ℝ) ≠ 0 := by positivity
            have hsq0 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (by positivity)
            field_simp; nlinarith
    calc
      (∑ b ∈ Finset.range K, (1 / (b + 1 : ℝ) ^ (m + 2)) *
          ∑ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ)) +
        (∑ b ∈ Finset.Ico K N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
          ∑ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ))
        ≤ 4 / Real.sqrt N + 8 / Real.sqrt N := add_le_add hpart1 hpart2
      _ = 12 / Real.sqrt N := by ring
  have hsqrt_top : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨Nat.ceil (max B 0 ^ 2), fun N hN ↦ ?_⟩
    have hB : max B 0 ^ 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    calc
      B ≤ max B 0 := le_max_left B 0
      _ = Real.sqrt (max B 0 ^ 2) := (Real.sqrt_sq (le_max_right B 0)).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt hB
  have h12 : Tendsto (fun N : ℕ ↦ 12 / Real.sqrt N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (12 : ℝ))).mul (tendsto_inv_atTop_zero.comp hsqrt_top)
  exact squeeze_zero' (Eventually.of_forall hnn)
    (Filter.eventually_atTop.mpr ⟨4, hbound⟩) h12

/-- **Euler's depth-two linear reduction formula** (real MZV form): for every $n \ge 3$,
$$2\,\zeta(1, n - 1) + \zeta(n) = n\,\zeta(n) - \sum_{j=2}^{n-2} \zeta(j)\,\zeta(n - j).$$ -/
theorem two_mul_mzv_one_sub_one_add_mzv {n : ℕ} (hn : 3 ≤ n) :
    2 * mzv [1, n - 1] + mzv [n] =
      (n : ℝ) * mzv [n] - ∑ j ∈ Finset.Icc 2 (n - 2), mzv [j] * mzv [n - j] := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  have hm_sub : m + 3 - 1 = m + 2 := by omega
  rw [hm_sub]
  have ht_pair :
      Tendsto (fun N : ℕ ↦ intervalMultipleHarmonicSum ℝ 0 (N + 1) [1, m + 2])
        atTop (𝓝 (mzv [1, m + 2])) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_intervalMultipleHarmonicSum_mzv
        (fun c hc ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> omega)
        (fun _ ↦ by simp))
  have ht_single (k : ℕ) (hk : 2 ≤ k) :
      Tendsto (fun N : ℕ ↦ intervalMultipleHarmonicSum ℝ 0 (N + 1) [k])
        atTop (𝓝 (mzv [k])) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_intervalMultipleHarmonicSum_mzv
        (fun c hc ↦ by simp only [List.mem_singleton] at hc; subst hc; omega)
        (fun _ ↦ by simpa using hk))
  have ht_lhs :
      Tendsto (fun N : ℕ ↦
        2 * intervalMultipleHarmonicSum ℝ 0 (N + 1) [1, m + 2] +
          intervalMultipleHarmonicSum ℝ 0 (N + 1) [m + 3])
        atTop (𝓝 (2 * mzv [1, m + 2] + mzv [m + 3])) :=
    (tendsto_const_nhds.mul ht_pair).add (ht_single (m + 3) (by omega))
  have ht_sum :
      Tendsto (fun N : ℕ ↦
        ∑ p ∈ Finset.range m,
          intervalMultipleHarmonicSum ℝ 0 (N + 1) [p + 2] *
            intervalMultipleHarmonicSum ℝ 0 (N + 1) [m + 1 - p])
        atTop (𝓝 (∑ p ∈ Finset.range m, mzv [p + 2] * mzv [m + 1 - p])) := by
    have haux : ∀ s : Finset ℕ,
        (∀ p ∈ s, Tendsto (fun N : ℕ ↦
            intervalMultipleHarmonicSum ℝ 0 (N + 1) [p + 2] *
              intervalMultipleHarmonicSum ℝ 0 (N + 1) [m + 1 - p])
          atTop (𝓝 (mzv [p + 2] * mzv [m + 1 - p]))) →
        Tendsto (fun N : ℕ ↦ ∑ p ∈ s,
            intervalMultipleHarmonicSum ℝ 0 (N + 1) [p + 2] *
              intervalMultipleHarmonicSum ℝ 0 (N + 1) [m + 1 - p])
          atTop (𝓝 (∑ p ∈ s, mzv [p + 2] * mzv [m + 1 - p])) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        simp only [Finset.sum_insert ha]
        exact (hs a (Finset.mem_insert_self a s)).add
          (ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
    exact haux _ fun p hp ↦ by
      rw [Finset.mem_range] at hp
      exact (ht_single (p + 2) (by omega)).mul (ht_single (m + 1 - p) (by omega))
  have ht_rhs :
      Tendsto (fun N : ℕ ↦
        ((m + 3 : ℕ) : ℝ) * intervalMultipleHarmonicSum ℝ 0 (N + 1) [m + 3] -
          (∑ p ∈ Finset.range m,
            intervalMultipleHarmonicSum ℝ 0 (N + 1) [p + 2] *
              intervalMultipleHarmonicSum ℝ 0 (N + 1) [m + 1 - p]) -
          2 * ∑ b ∈ Finset.range N, (1 / (b + 1 : ℝ) ^ (m + 2)) *
            ∑ c ∈ Finset.Ico (N - 1 - b) N, 1 / (c + 1 : ℝ))
        atTop (𝓝 (((m + 3 : ℕ) : ℝ) * mzv [m + 3] -
          ∑ p ∈ Finset.range m, mzv [p + 2] * mzv [m + 1 - p])) := by
    simpa only [mul_zero, sub_zero] using
      ((tendsto_const_nhds.mul (ht_single (m + 3) (by omega))).sub ht_sum).sub
        (tendsto_const_nhds.mul (tendsto_euler_depth_two_remainder m))
  have ht_rhs' := ht_rhs.congr fun N ↦ (finite_euler_depth_two_sum m N).symm
  have heq := tendsto_nhds_unique ht_lhs ht_rhs'
  rw [heq]
  congr 1
  refine Finset.sum_bij (fun p _ ↦ p + 2) ?_ ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_range] at hp; rw [Finset.mem_Icc]; omega
  · intro p₁ _ p₂ _ h; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨j - 2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro p hp; rw [Finset.mem_range] at hp
    have hsub : m + 3 - (p + 2) = m + 1 - p := by omega
    rw [hsub]

/-- **Euler's depth-two linear reduction formula** (in `mzvSubalgebra`): for every $n \ge 3$,
$$2\,\zeta^*(1, n - 1) + \zeta^*(n)
  = n\,\zeta^*(n) - \sum_{j=2}^{n-2} \zeta^*(j)\,\zeta^*(n - j).$$ -/
theorem two_mul_harmonicRegList_one_sub_one_add {n : ℕ} (hn : 3 ≤ n) :
    2 * harmonicRegList [1, n - 1] + harmonicRegList [n] =
      (n : mzvSubalgebra) * harmonicRegList [n] -
        ∑ j ∈ Finset.Icc 2 (n - 2), harmonicRegList [j] * harmonicRegList [n - j] := by
  apply Subtype.ext
  change mzvSubalgebra.val (2 * harmonicRegList [1, n - 1] + harmonicRegList [n]) =
    mzvSubalgebra.val ((n : mzvSubalgebra) * harmonicRegList [n] -
      ∑ j ∈ Finset.Icc 2 (n - 2), harmonicRegList [j] * harmonicRegList [n - j])
  simp only [map_add, map_sub, map_mul, map_ofNat, map_natCast, map_sum, Subalgebra.coe_val]
  have h1 : (harmonicRegList [1, n - 1] : ℝ) = mzv [1, n - 1] :=
    coe_harmonicRegList_of_admissible
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> omega)
      (fun _ ↦ by simpa using (by omega : 2 ≤ n - 1))
  have h2 : (harmonicRegList [n] : ℝ) = mzv [n] :=
    coe_harmonicRegList_of_admissible
      (fun c hc ↦ by simp only [List.mem_singleton] at hc; subst hc; omega)
      (fun _ ↦ by simpa using (by omega : 2 ≤ n))
  rw [h1, h2, two_mul_mzv_one_sub_one_add_mzv hn]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [coe_harmonicRegList_of_admissible
        (fun c hc ↦ by simp only [List.mem_singleton] at hc; subst hc; omega)
        (fun _ ↦ by simpa using hj.1),
      coe_harmonicRegList_of_admissible
        (fun c hc ↦ by simp only [List.mem_singleton] at hc; subst hc; omega)
        (fun _ ↦ by simpa using (by omega : 2 ≤ n - j))]

end EulerDepthTwo

end MultipleZeta
