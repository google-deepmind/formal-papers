module

public import PaperLib.RepresentationTheory.Symmetric.Branching
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Multi-Partitions, Lagrange–Vandermonde Box Isolation, and Inductive Raising-Operator Spanning

This module develops the combinatorics of $r$-partitions
(`MultiPartition r := Fin r → YoungDiagram`), the Lagrange–Vandermonde box-isolation theorem over
arbitrary fields, and the inductive raising-operator spanning and dual lowering-operator separation
theorems on $r$-partition-indexed vector spaces.

## Main declarations

- `MultiPartition`, `MultiPartition.size`, `MultiPartition.empty`, `MultiPartition.size_empty`,
  `MultiPartition.size_eq_zero_iff`, `MultiPartition.HasSingleBoxAdd`,
  `MultiPartition.HasSingleBoxAdd.size_eq_succ`, `MultiPartition.singleBoxExtensions`,
  `MultiPartition.mem_singleBoxExtensions_iff`, `MultiPartition.finite_singleBoxExtensions`,
  `MultiPartition.boxWeight`
- `MultiPartition.lagrangeIsolationPoly`, `MultiPartition.mem_span_positivePowerSum_of_inj_ne_zero`:
  Lagrange interpolation with zero constant term isolating each individual vector $v_{i_0}$ from
  positive power sums $\sum_j w_j^m v_j$ ($1 \le m \le |\iota|$).
- `MultiPartition.raisingWord`, `MultiPartition.loweringWord`,
  `MultiPartition.mem_span_raisingWord_of_singleBoxAdd`,
  `MultiPartition.eq_of_forall_loweringWord_eq`: inductive spanning of degree-$d$ subspaces by
  positive-mode raising words and dual uniqueness under adjoint lowering words with nondegenerate
  bilinear pairings.
- `MultiPartition.exists_singleBoxAdd_r2_d2`: concrete nontrivial witness for $r = 2$, $d = 2$
  with distinct nonzero box weights and explicit degree-2 basis isolation.
-/

@[expose] public section

open scoped BigOperators Polynomial

/-- An $r$-partition is an $r$-tuple of Young diagrams $\boldsymbol{\lambda} : \mathrm{Fin}\, r
\to \mathrm{YoungDiagram}$. -/
abbrev MultiPartition (r : ℕ) := Fin r → YoungDiagram

namespace MultiPartition

/-- Decidable equality on `YoungDiagram` via its underlying finite set of cells. -/
instance instDecidableEqYoungDiagram : DecidableEq YoungDiagram :=
  fun a b ↦ decidable_of_iff (a.cells = b.cells) ⟨YoungDiagram.ext, fun h ↦ h ▸ rfl⟩

/-! ### Basic Operations and Single-Box Additions on $r$-Partitions -/

section Combinatorics

/-- Total size $|\boldsymbol{\lambda}| = \sum_{i=0}^{r-1} |\lambda_i|$ of an $r$-partition. -/
def size {r : ℕ} (lam : MultiPartition r) : ℕ := ∑ i : Fin r, (lam i).card

/-- Definitional equality for `MultiPartition.size`. -/
lemma size_def {r : ℕ} (lam : MultiPartition r) : size lam = ∑ i : Fin r, (lam i).card := rfl

/-- The empty $r$-partition $\emptyset_r = (\bot, \dots, \bot)$. -/
def empty (r : ℕ) : MultiPartition r := fun _ ↦ ⊥

/-- Definitional equality for `MultiPartition.empty`. -/
lemma empty_def (r : ℕ) : empty r = fun _ ↦ (⊥ : YoungDiagram) := rfl

/-- Component evaluation of `MultiPartition.empty`. -/
@[simp, grind =]
lemma empty_apply (r : ℕ) (i : Fin r) : empty r i = ⊥ := rfl

/-- The empty $r$-partition has size $0$. -/
@[simp, grind =]
theorem size_empty (r : ℕ) : size (empty r) = 0 := by
  simp [size_def]

/-- An $r$-partition has size $0$ if and only if it is `MultiPartition.empty r`. -/
theorem size_eq_zero_iff {r : ℕ} {lam : MultiPartition r} : size lam = 0 ↔ lam = empty r := by
  rw [size_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext i
    have hcard : (lam i).cells.card = 0 := h i (Finset.mem_univ i)
    rw [Finset.card_eq_zero] at hcard
    exact YoungDiagram.ext hcard
  · rintro rfl i _
    simp

/-- Adding a single box to component `i` of $\boldsymbol{\mu}$ at cell `c`. -/
def addBox {r : ℕ} (mu : MultiPartition r) (i : Fin r) (c : ℕ × ℕ) : MultiPartition r :=
  Function.update mu i ((mu i).addCell c)

/-- Definitional equality for `MultiPartition.addBox`. -/
lemma addBox_def {r : ℕ} (mu : MultiPartition r) (i : Fin r) (c : ℕ × ℕ) :
    addBox mu i c = Function.update mu i ((mu i).addCell c) := rfl

/-- Evaluation of `MultiPartition.addBox` at the updated component. -/
@[simp, grind =]
lemma addBox_same {r : ℕ} (mu : MultiPartition r) (i : Fin r) (c : ℕ × ℕ) :
    addBox mu i c i = (mu i).addCell c := by
  simp [addBox_def]

/-- Evaluation of `MultiPartition.addBox` at any other component. -/
@[simp, grind =]
lemma addBox_ne {r : ℕ} (mu : MultiPartition r) {i j : Fin r} (hij : j ≠ i) (c : ℕ × ℕ) :
    addBox mu i c j = mu j := by
  simp [addBox_def, hij]

/-- Single-box addition relation $\boldsymbol{\mu} \subset_1 \boldsymbol{\lambda}$: there is a
unique component $i \in \mathrm{Fin}\, r$ where $\mu_i < \lambda_i$ and
$|\lambda_i| = |\mu_i| + 1$, while $\lambda_j = \mu_j$ for all $j \neq i$. -/
def HasSingleBoxAdd {r : ℕ} (mu lam : MultiPartition r) : Prop :=
  ∃ i : Fin r, mu i < lam i ∧ (lam i).card = (mu i).card + 1 ∧ ∀ j ≠ i, lam j = mu j

/-- Unfolded characterization of `MultiPartition.HasSingleBoxAdd`. -/
@[simp, grind =]
lemma hasSingleBoxAdd_iff {r : ℕ} {mu lam : MultiPartition r} :
    HasSingleBoxAdd mu lam ↔
      ∃ i : Fin r, mu i < lam i ∧ (lam i).card = (mu i).card + 1 ∧ ∀ j ≠ i, lam j = mu j :=
  Iff.rfl

/-- Uniqueness of the modified component in `MultiPartition.HasSingleBoxAdd`. -/
theorem HasSingleBoxAdd.component_unique {r : ℕ} {mu lam : MultiPartition r}
    {i₁ i₂ : Fin r} (h₁ : mu i₁ < lam i₁) (h₂ : ∀ j ≠ i₂, lam j = mu j) : i₁ = i₂ := by
  by_contra hne
  exact (ne_of_lt h₁).symm (h₂ i₁ hne)

/-- If `HasSingleBoxAdd mu lam`, then $|\boldsymbol{\lambda}| = |\boldsymbol{\mu}| + 1$. -/
theorem HasSingleBoxAdd.size_eq_succ {r : ℕ} {mu lam : MultiPartition r}
    (h : HasSingleBoxAdd mu lam) : size lam = size mu + 1 := by
  rcases h with ⟨i, _, hcard, hrest⟩
  rw [size_def, size_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hcard]
  have hsum : ∑ j ∈ Finset.univ.erase i, (lam j).card =
      ∑ j ∈ Finset.univ.erase i, (mu j).card :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hrest j (Finset.ne_of_mem_erase hj)]
  rw [hsum]
  omega

/-- Adding an addable cell in component $i$ produces a `HasSingleBoxAdd` extension. -/
theorem hasSingleBoxAdd_addBox {r : ℕ} {mu : MultiPartition r} {i : Fin r} {c : ℕ × ℕ}
    (hc : (mu i).IsAddable c) : HasSingleBoxAdd mu (addBox mu i c) := by
  refine ⟨i, ?_, ?_, fun j hj ↦ addBox_ne mu hj c⟩
  · rw [addBox_same]
    refine lt_of_le_of_ne (YoungDiagram.le_addCell (mu i) c) fun heq ↦ ?_
    exact hc.notMem (heq ▸ YoungDiagram.mem_addCell_self (mu i) c)
  · rw [addBox_same, hc.card_addCell]

/-- Characterization of `HasSingleBoxAdd mu lam` in terms of a unique component $i$ and unique
addable cell $c \in \mathcal{A}(\mu_i)$ with $\boldsymbol{\lambda} = \mathrm{addBox}\,\mu\,i\,c$. -/
theorem hasSingleBoxAdd_iff_exists_addable {r : ℕ} {mu lam : MultiPartition r} :
    HasSingleBoxAdd mu lam ↔
      ∃ (i : Fin r) (c : ℕ × ℕ), c ∈ (mu i).addables ∧ lam = addBox mu i c := by
  constructor
  · rintro ⟨i, hlt, hcard, hrest⟩
    obtain ⟨c, ⟨hc, hlam_i⟩, _⟩ :=
      (YoungDiagram.le_iff_existsUnique_addable_addCell hcard).mp hlt.le
    refine ⟨i, c, hc, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; rw [addBox_same, hlam_i]
    · rw [addBox_ne mu hji c, hrest j hji]
  · rintro ⟨i, c, hc, rfl⟩
    exact hasSingleBoxAdd_addBox (YoungDiagram.mem_addables.mp hc)

/-- Finite set of all single-box extensions of an $r$-partition $\boldsymbol{\mu}$. -/
def singleBoxExtensions {r : ℕ} (mu : MultiPartition r) : Finset (MultiPartition r) :=
  Finset.univ.biUnion fun i : Fin r ↦ (mu i).addables.image (addBox mu i)

/-- Definitional equality for `MultiPartition.singleBoxExtensions`. -/
lemma singleBoxExtensions_def {r : ℕ} (mu : MultiPartition r) :
    singleBoxExtensions mu =
      Finset.univ.biUnion fun i : Fin r ↦ (mu i).addables.image (addBox mu i) := rfl

/-- Membership in `MultiPartition.singleBoxExtensions mu` is equivalent to
`MultiPartition.HasSingleBoxAdd mu lam`. -/
@[simp, grind =]
theorem mem_singleBoxExtensions_iff {r : ℕ} {mu lam : MultiPartition r} :
    lam ∈ singleBoxExtensions mu ↔ HasSingleBoxAdd mu lam := by
  simp only [singleBoxExtensions_def, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, hasSingleBoxAdd_iff_exists_addable, eq_comm]

/-- The set of single-box extensions of any $r$-partition $\boldsymbol{\mu}$ is finite. -/
theorem finite_singleBoxExtensions {r : ℕ} (mu : MultiPartition r) :
    Set.Finite {lam : MultiPartition r | HasSingleBoxAdd mu lam} :=
  (singleBoxExtensions mu).finite_toSet.subset fun _ hlam ↦ mem_singleBoxExtensions_iff.mpr hlam

/-- Every $r$-partition of positive size is obtained by adding a single box to some smaller
$r$-partition. -/
theorem exists_hasSingleBoxAdd_of_size_pos {r : ℕ} {lam : MultiPartition r} (hpos : 0 < size lam) :
    ∃ mu : MultiPartition r, HasSingleBoxAdd mu lam := by
  have hex : ∃ i : Fin r, 0 < (lam i).card := by
    by_contra h
    push Not at h
    have h0 : size lam = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (h i)
    omega
  rcases hex with ⟨i, hi⟩
  obtain ⟨c, hc⟩ := YoungDiagram.corners_nonempty hi
  have hcorner : (lam i).IsCorner c := YoungDiagram.mem_corners.mp hc
  let mu : MultiPartition r := Function.update lam i ((lam i).erase c)
  refine ⟨mu, i, ?_, ?_, fun j hj ↦ (Function.update_of_ne hj _ lam).symm⟩
  · have hmui : mu i = (lam i).erase c := Function.update_self i _ lam
    rw [hmui]
    refine lt_of_le_of_ne (YoungDiagram.erase_le (lam i) c) fun heq ↦ ?_
    exact YoungDiagram.notMem_erase (heq ▸ hcorner.mem)
  · have hmui : mu i = (lam i).erase c := Function.update_self i _ lam
    rw [hmui, hcorner.card_erase]

/-- Non-vacuity witness for `MultiPartition.HasSingleBoxAdd` at $r = 2$. -/
lemma exists_hasSingleBoxAdd : ∃ mu lam : MultiPartition 2, HasSingleBoxAdd mu lam :=
  ⟨empty 2, addBox (empty 2) 0 (0, 0),
    hasSingleBoxAdd_addBox (by simpa using YoungDiagram.isAddable_zero_rowLen ⊥)⟩

/-- Non-tautology witness for `MultiPartition.HasSingleBoxAdd` at $r = 2$. -/
lemma exists_not_hasSingleBoxAdd : ∃ mu lam : MultiPartition 2, ¬ HasSingleBoxAdd mu lam :=
  ⟨empty 2, empty 2, fun h ↦ by have hs := h.size_eq_succ; simp at hs⟩

/-- Box weight $\chi_{(i, (x, y))} = u_i q_1^x q_2^y$ of a cell $c = (x, y)$ in component $i$
over any commutative semiring $F$. -/
def boxWeight {F : Type*} [CommSemiring F] {r : ℕ} (u : Fin r → F) (q₁ q₂ : F) (i : Fin r)
    (c : ℕ × ℕ) : F :=
  u i * q₁ ^ c.1 * q₂ ^ c.2

/-- Definitional equality for `MultiPartition.boxWeight`. -/
lemma boxWeight_def {F : Type*} [CommSemiring F] {r : ℕ} (u : Fin r → F) (q₁ q₂ : F) (i : Fin r)
    (c : ℕ × ℕ) : boxWeight u q₁ q₂ i c = u i * q₁ ^ c.1 * q₂ ^ c.2 := rfl

/-- At the origin cell $(0, 0)$, the box weight is $u_i$. -/
@[simp, grind =]
lemma boxWeight_zero {F : Type*} [CommSemiring F] {r : ℕ} (u : Fin r → F) (q₁ q₂ : F)
    (i : Fin r) : boxWeight u q₁ q₂ i (0, 0) = u i := by
  simp [boxWeight_def]

end Combinatorics

/-! ### Lagrange–Vandermonde Box-Isolation Theorem -/

section LagrangeIsolation

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Zero-constant-term Lagrange isolation polynomial
$P_{i_0}(X) = w_{i_0}^{-1} \cdot X \cdot L_{i_0}(X) \in F[X]$, satisfying
$P_{i_0}(0) = 0$, $P_{i_0}(w_{i_0}) = 1$, $P_{i_0}(w_j) = 0$ for $j \neq i_0$, and
$\deg P_{i_0} \le |s|$. -/
noncomputable def lagrangeIsolationPoly {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → F)
    (i₀ : ι) : F[X] :=
  Polynomial.C (w i₀)⁻¹ * Polynomial.X * Lagrange.basis s w i₀

/-- Definitional equality for `MultiPartition.lagrangeIsolationPoly`. -/
lemma lagrangeIsolationPoly_def {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → F)
    (i₀ : ι) :
    lagrangeIsolationPoly s w i₀ = Polynomial.C (w i₀)⁻¹ * Polynomial.X * Lagrange.basis s w i₀ :=
  rfl

/-- Constant term vanishing: `(lagrangeIsolationPoly s w i₀).coeff 0 = 0`. -/
@[simp, grind =]
theorem coeff_zero_lagrangeIsolationPoly {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → F)
    (i₀ : ι) : (lagrangeIsolationPoly s w i₀).coeff 0 = 0 := by
  rw [lagrangeIsolationPoly_def, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
    mul_zero]

/-- Evaluation at the distinguished node $w_{i_0}$ gives $1$ when $w$ is injective on $s$ and
$w_{i_0} \neq 0$. -/
theorem eval_lagrangeIsolationPoly_self {ι : Type*} [DecidableEq ι] {s : Finset ι} {w : ι → F}
    {i₀ : ι} (hw : Set.InjOn w s) (hi₀ : i₀ ∈ s) (hw0 : w i₀ ≠ 0) :
    (lagrangeIsolationPoly s w i₀).eval (w i₀) = 1 := by
  rw [lagrangeIsolationPoly_def, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Lagrange.eval_basis_self hw hi₀, inv_mul_cancel₀ hw0, one_mul]

/-- Evaluation at every other node $w_j$ ($j \in s$, $j \neq i_0$) vanishes. -/
theorem eval_lagrangeIsolationPoly_of_ne {ι : Type*} [DecidableEq ι] {s : Finset ι} {w : ι → F}
    {i₀ j : ι} (hij : i₀ ≠ j) (hj : j ∈ s) :
    (lagrangeIsolationPoly s w i₀).eval (w j) = 0 := by
  rw [lagrangeIsolationPoly_def, Polynomial.eval_mul, Lagrange.eval_basis_of_ne hij hj, mul_zero]

/-- Degree bound: `(lagrangeIsolationPoly s w i₀).natDegree ≤ s.card`. -/
theorem natDegree_lagrangeIsolationPoly_le {ι : Type*} [DecidableEq ι] {s : Finset ι} {w : ι → F}
    {i₀ : ι} (hw : Set.InjOn w s) (hi₀ : i₀ ∈ s) :
    (lagrangeIsolationPoly s w i₀).natDegree ≤ s.card := by
  rw [lagrangeIsolationPoly_def, mul_assoc]
  have h1 : (Polynomial.C (w i₀)⁻¹ * (Polynomial.X * Lagrange.basis s w i₀)).natDegree ≤
      (Polynomial.X * Lagrange.basis s w i₀).natDegree := Polynomial.natDegree_C_mul_le _ _
  have h2 : (Polynomial.X * Lagrange.basis s w i₀).natDegree ≤
      Polynomial.X.natDegree + (Lagrange.basis s w i₀).natDegree :=
    Polynomial.natDegree_mul_le
  have h3 : (Lagrange.basis s w i₀).natDegree = s.card - 1 := Lagrange.natDegree_basis hw hi₀
  have hpos : 1 ≤ s.card := Finset.one_le_card.mpr ⟨i₀, hi₀⟩
  rw [Polynomial.natDegree_X, h3] at h2
  omega

/-- **Lagrange–Vandermonde Box-Isolation Theorem**: over any field $F$, given a finite type $\iota$,
injective nonzero weights $w : \iota \to F$, and vectors $v : \iota \to V$, every individual vector
$v_{i_0}$ is an $F$-linear combination of the positive power sums
$\sum_{j : \iota} w_j^m \cdot v_j$ for $1 \le m \le |\iota|$. -/
theorem mem_span_positivePowerSum_of_inj_ne_zero {ι : Type*} [Fintype ι] {w : ι → F}
    (hw_inj : Function.Injective w) (hw_ne : ∀ j : ι, w j ≠ 0) (v : ι → V) (i₀ : ι) :
    v i₀ ∈ Submodule.span F
      {x : V | ∃ m ∈ Finset.Icc 1 (Fintype.card ι), x = ∑ j : ι, (w j) ^ m • v j} := by
  classical
  let P : F[X] := lagrangeIsolationPoly Finset.univ w i₀
  have hdeg : P.natDegree ≤ Fintype.card ι :=
    natDegree_lagrangeIsolationPoly_le (hw_inj.injOn) (Finset.mem_univ i₀)
  have hcoeff0 : P.coeff 0 = 0 := coeff_zero_lagrangeIsolationPoly Finset.univ w i₀
  have heval : ∀ j : ι,
      (∑ m ∈ Finset.Icc 1 (Fintype.card ι), P.coeff m * (w j) ^ m) =
        if j = i₀ then 1 else 0 := by
    intro j
    have hsum :
        (∑ m ∈ Finset.Icc 1 (Fintype.card ι), P.coeff m * (w j) ^ m) =
          ∑ m ∈ Finset.range (Fintype.card ι + 1), P.coeff m * (w j) ^ m := by
      have hsplit : Finset.range (Fintype.card ι + 1) =
          insert 0 (Finset.Icc 1 (Fintype.card ι)) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), hcoeff0, zero_mul, zero_add]
    rw [hsum, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    by_cases hji : j = i₀
    · subst hji
      simp only [↓reduceIte, P]
      exact eval_lagrangeIsolationPoly_self (hw_inj.injOn) (Finset.mem_univ j) (hw_ne j)
    · simp only [hji, ↓reduceIte, P]
      exact eval_lagrangeIsolationPoly_of_ne (Ne.symm hji) (Finset.mem_univ j)
  have hcomb :
      ∑ m ∈ Finset.Icc 1 (Fintype.card ι), P.coeff m • (∑ j : ι, (w j) ^ m • v j) = v i₀ := by
    calc
      ∑ m ∈ Finset.Icc 1 (Fintype.card ι), P.coeff m • (∑ j : ι, (w j) ^ m • v j) =
          ∑ m ∈ Finset.Icc 1 (Fintype.card ι), ∑ j : ι, (P.coeff m * (w j) ^ m) • v j := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
      _ = ∑ j : ι, (∑ m ∈ Finset.Icc 1 (Fintype.card ι), P.coeff m * (w j) ^ m) • v j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul.symm
      _ = ∑ j : ι, (if j = i₀ then (1 : F) else 0) • v j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [heval j]
      _ = v i₀ := by simp
  rw [← hcomb]
  refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨m, hm, rfl⟩

end LagrangeIsolation

/-! ### Inductive Raising-Operator Spanning and Dual Lowering-Operator Separation -/

section InductiveSpanning

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Iterated raising word $T_{m_1} \circ \dots \circ T_{m_d}$ for a list of modes
$l = [m_1, \dots, m_d]$. -/
def raisingWord (T : ℕ → Module.End F V) : List ℕ → Module.End F V
  | [] => LinearMap.id
  | m :: ms => (T m).comp (raisingWord T ms)

/-- Definitional equality for `MultiPartition.raisingWord` on the empty list. -/
@[simp, grind =]
lemma raisingWord_nil (T : ℕ → Module.End F V) : raisingWord T [] = LinearMap.id := rfl

/-- Definitional equality for `MultiPartition.raisingWord` on cons. -/
@[simp, grind =]
lemma raisingWord_cons (T : ℕ → Module.End F V) (m : ℕ) (ms : List ℕ) :
    raisingWord T (m :: ms) = (T m).comp (raisingWord T ms) := rfl

/-- Iterated integer-mode lowering word $S_{m_1} \circ \dots \circ S_{m_d}$ for a list of
integer modes $l = [m_1, \dots, m_d]$. -/
def loweringWord (S : ℤ → Module.End F V) : List ℤ → Module.End F V
  | [] => LinearMap.id
  | m :: ms => (S m).comp (loweringWord S ms)

/-- Definitional equality for `MultiPartition.loweringWord` on the empty list. -/
@[simp, grind =]
lemma loweringWord_nil (S : ℤ → Module.End F V) : loweringWord S [] = LinearMap.id := rfl

/-- Definitional equality for `MultiPartition.loweringWord` on cons. -/
@[simp, grind =]
lemma loweringWord_cons (S : ℤ → Module.End F V) (m : ℤ) (ms : List ℤ) :
    loweringWord S (m :: ms) = (S m).comp (loweringWord S ms) := rfl

/-- **Inductive Raising-Operator Spanning Theorem**: suppose `T : ℕ → Module.End F V` acts on
`MultiPartition r`-indexed vectors `b : MultiPartition r → V` by
$T_m(b_{\boldsymbol{\mu}}) = \sum_{\boldsymbol{\lambda} \in \mathrm{Ext}_1(\boldsymbol{\mu})}
w(\boldsymbol{\mu}, \boldsymbol{\lambda})^m \tau(\boldsymbol{\mu}, \boldsymbol{\lambda})
b_{\boldsymbol{\lambda}}$, where for every $\boldsymbol{\mu}$, the single-box weights
$\boldsymbol{\lambda} \mapsto w(\boldsymbol{\mu}, \boldsymbol{\lambda})$ are pairwise distinct and
nonzero on `singleBoxExtensions mu`, and the transition coefficients
$\tau(\boldsymbol{\mu}, \boldsymbol{\lambda})$ are nonzero. Then for every $r$-partition
$\boldsymbol{\lambda}$ of size $d$, $b_{\boldsymbol{\lambda}}$ lies in the $F$-linear span of
length-$d$ raising words $T_{m_1} \cdots T_{m_d}(b_{\emptyset_r})$ with all $m_i \ge 1$. -/
theorem mem_span_raisingWord_of_singleBoxAdd {r : ℕ} (T : ℕ → Module.End F V)
    (b : MultiPartition r → V) (w τ : MultiPartition r → MultiPartition r → F)
    (hT : ∀ (m : ℕ) (mu : MultiPartition r), 1 ≤ m →
      T m (b mu) = ∑ lam ∈ singleBoxExtensions mu, (w mu lam) ^ m • τ mu lam • b lam)
    (hw_inj : ∀ mu : MultiPartition r, Set.InjOn (w mu) (singleBoxExtensions mu))
    (hw_ne : ∀ (mu lam : MultiPartition r), HasSingleBoxAdd mu lam → w mu lam ≠ 0)
    (hτ_ne : ∀ (mu lam : MultiPartition r), HasSingleBoxAdd mu lam → τ mu lam ≠ 0) :
    ∀ (d : ℕ) (lam : MultiPartition r), size lam = d →
      b lam ∈ Submodule.span F
        {x : V | ∃ l : List ℕ, l.length = d ∧ (∀ m ∈ l, 1 ≤ m) ∧
          x = raisingWord T l (b (empty r))} := by
  intro d
  induction d with
  | zero =>
    intro lam hlam
    have hemp : lam = empty r := size_eq_zero_iff.mp hlam
    subst hemp
    exact Submodule.subset_span ⟨[], rfl, fun _ hm ↦ absurd hm List.not_mem_nil, rfl⟩
  | succ d ih =>
    intro lam hlam
    obtain ⟨mu, hadd⟩ := exists_hasSingleBoxAdd_of_size_pos (by omega : 0 < size lam)
    have hmu_size : size mu = d := by have := hadd.size_eq_succ; omega
    have hmu_mem := ih mu hmu_size
    let S_d := Submodule.span F
      {x : V | ∃ l : List ℕ, l.length = d ∧ (∀ m ∈ l, 1 ≤ m) ∧
        x = raisingWord T l (b (empty r))}
    let S_succ := Submodule.span F
      {x : V | ∃ l : List ℕ, l.length = d + 1 ∧ (∀ m ∈ l, 1 ≤ m) ∧
        x = raisingWord T l (b (empty r))}
    have hTm_maps : ∀ m : ℕ, 1 ≤ m → ∀ v ∈ S_d, T m v ∈ S_succ := by
      intro m hm v hv
      refine Submodule.span_induction (p := fun y _ ↦ T m y ∈ S_succ) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨l, hlen, hpos, rfl⟩
        refine Submodule.subset_span ⟨m :: l, by simp [hlen], ?_, rfl⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hkl
        · exact hm
        · exact hpos k hkl
      · rw [map_zero]; exact S_succ.zero_mem
      · intro x y _ _ hx hy; rw [map_add]; exact S_succ.add_mem hx hy
      · intro a x _ hx; rw [map_smul]; exact S_succ.smul_mem a hx
    let ι := {ν : MultiPartition r // ν ∈ singleBoxExtensions mu}
    let w' : ι → F := fun ν ↦ w mu ν.val
    let v' : ι → V := fun ν ↦ τ mu ν.val • b ν.val
    have hw'_inj : Function.Injective w' :=
        fun a b hab ↦ Subtype.ext (hw_inj mu a.property b.property hab)
    have hw'_ne : ∀ ν : ι, w' ν ≠ 0 :=
        fun ν ↦ hw_ne mu ν.val (mem_singleBoxExtensions_iff.mp ν.property)
    have hlam_mem : lam ∈ singleBoxExtensions mu := mem_singleBoxExtensions_iff.mpr hadd
    have hiso := mem_span_positivePowerSum_of_inj_ne_zero hw'_inj hw'_ne v' ⟨lam, hlam_mem⟩
    have hspan_le :
        Submodule.span F
            {x : V | ∃ m ∈ Finset.Icc 1 (Fintype.card ι), x = ∑ j : ι, (w' j) ^ m • v' j} ≤
          S_succ := by
      rw [Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hsum_eq : (∑ j : ι, (w' j) ^ m • v' j) = T m (b mu) := by
        rw [hT m mu hm1]
        exact Finset.sum_coe_sort (singleBoxExtensions mu) fun ν ↦ (w mu ν) ^ m • τ mu ν • b ν
      rw [hsum_eq]
      exact hTm_maps m hm1 (b mu) hmu_mem
    have hτb : τ mu lam • b lam ∈ S_succ := hspan_le hiso
    have hinv : (τ mu lam)⁻¹ • (τ mu lam • b lam) ∈ S_succ := S_succ.smul_mem _ hτb
    rwa [smul_smul, inv_mul_cancel₀ (hτ_ne mu lam hadd), one_smul] at hinv

/-- Adjointness of iterated lowering and raising words: if `S m` is adjoint to a scalar multiple
`c m • T (m + r).toNat` for all $m > -r$, then `loweringWord S [m₁, ..., m_d]` is adjoint to a
scalar multiple of `raisingWord T [(m_d + r).toNat, ..., (m₁ + r).toNat]`. -/
theorem pairing_loweringWord_eq_smul_raisingWord {r : ℕ}
    (B : LinearMap.BilinForm F V) (S : ℤ → Module.End F V) (T : ℕ → Module.End F V)
    (c : ℤ → F)
    (hadj : ∀ (m : ℤ), -(r : ℤ) < m → ∀ x y : V,
      B (S m x) y = c m * B x (T (m + (r : ℤ)).toNat y)) :
    ∀ (l : List ℤ), (∀ m ∈ l, -(r : ℤ) < m) → ∀ x y : V,
      B (loweringWord S l x) y =
        (l.map c).prod * B x (raisingWord T (l.reverse.map fun m ↦ (m + (r : ℤ)).toNat) y) := by
  intro l
  induction l with
  | nil => intro _ x y; simp
  | cons m ms ih =>
    intro hgt x y
    have hm : -(r : ℤ) < m := hgt m List.mem_cons_self
    have hms : ∀ k ∈ ms, -(r : ℤ) < k := fun k hk ↦ hgt k (List.mem_cons_of_mem m hk)
    have hrev :
        raisingWord T (((m :: ms).reverse).map fun k ↦ (k + (r : ℤ)).toNat) y =
          raisingWord T (ms.reverse.map fun k ↦ (k + (r : ℤ)).toNat)
            (T (m + (r : ℤ)).toNat y) := by
      rw [List.reverse_cons, List.map_append, List.map_singleton]
      generalize ms.reverse.map (fun k ↦ (k + (r : ℤ)).toNat) = l'
      induction l' with
      | nil => simp
      | cons a as iha => simp [iha]
    rw [loweringWord_cons, LinearMap.comp_apply, hadj m hm, ih hms, List.map_cons, List.prod_cons,
      hrev, mul_assoc]

/-- **Dual Lowering-Operator Separation Theorem**: under a nondegenerate bilinear pairing
`B : LinearMap.BilinForm F V`, if the degree-$d$ subspace $W_d \le V$ is spanned by
$\{b_{\boldsymbol{\lambda}} \mid |\boldsymbol{\lambda}| = d\}$, the raising operators $T_m$
($m \ge 1$) satisfy the single-box addition formula with injective nonzero weights and nonzero
transition coefficients, and the lowering operators $S_m$ ($m > -r$) are adjoint to nonzero scalar
multiples $c_m \cdot T_{m + r}$, then any vector $\gamma \in W_d$ is uniquely determined by the
collection $\{S_{m_1} \cdots S_{m_d}(\gamma) \mid m_i > -r\}$. -/
theorem eq_of_forall_loweringWord_eq {r d : ℕ} (b : MultiPartition r → V)
    (B : LinearMap.BilinForm F V)
    (hB : ∀ x ∈ Submodule.span F {v : V | ∃ lam : MultiPartition r, size lam = d ∧ v = b lam},
      (∀ y ∈ Submodule.span F {v : V | ∃ lam : MultiPartition r, size lam = d ∧ v = b lam},
        B x y = 0) → x = 0)
    (S : ℤ → Module.End F V) (T : ℕ → Module.End F V) (c : ℤ → F)
    (w τ : MultiPartition r → MultiPartition r → F)
    (hT : ∀ (m : ℕ) (mu : MultiPartition r), 1 ≤ m →
      T m (b mu) = ∑ lam ∈ singleBoxExtensions mu, (w mu lam) ^ m • τ mu lam • b lam)
    (hw_inj : ∀ mu : MultiPartition r, Set.InjOn (w mu) (singleBoxExtensions mu))
    (hw_ne : ∀ (mu lam : MultiPartition r), HasSingleBoxAdd mu lam → w mu lam ≠ 0)
    (hτ_ne : ∀ (mu lam : MultiPartition r), HasSingleBoxAdd mu lam → τ mu lam ≠ 0)
    (hc_ne : ∀ m : ℤ, -(r : ℤ) < m → c m ≠ 0)
    (hadj : ∀ (m : ℤ), -(r : ℤ) < m → ∀ x y : V,
      B (S m x) y = c m * B x (T (m + (r : ℤ)).toNat y))
    {γ₁ γ₂ : V}
    (hγ₁ : γ₁ ∈ Submodule.span F {v : V | ∃ lam : MultiPartition r, size lam = d ∧ v = b lam})
    (hγ₂ : γ₂ ∈ Submodule.span F {v : V | ∃ lam : MultiPartition r, size lam = d ∧ v = b lam})
    (heq : ∀ l : List ℤ, l.length = d → (∀ m ∈ l, -(r : ℤ) < m) →
      loweringWord S l γ₁ = loweringWord S l γ₂) :
    γ₁ = γ₂ := by
  let W := Submodule.span F {v : V | ∃ lam : MultiPartition r, size lam = d ∧ v = b lam}
  have hdiff_mem : γ₁ - γ₂ ∈ W := W.sub_mem hγ₁ hγ₂
  suffices hzero : γ₁ - γ₂ = 0 from sub_eq_zero.mp hzero
  refine hB (γ₁ - γ₂) hdiff_mem fun y hy ↦ ?_
  have hword_zero : ∀ l : List ℕ, l.length = d → (∀ m ∈ l, 1 ≤ m) →
      B (γ₁ - γ₂) (raisingWord T l (b (empty r))) = 0 := by
    intro l hlen hpos
    let l' : List ℤ := l.reverse.map (fun m : ℕ ↦ (m : ℤ) - (r : ℤ))
    have hl'_len : l'.length = d := by simp [l', hlen]
    have hl'_gt : ∀ m ∈ l', -(r : ℤ) < m := by
      intro m hm
      rcases List.mem_map.mp hm with ⟨k, hk, rfl⟩
      have hk1 : 1 ≤ k := hpos k (List.mem_reverse.mp hk)
      omega
    have hlow : loweringWord S l' (γ₁ - γ₂) = 0 := by
      rw [map_sub, heq l' hl'_len hl'_gt, sub_self]
    have hmap : (l'.reverse.map fun m : ℤ ↦ (m + (r : ℤ)).toNat) = l := by
      dsimp only [l']
      rw [← List.map_reverse, List.reverse_reverse, List.map_map]
      refine List.map_id'' (fun k ↦ ?_) l
      dsimp only [Function.comp_apply]
      omega
    have hpair := pairing_loweringWord_eq_smul_raisingWord B S T c hadj l' hl'_gt
      (γ₁ - γ₂) (b (empty r))
    rw [hlow, LinearMap.map_zero₂, hmap] at hpair
    have hprod_ne : (l'.map c).prod ≠ 0 := by
      intro hprod
      rcases List.mem_map.mp (List.prod_eq_zero_iff.mp hprod) with ⟨m, hm, hcm⟩
      exact hc_ne m (hl'_gt m hm) hcm
    exact (mul_eq_zero.mp hpair.symm).resolve_left hprod_ne
  have hspan_W : W ≤ Submodule.span F
      {x : V | ∃ l : List ℕ, l.length = d ∧ (∀ m ∈ l, 1 ≤ m) ∧
        x = raisingWord T l (b (empty r))} := by
    rw [Submodule.span_le]
    rintro _ ⟨lam, hlam, rfl⟩
    exact mem_span_raisingWord_of_singleBoxAdd T b w τ hT hw_inj hw_ne hτ_ne d lam hlam
  refine Submodule.span_induction (p := fun z _ ↦ B (γ₁ - γ₂) z = 0) ?_ ?_ ?_ ?_ (hspan_W hy)
  · rintro _ ⟨l, hlen, hpos, rfl⟩; exact hword_zero l hlen hpos
  · exact map_zero (B (γ₁ - γ₂))
  · intro x₁ x₂ _ _ hx₁ hx₂; rw [map_add, hx₁, hx₂, add_zero]
  · intro a x _ hx; rw [map_smul, hx, smul_zero]

end InductiveSpanning

/-! ### Concrete Nontrivial Witness ($r = 2$, $d = 2$) -/

section Witness

/-- Concrete nontrivial witness at $r = 2$, $d = 2$: the empty $2$-partition extends in one box
to `μ₁ = addBox (empty 2) 0 (0, 0)` of size $1$, which extends in one box to
`λ₂ = addBox μ₁ 1 (0, 0)` of size $2$ with three distinct single-box extensions of `μ₁` whose box
weights `boxWeight ![1, 100] 2 3` are pairwise distinct and nonzero over $\mathbb{Q}$, and
Lagrange isolation recovers the basis vector `Pi.single λ₂ 1` from positive power sums. -/
theorem exists_singleBoxAdd_r2_d2 :
    ∃ (mu lam : MultiPartition 2),
      size mu = 1 ∧ size lam = 2 ∧ HasSingleBoxAdd (empty 2) mu ∧ HasSingleBoxAdd mu lam ∧
        (singleBoxExtensions mu).card = 3 ∧
        (Pi.single lam (1 : ℚ) : MultiPartition 2 → ℚ) ∈
          Submodule.span ℚ
            {x : MultiPartition 2 → ℚ |
              ∃ m ∈ Finset.Icc 1 (singleBoxExtensions mu).card,
                x = ∑ ν ∈ singleBoxExtensions mu,
                  (if ν = addBox mu 0 (0, 1) then (2 : ℚ)
                    else if ν = addBox mu 0 (1, 0) then 3
                    else 100) ^ m • (Pi.single ν (1 : ℚ) : MultiPartition 2 → ℚ)} := by
  let mu : MultiPartition 2 := addBox (empty 2) 0 (0, 0)
  let lam : MultiPartition 2 := addBox mu 1 (0, 0)
  have hadd0 : HasSingleBoxAdd (empty 2) mu :=
    hasSingleBoxAdd_addBox (by simpa using YoungDiagram.isAddable_zero_rowLen ⊥)
  have hmu_size : size mu = 1 := by rw [hadd0.size_eq_succ, size_empty]
  have hadd1 : HasSingleBoxAdd mu lam := by
    refine hasSingleBoxAdd_addBox ?_
    dsimp only [mu]
    rw [addBox_ne (empty 2) (by decide : (1 : Fin 2) ≠ 0) (0, 0), empty_apply]
    simpa using YoungDiagram.isAddable_zero_rowLen ⊥
  have hlam_size : size lam = 2 := by rw [hadd1.size_eq_succ, hmu_size]
  have haddables0 : (mu 0).addables = {(0, 1), (1, 0)} := by
    ext ⟨a, b⟩
    simp only [YoungDiagram.mem_addables, YoungDiagram.isAddable_def, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    have hmem : ∀ x : ℕ × ℕ, x ∈ mu 0 ↔ x = (0, 0) := fun x ↦ by
      have ha0 : (⊥ : YoungDiagram).IsAddable (0, 0) := by
        simpa using YoungDiagram.isAddable_zero_rowLen ⊥
      change x ∈ (⊥ : YoungDiagram).addCell (0, 0) ↔ x = (0, 0)
      rw [ha0.mem_addCell_iff]; simp
    simp only [hmem]
    constructor
    · rintro ⟨hne, hlt⟩
      by_cases ha : a = 0
      · subst ha
        have hb : b ≠ 0 := fun h0 ↦ hne (Prod.ext rfl h0)
        have h0 := hlt (0, b - 1) (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, by omega⟩))
        have hb1 : b - 1 = 0 := congrArg Prod.snd h0
        left; exact ⟨rfl, by omega⟩
      · have h0 := hlt (a - 1, b) (Prod.lt_iff.mpr (Or.inl ⟨by omega, le_rfl⟩))
        have ha1 : a - 1 = 0 := congrArg Prod.fst h0
        have hb0 : b = 0 := congrArg Prod.snd h0
        right; exact ⟨by omega, hb0⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨by decide, fun d hd ↦ ?_⟩
        rcases d with ⟨x, y⟩
        rcases Prod.lt_iff.mp hd with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> dsimp only at hx hy <;>
          exact Prod.ext (by omega) (by omega)
      · refine ⟨by decide, fun d hd ↦ ?_⟩
        rcases d with ⟨x, y⟩
        rcases Prod.lt_iff.mp hd with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> dsimp only at hx hy <;>
          exact Prod.ext (by omega) (by omega)
  have haddables1 : (mu 1).addables = {(0, 0)} := by
    ext ⟨a, b⟩
    have hmu1 : mu 1 = ⊥ := addBox_ne (empty 2) (by decide : (1 : Fin 2) ≠ 0) (0, 0)
    rw [hmu1]
    simp only [YoungDiagram.mem_addables, YoungDiagram.isAddable_def, Finset.mem_singleton,
      Prod.mk.injEq, YoungDiagram.notMem_bot, not_false_eq_true, true_and]
    constructor
    · intro hlt; by_contra hne
      exact hlt (0, 0) (lt_of_le_of_ne ⟨Nat.zero_le a, Nat.zero_le b⟩
        fun h ↦ hne (Prod.mk.inj h.symm))
    · rintro ⟨rfl, rfl⟩ d hd
      rcases d with ⟨x, y⟩
      rcases Prod.le_def.mp hd.le with ⟨hx, hy⟩; dsimp only at hx hy
      exact hd.ne (Prod.ext (by omega) (by omega))
  let ν₁ : MultiPartition 2 := addBox mu 0 (0, 1)
  let ν₂ : MultiPartition 2 := addBox mu 0 (1, 0)
  have hext : singleBoxExtensions mu = {ν₁, ν₂, lam} := by
    ext x
    simp only [singleBoxExtensions_def, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, c, hc, rfl⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [haddables0] at hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · left; rfl
        · right; left; rfl
      · obtain rfl : j = 0 := Subsingleton.elim j 0
        have h1 : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
        rw [h1, haddables1] at hc
        simp only [Finset.mem_singleton] at hc
        rcases hc with rfl
        right; right; rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, (0, 1), haddables0 ▸ by simp, rfl⟩
      · exact ⟨0, (1, 0), haddables0 ▸ by simp, rfl⟩
      · exact ⟨1, (0, 0), haddables1 ▸ by simp, rfl⟩
  have h12 : ν₁ ≠ ν₂ := fun h ↦ by
    have h0 := congrFun h 0
    have hmem : (0, 1) ∈ ν₁ 0 := by
      dsimp only [ν₁]; rw [addBox_same]; exact YoungDiagram.mem_addCell_self (mu 0) (0, 1)
    rw [h0] at hmem
    have ha10 : (mu 0).IsAddable (1, 0) :=
      YoungDiagram.mem_addables.mp (haddables0 ▸ by simp)
    dsimp only [ν₂] at hmem
    rw [addBox_same, ha10.mem_addCell_iff] at hmem
    rcases hmem with hmem | hmem
    · have ha01 : (mu 0).IsAddable (0, 1) :=
        YoungDiagram.mem_addables.mp (haddables0 ▸ by simp)
      exact ha01.notMem hmem
    · exact absurd hmem (by decide)
  have h1l : ν₁ ≠ lam := fun h ↦ by
    have h1 := congrFun h 1
    have hmem : (0, 0) ∈ lam 1 := by
      dsimp only [lam]; rw [addBox_same]; exact YoungDiagram.mem_addCell_self (mu 1) (0, 0)
    rw [← h1] at hmem
    dsimp only [ν₁, mu] at hmem
    rw [addBox_ne _ (by decide : (1 : Fin 2) ≠ 0) (0, 1),
      addBox_ne (empty 2) (by decide : (1 : Fin 2) ≠ 0) (0, 0), empty_apply] at hmem
    exact YoungDiagram.notMem_bot (0, 0) hmem
  have h2l : ν₂ ≠ lam := fun h ↦ by
    have h1 := congrFun h 1
    have hmem : (0, 0) ∈ lam 1 := by
      dsimp only [lam]; rw [addBox_same]; exact YoungDiagram.mem_addCell_self (mu 1) (0, 0)
    rw [← h1] at hmem
    dsimp only [ν₂, mu] at hmem
    rw [addBox_ne _ (by decide : (1 : Fin 2) ≠ 0) (1, 0),
      addBox_ne (empty 2) (by decide : (1 : Fin 2) ≠ 0) (0, 0), empty_apply] at hmem
    exact YoungDiagram.notMem_bot (0, 0) hmem
  have hcard : (singleBoxExtensions mu).card = 3 := by
    rw [hext, Finset.card_insert_of_notMem (by simp [h12, h1l]),
      Finset.card_insert_of_notMem (by simp [h2l]), Finset.card_singleton]
  refine ⟨mu, lam, hmu_size, hlam_size, hadd0, hadd1, hcard, ?_⟩
  let ι := {ν : MultiPartition 2 // ν ∈ singleBoxExtensions mu}
  let w : ι → ℚ := fun ν ↦ if ν.val = ν₁ then 2 else if ν.val = ν₂ then 3 else 100
  have hw_inj : Function.Injective w := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    rw [hext] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp [w, h12.symm, h1l.symm, h2l.symm] at hab ⊢
  have hw_ne : ∀ j : ι, w j ≠ 0 := fun j ↦ by dsimp [w]; split_ifs <;> norm_num
  have hiso := mem_span_positivePowerSum_of_inj_ne_zero hw_inj hw_ne
    (fun j : ι ↦ (Pi.single j.val (1 : ℚ) : MultiPartition 2 → ℚ))
    ⟨lam, mem_singleBoxExtensions_iff.mpr hadd1⟩
  have hcard_eq : Fintype.card ι = (singleBoxExtensions mu).card := Fintype.card_coe _
  rw [hcard_eq] at hiso
  convert hiso using 3
  ext x
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, (Finset.sum_coe_sort (singleBoxExtensions mu) fun ν ↦
      (if ν = ν₁ then (2 : ℚ) else if ν = ν₂ then 3 else 100) ^ m •
        (Pi.single ν (1 : ℚ) : MultiPartition 2 → ℚ)).symm⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, Finset.sum_coe_sort (singleBoxExtensions mu) fun ν ↦
      (if ν = ν₁ then (2 : ℚ) else if ν = ν₂ then 3 else 100) ^ m •
        (Pi.single ν (1 : ℚ) : MultiPartition 2 → ℚ)⟩

end Witness

end MultiPartition
