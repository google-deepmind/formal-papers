module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Nonexpansive
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Block-2 Sorting Networks, Euclidean Chains, and Lipschitz Universal Approximation

This module develops block-2 sorting activations, Euclidean feedforward neural network chains
(`NeuralNetwork.EuclidMidChain`, `NeuralNetwork.EuclidNN`), allowable activation dictionaries,
the Lipschitz lattice Stone–Weierstrass theorem, and universal approximation of $1$-Lipschitz
scalar functions on compact subsets of real normed spaces:

- `NeuralNetwork.groupSort2` and `NeuralNetwork.lipschitzWith_one_groupSort2`: the $1$-Lipschitz
  block-2 sorting activation mapping $(x_{2q}, x_{2q+1}) \mapsto (\max(x_{2q}, x_{2q+1}),
  \min(x_{2q}, x_{2q+1}))$ on $\mathbb{R}^{2p}$.
- `NeuralNetwork.concatEuclid`, `NeuralNetwork.leftEuclid`, `NeuralNetwork.rightEuclid`, and
  `NeuralNetwork.blockProdAct`: block-concatenation and direct-sum activation operators.
- `NeuralNetwork.ActivationDict`, `NeuralNetwork.InBlockClosure`,
  `NeuralNetwork.IsAllowableActivationDict`, `NeuralNetwork.InStandardSortDict`, and
  `NeuralNetwork.standardSortDict`: activation dictionaries containing the identity and block-2
  sorting operators, together with their block-diagonal direct-sum closure.
- `NeuralNetwork.EuclidMidChain` and `NeuralNetwork.EuclidNN`: feedforward neural networks with
  real normed input space and Euclidean hidden/output spaces, equipped with depth padding
  (`padBy`), linear pre/post-composition (`precompCLM`, `postcompCLM`), parallel concatenation
  (`parallel₂`, `parallelFin`, `weightedSum`), and `HilbertNN` embedding (`toHilbertNN`).
- `NeuralNetwork.InNNClass`, `NeuralNetwork.InScalarNNClass`, `NeuralNetwork.InScalarNNClass.max`,
  and `NeuralNetwork.InScalarNNClass.min`: classes $\mathcal{N}_{\mathcal{F}}(U, U')$ for
  subsets $U \subseteq \mathbb{R}^K$, $U' \subseteq \mathbb{R}^{K'}$, and
  $\mathcal{N}_{\mathcal{F}}(V, \mathbb{R})$ of nonexpansive networks and their lattice closure.
- `NeuralNetwork.IsFunctionLattice`, `NeuralNetwork.dense_of_isFunctionLattice_of_twoPoint`, and
  `NeuralNetwork.exists_inScalarNNClass_approx_compact`: Lipschitz lattice Stone–Weierstrass
  theorem and uniform approximation of $1$-Lipschitz scalar functions on compact sets by
  $\mathcal{N}_{\mathcal{F}}(V, \mathbb{R})$.

## Main declarations

- `NeuralNetwork.groupSort2`, `NeuralNetwork.lipschitzWith_one_groupSort2`
- `NeuralNetwork.concatEuclid`, `NeuralNetwork.leftEuclid`, `NeuralNetwork.rightEuclid`,
  `NeuralNetwork.blockProdAct`
- `NeuralNetwork.ActivationDict`, `NeuralNetwork.InBlockClosure`,
  `NeuralNetwork.IsAllowableActivationDict`, `NeuralNetwork.InStandardSortDict`,
  `NeuralNetwork.standardSortDict`, `NeuralNetwork.isAllowableActivationDict_standardSortDict`
- `NeuralNetwork.EuclidMidChain`, `NeuralNetwork.EuclidNN`, `NeuralNetwork.EuclidNN.eval`,
  `NeuralNetwork.EuclidNN.evalScalar`, `NeuralNetwork.EuclidNN.precompCLM`,
  `NeuralNetwork.EuclidNN.postcompCLM`, `NeuralNetwork.EuclidNN.padBy`,
  `NeuralNetwork.EuclidNN.parallel₂`, `NeuralNetwork.EuclidNN.parallelFin`,
  `NeuralNetwork.EuclidNN.weightedSum`, `NeuralNetwork.EuclidNN.toHilbertNN`
- `NeuralNetwork.InNNClass`, `NeuralNetwork.InScalarNNClass`,
  `NeuralNetwork.InScalarNNClass.max`, `NeuralNetwork.InScalarNNClass.min`
- `NeuralNetwork.IsFunctionLattice`, `NeuralNetwork.dense_of_isFunctionLattice_of_twoPoint`,
  `NeuralNetwork.exists_inScalarNNClass_approx_compact`

## References

* Jean-Christophe Pesquet, Audrey Repetti, Matthieu Terris, Yves Wiaux, *Learning Maximally
  Monotone Operators for Image Recovery*, arXiv:2012.13247 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace NeuralNetwork

/-! ### Block-2 Sorting, Concatenation, and Allowable Activation Dictionaries -/

section SortingAndDictionaries

/-- Block-2 sorting operator on $\mathbb{R}^{2p}$ mapping each adjacent pair
$(x_{2q}, x_{2q+1})$ to $(\max(x_{2q}, x_{2q+1}), \min(x_{2q}, x_{2q+1}))$. -/
def groupSort2 (p : ℕ) (x : EuclideanSpace ℝ (Fin (2 * p))) :
    EuclideanSpace ℝ (Fin (2 * p)) :=
  WithLp.toLp 2 fun idx : Fin (2 * p) ↦
    let q := idx.val / 2
    have h0 : 2 * q < 2 * p := by omega
    have h1 : 2 * q + 1 < 2 * p := by omega
    if idx.val % 2 = 0 then max (x ⟨2 * q, h0⟩) (x ⟨2 * q + 1, h1⟩)
    else min (x ⟨2 * q, h0⟩) (x ⟨2 * q + 1, h1⟩)

@[simp]
theorem groupSort2_even (p : ℕ) (x : EuclideanSpace ℝ (Fin (2 * p))) (q : Fin p) :
    groupSort2 p x ⟨2 * q.val, by omega⟩ =
      max (x ⟨2 * q.val, by omega⟩) (x ⟨2 * q.val + 1, by omega⟩) := by
  have heven : (2 * q.val) % 2 = 0 := by omega
  have hdiv : (2 * q.val) / 2 = q.val := by omega
  simp [groupSort2, heven, hdiv]

@[simp]
theorem groupSort2_odd (p : ℕ) (x : EuclideanSpace ℝ (Fin (2 * p))) (q : Fin p) :
    groupSort2 p x ⟨2 * q.val + 1, by omega⟩ =
      min (x ⟨2 * q.val, by omega⟩) (x ⟨2 * q.val + 1, by omega⟩) := by
  have hdiv : (2 * q.val + 1) / 2 = q.val := by omega
  simp only [groupSort2, PiLp.toLp_apply, hdiv]
  split_ifs with h
  · omega
  · rfl

private lemma pair_max_min_sq_le (a b c d : ℝ) :
    (max a b - max c d) ^ 2 + (min a b - min c d) ^ 2 ≤ (a - c) ^ 2 + (b - d) ^ 2 := by
  have hsum : (max a b - max c d) + (min a b - min c d) = (a - c) + (b - d) := by
    linarith [max_add_min a b, max_add_min c d]
  have hdiff : |(max a b - max c d) - (min a b - min c d)| ≤ |(a - c) - (b - d)| := by
    rw [show (max a b - max c d) - (min a b - min c d) = (max a b - min a b) - (max c d - min c d)
      by ring, max_sub_min_eq_abs, max_sub_min_eq_abs, abs_sub_comm b a, abs_sub_comm d c,
      show (a - c) - (b - d) = (a - b) - (c - d) by ring]
    exact abs_abs_sub_abs_le (a - b) (c - d)
  have hdiff_sq : ((max a b - max c d) - (min a b - min c d)) ^ 2 ≤ ((a - c) - (b - d)) ^ 2 := by
    rw [← sq_abs ((max a b - max c d) - (min a b - min c d)), ← sq_abs ((a - c) - (b - d))]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hid1 : 2 * ((max a b - max c d) ^ 2 + (min a b - min c d) ^ 2) =
      ((max a b - max c d) + (min a b - min c d)) ^ 2 +
        ((max a b - max c d) - (min a b - min c d)) ^ 2 := by
    ring
  have hid2 : 2 * ((a - c) ^ 2 + (b - d) ^ 2) =
      ((a - c) + (b - d)) ^ 2 + ((a - c) - (b - d)) ^ 2 := by
    ring
  have hsum_sq : (max a b - max c d + (min a b - min c d)) ^ 2 = (a - c + (b - d)) ^ 2 := by
    rw [hsum]
  linarith [hdiff_sq, hid1, hid2, hsum_sq]

/-- `groupSort2 p` is $1$-Lipschitz on `EuclideanSpace ℝ (Fin (2 * p))`. -/
theorem lipschitzWith_one_groupSort2 (p : ℕ) : LipschitzWith 1 (groupSort2 p) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hpair : ∀ (n : ℕ) (f : Fin (2 * n) → ℝ),
      ∑ idx : Fin (2 * n), f idx =
        ∑ q : Fin n, (f ⟨2 * q.val, by omega⟩ + f ⟨2 * q.val + 1, by omega⟩) := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have hsplit : ∑ idx : Fin (2 * (n + 1)), f idx =
          (∑ idx : Fin (2 * n), f ⟨idx.val, by omega⟩) +
            (f ⟨2 * n, by omega⟩ + f ⟨2 * n + 1, by omega⟩) := by
        let f' : Fin (2 * n + 1 + 1) → ℝ := fun idx ↦ f ⟨idx.val, by omega⟩
        have hcongr : ∑ idx : Fin (2 * (n + 1)), f idx =
            ∑ idx : Fin (2 * n + 1 + 1), f' idx := by
          refine Finset.sum_bij (fun idx _ ↦ ⟨idx.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun a b _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        rw [hcongr, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [f', add_assoc]
        congr 1
      rw [hsplit, ih (fun idx ↦ f ⟨idx.val, by omega⟩)]
      rfl
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [hpair p, hpair p]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [groupSort2_even, groupSort2_even, groupSort2_odd, groupSort2_odd]
  exact pair_max_min_sq_le _ _ _ _

/-- Concatenate two vectors `x₁ : EuclideanSpace ℝ (Fin d₁)` and `x₂ : EuclideanSpace ℝ (Fin d₂)`
into `EuclideanSpace ℝ (Fin (d₁ + d₂))`. -/
def concatEuclid {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  WithLp.toLp 2 (Fin.append x₁ x₂)

@[simp]
theorem concatEuclid_left {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) (i : Fin d₁) :
    concatEuclid x₁ x₂ (Fin.castAdd d₂ i) = x₁ i := by
  simp [concatEuclid]

@[simp]
theorem concatEuclid_right {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) (j : Fin d₂) :
    concatEuclid x₁ x₂ (Fin.natAdd d₁ j) = x₂ j := by
  simp [concatEuclid]

/-- Extract the left block `Fin d₁` from `EuclideanSpace ℝ (Fin (d₁ + d₂))`. -/
def leftEuclid {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    EuclideanSpace ℝ (Fin d₁) :=
  WithLp.toLp 2 fun i ↦ x (Fin.castAdd d₂ i)

/-- Extract the right block `Fin d₂` from `EuclideanSpace ℝ (Fin (d₁ + d₂))`. -/
def rightEuclid {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    EuclideanSpace ℝ (Fin d₂) :=
  WithLp.toLp 2 fun j ↦ x (Fin.natAdd d₁ j)

@[simp]
theorem leftEuclid_concatEuclid {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    leftEuclid (concatEuclid x₁ x₂) = x₁ := by
  ext i
  simp [leftEuclid]

@[simp]
theorem rightEuclid_concatEuclid {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    rightEuclid (concatEuclid x₁ x₂) = x₂ := by
  ext j
  simp [rightEuclid]

@[simp]
theorem concatEuclid_leftEuclid_rightEuclid {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    concatEuclid (leftEuclid x) (rightEuclid x) = x := by
  ext idx
  induction idx using Fin.addCases with
  | left i => simp [leftEuclid]
  | right j => simp [rightEuclid]

@[simp]
theorem concatEuclid_add {d₁ d₂ : ℕ} (x₁ y₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    concatEuclid x₁ x₂ + concatEuclid y₁ y₂ = concatEuclid (x₁ + y₁) (x₂ + y₂) := by
  ext idx
  induction idx using Fin.addCases with
  | left i => simp
  | right j => simp

/-- Direct-sum (block-diagonal) combination of two Euclidean activation operators $R_1$ and $R_2$.
-/
def blockProdAct {d₁ d₂ : ℕ}
    (R₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (R₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) : EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  concatEuclid (R₁ (leftEuclid x)) (R₂ (rightEuclid x))

@[simp]
theorem blockProdAct_concatEuclid {d₁ d₂ : ℕ}
    (R₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (R₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    blockProdAct R₁ R₂ (concatEuclid x₁ x₂) = concatEuclid (R₁ x₁) (R₂ x₂) := by
  simp [blockProdAct]

/-- A dictionary $\mathcal{F}$ of allowable activation operators indexed by Euclidean dimension $d$.
-/
abbrev ActivationDict : Type :=
  ∀ d : ℕ, Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- Block-diagonal direct-sum closure of an activation dictionary $\mathcal{F}$: an activation
operator on $\mathbb{R}^d$ belongs to `InBlockClosure F d` if it lies in $\mathcal{F}_d$ or is
built from `InBlockClosure F` via parallel block-diagonal combinations `blockProdAct`. -/
inductive InBlockClosure (F : ActivationDict) :
    ∀ d : ℕ, (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) → Prop
  | of_mem {d : ℕ} {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
      R ∈ F d → InBlockClosure F d R
  | prod {d₁ d₂ : ℕ} {R₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
      {R₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)} :
      InBlockClosure F d₁ R₁ → InBlockClosure F d₂ R₂ →
      InBlockClosure F (d₁ + d₂) (blockProdAct R₁ R₂)

/-- Assumption that an activation dictionary $\mathcal{F}$ contains the identity operator in every
dimension and the block-2 sorting operator in every even dimension. -/
structure IsAllowableActivationDict (F : ActivationDict) : Prop where
  /-- The identity operator belongs to $\mathcal{F}$ in every dimension. -/
  id_mem : ∀ d : ℕ, id ∈ F d
  /-- The sorting operator performed on blocks of size 2 belongs to $\mathcal{F}$. -/
  block2Sort_mem : ∀ p : ℕ, groupSort2 p ∈ F (2 * p)

/-- Inductive predicate generating the minimal allowable activation dictionary `{id, groupSort2}`.
-/
inductive InStandardSortDict :
    ∀ d : ℕ, (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) → Prop
  | id (d : ℕ) : InStandardSortDict d id
  | block2Sort (p : ℕ) : InStandardSortDict (2 * p) (groupSort2 p)

/-- The concrete standard sorting activation dictionary generated by `{id, groupSort2}`. -/
def standardSortDict : ActivationDict :=
  fun d ↦ {R | InStandardSortDict d R}

/-- `standardSortDict` satisfies `IsAllowableActivationDict`. -/
theorem isAllowableActivationDict_standardSortDict : IsAllowableActivationDict standardSortDict :=
  ⟨InStandardSortDict.id, InStandardSortDict.block2Sort⟩

end SortingAndDictionaries

/-! ### Euclidean Feedforward Neural Networks and Combinators -/

section EuclidFeedforward

/-- Chain of Euclidean hidden/output layers mapping
$\mathbb{R}^{d_1} \to \cdots \to \mathbb{R}^{d_2}$. -/
inductive EuclidMidChain : ℕ → ℕ → Type
  | nil (d : ℕ) : EuclidMidChain d d
  | cons {d₁ d₂ d₃ : ℕ}
      (weight : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
      (bias : EuclideanSpace ℝ (Fin d₂))
      (act : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
      (rest : EuclidMidChain d₂ d₃) : EuclidMidChain d₁ d₃

namespace EuclidMidChain

/-- Number of layers in a `EuclidMidChain`. -/
def length {d₁ d₂ : ℕ} : EuclidMidChain d₁ d₂ → ℕ
  | nil _ => 0
  | cons _ _ _ rest => rest.length + 1

/-- Evaluate a `EuclidMidChain` on `x : EuclideanSpace ℝ (Fin d₁)`. -/
def eval {d₁ d₂ : ℕ} : EuclidMidChain d₁ d₂ → EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)
  | nil _, x => x
  | cons W b R rest, x => rest.eval (R (W x + b))

@[simp, grind =]
theorem eval_nil {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (nil d).eval x = x :=
  rfl

@[simp, grind =]
theorem eval_cons {d₁ d₂ d₃ : ℕ}
    (W : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (b : EuclideanSpace ℝ (Fin d₂))
    (act : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (rest : EuclidMidChain d₂ d₃) (x : EuclideanSpace ℝ (Fin d₁)) :
    (cons W b act rest).eval x = rest.eval (act (W x + b)) :=
  rfl

/-- Every activation in a `EuclidMidChain` belongs to the block-diagonal closure of dictionary `F`.
-/
def UsesDict (F : ActivationDict) {d₁ d₂ : ℕ} : EuclidMidChain d₁ d₂ → Prop
  | nil _ => True
  | cons _ _ R rest => InBlockClosure F _ R ∧ rest.UsesDict F

/-- Append a single trailing layer to a `EuclidMidChain`. -/
def appendLayer {d₁ d₂ d₃ : ℕ} :
    EuclidMidChain d₁ d₂ →
    (EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₃)) →
    EuclideanSpace ℝ (Fin d₃) →
    (EuclideanSpace ℝ (Fin d₃) → EuclideanSpace ℝ (Fin d₃)) →
    EuclidMidChain d₁ d₃
  | nil _, W, b, R => cons W b R (nil _)
  | cons W₁ b₁ R₁ rest, W, b, R => cons W₁ b₁ R₁ (rest.appendLayer W b R)

@[simp]
theorem length_appendLayer {d₁ d₂ d₃ : ℕ} (c : EuclidMidChain d₁ d₂)
    (W : EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₃))
    (b : EuclideanSpace ℝ (Fin d₃)) (R : EuclideanSpace ℝ (Fin d₃) → EuclideanSpace ℝ (Fin d₃)) :
    (c.appendLayer W b R).length = c.length + 1 := by
  induction c with
  | nil _ => rfl
  | cons _ _ _ rest ih => simp [appendLayer, length, ih]

@[simp]
theorem eval_appendLayer {d₁ d₂ d₃ : ℕ} (c : EuclidMidChain d₁ d₂)
    (W : EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₃))
    (b : EuclideanSpace ℝ (Fin d₃)) (R : EuclideanSpace ℝ (Fin d₃) → EuclideanSpace ℝ (Fin d₃))
    (x : EuclideanSpace ℝ (Fin d₁)) :
    (c.appendLayer W b R).eval x = R (W (c.eval x) + b) := by
  induction c with
  | nil _ => rfl
  | cons W₁ b₁ R₁ rest ih => exact ih W (R₁ (W₁ x + b₁))

theorem usesDict_appendLayer {F : ActivationDict} {d₁ d₂ d₃ : ℕ} (c : EuclidMidChain d₁ d₂)
    (W : EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₃))
    (b : EuclideanSpace ℝ (Fin d₃)) {R : EuclideanSpace ℝ (Fin d₃) → EuclideanSpace ℝ (Fin d₃)}
    (hc : c.UsesDict F) (hR : InBlockClosure F d₃ R) :
    (c.appendLayer W b R).UsesDict F := by
  induction c with
  | nil _ => exact ⟨hR, trivial⟩
  | cons _ _ _ rest ih => exact ⟨hc.1, ih W hc.2⟩

/-- Pad a `EuclidMidChain` by `k` trailing identity layers. -/
def padBy {d₁ d₂ : ℕ} : (k : ℕ) → EuclidMidChain d₁ d₂ → EuclidMidChain d₁ d₂
  | 0, c => c
  | k + 1, c => (c.padBy k).appendLayer (ContinuousLinearMap.id ℝ _) 0 id

@[simp]
theorem length_padBy {d₁ d₂ : ℕ} (k : ℕ) (c : EuclidMidChain d₁ d₂) :
    (c.padBy k).length = c.length + k := by
  induction k with
  | zero => simp [padBy]
  | succ k ih => simp [padBy, ih, add_assoc]

@[simp]
theorem eval_padBy {d₁ d₂ : ℕ} (k : ℕ) (c : EuclidMidChain d₁ d₂)
    (x : EuclideanSpace ℝ (Fin d₁)) :
    (c.padBy k).eval x = c.eval x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [padBy, ih]

theorem usesDict_padBy {F : ActivationDict} (hF : IsAllowableActivationDict F) {d₁ d₂ : ℕ}
    (k : ℕ) (c : EuclidMidChain d₁ d₂) (hc : c.UsesDict F) :
    (c.padBy k).UsesDict F := by
  induction k with
  | zero => exact hc
  | succ k ih => exact usesDict_appendLayer _ _ _ ih (InBlockClosure.of_mem (hF.id_mem d₂))

end EuclidMidChain

/-- Block-diagonal continuous linear operator on concatenated Euclidean spaces. -/
noncomputable def blockDiagCLM {a₁ b₁ a₂ b₂ : ℕ}
    (W₁ : EuclideanSpace ℝ (Fin a₁) →L[ℝ] EuclideanSpace ℝ (Fin b₁))
    (W₂ : EuclideanSpace ℝ (Fin a₂) →L[ℝ] EuclideanSpace ℝ (Fin b₂)) :
    EuclideanSpace ℝ (Fin (a₁ + a₂)) →L[ℝ] EuclideanSpace ℝ (Fin (b₁ + b₂)) :=
  { toFun := fun x ↦ concatEuclid (W₁ (leftEuclid x)) (W₂ (rightEuclid x))
    map_add' := fun x y ↦ by
      have hl : leftEuclid (x + y) = leftEuclid x + leftEuclid y := by ext; simp [leftEuclid]
      have hr : rightEuclid (x + y) = rightEuclid x + rightEuclid y := by ext; simp [rightEuclid]
      rw [hl, hr, map_add, map_add, concatEuclid_add]
    map_smul' := fun c x ↦ by
      have hl : leftEuclid (c • x) = c • leftEuclid x := by ext; simp [leftEuclid]
      have hr : rightEuclid (c • x) = c • rightEuclid x := by ext; simp [rightEuclid]
      rw [hl, hr, map_smul, map_smul]
      ext idx
      induction idx using Fin.addCases <;> simp
    cont := by
      have hleft : Continuous (leftEuclid (d₁ := a₁) (d₂ := a₂)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin a₁ ↦ ℝ)).comp
          (continuous_pi fun i ↦ (continuous_apply (Fin.castAdd a₂ i)).comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin (a₁ + a₂) ↦ ℝ)))
      have hright : Continuous (rightEuclid (d₁ := a₁) (d₂ := a₂)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin a₂ ↦ ℝ)).comp
          (continuous_pi fun j ↦ (continuous_apply (Fin.natAdd a₁ j)).comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin (a₁ + a₂) ↦ ℝ)))
      refine (PiLp.continuous_toLp 2 (fun _ : Fin (b₁ + b₂) ↦ ℝ)).comp (continuous_pi fun idx ↦ ?_)
      induction idx using Fin.addCases with
      | left i =>
        have h : Continuous fun a ↦ (W₁ (leftEuclid a)).ofLp i :=
          ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin b₁ ↦ ℝ))).comp
            (W₁.continuous.comp hleft)
        simpa [concatEuclid] using h
      | right j =>
        have h : Continuous fun a ↦ (W₂ (rightEuclid a)).ofLp j :=
          ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin b₂ ↦ ℝ))).comp
            (W₂.continuous.comp hright)
        simpa [concatEuclid] using h }

@[simp]
theorem blockDiagCLM_concatEuclid {a₁ b₁ a₂ b₂ : ℕ}
    (W₁ : EuclideanSpace ℝ (Fin a₁) →L[ℝ] EuclideanSpace ℝ (Fin b₁))
    (W₂ : EuclideanSpace ℝ (Fin a₂) →L[ℝ] EuclideanSpace ℝ (Fin b₂))
    (x₁ : EuclideanSpace ℝ (Fin a₁)) (x₂ : EuclideanSpace ℝ (Fin a₂)) :
    blockDiagCLM W₁ W₂ (concatEuclid x₁ x₂) = concatEuclid (W₁ x₁) (W₂ x₂) := by
  change concatEuclid (W₁ (leftEuclid (concatEuclid x₁ x₂)))
    (W₂ (rightEuclid (concatEuclid x₁ x₂))) = concatEuclid (W₁ x₁) (W₂ x₂)
  rw [leftEuclid_concatEuclid, rightEuclid_concatEuclid]

/-- Vertical pairing of two continuous linear operators sharing domain `E`. -/
noncomputable def pairCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b₁ b₂ : ℕ} (W₁ : E →L[ℝ] EuclideanSpace ℝ (Fin b₁))
    (W₂ : E →L[ℝ] EuclideanSpace ℝ (Fin b₂)) :
    E →L[ℝ] EuclideanSpace ℝ (Fin (b₁ + b₂)) :=
  { toFun := fun x ↦ concatEuclid (W₁ x) (W₂ x)
    map_add' := fun x y ↦ by rw [map_add, map_add, concatEuclid_add]
    map_smul' := fun c x ↦ by
      rw [map_smul, map_smul]
      ext idx
      induction idx using Fin.addCases <;> simp
    cont := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin (b₁ + b₂) ↦ ℝ)).comp (continuous_pi fun idx ↦ ?_)
      induction idx using Fin.addCases with
      | left i =>
        have h : Continuous fun a ↦ (W₁ a).ofLp i :=
          ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin b₁ ↦ ℝ))).comp
            W₁.continuous
        simpa [concatEuclid] using h
      | right j =>
        have h : Continuous fun a ↦ (W₂ a).ofLp j :=
          ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin b₂ ↦ ℝ))).comp
            W₂.continuous
        simpa [concatEuclid] using h }

@[simp]
theorem pairCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b₁ b₂ : ℕ} (W₁ : E →L[ℝ] EuclideanSpace ℝ (Fin b₁))
    (W₂ : E →L[ℝ] EuclideanSpace ℝ (Fin b₂)) (x : E) :
    pairCLM W₁ W₂ x = concatEuclid (W₁ x) (W₂ x) :=
  rfl

/-- Parallel product of two equal-length `EuclidMidChain`s. -/
noncomputable def EuclidMidChain.parallel₂ {a₁ b₁ a₂ b₂ : ℕ} :
    (c₁ : EuclidMidChain a₁ b₁) → (c₂ : EuclidMidChain a₂ b₂) → c₁.length = c₂.length →
    EuclidMidChain (a₁ + a₂) (b₁ + b₂)
  | .nil _, .nil _, _ => .nil _
  | .cons W₁ b₁' R₁ rest₁, .cons W₂ b₂' R₂ rest₂, hlen =>
      .cons (blockDiagCLM W₁ W₂) (concatEuclid b₁' b₂') (blockProdAct R₁ R₂)
        (EuclidMidChain.parallel₂ rest₁ rest₂ (by simp [EuclidMidChain.length] at hlen; omega))
  | .nil _, .cons _ _ _ _, hlen => by simp [EuclidMidChain.length] at hlen
  | .cons _ _ _ _, .nil _, hlen => by simp [EuclidMidChain.length] at hlen

theorem EuclidMidChain.eval_parallel₂ {a₁ b₁ a₂ b₂ : ℕ}
    (c₁ : EuclidMidChain a₁ b₁) (c₂ : EuclidMidChain a₂ b₂) (hlen : c₁.length = c₂.length)
    (x₁ : EuclideanSpace ℝ (Fin a₁)) (x₂ : EuclideanSpace ℝ (Fin a₂)) :
    (EuclidMidChain.parallel₂ c₁ c₂ hlen).eval (concatEuclid x₁ x₂) =
      concatEuclid (c₁.eval x₁) (c₂.eval x₂) := by
  induction c₁ generalizing a₂ b₂ with
  | nil _ =>
    cases c₂ with
    | nil _ => rfl
    | cons _ _ _ _ => simp [EuclidMidChain.length] at hlen
  | cons W₁ b₁' R₁ rest₁ ih =>
    cases c₂ with
    | nil _ => simp [EuclidMidChain.length] at hlen
    | cons W₂ b₂' R₂ rest₂ =>
      simp only [EuclidMidChain.parallel₂, EuclidMidChain.eval, blockDiagCLM_concatEuclid,
        concatEuclid_add, blockProdAct_concatEuclid]
      exact ih rest₂ _ _ _

theorem EuclidMidChain.usesDict_parallel₂ {F : ActivationDict} {a₁ b₁ a₂ b₂ : ℕ}
    (c₁ : EuclidMidChain a₁ b₁) (c₂ : EuclidMidChain a₂ b₂)
    (hlen : c₁.length = c₂.length) (hc₁ : c₁.UsesDict F) (hc₂ : c₂.UsesDict F) :
    (EuclidMidChain.parallel₂ c₁ c₂ hlen).UsesDict F := by
  induction c₁ generalizing a₂ b₂ with
  | nil _ =>
    cases c₂ with
    | nil _ => trivial
    | cons _ _ _ _ => simp [EuclidMidChain.length] at hlen
  | cons W₁ b₁' R₁ rest₁ ih =>
    cases c₂ with
    | nil _ => simp [EuclidMidChain.length] at hlen
    | cons W₂ b₂' R₂ rest₂ =>
      exact ⟨InBlockClosure.prod hc₁.1 hc₂.1, ih rest₂ _ hc₁.2 hc₂.2⟩

/-- Feedforward neural network with real normed input space `E` and Euclidean hidden and output
spaces ending at dimension `outDim`. -/
structure EuclidNN (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (outDim : ℕ) where
  /-- Width of the first layer output. -/
  hidDim : ℕ
  /-- First-layer bounded linear weight operator. -/
  inWeight : E →L[ℝ] EuclideanSpace ℝ (Fin hidDim)
  /-- First-layer bias vector. -/
  inBias : EuclideanSpace ℝ (Fin hidDim)
  /-- First-layer activation operator. -/
  inAct : EuclideanSpace ℝ (Fin hidDim) → EuclideanSpace ℝ (Fin hidDim)
  /-- Remaining Euclidean layers from `hidDim` to `outDim`. -/
  mid : EuclidMidChain hidDim outDim

namespace EuclidNN

section Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluate a `EuclidNN E outDim` at `x : E`. -/
def eval {outDim : ℕ} (Q : EuclidNN E outDim) (x : E) : EuclideanSpace ℝ (Fin outDim) :=
  Q.mid.eval (Q.inAct (Q.inWeight x + Q.inBias))

/-- Definitional unfolding of `EuclidNN.eval`. -/
theorem eval_def {outDim : ℕ} (Q : EuclidNN E outDim) (x : E) :
    Q.eval x = Q.mid.eval (Q.inAct (Q.inWeight x + Q.inBias)) :=
  rfl

/-- Scalar evaluation of a 1-output `EuclidNN E 1` at `x : E`. -/
def evalScalar (Q : EuclidNN E 1) (x : E) : ℝ :=
  Q.eval x 0

/-- Total number of layers in `Q`. -/
def depth {outDim : ℕ} (Q : EuclidNN E outDim) : ℕ :=
  Q.mid.length + 1

/-- Every activation in `Q` belongs to the block-diagonal closure of dictionary `F`. -/
def UsesDict (F : ActivationDict) {outDim : ℕ} (Q : EuclidNN E outDim) : Prop :=
  InBlockClosure F Q.hidDim Q.inAct ∧ Q.mid.UsesDict F

/-- Precompose `Q : EuclidNN E outDim` with a bounded linear operator `L : E₀ →L[ℝ] E`. -/
def precompCLM {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {outDim : ℕ}
    (Q : EuclidNN E outDim) (L : E₀ →L[ℝ] E) : EuclidNN E₀ outDim where
  hidDim := Q.hidDim
  inWeight := Q.inWeight.comp L
  inBias := Q.inBias
  inAct := Q.inAct
  mid := Q.mid

@[simp]
theorem eval_precompCLM {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {outDim : ℕ}
    (Q : EuclidNN E outDim) (L : E₀ →L[ℝ] E) (x : E₀) :
    (Q.precompCLM L).eval x = Q.eval (L x) :=
  rfl

@[simp]
theorem evalScalar_precompCLM {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (Q : EuclidNN E 1) (L : E₀ →L[ℝ] E) (x : E₀) :
    (Q.precompCLM L).evalScalar x = Q.evalScalar (L x) :=
  rfl

theorem usesDict_precompCLM {F : ActivationDict} {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] {outDim : ℕ} (Q : EuclidNN E outDim) (L : E₀ →L[ℝ] E)
    (hQ : Q.UsesDict F) :
    (Q.precompCLM L).UsesDict F :=
  hQ

/-- Append a trailing layer `(W, b, R)` to `Q : EuclidNN E d₁`. -/
def appendLayer {d₁ d₂ : ℕ} (Q : EuclidNN E d₁)
    (W : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (b : EuclideanSpace ℝ (Fin d₂))
    (R : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)) :
    EuclidNN E d₂ where
  hidDim := Q.hidDim
  inWeight := Q.inWeight
  inBias := Q.inBias
  inAct := Q.inAct
  mid := Q.mid.appendLayer W b R

@[simp]
theorem eval_appendLayer {d₁ d₂ : ℕ} (Q : EuclidNN E d₁)
    (W : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (b : EuclideanSpace ℝ (Fin d₂))
    (R : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)) (x : E) :
    (Q.appendLayer W b R).eval x = R (W (Q.eval x) + b) :=
  Q.mid.eval_appendLayer W b R _

theorem usesDict_appendLayer {F : ActivationDict} {d₁ d₂ : ℕ} (Q : EuclidNN E d₁)
    (W : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (b : EuclideanSpace ℝ (Fin d₂)) {R : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    (hQ : Q.UsesDict F) (hR : InBlockClosure F d₂ R) :
    (Q.appendLayer W b R).UsesDict F :=
  ⟨hQ.1, Q.mid.usesDict_appendLayer W b hQ.2 hR⟩

/-- Append a linear output layer `W : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)`. -/
def postcompCLM {d₁ d₂ : ℕ} (Q : EuclidNN E d₁)
    (W : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    EuclidNN E d₂ :=
  Q.appendLayer W 0 id

@[simp]
theorem eval_postcompCLM {d₁ d₂ : ℕ} (Q : EuclidNN E d₁)
    (W : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) (x : E) :
    (Q.postcompCLM W).eval x = W (Q.eval x) := by
  simp [postcompCLM, eval_appendLayer]

theorem usesDict_postcompCLM {F : ActivationDict} (hF : IsAllowableActivationDict F) {d₁ d₂ : ℕ}
    (Q : EuclidNN E d₁) (W : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (hQ : Q.UsesDict F) :
    (Q.postcompCLM W).UsesDict F :=
  Q.usesDict_appendLayer W 0 hQ (InBlockClosure.of_mem (hF.id_mem d₂))

/-- Pad `Q` by `k` trailing identity layers. -/
def padBy {outDim : ℕ} (k : ℕ) (Q : EuclidNN E outDim) : EuclidNN E outDim where
  hidDim := Q.hidDim
  inWeight := Q.inWeight
  inBias := Q.inBias
  inAct := Q.inAct
  mid := Q.mid.padBy k

@[simp]
theorem eval_padBy {outDim : ℕ} (k : ℕ) (Q : EuclidNN E outDim) (x : E) :
    (Q.padBy k).eval x = Q.eval x :=
  Q.mid.eval_padBy k _

theorem usesDict_padBy {F : ActivationDict} (hF : IsAllowableActivationDict F) {outDim : ℕ}
    (k : ℕ) (Q : EuclidNN E outDim) (hQ : Q.UsesDict F) :
    (Q.padBy k).UsesDict F :=
  ⟨hQ.1, Q.mid.usesDict_padBy hF k hQ.2⟩

/-- Parallel concatenation of `Q₁ : EuclidNN E d₁` and `Q₂ : EuclidNN E d₂` sharing input `x : E`.
-/
noncomputable def parallel₂ {d₁ d₂ : ℕ} (Q₁ : EuclidNN E d₁) (Q₂ : EuclidNN E d₂) :
    EuclidNN E (d₁ + d₂) :=
  let k₁ := max Q₁.mid.length Q₂.mid.length - Q₁.mid.length
  let k₂ := max Q₁.mid.length Q₂.mid.length - Q₂.mid.length
  let Q₁' := Q₁.padBy k₁
  let Q₂' := Q₂.padBy k₂
  { hidDim := Q₁'.hidDim + Q₂'.hidDim
    inWeight := pairCLM Q₁'.inWeight Q₂'.inWeight
    inBias := concatEuclid Q₁'.inBias Q₂'.inBias
    inAct := blockProdAct Q₁'.inAct Q₂'.inAct
    mid := EuclidMidChain.parallel₂ Q₁'.mid Q₂'.mid (by
      simp only [Q₁', Q₂', padBy, EuclidMidChain.length_padBy, k₁, k₂]
      omega) }

@[simp]
theorem eval_parallel₂ {d₁ d₂ : ℕ} (Q₁ : EuclidNN E d₁) (Q₂ : EuclidNN E d₂) (x : E) :
    (Q₁.parallel₂ Q₂).eval x = concatEuclid (Q₁.eval x) (Q₂.eval x) := by
  dsimp only [parallel₂, eval]
  rw [pairCLM_apply, concatEuclid_add, blockProdAct_concatEuclid, EuclidMidChain.eval_parallel₂]
  simp only [padBy, EuclidMidChain.eval_padBy]
  rfl

theorem usesDict_parallel₂ {F : ActivationDict} (hF : IsAllowableActivationDict F) {d₁ d₂ : ℕ}
    (Q₁ : EuclidNN E d₁) (Q₂ : EuclidNN E d₂) (hQ₁ : Q₁.UsesDict F) (hQ₂ : Q₂.UsesDict F) :
    (Q₁.parallel₂ Q₂).UsesDict F := by
  have hQ₁' := Q₁.usesDict_padBy hF (max Q₁.mid.length Q₂.mid.length - Q₁.mid.length) hQ₁
  have hQ₂' := Q₂.usesDict_padBy hF (max Q₁.mid.length Q₂.mid.length - Q₂.mid.length) hQ₂
  exact ⟨InBlockClosure.prod hQ₁'.1 hQ₂'.1,
    EuclidMidChain.usesDict_parallel₂ _ _ _ hQ₁'.2 hQ₂'.2⟩

/-- 1-layer constant network returning `c : EuclideanSpace ℝ (Fin d)`. -/
def constNet {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) : EuclidNN E d where
  hidDim := d
  inWeight := 0
  inBias := c
  inAct := id
  mid := .nil d

@[simp]
theorem eval_constNet {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (x : E) :
    (constNet (E := E) c).eval x = c :=
  zero_add c

theorem usesDict_constNet {F : ActivationDict} (hF : IsAllowableActivationDict F)
    {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    (constNet (E := E) c).UsesDict F :=
  ⟨InBlockClosure.of_mem (hF.id_mem d), trivial⟩

/-- 1-layer scalar affine network `x ↦ ℓ x + b`. -/
noncomputable def scalarAffineNet (ℓ : E →L[ℝ] ℝ) (b : ℝ) : EuclidNN E 1 where
  hidDim := 1
  inWeight :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ℓ x)
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun c x ↦ by ext; simp
      cont := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ ℓ.continuous) }
  inBias := WithLp.toLp 2 (fun _ : Fin 1 ↦ b)
  inAct := id
  mid := .nil 1

@[simp]
theorem evalScalar_scalarAffineNet (ℓ : E →L[ℝ] ℝ) (b : ℝ) (x : E) :
    (scalarAffineNet ℓ b).evalScalar x = ℓ x + b :=
  rfl

theorem usesDict_scalarAffineNet {F : ActivationDict} (hF : IsAllowableActivationDict F)
    (ℓ : E →L[ℝ] ℝ) (b : ℝ) :
    (scalarAffineNet ℓ b).UsesDict F :=
  ⟨InBlockClosure.of_mem (hF.id_mem 1), trivial⟩

/-- Parallel stack of `K` scalar networks `Q : Fin K → EuclidNN E 1` into a `K`-output network. -/
noncomputable def parallelFin : {K : ℕ} → (Q : Fin K → EuclidNN E 1) → EuclidNN E K
  | 0, _ => constNet 0
  | _ + 1, Q =>
      (parallelFin (fun i ↦ Q i.castSucc)).parallel₂ (Q (Fin.last _))

@[simp]
theorem eval_parallelFin {K : ℕ} (Q : Fin K → EuclidNN E 1) (x : E) (k : Fin K) :
    (parallelFin Q).eval x k = (Q k).evalScalar x := by
  induction K with
  | zero => exact Fin.elim0 k
  | succ K ih =>
    simp only [parallelFin, eval_parallel₂]
    induction k using Fin.lastCases with
    | cast i =>
      rw [show (i.castSucc : Fin (K + 1)) = Fin.castAdd 1 i from rfl, concatEuclid_left]
      exact ih (fun j ↦ Q j.castSucc) i
    | last =>
      rw [show (Fin.last K : Fin (K + 1)) = Fin.natAdd K 0 from rfl, concatEuclid_right]
      rfl

theorem usesDict_parallelFin {F : ActivationDict} (hF : IsAllowableActivationDict F)
    {K : ℕ} (Q : Fin K → EuclidNN E 1) (hQ : ∀ k, (Q k).UsesDict F) :
    (parallelFin Q).UsesDict F := by
  induction K with
  | zero => exact usesDict_constNet hF 0
  | succ K ih =>
    exact usesDict_parallel₂ hF _ _ (ih (fun i ↦ Q i.castSucc) (fun i ↦ hQ i.castSucc))
      (hQ (Fin.last K))

/-- Continuous linear map combining two concatenated `d`-vectors as `u + c • v`. -/
noncomputable def weightedSumPairCLM {d : ℕ} (c : ℝ) :
    EuclideanSpace ℝ (Fin (d + d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  { toFun := fun z ↦ leftEuclid z + c • rightEuclid z
    map_add' := fun x y ↦ by
      have hl : leftEuclid (x + y) = leftEuclid x + leftEuclid y := by ext; simp [leftEuclid]
      have hr : rightEuclid (x + y) = rightEuclid x + rightEuclid y := by ext; simp [rightEuclid]
      rw [hl, hr, smul_add]
      abel
    map_smul' := fun r x ↦ by
      have hl : leftEuclid (r • x) = r • leftEuclid x := by ext; simp [leftEuclid]
      have hr : rightEuclid (r • x) = r • rightEuclid x := by ext; simp [rightEuclid]
      rw [hl, hr, smul_add, smul_comm]
      rfl
    cont := by
      have hleft : Continuous (leftEuclid (d₁ := d) (d₂ := d)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
          (continuous_pi fun i ↦ (continuous_apply (Fin.castAdd d i)).comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin (d + d) ↦ ℝ)))
      have hright : Continuous (rightEuclid (d₁ := d) (d₂ := d)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
          (continuous_pi fun j ↦ (continuous_apply (Fin.natAdd d j)).comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin (d + d) ↦ ℝ)))
      exact hleft.add (Continuous.const_smul hright c) }

@[simp]
theorem weightedSumPairCLM_concatEuclid {d : ℕ} (c : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    weightedSumPairCLM c (concatEuclid u v) = u + c • v := by
  change leftEuclid (concatEuclid u v) + c • rightEuclid (concatEuclid u v) = u + c • v
  rw [leftEuclid_concatEuclid, rightEuclid_concatEuclid]

/-- Weighted linear combination $\sum_{i=1}^I w_i Q_i$ of `I` networks sharing input `x : E`. -/
noncomputable def weightedSum {d : ℕ} :
    {I : ℕ} → (w : Fin I → ℝ) → (Q : Fin I → EuclidNN E d) → EuclidNN E d
  | 0, _, _ => constNet 0
  | _ + 1, w, Q =>
      ((weightedSum (fun i ↦ w i.castSucc) (fun i ↦ Q i.castSucc)).parallel₂
        (Q (Fin.last _))).postcompCLM (weightedSumPairCLM (w (Fin.last _)))

@[simp]
theorem eval_weightedSum {d I : ℕ} (w : Fin I → ℝ) (Q : Fin I → EuclidNN E d) (x : E) :
    (weightedSum w Q).eval x = ∑ i : Fin I, w i • (Q i).eval x := by
  induction I with
  | zero => simp [weightedSum, eval_constNet]
  | succ I ih =>
    simp only [weightedSum, eval_postcompCLM, eval_parallel₂, weightedSumPairCLM_concatEuclid,
      Fin.sum_univ_castSucc]
    rw [ih]

theorem usesDict_weightedSum {F : ActivationDict} (hF : IsAllowableActivationDict F)
    {d I : ℕ} (w : Fin I → ℝ) (Q : Fin I → EuclidNN E d) (hQ : ∀ i, (Q i).UsesDict F) :
    (weightedSum w Q).UsesDict F := by
  induction I with
  | zero => exact usesDict_constNet hF 0
  | succ I ih =>
    exact usesDict_postcompCLM hF _ _ (usesDict_parallel₂ hF _ _
      (ih (fun i ↦ w i.castSucc) (fun i ↦ Q i.castSucc) (fun i ↦ hQ i.castSucc))
      (hQ (Fin.last I)))

end Core

end EuclidNN

/-- Prepend a space `E` to a sequence of spaces `H : Fin (M + 1) → Type u`. -/
@[reducible]
def prependSpace.{u} (E : Type u) {M : ℕ} (H : Fin (M + 1) → Type u) : Fin (M + 1 + 1) → Type u
  | ⟨0, _⟩ => E
  | ⟨k + 1, hk⟩ => H ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- `NormedAddCommGroup` instance along `prependSpace E H`. -/
@[instance_reducible]
instance instNormedAddCommGroupPrependSpace.{u} (E : Type u) [NormedAddCommGroup E]
    {M : ℕ} (H : Fin (M + 1) → Type u) [∀ m, NormedAddCommGroup (H m)] :
    (m : Fin (M + 1 + 1)) → NormedAddCommGroup (prependSpace E H m)
  | ⟨0, _⟩ => inferInstance
  | ⟨k + 1, hk⟩ => (inferInstance : NormedAddCommGroup (H ⟨k, Nat.lt_of_succ_lt_succ hk⟩))

/-- `InnerProductSpace ℝ` instance along `prependSpace E H`. -/
@[instance_reducible]
instance instInnerProductSpacePrependSpace.{u} (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : ℕ} (H : Fin (M + 1) → Type u)
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)] :
    (m : Fin (M + 1 + 1)) → InnerProductSpace ℝ (prependSpace E H m)
  | ⟨0, _⟩ => inferInstance
  | ⟨k + 1, hk⟩ => (inferInstance : InnerProductSpace ℝ (H ⟨k, Nat.lt_of_succ_lt_succ hk⟩))

/-- Prepend a `HilbertNNLayer` to the front of a `HilbertNN M H`. -/
noncomputable def prependHilbertLayer.{u} {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : ℕ} {H : Fin (M + 1) → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (L : HilbertNNLayer E (H 0)) (Q : HilbertNN M H) :
    HilbertNN (M + 1) (prependSpace E H) where
  layers
    | ⟨0, _⟩ => L
    | ⟨k + 1, hk⟩ => Q.layers ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private lemma evalUpTo_prependHilbertLayer.{u} {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : ℕ} {H : Fin (M + 1) → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (L : HilbertNNLayer E (H 0)) (Q : HilbertNN M H) (m : ℕ) (hm : m ≤ M) (x : E) :
    (prependHilbertLayer L Q).evalUpTo (m + 1) (Nat.succ_le_succ hm) x =
      Q.evalUpTo m hm (L.eval x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact congrArg (Q.layers ⟨m, hm⟩).eval (ih (Nat.le_of_succ_le hm))

/-- Evaluation of `prependHilbertLayer L Q` composes `Q.eval` with `L.eval`. -/
theorem eval_prependHilbertLayer.{u} {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : ℕ} {H : Fin (M + 1) → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (L : HilbertNNLayer E (H 0)) (Q : HilbertNN M H) (x : E) :
    (prependHilbertLayer L Q).eval x = Q.eval (L.eval x) :=
  evalUpTo_prependHilbertLayer L Q M le_rfl x

/-- Helper bundle representing a `EuclidMidChain` as a `HilbertNN` across `Type u` Hilbert spaces
with explicit input/output Euclidean isometries. -/
structure EuclidChainHilbertRepr.{u} (d₁ d₂ : ℕ) where
  /-- Number of layers in the chain. -/
  numLayers : ℕ
  /-- Sequence of layer spaces. -/
  spaces : Fin (numLayers + 1) → Type u
  [instGroup : ∀ m, NormedAddCommGroup (spaces m)]
  [instInner : ∀ m, InnerProductSpace ℝ (spaces m)]
  /-- Input space isometry to $\mathbb{R}^{d_1}$. -/
  inIso : spaces 0 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₁)
  /-- Output space isometry to $\mathbb{R}^{d_2}$. -/
  outIso : spaces ⟨numLayers, Nat.lt_succ_self numLayers⟩ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂)
  /-- Underlying `HilbertNN`. -/
  net : HilbertNN numLayers spaces

attribute [instance] EuclidChainHilbertRepr.instGroup EuclidChainHilbertRepr.instInner

/-- Convert a `EuclidMidChain d₁ d₂` into a `EuclidChainHilbertRepr.{u} d₁ d₂`. -/
noncomputable def EuclidMidChain.toHilbertRepr.{u} :
    {d₁ d₂ : ℕ} → (c : EuclidMidChain d₁ d₂) → EuclidChainHilbertRepr.{u} d₁ d₂
  | d, _, .nil _ =>
      let e : EuclideanSpace ℝ (ULift.{u} (Fin d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift
      { numLayers := 0
        spaces := fun _ ↦ EuclideanSpace ℝ (ULift.{u} (Fin d))
        inIso := e
        outIso := e
        net := ⟨Fin.elim0⟩ }
  | d₁, _, .cons W b R rest =>
      let r := rest.toHilbertRepr
      let eIn : EuclideanSpace ℝ (ULift.{u} (Fin d₁)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₁) :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift
      let e0 := r.inIso.symm
      let L : HilbertNNLayer (EuclideanSpace ℝ (ULift.{u} (Fin d₁))) (r.spaces 0) :=
        { weight := e0.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (W.comp eIn.toContinuousLinearEquiv.toContinuousLinearMap)
          bias := e0 b
          activation := fun z ↦ e0 (R (r.inIso z)) }
      { numLayers := r.numLayers + 1
        spaces := prependSpace (EuclideanSpace ℝ (ULift.{u} (Fin d₁))) r.spaces
        inIso := eIn
        outIso := r.outIso
        net := prependHilbertLayer L r.net }

/-- Evaluating `c.toHilbertRepr` across its input/output Euclidean isometries recovers `c.eval`. -/
theorem EuclidMidChain.eval_toHilbertRepr.{u} {d₁ d₂ : ℕ} (c : EuclidMidChain d₁ d₂)
    (x : EuclideanSpace ℝ (Fin d₁)) :
    c.toHilbertRepr.{u}.outIso
      (c.toHilbertRepr.{u}.net.eval (c.toHilbertRepr.{u}.inIso.symm x)) =
      c.eval x := by
  induction c with
  | nil d =>
    exact LinearIsometryEquiv.apply_symm_apply _ x
  | @cons d₁' _ _ W b R rest ih =>
    dsimp only [EuclidMidChain.toHilbertRepr, EuclidMidChain.eval]
    let r := rest.toHilbertRepr.{u}
    let eIn : EuclideanSpace ℝ (ULift.{u} (Fin d₁')) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₁') :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift
    let e0 := r.inIso.symm
    let L : HilbertNNLayer (EuclideanSpace ℝ (ULift.{u} (Fin d₁'))) (r.spaces 0) :=
      { weight := e0.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (W.comp eIn.toContinuousLinearEquiv.toContinuousLinearMap)
        bias := e0 b
        activation := fun z ↦ e0 (R (r.inIso z)) }
    have hstep : (prependHilbertLayer L r.net).eval (eIn.symm x) =
        r.net.eval (L.eval (eIn.symm x)) :=
      eval_prependHilbertLayer L r.net (eIn.symm x)
    have hL : L.eval (eIn.symm x) = r.inIso.symm (R (W x + b)) := by
      simp [L, e0]
    calc r.outIso ((prependHilbertLayer L r.net).eval (eIn.symm x))
        = r.outIso (r.net.eval (L.eval (eIn.symm x))) := by rw [hstep]
      _ = r.outIso (r.net.eval (r.inIso.symm (R (W x + b)))) := by rw [hL]
      _ = rest.eval (R (W x + b)) := ih (R (W x + b))

/-- Convert the Euclidean hidden/output chain of `Q : EuclidNN E outDim` into a
`EuclidChainHilbertRepr.{u} Q.hidDim outDim`. -/
noncomputable def EuclidNN.toHilbertRepr.{u, v} {E : Type v} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {outDim : ℕ} (Q : EuclidNN E outDim) :
    EuclidChainHilbertRepr.{u} Q.hidDim outDim :=
  Q.mid.toHilbertRepr.{u}

/-- Embed `Q : EuclidNN E outDim` on a real inner product space `E` as a
`HilbertNN (Q.mid.toHilbertRepr.{u}.numLayers + 1)` with input space `E` and output space
isometrically equivalent to `EuclideanSpace ℝ (Fin outDim)`. -/
noncomputable def EuclidNN.toHilbertNN.{u} {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {outDim : ℕ} (Q : EuclidNN E outDim) :
    HilbertNN (Q.mid.toHilbertRepr.{u}.numLayers + 1)
      (prependSpace E Q.mid.toHilbertRepr.{u}.spaces) :=
  let r := Q.mid.toHilbertRepr.{u}
  let e0 := r.inIso.symm
  let L : HilbertNNLayer E (r.spaces 0) :=
    { weight := e0.toContinuousLinearEquiv.toContinuousLinearMap.comp Q.inWeight
      bias := e0 Q.inBias
      activation := fun z ↦ e0 (Q.inAct (r.inIso z)) }
  prependHilbertLayer L r.net

/-- Evaluating `Q.toHilbertNN` followed by the output Euclidean isometry recovers `Q.eval`. -/
theorem EuclidNN.eval_toHilbertNN.{u} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {outDim : ℕ} (Q : EuclidNN E outDim) (x : E) :
    Q.mid.toHilbertRepr.{u}.outIso (Q.toHilbertNN.eval x) = Q.eval x := by
  dsimp only [EuclidNN.toHilbertNN, EuclidNN.eval]
  rw [eval_prependHilbertLayer]
  convert Q.mid.eval_toHilbertRepr.{u} (Q.inAct (Q.inWeight x + Q.inBias)) using 2
  simp

/-- Class $\mathcal{N}_{\mathcal{F}}(V, V')$ of nonexpansive feedforward neural networks with
inputs in $V \subseteq \mathbb{R}^K$, outputs in $V' \subseteq \mathbb{R}^{K'}$, and activations in
the block-diagonal closure of dictionary $\mathcal{F}$. -/
def InNNClass (F : ActivationDict) {K K' : ℕ}
    (V : Set (EuclideanSpace ℝ (Fin K))) (V' : Set (EuclideanSpace ℝ (Fin K')))
    (Q : EuclidNN (EuclideanSpace ℝ (Fin K)) K') : Prop :=
  Q.UsesDict F ∧ (∀ x ∈ V, Q.eval x ∈ V') ∧ LipschitzOnWith 1 Q.eval V

/-- Definitional unfolding of `InNNClass`. -/
theorem inNNClass_def (F : ActivationDict) {K K' : ℕ}
    (V : Set (EuclideanSpace ℝ (Fin K))) (V' : Set (EuclideanSpace ℝ (Fin K')))
    (Q : EuclidNN (EuclideanSpace ℝ (Fin K)) K') :
    InNNClass F V V' Q = (Q.UsesDict F ∧ (∀ x ∈ V, Q.eval x ∈ V') ∧ LipschitzOnWith 1 Q.eval V) :=
  rfl

theorem inNNClass_iff (F : ActivationDict) {K K' : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin K))} {V' : Set (EuclideanSpace ℝ (Fin K'))}
    {Q : EuclidNN (EuclideanSpace ℝ (Fin K)) K'} :
    InNNClass F V V' Q ↔ Q.UsesDict F ∧ (∀ x ∈ V, Q.eval x ∈ V') ∧ LipschitzOnWith 1 Q.eval V :=
  Iff.rfl

/-- Class $\mathcal{N}_{\mathcal{F}}(V, \mathbb{R})$ of globally $1$-Lipschitz scalar feedforward
neural networks on a real normed space $V$ using dictionary $\mathcal{F}$. -/
def InScalarNNClass (F : ActivationDict) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : EuclidNN V 1) : Prop :=
  Q.UsesDict F ∧ LipschitzWith 1 Q.evalScalar

/-- Definitional unfolding of `InScalarNNClass`. -/
theorem inScalarNNClass_def (F : ActivationDict) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] (Q : EuclidNN V 1) :
    InScalarNNClass F V Q = (Q.UsesDict F ∧ LipschitzWith 1 Q.evalScalar) :=
  rfl

@[simp, grind =]
theorem inScalarNNClass_iff (F : ActivationDict) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : EuclidNN V 1} :
    InScalarNNClass F V Q ↔ Q.UsesDict F ∧ LipschitzWith 1 Q.evalScalar :=
  Iff.rfl

private noncomputable def coordProj2To1 (idx : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  { toFun := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x idx)
    map_add' := fun x y ↦ by ext; simp
    map_smul' := fun c x ↦ by ext; simp
    cont := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ (continuous_apply idx).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))) }

/-- Pointwise maximum of two networks in `InScalarNNClass F V` belongs to `InScalarNNClass F V`.
-/
theorem InScalarNNClass.max {F : ActivationDict} (hF : IsAllowableActivationDict F)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q₁ Q₂ : EuclidNN V 1} (hQ₁ : InScalarNNClass F V Q₁) (hQ₂ : InScalarNNClass F V Q₂) :
    ∃ Q : EuclidNN V 1, InScalarNNClass F V Q ∧
      ∀ x : V, Q.evalScalar x = Max.max (Q₁.evalScalar x) (Q₂.evalScalar x) := by
  let P := (Q₁.parallel₂ Q₂).appendLayer (ContinuousLinearMap.id ℝ _) 0 (groupSort2 1)
  let Q := P.postcompCLM (coordProj2To1 0)
  have hQ_eval : ∀ x : V, Q.evalScalar x = Max.max (Q₁.evalScalar x) (Q₂.evalScalar x) := fun x ↦ by
    simp only [Q, P, EuclidNN.evalScalar, EuclidNN.eval_postcompCLM, EuclidNN.eval_appendLayer,
      ContinuousLinearMap.id_apply, add_zero, EuclidNN.eval_parallel₂]
    have hsort := groupSort2_even 1
      (concatEuclid (d₁ := 1) (d₂ := 1) (Q₁.eval x) (Q₂.eval x)) (0 : Fin 1)
    have hc0 : (concatEuclid (d₁ := 1) (d₂ := 1) (Q₁.eval x) (Q₂.eval x)) 0 = Q₁.eval x 0 := by
      simpa using concatEuclid_left (Q₁.eval x) (Q₂.eval x) 0
    have hc1 : (concatEuclid (d₁ := 1) (d₂ := 1) (Q₁.eval x) (Q₂.eval x)) 1 = Q₂.eval x 0 := by
      simpa using concatEuclid_right (Q₁.eval x) (Q₂.eval x) 0
    simp only [coordProj2To1, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply]
    simpa [hc0, hc1] using hsort
  refine ⟨Q, ⟨?_, ?_⟩, hQ_eval⟩
  · exact EuclidNN.usesDict_postcompCLM hF P (coordProj2To1 0)
      (EuclidNN.usesDict_appendLayer (Q₁.parallel₂ Q₂) (ContinuousLinearMap.id ℝ _) 0
        (EuclidNN.usesDict_parallel₂ hF Q₁ Q₂ hQ₁.1 hQ₂.1)
        (InBlockClosure.of_mem (hF.block2Sort_mem 1)))
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, hQ_eval]
    have h1 : |Q₁.evalScalar x - Q₁.evalScalar y| ≤ dist x y := by
      simpa [Real.dist_eq] using hQ₁.2.dist_le_mul x y
    have h2 : |Q₂.evalScalar x - Q₂.evalScalar y| ≤ dist x y := by
      simpa [Real.dist_eq] using hQ₂.2.dist_le_mul x y
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le h1 h2)

/-- Pointwise minimum of two networks in `InScalarNNClass F V` belongs to `InScalarNNClass F V`.
-/
theorem InScalarNNClass.min {F : ActivationDict} (hF : IsAllowableActivationDict F)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q₁ Q₂ : EuclidNN V 1} (hQ₁ : InScalarNNClass F V Q₁) (hQ₂ : InScalarNNClass F V Q₂) :
    ∃ Q : EuclidNN V 1, InScalarNNClass F V Q ∧
      ∀ x : V, Q.evalScalar x = Min.min (Q₁.evalScalar x) (Q₂.evalScalar x) := by
  let P := (Q₁.parallel₂ Q₂).appendLayer (ContinuousLinearMap.id ℝ _) 0 (groupSort2 1)
  let Q := P.postcompCLM (coordProj2To1 1)
  have hQ_eval : ∀ x : V, Q.evalScalar x = Min.min (Q₁.evalScalar x) (Q₂.evalScalar x) := fun x ↦ by
    simp only [Q, P, EuclidNN.evalScalar, EuclidNN.eval_postcompCLM, EuclidNN.eval_appendLayer,
      ContinuousLinearMap.id_apply, add_zero, EuclidNN.eval_parallel₂]
    have hsort := groupSort2_odd 1
      (concatEuclid (d₁ := 1) (d₂ := 1) (Q₁.eval x) (Q₂.eval x)) (0 : Fin 1)
    have hc0 : (concatEuclid (d₁ := 1) (d₂ := 1) (Q₁.eval x) (Q₂.eval x)) 0 = Q₁.eval x 0 := by
      simpa using concatEuclid_left (Q₁.eval x) (Q₂.eval x) 0
    have hc1 : (concatEuclid (d₁ := 1) (d₂ := 1) (Q₁.eval x) (Q₂.eval x)) 1 = Q₂.eval x 0 := by
      simpa using concatEuclid_right (Q₁.eval x) (Q₂.eval x) 0
    simp only [coordProj2To1, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply]
    simpa [hc0, hc1] using hsort
  refine ⟨Q, ⟨?_, ?_⟩, hQ_eval⟩
  · exact EuclidNN.usesDict_postcompCLM hF P (coordProj2To1 1)
      (EuclidNN.usesDict_appendLayer (Q₁.parallel₂ Q₂) (ContinuousLinearMap.id ℝ _) 0
        (EuclidNN.usesDict_parallel₂ hF Q₁ Q₂ hQ₁.1 hQ₂.1)
        (InBlockClosure.of_mem (hF.block2Sort_mem 1)))
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, hQ_eval]
    have h1 : |Q₁.evalScalar x - Q₁.evalScalar y| ≤ dist x y := by
      simpa [Real.dist_eq] using hQ₁.2.dist_le_mul x y
    have h2 : |Q₂.evalScalar x - Q₂.evalScalar y| ≤ dist x y := by
      simpa [Real.dist_eq] using hQ₂.2.dist_le_mul x y
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le h1 h2)

end EuclidFeedforward

/-! ### Lipschitz Lattice Stone–Weierstrass and Universal Approximation -/

section LatticeUniversalApproximation

/-- A set $\mathcal{L}_E$ of real-valued functions on $E$ is a *lattice* if it is closed under
pointwise binary minimum and maximum. -/
def IsFunctionLattice {E : Type*} (L : Set (E → ℝ)) : Prop :=
  (∀ h₁ ∈ L, ∀ h₂ ∈ L, (fun x ↦ min (h₁ x) (h₂ x)) ∈ L) ∧
  (∀ h₁ ∈ L, ∀ h₂ ∈ L, (fun x ↦ max (h₁ x) (h₂ x)) ∈ L)

/-- Definitional unfolding of `IsFunctionLattice`. -/
theorem isFunctionLattice_def {E : Type*} (L : Set (E → ℝ)) :
    IsFunctionLattice L =
      ((∀ h₁ ∈ L, ∀ h₂ ∈ L, (fun x ↦ min (h₁ x) (h₂ x)) ∈ L) ∧
       (∀ h₁ ∈ L, ∀ h₂ ∈ L, (fun x ↦ max (h₁ x) (h₂ x)) ∈ L)) :=
  rfl

theorem isFunctionLattice_iff {E : Type*} {L : Set (E → ℝ)} :
    IsFunctionLattice L ↔
      (∀ h₁ ∈ L, ∀ h₂ ∈ L, (fun x ↦ min (h₁ x) (h₂ x)) ∈ L) ∧
      (∀ h₁ ∈ L, ∀ h₂ ∈ L, (fun x ↦ max (h₁ x) (h₂ x)) ∈ L) :=
  Iff.rfl

private lemma finset_min_mem_of_isFunctionLattice {E ι : Type*} {L : Set (E → ℝ)}
    (hL : IsFunctionLattice L) (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, f i ∈ L) :
    (fun x ↦ s.inf' hs (fun i ↦ f i x)) ∈ L := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
    have hcons : (fun x ↦ (Finset.cons a s has).inf' (Finset.cons_nonempty has) (fun i ↦ f i x)) =
        fun x ↦ min (f a x) (s.inf' hs (fun i ↦ f i x)) := by
      ext x
      rw [Finset.inf'_cons]
    rw [hcons]
    exact hL.1 _ (hf a (Finset.mem_cons_self a s)) _
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma finset_max_mem_of_isFunctionLattice {E ι : Type*} {L : Set (E → ℝ)}
    (hL : IsFunctionLattice L) (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, f i ∈ L) :
    (fun x ↦ s.sup' hs (fun i ↦ f i x)) ∈ L := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
    have hcons : (fun x ↦ (Finset.cons a s has).sup' (Finset.cons_nonempty has) (fun i ↦ f i x)) =
        fun x ↦ max (f a x) (s.sup' hs (fun i ↦ f i x)) := by
      ext x
      rw [Finset.sup'_cons]
    rw [hcons]
    exact hL.2 _ (hf a (Finset.mem_cons_self a s)) _
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- **Lipschitz lattice Stone–Weierstrass theorem**: on any compact metric space $(E, d)$ with
at least two distinct points, a sublattice
$\mathcal{L}_E \subseteq \mathrm{Lip}_1(E, \mathbb{R})$
satisfying the two-point interpolation property is uniformly dense in
$\mathrm{Lip}_1(E, \mathbb{R})$. -/
theorem dense_of_isFunctionLattice_of_twoPoint {E : Type*} [MetricSpace E] [CompactSpace E]
    (h2 : ∃ u v : E, u ≠ v) (L : Set (E → ℝ))
    (hLip : ∀ h ∈ L, LipschitzWith 1 h)
    (hLat : IsFunctionLattice L)
    (hinterp : ∀ u v : E, u ≠ v → ∀ ζ η : ℝ, |ζ - η| ≤ dist u v →
      ∃ h ∈ L, h u = ζ ∧ h v = η)
    {f : E → ℝ} (hf : LipschitzWith 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ L, ∀ x : E, |g x - f x| < ε := by
  classical
  obtain ⟨u₀, v₀, huv₀⟩ := h2
  have hpoint : ∀ x y : E, ∃ h ∈ L, h x = f x ∧ h y = f y := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨z, hxz⟩ : ∃ z : E, x ≠ z := by
        by_cases hxu : x = u₀
        · exact ⟨v₀, hxu ▸ huv₀⟩
        · exact ⟨u₀, hxu⟩
      obtain ⟨h, hhL, hhx, _⟩ := hinterp x z hxz (f x) (f x) (by simp)
      exact ⟨h, hhL, hhx, hhx⟩
    · have hdist : |f x - f y| ≤ dist x y := by
        simpa [Real.dist_eq] using hf.dist_le_mul x y
      exact hinterp x y hxy (f x) (f y) hdist
  have hupper : ∀ x : E, ∃ g ∈ L, g x = f x ∧ ∀ z : E, g z < f z + ε := fun x ↦ by
    choose h hhL hhx hhy using fun y : E ↦ hpoint x y
    let U : E → Set E := fun y ↦ {z : E | h y z < f z + ε}
    have hU_open : ∀ y : E, IsOpen (U y) := fun y ↦
      isOpen_lt (hLip (h y) (hhL y)).continuous (hf.continuous.add continuous_const)
    have hcov : (Set.univ : Set E) ⊆ ⋃ y : E, U y := fun y _ ↦
      Set.mem_iUnion.mpr ⟨y, by simp [U, hhy y, hε]⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hcov
    have ht_ne : t.Nonempty := by
      obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      exact ⟨y, hy⟩
    refine ⟨fun z ↦ t.inf' ht_ne (fun y ↦ h y z),
      finset_min_mem_of_isFunctionLattice hLat t ht_ne h (fun y _ ↦ hhL y), ?_, fun z ↦ ?_⟩
    · dsimp only
      rw [Finset.inf'_eq_of_forall ht_ne _ (fun y _ ↦ hhx y)]
    · obtain ⟨y, hy, hyz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
      exact (Finset.inf'_le (fun y ↦ h y z) hy).trans_lt hyz
  choose gx hgxL hgxx hgx_lt using hupper
  let V : E → Set E := fun x ↦ {z : E | f z - ε < gx x z}
  have hV_open : ∀ x : E, IsOpen (V x) := fun x ↦
    isOpen_lt (hf.continuous.sub continuous_const) (hLip (gx x) (hgxL x)).continuous
  have hcov : (Set.univ : Set E) ⊆ ⋃ x : E, V x := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, by simp [V, hgxx x, hε]⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV_open hcov
  have hs_ne : s.Nonempty := by
    obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ u₀))
    exact ⟨x, hx⟩
  refine ⟨fun z ↦ s.sup' hs_ne (fun x ↦ gx x z),
    finset_max_mem_of_isFunctionLattice hLat s hs_ne gx (fun x _ ↦ hgxL x), fun z ↦ ?_⟩
  refine abs_sub_lt_iff.mpr ⟨?_, ?_⟩
  · have hsup_lt : s.sup' hs_ne (fun x ↦ gx x z) < f z + ε :=
      (Finset.sup'_lt_iff hs_ne).mpr fun x _ ↦ hgx_lt x z
    linarith
  · obtain ⟨x, hx, hxz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
    have hlt_sup : f z - ε < s.sup' hs_ne (fun x ↦ gx x z) :=
      lt_of_lt_of_le hxz (Finset.le_sup' (fun x ↦ gx x z) hx)
    linarith

/-- Universal approximation of $1$-Lipschitz scalar functions by nonexpansive neural networks:
for any real normed space $V$ (under any norm), any $1$-Lipschitz function $h : V \to \mathbb{R}$,
any compact subset $E \subseteq V$, any $\varepsilon > 0$, and any dictionary $\mathcal{F}$
satisfying `IsAllowableActivationDict F`, there exists
$Q \in \mathcal{N}_{\mathcal{F}}(V, \mathbb{R})$ such that $|h(x) - Q(x)| \le \varepsilon$ for
all $x \in E$. -/
theorem exists_inScalarNNClass_approx_compact {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : V → ℝ} (hh : LipschitzWith 1 h) {E : Set V} (hE : IsCompact E) {ε : ℝ} (hε : 0 < ε)
    {F : ActivationDict} (hF : IsAllowableActivationDict F) :
    ∃ Q : EuclidNN V 1, InScalarNNClass F V Q ∧ ∀ x ∈ E, |h x - Q.evalScalar x| ≤ ε := by
  by_cases hE_sub : ∀ u ∈ E, ∀ v ∈ E, u = v
  · by_cases hE_ne : E.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hE_ne
      let Q := EuclidNN.scalarAffineNet (0 : V →L[ℝ] ℝ) (h x₀)
      refine ⟨Q, ⟨EuclidNN.usesDict_scalarAffineNet hF 0 (h x₀), ?_⟩, fun x hx ↦ ?_⟩
      · refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
        simp [Q]
      · rw [hE_sub x hx x₀ hx₀]
        simp [Q, hε.le]
    · rw [Set.not_nonempty_iff_eq_empty] at hE_ne
      subst hE_ne
      let Q := EuclidNN.scalarAffineNet (0 : V →L[ℝ] ℝ) 0
      refine ⟨Q, ⟨EuclidNN.usesDict_scalarAffineNet hF 0 0,
        LipschitzWith.of_dist_le_mul fun u v ↦ by simp [Q]⟩, fun _ hx ↦ False.elim hx⟩
  · push Not at hE_sub
    obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := hE_sub
    have : CompactSpace E := isCompact_iff_compactSpace.mp hE
    let L : Set (E → ℝ) :=
      {g | ∃ Q : EuclidNN V 1, InScalarNNClass F V Q ∧ ∀ x : E, g x = Q.evalScalar x}
    have hLip : ∀ g ∈ L, LipschitzWith 1 g := by
      rintro g ⟨Q, hQ, hg⟩
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [hg x, hg y]
      simpa only [Subtype.dist_eq] using hQ.2.dist_le_mul x.val y.val
    have hLat : IsFunctionLattice L := by
      refine ⟨?_, ?_⟩
      · rintro g₁ ⟨Q₁, hQ₁, hg₁⟩ g₂ ⟨Q₂, hQ₂, hg₂⟩
        obtain ⟨Q, hQ, hmin⟩ := hQ₁.min hF hQ₂
        exact ⟨Q, hQ, fun x ↦ by simp [hg₁ x, hg₂ x, hmin x.val]⟩
      · rintro g₁ ⟨Q₁, hQ₁, hg₁⟩ g₂ ⟨Q₂, hQ₂, hg₂⟩
        obtain ⟨Q, hQ, hmax⟩ := hQ₁.max hF hQ₂
        exact ⟨Q, hQ, fun x ↦ by simp [hg₁ x, hg₂ x, hmax x.val]⟩
    have hinterp : ∀ u v : E, u ≠ v → ∀ ζ η : ℝ, |ζ - η| ≤ dist u v →
        ∃ g ∈ L, g u = ζ ∧ g v = η := by
      intro u v huv ζ η hdist
      have huv_val : (u : V) - (v : V) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr huv)
      obtain ⟨ℓ, hℓ_norm, hℓ_val⟩ :=
        exists_dual_vector ℝ ((u : V) - (v : V)) (norm_ne_zero_iff.mpr huv_val)
      set s : ℝ := (ζ - η) / ‖(u : V) - (v : V)‖
      have hs_abs : |s| ≤ 1 := by
        rw [abs_div, abs_of_nonneg (norm_nonneg _), div_le_one (norm_pos_iff.mpr huv_val)]
        simpa [Subtype.dist_eq, dist_eq_norm] using hdist
      let w : V →L[ℝ] ℝ := s • ℓ
      let Q := EuclidNN.scalarAffineNet w (η - w v)
      have hQ_lip : LipschitzWith 1 Q.evalScalar := by
        refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
        simp only [NNReal.coe_one, one_mul, dist_eq_norm]
        have hQx : Q.evalScalar x = w x + (η - w v) := rfl
        have hQy : Q.evalScalar y = w y + (η - w v) := rfl
        rw [hQx, hQy, show (w x + (η - w v)) - (w y + (η - w v)) = s * ℓ (x - y) by
          simp [w, map_sub]; ring, Real.norm_eq_abs, abs_mul]
        calc |s| * |ℓ (x - y)|
            ≤ 1 * (‖ℓ‖ * ‖x - y‖) := by
              gcongr
              simpa [Real.norm_eq_abs] using ℓ.le_opNorm (x - y)
          _ = ‖x - y‖ := by rw [hℓ_norm, one_mul, one_mul]
      refine ⟨fun x : E ↦ Q.evalScalar x, ⟨Q, ⟨EuclidNN.usesDict_scalarAffineNet hF w (η - w v),
        hQ_lip⟩, fun _ ↦ rfl⟩, ?_, ?_⟩
      · dsimp only
        have hQu : Q.evalScalar u = s * ℓ u + (η - s * ℓ v) := rfl
        rw [hQu, show s * ℓ u + (η - s * ℓ v) = s * ℓ ((u : V) - (v : V)) + η by
          rw [map_sub]; ring, hℓ_val]
        dsimp only [s]
        change (ζ - η) / ‖(u : V) - (v : V)‖ * ‖(u : V) - (v : V)‖ + η = ζ
        field_simp [norm_ne_zero_iff.mpr huv_val]
        ring
      · dsimp only
        have hQv : Q.evalScalar v = w v + (η - w v) := rfl
        rw [hQv]
        ring
    have hfE : LipschitzWith 1 (fun x : E ↦ h x.val) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ hh.dist_le_mul x.val y.val
    obtain ⟨g, ⟨Q, hQ, hg⟩, happrox⟩ := dense_of_isFunctionLattice_of_twoPoint
      ⟨⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, Subtype.coe_ne_coe.mp huv₀⟩ L hLip hLat hinterp hfE hε
    refine ⟨Q, hQ, fun x hx ↦ ?_⟩
    rw [abs_sub_comm, ← hg ⟨x, hx⟩]
    exact (happrox ⟨x, hx⟩).le

end LatticeUniversalApproximation

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private noncomputable def euclidCoordProj {d : ℕ} (idx : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  { toFun := fun x ↦ x idx
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (continuous_apply idx).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)) }

/-- Positive non-vacuity witness: a 2-layer Euclidean neural network with nontrivial weights and
non-identity `groupSort2` activation uses `standardSortDict` and is $1$-Lipschitz. -/
theorem exists_nontrivial_hilbertNN_nonexpansive_witness :
    ∃ Q : EuclidNN (EuclideanSpace ℝ (Fin 2)) 1,
      Q.UsesDict standardSortDict ∧ Q.evalScalar ≠ 0 ∧ LipschitzWith 1 Q.evalScalar := by
  let Q₁ := EuclidNN.scalarAffineNet (euclidCoordProj (d := 2) 0) 0
  let Q₂ := EuclidNN.scalarAffineNet (euclidCoordProj (d := 2) 1) 0
  have hQ₁ : InScalarNNClass standardSortDict (EuclideanSpace ℝ (Fin 2)) Q₁ :=
    ⟨EuclidNN.usesDict_scalarAffineNet isAllowableActivationDict_standardSortDict _ _,
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        have hsub : euclidCoordProj (d := 2) 0 x - euclidCoordProj (d := 2) 0 y = (x - y) 0 := rfl
        simpa [Q₁, Real.dist_eq, dist_eq_norm, hsub] using PiLp.norm_apply_le (x - y) (0 : Fin 2)⟩
  have hQ₂ : InScalarNNClass standardSortDict (EuclideanSpace ℝ (Fin 2)) Q₂ :=
    ⟨EuclidNN.usesDict_scalarAffineNet isAllowableActivationDict_standardSortDict _ _,
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        have hsub : euclidCoordProj (d := 2) 1 x - euclidCoordProj (d := 2) 1 y = (x - y) 1 := rfl
        simpa [Q₂, Real.dist_eq, dist_eq_norm, hsub] using PiLp.norm_apply_le (x - y) (1 : Fin 2)⟩
  obtain ⟨Q, hQ, hmax⟩ := hQ₁.max isAllowableActivationDict_standardSortDict hQ₂
  refine ⟨Q, hQ.1, fun hzero ↦ ?_, hQ.2⟩
  have h0 : Q.evalScalar (WithLp.toLp 2 ![1, 0]) = 0 := by rw [hzero]; rfl
  have h1 : Q₁.evalScalar (WithLp.toLp 2 ![1, 0]) = 1 := by
    rw [EuclidNN.evalScalar_scalarAffineNet, add_zero]
    change (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 0 = 1
    simp
  have h2 : Q₂.evalScalar (WithLp.toLp 2 ![1, 0]) = 0 := by
    rw [EuclidNN.evalScalar_scalarAffineNet, add_zero]
    change (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0
    simp
  rw [hmax, h1, h2] at h0
  norm_num at h0

/-- Sharpness witness: a 1-layer network with operator norm `2 > 1` fails `LipschitzWith 1`. -/
theorem exists_nontrivial_hilbertNN_expansive_witness :
    ∃ Q : EuclidNN ℝ 1,
      Q.UsesDict standardSortDict ∧ ¬ LipschitzWith 1 Q.evalScalar := by
  let Q := EuclidNN.scalarAffineNet ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0
  refine ⟨Q, EuclidNN.usesDict_scalarAffineNet isAllowableActivationDict_standardSortDict _ _,
    fun hLip ↦ ?_⟩
  have h1 := hLip.dist_le_mul (1 : ℝ) 0
  simp [Q] at h1

end Witnesses

end NeuralNetwork
