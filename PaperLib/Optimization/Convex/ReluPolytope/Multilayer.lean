/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Optimization.Convex.ReluPolytope.HalfspaceSystem
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

/-!
# Hierarchical Local Polytopes and Prefix-Passing Traversal for ReLU MLPs

Optimization and geometric infrastructure for multilayer ReLU neural networks
(`TauCeti.Neuromanifold.MLPSpec ℝ (L + 1)`), their hierarchical polyhedral decompositions, recursive
effective affine models, and prefix-passing breadth-first traversal on convex domains. All results
are proved under standard Lean axioms:

- **ReLU MLP specification and continuity**: `PaperLib.Optimization.reluSpec`, prefix continuity
  `PaperLib.Optimization.continuous_evalPrefix_relu`, global continuity
  `PaperLib.Optimization.continuous_realize_relu`, and prefix activation codes
  `PaperLib.Optimization.ReluPrefixCode` and `PaperLib.Optimization.ReluCode`.
- **Recursive effective weights and local linear models**: `PaperLib.Optimization.effSystem`,
  `PaperLib.Optimization.effWeight`, `PaperLib.Optimization.effBias`,
  `PaperLib.Optimization.maskedWeight`, `PaperLib.Optimization.maskedBias`,
  `PaperLib.Optimization.localOutWeight`, `PaperLib.Optimization.localOutBias`, hierarchical local
  polytopes `PaperLib.Optimization.localPolytope` (with convexity
  `PaperLib.Optimization.convex_localPolytope` and closedness
  `PaperLib.Optimization.isClosed_localPolytope`), hierarchical point encoding
  `PaperLib.Optimization.encodeRelu`, and exact local affine representation
  `PaperLib.Optimization.realize_eq_localOut_of_mem_localPolytope`.
- **Hierarchical adjacency and prefix-passing BFS traversal**: level-wise one-adjacency
  `PaperLib.Optimization.IsLevelOneAdjacent` with convex-domain prefix connectivity
  `PaperLib.Optimization.reachable_isLevelOneAdjacent_of_convex`, prefix-passing hierarchical BFS
  `PaperLib.Optimization.hierarchicalTraverse` with complete convex-domain thoroughness
  `PaperLib.Optimization.mem_hierarchicalTraverse_iff` and point coverage
  `PaperLib.Optimization.exists_mem_hierarchicalTraverse_mem`.
- **Non-vacuity witness**: concrete 2-hidden-layer ReLU MLP `example` on `Fin 2 → ℝ` realizing
  `x ↦ Real.relu (Real.relu (x 0) + Real.relu (x 1) - 1)`.

## Main declarations

- `PaperLib.Optimization.reluSpec`, `PaperLib.Optimization.continuous_evalPrefix_relu`,
  `PaperLib.Optimization.continuous_realize_relu`, `PaperLib.Optimization.ReluPrefixCode`,
  `PaperLib.Optimization.ReluCode`, `PaperLib.Optimization.snocCode`,
  `PaperLib.Optimization.initCode`, `PaperLib.Optimization.lastCode`.
- `PaperLib.Optimization.maskRows`, `PaperLib.Optimization.maskVec`,
  `PaperLib.Optimization.effSystem`, `PaperLib.Optimization.effWeight`,
  `PaperLib.Optimization.effBias`, `PaperLib.Optimization.maskedWeight`,
  `PaperLib.Optimization.maskedBias`, `PaperLib.Optimization.localOutWeight`,
  `PaperLib.Optimization.localOutBias`, `PaperLib.Optimization.localPolytope`,
  `PaperLib.Optimization.convex_localPolytope`, `PaperLib.Optimization.isClosed_localPolytope`,
  `PaperLib.Optimization.encodeReluPrefix`, `PaperLib.Optimization.encodeRelu`,
  `PaperLib.Optimization.mem_localPolytope_encodeRelu`,
  `PaperLib.Optimization.realize_eq_localOut_of_mem_localPolytope`.
- `PaperLib.Optimization.IsLevelOneAdjacent`, `PaperLib.Optimization.isLevelOneAdjacent_symm`,
  `PaperLib.Optimization.reachable_isLevelOneAdjacent_of_convex`,
  `PaperLib.Optimization.hierarchicalTraverse`,
  `PaperLib.Optimization.mem_hierarchicalTraverse_iff`,
  `PaperLib.Optimization.exists_mem_hierarchicalTraverse_mem`.

## References

- M. Conforti, G. Cornuéjols, G. Zambelli, *Integer Programming*, GTM 271, Springer, 2014,
  DOI `10.1007/978-3-319-11008-0`.
- B. Grünbaum, *Convex Polytopes*, GTM 221, Springer, 2003, DOI `10.1007/978-1-4613-0019-9`.
- R. Anderson, J. Huchette, W. Ma, C. Tjandraatmadja, J. P. Vielma, *Strong mixed-integer
  programming formulations for trained neural networks*, Math. Program. (2020),
  DOI `10.1007/s10107-020-01474-5`.
- B. Grimstad, H. Andersson, *ReLU networks as surrogate models in mixed-integer linear programs*,
  Comput. Chem. Eng. (2019), DOI `10.1016/j.compchemeng.2019.106580`.
* Shaojie Xu, Joel Vaughan, Jie Chen, Aijun Zhang, Agus Sudjianto, *Traversing the Local
  Polytopes of ReLU Neural Networks: A Unified Approach for Network Verification*,
  arXiv:2111.08922 (2021) (source licensed under CC BY 4.0).
-/

open Matrix Set

namespace PaperLib.Optimization

section ReluSpecification

/-- Canonical multilayer ReLU MLP specification of depth `L + 1` (`L` ReLU hidden layers followed
by one affine output layer) with layer widths `d : Fin (L + 2) → ℕ`. -/
@[expose]
public def reluSpec {L : ℕ} (d : Fin (L + 2) → ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1) where
  width := d
  activation _ := Real.relu

public lemma reluSpec_def {L : ℕ} (d : Fin (L + 2) → ℕ) :
    reluSpec d = ⟨d, fun _ ↦ Real.relu⟩ := rfl

@[simp, grind =]
public lemma reluSpec_width {L : ℕ} (d : Fin (L + 2) → ℕ) :
    (reluSpec d).width = d := rfl

@[simp, grind =]
public lemma reluSpec_activation {L : ℕ} (d : Fin (L + 2) → ℕ) (j : Fin L) :
    (reluSpec d).activation j = Real.relu := rfl

/-- Every prefix evaluation of a ReLU MLP is continuous on `Fin (d 0) → ℝ`. -/
public theorem continuous_evalPrefix_relu {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (i : Fin (L + 2)) :
    Continuous (fun x : Fin (d 0) → ℝ ↦ (reluSpec d).evalPrefix θ x i) := by
  induction i using Fin.induction with
  | zero =>
    have h0 : (fun x : Fin (d 0) → ℝ ↦ (reluSpec d).evalPrefix θ x 0) = fun x ↦ x := by
      ext x j
      exact congrFun ((reluSpec d).evalPrefix_zero θ x) j
    rw [h0]
    exact continuous_id
  | succ k ih =>
    have hsucc : (fun x : Fin (d 0) → ℝ ↦ (reluSpec d).evalPrefix θ x k.succ) =
        fun x j ↦ (reluSpec d).layerActivation k
          (((θ k).1 *ᵥ (reluSpec d).evalPrefix θ x k.castSucc) j + (θ k).2 j) := by
      ext x j
      exact congrFun ((reluSpec d).evalPrefix_succ θ x k) j
    rw [hsucc]
    refine continuous_pi fun j ↦ ?_
    have hsum : Continuous (fun x : Fin (d 0) → ℝ ↦
        ∑ m : Fin (d k.castSucc), (θ k).1 j m * (reluSpec d).evalPrefix θ x k.castSucc m) := by
      induction (Finset.univ : Finset (Fin (d k.castSucc))) using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ihs =>
        simp only [Finset.sum_insert ha, ← Pi.mul_def, ← Pi.add_def]
        exact (continuous_const.mul ((continuous_apply a).comp ih)).add ihs
    have haff : Continuous (fun x : Fin (d 0) → ℝ ↦
        ((θ k).1 *ᵥ (reluSpec d).evalPrefix θ x k.castSucc) j + (θ k).2 j) :=
      hsum.add continuous_const
    by_cases hk : k.val + 1 < L + 1
    · rw [(reluSpec d).layerActivation_of_lt k hk]
      exact Real.continuous_relu.comp haff
    · rw [(reluSpec d).layerActivation_of_val_add_one_eq k (by omega)]
      exact haff

/-- The forward realization map `(reluSpec d).realize θ` of any multilayer ReLU network is
globally continuous on `Fin (d 0) → ℝ`. -/
public theorem continuous_realize_relu {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) :
    Continuous (fun x : Fin (d 0) → ℝ ↦ (reluSpec d).realize θ x) := by
  have hreal : (fun x : Fin (d 0) → ℝ ↦ (reluSpec d).realize θ x) =
      fun x : Fin (d 0) → ℝ ↦ (reluSpec d).evalPrefix θ x (Fin.last (L + 1)) := by
    ext x j
    exact congrFun ((reluSpec d).realize_def θ x) j
  rw [hreal]
  exact continuous_evalPrefix_relu d θ (Fin.last (L + 1))

end ReluSpecification

section HierarchicalCodes

/-- Binary activation prefix code for the first `l` hidden layers of a ReLU network with widths
`d : Fin (L + 2) → ℕ`. -/
@[expose]
public def ReluPrefixCode {L : ℕ} (d : Fin (L + 2) → ℕ) (l : ℕ) : Type :=
  (k : Fin l) → Fin (d ⟨min (k.val + 1) (L + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩) → Bool

/-- Full binary activation code across all `L` hidden layers of `reluSpec d`. -/
public abbrev ReluCode {L : ℕ} (d : Fin (L + 2) → ℕ) : Type :=
  ReluPrefixCode d L

public instance instFintypeReluPrefixCode {L : ℕ} (d : Fin (L + 2) → ℕ) (l : ℕ) :
    Fintype (ReluPrefixCode d l) :=
  Pi.instFintype

public instance instDecidableEqReluPrefixCode {L : ℕ} (d : Fin (L + 2) → ℕ) (l : ℕ) :
    DecidableEq (ReluPrefixCode d l) :=
  inferInstanceAs (DecidableEq ((k : Fin l) →
    Fin (d ⟨min (k.val + 1) (L + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩) → Bool))

@[ext]
public theorem ReluPrefixCode.ext {L l : ℕ} {d : Fin (L + 2) → ℕ}
    {p q : ReluPrefixCode d l} (h : ∀ k j, p k j = q k j) : p = q :=
  funext fun k ↦ funext (h k)

/-- Empty prefix code for `l = 0`. -/
@[expose]
public def emptyPrefixCode {L : ℕ} (d : Fin (L + 2) → ℕ) : ReluPrefixCode d 0 :=
  fun k ↦ Fin.elim0 k

/-- Drop the last layer from an `(l + 1)`-layer prefix code. -/
@[expose]
public def initCode {L l : ℕ} {d : Fin (L + 2) → ℕ} (p : ReluPrefixCode d (l + 1)) :
    ReluPrefixCode d l :=
  fun k ↦ p k.castSucc

/-- Extract the `l`-th layer bit-vector from an `(l + 1)`-layer prefix code (when `l + 1 ≤ L + 1`).
-/
@[expose]
public def lastCode {L l : ℕ} {d : Fin (L + 2) → ℕ} (hl : l + 1 ≤ L + 1)
    (p : ReluPrefixCode d (l + 1)) :
    Fin (d ⟨l + 1, Nat.lt_succ_of_le hl⟩) → Bool :=
  fun j ↦
    p (Fin.last l) ⟨j.val, lt_of_lt_of_eq j.isLt (congrArg d (Fin.ext (by simp [min_eq_left hl])))⟩

/-- Append one hidden layer bit-vector `c` onto a length-`l` prefix code `p`. -/
@[expose]
public def snocCode {L l : ℕ} {d : Fin (L + 2) → ℕ} (hl : l + 1 ≤ L + 1)
    (p : ReluPrefixCode d l) (c : Fin (d ⟨l + 1, Nat.lt_succ_of_le hl⟩) → Bool) :
    ReluPrefixCode d (l + 1) :=
  fun k ↦
    if hk : k.val < l then
      p ⟨k.val, hk⟩
    else
      fun j ↦ c ⟨j.val, by
        have hk_lt := k.isLt
        have hk_eq : k.val = l := by omega
        exact lt_of_lt_of_eq j.isLt (congrArg d (Fin.ext (by simp [hk_eq, min_eq_left hl])))⟩

@[simp]
public lemma initCode_snocCode {L l : ℕ} {d : Fin (L + 2) → ℕ} (hl : l + 1 ≤ L + 1)
    (p : ReluPrefixCode d l) (c : Fin (d ⟨l + 1, Nat.lt_succ_of_le hl⟩) → Bool) :
    initCode (snocCode hl p c) = p := by
  ext k j
  simp [initCode, snocCode, k.isLt]

@[simp]
public lemma lastCode_snocCode {L l : ℕ} {d : Fin (L + 2) → ℕ} (hl : l + 1 ≤ L + 1)
    (p : ReluPrefixCode d l) (c : Fin (d ⟨l + 1, Nat.lt_succ_of_le hl⟩) → Bool) :
    lastCode hl (snocCode hl p c) = c := by
  ext j
  simp [lastCode, snocCode]

@[simp]
public lemma snocCode_initCode_lastCode {L l : ℕ} {d : Fin (L + 2) → ℕ} (hl : l + 1 ≤ L + 1)
    (p : ReluPrefixCode d (l + 1)) :
    snocCode hl (initCode p) (lastCode hl p) = p := by
  ext k j
  by_cases hk : k.val < l
  · simp only [snocCode, hk, ↓reduceDIte, initCode]
    rfl
  · have hlt := k.isLt
    have hk_val : k.val = l := by omega
    have hk_eq : k = Fin.last l := Fin.ext (hk_val.trans (Fin.val_last l).symm)
    subst hk_eq
    simp [snocCode, lastCode]

/-- Transport a prefix code across an equality of layer indices `l₁ = l₂`. -/
@[expose]
public def castPrefix {L l₁ l₂ : ℕ} {d : Fin (L + 2) → ℕ} (h : l₁ = l₂)
    (p : ReluPrefixCode d l₁) : ReluPrefixCode d l₂ :=
  fun k ↦ p ⟨k.val, h ▸ k.isLt⟩

@[simp]
public lemma castPrefix_rfl {L l : ℕ} {d : Fin (L + 2) → ℕ} (p : ReluPrefixCode d l) :
    castPrefix rfl p = p := rfl

end HierarchicalCodes

section EffectiveLinearModels

/-- Zero-mask the rows of matrix `W` according to a binary activation vector `c`. -/
@[expose]
public def maskRows {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → Bool) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if c i then W i j else 0

public lemma maskRows_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → Bool) :
    maskRows W c = Matrix.of fun i j ↦ if c i then W i j else 0 := rfl

@[simp, grind =]
public lemma maskRows_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → Bool)
    (i : Fin m) (j : Fin n) :
    maskRows W c i j = if c i then W i j else 0 := rfl

/-- Zero-mask the entries of bias vector `b` according to a binary activation vector `c`. -/
@[expose]
public def maskVec {m : ℕ} (b : Fin m → ℝ) (c : Fin m → Bool) : Fin m → ℝ :=
  fun i ↦ if c i then b i else 0

public lemma maskVec_def {m : ℕ} (b : Fin m → ℝ) (c : Fin m → Bool) :
    maskVec b c = fun i ↦ if c i then b i else 0 := rfl

@[simp, grind =]
public lemma maskVec_apply {m : ℕ} (b : Fin m → ℝ) (c : Fin m → Bool) (i : Fin m) :
    maskVec b c i = if c i then b i else 0 := rfl

public lemma maskRows_mulVec_add_maskVec {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin m → Bool) (x : Fin n → ℝ)
    (hx : x ∈ signPolytope (fun i ↦ W i) b c) :
    (fun i ↦ Real.relu ((W *ᵥ x + b) i)) = maskRows W c *ᵥ x + maskVec b c := by
  ext i
  have hi := (mem_signPolytope_iff_branch.mp hx) i
  have hdot : dotProduct (W i) x + b i = (W *ᵥ x + b) i := rfl
  cases hci : c i
  · have hle : (W *ᵥ x + b) i ≤ 0 := hdot ▸ hi.2 hci
    rw [Real.relu_of_nonpos hle]
    simp [hci, mulVec, dotProduct]
  · have hge : 0 ≤ (W *ᵥ x + b) i := hdot ▸ hi.1 hci
    rw [Real.relu_of_nonneg hge]
    simp [hci, mulVec, dotProduct]

/-- Weight matrix at layer `l ≤ L` of `reluSpec d`. -/
@[expose]
public def layerWeight {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (l : ℕ) (hl : l ≤ L) :
    Matrix (Fin (d ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ hl)⟩))
      (Fin (d ⟨l, Nat.lt_succ_of_le (Nat.le_succ_of_le hl)⟩)) ℝ :=
  (θ ⟨l, Nat.lt_succ_of_le hl⟩).1

public lemma layerWeight_def {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (l : ℕ) (hl : l ≤ L) :
    layerWeight d θ l hl = (θ ⟨l, Nat.lt_succ_of_le hl⟩).1 := rfl

/-- Bias vector at layer `l ≤ L` of `reluSpec d`. -/
@[expose]
public def layerBias {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (l : ℕ) (hl : l ≤ L) :
    Fin (d ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ hl)⟩) → ℝ :=
  (θ ⟨l, Nat.lt_succ_of_le hl⟩).2

public lemma layerBias_def {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (l : ℕ) (hl : l ≤ L) :
    layerBias d θ l hl = (θ ⟨l, Nat.lt_succ_of_le hl⟩).2 := rfl

/-- Recursive effective pre-activation weight matrix and bias vector `(Ŵ^{l+1}, b̂^{l+1})` for
layer `l ≤ L` under prefix code `p : ReluPrefixCode d l`. For `l = L`, this yields the local
affine output model `(Ŵ^o, b̂^o)`. -/
@[expose]
public def effSystem {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters) :
    (l : ℕ) → (hl : l ≤ L) → ReluPrefixCode d l →
      Matrix (Fin (d ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ hl)⟩)) (Fin (d 0)) ℝ ×
        (Fin (d ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ hl)⟩) → ℝ)
  | 0, hl, _ => (layerWeight d θ 0 hl, layerBias d θ 0 hl)
  | l + 1, hl, p =>
    let hl' : l ≤ L := Nat.le_of_succ_le hl
    let prev := effSystem d θ l hl' (initCode p)
    let cl := lastCode (Nat.succ_le_succ hl') p
    let wTilde := maskRows prev.1 cl
    let bTilde := maskVec prev.2 cl
    (layerWeight d θ (l + 1) hl * wTilde,
      layerWeight d θ (l + 1) hl *ᵥ bTilde + layerBias d θ (l + 1) hl)

/-- Effective weight matrix `Ŵ^{l+1}` at layer `l ≤ L` under prefix code `p`. -/
@[expose]
public def effWeight {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (l : ℕ) (hl : l ≤ L) (p : ReluPrefixCode d l) :
    Matrix (Fin (d ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ hl)⟩)) (Fin (d 0)) ℝ :=
  (effSystem d θ l hl p).1

public lemma effWeight_def {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (l : ℕ) (hl : l ≤ L) (p : ReluPrefixCode d l) :
    effWeight d θ l hl p = (effSystem d θ l hl p).1 := rfl

/-- Effective bias vector `b̂^{l+1}` at layer `l ≤ L` under prefix code `p`. -/
@[expose]
public def effBias {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (l : ℕ) (hl : l ≤ L) (p : ReluPrefixCode d l) :
    Fin (d ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ hl)⟩) → ℝ :=
  (effSystem d θ l hl p).2

public lemma effBias_def {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (l : ℕ) (hl : l ≤ L) (p : ReluPrefixCode d l) :
    effBias d θ l hl p = (effSystem d θ l hl p).2 := rfl

/-- Zero-masked hidden weight matrix `W̃^{l+1}` at layer `l < L` under prefix code
`p : ReluPrefixCode d (l + 1)`. -/
@[expose]
public def maskedWeight {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (l : ℕ) (hl : l + 1 ≤ L) (p : ReluPrefixCode d (l + 1)) :
    Matrix (Fin (d ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.le_of_succ_le hl))⟩))
      (Fin (d 0)) ℝ :=
  maskRows (effWeight d θ l (Nat.le_of_succ_le hl) (initCode p))
    (lastCode (Nat.succ_le_succ (Nat.le_of_succ_le hl)) p)

public lemma maskedWeight_def {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (l : ℕ) (hl : l + 1 ≤ L) (p : ReluPrefixCode d (l + 1)) :
    maskedWeight d θ l hl p =
      maskRows (effWeight d θ l (Nat.le_of_succ_le hl) (initCode p))
        (lastCode (Nat.succ_le_succ (Nat.le_of_succ_le hl)) p) := rfl

@[simp, grind =]
public lemma maskedWeight_apply {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (l : ℕ) (hl : l + 1 ≤ L) (p : ReluPrefixCode d (l + 1))
    (i : Fin (d ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.le_of_succ_le hl))⟩))
    (j : Fin (d 0)) :
    maskedWeight d θ l hl p i j =
      if lastCode (Nat.succ_le_succ (Nat.le_of_succ_le hl)) p i then
        effWeight d θ l (Nat.le_of_succ_le hl) (initCode p) i j
      else 0 := rfl

/-- Zero-masked hidden bias vector `b̃^{l+1}` at layer `l < L` under prefix code
`p : ReluPrefixCode d (l + 1)`. -/
@[expose]
public def maskedBias {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (l : ℕ) (hl : l + 1 ≤ L) (p : ReluPrefixCode d (l + 1)) :
    Fin (d ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.le_of_succ_le hl))⟩) → ℝ :=
  maskVec (effBias d θ l (Nat.le_of_succ_le hl) (initCode p))
    (lastCode (Nat.succ_le_succ (Nat.le_of_succ_le hl)) p)

public lemma maskedBias_def {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (l : ℕ) (hl : l + 1 ≤ L) (p : ReluPrefixCode d (l + 1)) :
    maskedBias d θ l hl p =
      maskVec (effBias d θ l (Nat.le_of_succ_le hl) (initCode p))
        (lastCode (Nat.succ_le_succ (Nat.le_of_succ_le hl)) p) := rfl

@[simp, grind =]
public lemma maskedBias_apply {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (l : ℕ) (hl : l + 1 ≤ L) (p : ReluPrefixCode d (l + 1))
    (i : Fin (d ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.le_of_succ_le hl))⟩)) :
    maskedBias d θ l hl p i =
      if lastCode (Nat.succ_le_succ (Nat.le_of_succ_le hl)) p i then
        effBias d θ l (Nat.le_of_succ_le hl) (initCode p) i
      else 0 := rfl

@[simp]
public lemma effWeight_zero {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (hl : 0 ≤ L) (p : ReluPrefixCode d 0) :
    effWeight d θ 0 hl p = layerWeight d θ 0 hl := rfl

@[simp]
public lemma effBias_zero {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (hl : 0 ≤ L) (p : ReluPrefixCode d 0) :
    effBias d θ 0 hl p = layerBias d θ 0 hl := rfl

public lemma effWeight_succ {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    {l : ℕ} (hl : l + 1 ≤ L) (p : ReluPrefixCode d (l + 1)) :
    effWeight d θ (l + 1) hl p =
      layerWeight d θ (l + 1) hl * maskedWeight d θ l hl p := rfl

public lemma effBias_succ {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    {l : ℕ} (hl : l + 1 ≤ L) (p : ReluPrefixCode d (l + 1)) :
    effBias d θ (l + 1) hl p =
      layerWeight d θ (l + 1) hl *ᵥ maskedBias d θ l hl p + layerBias d θ (l + 1) hl := rfl

/-- Local affine output weight matrix `Ŵ^o` associated with full activation code `c : ReluCode d`.
-/
@[expose]
public def localOutWeight {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (c : ReluCode d) : Matrix (Fin (d (Fin.last (L + 1)))) (Fin (d 0)) ℝ :=
  effWeight d θ L le_rfl c

public lemma localOutWeight_def {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (c : ReluCode d) :
    localOutWeight d θ c = effWeight d θ L le_rfl c := rfl

@[simp, grind =]
public lemma localOutWeight_apply {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (c : ReluCode d) (i : Fin (d (Fin.last (L + 1)))) (j : Fin (d 0)) :
    localOutWeight d θ c i j = effWeight d θ L le_rfl c i j := rfl

/-- Local affine output bias vector `b̂^o` associated with full activation code `c : ReluCode d`. -/
@[expose]
public def localOutBias {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (c : ReluCode d) : Fin (d (Fin.last (L + 1))) → ℝ :=
  effBias d θ L le_rfl c

public lemma localOutBias_def {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (c : ReluCode d) :
    localOutBias d θ c = effBias d θ L le_rfl c := rfl

@[simp, grind =]
public lemma localOutBias_apply {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (c : ReluCode d) (i : Fin (d (Fin.last (L + 1)))) :
    localOutBias d θ c i = effBias d θ L le_rfl c i := rfl

/-- Hierarchical level-`l` local polytope `R^l_p` (`l ≤ L`) cut out by the first `l` hidden layers
under prefix code `p : ReluPrefixCode d l`. -/
@[expose]
public def localPolytope {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters) :
    (l : ℕ) → l ≤ L → ReluPrefixCode d l → Set (Fin (d 0) → ℝ)
  | 0, _, _ => univ
  | l + 1, hl, p =>
    let hl' : l ≤ L := Nat.le_of_succ_le hl
    localPolytope d θ l hl' (initCode p) ∩
      signPolytope
        (fun i ↦ effWeight d θ l hl' (initCode p) i)
        (effBias d θ l hl' (initCode p))
        (lastCode (Nat.succ_le_succ hl') p)

@[simp]
public lemma localPolytope_zero {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (hl : 0 ≤ L) (p : ReluPrefixCode d 0) :
    localPolytope d θ 0 hl p = univ := rfl

public lemma localPolytope_succ {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    {l : ℕ} (hl : l + 1 ≤ L) (p : ReluPrefixCode d (l + 1)) :
    localPolytope d θ (l + 1) hl p =
      localPolytope d θ l (Nat.le_of_succ_le hl) (initCode p) ∩
        signPolytope
          (fun i ↦ effWeight d θ l (Nat.le_of_succ_le hl) (initCode p) i)
          (effBias d θ l (Nat.le_of_succ_le hl) (initCode p))
          (lastCode (Nat.succ_le_succ (Nat.le_of_succ_le hl)) p) := rfl

public lemma localPolytope_castPrefix {L l₁ l₂ : ℕ} (h : l₁ = l₂) (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (hl₁ : l₁ ≤ L) (hl₂ : l₂ ≤ L) (p : ReluPrefixCode d l₁) :
    localPolytope d θ l₂ hl₂ (castPrefix h p) = localPolytope d θ l₁ hl₁ p := by
  subst h
  rfl

/-- Every hierarchical local polytope `localPolytope d θ l hl p` is convex. -/
public theorem convex_localPolytope {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (l : ℕ) (hl : l ≤ L) (p : ReluPrefixCode d l) :
    Convex ℝ (localPolytope d θ l hl p) := by
  induction l with
  | zero =>
    rw [localPolytope_zero]
    exact convex_univ
  | succ l ih =>
    rw [localPolytope_succ]
    exact (ih (Nat.le_of_succ_le hl) (initCode p)).inter (convex_signPolytope _ _ _)

/-- Every hierarchical local polytope `localPolytope d θ l hl p` is closed. -/
public theorem isClosed_localPolytope {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (l : ℕ) (hl : l ≤ L) (p : ReluPrefixCode d l) :
    IsClosed (localPolytope d θ l hl p) := by
  induction l with
  | zero =>
    rw [localPolytope_zero]
    exact isClosed_univ
  | succ l ih =>
    rw [localPolytope_succ]
    exact (ih (Nat.le_of_succ_le hl) (initCode p)).inter (isClosed_signPolytope _ _ _)

/-- Recursive hierarchical encoder computing the `l`-layer activation prefix code of `x`. -/
@[expose]
public noncomputable def encodeReluPrefix {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (x : Fin (d 0) → ℝ) :
    (l : ℕ) → l ≤ L → ReluPrefixCode d l
  | 0, _ => emptyPrefixCode d
  | l + 1, hl =>
    let hl' : l ≤ L := Nat.le_of_succ_le hl
    let prev := encodeReluPrefix d θ x l hl'
    let c := encodeHalfspaces
      (fun i ↦ effWeight d θ l hl' prev i)
      (effBias d θ l hl' prev)
      x
    snocCode (Nat.succ_le_succ hl') prev c

@[simp, grind =]
public lemma encodeReluPrefix_zero {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (x : Fin (d 0) → ℝ) (hl : 0 ≤ L) :
    encodeReluPrefix d θ x 0 hl = emptyPrefixCode d := rfl

public lemma encodeReluPrefix_succ {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (x : Fin (d 0) → ℝ) {l : ℕ} (hl : l + 1 ≤ L) :
    encodeReluPrefix d θ x (l + 1) hl =
      snocCode (Nat.succ_le_succ (Nat.le_of_succ_le hl))
        (encodeReluPrefix d θ x l (Nat.le_of_succ_le hl))
        (encodeHalfspaces
          (fun i ↦ effWeight d θ l (Nat.le_of_succ_le hl)
            (encodeReluPrefix d θ x l (Nat.le_of_succ_le hl)) i)
          (effBias d θ l (Nat.le_of_succ_le hl)
            (encodeReluPrefix d θ x l (Nat.le_of_succ_le hl)))
          x) := rfl

/-- Full hierarchical encoder `C(x) = C^1(x) ⋯ C^L(x)` mapping `x : Fin (d 0) → ℝ` to `ReluCode d`.
-/
@[expose]
public noncomputable def encodeRelu {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (x : Fin (d 0) → ℝ) : ReluCode d :=
  encodeReluPrefix d θ x L le_rfl

public lemma encodeRelu_def {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (x : Fin (d 0) → ℝ) :
    encodeRelu d θ x = encodeReluPrefix d θ x L le_rfl := rfl

@[simp, grind =]
public lemma encodeRelu_apply {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (x : Fin (d 0) → ℝ) (l : Fin L) :
    encodeRelu d θ x l = encodeReluPrefix d θ x L le_rfl l := rfl

/-- Every input `x` belongs to the hierarchical local polytope `localPolytope d θ l hl
(encodeReluPrefix d θ x l hl)` at every level `l ≤ L`. -/
public theorem mem_localPolytope_encodeReluPrefix {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (x : Fin (d 0) → ℝ) (l : ℕ) (hl : l ≤ L) :
    x ∈ localPolytope d θ l hl (encodeReluPrefix d θ x l hl) := by
  induction l with
  | zero =>
    simp [encodeReluPrefix]
  | succ l ih =>
    rw [encodeReluPrefix, localPolytope_succ]
    simp only [initCode_snocCode, lastCode_snocCode]
    exact ⟨ih (Nat.le_of_succ_le hl), mem_signPolytope_encodeHalfspaces _ _ x⟩

/-- Every input `x` belongs to its full level-`L` local polytope `localPolytope d θ L le_rfl
(encodeRelu d θ x)`. -/
public theorem mem_localPolytope_encodeRelu {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (x : Fin (d 0) → ℝ) :
    x ∈ localPolytope d θ L le_rfl (encodeRelu d θ x) :=
  mem_localPolytope_encodeReluPrefix d θ x L le_rfl

private def preActAt {L : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (l : ℕ) (hl : l ≤ L) (x : Fin (d 0) → ℝ) :
    Fin (d ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ hl)⟩) → ℝ :=
  layerWeight d θ l hl *ᵥ
      ((reluSpec d).evalPrefix θ x ⟨l, Nat.lt_succ_of_le (Nat.le_succ_of_le hl)⟩) +
    layerBias d θ l hl

private lemma preActAt_eq_effSystem {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (l : ℕ) (hl : l ≤ L) (p : ReluPrefixCode d l)
    (x : Fin (d 0) → ℝ) (hx : x ∈ localPolytope d θ l hl p) :
    preActAt d θ l hl x = effWeight d θ l hl p *ᵥ x + effBias d θ l hl p := by
  induction l with
  | zero =>
    simp only [preActAt, effWeight, effBias, effSystem]
    exact congrArg (fun v : Fin (d 0) → ℝ ↦ layerWeight d θ 0 hl *ᵥ v + layerBias d θ 0 hl)
      ((reluSpec d).evalPrefix_zero θ x)
  | succ l ih =>
    rw [localPolytope_succ] at hx
    rcases hx with ⟨hx_prev, hx_cur⟩
    have hl' : l ≤ L := Nat.le_of_succ_le hl
    have ih_eq := ih hl' (initCode p) hx_prev
    have hact_prev :
        (reluSpec d).evalPrefix θ x ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ hl')⟩ =
          fun i ↦ Real.relu (preActAt d θ l hl' x i) := by
      ext j
      have hev : (reluSpec d).evalPrefix θ x
          ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ hl')⟩ j =
          (reluSpec d).layerActivation ⟨l, Nat.lt_succ_of_le hl'⟩
            (((θ ⟨l, Nat.lt_succ_of_le hl'⟩).1 *ᵥ
              (reluSpec d).evalPrefix θ x
                ⟨l, Nat.lt_succ_of_le (Nat.le_succ_of_le hl')⟩) j +
              (θ ⟨l, Nat.lt_succ_of_le hl'⟩).2 j) :=
        congrFun ((reluSpec d).evalPrefix_succ θ x ⟨l, Nat.lt_succ_of_le hl'⟩) j
      have hlt : l + 1 < L + 1 := Nat.lt_succ_of_le hl
      rw [(reluSpec d).layerActivation_of_lt ⟨l, Nat.lt_succ_of_le hl'⟩ hlt] at hev
      exact hev
    have hmask :
        (fun i ↦ Real.relu (preActAt d θ l hl' x i)) =
          maskedWeight d θ l hl p *ᵥ x + maskedBias d θ l hl p := by
      rw [ih_eq]
      exact maskRows_mulVec_add_maskVec _ _ _ x hx_cur
    simp only [preActAt, effWeight_succ, effBias_succ, maskedWeight, maskedBias]
    rw [hact_prev, hmask, mulVec_add, mulVec_mulVec]
    exact add_assoc _ _ _

/-- Exact hidden-layer zero-masking equivalence at layer `l + 1 ≤ L`: on `localPolytope d θ (l + 1)
hl p`, the post-activation vector at layer `l + 1` equals `maskedWeight d θ l hl p *ᵥ x +
maskedBias d θ l hl p`. -/
public theorem evalPrefix_succ_eq_masked {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) {l : ℕ} (hl : l + 1 ≤ L) (p : ReluPrefixCode d (l + 1))
    {x : Fin (d 0) → ℝ} (hx : x ∈ localPolytope d θ (l + 1) hl p) :
    (reluSpec d).evalPrefix θ x
        ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.le_of_succ_le hl))⟩ =
      maskedWeight d θ l hl p *ᵥ x + maskedBias d θ l hl p := by
  have hl' : l ≤ L := Nat.le_of_succ_le hl
  rw [localPolytope_succ] at hx
  rcases hx with ⟨hx_prev, hx_cur⟩
  have hpre := preActAt_eq_effSystem d θ l hl' (initCode p) x hx_prev
  ext j
  have hev := congrFun ((reluSpec d).evalPrefix_succ θ x ⟨l, Nat.lt_succ_of_le hl'⟩) j
  have hlt : l + 1 < L + 1 := Nat.lt_succ_of_le hl
  rw [(reluSpec d).layerActivation_of_lt ⟨l, Nat.lt_succ_of_le hl'⟩ hlt] at hev
  have hact : (fun i ↦ Real.relu (preActAt d θ l hl' x i)) =
      maskedWeight d θ l hl p *ᵥ x + maskedBias d θ l hl p := by
    rw [hpre]
    exact maskRows_mulVec_add_maskVec _ _ _ x hx_cur
  exact hev.trans (congrFun hact j)

/-- Exact local affine representation of a multilayer ReLU network: on every level-`L` local
polytope `localPolytope d θ L le_rfl c`, `(reluSpec d).realize θ x` equals the affine map
`localOutWeight d θ c *ᵥ x + localOutBias d θ c`. -/
public theorem realize_eq_localOut_of_mem_localPolytope {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (c : ReluCode d) {x : Fin (d 0) → ℝ}
    (hx : x ∈ localPolytope d θ L le_rfl c) :
    (reluSpec d).realize θ x = localOutWeight d θ c *ᵥ x + localOutBias d θ c := by
  have hpre := preActAt_eq_effSystem d θ L le_rfl c x hx
  have hreal : (reluSpec d).realize θ x = preActAt d θ L le_rfl x := by
    ext j
    exact congrFun ((reluSpec d).realize_succ θ x) j
  exact hreal.trans hpre

end EffectiveLinearModels

section HierarchicalTraversal

/-- Two `(l + 1)`-layer prefix codes `p` and `p'` are level-`(l + 1)` one-adjacent within `B`
when they share the same `l`-layer prefix `initCode p = initCode p'` and their `(l + 1)`-st layer
bit-vectors are one-adjacent within `B ∩ localPolytope d θ l hl' (initCode p)`. -/
@[expose]
public def IsLevelOneAdjacent {L l : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (hl : l + 1 ≤ L) (B : Set (Fin (d 0) → ℝ)) (p p' : ReluPrefixCode d (l + 1)) : Prop :=
  initCode p = initCode p' ∧
  IsOneAdjacentIn
    (fun i ↦ effWeight d θ l (Nat.le_of_succ_le hl) (initCode p) i)
    (effBias d θ l (Nat.le_of_succ_le hl) (initCode p))
    (B ∩ localPolytope d θ l (Nat.le_of_succ_le hl) (initCode p))
    (lastCode (Nat.succ_le_succ (Nat.le_of_succ_le hl)) p)
    (lastCode (Nat.succ_le_succ (Nat.le_of_succ_le hl)) p')

public lemma isLevelOneAdjacent_def {L l : ℕ} (d : Fin (L + 2) → ℕ) (θ : (reluSpec d).Parameters)
    (hl : l + 1 ≤ L) (B : Set (Fin (d 0) → ℝ)) (p p' : ReluPrefixCode d (l + 1)) :
    IsLevelOneAdjacent d θ hl B p p' =
      (initCode p = initCode p' ∧
        IsOneAdjacentIn
          (fun i ↦ effWeight d θ l (Nat.le_of_succ_le hl) (initCode p) i)
          (effBias d θ l (Nat.le_of_succ_le hl) (initCode p))
          (B ∩ localPolytope d θ l (Nat.le_of_succ_le hl) (initCode p))
          (lastCode (Nat.succ_le_succ (Nat.le_of_succ_le hl)) p)
          (lastCode (Nat.succ_le_succ (Nat.le_of_succ_le hl)) p')) := rfl

@[simp, grind =]
public theorem isLevelOneAdjacent_iff {L l : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (hl : l + 1 ≤ L) (B : Set (Fin (d 0) → ℝ))
    (p p' : ReluPrefixCode d (l + 1)) :
    IsLevelOneAdjacent d θ hl B p p' ↔
      initCode p = initCode p' ∧
      IsOneAdjacentIn
        (fun i ↦ effWeight d θ l (Nat.le_of_succ_le hl) (initCode p) i)
        (effBias d θ l (Nat.le_of_succ_le hl) (initCode p))
        (B ∩ localPolytope d θ l (Nat.le_of_succ_le hl) (initCode p))
        (lastCode (Nat.succ_le_succ (Nat.le_of_succ_le hl)) p)
        (lastCode (Nat.succ_le_succ (Nat.le_of_succ_le hl)) p') := Iff.rfl

public theorem isLevelOneAdjacent_symm {L l : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (hl : l + 1 ≤ L) (B : Set (Fin (d 0) → ℝ))
    {p p' : ReluPrefixCode d (l + 1)} (h : IsLevelOneAdjacent d θ hl B p p') :
    IsLevelOneAdjacent d θ hl B p' p := by
  rcases h with ⟨hinit, hadj⟩
  refine ⟨hinit.symm, ?_⟩
  rw [← hinit]
  exact isOneAdjacentIn_symm _ _ _ hadj

/-- Any two `(l + 1)`-layer prefix codes sharing the same `l`-layer prefix whose level-`(l + 1)`
local polytopes intersect a convex domain `B` are connected by a finite chain of level-`(l + 1)`
one-adjacent transitions in `B`. -/
public theorem reachable_isLevelOneAdjacent_of_convex {L l : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (hl : l + 1 ≤ L) {B : Set (Fin (d 0) → ℝ)} (hB : Convex ℝ B)
    {p p' : ReluPrefixCode d (l + 1)} (hinit : initCode p = initCode p')
    (hp : (B ∩ localPolytope d θ (l + 1) hl p).Nonempty)
    (hp' : (B ∩ localPolytope d θ (l + 1) hl p').Nonempty) :
    Relation.ReflTransGen (IsLevelOneAdjacent d θ hl B) p p' := by
  have hl' : l ≤ L := Nat.le_of_succ_le hl
  have hBl_conv : Convex ℝ (B ∩ localPolytope d θ l hl' (initCode p)) :=
    hB.inter (convex_localPolytope d θ l hl' (initCode p))
  have hp_sign :
      ((B ∩ localPolytope d θ l hl' (initCode p)) ∩
        signPolytope
          (fun i ↦ effWeight d θ l hl' (initCode p) i)
          (effBias d θ l hl' (initCode p))
          (lastCode (Nat.succ_le_succ hl') p)).Nonempty := by
    rcases hp with ⟨x, hxB, hxP⟩
    rw [localPolytope_succ] at hxP
    exact ⟨x, ⟨hxB, hxP.1⟩, hxP.2⟩
  have hp'_sign :
      ((B ∩ localPolytope d θ l hl' (initCode p)) ∩
        signPolytope
          (fun i ↦ effWeight d θ l hl' (initCode p) i)
          (effBias d θ l hl' (initCode p))
          (lastCode (Nat.succ_le_succ hl') p')).Nonempty := by
    rcases hp' with ⟨x, hxB, hxP⟩
    rw [localPolytope_succ, ← hinit] at hxP
    exact ⟨x, ⟨hxB, hxP.1⟩, hxP.2⟩
  have hreach := reachable_oneAdjacentIn_of_convex
    (fun i ↦ effWeight d θ l hl' (initCode p) i)
    (effBias d θ l hl' (initCode p))
    hBl_conv hp_sign hp'_sign
  have hlift : ∀ c : Fin (d ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ hl')⟩) → Bool,
      Relation.ReflTransGen
        (IsOneAdjacentIn
          (fun i ↦ effWeight d θ l hl' (initCode p) i)
          (effBias d θ l hl' (initCode p))
          (B ∩ localPolytope d θ l hl' (initCode p)))
        (lastCode (Nat.succ_le_succ hl') p) c →
      Relation.ReflTransGen (IsLevelOneAdjacent d θ hl B)
        p (snocCode (Nat.succ_le_succ hl') (initCode p) c) := by
    intro c hc
    induction hc with
    | refl =>
      rw [snocCode_initCode_lastCode]
    | @tail u v _ huv ih =>
      refine Relation.ReflTransGen.tail ih ?_
      refine ⟨by simp, ?_⟩
      simpa [initCode_snocCode, lastCode_snocCode] using huv
  have hfin := hlift (lastCode (Nat.succ_le_succ hl') p') hreach
  rwa [hinit, snocCode_initCode_lastCode] at hfin

private noncomputable def hierarchicalTraverseAux {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (B : Set (Fin (d 0) → ℝ)) :
    (l rem : ℕ) → (hl : l + rem = L) → ReluPrefixCode d l → (Fin (d 0) → ℝ) →
      Finset (ReluCode d)
  | l, 0, hl, p, _ => {castPrefix hl p}
  | l, rem + 1, hl, p, x =>
    by
      classical
      have hl' : l ≤ L := by omega
      let Bl : Set (Fin (d 0) → ℝ) := B ∩ localPolytope d θ l hl' p
      let levelSet : Finset (Fin (d ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ hl')⟩) → Bool) :=
        bfsTraverseHalfspaces
          (fun i ↦ effWeight d θ l hl' p i)
          (effBias d θ l hl' p)
          Bl
          x
      exact levelSet.biUnion fun cl ↦
        if hne : (Bl ∩ signPolytope
            (fun i ↦ effWeight d θ l hl' p i)
            (effBias d θ l hl' p)
            cl).Nonempty then
          hierarchicalTraverseAux d θ B (l + 1) rem (by omega)
            (snocCode (Nat.succ_le_succ hl') p cl) hne.some
        else
          ∅

/-- Prefix-passing hierarchical BFS traversal of all non-empty level-`L` local polytopes of
`reluSpec d` overlapping a convex domain `B`, starting from `x₀ ∈ B`. -/
public noncomputable def hierarchicalTraverse {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (B : Set (Fin (d 0) → ℝ)) (x₀ : Fin (d 0) → ℝ) :
    Finset (ReluCode d) :=
  hierarchicalTraverseAux d θ B 0 L (zero_add L) (emptyPrefixCode d) x₀

private def HasPrefix {L l : ℕ} {d : Fin (L + 2) → ℕ} (hl : l ≤ L)
    (p : ReluPrefixCode d l) (q : ReluCode d) : Prop :=
  ∀ (k : Fin l), q ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ = p k

private lemma hasPrefix_zero {L : ℕ} {d : Fin (L + 2) → ℕ} (p : ReluPrefixCode d 0)
    (q : ReluCode d) : HasPrefix (Nat.zero_le L) p q :=
  fun k ↦ Fin.elim0 k

private lemma hasPrefix_cast {L l : ℕ} {d : Fin (L + 2) → ℕ} (hl : l + 0 = L)
    (p : ReluPrefixCode d l) (q : ReluCode d) :
    HasPrefix (by omega : l ≤ L) p q ↔ q = castPrefix hl p := by
  refine ⟨fun hp ↦ ?_, fun hq k ↦ ?_⟩
  · ext k j
    exact congrFun (hp ⟨k.val, by omega⟩) j
  · subst hq
    rfl

private lemma hasPrefix_snoc_iff {L l : ℕ} {d : Fin (L + 2) → ℕ} (hl : l + 1 ≤ L)
    (p : ReluPrefixCode d l)
    (cl : Fin (d ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.le_of_succ_le hl))⟩) → Bool)
    (q : ReluCode d) :
    HasPrefix hl (snocCode (Nat.succ_le_succ (Nat.le_of_succ_le hl)) p cl) q ↔
      HasPrefix (Nat.le_of_succ_le hl) p q ∧
      cl = (fun j ↦ q ⟨l, Nat.lt_of_lt_of_le (Nat.lt_succ_self l) hl⟩
        ⟨j.val, by simp [min_eq_left (Nat.le_succ_of_le hl)]⟩) := by
  refine ⟨fun hp ↦ ⟨fun k ↦ ?_, ?_⟩, fun ⟨hp, hcl⟩ k ↦ ?_⟩
  · have hk := hp k.castSucc
    simpa [snocCode, k.isLt] using hk
  · ext j
    have hl_mem := congrFun (hp (Fin.last l))
      ⟨j.val, by simp [min_eq_left (Nat.le_succ_of_le hl)]⟩
    simpa [snocCode] using hl_mem.symm
  · by_cases hk : k.val < l
    · have hp' := hp ⟨k.val, hk⟩
      simpa [snocCode, hk] using hp'
    · have hlt := k.isLt
      have hk_val : k.val = l := by omega
      have hk_eq : k = Fin.last l := Fin.ext (hk_val.trans (Fin.val_last l).symm)
      subst hk_eq
      subst hcl
      simp only [snocCode, hk, ↓reduceDIte]
      rfl

private lemma localPolytope_subset_of_hasPrefix {L l : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) (hl : l ≤ L) (p : ReluPrefixCode d l)
    (q : ReluCode d) (hpq : HasPrefix hl p q) :
    localPolytope d θ L le_rfl q ⊆ localPolytope d θ l hl p := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ L) (hlm : l ≤ m),
      ∀ (r : ReluPrefixCode d m), (∀ k : Fin l, ∀ hk : k.val < m, r ⟨k.val, hk⟩ = p k) →
        localPolytope d θ m hm r ⊆ localPolytope d θ l hl p := by
    intro m
    induction m with
    | zero =>
      intro hm hlm r _
      have hl0 : l = 0 := by omega
      subst hl0
      rw [localPolytope_zero]
      exact subset_univ _
    | succ m ih =>
      intro hm hlm r hr
      by_cases hlm_eq : l = m + 1
      · subst hlm_eq
        have hrp : r = p := by
          ext k j
          exact congrFun (hr k k.isLt) j
        rw [hrp]
      · have hle : l ≤ m := by omega
        rw [localPolytope_succ]
        refine inter_subset_left.trans (ih (Nat.le_of_succ_le hm) hle (initCode r) fun k hk ↦ ?_)
        exact hr k (Nat.lt_succ_of_lt hk)
  exact hgen L le_rfl hl q fun k _ ↦ hpq k

private lemma mem_hierarchicalTraverseAux_iff {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) {B : Set (Fin (d 0) → ℝ)} (hB : Convex ℝ B) :
    ∀ (rem l : ℕ) (hl : l + rem = L) (p : ReluPrefixCode d l) (x : Fin (d 0) → ℝ),
      x ∈ B ∩ localPolytope d θ l (by omega) p →
      ∀ (q : ReluCode d),
      q ∈ hierarchicalTraverseAux d θ B l rem hl p x ↔
        HasPrefix (by omega) p q ∧ (B ∩ localPolytope d θ L le_rfl q).Nonempty := by
  intro rem
  induction rem with
  | zero =>
    intro l hl p x hx q
    rw [hierarchicalTraverseAux, Finset.mem_singleton, hasPrefix_cast hl p q]
    refine ⟨fun hq ↦ ⟨hq, ⟨x, ?_⟩⟩, fun hq ↦ hq.1⟩
    subst hq
    refine ⟨hx.1, ?_⟩
    rw [localPolytope_castPrefix hl]
    exact hx.2
  | succ rem ih =>
    intro l hl p x hx q
    have hl' : l ≤ L := by omega
    have hsucc : l + 1 ≤ L := by omega
    let Bl : Set (Fin (d 0) → ℝ) := B ∩ localPolytope d θ l hl' p
    have hBl_conv : Convex ℝ Bl := hB.inter (convex_localPolytope d θ l hl' p)
    rw [hierarchicalTraverseAux]
    simp only [Finset.mem_biUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨cl, _, hq_sub⟩
      split_ifs at hq_sub with hne
      · have hx_hat : hne.some ∈ B ∩ localPolytope d θ (l + 1) hsucc
            (snocCode (Nat.succ_le_succ hl') p cl) := by
          rcases hne.some_mem with ⟨⟨hxB, hxP⟩, hxS⟩
          refine ⟨hxB, ?_⟩
          rw [localPolytope_succ]
          simpa using ⟨hxP, hxS⟩
        obtain ⟨hp_snoc, hq_ne⟩ :=
          (ih (l + 1) (by omega) (snocCode (Nat.succ_le_succ hl') p cl)
            hne.some hx_hat q).mp hq_sub
        exact ⟨((hasPrefix_snoc_iff hsucc p cl q).mp hp_snoc).1, hq_ne⟩
      · simp at hq_sub
    · rintro ⟨hpq, hq_ne⟩
      let cl : Fin (d ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_succ hl')⟩) → Bool :=
        fun j ↦ q ⟨l, Nat.lt_of_lt_of_le (Nat.lt_succ_self l) hsucc⟩
          ⟨j.val, by simp [min_eq_left (Nat.le_succ_of_le hsucc)]⟩
      have hp_snoc : HasPrefix hsucc (snocCode (Nat.succ_le_succ hl') p cl) q :=
        (hasPrefix_snoc_iff hsucc p cl q).mpr ⟨hpq, rfl⟩
      have hsub_q : localPolytope d θ L le_rfl q ⊆
          localPolytope d θ (l + 1) hsucc (snocCode (Nat.succ_le_succ hl') p cl) :=
        localPolytope_subset_of_hasPrefix d θ hsucc _ q hp_snoc
      have hne : (Bl ∩ signPolytope
          (fun i ↦ effWeight d θ l hl' p i)
          (effBias d θ l hl' p)
          cl).Nonempty := by
        rcases hq_ne with ⟨y, hyB, hyQ⟩
        have hy_snoc := hsub_q hyQ
        rw [localPolytope_succ] at hy_snoc
        simp only [initCode_snocCode, lastCode_snocCode] at hy_snoc
        exact ⟨y, ⟨hyB, hy_snoc.1⟩, hy_snoc.2⟩
      have hcl_bfs : cl ∈ bfsTraverseHalfspaces
          (fun i ↦ effWeight d θ l hl' p i)
          (effBias d θ l hl' p)
          Bl
          x :=
        (mem_bfsTraverseHalfspaces_iff hBl_conv hx).mpr hne
      refine ⟨cl, hcl_bfs, ?_⟩
      split_ifs with hne'
      · have hx_hat : hne'.some ∈ B ∩ localPolytope d θ (l + 1) hsucc
            (snocCode (Nat.succ_le_succ hl') p cl) := by
          rcases hne'.some_mem with ⟨⟨hxB, hxP⟩, hxS⟩
          refine ⟨hxB, ?_⟩
          rw [localPolytope_succ]
          simpa using ⟨hxP, hxS⟩
        exact (ih (l + 1) (by omega) (snocCode (Nat.succ_le_succ hl') p cl)
          hne'.some hx_hat q).mpr ⟨hp_snoc, hq_ne⟩
      · exact absurd hne hne'

/-- Thoroughness of prefix-passing hierarchical BFS: for any multilayer ReLU network `reluSpec d`,
any convex domain `B`, and any initial point `x₀ ∈ B`, `hierarchicalTraverse d θ B x₀` visits
every full activation code `c : ReluCode d` whose level-`L` local polytope intersects `B`. -/
public theorem mem_hierarchicalTraverse_iff {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) {B : Set (Fin (d 0) → ℝ)} (hB : Convex ℝ B)
    {x₀ : Fin (d 0) → ℝ} (hx₀ : x₀ ∈ B) {c : ReluCode d} :
    c ∈ hierarchicalTraverse d θ B x₀ ↔
      (B ∩ localPolytope d θ L le_rfl c).Nonempty := by
  have hx₀' : x₀ ∈ B ∩ localPolytope d θ 0 (Nat.zero_le L) (emptyPrefixCode d) := by
    simp [hx₀]
  have hiff := mem_hierarchicalTraverseAux_iff d θ hB L 0 (zero_add L)
    (emptyPrefixCode d) x₀ hx₀' c
  simpa [hierarchicalTraverse, hasPrefix_zero] using hiff

/-- Point coverage of prefix-passing hierarchical BFS: for every `x ∈ B`, there exists
`c ∈ hierarchicalTraverse d θ B x₀` such that `x ∈ localPolytope d θ L le_rfl c`. -/
public theorem exists_mem_hierarchicalTraverse_mem {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (reluSpec d).Parameters) {B : Set (Fin (d 0) → ℝ)} (hB : Convex ℝ B)
    {x₀ : Fin (d 0) → ℝ} (hx₀ : x₀ ∈ B) {x : Fin (d 0) → ℝ} (hx : x ∈ B) :
    ∃ c ∈ hierarchicalTraverse d θ B x₀, x ∈ localPolytope d θ L le_rfl c := by
  refine ⟨encodeRelu d θ x, ?_, mem_localPolytope_encodeRelu d θ x⟩
  rw [mem_hierarchicalTraverse_iff d θ hB hx₀]
  exact ⟨x, hx, mem_localPolytope_encodeRelu d θ x⟩

end HierarchicalTraversal

section MultilayerWitnesses

private lemma sum_fin_two {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    ∑ i, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn
  exact Fin.sum_univ_two f

private lemma sum_fin_one {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    ∑ i, f i = f ⟨0, by omega⟩ := by
  subst hn
  exact Fin.sum_univ_one f

/-- Concrete 2-hidden-layer ReLU MLP non-vacuity witness: a depth-3 network `d = ![2, 2, 1, 1]`
realizing `x ↦ Real.relu (Real.relu (x 0) + Real.relu (x 1) - 1)` on `Fin 2 → ℝ`, verifying
local affine equivalence and hierarchical traversal on `[-1, 1]^2`. -/
example :
    let d : Fin 4 → ℕ := ![2, 2, 1, 1]
    ∃ (θ : (reluSpec d).Parameters) (B : Set (Fin 2 → ℝ)),
      Convex ℝ B ∧
      (![0, 0] : Fin 2 → ℝ) ∈ B ∧
      (∀ c ∈ hierarchicalTraverse d θ B ![0, 0],
        (B ∩ localPolytope d θ 2 le_rfl c).Nonempty) ∧
      (∀ x : Fin 2 → ℝ,
        (reluSpec d).realize θ x ⟨0, by simp [d]⟩ =
          Real.relu (Real.relu (x 0) + Real.relu (x 1) - 1)) := by
  intro d
  let W0 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 1]]
  let b0 : Fin 2 → ℝ := ![0, 0]
  let W1 : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 1]]
  let b1 : Fin 1 → ℝ := ![-1]
  let W2 : Matrix (Fin 1) (Fin 1) ℝ := ![![1]]
  let b2 : Fin 1 → ℝ := ![0]
  let θ : (reluSpec d).Parameters := fun i ↦
    match i with
    | ⟨0, _⟩ => (W0, b0)
    | ⟨1, _⟩ => (W1, b1)
    | ⟨2, _⟩ => (W2, b2)
  let B : Set (Fin 2 → ℝ) := hypercubeBox ![-1, -1] ![1, 1]
  have hBconv : Convex ℝ B := convex_hypercubeBox _ _
  have h0B : (![0, 0] : Fin 2 → ℝ) ∈ B := by
    intro j; fin_cases j <;> norm_num
  refine ⟨θ, B, hBconv, h0B, ?_, ?_⟩
  · intro c hc
    exact (mem_hierarchicalTraverse_iff d θ hBconv h0B).mp hc
  · intro x
    have h0 : (reluSpec d).evalPrefix θ x 0 = x :=
      (reluSpec d).evalPrefix_zero θ x
    have h1 : (reluSpec d).evalPrefix θ x 1 = fun j ↦ Real.relu (x j) := by
      ext j
      have hev := congrFun ((reluSpec d).evalPrefix_succ θ x 0) j
      have hact : (reluSpec d).layerActivation 0 = Real.relu :=
        (reluSpec d).layerActivation_of_lt 0 (by decide)
      change (reluSpec d).evalPrefix θ x 1 j =
        (reluSpec d).layerActivation 0
          (((θ 0).1 *ᵥ (reluSpec d).evalPrefix θ x 0) j + (θ 0).2 j) at hev
      rw [hev, hact, h0]
      congr 1
      fin_cases j <;>
        · simp only [θ, W0, b0, mulVec, dotProduct]
          rw [sum_fin_two (by simp [d])]
          simp [d]
    have h2 : (reluSpec d).evalPrefix θ x 2 =
        fun _ ↦ Real.relu (Real.relu (x 0) + Real.relu (x 1) - 1) := by
      ext j
      fin_cases j
      have hev := congrFun ((reluSpec d).evalPrefix_succ θ x 1) ⟨0, by decide⟩
      have hact : (reluSpec d).layerActivation 1 = Real.relu :=
        (reluSpec d).layerActivation_of_lt 1 (by decide)
      change (reluSpec d).evalPrefix θ x 2 ⟨0, by decide⟩ =
        (reluSpec d).layerActivation 1
          (((θ 1).1 *ᵥ (reluSpec d).evalPrefix θ x 1) ⟨0, by decide⟩ +
            (θ 1).2 ⟨0, by decide⟩) at hev
      rw [hev, hact, h1]
      congr 1
      simp only [θ, W1, b1, mulVec, dotProduct]
      rw [sum_fin_two (by simp [d])]
      simp [d]
      ring
    have hreal := congrFun ((reluSpec d).realize_succ θ x) ⟨0, by simp [d]⟩
    change (reluSpec d).realize θ x ⟨0, by simp [d]⟩ =
      ((θ (Fin.last 2)).1 *ᵥ (reluSpec d).evalPrefix θ x 2) ⟨0, by decide⟩ +
        (θ (Fin.last 2)).2 ⟨0, by decide⟩ at hreal
    have hθ2 : θ (Fin.last 2) = (W2, b2) := rfl
    rw [hreal, hθ2, h2]
    simp only [W2, b2, mulVec, dotProduct]
    rw [sum_fin_one (by simp [d])]
    simp [d]

end MultilayerWitnesses

end PaperLib.Optimization
