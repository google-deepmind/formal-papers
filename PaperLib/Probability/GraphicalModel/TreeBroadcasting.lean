module

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Symmetric Binary Broadcasting on Regular Trees and Belief Propagation Exactness
Discrete laws, subtree Markov restrictions, exact BP recursions, Nishimori moment identities,
Bayes optimality, and leaf spin-sum moments on finite regular trees indexed by `ι`.

## References
- W. Evans, C. Kenyon, Y. Peres, L. J. Schulman, *Broadcasting on trees and the Ising model*,
  Ann. Appl. Probab. **10** (2000), no. 2, 410–433.
- S. Janson, E. Mossel, *Robust reconstruction on trees is determined by the second eigenvalue*,
  Ann. Probab. **32** (2004), no. 3B, 2630–2649.
- E. Mossel, J. Neeman, A. Sly, *Belief propagation, robust reconstruction and optimal recovery
  of block models*, Ann. Appl. Probab. **26** (2016), no. 4, 2211–2256.
* Samuel B. Hopkins, Anqi Li, *Adversarially-Robust Inference on Trees via Belief Propagation*,
  arXiv:2404.00768 (2024) (source licensed under CC BY 4.0).
-/
@[expose] public section
namespace ProbabilityTheory
open MeasureTheory
open scoped BigOperators ENNReal NNReal
/-! ### 1. Regular tree geometry and leaf configuration slicing -/
section TreeGeometry
/-- Vertex type $\mathbb{T}_t(\iota) = \bigsqcup_{s=0}^{t} \iota^s$ of the depth-$t$ tree. -/
abbrev TreeNode (ι : Type*) (t : ℕ) : Type _ := Σ s : Fin (t + 1), (Fin s.val → ι)
namespace TreeNode
/-- Root vertex $(0, \emptyset)$ of `TreeNode ι t`. -/
def root {ι : Type*} {t : ℕ} : TreeNode ι t := ⟨⟨0, Nat.zero_lt_succ t⟩, Fin.elim0⟩
theorem root_def {ι : Type*} {t : ℕ} :
    (root : TreeNode ι t) = ⟨⟨0, Nat.zero_lt_succ t⟩, Fin.elim0⟩ := rfl
@[simp, grind =] theorem root_fst {ι : Type*} {t : ℕ} : (root : TreeNode ι t).1 = 0 := Fin.ext rfl
@[simp, grind =] theorem root_snd {ι : Type*} {t : ℕ} : (root : TreeNode ι t).2 = Fin.elim0 := rfl
/-- Leaf vertex $(t, v)$ of `TreeNode ι t` indexed by an address $v : \mathrm{Fin}\,t \to \iota$. -/
def leaf {ι : Type*} {t : ℕ} (v : Fin t → ι) : TreeNode ι t := ⟨Fin.last t, v⟩
theorem leaf_def {ι : Type*} {t : ℕ} (v : Fin t → ι) : leaf v = ⟨Fin.last t, v⟩ := rfl
@[simp, grind =] theorem leaf_fst {ι : Type*} {t : ℕ} (v : Fin t → ι) :
    (leaf v).1 = Fin.last t := rfl
@[simp, grind =] theorem leaf_snd {ι : Type*} {t : ℕ} (v : Fin t → ι) : (leaf v).2 = v := rfl
@[simp] theorem leaf_elim0 {ι : Type*} (v : Fin 0 → ι) : leaf v = (root : TreeNode ι 0) :=
  Sigma.ext rfl (heq_of_eq (funext fun x ↦ x.elim0))
/-- Embedding of the $i$-th child subtree `TreeNode ι t` into `TreeNode ι (t + 1)`. -/
def child {ι : Type*} {t : ℕ} (i : ι) (x : TreeNode ι t) : TreeNode ι (t + 1) :=
  ⟨x.1.succ, Fin.cons i x.2⟩
theorem child_def {ι : Type*} {t : ℕ} (i : ι) (x : TreeNode ι t) :
    child i x = ⟨x.1.succ, Fin.cons i x.2⟩ := rfl
@[simp, grind =] theorem child_fst {ι : Type*} {t : ℕ} (i : ι) (x : TreeNode ι t) :
    (child i x).1 = x.1.succ := rfl
@[simp, grind =] theorem child_snd {ι : Type*} {t : ℕ} (i : ι) (x : TreeNode ι t) :
    (child i x).2 = Fin.cons i x.2 := rfl
@[simp, grind =] theorem child_leaf {ι : Type*} {t : ℕ} (i : ι) (v : Fin t → ι) :
    child i (leaf v) = leaf (Fin.cons i v) := rfl
@[simp] theorem child_ne_root {ι : Type*} {t : ℕ} (i : ι) (x : TreeNode ι t) : child i x ≠ root :=
  fun h ↦ Nat.succ_ne_zero x.1.val (congrArg (fun z : TreeNode ι (t + 1) ↦ z.1.val) h)
/-- Decomposition of depth-$(t + 1)$ tree configurations into root spin and child subtrees. -/
def consEquiv (ι α : Type*) (t : ℕ) : (TreeNode ι (t + 1) → α) ≃ α × (ι → TreeNode ι t → α) where
  toFun ω := (ω root, fun i x ↦ ω (child i x))
  invFun
    | p, ⟨⟨0, _⟩, _⟩ => p.1
    | p, ⟨⟨n + 1, hn⟩, u⟩ => p.2 (u 0) ⟨⟨n, Nat.lt_of_succ_lt_succ hn⟩, Fin.tail u⟩
  left_inv ω := funext fun ⟨⟨k, _⟩, u⟩ ↦ match k with
    | 0 => congrArg ω (Sigma.ext rfl (heq_of_eq (funext fun x ↦ x.elim0)))
    | n + 1 => congrArg ω (Sigma.ext rfl (heq_of_eq (funext fun m ↦
      by cases m using Fin.cases <;> rfl)))
  right_inv := fun ⟨b, f⟩ ↦ Prod.ext rfl (funext fun i ↦ funext fun ⟨⟨n, _⟩, w⟩ ↦
    congrArg (f i) (Sigma.ext rfl (heq_of_eq (@Fin.tail_cons n (fun _ ↦ ι) i w))))
@[simp, grind =] theorem consEquiv_symm_root {ι α : Type*} {t : ℕ} (b : α)
    (f : ι → TreeNode ι t → α) : (consEquiv ι α t).symm (b, f) root = b := rfl
@[simp, grind =] theorem consEquiv_symm_child {ι α : Type*} {t : ℕ} (b : α) (f : ι → TreeNode ι t →
    α) (i : ι) (x : TreeNode ι t) : (consEquiv ι α t).symm (b, f) (child i x) = f i x :=
  congrFun (congrFun (congrArg Prod.snd ((consEquiv ι α t).right_inv (b, f))) i) x
end TreeNode
/-- Restriction of a depth-$(t + 1)$ leaf configuration $\sigma$ to the $i$-th child subtree. -/
def childLeafSlice {ι α : Type*} {t : ℕ} (σ : (Fin (t + 1) → ι) → α) (i : ι) :
    (Fin t → ι) → α := fun w ↦ σ (Fin.cons i w)
theorem childLeafSlice_def {ι α : Type*} {t : ℕ} (σ : (Fin (t + 1) → ι) → α) (i : ι) :
    childLeafSlice σ i = fun w ↦ σ (Fin.cons i w) := rfl
@[simp, grind =] theorem childLeafSlice_apply {ι α : Type*} {t : ℕ} (σ : (Fin (t + 1) → ι) → α)
    (i : ι) (w : Fin t → ι) : childLeafSlice σ i w = σ (Fin.cons i w) := rfl
/-- Equivalence between depth-$(t + 1)$ leaf configurations and $\iota$-tuples of child leaves. -/
def leafConsEquiv (ι α : Type*) (t : ℕ) : ((Fin (t + 1) → ι) → α) ≃ (ι → (Fin t → ι) → α) where
  toFun := childLeafSlice; invFun g v := g (v 0) (Fin.tail v)
  left_inv _ := funext fun v ↦ by simp [childLeafSlice]
  right_inv _ := funext fun _ ↦ funext fun _ ↦ rfl
@[simp, grind =] theorem leafConsEquiv_apply {ι α : Type*} {t : ℕ} (σ : (Fin (t + 1) → ι) → α)
    (i : ι) : leafConsEquiv ι α t σ i = childLeafSlice σ i := rfl
@[simp, grind =] theorem leafConsEquiv_symm_apply {ι α : Type*} {t : ℕ} (g : ι → (Fin t → ι) → α)
    (v : Fin (t + 1) → ι) : (leafConsEquiv ι α t).symm g v = g (v 0) (Fin.tail v) := rfl
@[simp, grind =] theorem childLeafSlice_leafConsEquiv_symm {ι α : Type*} {t : ℕ}
    (g : ι → (Fin t → ι) → α) (i : ι) : childLeafSlice ((leafConsEquiv ι α t).symm g) i = g i := rfl
/-- Restriction of a depth-$(s + r)$ leaf configuration $\sigma$ to the subtree at $u$. -/
def subtreeLeaves {ι α : Type*} {s r : ℕ} (σ : (Fin (s + r) → ι) → α) (u : Fin s → ι) :
    (Fin r → ι) → α := fun w ↦ σ (Fin.append u w)
theorem subtreeLeaves_def {ι α : Type*} {s r : ℕ} (σ : (Fin (s + r) → ι) → α) (u : Fin s → ι) :
    subtreeLeaves σ u = fun w ↦ σ (Fin.append u w) := rfl
@[simp, grind =] theorem subtreeLeaves_apply {ι α : Type*} {s r : ℕ} (σ : (Fin (s + r) → ι) → α)
    (u : Fin s → ι) (w : Fin r → ι) : subtreeLeaves σ u w = σ (Fin.append u w) := rfl
private lemma treeNode_mk_eq {ι : Type*} {t : ℕ} {k₁ k₂ : Fin (t + 1)} (hk : k₁.val = k₂.val)
    {w₁ : Fin k₁.val → ι} {w₂ : Fin k₂.val → ι} (hw : w₁ = w₂ ∘ Fin.cast hk) :
    (⟨k₁, w₁⟩ : TreeNode ι t) = ⟨k₂, w₂⟩ := by
  rcases k₁ with ⟨n₁, _⟩; rcases k₂ with ⟨n₂, _⟩; dsimp at hk hw; subst hk; simp [hw]
private def subtreeNodeAt {ι : Type*} {s r t : ℕ} (h : s + r = t) (u : Fin s → ι) (x : TreeNode ι
    r) : TreeNode ι t := ⟨⟨s + x.1.val, by omega⟩, Fin.append u x.2⟩
private def subtreeConfigAt {ι α : Type*} {s r t : ℕ} (h : s + r = t) (ω : TreeNode ι t → α) (u :
    Fin s → ι) : TreeNode ι r → α := fun x ↦ ω (subtreeNodeAt h u x)
private lemma subtreeNodeAt_root {ι : Type*} {s r t : ℕ} (h : s + r = t) (u : Fin s → ι) :
    subtreeNodeAt h u TreeNode.root = ⟨⟨s, by omega⟩, u⟩ := treeNode_mk_eq rfl (Fin.append_elim0 u)
end TreeGeometry
/-! ### 2. Edge channel, bias laws, and symmetric binary broadcast measures -/
section BroadcastLaws
private abbrev LeafCfg (ι : Type*) (t : ℕ) := (Fin t → ι) → Bool
private lemma pmf_map_equiv_symm_apply {α β : Type*} (p : PMF β) (e : α ≃ β) (a : α) :
    p.map e.symm a = p (e a) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e a)] <;> [simp; exact fun b' hb' ↦ by
    simp [show a ≠ e.symm b' from fun h ↦ hb' (by simp [h])]]
private lemma pmf_pi_bind {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (q : ∀ i, α i → PMF (β i)) :
    (PMF.pi p).bind (fun c ↦ PMF.pi fun i ↦ q i (c i)) = PMF.pi fun i ↦ (p i).bind (q i) := by
  classical
  let _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  ext g; simp only [PMF.bind_apply, PMF.pi_apply, tsum_fintype, ← Finset.prod_mul_distrib,
    ← Fintype.prod_sum (fun i a ↦ p i a * q i a (g i))]
private lemma pmf_map_pi {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (f : ∀ i, α i → β i) :
    (PMF.pi p).map (fun c i ↦ f i (c i)) = PMF.pi fun i ↦ (p i).map (f i) := by
  have hpure (y : ∀ i, β i) : PMF.pi (fun i ↦ PMF.pure (y i)) = PMF.pure y := by
    classical
    ext z; rw [PMF.pi_apply, PMF.pure_apply]; split_ifs with h
    · simp [h]
    · exact Finset.prod_eq_zero (Finset.mem_univ (Function.ne_iff.mp h).choose) (by
        simp [(Function.ne_iff.mp h).choose_spec])
  simpa [← PMF.bind_pure_comp, Function.comp_def, hpure] using
    pmf_pi_bind p (fun i a ↦ PMF.pure (f i a))
private lemma pmf_map_eval_pi {ι β : Type*} [Fintype ι] [Finite β] (p : ι → PMF β) (i₀ : ι) :
    (PMF.pi p).map (fun c ↦ c i₀) = p i₀ := by
  classical
  let _ : Fintype β := Fintype.ofFinite β; ext a₀; rw [PMF.map_apply, tsum_fintype]
  have hterm (c : ι → β) : (if a₀ = c i₀ then PMF.pi p c else 0) =
      ∏ i, if i = i₀ then (if a₀ = c i then p i (c i) else 0) else p i (c i) := by
    rw [PMF.pi_apply]; by_cases ha : a₀ = c i₀
    · simp only [ha, ↓reduceIte]; exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp_all
    · rw [ite_eq_right ha]; exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [ha])).symm
  have hcol (i : ι) : (∑ a : β, if i = i₀ then (if a₀ = a then p i a else 0) else p i a) =
      if i = i₀ then p i₀ a₀ else 1 := by
    split_ifs with hi <;> [subst hi; skip] <;> simp [(tsum_fintype _).symm.trans (p i).tsum_coe]
  simp_rw [hterm, ← Fintype.prod_sum (fun i a ↦ if i = i₀ then (if a₀ = a then p i a else 0)
    else p i a), hcol, Finset.prod_ite_eq']; simp
private lemma abs_mul_le_one {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    |a * b| ≤ 1 := (abs_mul a b ▸ mul_le_mul (abs_le.mpr ha) (abs_le.mpr hb)
  (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
private lemma prod_filter_two_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {v w : α} (hvw : v ≠ w) (q f : α → β → ℝ) (hsum : ∀ u, ∑ b : β, q u b = 1) :
    ∑ σ : α → β, (∏ u, q u (σ u)) * (f v (σ v) * f w (σ w)) =
      (∑ b : β, q v b * f v b) * (∑ b : β, q w b * f w b) := by
  let g (u : α) (b : β) : ℝ := if u = v ∨ u = w then q u b * f u b else q u b
  have hg u (hu : u ∈ (Finset.univ.erase v).erase w) b : g u b = q u b := by
    simp [g, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu), Finset.ne_of_mem_erase hu]
  have hw : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩
  have hprod (σ : α → β) : (∏ u, q u (σ u)) * (f v (σ v) * f w (σ w)) = ∏ u, g u (σ u) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), ← Finset.mul_prod_erase _ _ hw]
    conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
      ← Finset.mul_prod_erase _ _ hw, Finset.prod_congr rfl fun u hu ↦ hg u hu (σ u)]
    simp only [g, true_or, or_true, ↓reduceIte]; ring
  simp_rw [hprod, ← Fintype.prod_sum g]; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
    ← Finset.mul_prod_erase _ _ hw, Finset.prod_eq_one fun u hu ↦ by simp_rw [hg u hu, hsum u]]
  simp [g]
/-- Edge retention probability $\mathrm{clamp}_{[0, 1]}((1 + \varepsilon) / 2) \in [0, 1]$. -/
noncomputable def edgeKeepProb (ε : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one ((1 + ε) / 2)
theorem edgeKeepProb_def (ε : ℝ) : edgeKeepProb ε = Set.projIcc 0 1 zero_le_one ((1 + ε) / 2) := rfl
@[simp, grind =] theorem edgeKeepProb_coe {ε : ℝ} (h₁ : -1 ≤ ε) (h₂ : ε ≤ 1) :
    (edgeKeepProb ε : ℝ) = (1 + ε) / 2 := by
  rw [edgeKeepProb, Set.coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith)]
theorem edgeKeepProb_coe_of_mem_Icc {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) :
    (edgeKeepProb ε : ℝ) = (1 + ε) / 2 := edgeKeepProb_coe hε.1 hε.2
theorem edgeKeepProb_zero : (edgeKeepProb 0 : ℝ) = 1 / 2 := by simp
theorem one_sub_edgeKeepProb_coe (ε : ℝ) : 1 - (edgeKeepProb ε : ℝ) = (edgeKeepProb (-ε) : ℝ) := by
  simp only [edgeKeepProb, Set.coe_projIcc, min_def, max_def]; split_ifs <;> linarith
/-- Binary PMF on `Bool` with clamped spin bias $b \in \mathbb{R}$. -/
noncomputable def biasPMF (b : ℝ) : PMF Bool := PMF.ofFintype (fun c ↦
  if c then ENNReal.ofReal (edgeKeepProb b : ℝ) else ENNReal.ofReal (1 - (edgeKeepProb b : ℝ)))
  (by rw [Fintype.sum_bool]; simp [← ENNReal.ofReal_add (edgeKeepProb b).property.1 (sub_nonneg.mpr
    (edgeKeepProb b).property.2)])
@[simp, grind =] theorem biasPMF_apply_true (b : ℝ) :
    biasPMF b true = ENNReal.ofReal (edgeKeepProb b : ℝ) := rfl
@[simp, grind =] theorem biasPMF_apply_false (b : ℝ) :
    biasPMF b false = ENNReal.ofReal (1 - (edgeKeepProb b : ℝ)) := rfl
theorem biasPMF_zero_apply (c : Bool) : biasPMF 0 c = 1 / 2 := by
  have h2 : ENNReal.ofReal (2⁻¹ : ℝ) = 1 / 2 := by
    rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ENNReal.ofReal_div_of_pos zero_lt_two]; simp
  cases c <;> simp [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, h2]
theorem map_not_biasPMF (b : ℝ) : (biasPMF b).map Bool.not = biasPMF (-b) := by
  ext c; rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases c <;> simp [one_sub_edgeKeepProb_coe]
theorem toReal_biasPMF_apply_of_mem_Icc {b : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1) (c : Bool) :
    (biasPMF b c).toReal = (1 + b * isingSpin c) / 2 := by
  cases c <;> [rw [biasPMF_apply_false, edgeKeepProb_coe hb.1 hb.2, ENNReal.toReal_ofReal
    (by linarith [hb.1, hb.2]), isingSpin_false]; rw [biasPMF_apply_true, edgeKeepProb_coe hb.1
    hb.2, ENNReal.toReal_ofReal (by linarith [hb.1, hb.2]), isingSpin_true]] <;> ring
/-- Binary probability measure on `Bool` with spin bias $b \in \mathbb{R}$. -/
noncomputable def biasMeasure (b : ℝ) : Measure Bool := (biasPMF b).toMeasure
theorem biasMeasure_def (b : ℝ) : biasMeasure b = (biasPMF b).toMeasure := rfl
instance instIsProbabilityMeasureBiasMeasure (b : ℝ) : IsProbabilityMeasure (biasMeasure b) :=
  PMF.toMeasure.isProbabilityMeasure (biasPMF b)
theorem biasMeasure_real_singleton_of_mem_Icc {b : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1) (c : Bool) :
    (biasMeasure b).real {c} = (1 + b * isingSpin c) / 2 := by rw [biasMeasure_def, Measure.real,
  PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c), toReal_biasPMF_apply_of_mem_Icc hb]
/-- Normalized TV distance between `biasMeasure b₁` and `biasMeasure b₂` is $|b_1 - b_2| / 2$. -/
theorem probTvDist_biasMeasure {b₁ b₂ : ℝ} (hb₁ : b₁ ∈ Set.Icc (-1 : ℝ) 1) (hb₂ : b₂ ∈ Set.Icc (-1 :
    ℝ) 1) : probTvDist (biasMeasure b₁) (biasMeasure b₂) = |b₁ - b₂| / 2 := by
  have hsing (c : Bool) :
      |(biasMeasure b₁).real {c} - (biasMeasure b₂).real {c}| = |b₁ - b₂| / 2 := by
    rw [biasMeasure_real_singleton_of_mem_Icc hb₁, biasMeasure_real_singleton_of_mem_Icc hb₂,
      show (1 + b₁ * isingSpin c) / 2 - (1 + b₂ * isingSpin c) / 2 = (b₁ - b₂) * isingSpin c / 2
        by ring, abs_div, abs_mul, show |isingSpin c| = 1 by cases c <;> simp]; norm_num
  have hub (B : Set Bool) : (⨆ (_ : MeasurableSet B),
      |(biasMeasure b₁).real B - (biasMeasure b₂).real B|) ≤ |b₁ - b₂| / 2 := by
    rw [ciSup_pos (MeasurableSet.of_discrete (s := B))]
    by_cases ht : true ∈ B <;> by_cases hf : false ∈ B
    · rw [show B = Set.univ by ext x; cases x <;> simp [ht, hf], Measure.real, Measure.real,
        measure_univ, measure_univ, sub_self, abs_zero]; positivity
    · simp [show B = {true} by ext x; cases x <;> simp [ht, hf], hsing true]
    · simp [show B = {false} by ext x; cases x <;> simp [ht, hf], hsing false]
    · rw [show B = ∅ by ext x; cases x <;> simp [ht, hf], Measure.real, Measure.real,
        measure_empty, measure_empty, sub_self, abs_zero]; positivity
  rw [probTvDist_eq_iSup_abs_measureReal_sub]; refine le_antisymm (ciSup_le hub)
    (le_trans (le_of_eq (by rw [ciSup_pos (measurableSet_singleton true), hsing true]))
    (le_ciSup ⟨|b₁ - b₂| / 2, by rintro _ ⟨B, rfl⟩; exact hub B⟩ {true}))
/-- Unnormalized TV distance between `biasMeasure b₁` and `biasMeasure b₂` is $|b_1 - b_2|$. -/
theorem tvDist_biasMeasure {b₁ b₂ : ℝ} (hb₁ : b₁ ∈ Set.Icc (-1 : ℝ) 1) (hb₂ : b₂ ∈ Set.Icc (-1 : ℝ)
    1) : MeasureTheory.tvDist (biasMeasure b₁) (biasMeasure b₂) = |b₁ - b₂| := by
  have h := probTvDist_biasMeasure hb₁ hb₂; rw [probTvDist_def] at h; linarith
/-- Symmetric channel transition law on `Bool` with correlation $\varepsilon \in \mathbb{R}$. -/
noncomputable def edgeStepPMF (ε : ℝ) (b : Bool) : PMF Bool := biasPMF (ε * isingSpin b)
theorem edgeStepPMF_def (ε : ℝ) (b : Bool) : edgeStepPMF ε b = biasPMF (ε * isingSpin b) := rfl
@[simp, grind =] theorem edgeStepPMF_self (ε : ℝ) (b : Bool) :
    edgeStepPMF ε b b = ENNReal.ofReal (edgeKeepProb ε : ℝ) := by
  cases b <;> simp [edgeStepPMF, ← one_sub_edgeKeepProb_coe]
theorem edgeStepPMF_not_self (ε : ℝ) (b : Bool) :
    edgeStepPMF ε b (!b) = ENNReal.ofReal (1 - (edgeKeepProb ε : ℝ)) := by
  cases b <;> simp [edgeStepPMF, one_sub_edgeKeepProb_coe]
theorem toReal_edgeStepPMF_of_mem_Icc {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (b c : Bool) :
    (edgeStepPMF ε b c).toReal = if c = b then (1 + ε) / 2 else (1 - ε) / 2 := by
  rw [edgeStepPMF_def, toReal_biasPMF_apply_of_mem_Icc (by cases b <;> simp <;> constructor <;>
    linarith [hε.1, hε.2])]; cases b <;> cases c <;> simp [sub_eq_add_neg]
theorem toReal_edgeStepPMF_eq_isingSpin {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (b c : Bool) :
    (edgeStepPMF ε b c).toReal = (1 + ε * isingSpin b * isingSpin c) / 2 := by
  rw [toReal_edgeStepPMF_of_mem_Icc hε]; cases b <;> cases c <;> simp [sub_eq_add_neg]
theorem edgeStepPMF_ne_zero {ε : ℝ} (hε : ε ∈ Set.Ioo (-1 : ℝ) 1) (b c : Bool) :
    edgeStepPMF ε b c ≠ 0 := by
  have hpos : 0 < (edgeStepPMF ε b c).toReal := by
    rw [toReal_edgeStepPMF_of_mem_Icc ⟨hε.1.le, hε.2.le⟩]; split_ifs <;> linarith [hε.1, hε.2]
  exact fun h0 ↦ lt_irrefl (0 : ℝ) (by rwa [h0, ENNReal.toReal_zero] at hpos)
theorem map_not_edgeStepPMF (ε : ℝ) (b : Bool) :
    (edgeStepPMF ε b).map Bool.not = edgeStepPMF ε (!b) := by
  rw [edgeStepPMF_def, map_not_biasPMF, edgeStepPMF_def, isingSpin_not, mul_neg]
theorem bind_biasPMF_zero_edgeStepPMF (ε : ℝ) : (biasPMF 0).bind (edgeStepPMF ε) = biasPMF 0 := by
  ext c; rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, biasPMF_zero_apply true,
    biasPMF_zero_apply false, biasPMF_zero_apply c, ← mul_add]; cases c <;> simp [edgeStepPMF_def,
    ← one_sub_edgeKeepProb_coe ε, ← ENNReal.ofReal_add, (edgeKeepProb ε).property.1,
    sub_nonneg.mpr (edgeKeepProb ε).property.2]
section BroadcastFamily
variable (ι : Type*) [Fintype ι]
/-- Conditional tree broadcast law on `TreeNode ι t → Bool` given root spin $b$. -/
noncomputable def treeBroadcastCondPMF (ε : ℝ) : ∀ t : ℕ, Bool → PMF (TreeNode ι t → Bool)
  | 0, b => PMF.pure (fun _ ↦ b)
  | t + 1, b => ((PMF.pi fun _ : ι ↦ edgeStepPMF ε b).bind
      (fun c ↦ PMF.pi fun i : ι ↦ treeBroadcastCondPMF ε t (c i))).map
        (fun f ↦ (TreeNode.consEquiv ι Bool t).symm (b, f))
@[simp] theorem treeBroadcastCondPMF_zero (ε : ℝ) (b : Bool) :
    treeBroadcastCondPMF ι ε 0 b = PMF.pure (fun _ ↦ b) := rfl
private lemma treeBroadcastCondPMF_succ_pi (ε : ℝ) (t : ℕ) (b : Bool) : treeBroadcastCondPMF ι ε (t
    + 1) b = (PMF.pi fun _ : ι ↦ (edgeStepPMF ε b).bind (treeBroadcastCondPMF ι ε t)).map
      (fun f ↦ (TreeNode.consEquiv ι Bool t).symm (b, f)) := by
  change ((PMF.pi fun _ : ι ↦ edgeStepPMF ε b).bind _).map _ = _; rw [pmf_pi_bind]
private lemma root_eq_of_mem_support_treeBroadcastCondPMF (ε : ℝ) : ∀ {t : ℕ} {b : Bool}
    {ω : TreeNode ι t → Bool}, ω ∈ (treeBroadcastCondPMF ι ε t b).support → ω TreeNode.root = b
  | 0, b, ω, hω => by simp [treeBroadcastCondPMF_zero] at hω; simp [hω]
  | t + 1, b, ω, hω => by
    rw [treeBroadcastCondPMF_succ_pi, PMF.support_map] at hω; rcases hω with ⟨_, _, rfl⟩; rfl
/-- Unconditional tree broadcast PMF on `TreeNode ι t → Bool` with uniform root spin. -/
noncomputable def treeBroadcastPMF (ε : ℝ) (t : ℕ) : PMF (TreeNode ι t → Bool) :=
  (biasPMF 0).bind (treeBroadcastCondPMF ι ε t)
theorem treeBroadcastPMF_def (ε : ℝ) (t : ℕ) :
    treeBroadcastPMF ι ε t = (biasPMF 0).bind (treeBroadcastCondPMF ι ε t) := rfl
/-- Conditional tree broadcast probability measure on `TreeNode ι t → Bool` given root spin $b$. -/
noncomputable def treeBroadcastCondMeasure (ε : ℝ) (t : ℕ) (b : Bool) :
    Measure (TreeNode ι t → Bool) := (treeBroadcastCondPMF ι ε t b).toMeasure
theorem treeBroadcastCondMeasure_def (ε : ℝ) (t : ℕ) (b : Bool) :
    treeBroadcastCondMeasure ι ε t b = (treeBroadcastCondPMF ι ε t b).toMeasure := rfl
instance instIsProbabilityMeasureTreeBroadcastCondMeasure (ε : ℝ) (t : ℕ) (b : Bool) :
    IsProbabilityMeasure (treeBroadcastCondMeasure ι ε t b) := PMF.toMeasure.isProbabilityMeasure _
/-- Unconditional tree broadcast probability measure on `TreeNode ι t → Bool`. -/
noncomputable def treeBroadcastMeasure (ε : ℝ) (t : ℕ) : Measure (TreeNode ι t → Bool) :=
  (treeBroadcastPMF ι ε t).toMeasure
theorem treeBroadcastMeasure_def (ε : ℝ) (t : ℕ) :
    treeBroadcastMeasure ι ε t = (treeBroadcastPMF ι ε t).toMeasure := rfl
instance instIsProbabilityMeasureTreeBroadcastMeasure (ε : ℝ) (t : ℕ) :
    IsProbabilityMeasure (treeBroadcastMeasure ι ε t) := PMF.toMeasure.isProbabilityMeasure _
/-- Leaf restriction of a tree configuration $\omega : \mathbb{T}_t(\iota) \to \mathrm{Bool}$. -/
def leafConfigOfTree {ι : Type*} {t : ℕ} (ω : TreeNode ι t → Bool) : (Fin t → ι) → Bool :=
  fun v ↦ ω (TreeNode.leaf v)
theorem leafConfigOfTree_def {ι : Type*} {t : ℕ} (ω : TreeNode ι t → Bool) :
    leafConfigOfTree ω = fun v ↦ ω (TreeNode.leaf v) := rfl
@[simp, grind =] theorem leafConfigOfTree_apply {ι : Type*} {t : ℕ} (ω : TreeNode ι t → Bool)
    (v : Fin t → ι) : leafConfigOfTree ω v = ω (TreeNode.leaf v) := rfl
/-- Conditional leaf broadcast PMF on `(Fin t → ι) → Bool` given root spin $b \in \mathrm{Bool}$. -/
noncomputable def leafBroadcastCondPMF (ε : ℝ) : ∀ t : ℕ, Bool → PMF ((Fin t → ι) → Bool)
  | 0, b => PMF.pure (fun _ ↦ b)
  | t + 1, b => ((PMF.pi fun _ : ι ↦ edgeStepPMF ε b).bind
      (fun c ↦ PMF.pi fun i : ι ↦ leafBroadcastCondPMF ε t (c i))).map (leafConsEquiv ι Bool t).symm
@[simp] theorem leafBroadcastCondPMF_zero (ε : ℝ) (b : Bool) :
    leafBroadcastCondPMF ι ε 0 b = PMF.pure (fun _ ↦ b) := rfl
theorem leafBroadcastCondPMF_succ (ε : ℝ) (t : ℕ) (b : Bool) :
    leafBroadcastCondPMF ι ε (t + 1) b = ((PMF.pi fun _ : ι ↦ edgeStepPMF ε b).bind (fun c ↦
      PMF.pi fun i : ι ↦ leafBroadcastCondPMF ι ε t (c i))).map (leafConsEquiv ι Bool t).symm := rfl
theorem leafBroadcastCondPMF_succ_eq_pi_bind (ε : ℝ) (t : ℕ) (b : Bool) :
    leafBroadcastCondPMF ι ε (t + 1) b = (PMF.pi fun _ : ι ↦ (edgeStepPMF ε b).bind
      (leafBroadcastCondPMF ι ε t)).map (leafConsEquiv ι Bool t).symm := by
  rw [leafBroadcastCondPMF_succ, pmf_pi_bind]
@[simp] theorem map_childLeafSlice_leafBroadcastCondPMF (ε : ℝ) (t : ℕ) (b : Bool) (i : ι) :
    (leafBroadcastCondPMF ι ε (t + 1) b).map (fun σ_L ↦ childLeafSlice σ_L i) =
      (edgeStepPMF ε b).bind (leafBroadcastCondPMF ι ε t) := by
  rw [leafBroadcastCondPMF_succ_eq_pi_bind, PMF.map_comp, show ((fun σ_L ↦ childLeafSlice σ_L i) ∘
    (leafConsEquiv ι Bool t).symm) = fun g : ι → LeafCfg ι t ↦ g i from funext fun g ↦
    childLeafSlice_leafConsEquiv_symm g i, pmf_map_eval_pi]
/-- Pushing `treeBroadcastCondPMF ι ε t b` to the leaves recovers `leafBroadcastCondPMF ι ε t b`. -/
@[simp] theorem map_leafConfigOfTree_treeBroadcastCondPMF (ε : ℝ) : ∀ (t : ℕ) (b : Bool),
    (treeBroadcastCondPMF ι ε t b).map leafConfigOfTree = leafBroadcastCondPMF ι ε t b
  | 0, b => by rw [treeBroadcastCondPMF_zero, leafBroadcastCondPMF_zero, PMF.pure_map]; rfl
  | t + 1, b => by
    rw [treeBroadcastCondPMF_succ_pi, leafBroadcastCondPMF_succ_eq_pi_bind, PMF.map_comp,
      show (leafConfigOfTree ∘ fun f ↦ (TreeNode.consEquiv ι Bool t).symm (b, f)) =
        (leafConsEquiv ι Bool t).symm ∘ fun f i ↦ leafConfigOfTree (f i) from by
        ext f v; rw [(Fin.cons_self_tail v).symm, Function.comp_apply, leafConfigOfTree_apply,
          ← TreeNode.child_leaf, TreeNode.consEquiv_symm_child]; rfl, ← PMF.map_comp, pmf_map_pi]
    simp_rw [PMF.map_bind, map_leafConfigOfTree_treeBroadcastCondPMF ε t]
private lemma bind_biasPMF_zero_map_mk_apply {α : Type*} (q : Bool → PMF α) (b : Bool) (x : α) :
    ((biasPMF 0).bind fun c ↦ (q c).map (Prod.mk c)) (b, x) = (1 / 2 : ℝ≥0∞) * q b x := by
  classical
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, biasPMF_zero_apply true,
    biasPMF_zero_apply false]; cases b <;> simp [PMF.map_apply, tsum_eq_single x]
/-- Conditional leaf broadcast probability measure on `(Fin t → ι) → Bool` given root spin $b$. -/
noncomputable def leafBroadcastCondMeasure (ε : ℝ) (t : ℕ) (b : Bool) :
    Measure ((Fin t → ι) → Bool) := (leafBroadcastCondPMF ι ε t b).toMeasure
theorem leafBroadcastCondMeasure_def (ε : ℝ) (t : ℕ) (b : Bool) :
    leafBroadcastCondMeasure ι ε t b = (leafBroadcastCondPMF ι ε t b).toMeasure := rfl
instance instIsProbabilityMeasureLeafBroadcastCondMeasure (ε : ℝ) (t : ℕ) (b : Bool) :
    IsProbabilityMeasure (leafBroadcastCondMeasure ι ε t b) := PMF.toMeasure.isProbabilityMeasure _
/-- Joint root-and-leaf broadcast PMF on `Bool × ((Fin t → ι) → Bool)`. -/
noncomputable def rootLeafBroadcastPMF (ε : ℝ) (t : ℕ) : PMF (Bool × ((Fin t → ι) → Bool)) :=
  (biasPMF 0).bind (fun b ↦ (leafBroadcastCondPMF ι ε t b).map (Prod.mk b))
theorem rootLeafBroadcastPMF_def (ε : ℝ) (t : ℕ) : rootLeafBroadcastPMF ι ε t =
    (biasPMF 0).bind (fun b ↦ (leafBroadcastCondPMF ι ε t b).map (Prod.mk b)) := rfl
@[simp, grind =] theorem rootLeafBroadcastPMF_apply (ε : ℝ) (t : ℕ) (b : Bool)
    (σ_L : (Fin t → ι) → Bool) :
    rootLeafBroadcastPMF ι ε t (b, σ_L) = (1 / 2 : ℝ≥0∞) * leafBroadcastCondPMF ι ε t b σ_L :=
  bind_biasPMF_zero_map_mk_apply (leafBroadcastCondPMF ι ε t) b σ_L
/-- Joint root-and-leaf broadcast probability measure on `Bool × ((Fin t → ι) → Bool)`. -/
noncomputable def rootLeafBroadcastMeasure (ε : ℝ) (t : ℕ) :
    Measure (Bool × ((Fin t → ι) → Bool)) := (rootLeafBroadcastPMF ι ε t).toMeasure
theorem rootLeafBroadcastMeasure_def (ε : ℝ) (t : ℕ) :
    rootLeafBroadcastMeasure ι ε t = (rootLeafBroadcastPMF ι ε t).toMeasure := rfl
instance instIsProbabilityMeasureRootLeafBroadcastMeasure (ε : ℝ) (t : ℕ) :
    IsProbabilityMeasure (rootLeafBroadcastMeasure ι ε t) := PMF.toMeasure.isProbabilityMeasure _
/-- Memoryless symmetric observation channel on leaf configurations with correlation $\psi$. -/
noncomputable def noisyLeafChannelPMF (ψ : ℝ) (t : ℕ) (σ_L : (Fin t → ι) → Bool) :
    PMF ((Fin t → ι) → Bool) := PMF.pi (fun v ↦ edgeStepPMF ψ (σ_L v))
theorem noisyLeafChannelPMF_def (ψ : ℝ) (t : ℕ) (σ_L : (Fin t → ι) → Bool) :
    noisyLeafChannelPMF ι ψ t σ_L = PMF.pi (fun v ↦ edgeStepPMF ψ (σ_L v)) := rfl
/-- Additive-noise representation of `noisyLeafChannelPMF`: XOR (`bne`) with independent flips. -/
theorem noisyLeafChannelPMF_eq_map_bne (ψ : ℝ) (t : ℕ) (σ_L : (Fin t → ι) → Bool) :
    noisyLeafChannelPMF ι ψ t σ_L = (PMF.pi fun _ : Fin t → ι ↦ edgeStepPMF ψ false).map
      (fun η v ↦ bne (σ_L v) (η v)) := by
  rw [pmf_map_pi, noisyLeafChannelPMF_def]; congr 1; ext v c; rw [PMF.map_apply, tsum_fintype,
    Fintype.sum_bool]
  cases σ_L v <;> cases c <;> simp [edgeStepPMF_def, ← one_sub_edgeKeepProb_coe]
/-- Conditional noisy leaf broadcast PMF given root spin $b \in \mathrm{Bool}$. -/
noncomputable def noisyLeafBroadcastCondPMF (ε ψ : ℝ) (t : ℕ) (b : Bool) :
    PMF ((Fin t → ι) → Bool) := (leafBroadcastCondPMF ι ε t b).bind (noisyLeafChannelPMF ι ψ t)
theorem noisyLeafBroadcastCondPMF_def (ε ψ : ℝ) (t : ℕ) (b : Bool) : noisyLeafBroadcastCondPMF ι ε ψ
    t b = (leafBroadcastCondPMF ι ε t b).bind (noisyLeafChannelPMF ι ψ t) := rfl
/-- Conditional noisy leaf broadcast probability measure given root spin $b \in \mathrm{Bool}$. -/
noncomputable def noisyLeafBroadcastCondMeasure (ε ψ : ℝ) (t : ℕ) (b : Bool) :
    Measure ((Fin t → ι) → Bool) := (noisyLeafBroadcastCondPMF ι ε ψ t b).toMeasure
theorem noisyLeafBroadcastCondMeasure_def (ε ψ : ℝ) (t : ℕ) (b : Bool) :
    noisyLeafBroadcastCondMeasure ι ε ψ t b = (noisyLeafBroadcastCondPMF ι ε ψ t b).toMeasure := rfl
instance instIsProbabilityMeasureNoisyLeafBroadcastCondMeasure (ε ψ : ℝ) (t : ℕ) (b : Bool) :
    IsProbabilityMeasure (noisyLeafBroadcastCondMeasure ι ε ψ t b) :=
  PMF.toMeasure.isProbabilityMeasure _
/-- Joint root-and-noisy-leaf broadcast PMF on `Bool × ((Fin t → ι) → Bool)`. -/
noncomputable def noisyRootLeafBroadcastPMF (ε ψ : ℝ) (t : ℕ) : PMF (Bool × ((Fin t → ι) → Bool)) :=
  (rootLeafBroadcastPMF ι ε t).bind (fun p ↦ (noisyLeafChannelPMF ι ψ t p.2).map (Prod.mk p.1))
theorem noisyRootLeafBroadcastPMF_def (ε ψ : ℝ) (t : ℕ) : noisyRootLeafBroadcastPMF ι ε ψ t =
    (rootLeafBroadcastPMF ι ε t).bind fun p ↦ (noisyLeafChannelPMF ι ψ t p.2).map (Prod.mk p.1) :=
  rfl
theorem noisyRootLeafBroadcastPMF_eq_bind_cond (ε ψ : ℝ) (t : ℕ) : noisyRootLeafBroadcastPMF ι ε
    ψ t = (biasPMF 0).bind (fun b ↦ (noisyLeafBroadcastCondPMF ι ε ψ t b).map (Prod.mk b)) := by
  rw [noisyRootLeafBroadcastPMF_def, rootLeafBroadcastPMF_def, PMF.bind_bind]
  congr 1 with b; rw [PMF.bind_map, noisyLeafBroadcastCondPMF_def, PMF.map_bind]; rfl
@[simp, grind =] theorem noisyRootLeafBroadcastPMF_apply (ε ψ : ℝ) (t : ℕ) (b : Bool)
    (σ_L : (Fin t → ι) → Bool) : noisyRootLeafBroadcastPMF ι ε ψ t (b, σ_L) =
      (1 / 2 : ℝ≥0∞) * noisyLeafBroadcastCondPMF ι ε ψ t b σ_L := by
  rw [noisyRootLeafBroadcastPMF_eq_bind_cond]; exact bind_biasPMF_zero_map_mk_apply _ b σ_L
/-- Joint root-and-noisy-leaf broadcast probability measure on `Bool × ((Fin t → ι) → Bool)`. -/
noncomputable def noisyRootLeafBroadcastMeasure (ε ψ : ℝ) (t : ℕ) :
    Measure (Bool × ((Fin t → ι) → Bool)) := (noisyRootLeafBroadcastPMF ι ε ψ t).toMeasure
theorem noisyRootLeafBroadcastMeasure_def (ε ψ : ℝ) (t : ℕ) :
    noisyRootLeafBroadcastMeasure ι ε ψ t = (noisyRootLeafBroadcastPMF ι ε ψ t).toMeasure := rfl
instance instIsProbabilityMeasureNoisyRootLeafBroadcastMeasure (ε ψ : ℝ) (t : ℕ) :
    IsProbabilityMeasure (noisyRootLeafBroadcastMeasure ι ε ψ t) :=
  PMF.toMeasure.isProbabilityMeasure _
/-- Joint $(\sigma_\rho, \sigma_L, \tilde{\sigma}_L)$ PMF coupling root, clean, and noisy leaves. -/
noncomputable def jointCleanNoisyBroadcastPMF (ε ψ : ℝ) (t : ℕ) : PMF (Bool × ((Fin t → ι) → Bool)
    × ((Fin t → ι) → Bool)) := (rootLeafBroadcastPMF ι ε t).bind fun p ↦
  (noisyLeafChannelPMF ι ψ t p.2).map (fun s ↦ (p.1, p.2, s))
theorem jointCleanNoisyBroadcastPMF_def (ε ψ : ℝ) (t : ℕ) : jointCleanNoisyBroadcastPMF ι ε ψ t =
    (rootLeafBroadcastPMF ι ε t).bind fun p ↦
      (noisyLeafChannelPMF ι ψ t p.2).map (fun σ_tilde ↦ (p.1, p.2, σ_tilde)) := rfl
/-- Joint $(\sigma_\rho, \sigma_L, \tilde{\sigma}_L)$ broadcast probability measure. -/
noncomputable def jointCleanNoisyBroadcastMeasure (ε ψ : ℝ) (t : ℕ) : Measure (Bool ×
    ((Fin t → ι) → Bool) × ((Fin t → ι) → Bool)) := (jointCleanNoisyBroadcastPMF ι ε ψ t).toMeasure
theorem jointCleanNoisyBroadcastMeasure_def (ε ψ : ℝ) (t : ℕ) :
    jointCleanNoisyBroadcastMeasure ι ε ψ t = (jointCleanNoisyBroadcastPMF ι ε ψ t).toMeasure := rfl
instance instIsProbabilityMeasureJointCleanNoisyBroadcastMeasure (ε ψ : ℝ) (t : ℕ) :
    IsProbabilityMeasure (jointCleanNoisyBroadcastMeasure ι ε ψ t) :=
  PMF.toMeasure.isProbabilityMeasure _
/-! #### Spin-flip symmetry, marginal uniformity, and Markov subtree restriction -/
/-- Global spin-flip equivariance of `leafBroadcastCondPMF`. -/
theorem leafBroadcastCondPMF_not_eq_map_flipConfig (ε : ℝ) : ∀ (t : ℕ) (b : Bool),
    (leafBroadcastCondPMF ι ε t b).map flipConfig = leafBroadcastCondPMF ι ε t (!b)
  | 0, b => by rw [leafBroadcastCondPMF_zero, leafBroadcastCondPMF_zero, PMF.pure_map]; rfl
  | t + 1, b => by
    rw [leafBroadcastCondPMF_succ_eq_pi_bind, leafBroadcastCondPMF_succ_eq_pi_bind, PMF.map_comp,
      show (flipConfig ∘ (leafConsEquiv ι Bool t).symm) = (leafConsEquiv ι Bool t).symm ∘ fun g i ↦
        flipConfig (g i) from rfl, ← PMF.map_comp, pmf_map_pi]; congr 1; ext i : 1
    rw [PMF.map_bind, ← map_not_edgeStepPMF ε b, PMF.bind_map]
    simp_rw [leafBroadcastCondPMF_not_eq_map_flipConfig ε t]; rfl
/-- Pushing `leafBroadcastCondPMF ι ε t true` forward by `flipConfig` gives root `false`. -/
theorem leafBroadcastCondPMF_false_eq_map_flipConfig (ε : ℝ) (t : ℕ) :
    (leafBroadcastCondPMF ι ε t true).map flipConfig = leafBroadcastCondPMF ι ε t false :=
  leafBroadcastCondPMF_not_eq_map_flipConfig ι ε t true
theorem noisyLeafChannelPMF_flipConfig (ψ : ℝ) (t : ℕ) (σ_L : (Fin t → ι) → Bool) :
    (noisyLeafChannelPMF ι ψ t σ_L).map flipConfig =
      noisyLeafChannelPMF ι ψ t (flipConfig σ_L) := by
  rw [noisyLeafChannelPMF_def, noisyLeafChannelPMF_def]; change (PMF.pi fun v ↦ edgeStepPMF ψ
    (σ_L v)).map (fun c v ↦ !(c v)) = _; rw [pmf_map_pi]; simp_rw [map_not_edgeStepPMF,
    flipConfig_apply]
theorem noisyLeafBroadcastCondPMF_not_eq_map_flipConfig (ε ψ : ℝ) (t : ℕ) (b : Bool) :
    (noisyLeafBroadcastCondPMF ι ε ψ t b).map flipConfig =
      noisyLeafBroadcastCondPMF ι ε ψ t (!b) := by
  rw [noisyLeafBroadcastCondPMF_def, noisyLeafBroadcastCondPMF_def,
    ← leafBroadcastCondPMF_not_eq_map_flipConfig, PMF.bind_map, PMF.map_bind]
  congr 1; ext σ_L : 1; exact noisyLeafChannelPMF_flipConfig ι ψ t σ_L
theorem noisyLeafBroadcastCondPMF_succ_eq_pi_bind (ε ψ : ℝ) (t : ℕ) (b : Bool) :
    noisyLeafBroadcastCondPMF ι ε ψ (t + 1) b = (PMF.pi fun _ : ι ↦ (edgeStepPMF ε b).bind
      (noisyLeafBroadcastCondPMF ι ε ψ t)).map (leafConsEquiv ι Bool t).symm := by
  have hchan (g : ι → LeafCfg ι t) : noisyLeafChannelPMF ι ψ (t + 1)
      ((leafConsEquiv ι Bool t).symm g) = (PMF.pi fun i : ι ↦
        noisyLeafChannelPMF ι ψ t (g i)).map (leafConsEquiv ι Bool t).symm := by
    ext σ_tilde; simp_rw [pmf_map_equiv_symm_apply, PMF.pi_apply, noisyLeafChannelPMF_def,
      PMF.pi_apply, ← (Fin.consEquiv (fun _ : Fin (t + 1) ↦ ι)).prod_comp, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by simp [Fin.consEquiv]
  rw [noisyLeafBroadcastCondPMF_def, leafBroadcastCondPMF_succ_eq_pi_bind, PMF.bind_map,
    show (noisyLeafChannelPMF ι ψ (t + 1) ∘ (leafConsEquiv ι Bool t).symm) = fun g ↦ (PMF.pi fun i ↦
      noisyLeafChannelPMF ι ψ t (g i)).map (leafConsEquiv ι Bool t).symm from funext hchan,
    ← PMF.map_bind, pmf_pi_bind]; congr 1; ext i : 1; rw [PMF.bind_bind]; rfl
@[simp] theorem map_childLeafSlice_noisyLeafBroadcastCondPMF (ε ψ : ℝ) (t : ℕ) (b : Bool)
    (i : ι) : (noisyLeafBroadcastCondPMF ι ε ψ (t + 1) b).map (fun σ_L ↦ childLeafSlice σ_L i) =
      (edgeStepPMF ε b).bind (noisyLeafBroadcastCondPMF ι ε ψ t) := by
  rw [noisyLeafBroadcastCondPMF_succ_eq_pi_bind, PMF.map_comp, show ((fun σ_L ↦ childLeafSlice σ_L
    i) ∘ (leafConsEquiv ι Bool t).symm) = fun g : ι → LeafCfg ι t ↦ g i from funext fun g ↦
    childLeafSlice_leafConsEquiv_symm g i, pmf_map_eval_pi]
private lemma cond_toMeasure_bind_biasPMF_zero {α : Type*} [MeasurableSpace α] (q : Bool → PMF α)
    {g : α → Bool} (hg : Measurable g) (hsupp : ∀ c x, x ∈ (q c).support → g x = c) (b : Bool) :
    (((biasPMF 0).bind q).toMeasure)[|g ⁻¹' {b}] = (q b).toMeasure := by
  classical
  have hind (S : Set α) (x : α) : (S ∩ g ⁻¹' {b}).indicator ((biasPMF 0).bind q) x =
      (1 / 2 : ℝ≥0∞) * S.indicator (q b) x := by
    by_cases hx : x ∈ S ∧ g x = b
    · have hnot : q (!b) x = 0 := by_contra fun h ↦
        Bool.not_ne_self b (hx.2 ▸ hsupp (!b) x ((PMF.mem_support_iff _ _).mpr h)).symm
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx.1, PMF.bind_apply, tsum_fintype,
        Fintype.sum_bool, biasPMF_zero_apply true, biasPMF_zero_apply false]; cases b <;> simp_all
    · rw [Set.indicator_of_notMem hx]; by_cases hxS : x ∈ S
      · simp [hxS, by_contra fun h ↦ hx ⟨hxS, hsupp b x ((PMF.mem_support_iff _ _).mpr h)⟩]
      · simp [hxS]
  have hm := hg (measurableSet_singleton b)
  have hden : ((biasPMF 0).bind q).toMeasure (g ⁻¹' {b}) = 1 / 2 := by
    rw [((biasPMF 0).bind q).toMeasure_apply hm, ← Set.univ_inter (g ⁻¹' {b})]
    simp_rw [hind Set.univ, Set.indicator_univ, ENNReal.tsum_mul_left, (q b).tsum_coe, mul_one]
  ext S hS; rw [ProbabilityTheory.cond, smul_apply, Measure.restrict_apply hS, hden,
    ((biasPMF 0).bind q).toMeasure_apply (hS.inter hm), (q b).toMeasure_apply hS]
  simp_rw [hind S, ENNReal.tsum_mul_left, smul_eq_mul, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
private lemma map_snd_cond_fst_bind_mk {α : Type*} [MeasurableSpace α] (q : Bool → PMF α)
    (b : Bool) : ((((biasPMF 0).bind fun c ↦ (q c).map (Prod.mk c)).toMeasure)[|Prod.fst ⁻¹'
      {b}]).map Prod.snd = (q b).toMeasure := by
  rw [cond_toMeasure_bind_biasPMF_zero (fun c ↦ (q c).map (Prod.mk c)) measurable_fst (fun c p hp ↦
    by rw [PMF.support_map] at hp; rcases hp with ⟨_, _, hEq⟩; rw [← hEq]) b, PMF.toMeasure_map _ _
    measurable_snd, PMF.map_comp]; exact congrArg PMF.toMeasure (PMF.map_id _)
@[simp] theorem map_snd_cond_fst_rootLeafBroadcastMeasure (ε : ℝ) (t : ℕ) (b : Bool) :
    ((rootLeafBroadcastMeasure ι ε t)[|Prod.fst ⁻¹' {b}]).map Prod.snd =
      leafBroadcastCondMeasure ι ε t b := map_snd_cond_fst_bind_mk (leafBroadcastCondPMF ι ε t) b
@[simp] theorem map_snd_cond_fst_noisyRootLeafBroadcastMeasure (ε ψ : ℝ) (t : ℕ) (b : Bool) :
    ((noisyRootLeafBroadcastMeasure ι ε ψ t)[|Prod.fst ⁻¹' {b}]).map Prod.snd =
      noisyLeafBroadcastCondMeasure ι ε ψ t b := by
  rw [noisyRootLeafBroadcastMeasure_def, noisyRootLeafBroadcastPMF_eq_bind_cond]
  exact map_snd_cond_fst_bind_mk (noisyLeafBroadcastCondPMF ι ε ψ t) b
private lemma map_subtreeConfigAt_treeBroadcastPMF (ε : ℝ) : ∀ {s r t : ℕ} (h : s + r = t) (u : Fin
    s → ι), (treeBroadcastPMF ι ε t).map (fun ω ↦ subtreeConfigAt h ω u) = treeBroadcastPMF ι ε r
  | 0, r, t, h, u => by
    obtain rfl : r = t := by omega
    rw [show (fun ω : TreeNode ι r → Bool ↦ subtreeConfigAt (Nat.zero_add r) ω u) = id from
      funext fun ω ↦ funext fun x ↦ congrArg ω (treeNode_mk_eq (Nat.zero_add x.1.val) <| funext
      fun i ↦ by simpa [Fin.natAdd] using Fin.append_right u x.2 (Fin.cast _ i)), PMF.map_id]
  | s + 1, r, t, h, u => by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨s + r, by omega⟩; have h' : s + r = t' := by omega
    rw [show u = Fin.cons (u 0) (Fin.tail u) from (Fin.cons_self_tail u).symm]
    refine (Eq.trans ?_ (map_subtreeConfigAt_treeBroadcastPMF ε h' (Fin.tail u)))
    have hstep (b : Bool) : (treeBroadcastCondPMF ι ε (t' + 1) b).map (fun ω ↦ subtreeConfigAt h
        ω (Fin.cons (u 0) (Fin.tail u))) = ((edgeStepPMF ε b).bind (treeBroadcastCondPMF ι ε
        t')).map (fun ω' ↦ subtreeConfigAt h' ω' (Fin.tail u)) := by
      rw [treeBroadcastCondPMF_succ_pi, PMF.map_comp, show ((fun ω ↦ subtreeConfigAt h ω
          (Fin.cons (u 0) (Fin.tail u))) ∘ fun f ↦ (TreeNode.consEquiv ι Bool t').symm (b, f)) =
          (fun ω' ↦ subtreeConfigAt h' ω' (Fin.tail u)) ∘ fun f : ι → TreeNode ι t' → Bool ↦
            f (u 0) from funext fun f ↦ funext fun x ↦ by
            have hn : subtreeNodeAt h (Fin.cons (u 0) (Fin.tail u)) x = TreeNode.child (u 0)
              (subtreeNodeAt h' (Fin.tail u) x) := treeNode_mk_eq (Nat.add_right_comm s 1 x.1.val)
              (Fin.append_cons (u 0) (Fin.tail u) x.2)
            change (TreeNode.consEquiv ι Bool t').symm (b, f) _ = f (u 0) _
            rw [hn, TreeNode.consEquiv_symm_child], ← PMF.map_comp, pmf_map_eval_pi]
    rw [treeBroadcastPMF_def, PMF.map_bind]; simp_rw [hstep, ← PMF.map_bind, ← PMF.bind_bind,
      bind_biasPMF_zero_edgeStepPMF, ← treeBroadcastPMF_def]
/-- Every vertex $x \in \mathbb{T}_t(\iota)$ has uniform `biasPMF 0` marginal. -/
theorem map_eval_treeBroadcastPMF (ε : ℝ) {t : ℕ} (x : TreeNode ι t) :
    (treeBroadcastPMF ι ε t).map (fun ω ↦ ω x) = biasPMF 0 := by
  rcases x with ⟨⟨s, hs⟩, u⟩
  rw [show (fun ω : TreeNode ι t → Bool ↦ ω ⟨⟨s, hs⟩, u⟩) = (fun ω' : TreeNode ι (t - s) → Bool ↦
      ω' TreeNode.root) ∘ fun ω ↦ subtreeConfigAt (show s + (t - s) = t by omega) ω u from
      funext fun ω ↦ by simp [subtreeConfigAt, subtreeNodeAt_root],
    ← PMF.map_comp, map_subtreeConfigAt_treeBroadcastPMF, treeBroadcastPMF_def, PMF.map_bind]
  have hr (r : ℕ) (b : Bool) : (treeBroadcastCondPMF ι ε r b).map (· TreeNode.root) = PMF.pure b :=
    by cases r <;> [rw [treeBroadcastCondPMF_zero, PMF.pure_map];
      (rw [treeBroadcastCondPMF_succ_pi, PMF.map_comp]; exact PMF.map_const _ b)]
  simp [hr]
/-- Every vertex $x \in \mathbb{T}_t(\iota)$ has uniform `biasMeasure 0` marginal. -/
theorem map_eval_treeBroadcastMeasure (ε : ℝ) {t : ℕ} (x : TreeNode ι t) :
    (treeBroadcastMeasure ι ε t).map (fun ω ↦ ω x) = biasMeasure 0 := by
  rw [treeBroadcastMeasure_def, biasMeasure_def, PMF.toMeasure_map _ _ (measurable_pi_apply x),
    map_eval_treeBroadcastPMF]
/-- Every single-vertex spin event $\{\omega \mid \omega(x) = b\}$ has probability $1 / 2$. -/
theorem treeBroadcastMeasure_node_eq_half (ε : ℝ) {t : ℕ} (x : TreeNode ι t) (b : Bool) :
    treeBroadcastMeasure ι ε t {ω | ω x = b} = 1 / 2 := by
  change treeBroadcastMeasure ι ε t ((fun ω ↦ ω x) ⁻¹' {b}) = 1 / 2
  rw [← Measure.map_apply (measurable_pi_apply x) (measurableSet_singleton b),
    map_eval_treeBroadcastMeasure, biasMeasure_def, PMF.toMeasure_apply_singleton _ b (by simp),
    biasPMF_zero_apply]
private lemma map_subtreeConfigAt_cond_treeBroadcastMeasure (ε : ℝ) {s r t : ℕ} (h : s + r = t)
    (u : Fin s → ι) (b : Bool) : ((treeBroadcastMeasure ι ε t)[|{ω | ω ⟨⟨s, by omega⟩, u⟩ =
      b}]).map (fun ω ↦ subtreeConfigAt h ω u) = treeBroadcastCondMeasure ι ε r b := by
  have hmeas : Measurable (fun ω : TreeNode ι t → Bool ↦ subtreeConfigAt h ω u) :=
    Measurable.of_eval fun x ↦ measurable_pi_apply (subtreeNodeAt h u x)
  have hcond (μ : Measure (TreeNode ι t → Bool)) {Φ : (TreeNode ι t → Bool) → (TreeNode ι r → Bool)}
      (hΦ : Measurable Φ) {A : Set (TreeNode ι r → Bool)} (hA : MeasurableSet A) :
      (μ[|Φ ⁻¹' A]).map Φ = (μ.map Φ)[|A] := by
    ext B hB; simp only [Measure.map_apply hΦ hB, ProbabilityTheory.cond, smul_apply,
      Measure.restrict_apply (hΦ hB), Measure.restrict_apply hB, Measure.map_apply hΦ hA,
      Measure.map_apply hΦ (hB.inter hA), Set.preimage_inter]
  rw [show {ω : TreeNode ι t → Bool | ω ⟨⟨s, by omega⟩, u⟩ = b} = (fun ω ↦ subtreeConfigAt h ω u)
      ⁻¹' ((fun ω' : TreeNode ι r → Bool ↦ ω' TreeNode.root) ⁻¹' {b}) from by ext ω; simp
      [subtreeConfigAt, subtreeNodeAt_root], hcond _ hmeas (measurable_pi_apply TreeNode.root
      (measurableSet_singleton b)), treeBroadcastMeasure_def, PMF.toMeasure_map _ _ hmeas,
    map_subtreeConfigAt_treeBroadcastPMF, ← treeBroadcastMeasure_def]
  exact cond_toMeasure_bind_biasPMF_zero (treeBroadcastCondPMF ι ε r) (measurable_pi_apply
    TreeNode.root) (fun _ _ hω ↦ root_eq_of_mem_support_treeBroadcastCondPMF ι ε hω) b
/-- **Subtree Markov restriction (leaves):** conditioned on $\omega(s, u) = b$, leaves are BP. -/
theorem map_subtreeLeaves_cond_treeBroadcastMeasure (ε : ℝ) (s r : ℕ) (u : Fin s → ι) (b : Bool) :
    ((treeBroadcastMeasure ι ε (s + r))[|{ω | ω ⟨⟨s, by omega⟩, u⟩ = b}]).map
      (fun ω ↦ subtreeLeaves (leafConfigOfTree ω) u) = leafBroadcastCondMeasure ι ε r b := by
  have hm : Measurable (leafConfigOfTree (ι := ι) (t := r)) := Measurable.of_eval fun _ ↦
    measurable_pi_apply _
  rw [show (fun ω : TreeNode ι (s + r) → Bool ↦ subtreeLeaves (leafConfigOfTree ω) u) =
      leafConfigOfTree ∘ fun ω ↦ subtreeConfigAt rfl ω u from rfl, ← Measure.map_map hm
      (Measurable.of_eval fun x ↦ measurable_pi_apply (subtreeNodeAt rfl u x)),
    map_subtreeConfigAt_cond_treeBroadcastMeasure ι ε rfl u b, treeBroadcastCondMeasure_def,
    PMF.toMeasure_map _ _ hm, map_leafConfigOfTree_treeBroadcastCondPMF,
    leafBroadcastCondMeasure_def]
/-- **Subtree Markov restriction (children):** child spins and subtrees factor independently. -/
theorem map_children_subtreeLeaves_cond_treeBroadcastMeasure (ε : ℝ) (s r' : ℕ) (u : Fin s → ι)
    (b : Bool) : ((treeBroadcastMeasure ι ε (s + (r' + 1)))[|{ω | ω ⟨⟨s, by omega⟩, u⟩ = b}]).map
      (fun ω ↦ (fun i : ι ↦ ω ⟨⟨s + 1, by omega⟩, Fin.snoc u i⟩,
        fun i : ι ↦ childLeafSlice (subtreeLeaves (leafConfigOfTree ω) u) i)) =
      ((PMF.pi fun _ : ι ↦ edgeStepPMF ε b).bind (fun c ↦ (PMF.pi fun i : ι ↦
        leafBroadcastCondPMF ι ε r' (c i)).map (fun σ ↦ (c, σ)))).toMeasure := by
  let Φ : (TreeNode ι (r' + 1) → Bool) → (ι → Bool) × (ι → LeafCfg ι r') := fun ω' ↦
    (fun i ↦ ω' (TreeNode.child i TreeNode.root), fun i ↦ childLeafSlice (leafConfigOfTree ω') i)
  have hmeas_Φ : Measurable Φ := (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
    (Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  rw [show (fun ω : TreeNode ι (s + (r' + 1)) → Bool ↦ (fun i : ι ↦ ω ⟨⟨s + 1, by omega⟩,
        Fin.snoc u i⟩, fun i : ι ↦ childLeafSlice (subtreeLeaves (leafConfigOfTree ω) u) i)) =
      Φ ∘ fun ω ↦ subtreeConfigAt rfl ω u from by
      ext ω i
      · exact (congrArg ω (treeNode_mk_eq rfl (Fin.snoc_eq_append u i).symm : subtreeNodeAt rfl u
          (TreeNode.child i TreeNode.root) = ⟨⟨s + 1, by omega⟩, Fin.snoc u i⟩)).symm
      · rfl, ← Measure.map_map hmeas_Φ (Measurable.of_eval fun x ↦
      measurable_pi_apply (subtreeNodeAt rfl u x)), map_subtreeConfigAt_cond_treeBroadcastMeasure
      ι ε rfl u b, treeBroadcastCondMeasure_def, PMF.toMeasure_map _ _ hmeas_Φ]; congr 1
  rw [treeBroadcastCondPMF, PMF.map_comp, PMF.map_bind]; congr 1 with c
  have hmap_eq : (PMF.pi fun i : ι ↦ treeBroadcastCondPMF ι ε r' (c i)).map (fun f ↦
      (fun i ↦ f i TreeNode.root, fun i ↦ leafConfigOfTree (f i))) = (PMF.pi fun i : ι ↦
      treeBroadcastCondPMF ι ε r' (c i)).map (fun f ↦ (c, fun i ↦ leafConfigOfTree (f i))) := by
    ext p; rw [PMF.map_apply, PMF.map_apply]; refine tsum_congr fun f ↦ ?_
    by_cases hf : f ∈ (PMF.pi fun i : ι ↦ treeBroadcastCondPMF ι ε r' (c i)).support
    · rw [funext fun i ↦ root_eq_of_mem_support_treeBroadcastCondPMF ι ε (by
        rw [PMF.support_pi] at hf; exact hf i (Set.mem_univ i))]
    · rw [PMF.mem_support_iff, not_not] at hf; simp [hf]
  rw [show (Φ ∘ fun f ↦ (TreeNode.consEquiv ι Bool r').symm (b, f)) = fun f : ι → TreeNode ι r' →
      Bool ↦ (fun i ↦ f i TreeNode.root, fun i ↦ leafConfigOfTree (f i)) from by ext f i w <;>
      simp [Φ, childLeafSlice_apply, leafConfigOfTree_apply, ← TreeNode.child_leaf], hmap_eq,
    show (fun f : ι → TreeNode ι r' → Bool ↦ (c, fun i ↦ leafConfigOfTree (f i))) =
      (fun σ ↦ (c, σ)) ∘ fun f i ↦ leafConfigOfTree (f i) from rfl, ← PMF.map_comp, pmf_map_pi]
  simp_rw [map_leafConfigOfTree_treeBroadcastCondPMF]
end BroadcastFamily
end BroadcastLaws
/-! ### 3. Belief propagation recursion, algebraic properties, and exactness -/
section BeliefPropagation
private abbrev JointCfg (ι : Type*) (t : ℕ) := Bool × LeafCfg ι t × LeafCfg ι t
section ImplicitBP
variable {ι : Type*} [Fintype ι]
/-- One-step binary Ising BP update aggregating child biases $x : \iota \to \mathbb{R}$. -/
noncomputable def bpStep (ε : ℝ) (x : ι → ℝ) : ℝ :=
  ((∏ i, (1 + ε * x i)) - (∏ i, (1 - ε * x i))) / ((∏ i, (1 + ε * x i)) + (∏ i, (1 - ε * x i)))
theorem bpStep_def (ε : ℝ) (x : ι → ℝ) : bpStep ε x = ((∏ i, (1 + ε * x i)) -
    (∏ i, (1 - ε * x i))) / ((∏ i, (1 + ε * x i)) + (∏ i, (1 - ε * x i))) := rfl
/-- Bottom-up belief propagation recursion evaluating the root spin bias from leaf biases $z$. -/
noncomputable def bpFromLeaves (ε : ℝ) : ∀ t : ℕ, ((Fin t → ι) → ℝ) → ℝ
  | 0, z => z Fin.elim0
  | t + 1, z => bpStep ε (fun i ↦ bpFromLeaves ε t (childLeafSlice z i))
@[simp] theorem bpFromLeaves_zero (ε : ℝ) (z : (Fin 0 → ι) → ℝ) :
    bpFromLeaves ε 0 z = z Fin.elim0 := rfl
@[simp] theorem bpFromLeaves_succ (ε : ℝ) (t : ℕ) (z : (Fin (t + 1) → ι) → ℝ) :
    bpFromLeaves ε (t + 1) z = bpStep ε (fun i ↦ bpFromLeaves ε t (childLeafSlice z i)) := rfl
/-- Exact belief propagation root bias $\mathrm{BP}(\sigma_L) \in [-1, 1]$ from clean leaf spins. -/
noncomputable def bpBelief (ε : ℝ) (t : ℕ) (σ_L : (Fin t → ι) → Bool) : ℝ :=
  bpFromLeaves ε t (fun v ↦ isingSpin (σ_L v))
theorem bpBelief_def (ε : ℝ) (t : ℕ) (σ_L : (Fin t → ι) → Bool) :
    bpBelief ε t σ_L = bpFromLeaves ε t (fun v ↦ isingSpin (σ_L v)) := rfl
/-- Belief propagation root bias from noisy leaves initialized with $\psi\,\mathrm{isingSpin}$. -/
noncomputable def noisyBpBelief (ε ψ : ℝ) (t : ℕ) (σ_L : (Fin t → ι) → Bool) : ℝ :=
  bpFromLeaves ε t (fun v ↦ ψ * isingSpin (σ_L v))
theorem noisyBpBelief_def (ε ψ : ℝ) (t : ℕ) (σ_L : (Fin t → ι) → Bool) :
    noisyBpBelief ε ψ t σ_L = bpFromLeaves ε t (fun v ↦ ψ * isingSpin (σ_L v)) := rfl
/-- Whenever $|\varepsilon x_i| \le 1$ for every $i \in \iota$, `bpStep ε x ∈ [-1, 1]`. -/
theorem bpStep_mem_Icc {ε : ℝ} {x : ι → ℝ} (hx : ∀ i, |ε * x i| ≤ 1) :
    bpStep ε x ∈ Set.Icc (-1 : ℝ) 1 := by
  have ha : 0 ≤ ∏ i, (1 + ε * x i) := Finset.prod_nonneg fun i _ ↦ by linarith [(abs_le.1 (hx i)).1]
  have hb : 0 ≤ ∏ i, (1 - ε * x i) := Finset.prod_nonneg fun i _ ↦ by linarith [(abs_le.1 (hx i)).2]
  rw [bpStep_def]; rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · rw [← h0, div_zero]; exact ⟨by norm_num, by norm_num⟩
  · constructor <;> [rw [le_div_iff₀ hpos]; rw [div_le_iff₀ hpos]] <;> linarith
/-- Whenever $\varepsilon \in [-1, 1]$ and $z(v) \in [-1, 1]$, `bpFromLeaves ε t z ∈ [-1, 1]`. -/
theorem bpFromLeaves_mem_Icc {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) : ∀ (t : ℕ) {z : (Fin t → ι) →
    ℝ}, (∀ v, z v ∈ Set.Icc (-1 : ℝ) 1) → bpFromLeaves ε t z ∈ Set.Icc (-1 : ℝ) 1
  | 0, _, hz => hz Fin.elim0
  | _ + 1, _, hz => bpStep_mem_Icc fun i ↦ abs_mul_le_one hε (bpFromLeaves_mem_Icc hε _ fun w ↦
    hz (Fin.cons i w))
/-- For $\varepsilon \in [-1, 1]$, `bpBelief ε t σ_L` lies in $[-1, 1]$. -/
theorem bpBelief_mem_Icc {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ)
    (σ_L : (Fin t → ι) → Bool) : bpBelief ε t σ_L ∈ Set.Icc (-1 : ℝ) 1 :=
  bpFromLeaves_mem_Icc hε t fun v ↦ by cases σ_L v <;> simp
/-- For $\varepsilon, \psi \in [-1, 1]$, `noisyBpBelief ε ψ t σ_L` lies in $[-1, 1]$. -/
theorem noisyBpBelief_mem_Icc {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1)
    (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ) (σ_L : (Fin t → ι) → Bool) :
    noisyBpBelief ε ψ t σ_L ∈ Set.Icc (-1 : ℝ) 1 := bpFromLeaves_mem_Icc hε t fun v ↦ by
  cases σ_L v <;> simp <;> constructor <;> linarith [hψ.1, hψ.2]
@[simp] theorem bpStep_neg (ε : ℝ) (x : ι → ℝ) : bpStep ε (-x) = -bpStep ε x := by
  simp only [bpStep_def, Pi.neg_apply, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]; ring
@[simp] theorem bpFromLeaves_neg (ε : ℝ) : ∀ (t : ℕ) (z : (Fin t → ι) → ℝ),
    bpFromLeaves ε t (-z) = -bpFromLeaves ε t z
  | 0, _ => rfl
  | t + 1, z => by simp only [bpFromLeaves_succ]; rw [show (fun i ↦ bpFromLeaves ε t
    (childLeafSlice (-z) i)) = -(fun i ↦ bpFromLeaves ε t (childLeafSlice z i)) from funext fun i ↦
    bpFromLeaves_neg ε t (childLeafSlice z i), bpStep_neg]
@[simp] theorem bpBelief_flipConfig (ε : ℝ) (t : ℕ) (σ_L : (Fin t → ι) → Bool) :
    bpBelief ε t (flipConfig σ_L) = -bpBelief ε t σ_L := by
  rw [bpBelief_def, show (fun v ↦ isingSpin (flipConfig σ_L v)) = -(fun v ↦ isingSpin (σ_L v))
    from funext fun _ ↦ by simp, bpFromLeaves_neg, ← bpBelief_def]
@[simp] theorem noisyBpBelief_flipConfig (ε ψ : ℝ) (t : ℕ) (σ_L : (Fin t → ι) → Bool) :
    noisyBpBelief ε ψ t (flipConfig σ_L) = -noisyBpBelief ε ψ t σ_L := by
  rw [noisyBpBelief_def, show (fun v ↦ ψ * isingSpin (flipConfig σ_L v)) =
    -(fun v ↦ ψ * isingSpin (σ_L v)) from funext fun _ ↦ by simp, bpFromLeaves_neg,
    ← noisyBpBelief_def]
/-- Log-likelihood-ratio form of `bpStep` when $|\varepsilon x_i| < 1$ for all $i \in \iota$. -/
theorem bpStep_eq_two_div_one_add_prod_sub_one {ε : ℝ} {x : ι → ℝ} (hx : ∀ i, |ε * x i| < 1) :
    bpStep ε x = 2 / (1 + ∏ i, ((1 - ε * x i) / (1 + ε * x i))) - 1 := by
  have hA : 0 < ∏ i, (1 + ε * x i) := Finset.prod_pos fun i _ ↦ by linarith [(abs_lt.mp (hx i)).1]
  have hB : 0 ≤ ∏ i, (1 - ε * x i) :=
    Finset.prod_nonneg fun i _ ↦ by linarith [(abs_lt.mp (hx i)).2]
  rw [bpStep_def, Finset.prod_div_distrib]
  field_simp [hA.ne', (add_pos_of_pos_of_nonneg hA hB).ne']; ring
end ImplicitBP
section ExplicitBP
variable (ι : Type*) [Fintype ι]
/-- Posterior distribution on the root spin given clean leaves $\sigma_L$. -/
noncomputable def posteriorRootGivenLeaves (ε : ℝ) (t : ℕ) (σ_L : (Fin t → ι) → Bool) :
    Measure Bool := ((rootLeafBroadcastMeasure ι ε t)[|Prod.snd ⁻¹' {σ_L}]).map Prod.fst
theorem posteriorRootGivenLeaves_def (ε : ℝ) (t : ℕ) (σ_L : (Fin t → ι) → Bool) :
    posteriorRootGivenLeaves ι ε t σ_L =
      ((rootLeafBroadcastMeasure ι ε t)[|Prod.snd ⁻¹' {σ_L}]).map Prod.fst := rfl
/-- Posterior distribution on the root spin given noisy leaves $\tilde{\sigma}_L$. -/
noncomputable def noisyPosteriorRootGivenLeaves (ε ψ : ℝ) (t : ℕ) (σ_L : (Fin t → ι) → Bool) :
    Measure Bool := ((noisyRootLeafBroadcastMeasure ι ε ψ t)[|Prod.snd ⁻¹' {σ_L}]).map Prod.fst
theorem noisyPosteriorRootGivenLeaves_def (ε ψ : ℝ) (t : ℕ) (σ_L : (Fin t → ι) → Bool) :
    noisyPosteriorRootGivenLeaves ι ε ψ t σ_L =
      ((noisyRootLeafBroadcastMeasure ι ε ψ t)[|Prod.snd ⁻¹' {σ_L}]).map Prod.fst := rfl
private lemma uniform_root_marginal_toReal {α : Type*} [Finite α] (p : PMF (Bool × α))
    (cond_p : Bool → PMF α) (hp : ∀ b x, p (b, x) = (1 / 2 : ℝ≥0∞) * cond_p b x) (x : α) :
    (p.map Prod.snd x).toReal = ((cond_p true x).toReal + (cond_p false x).toReal) / 2 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [PMF.map_snd_apply_fintype, Fintype.sum_bool, hp true x, hp false x, ← mul_add,
    ENNReal.toReal_mul, ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  norm_num; ring
private lemma pi_bind_leafCons_rec (ε : ℝ) {t : ℕ} (cond_prev : Bool → PMF (LeafCfg ι t))
    (c : Bool) (σ : LeafCfg ι (t + 1)) :
    ((PMF.pi fun _ : ι ↦ (edgeStepPMF ε c).bind cond_prev).map (leafConsEquiv ι Bool t).symm) σ =
      ∏ i : ι, ∑ d : Bool, edgeStepPMF ε c d * cond_prev d (childLeafSlice σ i) := by
  rw [pmf_map_equiv_symm_apply _ (leafConsEquiv ι Bool t) σ, PMF.pi_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [PMF.bind_apply, tsum_fintype, leafConsEquiv_apply]
private lemma likelihood_step_eq_marginal_mul_bp {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) {t : ℕ}
    (cond_prev : Bool → PMF (LeafCfg ι t)) (cond_next : Bool → PMF (LeafCfg ι (t + 1)))
    (marg_prev : LeafCfg ι t → ℝ) (marg_next : LeafCfg ι (t + 1) → ℝ) (bp_prev : LeafCfg ι t → ℝ)
    (hbp_bdd : ∀ w, bp_prev w ∈ Set.Icc (-1 : ℝ) 1) (hrec : ∀ c σ, cond_next c σ =
      ∏ i : ι, ∑ d : Bool, edgeStepPMF ε c d * cond_prev d (childLeafSlice σ i))
    (hmarg_next : ∀ σ, marg_next σ = ((cond_next true σ).toReal + (cond_next false σ).toReal) / 2)
    (hind : ∀ i c σ, (cond_prev c (childLeafSlice σ i)).toReal =
      marg_prev (childLeafSlice σ i) * (1 + isingSpin c * bp_prev (childLeafSlice σ i)))
    (σ : LeafCfg ι (t + 1)) (b : Bool) : (cond_next b σ).toReal =
      marg_next σ * (1 + isingSpin b * bpStep ε (fun i ↦ bp_prev (childLeafSlice σ i))) := by
  have hstep (c : Bool) : (cond_next c σ).toReal = ∏ i, marg_prev (childLeafSlice σ i) *
      (1 + ε * isingSpin c * bp_prev (childLeafSlice σ i)) := by
    rw [hrec c σ, ENNReal.toReal_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_bool, ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)) (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_edgeStepPMF_eq_isingSpin hε c true,
      toReal_edgeStepPMF_eq_isingSpin hε c false, hind i true σ, hind i false σ,
      isingSpin_true, isingSpin_false]; ring
  set M := ∏ i, marg_prev (childLeafSlice σ i); set A := ∏ i, (1 + ε * bp_prev (childLeafSlice σ i))
  set B := ∏ i, (1 - ε * bp_prev (childLeafSlice σ i))
  have ht : (cond_next true σ).toReal = M * A := by
    simpa [M, A, Finset.prod_mul_distrib] using hstep true
  have hf : (cond_next false σ).toReal = M * B := by
    simpa [M, B, Finset.prod_mul_distrib, sub_eq_add_neg, mul_neg] using hstep false
  have hA : 0 ≤ A := Finset.prod_nonneg fun i _ ↦ by linarith [(abs_le.mp (abs_mul_le_one hε
    (hbp_bdd (childLeafSlice σ i)))).1]
  have hB : 0 ≤ B := Finset.prod_nonneg fun i _ ↦ by linarith [(abs_le.mp (abs_mul_le_one hε
    (hbp_bdd (childLeafSlice σ i)))).2]
  rw [hmarg_next σ, ht, hf, bpStep_def]
  change _ = ((M * A + M * B) / 2) * (1 + isingSpin b * ((A - B) / (A + B)))
  rcases eq_or_lt_of_le (add_nonneg hA hB) with h0 | hpos
  · cases b <;> [rw [hf]; rw [ht]] <;> simp [(by linarith : A = 0), (by linarith : B = 0)]
  · cases b <;> [rw [hf, isingSpin_false]; rw [ht, isingSpin_true]] <;>
      field_simp [hpos.ne'] <;> ring
private lemma clean_likelihood_eq_marginal_mul_bp {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ (t : ℕ) (b : Bool) (σ_L : LeafCfg ι t), (leafBroadcastCondPMF ι ε t b σ_L).toReal =
      ((rootLeafBroadcastPMF ι ε t).map Prod.snd σ_L).toReal * (1 + isingSpin b * bpBelief ε t σ_L)
  | 0, b, σ_L => by
    have h0 (c : Bool) : leafBroadcastCondPMF ι ε 0 c σ_L = if σ_L Fin.elim0 = c then 1 else 0 := by
      rw [leafBroadcastCondPMF_zero, PMF.pure_apply]; by_cases hc : σ_L Fin.elim0 = c
      · simp [show σ_L = fun _ ↦ c from funext fun v ↦ by rw [Subsingleton.elim v Fin.elim0, hc]]
      · simp [hc, show σ_L ≠ fun _ ↦ c from fun h ↦ hc (congrFun h Fin.elim0)]
    rw [uniform_root_marginal_toReal _ _ (rootLeafBroadcastPMF_apply ι ε 0), h0 true, h0 false,
      h0 b, bpBelief_def, bpFromLeaves_zero]; cases b <;> cases σ_L Fin.elim0 <;> norm_num
  | t + 1, b, σ_L => likelihood_step_eq_marginal_mul_bp ι hε (leafBroadcastCondPMF ι ε t)
      (leafBroadcastCondPMF ι ε (t + 1)) (fun w ↦ ((rootLeafBroadcastPMF ι ε t).map Prod.snd
        w).toReal) (fun σ ↦ ((rootLeafBroadcastPMF ι ε (t + 1)).map Prod.snd σ).toReal)
      (bpBelief ε t) (bpBelief_mem_Icc hε t) (fun c σ ↦ (leafBroadcastCondPMF_succ_eq_pi_bind
        ι ε t c).symm ▸ pi_bind_leafCons_rec ι ε _ c σ) (uniform_root_marginal_toReal _ _
        (rootLeafBroadcastPMF_apply ι ε (t + 1))) (fun i c σ ↦
        clean_likelihood_eq_marginal_mul_bp hε t c (childLeafSlice σ i)) σ_L b
private lemma noisy_likelihood_eq_marginal_mul_bp {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1)
    (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) : ∀ (t : ℕ) (b : Bool) (σ_tilde : LeafCfg ι t),
    (noisyLeafBroadcastCondPMF ι ε ψ t b σ_tilde).toReal =
      ((noisyRootLeafBroadcastPMF ι ε ψ t).map Prod.snd σ_tilde).toReal *
        (1 + isingSpin b * noisyBpBelief ε ψ t σ_tilde)
  | 0, b, σ_tilde => by
    have hc (c : Bool) : (noisyLeafBroadcastCondPMF ι ε ψ 0 c σ_tilde).toReal =
        (1 + ψ * isingSpin c * isingSpin (σ_tilde Fin.elim0)) / 2 := by
      rw [noisyLeafBroadcastCondPMF_def, leafBroadcastCondPMF_zero, PMF.pure_bind,
        noisyLeafChannelPMF_def, PMF.pi_apply, Fintype.prod_subsingleton _ Fin.elim0,
        toReal_edgeStepPMF_eq_isingSpin hψ]
    rw [uniform_root_marginal_toReal _ _ (noisyRootLeafBroadcastPMF_apply ι ε ψ 0),
      hc true, hc false, hc b, noisyBpBelief_def, bpFromLeaves_zero]
    simp only [isingSpin_true, isingSpin_false]; ring
  | t + 1, b, σ_tilde => likelihood_step_eq_marginal_mul_bp ι hε (noisyLeafBroadcastCondPMF ι ε ψ t)
      (noisyLeafBroadcastCondPMF ι ε ψ (t + 1)) (fun w ↦ ((noisyRootLeafBroadcastPMF ι ε ψ t).map
        Prod.snd w).toReal) (fun σ ↦ ((noisyRootLeafBroadcastPMF ι ε ψ (t + 1)).map Prod.snd
        σ).toReal) (noisyBpBelief ε ψ t) (noisyBpBelief_mem_Icc hε hψ t) (fun c σ ↦
        (noisyLeafBroadcastCondPMF_succ_eq_pi_bind ι ε ψ t c).symm ▸ pi_bind_leafCons_rec ι ε _
        c σ) (uniform_root_marginal_toReal _ _ (noisyRootLeafBroadcastPMF_apply ι ε ψ (t + 1)))
      (fun i c σ ↦ noisy_likelihood_eq_marginal_mul_bp hε hψ t c (childLeafSlice σ i)) σ_tilde b
/-- Positivity of conditional leaf probabilities at depth $t + 1$ for $\varepsilon \in (-1, 1)$. -/
theorem leafBroadcastCondPMF_succ_ne_zero {ε : ℝ} (hε : ε ∈ Set.Ioo (-1 : ℝ) 1) : ∀ (t : ℕ) (b :
    Bool) (σ_L : (Fin (t + 1) → ι) → Bool), leafBroadcastCondPMF ι ε (t + 1) b σ_L ≠ 0
  | 0, b, σ_L => by
    rw [leafBroadcastCondPMF_succ_eq_pi_bind, pi_bind_leafCons_rec]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_; rw [Fintype.sum_bool]; intro hsum
    have h0 := add_eq_zero.mp hsum; let c := childLeafSlice σ_L i Fin.elim0
    have h1 : childLeafSlice σ_L i = fun _ ↦ c := funext fun _ ↦ congrArg _ (Subsingleton.elim _ _)
    have ht : edgeStepPMF ε b c * leafBroadcastCondPMF ι ε 0 c (childLeafSlice σ_L i) = 0 := by
      cases hc : c <;> [exact h0.2; exact h0.1]
    rw [show leafBroadcastCondPMF ι ε 0 c (childLeafSlice σ_L i) = 1 by simp [h1], mul_one] at ht
    exact edgeStepPMF_ne_zero hε b c ht
  | t + 1, b, σ_L => by
    rw [leafBroadcastCondPMF_succ_eq_pi_bind, pi_bind_leafCons_rec]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_; rw [Fintype.sum_bool]; intro hsum
    rcases mul_eq_zero.mp (add_eq_zero.mp hsum).1 with h1 | h2
    · exact edgeStepPMF_ne_zero hε b true h1
    · exact leafBroadcastCondPMF_succ_ne_zero hε t true (childLeafSlice σ_L i) h2
/-- Positivity of conditional noisy leaf probabilities when $\psi \in (-1, 1)$. -/
theorem noisyLeafBroadcastCondPMF_ne_zero {ε ψ : ℝ} (hψ : ψ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℕ) (b : Bool)
    (σ_tilde : (Fin t → ι) → Bool) : noisyLeafBroadcastCondPMF ι ε ψ t b σ_tilde ≠ 0 := by
  classical
  let _ : Fintype (LeafCfg ι t) := Fintype.ofFinite _
  rw [noisyLeafBroadcastCondPMF_def, PMF.bind_apply, tsum_fintype]
  obtain ⟨σ_L, hσ⟩ := (leafBroadcastCondPMF ι ε t b).support_nonempty; intro hsum
  rcases mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp hsum σ_L (Finset.mem_univ σ_L)) with h1 | h2
  · exact (PMF.mem_support_iff _ _).mp hσ h1
  · rw [noisyLeafChannelPMF_def, PMF.pi_apply] at h2
    obtain ⟨v, _, hv⟩ := Finset.prod_eq_zero_iff.mp h2; exact edgeStepPMF_ne_zero hψ (σ_L v) _ hv
private lemma noisyRootLeafBroadcastPMF_snd_ne_zero {ε ψ : ℝ} (hψ : ψ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℕ)
    (σ_tilde : LeafCfg ι t) : (noisyRootLeafBroadcastPMF ι ε ψ t).map Prod.snd σ_tilde ≠ 0 := by
  classical
  let _ : Fintype (LeafCfg ι t) := Fintype.ofFinite _
  rw [PMF.map_snd_apply_fintype, Fintype.sum_bool, noisyRootLeafBroadcastPMF_apply]
  intro h0; exact noisyLeafBroadcastCondPMF_ne_zero ι hψ t true σ_tilde
    (by simpa using (mul_eq_zero.mp (add_eq_zero.mp h0).1).resolve_left (by norm_num))
private lemma posterior_measure_singleton_eq_cond_div_marginal {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF (Bool × α)) (cond_p : Bool → PMF α)
    (hp : ∀ b x, p (b, x) = (1 / 2 : ℝ≥0∞) * cond_p b x) (x : α) (hmarg_ne : p.map Prod.snd x ≠ 0)
    (bp_val : ℝ) (hbp : bp_val ∈ Set.Icc (-1 : ℝ) 1)
    (hlik : ∀ b, (cond_p b x).toReal = (p.map Prod.snd x).toReal * (1 + isingSpin b * bp_val)) :
    ((p.toMeasure)[|Prod.snd ⁻¹' {x}]).map Prod.fst = biasMeasure bp_val := by
  classical
  have hm_pos : 0 < (p.map Prod.snd x).toReal := ENNReal.toReal_pos hmarg_ne (PMF.apply_ne_top _ _)
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply measurable_fst (measurableSet_singleton b), ProbabilityTheory.cond,
    smul_apply, Measure.restrict_apply (measurable_fst (measurableSet_singleton b)),
    ← Measure.map_apply measurable_snd (measurableSet_singleton x),
    PMF.toMeasure_map _ _ measurable_snd, PMF.toMeasure_apply_singleton _ x (by simp), smul_eq_mul,
    biasMeasure_def, PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b), show Prod.fst
      ⁻¹' {b} ∩ Prod.snd ⁻¹' {x} = {(b, x)} by ext ⟨b', x'⟩; simp [Prod.ext_iff],
    PMF.toMeasure_apply_singleton _ (b, x) (measurableSet_singleton (b, x)), hp b x]
  refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hmarg_ne)
    (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _))) (PMF.apply_ne_top _ _)).mp ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, hlik b,
    toReal_biasPMF_apply_of_mem_Icc hbp b, show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num]
  field_simp [hm_pos.ne']
/-- **Exactness of clean BP:** for $\varepsilon \in (-1, 1)$, clean posterior matches `bpBelief`. -/
theorem posteriorRootGivenLeaves_eq_biasMeasure {ε : ℝ} (hε : ε ∈ Set.Ioo (-1 : ℝ) 1) (t : ℕ) (σ_L :
    (Fin t → ι) → Bool) : posteriorRootGivenLeaves ι ε t σ_L = biasMeasure (bpBelief ε t σ_L) := by
  classical
  refine posterior_measure_singleton_eq_cond_div_marginal (rootLeafBroadcastPMF ι ε t)
    (leafBroadcastCondPMF ι ε t) (rootLeafBroadcastPMF_apply ι ε t) σ_L ?_ (bpBelief ε t σ_L)
    (bpBelief_mem_Icc ⟨hε.1.le, hε.2.le⟩ t σ_L)
    (fun b ↦ clean_likelihood_eq_marginal_mul_bp ι ⟨hε.1.le, hε.2.le⟩ t b σ_L)
  rw [PMF.map_snd_apply_fintype, Fintype.sum_bool, rootLeafBroadcastPMF_apply,
    rootLeafBroadcastPMF_apply]; intro h0
  have h1 := (mul_eq_zero.mp (add_eq_zero.mp h0).1).resolve_left (by norm_num); cases t with
  | zero =>
    have h_eq : σ_L = fun _ ↦ σ_L Fin.elim0 := funext fun v ↦ by rw [Subsingleton.elim v Fin.elim0]
    cases hσ : σ_L Fin.elim0 <;>
      [simp [h_eq.trans (by rw [hσ])] at h0; simp [h_eq.trans (by rw [hσ])] at h1]
  | succ t => exact leafBroadcastCondPMF_succ_ne_zero ι hε t true σ_L h1
/-- **Exactness of noisy BP:** for $\varepsilon, \psi \in (-1, 1)$, noisy posterior matches BP. -/
theorem noisyPosteriorRootGivenLeaves_eq_biasMeasure {ε ψ : ℝ} (hε : ε ∈ Set.Ioo (-1 : ℝ) 1)
    (hψ : ψ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℕ) (σ_tilde : (Fin t → ι) → Bool) :
    noisyPosteriorRootGivenLeaves ι ε ψ t σ_tilde = biasMeasure (noisyBpBelief ε ψ t σ_tilde) :=
  posterior_measure_singleton_eq_cond_div_marginal _ _ (noisyRootLeafBroadcastPMF_apply ι ε ψ t) _
    (noisyRootLeafBroadcastPMF_snd_ne_zero ι hψ t σ_tilde) _ (noisyBpBelief_mem_Icc ⟨hε.1.le,
    hε.2.le⟩ ⟨hψ.1.le, hψ.2.le⟩ t σ_tilde) (fun b ↦ noisy_likelihood_eq_marginal_mul_bp ι ⟨hε.1.le,
    hε.2.le⟩ ⟨hψ.1.le, hψ.2.le⟩ t b _)
private lemma jointCleanNoisyBroadcastPMF_apply (ε ψ : ℝ) (t : ℕ) (b : Bool)
    (σ_L σ_tilde : LeafCfg ι t) : jointCleanNoisyBroadcastPMF ι ε ψ t (b, σ_L, σ_tilde) =
      rootLeafBroadcastPMF ι ε t (b, σ_L) * noisyLeafChannelPMF ι ψ t σ_L σ_tilde := by
  classical
  rw [jointCleanNoisyBroadcastPMF_def, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (b, σ_L)]
  · rw [PMF.map_apply, tsum_eq_single σ_tilde] <;> simp +contextual [fun (x : LeafCfg ι t)
      (hx : x ≠ σ_tilde) ↦ show (b, σ_L, σ_tilde) ≠ (b, σ_L, x) from fun h ↦ hx (by cases h; rfl)]
  · intro p _ hp; rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero, mul_zero]; intro s _
    split_ifs with hEq <;> [exact absurd (by cases hEq; rfl : p = (b, σ_L)) hp; rfl]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
private lemma map_noisy_jointCleanNoisyBroadcastPMF (ε ψ : ℝ) (t : ℕ) : (jointCleanNoisyBroadcastPMF
    ι ε ψ t).map (fun q ↦ (q.1, q.2.2)) = noisyRootLeafBroadcastPMF ι ε ψ t := by
  rw [jointCleanNoisyBroadcastPMF_def, noisyRootLeafBroadcastPMF_def, PMF.map_bind]
  congr 1 with p; rw [PMF.map_comp]; rfl
private lemma jointCleanNoisy_sum_eq_fiber (ε ψ : ℝ) (t : ℕ) [Fintype (LeafCfg ι t)]
    (f : JointCfg ι t → ℝ) : (∑ q : JointCfg ι t, (jointCleanNoisyBroadcastPMF ι ε ψ t q).toReal *
      f q) = ∑ σ_tilde : LeafCfg ι t, ∑ b : Bool, ∑ σ_L : LeafCfg ι t,
      (jointCleanNoisyBroadcastPMF ι ε ψ t (b, σ_L, σ_tilde)).toReal * f (b, σ_L, σ_tilde) := by
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
  simp_rw [show ∀ b : LeafCfg ι t, (∑ a : Bool, ∑ c : LeafCfg ι t,
    (jointCleanNoisyBroadcastPMF ι ε ψ t (a, b, c)).toReal * f (a, b, c)) = ∑ c : LeafCfg ι t,
    ∑ a : Bool, (jointCleanNoisyBroadcastPMF ι ε ψ t (a, b, c)).toReal * f (a, b, c) from
    fun _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
private lemma joint_noisy_cond_sum (ε ψ : ℝ) (t : ℕ) [Fintype (LeafCfg ι t)] (b : Bool)
    (σ_tilde : LeafCfg ι t) : ∑ σ_L : LeafCfg ι t, (leafBroadcastCondPMF ι ε t b σ_L).toReal *
      (noisyLeafChannelPMF ι ψ t σ_L σ_tilde).toReal =
      (noisyLeafBroadcastCondPMF ι ε ψ t b σ_tilde).toReal := by
  rw [noisyLeafBroadcastCondPMF_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul]
private lemma joint_noisy_fiber_sum (ε ψ : ℝ) (t : ℕ) [Fintype (LeafCfg ι t)]
    (σ_tilde : LeafCfg ι t) : ∑ b : Bool, ∑ σ_L : LeafCfg ι t, (jointCleanNoisyBroadcastPMF ι ε ψ t
      (b, σ_L, σ_tilde)).toReal =
      ((noisyRootLeafBroadcastPMF ι ε ψ t).map Prod.snd σ_tilde).toReal := by
  simp_rw [jointCleanNoisyBroadcastPMF_apply, rootLeafBroadcastPMF_apply, ENNReal.toReal_mul,
    show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num, mul_assoc, ← Finset.mul_sum, Fintype.sum_bool,
    joint_noisy_cond_sum, uniform_root_marginal_toReal _ _ (noisyRootLeafBroadcastPMF_apply ι ε ψ
      t)]; ring
private lemma joint_sum_bp_eq_noisy {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1)
    (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ) [Fintype (LeafCfg ι t)] (σ_tilde : LeafCfg ι t) :
    ∑ b : Bool, ∑ σ_L : LeafCfg ι t, (jointCleanNoisyBroadcastPMF ι ε ψ t
      (b, σ_L, σ_tilde)).toReal * bpBelief ε t σ_L =
      ((noisyRootLeafBroadcastPMF ι ε ψ t).map Prod.snd σ_tilde).toReal *
        noisyBpBelief ε ψ t σ_tilde := by
  have hinner (σ_L : LeafCfg ι t) : 1 / 2 * (leafBroadcastCondPMF ι ε t true σ_L).toReal *
      (noisyLeafChannelPMF ι ψ t σ_L σ_tilde).toReal * bpBelief ε t σ_L + 1 / 2 *
      (leafBroadcastCondPMF ι ε t false σ_L).toReal * (noisyLeafChannelPMF ι ψ t σ_L σ_tilde).toReal
      * bpBelief ε t σ_L = ((leafBroadcastCondPMF ι ε t true σ_L).toReal -
        (leafBroadcastCondPMF ι ε t false σ_L).toReal) *
          (noisyLeafChannelPMF ι ψ t σ_L σ_tilde).toReal / 2 := by
    have ht := clean_likelihood_eq_marginal_mul_bp ι hε t true σ_L
    have hf := clean_likelihood_eq_marginal_mul_bp ι hε t false σ_L
    have hm := uniform_root_marginal_toReal _ _ (rootLeafBroadcastPMF_apply ι ε t) σ_L
    simp only [isingSpin_true, isingSpin_false] at ht hf; rw [ht, hf] at hm ⊢; linarith
  rw [Finset.sum_comm]; simp_rw [Fintype.sum_bool, jointCleanNoisyBroadcastPMF_apply,
    rootLeafBroadcastPMF_apply, ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num,
    hinner, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib, joint_noisy_cond_sum]
  have ht := noisy_likelihood_eq_marginal_mul_bp ι hε hψ t true σ_tilde
  have hf := noisy_likelihood_eq_marginal_mul_bp ι hε hψ t false σ_tilde
  simp only [isingSpin_true, isingSpin_false] at ht hf; rw [ht, hf]; ring
/-- **Clean-to-noisy CE (fiber):** conditioning on $\tilde{\sigma}_L$ yields `noisyBpBelief`. -/
theorem integral_bpBelief_cond_noisyLeaf {ε ψ : ℝ} (hε : ε ∈ Set.Ioo (-1 : ℝ) 1)
    (hψ : ψ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℕ) (σ_tilde : (Fin t → ι) → Bool) :
    ∫ q, bpBelief ε t q.2.1 ∂((jointCleanNoisyBroadcastMeasure ι ε ψ t)[|{q | q.2.2 = σ_tilde}]) =
      noisyBpBelief ε ψ t σ_tilde := by
  classical
  let S : Set (JointCfg ι t) := {q | q.2.2 = σ_tilde}
  have hm : Measurable (fun q : JointCfg ι t ↦ q.2.2) := measurable_snd.comp measurable_snd
  have hm_eq : jointCleanNoisyBroadcastMeasure ι ε ψ t S =
      (noisyRootLeafBroadcastPMF ι ε ψ t).map Prod.snd σ_tilde := by
    rw [show S = (fun q : JointCfg ι t ↦ q.2.2) ⁻¹' {σ_tilde} from rfl,
      ← Measure.map_apply hm (measurableSet_singleton _), jointCleanNoisyBroadcastMeasure_def,
      PMF.toMeasure_map _ _ hm, show (fun q : JointCfg ι t ↦ q.2.2) =
        Prod.snd ∘ fun q ↦ (q.1, q.2.2) from rfl, ← PMF.map_comp,
      map_noisy_jointCleanNoisyBroadcastPMF, PMF.toMeasure_apply_singleton _ _ (by simp)]
  have hm_pos : 0 < (jointCleanNoisyBroadcastMeasure ι ε ψ t S).toReal := ENNReal.toReal_pos
    (hm_eq ▸ noisyRootLeafBroadcastPMF_snd_ne_zero ι hψ t σ_tilde) (measure_ne_top _ S)
  have hterm (q : JointCfg ι t) : (((jointCleanNoisyBroadcastMeasure ι ε ψ t)[|S]).real {q} •
      bpBelief ε t q.2.1) = (jointCleanNoisyBroadcastMeasure ι ε ψ t S).toReal⁻¹ *
        ((jointCleanNoisyBroadcastPMF ι ε ψ t q).toReal * (if q.2.2 = σ_tilde then
          bpBelief ε t q.2.1 else 0)) := by
    rw [ProbabilityTheory.cond, Measure.real, smul_apply, Measure.restrict_apply
      (measurableSet_singleton q), smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      mul_assoc]; congr 1; by_cases hq : q.2.2 = σ_tilde
    · rw [show {q} ∩ S = {q} by ext x; simp [S, hq], jointCleanNoisyBroadcastMeasure_def,
        PMF.toMeasure_apply_singleton _ q (by simp), ite_eq_left_iff.mpr (by tauto)]
    · rw [show {q} ∩ S = ∅ by ext x; simp [S, hq], measure_empty, ENNReal.toReal_zero,
        ite_eq_right_iff.mpr (by tauto), mul_zero, zero_mul]
  rw [integral_fintype .of_finite, Finset.sum_congr rfl fun q _ ↦ hterm q, ← Finset.mul_sum,
    show (∑ q : JointCfg ι t, (jointCleanNoisyBroadcastPMF ι ε ψ t q).toReal * (if q.2.2 =
      σ_tilde then bpBelief ε t q.2.1 else 0)) = ∑ s : LeafCfg ι t, ∑ b : Bool, ∑ σ_L :
      LeafCfg ι t, (jointCleanNoisyBroadcastPMF ι ε ψ t (b, σ_L, s)).toReal * (if s = σ_tilde then
      bpBelief ε t σ_L else 0) from jointCleanNoisy_sum_eq_fiber ι ε ψ t _,
    Finset.sum_eq_single σ_tilde]
  · simp only [↓reduceIte]; rw [joint_sum_bp_eq_noisy ι ⟨hε.1.le, hε.2.le⟩ ⟨hψ.1.le, hψ.2.le⟩,
      hm_eq, inv_mul_cancel_left₀ (hm_eq ▸ hm_pos).ne']
  · exact fun s _ hs ↦ by simp [hs]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
/-- **Clean-to-noisy `condExp`:** conditioning `bpBelief` on $\tilde{\sigma}_L$ gives noisy BP. -/
theorem condExp_bpBelief_eq_noisyBpBelief {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1)
    (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ) : (jointCleanNoisyBroadcastMeasure ι ε ψ t)[fun q ↦
      bpBelief ε t q.2.1 | MeasurableSpace.comap (fun q ↦ q.2.2) inferInstance] =ᵐ[
        jointCleanNoisyBroadcastMeasure ι ε ψ t] fun q ↦ noisyBpBelief ε ψ t q.2.2 := by
  classical
  let _ : Fintype (LeafCfg ι t) := Fintype.ofFinite _; let π_n : JointCfg ι t → LeafCfg ι t :=
    fun q ↦ q.2.2; have hπ : Measurable π_n := measurable_snd.comp measurable_snd
  have hm_le : MeasurableSpace.comap π_n inferInstance ≤
      (inferInstance : MeasurableSpace (JointCfg ι t)) :=
    fun _ ⟨T, _, hT⟩ ↦ hT ▸ hπ (MeasurableSet.of_discrete (s := T))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le Integrable.of_finite (fun s _ _ ↦
    IntegrableOn.of_finite s.toFinite) ?_ ((measurable_of_finite (noisyBpBelief ε ψ t)).comp
      (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable.aestronglyMeasurable).symm
  rintro s ⟨T, _, rfl⟩ _
  have hsplit (f : JointCfg ι t → ℝ) : ∫ q in π_n ⁻¹' T, f q ∂(jointCleanNoisyBroadcastMeasure
      ι ε ψ t) = ∑ σ_tilde ∈ T.toFinset, ∑ b : Bool, ∑ σ_L : LeafCfg ι t,
        (jointCleanNoisyBroadcastPMF ι ε ψ t (b, σ_L, σ_tilde)).toReal * f (b, σ_L, σ_tilde) := by
    rw [← integral_indicator (hπ (MeasurableSet.of_discrete (s := T))),
      jointCleanNoisyBroadcastMeasure_def, PMF.integral_eq_sum]
    simp_rw [smul_eq_mul, Set.indicator_apply, mul_ite, mul_zero, show ∀ q : JointCfg ι t,
      (if q ∈ π_n ⁻¹' T then (jointCleanNoisyBroadcastPMF ι ε ψ t q).toReal * f q else 0) =
        (jointCleanNoisyBroadcastPMF ι ε ψ t q).toReal * (if q.2.2 ∈ T then f q else 0) from
      fun q ↦ by change (if q.2.2 ∈ T then _ else _) = _; by_cases h : q.2.2 ∈ T <;> simp [h],
      jointCleanNoisy_sum_eq_fiber]
    refine (Finset.sum_subset (Finset.subset_univ T.toFinset) fun c _ hc ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun c hc ↦ ?_) <;> [simp [show c ∉ T by simpa using hc];
        simp [show c ∈ T by simpa using hc]]
  change ∫ x in π_n ⁻¹' T, noisyBpBelief ε ψ t x.2.2 ∂_ = ∫ q in π_n ⁻¹' T, bpBelief ε t q.2.1 ∂_
  rw [hsplit _, hsplit _]; refine Finset.sum_congr rfl fun σ_tilde _ ↦ ?_
  simp_rw [← Finset.sum_mul]; rw [joint_noisy_fiber_sum ι ε ψ t, joint_sum_bp_eq_noisy ι hε hψ]
private lemma integral_pushforward_pmf {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Countable β]
    (p : PMF α) (Φ : α → β) (hΦ : Measurable Φ) (f : β → ℝ) :
    ∫ a, f (Φ a) ∂p.toMeasure = ∫ b, f b ∂(p.map Φ).toMeasure := by
  have hp := integral_map hΦ.aemeasurable (AEStronglyMeasurable.of_discrete (μ :=
    p.toMeasure.map Φ)) (f := f); rw [PMF.toMeasure_map _ _ hΦ] at hp; exact hp.symm
/-- **$L^2$ Pythagorean identity** relating clean and noisy BP beliefs. -/
theorem integral_sub_noisyBpBelief_sq {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (hψ : ψ ∈ Set.Icc (-1
    : ℝ) 1) (t : ℕ) : ∫ q, (bpBelief ε t q.2.1 - noisyBpBelief ε ψ t q.2.2) ^ 2
        ∂(jointCleanNoisyBroadcastMeasure ι ε ψ t) =
      (∫ p, (bpBelief ε t p.2) ^ 2 ∂(rootLeafBroadcastMeasure ι ε t)) -
        ∫ p, (noisyBpBelief ε ψ t p.2) ^ 2 ∂(noisyRootLeafBroadcastMeasure ι ε ψ t) := by
  classical
  have hm_clean : (jointCleanNoisyBroadcastPMF ι ε ψ t).map (fun q ↦ (q.1, q.2.1)) =
      rootLeafBroadcastPMF ι ε t := by
    rw [jointCleanNoisyBroadcastPMF_def, PMF.map_bind]
    simp_rw [show ∀ p : Bool × LeafCfg ι t, ((noisyLeafChannelPMF ι ψ t p.2).map (fun s ↦
      (p.1, p.2, s))).map (fun q ↦ (q.1, q.2.1)) = PMF.pure p from fun p ↦ by
      rw [PMF.map_comp]; exact PMF.map_const _ p, PMF.bind_pure]
  have hclean := integral_pushforward_pmf (jointCleanNoisyBroadcastPMF ι ε ψ t) (fun q ↦ (q.1,
    q.2.1)) (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) (fun p ↦ (bpBelief ε t
    p.2) ^ 2)
  have hnoisy := integral_pushforward_pmf (jointCleanNoisyBroadcastPMF ι ε ψ t) (fun q ↦ (q.1,
    q.2.2)) (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) (fun p ↦ (noisyBpBelief ε
    ψ t p.2) ^ 2)
  rw [hm_clean, ← jointCleanNoisyBroadcastMeasure_def, ← rootLeafBroadcastMeasure_def] at hclean
  rw [map_noisy_jointCleanNoisyBroadcastPMF, ← jointCleanNoisyBroadcastMeasure_def,
    ← noisyRootLeafBroadcastMeasure_def] at hnoisy
  have hcross : ∫ q, bpBelief ε t q.2.1 * noisyBpBelief ε ψ t q.2.2
      ∂(jointCleanNoisyBroadcastMeasure ι ε ψ t) = ∫ q, (noisyBpBelief ε ψ t q.2.2) ^ 2
        ∂(jointCleanNoisyBroadcastMeasure ι ε ψ t) := by
    rw [jointCleanNoisyBroadcastMeasure_def, PMF.integral_eq_sum, PMF.integral_eq_sum]
    simp only [smul_eq_mul]; change (∑ q, _) = ∑ q, _; rw [jointCleanNoisy_sum_eq_fiber ι ε ψ t _,
      jointCleanNoisy_sum_eq_fiber ι ε ψ t _]; refine Finset.sum_congr rfl fun σ_tilde _ ↦ ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul]; rw [joint_sum_bp_eq_noisy ι hε hψ t σ_tilde,
      joint_noisy_fiber_sum ι ε ψ t σ_tilde]; ring
  rw [show (fun q : JointCfg ι t ↦ (bpBelief ε t q.2.1 - noisyBpBelief ε ψ t q.2.2) ^ 2) = fun q ↦
      (bpBelief ε t q.2.1) ^ 2 - 2 * (bpBelief ε t q.2.1 * noisyBpBelief ε ψ t q.2.2) +
        (noisyBpBelief ε ψ t q.2.2) ^ 2 from funext fun _ ↦ by ring, integral_add
      Integrable.of_finite Integrable.of_finite, integral_sub Integrable.of_finite
      Integrable.of_finite, integral_const_mul, hcross, hclean, hnoisy]; ring
end ExplicitBP
end BeliefPropagation
/-! ### 4. Nishimori identities, Bayes optimality, and leaf spin-sum moments -/
section NishimoriAndMoments
section ImplicitMoments
variable {ι : Type*} [Fintype ι]
/-- Total leaf spin sum $\sum_{v \in \iota^t} \mathrm{isingSpin}(\sigma_L(v))$. -/
def leafSpinSum {t : ℕ} (σ_L : (Fin t → ι) → Bool) : ℝ := ∑ v : Fin t → ι, isingSpin (σ_L v)
theorem leafSpinSum_def {t : ℕ} (σ_L : (Fin t → ι) → Bool) :
    leafSpinSum σ_L = ∑ v : Fin t → ι, isingSpin (σ_L v) := rfl
@[simp] theorem leafSpinSum_zero (σ_L : (Fin 0 → ι) → Bool) : leafSpinSum σ_L =
    isingSpin (σ_L Fin.elim0) := by rw [leafSpinSum_def, Fintype.sum_subsingleton _ Fin.elim0]
theorem leafSpinSum_succ {t : ℕ} (σ_L : (Fin (t + 1) → ι) → Bool) : leafSpinSum σ_L =
    ∑ i : ι, leafSpinSum (childLeafSlice σ_L i) := by
  rw [leafSpinSum_def, ← (Fin.consEquiv (fun _ : Fin (t + 1) ↦ ι)).sum_comp,
    Fintype.sum_prod_type]; rfl
@[simp] theorem leafSpinSum_flipConfig {t : ℕ} (σ_L : (Fin t → ι) → Bool) :
    leafSpinSum (flipConfig σ_L) = -leafSpinSum σ_L := by simp [leafSpinSum_def, flipConfig_apply]
end ImplicitMoments
private lemma nishimori_sq_aux {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite α] (p : PMF (Bool × α)) (cond_p : Bool → PMF α) (bp_val : α → ℝ)
    (hlik : ∀ b x, (cond_p b x).toReal = (p.map Prod.snd x).toReal * (1 + isingSpin b * bp_val x)) :
    ∫ x, bp_val x ∂(cond_p true).toMeasure = ∫ q, (bp_val q.2) ^ 2 ∂p.toMeasure := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hsum : ∑ x : α, (cond_p true x).toReal = ∑ x : α, (cond_p false x).toReal := by
    rw [PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one]
  simp_rw [hlik true, hlik false, isingSpin_true, isingSpin_false, one_mul, neg_one_mul,
    mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  have hdiff : ∑ x : α, (p.map Prod.snd x).toReal * bp_val x = 0 := by linarith
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum]; simp_rw [smul_eq_mul, hlik true]
  rw [show ∑ x : α, (p.map Prod.snd x).toReal * (1 + isingSpin true * bp_val x) * bp_val x =
      (∑ x : α, (p.map Prod.snd x).toReal * bp_val x) + ∑ x : α, (p.map Prod.snd x).toReal *
        (bp_val x) ^ 2 by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring,
    hdiff, zero_add, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; dsimp only
  rw [← Finset.sum_mul, ← ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _,
    PMF.map_snd_apply_fintype]
private lemma integral_one_step_true_aux (ι : Type*) [Finite ι] {ε : ℝ}
    (hε : ε ∈ Set.Icc (-1 : ℝ) 1) {t : ℕ} (q_cond : Bool → PMF (LeafCfg ι t))
    (q_succ : PMF (LeafCfg ι (t + 1))) (hslice : ∀ i : ι,
      q_succ.map (fun σ_L ↦ childLeafSlice σ_L i) = (edgeStepPMF ε true).bind q_cond)
    (hflip : (q_cond true).map flipConfig = q_cond false) (f : LeafCfg ι t → ℝ) (c : ℝ)
    (hf_flip : ∀ w, f (flipConfig w) = c * f w) (i : ι) :
    ∫ σ_L, f (childLeafSlice σ_L i) ∂q_succ.toMeasure =
      ((1 + ε) / 2 + c * ((1 - ε) / 2)) * ∫ w, f w ∂(q_cond true).toMeasure := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι; let _ : Fintype (LeafCfg ι t) := Fintype.ofFinite _
  have hm := integral_pushforward_pmf (q_cond true) flipConfig (measurable_of_finite _) f
  rw [hflip, PMF.integral_eq_sum, PMF.integral_eq_sum] at hm
  rw [integral_pushforward_pmf _ _ (measurable_of_finite _) f, hslice i,
    PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp_rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, smul_eq_mul, ENNReal.toReal_add
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)) (ENNReal.mul_ne_top
    (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)), ENNReal.toReal_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, show ∑ w : LeafCfg ι t,
    (q_cond false w).toReal * f w = c * ∑ w : LeafCfg ι t, (q_cond true w).toReal * f w by
    simpa [smul_eq_mul, hf_flip, mul_left_comm, ← Finset.mul_sum] using hm.symm,
    toReal_edgeStepPMF_of_mem_Icc hε true true, toReal_edgeStepPMF_of_mem_Icc hε true false]
  simp only [↓reduceIte, Bool.false_eq_true]; ring
private lemma prob_estimator_eq_root_le_aux {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] (p : PMF (Bool × α)) (cond_p : Bool → PMF α)
    (hp : ∀ b x, p (b, x) = (1 / 2 : ℝ≥0∞) * cond_p b x) (bp_val : α → ℝ)
    (hlik : ∀ b x, (cond_p b x).toReal = (p.map Prod.snd x).toReal * (1 + isingSpin b * bp_val x))
    (est : α → Bool) : p.toMeasure.real {q : Bool × α | est q.2 = q.1} ≤
      (1 + ∫ q : Bool × α, |bp_val q.2| ∂p.toMeasure) / 2 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [show p.toMeasure.real {q | est q.2 = q.1} = ∑ x : α, (p (est x, x)).toReal from by
      rw [Measure.real, PMF.toMeasure_apply_fintype]; simp_rw [Set.indicator_apply]
      rw [ENNReal.toReal_sum fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top],
        Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun x _ ↦
        by rw [Finset.sum_eq_single (est x)] <;> simp +contextual [Ne.symm],
    show ∫ q : Bool × α, |bp_val q.2| ∂p.toMeasure =
        ∑ x : α, (p.map Prod.snd x).toReal * |bp_val x| from by
      rw [PMF.integral_eq_sum, Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun _ _
        ↦ ?_; simp_rw [smul_eq_mul, ← Finset.sum_mul, PMF.map_snd_apply_fintype, ENNReal.toReal_sum
        fun _ _ ↦ PMF.apply_ne_top _ _]]
  calc ∑ x : α, (p (est x, x)).toReal
    _ ≤ ∑ x : α, (p.map Prod.snd x).toReal * (1 + |bp_val x|) / 2 := Finset.sum_le_sum fun x _ ↦ by
        rw [hp (est x) x, ENNReal.toReal_mul, hlik (est x) x,
          show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num]
        have hm : 0 ≤ (p.map Prod.snd x).toReal := ENNReal.toReal_nonneg
        have hs : isingSpin (est x) * bp_val x ≤ |bp_val x| := by
          cases est x <;> simp [neg_le_abs, le_abs_self]
        nlinarith
    _ = (1 + ∑ x : α, (p.map Prod.snd x).toReal * |bp_val x|) / 2 := by
        simp_rw [mul_add, mul_one, ← Finset.sum_div, Finset.sum_add_distrib, PMF.sum_toReal_eq_one]
section ExplicitMoments
variable (ι : Type*) [Fintype ι]
/-- **Clean Nishimori identity:** `bpBelief` conditional mean given `true` equals second moment. -/
theorem integral_bpBelief_cond_true_eq_sq {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ) :
    ∫ σ_L, bpBelief ε t σ_L ∂(leafBroadcastCondMeasure ι ε t true) =
      ∫ p, (bpBelief ε t p.2) ^ 2 ∂(rootLeafBroadcastMeasure ι ε t) :=
  nishimori_sq_aux _ _ (bpBelief ε t) (clean_likelihood_eq_marginal_mul_bp ι hε t)
/-- **Noisy Nishimori identity:** noisy BP conditional mean given `true` equals second moment. -/
theorem integral_noisyBpBelief_cond_true_eq_sq {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1)
    (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ) :
    ∫ σ_tilde, noisyBpBelief ε ψ t σ_tilde ∂(noisyLeafBroadcastCondMeasure ι ε ψ t true) =
      ∫ p, (noisyBpBelief ε ψ t p.2) ^ 2 ∂(noisyRootLeafBroadcastMeasure ι ε ψ t) :=
  nishimori_sq_aux _ _ (noisyBpBelief ε ψ t) (noisy_likelihood_eq_marginal_mul_bp ι hε hψ t)
/-- **One-step clean Nishimori recursion:** expected child belief shrinks by $\varepsilon$. -/
theorem integral_bpBelief_one_step_true {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ) (i : ι) :
    ∫ σ_L, bpBelief ε t (childLeafSlice σ_L i) ∂(leafBroadcastCondMeasure ι ε (t + 1) true) =
      ε * ∫ w, bpBelief ε t w ∂(leafBroadcastCondMeasure ι ε t true) := by
  have h := integral_one_step_true_aux ι hε (leafBroadcastCondPMF ι ε t)
    (leafBroadcastCondPMF ι ε (t + 1) true) (map_childLeafSlice_leafBroadcastCondPMF ι ε t true)
    (leafBroadcastCondPMF_false_eq_map_flipConfig ι ε t) (bpBelief ε t) (-1) (fun _ ↦ by simp) i
  rwa [show (1 + ε) / 2 + (-1 : ℝ) * ((1 - ε) / 2) = ε by ring] at h
/-- **One-step noisy Nishimori recursion:** expected child noisy belief shrinks by $\varepsilon$. -/
theorem integral_noisyBpBelief_one_step_true {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (ψ : ℝ)
    (t : ℕ) (i : ι) : ∫ σ_tilde, noisyBpBelief ε ψ t (childLeafSlice σ_tilde i)
      ∂(noisyLeafBroadcastCondMeasure ι ε ψ (t + 1) true) =
      ε * ∫ w, noisyBpBelief ε ψ t w ∂(noisyLeafBroadcastCondMeasure ι ε ψ t true) := by
  have h := integral_one_step_true_aux ι hε (noisyLeafBroadcastCondPMF ι ε ψ t)
    (noisyLeafBroadcastCondPMF ι ε ψ (t + 1) true) (map_childLeafSlice_noisyLeafBroadcastCondPMF ι
    ε ψ t true) (noisyLeafBroadcastCondPMF_not_eq_map_flipConfig ι ε ψ t true)
    (noisyBpBelief ε ψ t) (-1) (fun _ ↦ by simp) i
  rwa [show (1 + ε) / 2 + (-1 : ℝ) * ((1 - ε) / 2) = ε by ring] at h
/-- **Bayes optimality (clean):** success rate is at most $(1 + \mathbb{E}[|\mathrm{BP}|]) / 2$. -/
theorem prob_estimator_eq_root_le_bpBelief {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ)
    (est : ((Fin t → ι) → Bool) → Bool) : (rootLeafBroadcastMeasure ι ε t).real {p | est p.2 = p.1}
      ≤ (1 + ∫ p, |bpBelief ε t p.2| ∂(rootLeafBroadcastMeasure ι ε t)) / 2 :=
  prob_estimator_eq_root_le_aux _ _ (rootLeafBroadcastPMF_apply ι ε t) _
    (clean_likelihood_eq_marginal_mul_bp ι hε t) est
/-- **Bayes optimality (noisy):** success rate is $\le (1 + \mathbb{E}[|\mathrm{BP}_n|]) / 2$. -/
theorem prob_estimator_eq_root_le_noisyBpBelief {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1)
    (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ) (est : ((Fin t → ι) → Bool) → Bool) :
    (noisyRootLeafBroadcastMeasure ι ε ψ t).real {p | est p.2 = p.1} ≤
      (1 + ∫ p, |noisyBpBelief ε ψ t p.2| ∂(noisyRootLeafBroadcastMeasure ι ε ψ t)) / 2 :=
  prob_estimator_eq_root_le_aux _ _ (noisyRootLeafBroadcastPMF_apply ι ε ψ t) _
    (noisy_likelihood_eq_marginal_mul_bp ι hε hψ t) est
private lemma child_leafSpinSum_cond_true {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ) (i : ι) :
    ∫ σ_L, leafSpinSum (childLeafSlice σ_L i) ∂(leafBroadcastCondMeasure ι ε (t + 1) true) =
      ε * ∫ w, leafSpinSum w ∂(leafBroadcastCondMeasure ι ε t true) := by
  have h := integral_one_step_true_aux ι hε (leafBroadcastCondPMF ι ε t)
    (leafBroadcastCondPMF ι ε (t + 1) true) (map_childLeafSlice_leafBroadcastCondPMF ι ε t true)
    (leafBroadcastCondPMF_false_eq_map_flipConfig ι ε t) leafSpinSum (-1) (fun _ ↦ by simp) i
  rwa [show (1 + ε) / 2 + (-1 : ℝ) * ((1 - ε) / 2) = ε by ring] at h
/-- Conditional expectation of `leafSpinSum` under `leafBroadcastCondMeasure ι ε t true`. -/
theorem integral_leafSpinSum_cond_true {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) : ∀ t : ℕ,
    ∫ σ_L, leafSpinSum σ_L ∂(leafBroadcastCondMeasure ι ε t true) = (ε * (Fintype.card ι : ℝ)) ^ t
  | 0 => by rw [leafBroadcastCondMeasure_def, leafBroadcastCondPMF_zero, PMF.toMeasure_pure]; simp
  | t + 1 => by simp_rw [leafSpinSum_succ, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
    child_leafSpinSum_cond_true ι hε t, integral_leafSpinSum_cond_true hε t, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, pow_succ]; ring
private lemma integral_leafSpinSum_sq_cond_true {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) : ∀ t : ℕ,
    ∫ σ_L, (leafSpinSum σ_L) ^ 2 ∂(leafBroadcastCondMeasure ι ε t true) =
      (ε * (Fintype.card ι : ℝ)) ^ (2 * t) + (1 - ε ^ 2) * (Fintype.card ι : ℝ) ^ t *
        ∑ j ∈ Finset.range t, (ε ^ 2 * (Fintype.card ι : ℝ)) ^ j
  | 0 => by rw [leafBroadcastCondMeasure_def, leafBroadcastCondPMF_zero, PMF.toMeasure_pure]; simp
  | t + 1 => by
    classical
    have hdiag (i : ι) : ∫ σ_L, (leafSpinSum (childLeafSlice σ_L i)) ^ 2
        ∂(leafBroadcastCondMeasure ι ε (t + 1) true) =
        ∫ w, (leafSpinSum w) ^ 2 ∂(leafBroadcastCondMeasure ι ε t true) := by
      have h := integral_one_step_true_aux ι hε (leafBroadcastCondPMF ι ε t)
        (leafBroadcastCondPMF ι ε (t + 1) true) (map_childLeafSlice_leafBroadcastCondPMF ι ε t true)
        (leafBroadcastCondPMF_false_eq_map_flipConfig ι ε t) (fun w ↦ (leafSpinSum w) ^ 2) 1
        (fun _ ↦ by simp) i
      rwa [show (1 + ε) / 2 + (1 : ℝ) * ((1 - ε) / 2) = 1 by ring, one_mul] at h
    have hprod {i j : ι} (hij : i ≠ j) : ∫ σ_L, leafSpinSum (childLeafSlice σ_L i) *
        leafSpinSum (childLeafSlice σ_L j) ∂(leafBroadcastCondMeasure ι ε (t + 1) true) =
          (ε * (ε * (Fintype.card ι : ℝ)) ^ t) ^ 2 := by
      let q : PMF (LeafCfg ι t) := (edgeStepPMF ε true).bind (leafBroadcastCondPMF ι ε t)
      have hpi : (leafBroadcastCondPMF ι ε (t + 1) true).map (leafConsEquiv ι Bool t) =
          PMF.pi (fun _ : ι ↦ q) := by
        rw [leafBroadcastCondPMF_succ_eq_pi_bind, PMF.map_comp, show (leafConsEquiv ι Bool t ∘
          (leafConsEquiv ι Bool t).symm) = id from funext (Equiv.apply_symm_apply _), PMF.map_id]
      have hpush := integral_pushforward_pmf (leafBroadcastCondPMF ι ε (t + 1) true)
        (leafConsEquiv ι Bool t) (measurable_of_finite _) fun g : ι → LeafCfg ι t ↦
          leafSpinSum (g i) * leafSpinSum (g j)
      have hp := integral_pushforward_pmf (leafBroadcastCondPMF ι ε (t + 1) true)
        (fun σ_L ↦ childLeafSlice σ_L i) (measurable_of_finite _) leafSpinSum
      rw [hpi] at hpush; rw [map_childLeafSlice_leafBroadcastCondPMF] at hp
      rw [leafBroadcastCondMeasure_def]; change ∫ σ_L, _ ∂_ = _
      simp only [leafConsEquiv_apply] at hpush; rw [hpush, PMF.integral_eq_sum]
      simp_rw [smul_eq_mul, PMF.pi_apply, ENNReal.toReal_prod, prod_filter_two_eq hij
        (fun (_ : ι) w ↦ (q w).toReal) (fun _ w ↦ leafSpinSum w) (fun _ ↦ PMF.sum_toReal_eq_one q)]
      rw [show ∑ w : LeafCfg ι t, (q w).toReal * leafSpinSum w = ∫ w, leafSpinSum w ∂q.toMeasure
        from by rw [PMF.integral_eq_sum]; simp [smul_eq_mul], ← hp, ← leafBroadcastCondMeasure_def,
        child_leafSpinSum_cond_true ι hε t i, integral_leafSpinSum_cond_true ι hε t, sq]
    simp_rw [show ∀ σ_L : LeafCfg ι (t + 1), (leafSpinSum σ_L) ^ 2 =
        ∑ i : ι, (leafSpinSum (childLeafSlice σ_L i)) ^ 2 + ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          leafSpinSum (childLeafSlice σ_L i) * leafSpinSum (childLeafSlice σ_L j) from fun σ_L ↦ by
      rw [leafSpinSum_succ, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum, fun i : ι ↦ show
        (∑ j : ι, leafSpinSum (childLeafSlice σ_L i) * leafSpinSum (childLeafSlice σ_L j)) =
          (leafSpinSum (childLeafSlice σ_L i)) ^ 2 + ∑ j ∈ Finset.univ.erase i, leafSpinSum
          (childLeafSlice σ_L i) * leafSpinSum (childLeafSlice σ_L j) from by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq], Finset.sum_add_distrib]]
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_finsetSum _ fun _ _ ↦
      Integrable.of_finite, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    simp_rw [hdiag, fun i : ι ↦ show ∫ σ_L, (∑ j ∈ Finset.univ.erase i,
        leafSpinSum (childLeafSlice σ_L i) * leafSpinSum (childLeafSlice σ_L j))
        ∂(leafBroadcastCondMeasure ι ε (t + 1) true) =
        ((Fintype.card ι : ℝ) - 1) * (ε * (ε * (Fintype.card ι : ℝ)) ^ t) ^ 2 from by
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, Finset.sum_congr rfl fun j hj ↦
          hprod (Finset.ne_of_mem_erase hj).symm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
        Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one],
      integral_leafSpinSum_sq_cond_true hε t, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_range_succ']
    set d : ℝ := (Fintype.card ι : ℝ); set S : ℝ := ∑ j ∈ Finset.range t, (ε ^ 2 * d) ^ j
    simp_rw [fun k : ℕ ↦ pow_succ' (ε ^ 2 * d) k, ← Finset.mul_sum]
    have hgeom : ε ^ 2 * d * S + 1 = S + (ε ^ 2 * d) ^ t := by linarith [geom_sum_mul (ε ^ 2 * d) t]
    rw [pow_zero, hgeom, show (ε * d) ^ (2 * (t + 1)) = ε ^ 2 * d ^ 2 * (ε * d) ^ (2 * t) by
      rw [show 2 * (t + 1) = 2 * t + 2 by ring, pow_add, mul_pow]; ring, show (ε * (ε * d) ^ t) ^ 2
      = ε ^ 2 * (ε * d) ^ (2 * t) by rw [mul_pow, ← pow_mul, mul_comm t 2], show (ε * d) ^ (2 * t)
      = (ε ^ 2) ^ t * (d ^ t * d ^ t) by rw [mul_pow, pow_mul, two_mul, pow_add], mul_pow,
      pow_succ d t]; ring
/-- Finite geometric sum formula for the conditional variance of `leafSpinSum`. -/
theorem variance_leafSpinSum_cond_true_sum {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ) : variance
    leafSpinSum (leafBroadcastCondMeasure ι ε t true) = (1 - ε ^ 2) * (Fintype.card ι : ℝ) ^ t *
      ∑ j ∈ Finset.range t, (ε ^ 2 * (Fintype.card ι : ℝ)) ^ j := by
  rw [variance_eq_sub .of_discrete, integral_leafSpinSum_cond_true ι hε t]; simp only [Pi.pow_apply]
  rw [integral_leafSpinSum_sq_cond_true ι hε t, ← pow_mul, mul_comm t 2]; ring
/-- Closed-form conditional variance of `leafSpinSum` when $\varepsilon^2 |\iota| \ne 1$. -/
theorem variance_leafSpinSum_cond_true {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ)
    (hcrit : ε ^ 2 * (Fintype.card ι : ℝ) ≠ 1) :
    variance leafSpinSum (leafBroadcastCondMeasure ι ε t true) = (1 - ε ^ 2) * (Fintype.card ι :
      ℝ) ^ t * (((ε ^ 2 * (Fintype.card ι : ℝ)) ^ t - 1) / (ε ^ 2 * (Fintype.card ι : ℝ) - 1)) :=
  by rw [variance_leafSpinSum_cond_true_sum ι hε t, geom_sum_eq hcrit]
private lemma edgeStep_isingSpin_sum {ψ : ℝ} (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (c : Bool) :
    ∑ b : Bool, (edgeStepPMF ψ c b).toReal * isingSpin b = ψ * isingSpin c := by
  rw [Fintype.sum_bool, toReal_edgeStepPMF_eq_isingSpin hψ, toReal_edgeStepPMF_eq_isingSpin hψ,
    isingSpin_true, isingSpin_false]; ring
private lemma leafSpinSum_sq_expand {t : ℕ} [DecidableEq (Fin t → ι)] (τ : LeafCfg ι t) :
    (leafSpinSum τ) ^ 2 = (Fintype.card ι : ℝ) ^ t +
      ∑ v : Fin t → ι, ∑ w ∈ Finset.univ.erase v, isingSpin (τ v) * isingSpin (τ w) := by
  rw [leafSpinSum_def, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum, fun v : Fin t → ι ↦ show
    (∑ w : Fin t → ι, isingSpin (τ v) * isingSpin (τ w)) = 1 + ∑ w ∈ Finset.univ.erase v,
      isingSpin (τ v) * isingSpin (τ w) from by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      ← sq, isingSpin_sq], Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
private lemma noisyLeafBroadcast_sum_eq (ε ψ : ℝ) (t : ℕ) [Fintype (LeafCfg ι t)]
    (g : LeafCfg ι t → ℝ) : ∫ σ_tilde, g σ_tilde ∂(noisyLeafBroadcastCondMeasure ι ε ψ t true) =
      ∑ σ_L : LeafCfg ι t, (leafBroadcastCondPMF ι ε t true σ_L).toReal * ∑ σ_tilde : LeafCfg ι t,
        (noisyLeafChannelPMF ι ψ t σ_L σ_tilde).toReal * g σ_tilde := by
  rw [noisyLeafBroadcastCondMeasure_def, PMF.integral_eq_sum]
  simp_rw [noisyLeafBroadcastCondPMF_def, PMF.bind_apply, tsum_fintype, smul_eq_mul,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ENNReal.toReal_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
/-- Conditional mean of `leafSpinSum` under noisy leaves is $\psi (\varepsilon |\iota|)^t$. -/
theorem integral_leafSpinSum_noisy_cond_true {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1)
    (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ) : ∫ σ_tilde, leafSpinSum σ_tilde
      ∂(((noisyRootLeafBroadcastMeasure ι ε ψ t)[|Prod.fst ⁻¹' {true}]).map Prod.snd) =
      ψ * (ε * (Fintype.card ι : ℝ)) ^ t := by
  classical
  rw [map_snd_cond_fst_noisyRootLeafBroadcastMeasure, noisyLeafBroadcast_sum_eq]
  have hinner (σ_L : LeafCfg ι t) : (∑ σ_tilde : LeafCfg ι t, (noisyLeafChannelPMF ι ψ t σ_L
      σ_tilde).toReal * leafSpinSum σ_tilde) = ψ * leafSpinSum σ_L := by
    simp_rw [leafSpinSum_def, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h1 := integral_pushforward_pmf (noisyLeafChannelPMF ι ψ t σ_L) (fun c ↦ c v)
      (measurable_pi_apply v) isingSpin
    rw [noisyLeafChannelPMF_def, pmf_map_eval_pi, PMF.integral_eq_sum, PMF.integral_eq_sum] at h1
    simp_rw [smul_eq_mul, edgeStep_isingSpin_sum hψ] at h1
    rw [noisyLeafChannelPMF_def, h1, mul_comm]
  have hc := integral_leafSpinSum_cond_true ι hε t; rw [leafBroadcastCondMeasure_def,
    PMF.integral_eq_sum] at hc; simp_rw [hinner, ← mul_assoc, mul_comm _ ψ, mul_assoc,
    ← Finset.mul_sum]; simpa [smul_eq_mul] using congrArg (ψ * ·) hc
/-- Conditional variance of `leafSpinSum` under noisy observation. -/
theorem variance_leafSpinSum_noisy_cond_true {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1)
    (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ) : variance leafSpinSum
      (((noisyRootLeafBroadcastMeasure ι ε ψ t)[|Prod.fst ⁻¹' {true}]).map Prod.snd) =
      (1 - ψ ^ 2) * (Fintype.card ι : ℝ) ^ t +
        ψ ^ 2 * variance leafSpinSum (leafBroadcastCondMeasure ι ε t true) := by
  classical
  have hchan_sq (σ_L : LeafCfg ι t) : ∑ σ_tilde : LeafCfg ι t,
      (noisyLeafChannelPMF ι ψ t σ_L σ_tilde).toReal * (leafSpinSum σ_tilde) ^ 2 =
      (1 - ψ ^ 2) * (Fintype.card ι : ℝ) ^ t + ψ ^ 2 * (leafSpinSum σ_L) ^ 2 := by
    simp_rw [leafSpinSum_sq_expand, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      PMF.sum_toReal_eq_one, one_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [show ∀ v : Fin t → ι, (∑ σ_tilde : LeafCfg ι t, ∑ w ∈ Finset.univ.erase v,
        (noisyLeafChannelPMF ι ψ t σ_L σ_tilde).toReal * (isingSpin (σ_tilde v) * isingSpin
        (σ_tilde w))) = ψ ^ 2 * ∑ w ∈ Finset.univ.erase v, isingSpin (σ_L v) * isingSpin (σ_L w)
        from fun v ↦ by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun w hw ↦ ?_
      simp_rw [noisyLeafChannelPMF_def, PMF.pi_apply, ENNReal.toReal_prod]
      rw [prod_filter_two_eq (Finset.ne_of_mem_erase hw).symm (fun u b ↦ (edgeStepPMF ψ
        (σ_L u) b).toReal) (fun _ b ↦ isingSpin b) (fun _ ↦ PMF.sum_toReal_eq_one _),
        edgeStep_isingSpin_sum hψ, edgeStep_isingSpin_sum hψ]; ring, ← Finset.mul_sum]
    linarith [leafSpinSum_sq_expand ι σ_L]
  have hmean := integral_leafSpinSum_noisy_cond_true ι hε hψ t
  have hvar := variance_eq_sub (MemLp.of_discrete (μ := leafBroadcastCondMeasure ι ε t true)
    (f := leafSpinSum))
  rw [integral_leafSpinSum_cond_true ι hε t, leafBroadcastCondMeasure_def, PMF.integral_eq_sum]
    at hvar; simp_rw [smul_eq_mul, Pi.pow_apply] at hvar
  rw [map_snd_cond_fst_noisyRootLeafBroadcastMeasure] at hmean
  rw [map_snd_cond_fst_noisyRootLeafBroadcastMeasure, variance_eq_sub .of_discrete, hmean,
    noisyLeafBroadcast_sum_eq]
  simp_rw [Pi.pow_apply, hchan_sq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one, one_mul, ← mul_assoc, mul_comm _ (ψ ^ 2), mul_assoc, ← Finset.mul_sum,
    show ∑ σ_L : LeafCfg ι t, (leafBroadcastCondPMF ι ε t true σ_L).toReal * (leafSpinSum σ_L) ^ 2 =
      variance leafSpinSum (leafBroadcastCondMeasure ι ε t true) + ((ε * (Fintype.card ι : ℝ)) ^ t)
        ^ 2 by rw [leafBroadcastCondMeasure_def, hvar]; ring]; ring
end ExplicitMoments
/-- Sanity check (`ι = Fin 2`, $t = 1$, $\varepsilon = 1/2$): all-true BP bias is $4 / 5$. -/
theorem bpBelief_fin_two_one_half_all_true :
    bpBelief (ι := Fin 2) (1 / 2) 1 (fun _ ↦ true) = 4 / 5 := by
  rw [bpBelief_def, bpFromLeaves_succ, bpStep_def]
  simp only [bpFromLeaves_zero, childLeafSlice_apply, isingSpin_true, mul_one,
    Fin.prod_univ_two]; norm_num
/-- Sanity check (`ι = Fin 2`, $t = 1$, $\varepsilon = 1/2$): all-true posterior is $9 / 10$. -/
theorem posteriorRootGivenLeaves_fin_two_one_half_all_true :
    (posteriorRootGivenLeaves (Fin 2) (1 / 2) 1 (fun _ ↦ true)).real {true} = 9 / 10 := by
  rw [posteriorRootGivenLeaves_eq_biasMeasure (Fin 2) (by norm_num) 1 _,
    bpBelief_fin_two_one_half_all_true, biasMeasure_real_singleton_of_mem_Icc (by norm_num) true,
    isingSpin_true]; norm_num
/-- Sanity check (`ι = Fin 2`, $t = 1$, $\varepsilon = 1/2$): leaf spin-sum variance is $3 / 2$. -/
theorem variance_leafSpinSum_fin_two_one_half :
    variance leafSpinSum (leafBroadcastCondMeasure (Fin 2) (1 / 2) 1 true) = 3 / 2 := by
  rw [variance_leafSpinSum_cond_true (Fin 2) (by norm_num) 1 (by norm_num)]; norm_num
end NishimoriAndMoments
end ProbabilityTheory
