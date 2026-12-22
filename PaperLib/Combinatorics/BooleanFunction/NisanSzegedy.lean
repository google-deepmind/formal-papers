module

public import PaperLib.Combinatorics.BooleanFunction.ApproximateDegree
public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Dist
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Hamming-Slice Symmetrization, Divided Differences, and Nisan–Szegedy Degree Bounds

This module formalizes Minsky–Papert Hamming-slice symmetrization on the Boolean hypercube
$\Omega_k = \{0, 1\}^{[k]}$ (`Fin k → Bool`), Lagrange nodal-weight estimates on the quadratic
interpolation nodes $t_0 = 0$, $t_{r+1} = 1 + 16 r^2$, and Nisan and Szegedy's $\sqrt{k}/4$ lower
bound on the $(1/3)$-approximate polynomial degree of the $k$-variable Boolean disjunction
`BooleanFunction.orBool`:

1. **Hamming slices and Minsky–Papert symmetrization**: the weight-$t$ Hamming slice
   `BooleanFunction.hammingSlice` ($H_{k, t}$), its bijection with `Finset.powersetCard` under
   `BooleanFunction.boolSupportOrderIso` and cardinality $\binom{k}{t}$, normalized falling
   Pochhammer basis polynomials `BooleanFunction.sliceBasisPoly` ($B_S$), and the univariate
   symmetrized polynomial `BooleanFunction.symmetrizePoly` ($Q_p$) averaging
   `BooleanFunction.evalBool` over each Hamming slice without increasing polynomial degree.
2. **Nisan–Szegedy interpolation nodes and divided-difference weights**: the strictly increasing
   quadratic node sequence `BooleanFunction.nisanNode` ($t_0 = 0$, $t_{r+1} = 1 + 16 r^2$), the
   Lagrange divided-difference nodal weights `BooleanFunction.nisanWeight` ($w_{d, i}$) on
   $\{0, \dots, d + 1\}$, polynomial divided-difference vanishing for $\deg(Q) \le d$, inverse
   weight product formulas and pairwise ratio bounds, and the strict $\ell_1$ estimate
   $\sum_{i=0}^{d+1} |w_{d, i}| < 3 |w_{d, 0}|$.
3. **Nisan–Szegedy approximate degree lower bounds for disjunction**: the quadratic threshold bound
   `BooleanFunction.approxDegree_orBool_gt_of_sq_le` ($1 + 16 d^2 \le k \implies d <
   \deg_{1/3}(\rho \circ \mathrm{OR}_{[k]})$) and the $\sqrt{k}/4$ lower bound
   `BooleanFunction.approxDegree_one_third_orBool_ge` for all $k \ge 1$.

## Main declarations

- `BooleanFunction.hammingSlice`, `BooleanFunction.map_boolSupportOrderIso_hammingSlice`,
  `BooleanFunction.card_hammingSlice`: weight-$t$ Hamming slices $H_{k, t} \subseteq \Omega_k$ and
  their correspondence with $t$-element subsets of $\mathrm{Fin}\,k$.
- `BooleanFunction.sliceBasisPoly`, `BooleanFunction.symmetrizePoly`,
  `BooleanFunction.degree_symmetrizePoly_le`, `BooleanFunction.sum_hammingSlice_evalBool_eq`,
  `BooleanFunction.abs_eval_symmetrizePoly_sub_le`: normalized falling-factorial slice polynomials
  and Minsky–Papert Hamming-slice symmetrization.
- `BooleanFunction.nisanNode`, `BooleanFunction.nisanWeight`,
  `BooleanFunction.sum_nisanWeight_mul_eval_eq_zero`,
  `BooleanFunction.abs_nisanWeight_zero_le_of_approx`,
  `BooleanFunction.three_mul_inv_abs_nisanWeight_zero_le`,
  `BooleanFunction.abs_nisanWeight_succ_le_div_four_sq`,
  `BooleanFunction.sum_abs_nisanWeight_lt_three_mul`: Nisan–Szegedy quadratic interpolation nodes
  and Lagrange divided-difference weight estimates.
- `BooleanFunction.approxDegree_orBool_gt_of_sq_le`,
  `BooleanFunction.approxDegree_one_third_orBool_ge`,
  `BooleanFunction.two_le_approxDegree_one_third_orBool_seventeen`: Nisan and Szegedy's
  $(1/3)$-approximate degree lower bounds for $\mathrm{OR}_{[k]}$ and concrete witness on
  $\Omega_{17}$.
-/

@[expose] public section

namespace BooleanFunction

/-! ### Hamming Slices and Minsky–Papert Symmetrization -/

section HammingSliceAndSymmetrization

/-- The weight-$t$ Hamming slice $H_{k, t} := \{z \in \Omega_k \mid |S(z)| = t\}$ of Boolean
configurations $z : \mathrm{Fin}\,k \to \mathrm{Bool}$ whose finite support
`BooleanFunction.boolSupport` has cardinality $t$. -/
def hammingSlice (k t : ℕ) : Finset (Fin k → Bool) :=
  Finset.univ.filter (fun z : Fin k → Bool ↦ (boolSupport z).card = t)

/-- Definitional unfolding of `BooleanFunction.hammingSlice`. -/
lemma hammingSlice_def (k t : ℕ) :
    hammingSlice k t = Finset.univ.filter (fun z : Fin k → Bool ↦ (boolSupport z).card = t) := rfl

/-- A configuration $z : \mathrm{Fin}\,k \to \mathrm{Bool}$ belongs to
`BooleanFunction.hammingSlice` at weight $t$ if and only if `|boolSupport z| = t`. -/
@[simp, grind =]
lemma mem_hammingSlice {k t : ℕ} {z : Fin k → Bool} :
    z ∈ hammingSlice k t ↔ (boolSupport z).card = t := by
  simp [hammingSlice]

/-- Under `BooleanFunction.boolSupportOrderIso`, the weight-$t$ Hamming slice
`BooleanFunction.hammingSlice` maps onto the $t$-element subsets of $\mathrm{Fin}\,k$. -/
lemma map_boolSupportOrderIso_hammingSlice (k t : ℕ) :
    (hammingSlice k t).map (boolSupportOrderIso (Fin k)).toEquiv.toEmbedding =
      (Finset.univ : Finset (Fin k)).powersetCard t := by
  ext A
  simp only [Finset.mem_map_equiv, mem_hammingSlice, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, OrderIso.coe_symm_toEquiv]
  rw [← boolSupportOrderIso_apply, OrderIso.apply_symm_apply]

/-- The weight-$t$ Hamming slice `BooleanFunction.hammingSlice` on $\Omega_k$ has cardinality
$\binom{k}{t}$. -/
@[simp, grind =]
lemma card_hammingSlice (k t : ℕ) : (hammingSlice k t).card = k.choose t := by
  rw [← Finset.card_map (boolSupportOrderIso (Fin k)).toEquiv.toEmbedding,
    map_boolSupportOrderIso_hammingSlice, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Every configuration in the weight-$0$ Hamming slice `BooleanFunction.hammingSlice` evaluates
`BooleanFunction.orBool` to `false`. -/
lemma orBool_eq_false_of_mem_hammingSlice_zero {k : ℕ} {z : Fin k → Bool}
    (hz : z ∈ hammingSlice k 0) : orBool z = false := by
  have hempty : boolSupport z = ∅ := Finset.card_eq_zero.mp (mem_hammingSlice.mp hz)
  rw [orBool_eq_false_iff]
  intro i
  by_contra hne
  have hi : i ∈ boolSupport z := mem_boolSupport_iff.mpr (Bool.eq_true_of_not_eq_false hne)
  rw [hempty] at hi
  exact Finset.notMem_empty i hi

/-- Every configuration in a Hamming slice `BooleanFunction.hammingSlice` of weight $t \ge 1$
evaluates `BooleanFunction.orBool` to `true`. -/
lemma orBool_eq_true_of_mem_hammingSlice {k t : ℕ} (ht : 1 ≤ t) {z : Fin k → Bool}
    (hz : z ∈ hammingSlice k t) : orBool z = true := by
  rw [orBool_eq_true_iff_boolSupport_nonempty, ← Finset.card_pos, mem_hammingSlice.mp hz]
  exact ht

/-- For $S \subseteq \mathrm{Fin}\,k$ and $z : \mathrm{Fin}\,k \to \mathrm{Bool}$, the squarefree
monomial product $\prod_{i \in S} \rho(z_i)$ equals $1$ if $S \subseteq S(z)$ and $0$ otherwise. -/
lemma prod_toReal_eq_ite_subset {k : ℕ} (S : Finset (Fin k)) (z : Fin k → Bool) :
    (∏ i ∈ S, (z i).toReal) = if S ⊆ boolSupport z then 1 else 0 := by
  split_ifs with hsub
  · refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [mem_boolSupport_iff.mp (hsub hi), Bool.toReal_true]
  · rw [Finset.not_subset] at hsub
    obtain ⟨i, hiS, hit⟩ := hsub
    refine Finset.prod_eq_zero hiS ?_
    rw [Bool.eq_false_iff.mpr (mt mem_boolSupport_iff.mpr hit), Bool.toReal_false]

/-- The number of $t$-element subsets of $\mathrm{Fin}\,k$ containing $S$ equals
$\binom{k - |S|}{t - |S|}$ when $|S| \le t$ and $0$ when $t < |S|$. -/
lemma card_powersetCard_univ_filter_subset {k : ℕ} (S : Finset (Fin k)) (t : ℕ) :
    (((Finset.univ : Finset (Fin k)).powersetCard t).filter (fun A ↦ S ⊆ A)).card =
      if S.card ≤ t then (k - S.card).choose (t - S.card) else 0 := by
  split_ifs with hSt
  · have hbij :
        (((Finset.univ : Finset (Fin k)).powersetCard t).filter (fun A ↦ S ⊆ A)).card =
          ((Finset.univ \ S).powersetCard (t - S.card)).card := by
      refine Finset.card_bij' (fun A _ ↦ A \ S) (fun B _ ↦ S ∪ B) ?_ ?_ ?_ ?_
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          at hA ⊢
        exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ A) subset_rfl,
          by rw [Finset.card_sdiff_of_subset hA.2, hA.1]⟩
      · intro B hB
        simp only [Finset.mem_powersetCard, Finset.subset_sdiff] at hB
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨by rw [Finset.card_union_of_disjoint hB.1.2.symm, hB.2, Nat.add_sub_of_le hSt],
          Finset.subset_union_left⟩
      · exact fun A hA ↦ Finset.union_sdiff_of_subset (Finset.mem_filter.mp hA).2
      · exact fun B hB ↦ Finset.union_sdiff_cancel_left
          (Finset.subset_sdiff.mp (Finset.mem_powersetCard.mp hB).1).2.symm
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin]
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun A hA hsub ↦ ?_)
    exact hSt ((Finset.card_le_card hsub).trans_eq (Finset.mem_powersetCard.mp hA).2)

/-- Summing $\prod_{i \in S} \rho(z_i)$ over `BooleanFunction.hammingSlice` at weight $t$ yields
$\binom{k - |S|}{t - |S|}$ when $|S| \le t$ and $0$ when $t < |S|$. -/
lemma sum_hammingSlice_prod_toReal {k : ℕ} (S : Finset (Fin k)) (t : ℕ) :
    (∑ z ∈ hammingSlice k t, ∏ i ∈ S, (z i).toReal) =
      if S.card ≤ t then ((k - S.card).choose (t - S.card) : ℝ) else 0 := by
  simp_rw [prod_toReal_eq_ite_subset]
  have hmap :
      (∑ z ∈ hammingSlice k t, if S ⊆ boolSupport z then (1 : ℝ) else 0) =
        ∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard t,
          if S ⊆ A then (1 : ℝ) else 0 := by
    rw [← map_boolSupportOrderIso_hammingSlice, Finset.sum_map]
    rfl
  rw [hmap, Finset.sum_boole, card_powersetCard_univ_filter_subset]
  split_ifs <;> simp

/-- Falling-factorial absorption identity $\binom{n}{t} t^{\underline{s}} =
n^{\underline{s}} \binom{n - s}{t - s}$ when $s \le t$, vanishing on both sides when $t < s$ (and
also when $n < s \le t$, where both $n^{\underline{s}}$ and $\binom{n}{t}$ vanish). -/
lemma choose_mul_descFactorial_eq (n t s : ℕ) :
    n.choose t * t.descFactorial s =
      n.descFactorial s * (if s ≤ t then (n - s).choose (t - s) else 0) := by
  split_ifs with hst
  · calc
      n.choose t * t.descFactorial s = n.choose t * (s.factorial * t.choose s) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = s.factorial * (n.choose t * t.choose s) := by ring
      _ = s.factorial * (n.choose s * (n - s).choose (t - s)) := by rw [Nat.choose_mul hst]
      _ = (s.factorial * n.choose s) * (n - s).choose (t - s) := by ring
      _ = n.descFactorial s * (n - s).choose (t - s) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hst), mul_zero, mul_zero]

/-- The normalized univariate falling-factorial polynomial
$B_S(X) := (k^{\underline{|S|}})^{-1} X^{\underline{|S|}} \in \mathbb{R}[X]$ associated to a subset
$S \subseteq \mathrm{Fin}\,k$ (with $k^{\underline{|S|}} > 0$ since $|S| \le k$). -/
noncomputable def sliceBasisPoly {k : ℕ} (S : Finset (Fin k)) : Polynomial ℝ :=
  (k.descFactorial S.card : ℝ)⁻¹ • descPochhammer ℝ S.card

/-- Definitional unfolding of `BooleanFunction.sliceBasisPoly` via `descPochhammer`. -/
lemma sliceBasisPoly_def {k : ℕ} (S : Finset (Fin k)) :
    sliceBasisPoly S = (k.descFactorial S.card : ℝ)⁻¹ • descPochhammer ℝ S.card := rfl

/-- At the empty subset $\emptyset \subseteq \mathrm{Fin}\,k$, `BooleanFunction.sliceBasisPoly`
equals $1$. -/
@[simp, grind =]
lemma sliceBasisPoly_empty {k : ℕ} : sliceBasisPoly (∅ : Finset (Fin k)) = 1 := by
  simp [sliceBasisPoly_def]

/-- The degree of `BooleanFunction.sliceBasisPoly` at $S \subseteq \mathrm{Fin}\,k$ is at most
$|S|$. -/
lemma degree_sliceBasisPoly_le {k : ℕ} (S : Finset (Fin k)) :
    (sliceBasisPoly S).degree ≤ S.card := by
  rw [sliceBasisPoly_def]
  exact (Polynomial.degree_smul_le _ _).trans
    (Polynomial.degree_le_natDegree.trans_eq (by rw [descPochhammer_natDegree]))

/-- Summing $\prod_{i \in S} \rho(z_i)$ over `BooleanFunction.hammingSlice` at weight $t$ equals
$\binom{k}{t} B_S(t)$. -/
lemma sum_hammingSlice_prod_eq_sliceBasis {k : ℕ} (S : Finset (Fin k)) (t : ℕ) :
    (∑ z ∈ hammingSlice k t, ∏ i ∈ S, (z i).toReal) =
      (k.choose t : ℝ) * (sliceBasisPoly S).eval (t : ℝ) := by
  have hSk : S.card ≤ k := S.card_le_univ.trans_eq (Fintype.card_fin k)
  have hdesc_pos : (0 : ℝ) < (k.descFactorial S.card : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hSk
  have hid :
      (k.choose t : ℝ) * (descPochhammer ℝ S.card).eval (t : ℝ) =
        (k.descFactorial S.card : ℝ) * ∑ z ∈ hammingSlice k t, ∏ i ∈ S, (z i).toReal := by
    rw [descPochhammer_eval_eq_descFactorial, sum_hammingSlice_prod_toReal]
    exact_mod_cast choose_mul_descFactorial_eq k t S.card
  rw [sliceBasisPoly_def, Polynomial.eval_smul, smul_eq_mul, ← mul_assoc,
    mul_comm (k.choose t : ℝ), mul_assoc, hid, inv_mul_cancel_left₀ hdesc_pos.ne']

/-- **Minsky–Papert Symmetrization**: the univariate polynomial
$Q_p(X) := \sum_{m \in \mathrm{supp}(p)} p_m B_{\mathrm{supp}(m)}(X) \in \mathbb{R}[X]$ whose value
at each integer weight $0 \le t \le k$ equals the average of `BooleanFunction.evalBool` of $p$ over
`BooleanFunction.hammingSlice` at weight $t$. -/
noncomputable def symmetrizePoly {k : ℕ} (p : MvPolynomial (Fin k) ℝ) : Polynomial ℝ :=
  ∑ m ∈ p.support, p.coeff m • sliceBasisPoly m.support

/-- Definitional unfolding of `BooleanFunction.symmetrizePoly`. -/
lemma symmetrizePoly_def {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    symmetrizePoly p = ∑ m ∈ p.support, p.coeff m • sliceBasisPoly m.support := rfl

/-- Minsky–Papert symmetrization sends the zero multivariate polynomial to $0$. -/
@[simp, grind =]
lemma symmetrizePoly_zero {k : ℕ} : symmetrizePoly (0 : MvPolynomial (Fin k) ℝ) = 0 := by
  simp [symmetrizePoly_def]

/-- The degree of the Minsky–Papert symmetrized polynomial `BooleanFunction.symmetrizePoly` of $p$
is at most `MvPolynomial.totalDegree` of $p$. -/
lemma degree_symmetrizePoly_le {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    (symmetrizePoly p).degree ≤ p.totalDegree := by
  rw [symmetrizePoly_def]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  exact (Polynomial.degree_smul_le _ _).trans ((degree_sliceBasisPoly_le m.support).trans
    (WithBot.coe_le_coe.mpr (card_support_le_totalDegree hm)))

/-- For every $t \in \mathbb{N}$, summing `BooleanFunction.evalBool` of $p$ over
`BooleanFunction.hammingSlice` at weight $t$ yields $\binom{k}{t}$ times `Polynomial.eval` of
`BooleanFunction.symmetrizePoly` at $t$. -/
lemma sum_hammingSlice_evalBool_eq {k : ℕ} (p : MvPolynomial (Fin k) ℝ) (t : ℕ) :
    (∑ z ∈ hammingSlice k t, evalBool p z) =
      (k.choose t : ℝ) * (symmetrizePoly p).eval (t : ℝ) := by
  simp_rw [evalBool_eq_sum_support_prod_toReal]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_hammingSlice_prod_eq_sliceBasis]
  rw [symmetrizePoly_def, Polynomial.eval_finsetSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Polynomial.eval_smul, smul_eq_mul]; ring

/-- If `BooleanFunction.evalBool` of $p$ approximates a constant $c \in \mathbb{R}$ within error
$\alpha$ across `BooleanFunction.hammingSlice` at weight $t \le k$, then evaluating
`BooleanFunction.symmetrizePoly` of $p$ at $t$ also approximates $c$ within $\alpha$. -/
lemma abs_eval_symmetrizePoly_sub_le {k : ℕ} (p : MvPolynomial (Fin k) ℝ) {t : ℕ} (ht : t ≤ k)
    {c α : ℝ} (h : ∀ z ∈ hammingSlice k t, |evalBool p z - c| ≤ α) :
    |(symmetrizePoly p).eval (t : ℝ) - c| ≤ α := by
  have hchoose_pos : (0 : ℝ) < (k.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have hsum_eq :
      (k.choose t : ℝ) * ((symmetrizePoly p).eval (t : ℝ) - c) =
        ∑ z ∈ hammingSlice k t, (evalBool p z - c) := by
    rw [Finset.sum_sub_distrib, sum_hammingSlice_evalBool_eq, Finset.sum_const,
      card_hammingSlice, nsmul_eq_mul, mul_sub]
  have habs_le :
      (k.choose t : ℝ) * |(symmetrizePoly p).eval (t : ℝ) - c| ≤
        (k.choose t : ℝ) * α := by
    calc
      (k.choose t : ℝ) * |(symmetrizePoly p).eval (t : ℝ) - c| =
          |(k.choose t : ℝ) * ((symmetrizePoly p).eval (t : ℝ) - c)| := by
        rw [abs_mul, abs_of_pos hchoose_pos]
      _ = |∑ z ∈ hammingSlice k t, (evalBool p z - c)| := by rw [hsum_eq]
      _ ≤ ∑ z ∈ hammingSlice k t, |evalBool p z - c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z ∈ hammingSlice k t, α := Finset.sum_le_sum h
      _ = (k.choose t : ℝ) * α := by rw [Finset.sum_const, card_hammingSlice, nsmul_eq_mul]
  exact le_of_mul_le_mul_left habs_le hchoose_pos

end HammingSliceAndSymmetrization

/-! ### Nisan–Szegedy Interpolation Nodes and Divided-Difference Weights -/

section NisanSzegedyDividedDifferences

/-- The Nisan–Szegedy quadratic interpolation nodes $t_0 := 0$ and $t_{r+1} := 1 + 16 r^2$ for
$r \in \mathbb{N}$. -/
def nisanNode : ℕ → ℕ
  | 0 => 0
  | r + 1 => 1 + 16 * r ^ 2

/-- Pattern-matching formula for `BooleanFunction.nisanNode`. -/
lemma nisanNode_def (i : ℕ) :
    nisanNode i = match i with | 0 => 0 | r + 1 => 1 + 16 * r ^ 2 := by
  cases i <;> rfl

/-- The initial Nisan–Szegedy interpolation node is $t_0 = 0$. -/
@[simp, grind =]
lemma nisanNode_zero : nisanNode 0 = 0 := rfl

/-- The $(r + 1)$-st Nisan–Szegedy interpolation node is $t_{r+1} = 1 + 16 r^2$. -/
@[simp, grind =]
lemma nisanNode_succ (r : ℕ) : nisanNode (r + 1) = 1 + 16 * r ^ 2 := rfl

/-- Every positive-index Nisan–Szegedy node $t_{r+1}$ satisfies $1 \le t_{r+1}$. -/
lemma one_le_nisanNode_succ (r : ℕ) : 1 ≤ nisanNode (r + 1) := by simp [nisanNode]

/-- The node sequence `BooleanFunction.nisanNode` is strictly increasing on $\mathbb{N}$. -/
lemma strictMono_nisanNode : StrictMono nisanNode := by
  intro i j hij
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ r => simp only [nisanNode_zero, nisanNode_succ]; omega
  | succ r₁ =>
    cases j with
    | zero => omega
    | succ r₂ =>
      simp only [nisanNode_succ]
      have hsq : r₁ ^ 2 < r₂ ^ 2 := Nat.pow_lt_pow_left (Nat.succ_lt_succ_iff.mp hij) (by decide)
      omega

/-- The real-valued node sequence $i \mapsto (t_i : \mathbb{R})$ is strictly increasing on
$\mathbb{N}$. -/
lemma strictMono_nisanNode_real : StrictMono (fun i : ℕ ↦ (nisanNode i : ℝ)) :=
  fun _ _ hij ↦ Nat.cast_lt.mpr (strictMono_nisanNode hij)

/-- The real-valued node map $i \mapsto (t_i : \mathbb{R})$ is injective on every finite subset of
$\mathbb{N}$. -/
lemma injOn_nisanNode_real (s : Finset ℕ) : Set.InjOn (fun i : ℕ ↦ (nisanNode i : ℝ)) s :=
  strictMono_nisanNode_real.injective.injOn

/-- Every Nisan–Szegedy node $t_i$ with $i < d + 2$ satisfies $t_i \le 1 + 16 d^2$. -/
lemma nisanNode_le_of_lt {i d : ℕ} (hi : i < d + 2) : nisanNode i ≤ 1 + 16 * d ^ 2 :=
  (strictMono_nisanNode.monotone (Nat.lt_succ_iff.mp hi)).trans_eq (nisanNode_succ d)

/-- The Lagrange divided-difference nodal weight
$w_{d, i} := \prod_{j \in \{0, \dots, d+1\} \setminus \{i\}} (t_i - t_j)^{-1}$ associated to the
$d + 2$ Nisan–Szegedy nodes $t_0, \dots, t_{d+1}$. -/
noncomputable def nisanWeight (d i : ℕ) : ℝ :=
  Lagrange.nodalWeight (Finset.range (d + 2)) (fun j : ℕ ↦ (nisanNode j : ℝ)) i

/-- Definitional unfolding of `BooleanFunction.nisanWeight` via `Lagrange.nodalWeight`. -/
lemma nisanWeight_def (d i : ℕ) :
    nisanWeight d i =
      Lagrange.nodalWeight (Finset.range (d + 2)) (fun j : ℕ ↦ (nisanNode j : ℝ)) i := rfl

/-- Every Nisan–Szegedy divided-difference weight $w_{d, i}$ for $i \in \{0, \dots, d + 1\}$ is
nonzero. -/
lemma nisanWeight_ne_zero (d : ℕ) {i : ℕ} (hi : i ∈ Finset.range (d + 2)) :
    nisanWeight d i ≠ 0 :=
  Lagrange.nodalWeight_ne_zero (injOn_nisanNode_real (Finset.range (d + 2))) hi

/-- Every Nisan–Szegedy divided-difference weight $w_{d, i}$ for $i \in \{0, \dots, d + 1\}$ has
strictly positive absolute value. -/
lemma abs_nisanWeight_pos (d : ℕ) {i : ℕ} (hi : i ∈ Finset.range (d + 2)) :
    0 < |nisanWeight d i| :=
  abs_pos.mpr (nisanWeight_ne_zero d hi)

/-- For any univariate polynomial $Q \in \mathbb{R}[X]$ of degree at most $d$, the divided
difference $\sum_{i=0}^{d+1} w_{d, i} Q(t_i)$ over the $d + 2$ Nisan–Szegedy nodes vanishes. -/
lemma sum_nisanWeight_mul_eval_eq_zero (d : ℕ) {Q : Polynomial ℝ} (hQ : Q.degree ≤ d) :
    (∑ i ∈ Finset.range (d + 2), nisanWeight d i * Q.eval (nisanNode i : ℝ)) = 0 := by
  let s : Finset ℕ := Finset.range (d + 2)
  have hcard : s.card = d + 2 := Finset.card_range (d + 2)
  have hdeg_lt_s : Q.degree < s.card := by
    rw [hcard]
    exact hQ.trans_lt (by exact_mod_cast Nat.lt_add_of_pos_right (by decide : 0 < 2))
  have hdeg_lt_sub : Q.degree < ↑(s.card - 1) := by
    rw [hcard]
    exact hQ.trans_lt (by exact_mod_cast Nat.lt_succ_self d)
  have hcoeff0 : Q.coeff (s.card - 1) = 0 := Polynomial.coeff_eq_zero_of_degree_lt hdeg_lt_sub
  have hlag := Lagrange.coeff_eq_sum (injOn_nisanNode_real s) hdeg_lt_s
  rw [hcoeff0] at hlag
  rw [hlag]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nisanWeight_def, Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal,
    div_eq_inv_mul]

/-- The sum of the Nisan–Szegedy divided-difference weights $\sum_{i=0}^{d+1} w_{d, i}$ vanishes. -/
lemma sum_nisanWeight_eq_zero (d : ℕ) :
    (∑ i ∈ Finset.range (d + 2), nisanWeight d i) = 0 := by
  have h1 := sum_nisanWeight_mul_eval_eq_zero d (Q := 1)
    (by rw [Polynomial.degree_one]; exact WithBot.coe_le_coe.mpr (Nat.zero_le d))
  simpa using h1

/-- If $Q \in \mathbb{R}[X]$ has $\deg(Q) \le d$, $|Q(0)| \le \alpha$, and
$|Q(t_{r+1}) - 1| \le \alpha$ for all $0 \le r \le d$, then
$|w_{d, 0}| \le \alpha \sum_{i=0}^{d+1} |w_{d, i}|$. -/
lemma abs_nisanWeight_zero_le_of_approx (d : ℕ) {Q : Polynomial ℝ} (hQ : Q.degree ≤ d) {α : ℝ}
    (h0 : |Q.eval 0| ≤ α)
    (hpos : ∀ r ∈ Finset.range (d + 1), |Q.eval (nisanNode (r + 1) : ℝ) - 1| ≤ α) :
    |nisanWeight d 0| ≤ α * ∑ i ∈ Finset.range (d + 2), |nisanWeight d i| := by
  have hsum_w :
      (∑ r ∈ Finset.range (d + 1), nisanWeight d (r + 1)) + nisanWeight d 0 = 0 := by
    rw [← Finset.sum_range_succ', sum_nisanWeight_eq_zero]
  have hsum_Qw :
      (∑ r ∈ Finset.range (d + 1), nisanWeight d (r + 1) * Q.eval (nisanNode (r + 1) : ℝ)) +
        nisanWeight d 0 * Q.eval 0 = 0 := by
    have h := sum_nisanWeight_mul_eval_eq_zero d hQ
    rw [Finset.sum_range_succ'] at h
    simpa [nisanNode_zero] using h
  have hw0_eq :
      nisanWeight d 0 =
        (∑ r ∈ Finset.range (d + 1),
          nisanWeight d (r + 1) * (Q.eval (nisanNode (r + 1) : ℝ) - 1)) +
          nisanWeight d 0 * Q.eval 0 := by
    have hsub :
        (∑ r ∈ Finset.range (d + 1),
            nisanWeight d (r + 1) * (Q.eval (nisanNode (r + 1) : ℝ) - 1)) =
          (∑ r ∈ Finset.range (d + 1), nisanWeight d (r + 1) * Q.eval (nisanNode (r + 1) : ℝ)) -
            ∑ r ∈ Finset.range (d + 1), nisanWeight d (r + 1) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsub]
    linarith
  calc
    |nisanWeight d 0| =
        |(∑ r ∈ Finset.range (d + 1),
          nisanWeight d (r + 1) * (Q.eval (nisanNode (r + 1) : ℝ) - 1)) +
          nisanWeight d 0 * Q.eval 0| := by rw [← hw0_eq]
    _ ≤ |∑ r ∈ Finset.range (d + 1),
          nisanWeight d (r + 1) * (Q.eval (nisanNode (r + 1) : ℝ) - 1)| +
          |nisanWeight d 0 * Q.eval 0| := abs_add_le _ _
    _ ≤ (∑ r ∈ Finset.range (d + 1),
          |nisanWeight d (r + 1) * (Q.eval (nisanNode (r + 1) : ℝ) - 1)|) +
          |nisanWeight d 0| * |Q.eval 0| := by
      rw [← abs_mul]
      exact add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
    _ ≤ (∑ r ∈ Finset.range (d + 1), |nisanWeight d (r + 1)| * α) +
          |nisanWeight d 0| * α := by
      refine add_le_add (Finset.sum_le_sum fun r hr ↦ ?_)
        (mul_le_mul_of_nonneg_left h0 (abs_nonneg _))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hpos r hr) (abs_nonneg _)
    _ = α * ∑ i ∈ Finset.range (d + 2), |nisanWeight d i| := by
      rw [Finset.sum_range_succ' (fun i ↦ |nisanWeight d i|), ← Finset.sum_mul, ← add_mul,
        mul_comm]

private lemma prod_range_erase_zero {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∏ j ∈ (Finset.range (n + 1)).erase 0, f j) = ∏ r ∈ Finset.range n, f (r + 1) := by
  let g : ℕ → M := fun j ↦ if j = 0 then 1 else f j
  have h1 : (∏ j ∈ (Finset.range (n + 1)).erase 0, f j) =
      ∏ j ∈ (Finset.range (n + 1)).erase 0, g j :=
    Finset.prod_congr rfl fun j hj ↦ by simp [g, (Finset.mem_erase.mp hj).1]
  have h2 : (∏ j ∈ (Finset.range (n + 1)).erase 0, g j) = ∏ j ∈ Finset.range (n + 1), g j := by
    rw [← Finset.mul_prod_erase (Finset.range (n + 1)) g
      (Finset.mem_range.mpr (Nat.zero_lt_succ n))]
    simp [g]
  rw [h1, h2, Finset.prod_range_succ']
  simp [g]

private lemma prod_range_erase_succ {M : Type*} [CommMonoid M] (n r : ℕ) (hr : r < n)
    (f : ℕ → M) :
    (∏ j ∈ (Finset.range (n + 1)).erase (r + 1), f j) =
      f 0 * ∏ u ∈ (Finset.range n).erase r, f (u + 1) := by
  let g : ℕ → M := fun j ↦ if j = r + 1 then 1 else f j
  have h1 : (∏ j ∈ (Finset.range (n + 1)).erase (r + 1), f j) =
      ∏ j ∈ (Finset.range (n + 1)).erase (r + 1), g j :=
    Finset.prod_congr rfl fun j hj ↦ by simp [g, (Finset.mem_erase.mp hj).1]
  have h2 : (∏ j ∈ (Finset.range (n + 1)).erase (r + 1), g j) =
      ∏ j ∈ Finset.range (n + 1), g j := by
    rw [← Finset.mul_prod_erase (Finset.range (n + 1)) g
      (Finset.mem_range.mpr (Nat.succ_lt_succ hr))]
    simp [g]
  have h3 : (∏ u ∈ Finset.range n, g (u + 1)) =
      ∏ u ∈ (Finset.range n).erase r, f (u + 1) := by
    rw [← Finset.mul_prod_erase (Finset.range n) (fun u ↦ g (u + 1)) (Finset.mem_range.mpr hr)]
    simp only [g, ↓reduceIte, one_mul]
    exact Finset.prod_congr rfl fun u hu ↦ by simp [(Finset.mem_erase.mp hu).1]
  rw [h1, h2, Finset.prod_range_succ', mul_comm, h3]
  simp [g]

/-- Reciprocal absolute value $|w_{d, i}|^{-1}$ expressed as the product of node distances
$\prod_{j \in \{0, \dots, d+1\} \setminus \{i\}} |t_i - t_j|$. -/
lemma inv_abs_nisanWeight (d i : ℕ) :
    |nisanWeight d i|⁻¹ =
      ∏ j ∈ (Finset.range (d + 2)).erase i, |(nisanNode i : ℝ) - (nisanNode j : ℝ)| := by
  rw [nisanWeight_def, Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal,
    ← abs_inv, inv_inv, Finset.abs_prod]

/-- Explicit product formula $|w_{d, 0}|^{-1} = \prod_{u=0}^{d-1} (16(u + 1)^2 + 1)$. -/
lemma inv_abs_nisanWeight_zero (d : ℕ) :
    |nisanWeight d 0|⁻¹ = ∏ u ∈ Finset.range d, (16 * ((u + 1 : ℕ) : ℝ) ^ 2 + 1) := by
  rw [inv_abs_nisanWeight, prod_range_erase_zero (d + 1), Finset.prod_range_succ']
  simp only [nisanNode_zero, Nat.cast_zero, nisanNode_succ, zero_sub, abs_neg]
  have h0 : |((1 + 16 * 0 ^ 2 : ℕ) : ℝ)| = 1 := by norm_num
  rw [h0, mul_one]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  have hEq : ((1 + 16 * (u + 1) ^ 2 : ℕ) : ℝ) = 16 * ((u + 1 : ℕ) : ℝ) ^ 2 + 1 := by
    push_cast; ring
  rw [hEq, abs_of_nonneg (by positivity)]

/-- Explicit product formula $|w_{d, 1}|^{-1} = \prod_{u=0}^{d-1} 16(u + 1)^2$. -/
lemma inv_abs_nisanWeight_one (d : ℕ) :
    |nisanWeight d 1|⁻¹ = ∏ u ∈ Finset.range d, (16 * ((u + 1 : ℕ) : ℝ) ^ 2) := by
  rw [inv_abs_nisanWeight, prod_range_erase_succ (d + 1) 0 (Nat.zero_lt_succ d),
    prod_range_erase_zero d]
  have h0 : |(nisanNode 1 : ℝ) - (nisanNode 0 : ℝ)| = 1 := by simp [nisanNode]
  rw [h0, one_mul]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  simp only [nisanNode_succ]
  have hsub :
      ((1 + 16 * 0 ^ 2 : ℕ) : ℝ) - ((1 + 16 * (u + 1) ^ 2 : ℕ) : ℝ) =
        -(16 * ((u + 1 : ℕ) : ℝ) ^ 2) := by
    push_cast; ring
  rw [hsub, abs_neg, abs_of_nonneg (by positivity)]

private lemma three_mul_prod_add_one_le_four_mul_prod (d : ℕ) :
    3 * (d + 1 : ℝ) * (∏ u ∈ Finset.range d, (16 * ((u + 1 : ℕ) : ℝ) ^ 2 + 1)) ≤
      (4 * (d : ℝ) + 3) * ∏ u ∈ Finset.range d, (16 * ((u + 1 : ℕ) : ℝ) ^ 2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    let P₀ : ℝ := ∏ u ∈ Finset.range d, (16 * ((u + 1 : ℕ) : ℝ) ^ 2 + 1)
    let P₁ : ℝ := ∏ u ∈ Finset.range d, (16 * ((u + 1 : ℕ) : ℝ) ^ 2)
    have hP₁_nonneg : 0 ≤ P₁ := Finset.prod_nonneg fun u _ ↦ by positivity
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left ih
      (by positivity : (0 : ℝ) ≤ ((d : ℝ) + 2) * (16 * ((d + 1 : ℕ) : ℝ) ^ 2 + 1))
    have hpoly :
        ((d : ℝ) + 2) * (16 * ((d + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 * (d : ℝ) + 3) ≤
          ((d : ℝ) + 1) * (4 * ((d + 1 : ℕ) : ℝ) + 3) * (16 * ((d + 1 : ℕ) : ℝ) ^ 2) := by
      have hdiff :
          ((d : ℝ) + 1) * (4 * ((d + 1 : ℕ) : ℝ) + 3) * (16 * ((d + 1 : ℕ) : ℝ) ^ 2) -
            ((d : ℝ) + 2) * (16 * ((d + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 * (d : ℝ) + 3) =
            12 * (d : ℝ) ^ 2 + 21 * (d : ℝ) + 10 := by
        push_cast; ring
      have hpos : (0 : ℝ) ≤ 12 * (d : ℝ) ^ 2 + 21 * (d : ℝ) + 10 := by positivity
      linarith
    have hstep :
        ((d : ℝ) + 1) *
          (3 * ((d + 1 : ℕ) + 1 : ℝ) * (P₀ * (16 * ((d + 1 : ℕ) : ℝ) ^ 2 + 1))) ≤
        ((d : ℝ) + 1) *
          ((4 * ((d + 1 : ℕ) : ℝ) + 3) * (P₁ * (16 * ((d + 1 : ℕ) : ℝ) ^ 2))) := by
      calc
        ((d : ℝ) + 1) *
            (3 * ((d + 1 : ℕ) + 1 : ℝ) * (P₀ * (16 * ((d + 1 : ℕ) : ℝ) ^ 2 + 1))) =
            ((d : ℝ) + 2) * (16 * ((d + 1 : ℕ) : ℝ) ^ 2 + 1) * (3 * ((d : ℝ) + 1) * P₀) := by
          push_cast; ring
        _ ≤ ((d : ℝ) + 2) * (16 * ((d + 1 : ℕ) : ℝ) ^ 2 + 1) * ((4 * (d : ℝ) + 3) * P₁) := hmul
        _ = ((d : ℝ) + 2) * (16 * ((d + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 * (d : ℝ) + 3) * P₁ := by
          ring
        _ ≤ ((d : ℝ) + 1) * (4 * ((d + 1 : ℕ) : ℝ) + 3) * (16 * ((d + 1 : ℕ) : ℝ) ^ 2) * P₁ :=
          mul_le_mul_of_nonneg_right hpoly hP₁_nonneg
        _ = ((d : ℝ) + 1) *
            ((4 * ((d + 1 : ℕ) : ℝ) + 3) * (P₁ * (16 * ((d + 1 : ℕ) : ℝ) ^ 2))) := by ring
    exact le_of_mul_le_mul_left hstep hd1_pos

/-- Inverse nodal-weight ratio bound at the first two Nisan–Szegedy nodes:
$3 |w_{d, 0}|^{-1} \le 4 |w_{d, 1}|^{-1}$. -/
lemma three_mul_inv_abs_nisanWeight_zero_le (d : ℕ) :
    3 * |nisanWeight d 0|⁻¹ ≤ 4 * |nisanWeight d 1|⁻¹ := by
  have hw1_pos : 0 < |nisanWeight d 1| :=
    abs_nisanWeight_pos d (Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.zero_lt_succ d)))
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hmain := three_mul_prod_add_one_le_four_mul_prod d
  rw [← inv_abs_nisanWeight_zero, ← inv_abs_nisanWeight_one] at hmain
  have h4 : (4 * (d : ℝ) + 3) * |nisanWeight d 1|⁻¹ ≤
      4 * (d + 1 : ℝ) * |nisanWeight d 1|⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hw1_pos.le)
  have hcomb : (d + 1 : ℝ) * (3 * |nisanWeight d 0|⁻¹) ≤
      (d + 1 : ℝ) * (4 * |nisanWeight d 1|⁻¹) := by linarith
  exact le_of_mul_le_mul_left hcomb hd1_pos

/-- Upper bound on the first positive-node weight: $|w_{d, 1}| \le \frac{4}{3} |w_{d, 0}|$. -/
lemma abs_nisanWeight_one_le (d : ℕ) :
    |nisanWeight d 1| ≤ (4 / 3 : ℝ) * |nisanWeight d 0| := by
  have hw0_pos : 0 < |nisanWeight d 0| :=
    abs_nisanWeight_pos d (Finset.mem_range.mpr (Nat.zero_lt_succ (d + 1)))
  have hw1_pos : 0 < |nisanWeight d 1| :=
    abs_nisanWeight_pos d (Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.zero_lt_succ d)))
  have hmul := mul_le_mul_of_nonneg_right (three_mul_inv_abs_nisanWeight_zero_le d)
    (mul_nonneg hw0_pos.le hw1_pos.le)
  have hL : 3 * |nisanWeight d 0|⁻¹ * (|nisanWeight d 0| * |nisanWeight d 1|) =
      3 * |nisanWeight d 1| := by
    calc
      3 * |nisanWeight d 0|⁻¹ * (|nisanWeight d 0| * |nisanWeight d 1|) =
          3 * (|nisanWeight d 0|⁻¹ * |nisanWeight d 0|) * |nisanWeight d 1| := by ring
      _ = 3 * |nisanWeight d 1| := by rw [inv_mul_cancel₀ hw0_pos.ne', mul_one]
  have hR : 4 * |nisanWeight d 1|⁻¹ * (|nisanWeight d 0| * |nisanWeight d 1|) =
      4 * |nisanWeight d 0| := by
    calc
      4 * |nisanWeight d 1|⁻¹ * (|nisanWeight d 0| * |nisanWeight d 1|) =
          4 * (|nisanWeight d 1|⁻¹ * |nisanWeight d 1|) * |nisanWeight d 0| := by ring
      _ = 4 * |nisanWeight d 0| := by rw [inv_mul_cancel₀ hw1_pos.ne', mul_one]
  linarith

private lemma abs_sq_sub_sq_eq_dist_mul_add (a b : ℕ) :
    |(a : ℝ) ^ 2 - (b : ℝ) ^ 2| = ((Nat.dist a b * (a + b) : ℕ) : ℝ) := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]
    have hsub : (a : ℝ) ^ 2 - (b : ℝ) ^ 2 = -(((b : ℝ) - (a : ℝ)) * ((a : ℝ) + (b : ℝ))) := by
      ring
    have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
    have hnonneg : 0 ≤ ((b : ℝ) - (a : ℝ)) * ((a : ℝ) + (b : ℝ)) := by rw [← hcast]; positivity
    rw [hsub, abs_neg, abs_of_nonneg hnonneg, ← hcast]
    push_cast; ring
  · rw [Nat.dist_eq_sub_of_le_right hba]
    have hsub : (a : ℝ) ^ 2 - (b : ℝ) ^ 2 = ((a : ℝ) - (b : ℝ)) * ((a : ℝ) + (b : ℝ)) := by ring
    have hcast : ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hba
    have hnonneg : 0 ≤ ((a : ℝ) - (b : ℝ)) * ((a : ℝ) + (b : ℝ)) := by rw [← hcast]; positivity
    rw [hsub, abs_of_nonneg hnonneg, ← hcast]
    push_cast; ring

private lemma factorial_add_eq_factorial_mul_prod (a b : ℕ) :
    (a + b).factorial = a.factorial * ∏ i ∈ Finset.range b, (a + i + 1) := by
  rw [← Finset.prod_range_add_one_eq_factorial (a + b), Finset.prod_range_add,
    Finset.prod_range_add_one_eq_factorial]

private lemma factorial_sq_le_factorial_sub_mul_add {d r : ℕ} (hr : r ≤ d) :
    d.factorial * d.factorial ≤ (d - r).factorial * (d + r).factorial := by
  have hd_eq : d.factorial = (d - r).factorial * ∏ u ∈ Finset.range r, (d - r + u + 1) := by
    have h := factorial_add_eq_factorial_mul_prod (d - r) r
    rwa [Nat.sub_add_cancel hr] at h
  have hdr_eq : (d + r).factorial = d.factorial * ∏ u ∈ Finset.range r, (d + u + 1) :=
    factorial_add_eq_factorial_mul_prod d r
  have hprod_le :
      (∏ u ∈ Finset.range r, (d - r + u + 1)) ≤ ∏ u ∈ Finset.range r, (d + u + 1) :=
    Finset.prod_le_prod fun u _ ↦ by omega
  calc
    d.factorial * d.factorial =
        d.factorial * ((d - r).factorial * ∏ u ∈ Finset.range r, (d - r + u + 1)) := by
      rw [← hd_eq]
    _ = (d - r).factorial * d.factorial * ∏ u ∈ Finset.range r, (d - r + u + 1) := by ring
    _ ≤ (d - r).factorial * d.factorial * ∏ u ∈ Finset.range r, (d + u + 1) :=
      Nat.mul_le_mul_left _ hprod_le
    _ = (d - r).factorial * (d.factorial * ∏ u ∈ Finset.range r, (d + u + 1)) := by ring
    _ = (d - r).factorial * (d + r).factorial := by rw [← hdr_eq]

private lemma prod_erase_dist_eq_factorial_mul_factorial {d r : ℕ} (hr : r ≤ d) :
    (∏ u ∈ (Finset.range (d + 1)).erase r, Nat.dist r u) = r.factorial * (d - r).factorial := by
  let g : ℕ → ℕ := fun u ↦ if u = r then 1 else Nat.dist r u
  have h1 : (∏ u ∈ (Finset.range (d + 1)).erase r, Nat.dist r u) =
      ∏ u ∈ (Finset.range (d + 1)).erase r, g u :=
    Finset.prod_congr rfl fun u hu ↦ by simp [g, (Finset.mem_erase.mp hu).1]
  have h2 : (∏ u ∈ (Finset.range (d + 1)).erase r, g u) =
      ∏ u ∈ Finset.range (d + 1), g u := by
    rw [← Finset.mul_prod_erase (Finset.range (d + 1)) g
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))]
    simp [g]
  have hsplit : d + 1 = (r + 1) + (d - r) := by omega
  rw [h1, h2, hsplit, Finset.prod_range_add]
  have hleft : (∏ u ∈ Finset.range (r + 1), g u) = r.factorial := by
    rw [Finset.prod_range_succ]
    have hg_r : g r = 1 := by simp [g]
    rw [hg_r, mul_one]
    have hcongr : (∏ u ∈ Finset.range r, g u) = ∏ u ∈ Finset.range r, (r - u) := by
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      have hlt : u < r := Finset.mem_range.mp hu
      simp [g, hlt.ne, Nat.dist_eq_sub_of_le_right hlt.le]
    have hreflect : (∏ u ∈ Finset.range r, (r - u)) = ∏ u ∈ Finset.range r, (u + 1) := by
      rw [← Finset.prod_range_reflect (fun u ↦ u + 1) r]
      exact Finset.prod_congr rfl fun u hu ↦ by have := Finset.mem_range.mp hu; omega
    rw [hcongr, hreflect, Finset.prod_range_add_one_eq_factorial]
  have hright : (∏ v ∈ Finset.range (d - r), g (r + 1 + v)) = (d - r).factorial := by
    have hcongr : (∏ v ∈ Finset.range (d - r), g (r + 1 + v)) =
        ∏ v ∈ Finset.range (d - r), (v + 1) := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      have hne : r + 1 + v ≠ r := by omega
      have hle : r ≤ r + 1 + v := by omega
      simp only [g, hne, ↓reduceIte, Nat.dist_eq_sub_of_le hle]
      omega
    rw [hcongr, Finset.prod_range_add_one_eq_factorial]
  rw [hleft, hright]

private lemma two_mul_r_mul_prod_erase_add_eq {d r : ℕ} (hr : r ≤ d) :
    2 * r * r.factorial * (∏ u ∈ (Finset.range (d + 1)).erase r, (r + u)) =
      r * (d + r).factorial := by
  have herase :
      (r + r) * (∏ u ∈ (Finset.range (d + 1)).erase r, (r + u)) =
        ∏ u ∈ Finset.range (d + 1), (r + u) :=
    Finset.mul_prod_erase (Finset.range (d + 1)) (fun u ↦ r + u)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  have hsucc :
      (∏ u ∈ Finset.range (d + 1), (r + u)) =
        r * ∏ j ∈ Finset.range d, (r + j + 1) := by
    rw [Finset.prod_range_succ', add_zero, mul_comm]
    exact congr_arg (r * ·) (Finset.prod_congr rfl fun j _ ↦ by omega)
  have hfact : r.factorial * (∏ j ∈ Finset.range d, (r + j + 1)) = (d + r).factorial := by
    rw [Nat.add_comm d r]
    exact (factorial_add_eq_factorial_mul_prod r d).symm
  calc
    2 * r * r.factorial * (∏ u ∈ (Finset.range (d + 1)).erase r, (r + u)) =
        r.factorial * ((r + r) * ∏ u ∈ (Finset.range (d + 1)).erase r, (r + u)) := by ring
    _ = r.factorial * (r * ∏ j ∈ Finset.range d, (r + j + 1)) := by rw [herase, hsucc]
    _ = r * (r.factorial * ∏ j ∈ Finset.range d, (r + j + 1)) := by ring
    _ = r * (d + r).factorial := by rw [hfact]

private lemma prod_range_add_one_sq_le_two_mul_prod_erase {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d) :
    (∏ j ∈ Finset.range d, (j + 1) ^ 2) ≤
      2 * ∏ u ∈ (Finset.range (d + 1)).erase r, (Nat.dist r u * (r + u)) := by
  have hsq : (∏ j ∈ Finset.range d, (j + 1) ^ 2) = d.factorial * d.factorial := by
    rw [Finset.prod_pow, Finset.prod_range_add_one_eq_factorial, sq]
  have hprod :
      r * (2 * ∏ u ∈ (Finset.range (d + 1)).erase r, (Nat.dist r u * (r + u))) =
        r * ((d - r).factorial * (d + r).factorial) := by
    rw [Finset.prod_mul_distrib]
    calc
      r * (2 * ((∏ u ∈ (Finset.range (d + 1)).erase r, Nat.dist r u) *
            ∏ u ∈ (Finset.range (d + 1)).erase r, (r + u))) =
          r * (2 * ((r.factorial * (d - r).factorial) *
            ∏ u ∈ (Finset.range (d + 1)).erase r, (r + u))) := by
        rw [prod_erase_dist_eq_factorial_mul_factorial hr]
      _ = (d - r).factorial *
            (2 * r * r.factorial * ∏ u ∈ (Finset.range (d + 1)).erase r, (r + u)) := by ring
      _ = (d - r).factorial * (r * (d + r).factorial) := by
        rw [two_mul_r_mul_prod_erase_add_eq hr]
      _ = r * ((d - r).factorial * (d + r).factorial) := by ring
  rw [hsq, Nat.eq_of_mul_eq_mul_left hr1 hprod]
  exact factorial_sq_le_factorial_sub_mul_add hr

/-- Explicit product formula for $|w_{d, r+1}|^{-1}$ when $r \le d$. -/
lemma inv_abs_nisanWeight_succ {d r : ℕ} (hr : r ≤ d) :
    |nisanWeight d (r + 1)|⁻¹ = (16 * (r : ℝ) ^ 2 + 1) *
      ∏ u ∈ (Finset.range (d + 1)).erase r, (16 * ((Nat.dist r u * (r + u) : ℕ) : ℝ)) := by
  rw [inv_abs_nisanWeight, prod_range_erase_succ (d + 1) r (Nat.lt_succ_of_le hr)]
  have h0 : |(nisanNode (r + 1) : ℝ) - (nisanNode 0 : ℝ)| = 16 * (r : ℝ) ^ 2 + 1 := by
    simp only [nisanNode_succ, nisanNode_zero, Nat.cast_zero, sub_zero]
    have hEq : ((1 + 16 * r ^ 2 : ℕ) : ℝ) = 16 * (r : ℝ) ^ 2 + 1 := by push_cast; ring
    rw [hEq, abs_of_pos (by positivity)]
  rw [h0]
  refine congr_arg ((16 * (r : ℝ) ^ 2 + 1) * ·) (Finset.prod_congr rfl fun u _ ↦ ?_)
  simp only [nisanNode_succ]
  have hdiff : ((1 + 16 * r ^ 2 : ℕ) : ℝ) - ((1 + 16 * u ^ 2 : ℕ) : ℝ) =
      16 * ((r : ℝ) ^ 2 - (u : ℝ) ^ 2) := by push_cast; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 16), abs_sq_sub_sq_eq_dist_mul_add]

/-- Inverse-weight comparison between $w_{d, 1}$ and $w_{d, r+1}$ for $1 \le r \le d$:
$8 r^2 |w_{d, 1}|^{-1} \le |w_{d, r+1}|^{-1}$. -/
lemma eight_mul_sq_mul_inv_abs_nisanWeight_one_le {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d) :
    8 * (r : ℝ) ^ 2 * |nisanWeight d 1|⁻¹ ≤ |nisanWeight d (r + 1)|⁻¹ := by
  have hcard : ((Finset.range (d + 1)).erase r).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)), Finset.card_range]
    rfl
  rw [inv_abs_nisanWeight_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    inv_abs_nisanWeight_succ hr, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have hprod_real :
      (∏ u ∈ Finset.range d, ((u + 1 : ℕ) : ℝ) ^ 2) ≤
        2 * ∏ u ∈ (Finset.range (d + 1)).erase r, ((Nat.dist r u * (r + u) : ℕ) : ℝ) := by
    exact_mod_cast prod_range_add_one_sq_le_two_mul_prod_erase hr1 hr
  have hstep1 :
      (16 : ℝ) ^ d * (∏ u ∈ Finset.range d, ((u + 1 : ℕ) : ℝ) ^ 2) ≤
        2 * ((16 : ℝ) ^ d *
          ∏ u ∈ (Finset.range (d + 1)).erase r, ((Nat.dist r u * (r + u) : ℕ) : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hprod_real (by positivity : (0 : ℝ) ≤ (16 : ℝ) ^ d)
    linarith
  have hnonneg : (0 : ℝ) ≤ (16 : ℝ) ^ d *
      ∏ u ∈ (Finset.range (d + 1)).erase r, ((Nat.dist r u * (r + u) : ℕ) : ℝ) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hstep2 :
      8 * (r : ℝ) ^ 2 * (2 * ((16 : ℝ) ^ d *
        ∏ u ∈ (Finset.range (d + 1)).erase r, ((Nat.dist r u * (r + u) : ℕ) : ℝ))) ≤
      (16 * (r : ℝ) ^ 2 + 1) * ((16 : ℝ) ^ d *
        ∏ u ∈ (Finset.range (d + 1)).erase r, ((Nat.dist r u * (r + u) : ℕ) : ℝ)) := by
    calc
      8 * (r : ℝ) ^ 2 * (2 * ((16 : ℝ) ^ d *
          ∏ u ∈ (Finset.range (d + 1)).erase r, ((Nat.dist r u * (r + u) : ℕ) : ℝ))) =
          (8 * (r : ℝ) ^ 2 * 2) * ((16 : ℝ) ^ d *
            ∏ u ∈ (Finset.range (d + 1)).erase r, ((Nat.dist r u * (r + u) : ℕ) : ℝ)) := by ring
      _ ≤ (16 * (r : ℝ) ^ 2 + 1) * ((16 : ℝ) ^ d *
            ∏ u ∈ (Finset.range (d + 1)).erase r, ((Nat.dist r u * (r + u) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hnonneg
  exact (mul_le_mul_of_nonneg_left hstep1 (by positivity)).trans hstep2

/-- Upper bound on the higher positive-node weights ($1 \le r \le d$, so $4 r^2 > 0$):
$|w_{d, r+1}| \le \frac{|w_{d, 0}|}{4 r^2}$. -/
lemma abs_nisanWeight_succ_le_div_four_sq {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d) :
    |nisanWeight d (r + 1)| ≤ |nisanWeight d 0| / (4 * (r : ℝ) ^ 2) := by
  have hw0_pos : 0 < |nisanWeight d 0| :=
    abs_nisanWeight_pos d (Finset.mem_range.mpr (Nat.zero_lt_succ (d + 1)))
  have hwr_pos : 0 < |nisanWeight d (r + 1)| :=
    abs_nisanWeight_pos d (Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.lt_succ_of_le hr)))
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have h4r_pos : (0 : ℝ) < 4 * (r : ℝ) ^ 2 := by positivity
  have hw1_le_wr := eight_mul_sq_mul_inv_abs_nisanWeight_one_le hr1 hr
  have hw0_le_w1 := three_mul_inv_abs_nisanWeight_zero_le d
  have hinv_le : 4 * (r : ℝ) ^ 2 * |nisanWeight d 0|⁻¹ ≤ |nisanWeight d (r + 1)|⁻¹ := by
    have h6 : 6 * (r : ℝ) ^ 2 * |nisanWeight d 0|⁻¹ ≤ 8 * (r : ℝ) ^ 2 * |nisanWeight d 1|⁻¹ := by
      have h := mul_le_mul_of_nonneg_left hw0_le_w1 (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 2)
      linarith
    have h46 : 4 * (r : ℝ) ^ 2 * |nisanWeight d 0|⁻¹ ≤ 6 * (r : ℝ) ^ 2 * |nisanWeight d 0|⁻¹ :=
      mul_le_mul_of_nonneg_right (by nlinarith) (inv_nonneg.mpr hw0_pos.le)
    exact (h46.trans h6).trans hw1_le_wr
  have hmul := mul_le_mul_of_nonneg_right hinv_le (mul_nonneg hw0_pos.le hwr_pos.le)
  have hL :
      4 * (r : ℝ) ^ 2 * |nisanWeight d 0|⁻¹ * (|nisanWeight d 0| * |nisanWeight d (r + 1)|) =
        4 * (r : ℝ) ^ 2 * |nisanWeight d (r + 1)| := by
    calc
      4 * (r : ℝ) ^ 2 * |nisanWeight d 0|⁻¹ * (|nisanWeight d 0| * |nisanWeight d (r + 1)|) =
          4 * (r : ℝ) ^ 2 * (|nisanWeight d 0|⁻¹ * |nisanWeight d 0|) *
            |nisanWeight d (r + 1)| := by ring
      _ = 4 * (r : ℝ) ^ 2 * |nisanWeight d (r + 1)| := by
        rw [inv_mul_cancel₀ hw0_pos.ne', mul_one]
  have hR : |nisanWeight d (r + 1)|⁻¹ * (|nisanWeight d 0| * |nisanWeight d (r + 1)|) =
      |nisanWeight d 0| := by
    calc
      |nisanWeight d (r + 1)|⁻¹ * (|nisanWeight d 0| * |nisanWeight d (r + 1)|) =
          (|nisanWeight d (r + 1)|⁻¹ * |nisanWeight d (r + 1)|) * |nisanWeight d 0| := by ring
      _ = |nisanWeight d 0| := by rw [inv_mul_cancel₀ hwr_pos.ne', one_mul]
  rw [hL, hR] at hmul
  exact (le_div_iff₀ h4r_pos).mpr (by linarith)

private lemma sum_inv_sq_range_le_two_mul_div (d : ℕ) :
    (∑ v ∈ Finset.range d, (((v + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 * (d : ℝ) / ((d : ℝ) + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hdiff :
        2 * ((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) -
          (2 * (d : ℝ) / ((d : ℝ) + 1) + (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
        (d : ℝ) / (((d : ℝ) + 1) ^ 2 * ((d : ℝ) + 2)) := by
      have hne1 : (d : ℝ) + 1 ≠ 0 := hd1.ne'
      have hne2 : (d : ℝ) + 2 ≠ 0 := by positivity
      push_cast; field_simp [hne1, hne2]; ring
    have hnonneg : (0 : ℝ) ≤ (d : ℝ) / (((d : ℝ) + 1) ^ 2 * ((d : ℝ) + 2)) := by positivity
    linarith

private lemma sum_inv_sq_range_le_two (d : ℕ) :
    (∑ v ∈ Finset.range d, (((v + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 := by
  refine (sum_inv_sq_range_le_two_mul_div d).trans ?_
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hd1]
  linarith

/-- Strict $\ell_1$ upper bound on the Nisan–Szegedy divided-difference weights:
$\sum_{i=0}^{d+1} |w_{d, i}| < 3 |w_{d, 0}|$. -/
lemma sum_abs_nisanWeight_lt_three_mul (d : ℕ) :
    (∑ i ∈ Finset.range (d + 2), |nisanWeight d i|) < 3 * |nisanWeight d 0| := by
  have hw0_pos : 0 < |nisanWeight d 0| :=
    abs_nisanWeight_pos d (Finset.mem_range.mpr (Nat.zero_lt_succ (d + 1)))
  rw [Finset.sum_range_succ' (fun i ↦ |nisanWeight d i|),
    Finset.sum_range_succ' (fun r ↦ |nisanWeight d (r + 1)|)]
  have h1 := abs_nisanWeight_one_le d
  have hsum_tail :
      (∑ v ∈ Finset.range d, |nisanWeight d (v + 2)|) ≤ (1 / 2 : ℝ) * |nisanWeight d 0| := by
    have hterm :
        (∑ v ∈ Finset.range d, |nisanWeight d (v + 2)|) ≤
          ∑ v ∈ Finset.range d,
            (|nisanWeight d 0| / 4 * (((v + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hle := abs_nisanWeight_succ_le_div_four_sq (d := d) (r := v + 1)
        (Nat.succ_pos v) (Nat.succ_le_of_lt (Finset.mem_range.mp hv))
      calc
        |nisanWeight d (v + 2)| ≤ |nisanWeight d 0| / (4 * ((v + 1 : ℕ) : ℝ) ^ 2) := hle
        _ = |nisanWeight d 0| / 4 * (((v + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by ring
    rw [← Finset.mul_sum] at hterm
    have h2 :
        |nisanWeight d 0| / 4 * (∑ v ∈ Finset.range d, (((v + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤
          |nisanWeight d 0| / 4 * 2 :=
      mul_le_mul_of_nonneg_left (sum_inv_sq_range_le_two d) (by positivity)
    linarith
  linarith

end NisanSzegedyDividedDifferences

/-! ### Nisan–Szegedy Approximate Degree Lower Bounds for Disjunction -/

section NisanSzegedyLowerBound

/-- **Nisan–Szegedy Approximate Degree Lower Bound (Quadratic Threshold Form)**: if
$1 + 16 d^2 \le k$, then the $(1/3)$-approximate polynomial degree of the $k$-variable Boolean
disjunction `BooleanFunction.orBool` (encoded in $\mathbb{R}$ via `Bool.toReal`) is strictly
greater than $d$. -/
theorem approxDegree_orBool_gt_of_sq_le {k d : ℕ} (hkd : 1 + 16 * d ^ 2 ≤ k) :
    d < approxDegree (1 / 3) (fun z : Fin k → Bool ↦ (orBool z).toReal) := by
  by_contra! hle
  obtain ⟨P, hdegP, happroxP⟩ :=
    (approxDegree_le_iff (by positivity : (0 : ℝ) ≤ 1 / 3)
      (fun z : Fin k → Bool ↦ (orBool z).toReal) d).mp hle
  let Q : Polynomial ℝ := symmetrizePoly P
  have hdegQ : Q.degree ≤ d := (degree_symmetrizePoly_le P).trans (WithBot.coe_le_coe.mpr hdegP)
  have hQ0 : |Q.eval 0| ≤ 1 / 3 := by
    have h := abs_eval_symmetrizePoly_sub_le P (Nat.zero_le k) (c := 0) (α := 1 / 3)
      fun x hx ↦ by
        have h1 := happroxP x
        rwa [orBool_eq_false_of_mem_hammingSlice_zero hx, Bool.toReal_false] at h1
    simpa [Q] using h
  have hQpos : ∀ r ∈ Finset.range (d + 1), |Q.eval (nisanNode (r + 1) : ℝ) - 1| ≤ 1 / 3 := by
    intro r hr
    have hr_lt : r + 1 < d + 2 := Nat.succ_lt_succ (Finset.mem_range.mp hr)
    have hnode_le : nisanNode (r + 1) ≤ k := (nisanNode_le_of_lt hr_lt).trans hkd
    have h := abs_eval_symmetrizePoly_sub_le P hnode_le (c := 1) (α := 1 / 3)
      fun x hx ↦ by
        have h1 := happroxP x
        rwa [orBool_eq_true_of_mem_hammingSlice (one_le_nisanNode_succ r) hx,
          Bool.toReal_true] at h1
    simpa [Q] using h
  have hw0_le := abs_nisanWeight_zero_le_of_approx d hdegQ hQ0 hQpos
  have hsum_lt := sum_abs_nisanWeight_lt_three_mul d
  linarith

/-- **Nisan–Szegedy Approximate Degree Lower Bound**: for every $k \ge 1$, the $(1/3)$-approximate
polynomial degree of the $k$-variable Boolean disjunction `BooleanFunction.orBool` (encoded in
$\mathbb{R}$ via `Bool.toReal`) is at least $\sqrt{k} / 4$. -/
theorem approxDegree_one_third_orBool_ge {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ).sqrt / 4 ≤
      (approxDegree (1 / 3) (fun z : Fin k → Bool ↦ (orBool z).toReal) : ℝ) := by
  let D : ℕ := approxDegree (1 / 3) (fun z : Fin k → Bool ↦ (orBool z).toReal)
  have hD_pos : 0 < D := approxDegree_orBool_gt_of_sq_le (d := 0) (by simpa using hk)
  have hk_lt : k < 1 + 16 * D ^ 2 := by
    by_contra! hge
    exact lt_irrefl D (approxDegree_orBool_gt_of_sq_le hge)
  have hk_le : k ≤ 16 * D ^ 2 := by omega
  have hk_real : (k : ℝ) ≤ (4 * (D : ℝ)) ^ 2 := by
    calc
      (k : ℝ) ≤ ((16 * D ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hk_le
      _ = (4 * (D : ℝ)) ^ 2 := by push_cast; ring
  have hD_real_pos : (0 : ℝ) < 4 * (D : ℝ) := mul_pos (by positivity) (Nat.cast_pos.mpr hD_pos)
  have hsqrt : (k : ℝ).sqrt ≤ 4 * (D : ℝ) :=
    (Real.sqrt_le_sqrt hk_real).trans_eq (Real.sqrt_sq hD_real_pos.le)
  linarith

/-- Concrete non-vacuity witness on the nontrivial hypercube $\Omega_{17}$: the $17$-variable
disjunction requires polynomial degree at least $2$ to approximate within $1/3$, strictly exceeding
linear degree $1$. -/
lemma two_le_approxDegree_one_third_orBool_seventeen :
    2 ≤ approxDegree (1 / 3) (fun z : Fin 17 → Bool ↦ (orBool z).toReal) :=
  approxDegree_orBool_gt_of_sq_le (k := 17) (d := 1) (by omega)

end NisanSzegedyLowerBound

end BooleanFunction
