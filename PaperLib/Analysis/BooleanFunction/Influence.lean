module

public import PaperLib.Analysis.BooleanFunction.Tribes

import PaperLib.Analysis.BooleanFunction.Hypercontractivity

/-!
# Maximal Influence, Edge-Isoperimetric Bridges, and the Kahn–Kalai–Linial Theorem

Maximal coordinate influence, combinatorial edge-boundary and sensitivity bridges, the
hypercontractive Kahn–Kalai–Linial (KKL) influence theorem, and two-sided minimax sharpness on the
Ben-Or–Linial tribes family for functions on the discrete Boolean hypercube
$(\iota \to \mathrm{Bool}) \to \mathbb{R}$.

## Main declarations

- `BooleanFunction.maxCoordInf`, `BooleanFunction.maxCoordInf_of_isEmpty`,
  `BooleanFunction.maxCoordInf_eq_sup'`, `BooleanFunction.maxCoordInf_nonneg`,
  `BooleanFunction.coordInf_le_maxCoordInf`, `BooleanFunction.maxCoordInf_le_iff`,
  `BooleanFunction.maxCoordInf_le_iff_of_nonempty`,
  `BooleanFunction.exists_coordInf_eq_maxCoordInf`, `BooleanFunction.maxCoordInf_le_totalInf`,
  `BooleanFunction.IsBoolValued.maxCoordInf_le_one`,
  `BooleanFunction.totalInf_le_card_mul_maxCoordInf`,
  `BooleanFunction.cubeVar_le_card_mul_maxCoordInf`: maximal coordinate influence
  $\max_{i \in \iota} \mathrm{Inf}_i(f)$, attainment on nonempty index types, and dimension-scaled
  total-influence and Poincaré bounds.
- `BooleanFunction.IsBoolValued.totalInf_eq_cubeExpect_pointwiseSensitivity`,
  `BooleanFunction.coordInf_boolSign_comp`, `BooleanFunction.totalInf_boolSign_comp`,
  `BooleanFunction.totalInf_boolSign_comp_le_booleanSensitivity`,
  `BooleanFunction.coordInf_boolSign_comp_le_booleanSensitivity`,
  `BooleanFunction.maxCoordInf_boolSign_comp_le_booleanSensitivity`,
  `BooleanFunction.edge_isoperimetric_indicator`,
  `BooleanFunction.IsBoolValued.four_mul_prob_neg_one_mul_sub_le_totalInf`: combinatorial
  edge-boundary identities, average-versus-maximum sensitivity bridges, and the discrete
  edge-isoperimetric inequality $4\,\mu(A)\,(1 - \mu(A)) \le \mathrm{Inf}(1 - 2\mathbf{1}_A)$.
- `BooleanFunction.sum_coordInf_rpow_three_halves_le`,
  `BooleanFunction.IsBoolValued.cubeVar_le_div_add_three_pow_mul_sqrt_mul_totalInf`,
  `BooleanFunction.IsBoolValued.cubeVar_mul_log_one_div_le_totalInf`,
  `BooleanFunction.IsBoolValued.cubeVar_mul_log_inv_le_totalInf`,
  `BooleanFunction.IsBoolValued.cubeVar_mul_log_one_div_maxCoordInf_le_totalInf`: uniform-$M$
  hypercontractive variance-cutoff bound and the Kahn–Kalai–Linial total-influence lower bound
  $\mathrm{Var}(f)\,\log(1 / M) \le 8\,\log 3 \cdot \mathrm{Inf}(f)$.
- `BooleanFunction.IsBoolValued.maxCoordInf_ge_kkl`,
  `BooleanFunction.IsBoolValued.maxCoordInf_ge_kkl_of_card_pos`,
  `BooleanFunction.IsBoolValued.exists_coordInf_ge_kkl`,
  `BooleanFunction.IsBoolValued.exists_coordInf_ge_kkl_of_card_pos`,
  `BooleanFunction.IsBoolValued.maxCoordInf_ge_kkl_of_cubeExpect_eq_zero`,
  `BooleanFunction.IsBoolValued.exists_coordInf_ge_kkl_of_cubeExpect_eq_zero`: the
  Kahn–Kalai–Linial maximal-influence theorem
  $\frac{\mathrm{Var}(f)}{16\,\log 3}\,\frac{\log |\iota|}{|\iota|} \le
  \max_{i \in \iota} \mathrm{Inf}_i(f)$
  and its balanced specialization.
- `BooleanFunction.maxCoordInf_tribesFun`, `BooleanFunction.maxCoordInf_tribesFun_kkl_lower`,
  `BooleanFunction.maxCoordInf_tribesFun_le_log_div_card`,
  `BooleanFunction.tribesFun_maxCoordInf_sandwich`: exact maximal influence of
  `BooleanFunction.tribesFun` and the two-sided $\Theta((\log n_w) / n_w)$ minimax rate combining
  the Kahn–Kalai–Linial lower bound with the Ben-Or–Linial upper bound.

## References

* Aniruddha Biswas, Palash Sarkar, *Influence of a Set of Variables on a Boolean Function*,
  arXiv:2107.08676 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true boolSign_not
  boolSign_eq_one_or_neg_one)
local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Maximal Coordinate Influence -/

section MaxCoordInf

variable {ι : Type*} [Fintype ι]

/-- Maximal coordinate influence $\max_{i \in \iota} \mathrm{Inf}_i(f)$ of a real-valued function
$f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ on the finite Boolean hypercube, equal to $0$ when
$\iota$ is empty. -/
def maxCoordInf (f : Ω[ι] → ℝ) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then
    Finset.univ.sup' h (fun i ↦ coordInf i f)
  else
    0

/-- Definitional unfolding of `BooleanFunction.maxCoordInf`. -/
lemma maxCoordInf_def (f : Ω[ι] → ℝ) :
    maxCoordInf f =
      if h : (Finset.univ : Finset ι).Nonempty then
        Finset.univ.sup' h (fun i ↦ coordInf i f)
      else
        0 := rfl

/-- On an empty coordinate type, `BooleanFunction.maxCoordInf` vanishes. -/
@[simp, grind =]
lemma maxCoordInf_of_isEmpty [IsEmpty ι] (f : Ω[ι] → ℝ) :
    maxCoordInf f = 0 := by
  simp [maxCoordInf_def]

/-- On a nonempty coordinate type, `BooleanFunction.maxCoordInf` agrees with `Finset.univ.sup'`. -/
lemma maxCoordInf_eq_sup' [Nonempty ι] (f : Ω[ι] → ℝ) :
    maxCoordInf f = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ coordInf i f) := by
  simp [maxCoordInf_def, Finset.univ_nonempty]

/-- Every coordinate influence is bounded above by `BooleanFunction.maxCoordInf`. -/
lemma coordInf_le_maxCoordInf (i : ι) (f : Ω[ι] → ℝ) :
    coordInf i f ≤ maxCoordInf f := by
  have : Nonempty ι := ⟨i⟩
  rw [maxCoordInf_eq_sup']
  exact Finset.le_sup' (fun j ↦ coordInf j f) (Finset.mem_univ i)

/-- `BooleanFunction.maxCoordInf` is always nonnegative. -/
lemma maxCoordInf_nonneg (f : Ω[ι] → ℝ) :
    0 ≤ maxCoordInf f := by
  rw [maxCoordInf_def]
  split_ifs with hne
  · obtain ⟨i, hi⟩ := hne
    exact (coordInf_nonneg i f).trans (Finset.le_sup' (fun j ↦ coordInf j f) hi)
  · exact le_rfl

/-- For any nonnegative threshold $M \ge 0$, `maxCoordInf f ≤ M` holds iff every coordinate
influence satisfies `coordInf i f ≤ M`. -/
lemma maxCoordInf_le_iff {f : Ω[ι] → ℝ} {M : ℝ} (hM : 0 ≤ M) :
    maxCoordInf f ≤ M ↔ ∀ i : ι, coordInf i f ≤ M := by
  rw [maxCoordInf_def]
  split_ifs with hne
  · rw [Finset.sup'_le_iff]
    simp
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hne
    exact ⟨fun _ i ↦ hne.elim i, fun _ ↦ hM⟩

/-- On a nonempty coordinate type, `maxCoordInf f ≤ M` holds iff every coordinate influence is at
most $M$ (with no sign restriction on $M$). -/
lemma maxCoordInf_le_iff_of_nonempty [Nonempty ι] {f : Ω[ι] → ℝ} {M : ℝ} :
    maxCoordInf f ≤ M ↔ ∀ i : ι, coordInf i f ≤ M := by
  rw [maxCoordInf_eq_sup', Finset.sup'_le_iff]
  simp

/-- On a nonempty finite coordinate type, some coordinate $i \in \iota$ attains
`BooleanFunction.maxCoordInf`. -/
theorem exists_coordInf_eq_maxCoordInf [Nonempty ι] (f : Ω[ι] → ℝ) :
    ∃ i : ι, coordInf i f = maxCoordInf f := by
  rw [maxCoordInf_eq_sup']
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ coordInf j f)
  exact ⟨i, hi.symm⟩

/-- `maxCoordInf f = 0` holds iff every coordinate influence of $f$ vanishes. -/
@[simp, grind =]
lemma maxCoordInf_eq_zero_iff {f : Ω[ι] → ℝ} :
    maxCoordInf f = 0 ↔ ∀ i : ι, coordInf i f = 0 := by
  refine ⟨fun h0 i ↦ le_antisymm ((coordInf_le_maxCoordInf i f).trans_eq h0) (coordInf_nonneg i f),
    fun hall ↦ le_antisymm ((maxCoordInf_le_iff le_rfl).mpr fun i ↦ (hall i).le)
      (maxCoordInf_nonneg f)⟩

/-- `0 < maxCoordInf f` holds iff at least one coordinate has strictly positive influence. -/
lemma maxCoordInf_pos_iff {f : Ω[ι] → ℝ} :
    0 < maxCoordInf f ↔ ∃ i : ι, 0 < coordInf i f := by
  refine ⟨fun hpos ↦ ?_, fun ⟨i, hi⟩ ↦ hi.trans_le (coordInf_le_maxCoordInf i f)⟩
  by_contra! hall
  exact hpos.ne' (maxCoordInf_eq_zero_iff.mpr fun i ↦ le_antisymm (hall i) (coordInf_nonneg i f))

@[simp]
lemma maxCoordInf_const (c : ℝ) :
    maxCoordInf (fun _ : Ω[ι] ↦ c) = 0 := by
  refine maxCoordInf_eq_zero_iff.mpr fun i ↦ ?_
  classical
  rw [coordInf_eq_quarter_cubeExpect_sub_flipCoord_sq]
  simp

@[simp, grind =]
lemma maxCoordInf_zero :
    maxCoordInf (0 : Ω[ι] → ℝ) = 0 :=
  maxCoordInf_const 0

@[simp]
lemma maxCoordInf_neg (f : Ω[ι] → ℝ) :
    maxCoordInf (fun x ↦ -f x) = maxCoordInf f := by
  have hcoord : ∀ i : ι, coordInf i (fun x ↦ -f x) = coordInf i f := fun i ↦ by
    classical
    rw [coordInf_eq_quarter_cubeExpect_sub_flipCoord_sq,
      coordInf_eq_quarter_cubeExpect_sub_flipCoord_sq]
    congr 2
    funext x
    ring
  simp only [maxCoordInf_def, hcoord]

lemma maxCoordInf_smul (c : ℝ) (f : Ω[ι] → ℝ) :
    maxCoordInf (fun x ↦ c * f x) = c ^ 2 * maxCoordInf f := by
  have hcoord : ∀ i : ι, coordInf i (fun x ↦ c * f x) = c ^ 2 * coordInf i f := fun i ↦ by
    classical
    rw [coordInf_eq_quarter_cubeExpect_sub_flipCoord_sq,
      coordInf_eq_quarter_cubeExpect_sub_flipCoord_sq,
      show (fun x : Ω[ι] ↦ (c * f x - c * f (flipCoord i x)) ^ 2) =
        fun x ↦ c ^ 2 * (f x - f (flipCoord i x)) ^ 2 from funext fun _ ↦ by ring,
      cubeExpect_smul]
    ring
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    refine le_antisymm ?_ ?_
    · refine (maxCoordInf_le_iff (mul_nonneg hc2.le (maxCoordInf_nonneg f))).mpr fun i ↦ ?_
      rw [hcoord i]
      exact mul_le_mul_of_nonneg_left (coordInf_le_maxCoordInf i f) hc2.le
    · have hdiv := (maxCoordInf_le_iff (maxCoordInf_nonneg (fun x ↦ c * f x))).mp le_rfl
      have hall : ∀ i : ι, coordInf i f ≤ maxCoordInf (fun x ↦ c * f x) / c ^ 2 := fun i ↦
        (le_div_iff₀ hc2).mpr (by rw [mul_comm, ← hcoord i]; exact hdiv i)
      have hle := (le_div_iff₀ hc2).mp
        ((maxCoordInf_le_iff (div_nonneg (maxCoordInf_nonneg _) hc2.le)).mpr hall)
      linarith

/-- Maximal coordinate influence is bounded above by total influence:
$\max_{i \in \iota} \mathrm{Inf}_i(f) \le \mathrm{Inf}(f)$. -/
theorem maxCoordInf_le_totalInf (f : Ω[ι] → ℝ) :
    maxCoordInf f ≤ totalInf f := by
  refine (maxCoordInf_le_iff (totalInf_nonneg f)).mpr fun i ↦ ?_
  rw [totalInf_def]
  exact Finset.single_le_sum (fun j _ ↦ coordInf_nonneg j f) (Finset.mem_univ i)

/-- For any Boolean-valued function $f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$,
`maxCoordInf f ≤ 1`. -/
theorem IsBoolValued.maxCoordInf_le_one {f : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    maxCoordInf f ≤ 1 :=
  (maxCoordInf_le_iff zero_le_one).mpr hf.coordInf_le_one

/-- Total influence is bounded above by $|\iota|$ times the maximal coordinate influence:
$\mathrm{Inf}(f) \le |\iota| \cdot \max_{i \in \iota} \mathrm{Inf}_i(f)$. -/
theorem totalInf_le_card_mul_maxCoordInf (f : Ω[ι] → ℝ) :
    totalInf f ≤ (Fintype.card ι : ℝ) * maxCoordInf f := by
  rw [totalInf_def]
  calc ∑ i : ι, coordInf i f
      ≤ ∑ _ : ι, maxCoordInf f := Finset.sum_le_sum fun i _ ↦ coordInf_le_maxCoordInf i f
    _ = (Fintype.card ι : ℝ) * maxCoordInf f := by simp

/-- Discrete Poincaré dimension-maximal-influence bound:
$\mathrm{Var}(f) \le |\iota| \cdot \max_{i \in \iota} \mathrm{Inf}_i(f)$. -/
theorem cubeVar_le_card_mul_maxCoordInf (f : Ω[ι] → ℝ) :
    cubeVar f ≤ (Fintype.card ι : ℝ) * maxCoordInf f :=
  (cubeVar_le_totalInf f).trans (totalInf_le_card_mul_maxCoordInf f)

end MaxCoordInf

/-! ### Combinatorial Edge-Boundary and Sensitivity Bridges -/

section EdgeBoundaryAndSensitivity

variable {ι : Type*} [Fintype ι]

private lemma univ_boolCube_eq_pi [DecidableEq ι] :
    (@Finset.univ Ω[ι] instFintypeBoolCube) = (@Finset.univ Ω[ι] Pi.instFintype) := by
  ext x; simp [@Finset.mem_univ _ Pi.instFintype]

private lemma coordInf_eq_cubeExpect_ite_ne [DecidableEq ι] {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) (i : ι) :
    coordInf i f = cubeExpect (fun x ↦ if f x ≠ f (flipCoord i x) then (1 : ℝ) else 0) := by
  rw [hf.coordInf_eq_prob_ne_flipCoord i, cubeExpect_def, univ_boolCube_eq_pi, Finset.sum_boole]

/-- For a Boolean-valued function $f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$, total influence
equals the expected pointwise sensitivity $\mathbb{E}_x[s(f, x)]$. -/
theorem IsBoolValued.totalInf_eq_cubeExpect_pointwiseSensitivity [DecidableEq ι] {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) :
    totalInf f = cubeExpect (fun x ↦ (pointwiseSensitivity f x : ℝ)) := by
  rw [totalInf_def]
  simp_rw [coordInf_eq_cubeExpect_ite_ne hf]
  rw [← cubeExpect_sum]
  refine congr_arg cubeExpect (funext fun x ↦ ?_)
  rw [pointwiseSensitivity_def, sensitiveCoords_def, Finset.sum_boole]

/-- Coordinate influence of the $\pm 1$-encoding $x \mapsto \sigma(g(x))$ of a Boolean predicate
$g : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ equals the probability that coordinate $i$ is
sensitive for $g$. -/
theorem coordInf_boolSign_comp [DecidableEq ι] (g : Ω[ι] → Bool) (i : ι) :
    coordInf i (fun x ↦ σ (g x)) =
      cubeExpect (fun x ↦ if g x ≠ g (flipCoord i x) then (1 : ℝ) else 0) := by
  have hg : IsBoolValued (fun x : Ω[ι] ↦ σ (g x)) :=
    isBoolValued_iff.mpr fun x ↦ boolSign_eq_one_or_neg_one (g x)
  rw [coordInf_eq_cubeExpect_ite_ne hg i]
  refine congr_arg cubeExpect (funext fun x ↦ ?_)
  cases g x <;> cases g (flipCoord i x) <;> norm_num

/-- **Average Sensitivity Identity**: for any Boolean function
$g : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$, the total influence of its $\pm 1$-encoding
$x \mapsto \sigma(g(x))$ equals its average pointwise sensitivity $\mathbb{E}_x[s(g, x)]$. -/
theorem totalInf_boolSign_comp [DecidableEq ι] (g : Ω[ι] → Bool) :
    totalInf (fun x ↦ σ (g x)) = cubeExpect (fun x ↦ (pointwiseSensitivity g x : ℝ)) := by
  rw [totalInf_def]
  simp_rw [coordInf_boolSign_comp]
  rw [← cubeExpect_sum]
  refine congr_arg cubeExpect (funext fun x ↦ ?_)
  rw [pointwiseSensitivity_def, sensitiveCoords_def, Finset.sum_boole]

/-- Average sensitivity is bounded above by maximum Boolean sensitivity:
$\mathrm{Inf}(\sigma \circ g) \le s(g)$. -/
theorem totalInf_boolSign_comp_le_booleanSensitivity [DecidableEq ι] (g : Ω[ι] → Bool) :
    totalInf (fun x ↦ σ (g x)) ≤ (booleanSensitivity g : ℝ) := by
  rw [totalInf_boolSign_comp]
  exact (cubeExpect_mono fun x ↦ by exact_mod_cast pointwiseSensitivity_le_booleanSensitivity g x
    ).trans_eq (cubeExpect_const _)

/-- Maximal coordinate influence of $\sigma \circ g$ is bounded above by the Boolean sensitivity
$s(g)$. -/
theorem maxCoordInf_boolSign_comp_le_booleanSensitivity [DecidableEq ι] (g : Ω[ι] → Bool) :
    maxCoordInf (fun x ↦ σ (g x)) ≤ (booleanSensitivity g : ℝ) :=
  (maxCoordInf_le_totalInf _).trans (totalInf_boolSign_comp_le_booleanSensitivity g)

/-- Every coordinate influence of $\sigma \circ g$ is bounded above by the Boolean sensitivity
$s(g)$. -/
theorem coordInf_boolSign_comp_le_booleanSensitivity [DecidableEq ι] (g : Ω[ι] → Bool) (i : ι) :
    coordInf i (fun x ↦ σ (g x)) ≤ (booleanSensitivity g : ℝ) :=
  (coordInf_le_maxCoordInf i _).trans (maxCoordInf_boolSign_comp_le_booleanSensitivity g)

/-- **Combinatorial Edge-Isoperimetric Inequality**: for any subset $A \subseteq \Omega_\iota$
with normalized measure $\mu(A) = \mathbb{E}_x[\mathbf{1}_A(x)]$, the $\pm 1$-encoding
$f_A = 1 - 2\mathbf{1}_A$ satisfies $4\,\mu(A)\,(1 - \mu(A)) \le \mathrm{Inf}(f_A)$. -/
theorem edge_isoperimetric_indicator (A : Set Ω[ι]) :
    let indA : Ω[ι] → ℝ := fun x ↦ by classical exact if x ∈ A then 1 else 0
    4 * cubeExpect indA * (1 - cubeExpect indA) ≤ totalInf (fun x ↦ 1 - 2 * indA x) := by
  classical
  let indA : Ω[ι] → ℝ := fun x ↦ if x ∈ A then 1 else 0
  let f : Ω[ι] → ℝ := fun x ↦ 1 - 2 * indA x
  have hf : IsBoolValued f := isBoolValued_iff.mpr fun x ↦ by
    dsimp [f, indA]; split_ifs <;> norm_num
  have hE : cubeExpect f = 1 - 2 * cubeExpect indA := by
    dsimp [f]; rw [cubeExpect_sub, cubeExpect_const, cubeExpect_smul]
  have hvar : cubeVar f = 4 * cubeExpect indA * (1 - cubeExpect indA) := by
    rw [hf.cubeVar_eq, hE]; ring
  change 4 * cubeExpect indA * (1 - cubeExpect indA) ≤ totalInf f
  exact hvar.symm.trans_le (cubeVar_le_totalInf f)

/-- For any Boolean-valued function $f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$,
$4\,\Pr[f = -1]\,(1 - \Pr[f = -1]) \le \mathrm{Inf}(f)$. -/
theorem IsBoolValued.four_mul_prob_neg_one_mul_sub_le_totalInf {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) :
    let p := cubeExpect (fun x ↦ if f x = -1 then (1 : ℝ) else 0)
    4 * p * (1 - p) ≤ totalInf f := by
  have hpt : f = fun x ↦ 1 - 2 * (if f x = -1 then (1 : ℝ) else 0) := funext fun x ↦ by
    rcases isBoolValued_iff.mp hf x with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have hE : cubeExpect f = 1 - 2 * cubeExpect (fun x ↦ if f x = -1 then (1 : ℝ) else 0) := by
    conv_lhs => rw [hpt]
    rw [cubeExpect_sub, cubeExpect_const, cubeExpect_smul]
  have hvar : cubeVar f =
      4 * cubeExpect (fun x ↦ if f x = -1 then (1 : ℝ) else 0) *
        (1 - cubeExpect (fun x ↦ if f x = -1 then (1 : ℝ) else 0)) := by
    rw [hf.cubeVar_eq, hE]; ring
  exact hvar.symm.trans_le (cubeVar_le_totalInf f)

end EdgeBoundaryAndSensitivity

/-! ### The Kahn–Kalai–Linial Influence Theorem -/

section KKL

private lemma nat_succ_le_three_pow_pred {d : ℕ} (hd : 2 ≤ d) :
    d + 1 ≤ 3 ^ (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hsub1 : 2 + m - 1 = m + 1 := by omega
    have hsub2 : 2 + (m + 1) - 1 = (m + 1) + 1 := by omega
    rw [hsub1] at ih
    rw [hsub2, pow_succ]
    omega

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h56 : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)]
  have hpow : (5 / 6 : ℝ) ^ 6 < Real.exp (-1) := by
    calc (5 / 6 : ℝ) ^ 6 < (Real.exp (-1 / 6)) ^ 6 :=
          pow_lt_pow_left₀ h56 (by norm_num) (by norm_num)
      _ = Real.exp (((6 : ℕ) : ℝ) * (-1 / 6)) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp (-1) := by congr 1; norm_num
  have h13 : (3 : ℝ)⁻¹ < (Real.exp 1)⁻¹ := by
    simpa only [Real.exp_neg, one_div] using lt_trans (by norm_num : (1 / 3 : ℝ) < (5 / 6) ^ 6) hpow
  exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mp h13

private lemma one_lt_log_three : 1 < Real.log 3 := by
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) exp_one_lt_three

private lemma rpow_three_halves_le_sqrt_mul {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    x ^ ((3 : ℝ) / 2) ≤ √M * x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [Real.zero_rpow (by norm_num), mul_zero]
  · have hM0 : 0 ≤ M := hx_pos.le.trans hxM
    calc x ^ ((3 : ℝ) / 2)
        = x ^ ((1 : ℝ) / 2) * x := by
          conv_rhs => enter [2]; rw [← Real.rpow_one x]
          rw [← Real.rpow_add hx_pos]
          congr 1; norm_num
      _ = √x * x := by rw [Real.sqrt_eq_rpow]
      _ ≤ √M * x := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxM) hx_pos.le

variable {ι : Type*} [Fintype ι]

/-- If every coordinate influence of $f$ is at most $M \ge 0$, then
$\sum_{i \in \iota} \mathrm{Inf}_i(f)^{3 / 2} \le \sqrt{M}\,\mathrm{Inf}(f)$. -/
theorem sum_coordInf_rpow_three_halves_le {f : Ω[ι] → ℝ} {M : ℝ}
    (hM : ∀ i : ι, coordInf i f ≤ M) :
    ∑ i : ι, (coordInf i f) ^ ((3 : ℝ) / 2) ≤ √M * totalInf f := by
  rw [totalInf_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ rpow_three_halves_le_sqrt_mul (coordInf_nonneg i f) (hM i)

/-- Uniform-$M$ hypercontractive variance-cutoff bound: if $f$ is Boolean-valued and
$\mathrm{Inf}_i(f) \le M$ for all $i \in \iota$, then for every degree cutoff $d \in \mathbb{N}$,
$\mathrm{Var}(f) \le \bigl(\frac{1}{d + 1} + 3^d \sqrt{M}\bigr)\,\mathrm{Inf}(f)$. -/
theorem IsBoolValued.cubeVar_le_div_add_three_pow_mul_sqrt_mul_totalInf {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) {M : ℝ} (hM : ∀ i : ι, coordInf i f ≤ M) (d : ℕ) :
    cubeVar f ≤ (1 / ((d : ℝ) + 1) + (3 : ℝ) ^ d * √M) * totalInf f := by
  calc cubeVar f
      ≤ totalInf f / ((d : ℝ) + 1) + (3 : ℝ) ^ d * ∑ i : ι, (coordInf i f) ^ ((3 : ℝ) / 2) :=
        hf.cubeVar_le_div_add_three_pow_mul_sum_coordInf d
    _ ≤ totalInf f / ((d : ℝ) + 1) + (3 : ℝ) ^ d * (√M * totalInf f) :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left (sum_coordInf_rpow_three_halves_le hM) (by positivity)) _
    _ = (1 / ((d : ℝ) + 1) + (3 : ℝ) ^ d * √M) * totalInf f := by ring

/-- **Kahn–Kalai–Linial Influence Theorem (Total-Influence Form)**: for any finite index type
$\iota$, any Boolean-valued function $f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$, and any
$M \in (0, 1]$ satisfying $\mathrm{Inf}_i(f) \le M$ for every $i \in \iota$,
$\mathrm{Var}(f)\,\log(1 / M) \le 8\,\log 3 \cdot \mathrm{Inf}(f)$. -/
theorem IsBoolValued.cubeVar_mul_log_one_div_le_totalInf {f : Ω[ι] → ℝ} (hf : IsBoolValued f)
    {M : ℝ} (hM0 : 0 < M) (hM1 : M ≤ 1) (hM : ∀ i : ι, coordInf i f ≤ M) :
    cubeVar f * Real.log (1 / M) ≤ 8 * Real.log 3 * totalInf f := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1M : 1 ≤ 1 / M := one_le_one_div hM0 hM1
  have hlog_nn : 0 ≤ Real.log (1 / M) := Real.log_nonneg h1M
  let κ : ℝ := Real.log (1 / M) / Real.log 3
  have hκ_log : Real.log (1 / M) = κ * Real.log 3 := by
    dsimp [κ]; exact (div_mul_cancel₀ _ hlog3_pos.ne').symm
  rcases le_or_gt κ 8 with hκ8 | hκ8
  · have hlog_le : Real.log (1 / M) ≤ 8 * Real.log 3 := by
      rw [hκ_log]; exact mul_le_mul_of_nonneg_right hκ8 hlog3_pos.le
    calc cubeVar f * Real.log (1 / M)
        ≤ totalInf f * Real.log (1 / M) :=
          mul_le_mul_of_nonneg_right (cubeVar_le_totalInf f) hlog_nn
      _ ≤ totalInf f * (8 * Real.log 3) :=
          mul_le_mul_of_nonneg_left hlog_le (totalInf_nonneg f)
      _ = 8 * Real.log 3 * totalInf f := by ring
  · let d : ℕ := ⌊κ / 4⌋₊
    have hκ4_gt : (2 : ℝ) < κ / 4 := by linarith
    have hd2 : 2 ≤ d := Nat.le_floor hκ4_gt.le
    have hd_le : (d : ℝ) ≤ κ / 4 := Nat.floor_le (by positivity)
    have hlt_succ : κ / 4 < (d : ℝ) + 1 := Nat.lt_floor_add_one (κ / 4)
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hterm1 : κ * (1 / ((d : ℝ) + 1)) < 4 := by
      rw [mul_one_div, div_lt_iff₀ hd1_pos]; linarith
    have hsqrtM : √M = (3 : ℝ) ^ (-κ / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hM0,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
      congr 1
      have hlogM : Real.log (1 / M) = -Real.log M := by rw [one_div, Real.log_inv]
      rw [hlogM] at hκ_log
      linarith
    have hpow_prod : (3 : ℝ) ^ d * √M = (3 : ℝ) ^ ((d : ℝ) - κ / 2) := by
      rw [hsqrtM, ← Real.rpow_natCast (3 : ℝ) d, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        sub_eq_add_neg, neg_div]
    have hexp_le : (d : ℝ) - κ / 2 ≤ -(d : ℝ) := by linarith
    have hrpow_le : (3 : ℝ) ^ ((d : ℝ) - κ / 2) ≤ (3 : ℝ) ^ (-(d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    have hd_pow_nat : ((d + 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ (d - 1) := by
      exact_mod_cast nat_succ_le_three_pow_pred hd2
    have hthree_split : (3 : ℝ) ^ (d - 1) * 3 = (3 : ℝ) ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have hd1_mul_inv : ((d : ℝ) + 1) * (3 : ℝ) ^ (-(d : ℝ)) ≤ 1 / 3 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      refine (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr ?_
      have hpos3 : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
      have hle_mul : ((d : ℝ) + 1) * 3 ≤ (3 : ℝ) ^ d := by
        calc ((d : ℝ) + 1) * 3 = ((d + 1 : ℕ) : ℝ) * 3 := by push_cast; ring
          _ ≤ (3 : ℝ) ^ (d - 1) * 3 := by gcongr
          _ = (3 : ℝ) ^ d := hthree_split
      calc ((d : ℝ) + 1) * ((3 : ℝ) ^ d)⁻¹ * 3
          = (((d : ℝ) + 1) * 3) * ((3 : ℝ) ^ d)⁻¹ := by ring
        _ ≤ (3 : ℝ) ^ d * ((3 : ℝ) ^ d)⁻¹ :=
            mul_le_mul_of_nonneg_right hle_mul (inv_nonneg.mpr hpos3.le)
        _ = 1 := mul_inv_cancel₀ hpos3.ne'
    have hκ_pos : 0 < κ := by linarith
    have hκ_lt : κ < 4 * ((d : ℝ) + 1) := by linarith
    have hterm2 : κ * ((3 : ℝ) ^ d * √M) ≤ 4 / 3 := by
      rw [hpow_prod]
      calc κ * (3 : ℝ) ^ ((d : ℝ) - κ / 2)
          ≤ κ * (3 : ℝ) ^ (-(d : ℝ)) := mul_le_mul_of_nonneg_left hrpow_le hκ_pos.le
        _ ≤ (4 * ((d : ℝ) + 1)) * (3 : ℝ) ^ (-(d : ℝ)) :=
            mul_le_mul_of_nonneg_right hκ_lt.le (by positivity)
        _ = 4 * (((d : ℝ) + 1) * (3 : ℝ) ^ (-(d : ℝ))) := by ring
        _ ≤ 4 * (1 / 3) := mul_le_mul_of_nonneg_left hd1_mul_inv (by norm_num)
        _ = 4 / 3 := by ring
    have hsum_coef : κ * (1 / ((d : ℝ) + 1) + (3 : ℝ) ^ d * √M) ≤ 8 := by
      linarith
    calc cubeVar f * Real.log (1 / M)
        ≤ ((1 / ((d : ℝ) + 1) + (3 : ℝ) ^ d * √M) * totalInf f) * Real.log (1 / M) :=
          mul_le_mul_of_nonneg_right
            (hf.cubeVar_le_div_add_three_pow_mul_sqrt_mul_totalInf hM d) hlog_nn
      _ = (κ * (1 / ((d : ℝ) + 1) + (3 : ℝ) ^ d * √M)) * (Real.log 3 * totalInf f) := by
          rw [hκ_log]; ring
      _ ≤ 8 * (Real.log 3 * totalInf f) :=
          mul_le_mul_of_nonneg_right hsum_coef
            (mul_nonneg hlog3_pos.le (totalInf_nonneg f))
      _ = 8 * Real.log 3 * totalInf f := by ring

/-- Inverse-logarithm convenience form of
`BooleanFunction.IsBoolValued.cubeVar_mul_log_one_div_le_totalInf`. -/
theorem IsBoolValued.cubeVar_mul_log_inv_le_totalInf {f : Ω[ι] → ℝ} (hf : IsBoolValued f)
    {M : ℝ} (hM0 : 0 < M) (hM1 : M ≤ 1) (hM : ∀ i : ι, coordInf i f ≤ M) :
    cubeVar f * Real.log M⁻¹ ≤ 8 * Real.log 3 * totalInf f := by
  simpa only [one_div] using hf.cubeVar_mul_log_one_div_le_totalInf hM0 hM1 hM

/-- Specialization of the KKL total-influence theorem to `M = maxCoordInf f` when
`0 < maxCoordInf f`. -/
theorem IsBoolValued.cubeVar_mul_log_one_div_maxCoordInf_le_totalInf {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) (hpos : 0 < maxCoordInf f) :
    cubeVar f * Real.log (1 / maxCoordInf f) ≤ 8 * Real.log 3 * totalInf f :=
  hf.cubeVar_mul_log_one_div_le_totalInf hpos hf.maxCoordInf_le_one
    (fun i ↦ coordInf_le_maxCoordInf i f)

/-- **Kahn–Kalai–Linial Influence Theorem (Maximal-Influence Form)**: on any nonempty finite index
type $\iota$, every Boolean-valued function $f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$ satisfies
$\frac{\mathrm{Var}(f)}{16\,\log 3}\,\frac{\log |\iota|}{|\iota|} \le
\max_{i \in \iota} \mathrm{Inf}_i(f)$. -/
theorem IsBoolValued.maxCoordInf_ge_kkl [Nonempty ι] {f : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    (cubeVar f / (16 * Real.log 3)) *
      (Real.log (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ)) ≤ maxCoordInf f := by
  have hn1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ‹Nonempty ι›
  rcases eq_or_lt_of_le hn1 with hn_eq1 | hn2
  · rw [← hn_eq1, Nat.cast_one, Real.log_one, zero_div, mul_zero]
    exact maxCoordInf_nonneg f
  · rcases eq_or_lt_of_le (cubeVar_nonneg f) with hvar0 | hvar_pos
    · rw [← hvar0, zero_div, zero_mul]
      exact maxCoordInf_nonneg f
    · have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast (zero_lt_one.trans hn2)
      have hn_gt1 : (1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hn2
      have hlog3_gt1 : 1 < Real.log 3 := one_lt_log_three
      have hlog3_pos : 0 < Real.log 3 := zero_lt_one.trans hlog3_gt1
      have hM_pos : 0 < maxCoordInf f := by
        have hpoinc : cubeVar f ≤ (Fintype.card ι : ℝ) * maxCoordInf f :=
          cubeVar_le_card_mul_maxCoordInf f
        exact pos_of_mul_pos_right (hvar_pos.trans_le hpoinc) hn_pos.le
      have hsqrtn_pos : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hlog_sqrt : Real.log (√(Fintype.card ι : ℝ)) = Real.log (Fintype.card ι : ℝ) / 2 :=
        Real.log_sqrt hn_pos.le
      rcases le_or_gt (1 / √(Fintype.card ι : ℝ)) (maxCoordInf f) with hlarge | hsmall
      · have hlog_n : Real.log (Fintype.card ι : ℝ) < 2 * √(Fintype.card ι : ℝ) := by
          have hsub := Real.log_le_sub_one_of_pos hsqrtn_pos
          linarith
        have hdiv_sqrt :
            1 / √(Fintype.card ι : ℝ) = √(Fintype.card ι : ℝ) / (Fintype.card ι : ℝ) := by
          rw [div_eq_div_iff hsqrtn_pos.ne' hn_pos.ne', one_mul, Real.mul_self_sqrt hn_pos.le]
        have hcoef : cubeVar f / (16 * Real.log 3) ≤ 1 / 2 := by
          have hvar1 : cubeVar f ≤ 1 := hf.cubeVar_le_one
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        calc (cubeVar f / (16 * Real.log 3)) *
              (Real.log (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ))
            ≤ (1 / 2) * (Real.log (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoef (div_nonneg (Real.log_pos hn_gt1).le hn_pos.le)
          _ ≤ (1 / 2) * ((2 * √(Fintype.card ι : ℝ)) / (Fintype.card ι : ℝ)) := by gcongr
          _ = 1 / √(Fintype.card ι : ℝ) := by rw [hdiv_sqrt]; ring
          _ ≤ maxCoordInf f := hlarge
      · have hinv_gt : √(Fintype.card ι : ℝ) < 1 / maxCoordInf f := by
          have h1 := one_div_lt_one_div_of_lt hM_pos hsmall
          rwa [one_div_one_div] at h1
        have hlog_half :
            (1 / 2 : ℝ) * Real.log (Fintype.card ι : ℝ) ≤ Real.log (1 / maxCoordInf f) := by
          have hlt_log := Real.log_lt_log hsqrtn_pos hinv_gt
          linarith
        have hkkl := hf.cubeVar_mul_log_one_div_maxCoordInf_le_totalInf hM_pos
        have htot : totalInf f ≤ (Fintype.card ι : ℝ) * maxCoordInf f :=
          totalInf_le_card_mul_maxCoordInf f
        have hchain : (1 / 2 : ℝ) * (cubeVar f * Real.log (Fintype.card ι : ℝ)) ≤
            maxCoordInf f * (8 * Real.log 3 * (Fintype.card ι : ℝ)) := by
          calc (1 / 2 : ℝ) * (cubeVar f * Real.log (Fintype.card ι : ℝ))
              = cubeVar f * ((1 / 2 : ℝ) * Real.log (Fintype.card ι : ℝ)) := by ring
            _ ≤ cubeVar f * Real.log (1 / maxCoordInf f) :=
                mul_le_mul_of_nonneg_left hlog_half hvar_pos.le
            _ ≤ 8 * Real.log 3 * totalInf f := hkkl
            _ ≤ 8 * Real.log 3 * ((Fintype.card ι : ℝ) * maxCoordInf f) :=
                mul_le_mul_of_nonneg_left htot (by positivity)
            _ = maxCoordInf f * (8 * Real.log 3 * (Fintype.card ι : ℝ)) := by ring
        have hden_pos : 0 < 8 * Real.log 3 * (Fintype.card ι : ℝ) := by positivity
        refine (le_of_eq ?_).trans ((div_le_iff₀ hden_pos).mpr hchain)
        field_simp [hlog3_pos.ne', hn_pos.ne']
        ring

/-- Cardinality-guarded form of `BooleanFunction.IsBoolValued.maxCoordInf_ge_kkl`: if
$1 \le |\iota|$, then
$\frac{\mathrm{Var}(f)}{16\,\log 3}\,\frac{\log |\iota|}{|\iota|} \le
\max_{i \in \iota} \mathrm{Inf}_i(f)$. -/
theorem IsBoolValued.maxCoordInf_ge_kkl_of_card_pos {f : Ω[ι] → ℝ} (hf : IsBoolValued f)
    (hcard : 1 ≤ Fintype.card ι) :
    (cubeVar f / (16 * Real.log 3)) *
      (Real.log (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ)) ≤ maxCoordInf f := by
  have : Nonempty ι := Fintype.card_pos_iff.mp hcard
  exact hf.maxCoordInf_ge_kkl

/-- **Kahn–Kalai–Linial Influence Theorem (Existential Coordinate Form)**: on any nonempty finite
index type $\iota$, every Boolean-valued function $f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$
admits a coordinate $i \in \iota$ such that
$\frac{\mathrm{Var}(f)}{16\,\log 3}\,\frac{\log |\iota|}{|\iota|} \le \mathrm{Inf}_i(f)$. -/
theorem IsBoolValued.exists_coordInf_ge_kkl [Nonempty ι] {f : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    ∃ i : ι,
      (cubeVar f / (16 * Real.log 3)) *
        (Real.log (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ)) ≤ coordInf i f := by
  obtain ⟨i, hi⟩ := exists_coordInf_eq_maxCoordInf f
  exact ⟨i, hi ▸ hf.maxCoordInf_ge_kkl⟩

/-- Cardinality-guarded existential form of the Kahn–Kalai–Linial theorem: if $1 \le |\iota|$,
there exists $i \in \iota$ such that
$\frac{\mathrm{Var}(f)}{16\,\log 3}\,\frac{\log |\iota|}{|\iota|} \le \mathrm{Inf}_i(f)$. -/
theorem IsBoolValued.exists_coordInf_ge_kkl_of_card_pos {f : Ω[ι] → ℝ} (hf : IsBoolValued f)
    (hcard : 1 ≤ Fintype.card ι) :
    ∃ i : ι,
      (cubeVar f / (16 * Real.log 3)) *
        (Real.log (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ)) ≤ coordInf i f := by
  have : Nonempty ι := Fintype.card_pos_iff.mp hcard
  exact hf.exists_coordInf_ge_kkl

/-- Balanced specialization of KKL: if $f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$ has zero
mean $\mathbb{E}[f] = 0$ on a nonempty finite index type $\iota$, then
$\frac{1}{16\,\log 3}\,\frac{\log |\iota|}{|\iota|} \le \max_{i \in \iota} \mathrm{Inf}_i(f)$. -/
theorem IsBoolValued.maxCoordInf_ge_kkl_of_cubeExpect_eq_zero [Nonempty ι] {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) (hbal : cubeExpect f = 0) :
    (1 / (16 * Real.log 3)) *
      (Real.log (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ)) ≤ maxCoordInf f := by
  have hvar1 : cubeVar f = 1 := by rw [hf.cubeVar_eq, hbal]; norm_num
  simpa only [hvar1] using hf.maxCoordInf_ge_kkl

/-- Existential balanced specialization of KKL: if $f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$
has zero mean $\mathbb{E}[f] = 0$ on a nonempty finite index type $\iota$, some coordinate
$i \in \iota$ satisfies
$\frac{1}{16\,\log 3}\,\frac{\log |\iota|}{|\iota|} \le \mathrm{Inf}_i(f)$. -/
theorem IsBoolValued.exists_coordInf_ge_kkl_of_cubeExpect_eq_zero [Nonempty ι] {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) (hbal : cubeExpect f = 0) :
    ∃ i : ι,
      (1 / (16 * Real.log 3)) *
        (Real.log (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ)) ≤ coordInf i f := by
  obtain ⟨i, hi⟩ := exists_coordInf_eq_maxCoordInf f
  exact ⟨i, hi ▸ hf.maxCoordInf_ge_kkl_of_cubeExpect_eq_zero hbal⟩

end KKL

/-! ### Two-Sided Minimax Rate on the Ben-Or–Linial Tribes Family -/

section TribesMinimax

/-- For every width $w \ge 1$, all coordinates of `BooleanFunction.tribesFun` $w$ share the same
influence, so `maxCoordInf (tribesFun w)` equals $2^{1 - w}(1 - 2^{-w})^{2^w - 1}$. -/
theorem maxCoordInf_tribesFun {w : ℕ} (hw : 1 ≤ w) :
    maxCoordInf (tribesFun w) = (2 : ℝ) ^ (1 - (w : ℤ)) * (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w - 1) := by
  have hne : Nonempty (TribesIdx w) := Fintype.card_pos_iff.mp (card_tribesIdx_pos hw)
  obtain ⟨rc, hrc⟩ := exists_coordInf_eq_maxCoordInf (tribesFun w)
  rw [← hrc, coordInf_tribesFun hw rc]

/-- KKL lower bound applied to `BooleanFunction.tribesFun` $w$ ($w \ge 1$): since
$\mathrm{Var}(\mathrm{Tribes}_w) \ge 3 / 4$, its maximal coordinate influence is at least
$\frac{3}{64\,\log 3}\,\frac{\log n_w}{n_w}$ where $n_w = |I_w| = w\,2^w$. -/
theorem maxCoordInf_tribesFun_kkl_lower {w : ℕ} (hw : 1 ≤ w) :
    (3 / (64 * Real.log 3)) *
      (Real.log (Fintype.card (TribesIdx w) : ℝ) / (Fintype.card (TribesIdx w) : ℝ)) ≤
      maxCoordInf (tribesFun w) := by
  have hne : Nonempty (TribesIdx w) := Fintype.card_pos_iff.mp (card_tribesIdx_pos hw)
  have hvar := three_fourths_le_cubeVar_tribesFun hw
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hn_gt1 : (1 : ℝ) < (Fintype.card (TribesIdx w) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le one_lt_two (two_le_card_tribesIdx hw)
  have hlog_nn :
      0 ≤ Real.log (Fintype.card (TribesIdx w) : ℝ) / (Fintype.card (TribesIdx w) : ℝ) :=
    div_nonneg (Real.log_pos hn_gt1).le (by positivity)
  have hcoef : 3 / (64 * Real.log 3) ≤ cubeVar (tribesFun w) / (16 * Real.log 3) := by
    rw [show (3 : ℝ) / (64 * Real.log 3) = ((3 : ℝ) / 4) / (16 * Real.log 3) by ring]
    exact div_le_div_of_nonneg_right hvar (by positivity)
  exact (mul_le_mul_of_nonneg_right hcoef hlog_nn).trans
    (isBoolValued_tribesFun w).maxCoordInf_ge_kkl

/-- Ben-Or–Linial upper bound on `maxCoordInf (tribesFun w)` for $w \ge 1$:
$\max_{(r, c)} \mathrm{Inf}_{(r, c)}(\mathrm{Tribes}_w) \le
\frac{2}{\log 2}\,\frac{\log n_w}{n_w}$. -/
theorem maxCoordInf_tribesFun_le_log_div_card {w : ℕ} (hw : 1 ≤ w) :
    maxCoordInf (tribesFun w) ≤
      (2 / Real.log 2) *
        (Real.log (Fintype.card (TribesIdx w) : ℝ) / (Fintype.card (TribesIdx w) : ℝ)) := by
  have hne : Nonempty (TribesIdx w) := Fintype.card_pos_iff.mp (card_tribesIdx_pos hw)
  exact maxCoordInf_le_iff_of_nonempty.mpr (coordInf_tribesFun_le_log_div_card hw)

/-- **Two-Sided KKL–Tribes Minimax Rate**: for every $w \ge 1$ ($n_w = w\,2^w \ge 2$), the
Ben-Or–Linial tribes function simultaneously obeys the KKL lower bound and matching logarithmic
upper bound:
$\frac{3}{64\,\log 3}\,\frac{\log n_w}{n_w} \le \max_{i} \mathrm{Inf}_i(\mathrm{Tribes}_w)
\le \frac{2}{\log 2}\,\frac{\log n_w}{n_w}$. -/
theorem tribesFun_maxCoordInf_sandwich {w : ℕ} (hw : 1 ≤ w) :
    (3 / (64 * Real.log 3)) *
        (Real.log (Fintype.card (TribesIdx w) : ℝ) / (Fintype.card (TribesIdx w) : ℝ)) ≤
      maxCoordInf (tribesFun w) ∧
      maxCoordInf (tribesFun w) ≤
        (2 / Real.log 2) *
          (Real.log (Fintype.card (TribesIdx w) : ℝ) / (Fintype.card (TribesIdx w) : ℝ)) :=
  ⟨maxCoordInf_tribesFun_kkl_lower hw, maxCoordInf_tribesFun_le_log_div_card hw⟩

end TribesMinimax

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Active KKL witness on `TribesIdx 1` ($n_1 = 2$): `tribesFun 1` is Boolean-valued with
variance $3 / 4 > 0$, strictly intermediate maximal coordinate influence $1 / 2 \in (0, 1)$, and
total influence $1$. -/
lemma exists_kkl_active_witness_tribes_one :
    ∃ f : Ω[TribesIdx 1] → ℝ,
      IsBoolValued f ∧ 0 < cubeVar f ∧ 0 < maxCoordInf f ∧ maxCoordInf f < 1 ∧
        cubeVar f * Real.log (1 / maxCoordInf f) ≤ 8 * Real.log 3 * totalInf f := by
  let f : Ω[TribesIdx 1] → ℝ := tribesFun 1
  have hf : IsBoolValued f := isBoolValued_tribesFun 1
  have hvar : (3 : ℝ) / 4 ≤ cubeVar f := three_fourths_le_cubeVar_tribesFun le_rfl
  have hmax : maxCoordInf f = 1 / 2 := by
    rw [maxCoordInf_tribesFun le_rfl]
    norm_num
  exact ⟨f, hf, by linarith, by linarith, by linarith,
    hf.cubeVar_mul_log_one_div_maxCoordInf_le_totalInf (by linarith)⟩

/-- Strict separation on `TribesIdx 2` ($n_2 = 8$): a coordinate dictator has maximal coordinate
influence $1$, whereas `tribesFun 2` has strictly smaller maximal coordinate influence
$27 / 128 < 1$ while retaining variance $\ge 3 / 4$. -/
lemma exists_dictator_vs_tribes_maxCoordInf_separation :
    ∃ d t : Ω[TribesIdx 2] → ℝ,
      IsBoolValued d ∧ IsBoolValued t ∧
        (3 : ℝ) / 4 ≤ cubeVar d ∧ (3 : ℝ) / 4 ≤ cubeVar t ∧
        maxCoordInf t < maxCoordInf d := by
  let i₀ : TribesIdx 2 := (⟨0, by decide⟩, ⟨0, by decide⟩)
  let d : Ω[TribesIdx 2] → ℝ := walshChar {i₀}
  let t : Ω[TribesIdx 2] → ℝ := tribesFun 2
  have hd_bool : IsBoolValued d := walshChar_eq_one_or_neg_one _
  have ht_bool : IsBoolValued t := isBoolValued_tribesFun 2
  have hd_var : cubeVar d = 1 := by
    rw [hd_bool.cubeVar_eq, cubeExpect_walshChar]
    simp
  have ht_var : (3 : ℝ) / 4 ≤ cubeVar t := three_fourths_le_cubeVar_tribesFun (by decide)
  have hd_inf0 : coordInf i₀ d = 1 := by
    rw [coordInf_eq_sum_fourierCoeff_sq,
      Finset.sum_eq_single ({i₀} : Finset (TribesIdx 2))
        (fun S _ hS ↦ by simp [d, fourierCoeff_walshChar, Ne.symm hS])
        (fun hm ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) hm)]
    simp [d, fourierCoeff_walshChar]
  have hd_max : maxCoordInf d = 1 :=
    le_antisymm hd_bool.maxCoordInf_le_one (hd_inf0 ▸ coordInf_le_maxCoordInf i₀ d)
  have ht_max : maxCoordInf t = 27 / 128 := by
    rw [maxCoordInf_tribesFun (by decide)]
    norm_num
  exact ⟨d, t, hd_bool, ht_bool, by linarith, ht_var, by linarith⟩

/-- Separation witness on `Fin 2 → Bool`: a coordinate dictator and the two-variable parity
character both have unit maximal influence `maxCoordInf = 1` and unit variance, whereas their total
influences separate (`totalInf = 1` vs `totalInf = 2`). -/
lemma exists_dictator_and_parity_totalInf_separation_fin_two :
    ∃ d p : Ω[Fin 2] → ℝ,
      IsBoolValued d ∧ IsBoolValued p ∧
        cubeExpect d = 0 ∧ cubeExpect p = 0 ∧
        maxCoordInf d = 1 ∧ maxCoordInf p = 1 ∧
        totalInf d = 1 ∧ totalInf p = 2 := by
  let d : Ω[Fin 2] → ℝ := walshChar {0}
  let p : Ω[Fin 2] → ℝ := walshChar Finset.univ
  have hd_bool : IsBoolValued d := walshChar_eq_one_or_neg_one _
  have hp_bool : IsBoolValued p := walshChar_eq_one_or_neg_one _
  have hd_exp : cubeExpect d = 0 := by simp [d, cubeExpect_walshChar]
  have hp_exp : cubeExpect p = 0 := by simp [p, cubeExpect_walshChar]
  have hd_inf0 : coordInf 0 d = 1 := by
    rw [coordInf_eq_sum_fourierCoeff_sq,
      Finset.sum_eq_single ({0} : Finset (Fin 2))
        (fun S _ hS ↦ by simp [d, fourierCoeff_walshChar, Ne.symm hS])
        (fun hm ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) hm)]
    simp [d, fourierCoeff_walshChar]
  have hd_max : maxCoordInf d = 1 :=
    le_antisymm hd_bool.maxCoordInf_le_one (hd_inf0 ▸ coordInf_le_maxCoordInf 0 d)
  have hp_inf0 : coordInf 0 p = 1 := by
    rw [coordInf_eq_sum_fourierCoeff_sq,
      Finset.sum_eq_single (Finset.univ : Finset (Fin 2))
        (fun S _ hS ↦ by simp [p, fourierCoeff_walshChar, Ne.symm hS])
        (fun hm ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) hm)]
    simp [p, fourierCoeff_walshChar]
  have hp_max : maxCoordInf p = 1 :=
    le_antisymm hp_bool.maxCoordInf_le_one (hp_inf0 ▸ coordInf_le_maxCoordInf 0 p)
  have hd_tot : totalInf d = 1 := by
    rw [totalInf_eq_sum_card_mul_fourierCoeff_sq,
      Finset.sum_eq_single ({0} : Finset (Fin 2))
        (fun S _ hS ↦ by simp [d, fourierCoeff_walshChar, Ne.symm hS])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [d, fourierCoeff_walshChar]
  have hp_tot : totalInf p = 2 := by
    rw [totalInf_eq_sum_card_mul_fourierCoeff_sq,
      Finset.sum_eq_single (Finset.univ : Finset (Fin 2))
        (fun S _ hS ↦ by simp [p, fourierCoeff_walshChar, Ne.symm hS])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [p, fourierCoeff_walshChar]
  exact ⟨d, p, hd_bool, hp_bool, hd_exp, hp_exp, hd_max, hp_max, hd_tot, hp_tot⟩

end Witnesses

end BooleanFunction
