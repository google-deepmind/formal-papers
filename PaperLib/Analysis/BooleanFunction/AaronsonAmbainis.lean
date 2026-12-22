module

public import PaperLib.Analysis.BooleanFunction.Influence
public import PaperLib.Computability.QuantumQuery.Basic
public import PaperLib.Computability.QueryComplexity.DecisionTree

import PaperLib.Analysis.BooleanFunction.BohnenblustHille

/-!
# Coordinate Restrictions, the Aaronson–Ambainis Conjecture, and Adaptive Simulation

Coordinate restrictions on finite Boolean hypercubes $(\mathrm{Fin}\,n \to \mathrm{Bool})$, the
adaptive decision-tree approximation theorem from maximal coordinate influence due to S. Aaronson
and A. Ambainis (*The need for structure in quantum speedups*, Theory of Computing 10(6), 133–166,
2014), the unconditional degree-$1$ variance-influence inequality, the polynomial degree bound for
quantum query acceptance probabilities due to R. Beals, H. Buhrman, R. Cleve, M. Mosca, and
R. de Wolf (*Quantum lower bounds by polynomials*, J. ACM 48(4), 778–797, 2001), and the
implication from the Aaronson–Ambainis conjecture to classical decision-tree simulation of
bounded-query quantum algorithms under standard Lean axioms.

## Main declarations

- `BooleanFunction.restrictCoord`, `BooleanFunction.restrictCoord_def`,
  `BooleanFunction.restrictCoord_apply`, `BooleanFunction.abs_restrictCoord_le`,
  `BooleanFunction.cubeExpect_restrictCoord_avg`, `BooleanFunction.fourierCoeff_restrictCoord`,
  `BooleanFunction.HasFourierDegreeLE.restrictCoord`,
  `BooleanFunction.totalInf_restrictCoord_avg`,
  `BooleanFunction.HasFourierDegreeLE.totalInf_le_mul_cubeVar`: coordinate restrictions
  $f|_{x_i = b}$ on $\Omega_{n+1}$ and their expectation, Walsh–Fourier, degree, and influence
  identities.
- `BooleanFunction.IsRestrictionClosed`, `BooleanFunction.isRestrictionClosed_def`,
  `BooleanFunction.isRestrictionClosed_iff`,
  `BooleanFunction.exists_dtree_approx_of_maxCoordInf_ge`: restriction-closed function families and
  the Aaronson–Ambainis adaptive decision-tree approximation theorem.
- `BooleanFunction.AaronsonAmbainisConjecture`, `BooleanFunction.aaronsonAmbainisConjecture_def`,
  `BooleanFunction.aaronsonAmbainisConjecture_iff`,
  `BooleanFunction.aaronsonAmbainisConjecture_iff_exists_coord`,
  `BooleanFunction.HasFourierDegreeLE.cubeVar_sq_le_maxCoordInf`: the Aaronson–Ambainis maximal
  influence conjecture, its nonempty-coordinate attainment reformulation, and the unconditional
  degree-$1$ bound $\mathrm{Var}[p]^2 \le \max_i \mathrm{Inf}_i(p)$.
- `QuantumQuery.QuantumAlgorithm.hasFourierDegreeLE_prob`, `QuantumQuery.SimulationConjecture`,
  `QuantumQuery.simulationConjecture_def`, `QuantumQuery.simulationConjecture_iff`,
  `BooleanFunction.AaronsonAmbainisConjecture.imp_simulationConjecture`: the degree-$2T$ bound on
  quantum query acceptance probabilities, the classical decision-tree simulation conjecture for
  quantum query algorithms, and the deduction of simulation from the Aaronson–Ambainis conjecture.

## References

* Francisco Escudero Gutiérrez, Miquel Saucedo, Carlos Palazuelos, *Optimal inequalities for
  completely bounded polynomials and the limitations of quantum query algorithms*,
  arXiv:2609.05201 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true)
local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Coordinate Restrictions on Boolean Hypercubes -/

/-- Coordinate restriction $f|_{x_i = b} : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$
obtained by fixing coordinate $i \in \mathrm{Fin}(n + 1)$ to $b \in \mathrm{Bool}$ via
`Fin.insertNth`. -/
def restrictCoord {n : ℕ} (i : Fin (n + 1)) (b : Bool)
    (f : Ω[Fin (n + 1)] → ℝ) : Ω[Fin n] → ℝ :=
  fun y ↦ f (i.insertNth b y)

/-- Definitional formula for `BooleanFunction.restrictCoord`. -/
theorem restrictCoord_def {n : ℕ} (i : Fin (n + 1)) (b : Bool)
    (f : Ω[Fin (n + 1)] → ℝ) :
    restrictCoord i b f = fun y ↦ f (i.insertNth b y) := by
  rfl

/-- Pointwise evaluation of `BooleanFunction.restrictCoord`. -/
@[simp, grind =]
theorem restrictCoord_apply {n : ℕ} (i : Fin (n + 1)) (b : Bool)
    (f : Ω[Fin (n + 1)] → ℝ) (y : Ω[Fin n]) :
    restrictCoord i b f y = f (i.insertNth b y) := by
  rfl

/-- Uniform pointwise magnitude bounds are preserved under `BooleanFunction.restrictCoord`. -/
theorem abs_restrictCoord_le {n : ℕ} {i : Fin (n + 1)} {b : Bool}
    {f : Ω[Fin (n + 1)] → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) (y : Ω[Fin n]) :
    |restrictCoord i b f y| ≤ M :=
  hf (i.insertNth b y)

private lemma univ_boolCube_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (@Finset.univ Ω[ι] instFintypeBoolCube) = (@Finset.univ Ω[ι] Pi.instFintype) := by
  ext x
  simp [@Finset.mem_univ _ Pi.instFintype]

private lemma cubeExpect_fin_eq {m : ℕ} (g : Ω[Fin m] → ℝ) :
    cubeExpect g = (∑ x : Ω[Fin m], g x) / (2 : ℝ) ^ m := by
  rw [cubeExpect_def, Fintype.card_fin, univ_boolCube_eq_pi]

/-- Averaging the uniform expectations of the two subcube restrictions $f|_{x_i = \mathrm{false}}$
and $f|_{x_i = \mathrm{true}}$ recovers $\mathbb{E}[f]$. -/
theorem cubeExpect_restrictCoord_avg {n : ℕ} (i : Fin (n + 1))
    (f : Ω[Fin (n + 1)] → ℝ) :
    (cubeExpect (restrictCoord i false f) + cubeExpect (restrictCoord i true f)) / 2 =
      cubeExpect f := by
  rw [cubeExpect_fin_eq, cubeExpect_fin_eq, cubeExpect_fin_eq]
  let e : Bool × Ω[Fin n] ≃ Ω[Fin (n + 1)] :=
    { toFun := fun p ↦ i.insertNth p.1 p.2
      invFun := fun x ↦ (x i, fun j ↦ x (i.succAbove j))
      left_inv := fun ⟨b, y⟩ ↦ by ext <;> simp
      right_inv := fun x ↦ by
        ext k
        exact i.succAboveCases (by simp) (fun j ↦ by simp) k }
  have hsum : ∑ x : Ω[Fin (n + 1)], f x =
      (∑ y : Ω[Fin n], f (i.insertNth false y)) +
        ∑ y : Ω[Fin n], f (i.insertNth true y) := by
    rw [← e.sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp [e]
    ring
  rw [hsum, pow_succ]
  simp only [restrictCoord_apply]
  ring

private lemma walshChar_map_succAbove_insertNth {n : ℕ} (i : Fin (n + 1)) (b : Bool)
    (S : Finset (Fin n)) (y : Ω[Fin n]) :
    walshChar (S.map ⟨i.succAbove, Fin.succAbove_right_injective⟩) (i.insertNth b y) =
      walshChar S y := by
  rw [walshChar_def, walshChar_def, Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

private lemma notMem_map_succAbove {n : ℕ} (i : Fin (n + 1)) (S : Finset (Fin n)) :
    i ∉ S.map ⟨i.succAbove, Fin.succAbove_right_injective⟩ := by
  simp [Fin.succAbove_ne]

/-- Walsh–Fourier coefficient formula for a coordinate restriction $f|_{x_i = b}$: each Fourier
coefficient at $S \subseteq \mathrm{Fin}\,n$ combines the coefficients of $f$ at $\iota_i(S)$ and
$\iota_i(S) \cup \{i\}$. -/
theorem fourierCoeff_restrictCoord {n : ℕ} (i : Fin (n + 1)) (b : Bool)
    (f : Ω[Fin (n + 1)] → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (restrictCoord i b f) S =
      fourierCoeff f (S.map ⟨i.succAbove, Fin.succAbove_right_injective⟩) +
        σ b * fourierCoeff f
          (insert i (S.map ⟨i.succAbove, Fin.succAbove_right_injective⟩)) := by
  set S' : Finset (Fin (n + 1)) := S.map ⟨i.succAbove, Fin.succAbove_right_injective⟩
  have hi : i ∉ S' := notMem_map_succAbove i S
  have hS' : fourierCoeff f S' =
      (fourierCoeff (restrictCoord i false f) S +
        fourierCoeff (restrictCoord i true f) S) / 2 := by
    rw [fourierCoeff_def, cubeInner_def, ← cubeExpect_restrictCoord_avg i]
    congr 1
    congr 1 <;>
    · rw [fourierCoeff_def, cubeInner_def]
      refine congrArg cubeExpect (funext fun y ↦ ?_)
      simp [S', walshChar_map_succAbove_insertNth]
  have hins : fourierCoeff f (insert i S') =
      (fourierCoeff (restrictCoord i false f) S -
        fourierCoeff (restrictCoord i true f) S) / 2 := by
    rw [fourierCoeff_def, cubeInner_def, ← cubeExpect_restrictCoord_avg i]
    have hfalse : restrictCoord i false (fun x ↦ f x * walshChar (insert i S') x) =
        fun y ↦ restrictCoord i false f y * walshChar S y := by
      ext y
      rw [restrictCoord_apply, restrictCoord_apply, walshChar_insert hi,
        Fin.insertNth_apply_same, boolSign_false, one_mul, walshChar_map_succAbove_insertNth]
    have htrue : restrictCoord i true (fun x ↦ f x * walshChar (insert i S') x) =
        fun y ↦ -(restrictCoord i true f y * walshChar S y) := by
      ext y
      rw [restrictCoord_apply, restrictCoord_apply, walshChar_insert hi,
        Fin.insertNth_apply_same, boolSign_true, walshChar_map_succAbove_insertNth]
      ring
    rw [hfalse, htrue, cubeExpect_neg, ← cubeInner_def, ← fourierCoeff_def,
      ← cubeInner_def, ← fourierCoeff_def]
    ring
  rw [hS', hins]
  cases b
  · rw [boolSign_false]; ring
  · rw [boolSign_true]; ring

/-- Coordinate restriction does not increase Walsh–Fourier degree. -/
theorem HasFourierDegreeLE.restrictCoord {n d : ℕ} {f : Ω[Fin (n + 1)] → ℝ}
    (hf : HasFourierDegreeLE d f) (i : Fin (n + 1)) (b : Bool) :
    HasFourierDegreeLE d (BooleanFunction.restrictCoord i b f) := by
  rw [hasFourierDegreeLE_iff] at hf ⊢
  intro S hS
  rw [fourierCoeff_restrictCoord]
  set S' : Finset (Fin (n + 1)) := S.map ⟨i.succAbove, Fin.succAbove_right_injective⟩
  have hcard1 : d < S'.card := by simpa [S'] using hS
  have hcard2 : d < (insert i S').card :=
    hcard1.trans_le (Finset.card_le_card (Finset.subset_insert i S'))
  rw [hf S' hcard1, hf (insert i S') hcard2]
  ring

private lemma update_insertNth_succAbove {n : ℕ} (i : Fin (n + 1)) (b c : Bool)
    (y : Fin n → Bool) (j : Fin n) :
    Function.update (i.insertNth b y) (i.succAbove j) c =
      i.insertNth (α := fun _ ↦ Bool) b (Function.update y j c) := by
  ext k
  refine i.succAboveCases ?_ ?_ k
  · rw [Function.update_of_ne (Fin.succAbove_ne i j).symm, Fin.insertNth_apply_same,
      Fin.insertNth_apply_same]
  · intro j'
    simp [Function.update_apply, i.succAbove_right_injective.eq_iff]

private lemma coordInf_restrictCoord_avg {n : ℕ} (i : Fin (n + 1)) (j : Fin n)
    (f : Ω[Fin (n + 1)] → ℝ) :
    (coordInf j (restrictCoord i false f) + coordInf j (restrictCoord i true f)) / 2 =
      coordInf (i.succAbove j) f := by
  rw [coordInf_def, coordInf_def, coordInf_def, ← cubeExpect_restrictCoord_avg i]
  congr 1
  congr 1 <;>
  · refine congrArg cubeExpect (funext fun y ↦ ?_)
    rw [restrictCoord_apply, coordDiff_apply, coordDiff_apply,
      update_insertNth_succAbove, update_insertNth_succAbove]
    rfl

/-- Averaging the total influences of $f|_{x_i = \mathrm{false}}$ and $f|_{x_i = \mathrm{true}}$
drops the total influence of $f$ by the coordinate influence $\mathrm{Inf}_i(f)$. -/
theorem totalInf_restrictCoord_avg {n : ℕ} (i : Fin (n + 1))
    (f : Ω[Fin (n + 1)] → ℝ) :
    (totalInf (restrictCoord i false f) + totalInf (restrictCoord i true f)) / 2 =
      totalInf f - coordInf i f := by
  rw [totalInf_def, totalInf_def, totalInf_def, Fin.sum_univ_succAbove _ i,
    ← Finset.sum_add_distrib, Finset.sum_div]
  have hsum : ∑ j : Fin n,
        (coordInf j (restrictCoord i false f) + coordInf j (restrictCoord i true f)) / 2 =
      ∑ j : Fin n, coordInf (i.succAbove j) f :=
    Finset.sum_congr rfl fun j _ ↦ coordInf_restrictCoord_avg i j f
  linarith

/-- Any function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ of Walsh–Fourier degree at most $d$
satisfies $\mathrm{Inf}(f) \le d\,\mathrm{Var}[f]$. -/
theorem HasFourierDegreeLE.totalInf_le_mul_cubeVar {ι : Type*} [Fintype ι] {d : ℕ}
    {f : Ω[ι] → ℝ} (hf : HasFourierDegreeLE d f) :
    totalInf f ≤ (d : ℝ) * cubeVar f := by
  rw [hasFourierDegreeLE_iff] at hf
  rw [totalInf_eq_sum_card_mul_fourierCoeff_sq, cubeVar_eq_sum_fourierCoeff_sq,
    Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  split_ifs with hne
  · by_cases hle : S.card ≤ d
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (sq_nonneg _)
    · rw [hf S (lt_of_not_ge hle)]
      simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-! ### Aaronson–Ambainis Adaptive Decision-Tree Simulation -/

/-- A graded family $P = (P_n)_{n \in \mathbb{N}}$ of functions on Boolean hypercubes is
*restriction-closed* if fixing any coordinate of a member of $P_{n+1}$ yields a member of $P_n$. -/
def IsRestrictionClosed (P : ∀ n : ℕ, Set (Ω[Fin n] → ℝ)) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃f : Ω[Fin (n + 1)] → ℝ⦄, f ∈ P (n + 1) →
    ∀ (i : Fin (n + 1)) (b : Bool), restrictCoord i b f ∈ P n

/-- Definitional formula for `BooleanFunction.IsRestrictionClosed`. -/
theorem isRestrictionClosed_def (P : ∀ n : ℕ, Set (Ω[Fin n] → ℝ)) :
    IsRestrictionClosed P =
      (∀ ⦃n : ℕ⦄ ⦃f : Ω[Fin (n + 1)] → ℝ⦄, f ∈ P (n + 1) →
        ∀ (i : Fin (n + 1)) (b : Bool), restrictCoord i b f ∈ P n) := by
  rfl

/-- Unfolding characterization of `BooleanFunction.IsRestrictionClosed`. -/
theorem isRestrictionClosed_iff {P : ∀ n : ℕ, Set (Ω[Fin n] → ℝ)} :
    IsRestrictionClosed P ↔
      ∀ ⦃n : ℕ⦄ ⦃f : Ω[Fin (n + 1)] → ℝ⦄, f ∈ P (n + 1) →
        ∀ (i : Fin (n + 1)) (b : Bool), restrictCoord i b f ∈ P n := by
  rfl

private def dtreeMapIdx {I I' A O : Type*} (g : I → I') :
    QueryComplexity.DTree I A O → QueryComplexity.DTree I' A O
  | .leaf o => .leaf o
  | .node i k => .node (g i) (fun a ↦ dtreeMapIdx g (k a))

private lemma depth_dtreeMapIdx {I I' A O : Type*} [Fintype A] (g : I → I')
    (T : QueryComplexity.DTree I A O) :
    (dtreeMapIdx g T).depth = T.depth := by
  induction T with
  | leaf o => rfl
  | node i k ih => simp [dtreeMapIdx, ih]

private lemma eval_dtreeMapIdx {I I' A O : Type*} (g : I → I')
    (T : QueryComplexity.DTree I A O) (x : I' → A) :
    (dtreeMapIdx g T).eval x = T.eval (x ∘ g) := by
  induction T with
  | leaf o => rfl
  | node i k ih => simp [dtreeMapIdx, ih, Function.comp_apply]

private noncomputable def maxInfCoord {m : ℕ} (p : Ω[Fin (m + 1)] → ℝ) : Fin (m + 1) :=
  (exists_coordInf_eq_maxCoordInf p).choose

private lemma coordInf_maxInfCoord {m : ℕ} (p : Ω[Fin (m + 1)] → ℝ) :
    coordInf (maxInfCoord p) p = maxCoordInf p :=
  (exists_coordInf_eq_maxCoordInf p).choose_spec

private noncomputable def simTree (θ : ℝ) :
    ℕ → ∀ {n : ℕ}, (Ω[Fin n] → ℝ) → QueryComplexity.DTree (Fin n) Bool ℝ
  | 0, _, p => .leaf (cubeExpect p)
  | _ + 1, 0, p => .leaf (cubeExpect p)
  | k + 1, _ + 1, p => by
    classical
    exact if cubeVar p ≤ θ then
      .leaf (cubeExpect p)
    else
      let i := maxInfCoord p
      .node i (fun b ↦ dtreeMapIdx i.succAbove (simTree θ k (restrictCoord i b p)))

private noncomputable def remInf (θ : ℝ) :
    ℕ → ∀ {n : ℕ}, (Ω[Fin n] → ℝ) → Ω[Fin n] → ℝ
  | 0, _, p, _ => totalInf p
  | _ + 1, 0, p, _ => totalInf p
  | k + 1, _ + 1, p, x => by
    classical
    exact if cubeVar p ≤ θ then
      totalInf p
    else
      let i := maxInfCoord p
      remInf θ k (restrictCoord i (x i) p) (x ∘ i.succAbove)

private noncomputable def badInd (θ : ℝ) :
    ℕ → ∀ {n : ℕ}, (Ω[Fin n] → ℝ) → Ω[Fin n] → ℝ
  | 0, _, p, _ => by classical exact if cubeVar p ≤ θ then 0 else 1
  | _ + 1, 0, p, _ => by classical exact if cubeVar p ≤ θ then 0 else 1
  | k + 1, _ + 1, p, x => by
    classical
    exact if cubeVar p ≤ θ then
      0
    else
      let i := maxInfCoord p
      badInd θ k (restrictCoord i (x i) p) (x ∘ i.succAbove)

private lemma depth_simTree_le (θ : ℝ) :
    ∀ (k : ℕ) {n : ℕ} (p : Ω[Fin n] → ℝ), (simTree θ k p).depth ≤ k
  | 0, _, _ => by simp [simTree]
  | k + 1, 0, _ => by simp [simTree]
  | k + 1, m + 1, p => by
    classical
    dsimp [simTree]
    split_ifs with hvar
    · simp
    · rw [QueryComplexity.DTree.depth_node]
      have hsup : (Finset.univ.sup fun b : Bool ↦
          (dtreeMapIdx (maxInfCoord p).succAbove
            (simTree θ k (restrictCoord (maxInfCoord p) b p))).depth) ≤ k := by
        refine Finset.sup_le fun b _ ↦ ?_
        rw [depth_dtreeMapIdx]
        exact depth_simTree_le θ k (restrictCoord (maxInfCoord p) b p)
      omega

private lemma remInf_nonneg (θ : ℝ) :
    ∀ (k : ℕ) {n : ℕ} (p : Ω[Fin n] → ℝ) (x : Ω[Fin n]), 0 ≤ remInf θ k p x
  | 0, _, p, _ => totalInf_nonneg p
  | _ + 1, 0, p, _ => totalInf_nonneg p
  | k + 1, _ + 1, p, x => by
    classical
    dsimp [remInf]
    split_ifs
    · exact totalInf_nonneg p
    · exact remInf_nonneg θ k _ _

private lemma badInd_bounds (θ : ℝ) :
    ∀ (k : ℕ) {n : ℕ} (p : Ω[Fin n] → ℝ) (x : Ω[Fin n]),
      0 ≤ badInd θ k p x ∧ badInd θ k p x ≤ 1
  | 0, _, p, _ => by classical dsimp [badInd]; split_ifs <;> norm_num
  | _ + 1, 0, p, _ => by classical dsimp [badInd]; split_ifs <;> norm_num
  | k + 1, _ + 1, p, x => by
    classical
    dsimp [badInd]
    split_ifs
    · norm_num
    · exact badInd_bounds θ k _ _

private lemma cubeVar_fin_zero (p : Ω[Fin 0] → ℝ) : cubeVar p = 0 := by
  have hconst : p = fun _ ↦ p Fin.elim0 := funext fun x ↦ congrArg p (funext fun i ↦ i.elim0)
  rw [hconst, cubeVar_const]

private lemma chebyshev_leaf_err {n : ℕ} (p : Ω[Fin n] → ℝ) {ε : ℝ} (hε : 0 < ε) :
    cubeExpect (fun x ↦ by classical exact if |cubeExpect p - p x| ≤ ε then (0 : ℝ) else 1) ≤
      cubeVar p / ε ^ 2 := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hpt : ∀ x : Ω[Fin n],
      (by classical exact if |cubeExpect p - p x| ≤ ε then (0 : ℝ) else 1) ≤
        (1 / ε ^ 2) * (p x - cubeExpect p) ^ 2 := by
    intro x
    classical
    split_ifs with hle
    · positivity
    · have hgt : ε < |p x - cubeExpect p| := by
        rw [abs_sub_comm]
        exact lt_of_not_ge hle
      have hsq : ε ^ 2 ≤ (p x - cubeExpect p) ^ 2 := by
        have := pow_le_pow_left₀ hε.le hgt.le 2
        simpa [sq_abs] using this
      rw [one_div_mul_eq_div]
      exact (one_le_div hε2).mpr hsq
  calc cubeExpect (fun x ↦ by classical exact if |cubeExpect p - p x| ≤ ε then (0 : ℝ) else 1)
      ≤ cubeExpect (fun x ↦ (1 / ε ^ 2) * (p x - cubeExpect p) ^ 2) := cubeExpect_mono hpt
    _ = (1 / ε ^ 2) * cubeVar p := by rw [cubeExpect_smul, cubeVar_def]
    _ = cubeVar p / ε ^ 2 := one_div_mul_eq_div (ε ^ 2) (cubeVar p)

private lemma simTree_err_le_badInd_add {θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 < ε) :
    ∀ (k : ℕ) {n : ℕ} (p : Ω[Fin n] → ℝ),
      cubeExpect (fun x ↦ by
        classical exact if |(simTree θ k p).eval x - p x| ≤ ε then (0 : ℝ) else 1) ≤
        cubeExpect (badInd θ k p) + θ / ε ^ 2
  | 0, n, p => by
    classical
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    by_cases hvar : cubeVar p ≤ θ
    · have hbad : badInd θ 0 p = fun _ ↦ 0 := by ext x; simp [badInd, hvar]
      rw [hbad, cubeExpect_const, zero_add]
      exact (chebyshev_leaf_err p hε).trans (div_le_div_of_nonneg_right hvar hε2)
    · have hbad : badInd θ 0 p = fun _ ↦ 1 := by ext x; simp [badInd, hvar]
      rw [hbad, cubeExpect_const]
      have herr : cubeExpect (fun x ↦
          if |(simTree θ 0 p).eval x - p x| ≤ ε then (0 : ℝ) else 1) ≤ 1 := by
        refine (cubeExpect_mono fun x ↦ ?_).trans_eq (cubeExpect_const 1)
        split_ifs <;> norm_num
      linarith [div_nonneg hθ hε2]
  | k + 1, 0, p => by
    classical
    have hvar : cubeVar p ≤ θ := (cubeVar_fin_zero p).trans_le hθ
    have hbad : badInd θ (k + 1) p = fun _ ↦ 0 := by ext x; simp [badInd, hvar]
    rw [hbad, cubeExpect_const, zero_add]
    exact (chebyshev_leaf_err p hε).trans (div_le_div_of_nonneg_right hvar (sq_nonneg ε))
  | k + 1, m + 1, p => by
    classical
    by_cases hvar : cubeVar p ≤ θ
    · have hbad : badInd θ (k + 1) p = fun _ ↦ 0 := by ext x; simp [badInd, hvar]
      have heval : ∀ x, (simTree θ (k + 1) p).eval x = cubeExpect p := fun x ↦ by
        simp [simTree, hvar]
      rw [hbad, cubeExpect_const, zero_add]
      simp_rw [heval]
      exact (chebyshev_leaf_err p hε).trans (div_le_div_of_nonneg_right hvar (sq_nonneg ε))
    · let i := maxInfCoord p
      let errFun : Ω[Fin (m + 1)] → ℝ := fun x ↦
        if |(simTree θ (k + 1) p).eval x - p x| ≤ ε then 0 else 1
      have hrest_err : ∀ b : Bool, restrictCoord i b errFun =
          fun y ↦ if |(simTree θ k (restrictCoord i b p)).eval y -
            restrictCoord i b p y| ≤ ε then (0 : ℝ) else 1 := by
        intro b
        ext y
        have hev : (simTree θ (k + 1) p).eval (i.insertNth b y) =
            (simTree θ k (restrictCoord i b p)).eval y := by
          simp [simTree, hvar, i, eval_dtreeMapIdx]
        simp [errFun, restrictCoord_apply, hev]
      have hrest_bad : ∀ b : Bool, restrictCoord i b (badInd θ (k + 1) p) =
          badInd θ k (restrictCoord i b p) := by
        intro b
        ext y
        simp [badInd, hvar, i, restrictCoord_apply]
      change cubeExpect errFun ≤ cubeExpect (badInd θ (k + 1) p) + θ / ε ^ 2
      rw [← cubeExpect_restrictCoord_avg i errFun,
        ← cubeExpect_restrictCoord_avg i (badInd θ (k + 1) p),
        hrest_err false, hrest_err true, hrest_bad false, hrest_bad true]
      linarith [simTree_err_le_badInd_add hθ hε k (restrictCoord i false p),
        simTree_err_le_badInd_add hθ hε k (restrictCoord i true p)]

private lemma hasFourierDegreeLE_min_card {m d : ℕ} {q : Ω[Fin m] → ℝ}
    (hq : HasFourierDegreeLE d q) :
    HasFourierDegreeLE (min d m) q := by
  rw [hasFourierDegreeLE_iff] at hq ⊢
  intro S hS
  have hcard : S.card ≤ m := by
    simpa using Finset.card_le_univ S
  exact hq S (by omega)

private lemma remInf_add_badInd_le_totalInf
    {P : ∀ n : ℕ, Set (Ω[Fin n] → ℝ)} (hclosed : IsRestrictionClosed P)
    {w : ℕ → ℝ → ℝ}
    (hw_deg : ∀ ⦃d₁ d₂ : ℕ⦄ ⦃v : ℝ⦄, d₁ ≤ d₂ → 0 ≤ v → w d₂ v ≤ w d₁ v)
    (hw_var : ∀ ⦃d : ℕ⦄ ⦃v₁ v₂ : ℝ⦄, 0 ≤ v₁ → v₁ ≤ v₂ → w d v₁ ≤ w d v₂)
    (hw_inf : ∀ ⦃n d : ℕ⦄ ⦃q : Ω[Fin n] → ℝ⦄,
      q ∈ P n → HasFourierDegreeLE d q → w d (cubeVar q) ≤ maxCoordInf q)
    {d : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) (hw_pos : 0 < w d θ) :
    ∀ (k : ℕ) {n : ℕ} {p : Ω[Fin n] → ℝ},
      p ∈ P n → HasFourierDegreeLE d p →
      cubeExpect (remInf θ k p) + (k : ℝ) * w d θ * cubeExpect (badInd θ k p) ≤ totalInf p
  | 0, _, p, _, _ => by
    have hrem : remInf θ 0 p = fun _ ↦ totalInf p := rfl
    rw [hrem, cubeExpect_const]
    simp
  | k + 1, 0, p, _, _ => by
    classical
    have hvar : cubeVar p ≤ θ := (cubeVar_fin_zero p).trans_le hθ
    have hrem : remInf θ (k + 1) p = fun _ ↦ totalInf p := rfl
    have hbad : badInd θ (k + 1) p = fun _ ↦ 0 := by ext x; simp [badInd, hvar]
    rw [hrem, hbad, cubeExpect_const, cubeExpect_const]
    ring_nf
    exact le_rfl
  | k + 1, m + 1, p, hp, hdeg => by
    classical
    by_cases hvar : cubeVar p ≤ θ
    · have hrem : remInf θ (k + 1) p = fun _ ↦ totalInf p := by ext x; simp [remInf, hvar]
      have hbad : badInd θ (k + 1) p = fun _ ↦ 0 := by ext x; simp [badInd, hvar]
      rw [hrem, hbad, cubeExpect_const, cubeExpect_const]
      ring_nf
      exact le_rfl
    · have hgt : θ < cubeVar p := lt_of_not_ge hvar
      let i := maxInfCoord p
      have hrest_rem : ∀ b : Bool, restrictCoord i b (remInf θ (k + 1) p) =
          remInf θ k (restrictCoord i b p) := by
        intro b; ext y; simp [remInf, hvar, i, restrictCoord_apply]
      have hrest_bad : ∀ b : Bool, restrictCoord i b (badInd θ (k + 1) p) =
          badInd θ k (restrictCoord i b p) := by
        intro b; ext y; simp [badInd, hvar, i, restrictCoord_apply]
      have ih_false := remInf_add_badInd_le_totalInf hclosed hw_deg hw_var hw_inf hθ hw_pos k
        (hclosed hp i false) (hdeg.restrictCoord i false)
      have ih_true := remInf_add_badInd_le_totalInf hclosed hw_deg hw_var hw_inf hθ hw_pos k
        (hclosed hp i true) (hdeg.restrictCoord i true)
      rw [← cubeExpect_restrictCoord_avg i (remInf θ (k + 1) p),
        ← cubeExpect_restrictCoord_avg i (badInd θ (k + 1) p),
        hrest_rem false, hrest_rem true, hrest_bad false, hrest_bad true]
      have havg_inf := totalInf_restrictCoord_avg i p
      have hcoord : coordInf i p = maxCoordInf p := coordInf_maxInfCoord p
      have hγ_le : w d θ ≤ maxCoordInf p := by
        calc w d θ ≤ w d (cubeVar p) := hw_var hθ hgt.le
          _ ≤ w (min d (m + 1)) (cubeVar p) :=
            hw_deg (Nat.min_le_left d (m + 1)) (cubeVar_nonneg p)
          _ ≤ maxCoordInf p := hw_inf hp (hasFourierDegreeLE_min_card hdeg)
      have hbad_le_one :
          (cubeExpect (badInd θ k (restrictCoord i false p)) +
            cubeExpect (badInd θ k (restrictCoord i true p))) / 2 ≤ 1 := by
        have hb0 : cubeExpect (badInd θ k (restrictCoord i false p)) ≤ 1 :=
          (cubeExpect_mono fun y ↦ (badInd_bounds θ k _ y).2).trans_eq (cubeExpect_const 1)
        have hb1 : cubeExpect (badInd θ k (restrictCoord i true p)) ≤ 1 :=
          (cubeExpect_mono fun y ↦ (badInd_bounds θ k _ y).2).trans_eq (cubeExpect_const 1)
        linarith
      have hmul_le : w d θ *
          ((cubeExpect (badInd θ k (restrictCoord i false p)) +
            cubeExpect (badInd θ k (restrictCoord i true p))) / 2) ≤ maxCoordInf p :=
        (mul_le_of_le_one_right hw_pos.le hbad_le_one).trans hγ_le
      push_cast
      linarith

private lemma cubeVar_le_one_of_abs_le_one {ι : Type*} [Fintype ι] {p : Ω[ι] → ℝ}
    (hp : ∀ x, |p x| ≤ 1) : cubeVar p ≤ 1 := by
  rw [cubeVar_eq_sub]
  have hsq : cubeExpect (fun x ↦ p x ^ 2) ≤ 1 := by
    refine (cubeExpect_mono fun x ↦ ?_).trans_eq (cubeExpect_const 1)
    have := pow_le_pow_left₀ (abs_nonneg (p x)) (hp x) 2
    simpa [sq_abs] using this
  linarith [sq_nonneg (cubeExpect p)]

private lemma maxCoordInf_le_one_of_abs_le_one {ι : Type*} [Fintype ι] {p : Ω[ι] → ℝ}
    (hp : ∀ x, |p x| ≤ 1) : maxCoordInf p ≤ 1 := by
  refine (maxCoordInf_le_iff zero_le_one).mpr fun i ↦ ?_
  rw [coordInf_def]
  refine (cubeExpect_mono fun x ↦ ?_).trans_eq (cubeExpect_const 1)
  classical
  rw [coordDiff_apply]
  have h1 := hp (Function.update x i false)
  have h2 := hp (Function.update x i true)
  have habs : |(p (Function.update x i false) - p (Function.update x i true)) / 2| ≤ 1 := by
    rw [abs_div, abs_two]
    have htri := abs_sub (p (Function.update x i false)) (p (Function.update x i true))
    linarith
  have := pow_le_pow_left₀ (abs_nonneg _) habs 2
  simpa [sq_abs] using this

/-- **Aaronson–Ambainis adaptive simulation theorem**: for any restriction-closed family $P$ of
functions bounded in $[-1, 1]$ satisfying a monotone variance-degree lower bound
$w(d, \mathrm{Var}[q]) \le \max_i \mathrm{Inf}_i(q)$, every degree-$\le d$ member $p \in P_n$ is
$\varepsilon$-approximated on at least a $1 - \delta$ fraction of inputs by a deterministic
decision tree of depth at most $4d / (\delta\,w(d, \varepsilon^2 \delta / 2))$. -/
theorem exists_dtree_approx_of_maxCoordInf_ge
    (P : ∀ n : ℕ, Set (Ω[Fin n] → ℝ))
    (hclosed : IsRestrictionClosed P)
    (hbound : ∀ ⦃n : ℕ⦄ ⦃q : Ω[Fin n] → ℝ⦄, q ∈ P n → ∀ x, |q x| ≤ 1)
    (w : ℕ → ℝ → ℝ)
    (hw_deg : ∀ ⦃d₁ d₂ : ℕ⦄ ⦃v : ℝ⦄, d₁ ≤ d₂ → 0 ≤ v → w d₂ v ≤ w d₁ v)
    (hw_var : ∀ ⦃d : ℕ⦄ ⦃v₁ v₂ : ℝ⦄, 0 ≤ v₁ → v₁ ≤ v₂ → w d v₁ ≤ w d v₂)
    (hw_inf : ∀ ⦃n d : ℕ⦄ ⦃q : Ω[Fin n] → ℝ⦄,
      q ∈ P n → HasFourierDegreeLE d q → w d (cubeVar q) ≤ maxCoordInf q)
    {n d : ℕ} {p : Ω[Fin n] → ℝ} (hp : p ∈ P n) (hdeg : HasFourierDegreeLE d p)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hw_pos : 0 < w d (ε ^ 2 * δ / 2)) :
    ∃ T : QueryComplexity.DTree (Fin n) Bool ℝ,
      (T.depth : ℝ) ≤ 4 * (d : ℝ) / (δ * w d (ε ^ 2 * δ / 2)) ∧
      1 - δ ≤ cubeExpect (fun x ↦ by classical exact if |T.eval x - p x| ≤ ε then 1 else 0) := by
  let θ : ℝ := ε ^ 2 * δ / 2
  let γ : ℝ := w d θ
  have hθ : 0 < θ := by positivity
  have hγ : 0 < γ := hw_pos
  have hgood_eq : ∀ T : QueryComplexity.DTree (Fin n) Bool ℝ,
      cubeExpect (fun x ↦ by classical exact if |T.eval x - p x| ≤ ε then (1 : ℝ) else 0) =
        1 - cubeExpect (fun x ↦ by
          classical exact if |T.eval x - p x| ≤ ε then (0 : ℝ) else 1) := by
    intro T
    let g1 : Ω[Fin n] → ℝ := fun x ↦ by classical exact if |T.eval x - p x| ≤ ε then 1 else 0
    let g0 : Ω[Fin n] → ℝ := fun x ↦ by classical exact if |T.eval x - p x| ≤ ε then 0 else 1
    have hsum : (fun x : Ω[Fin n] ↦ g1 x + g0 x) = fun _ ↦ 1 := by
      ext x; dsimp [g1, g0]; classical split_ifs <;> norm_num
    have hexp := congrArg cubeExpect hsum
    rw [cubeExpect_add, cubeExpect_const] at hexp
    dsimp [g1, g0] at hexp
    linarith
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨.leaf 0, ?_, ?_⟩
    · rw [QueryComplexity.DTree.depth_leaf, Nat.cast_zero]
      positivity
    · have hnn : 0 ≤ cubeExpect (fun x : Ω[Fin n] ↦ by
          classical exact if |(QueryComplexity.DTree.leaf 0 :
            QueryComplexity.DTree (Fin n) Bool ℝ).eval x - p x| ≤ ε then (1 : ℝ) else 0) := by
        refine cubeExpect_nonneg fun x ↦ ?_
        classical split_ifs <;> norm_num
      linarith
  · have hδ_lt : δ < 1 := lt_of_not_ge hδ1
    have hθ_div : θ / ε ^ 2 = δ / 2 := by
      dsimp [θ]
      field_simp [hε.ne']
    by_cases hvar : cubeVar p ≤ θ
    · refine ⟨simTree θ 0 p, ?_, ?_⟩
      · have hd0 : (simTree θ 0 p).depth = 0 :=
          Nat.eq_zero_of_le_zero (depth_simTree_le θ 0 p)
        rw [hd0, Nat.cast_zero]
        positivity
      · rw [hgood_eq]
        have hbad0 : badInd θ 0 p = fun _ ↦ 0 := by
          ext x; classical simp [badInd, hvar]
        have herr := simTree_err_le_badInd_add hθ.le hε 0 p
        rw [hbad0, cubeExpect_const, zero_add, hθ_div] at herr
        linarith
    · have hvar_gt : θ < cubeVar p := lt_of_not_ge hvar
      have hd_pos : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · exfalso
          have htot := hdeg.totalInf_le_mul_cubeVar
          have hle := cubeVar_le_totalInf p
          simp at htot
          linarith
        · exact hd
      have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hγ_le_one : γ ≤ 1 := by
        calc γ ≤ w d (cubeVar p) := hw_var hθ.le hvar_gt.le
          _ ≤ maxCoordInf p := hw_inf hp hdeg
          _ ≤ 1 := maxCoordInf_le_one_of_abs_le_one (hbound hp)
      have hδγ_pos : 0 < δ * γ := mul_pos hδ hγ
      have hδγ_le_one : δ * γ ≤ 1 := by nlinarith
      let B : ℝ := 4 * (d : ℝ) / (δ * γ)
      have hB_ge_four : 4 ≤ B := by
        dsimp [B]
        rw [le_div_iff₀ hδγ_pos]
        nlinarith
      let k : ℕ := ⌊B⌋₊
      have hk_le : (k : ℝ) ≤ B := Nat.floor_le (by positivity)
      have hk_gt : B - 1 < (k : ℝ) := Nat.sub_one_lt_floor B
      have hk_ge_half : 2 * (d : ℝ) / (δ * γ) ≤ (k : ℝ) := by
        have hhalf : B / 2 ≤ B - 1 := by linarith
        have hdiv : 2 * (d : ℝ) / (δ * γ) = B / 2 := by dsimp [B]; ring
        linarith
      have hk_pos : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_ge_half
      refine ⟨simTree θ k p, ?_, ?_⟩
      · exact (Nat.cast_le.mpr (depth_simTree_le θ k p)).trans hk_le
      · rw [hgood_eq]
        have hpot := remInf_add_badInd_le_totalInf hclosed hw_deg hw_var hw_inf hθ.le hγ k hp hdeg
        have hrem_nn : 0 ≤ cubeExpect (remInf θ k p) :=
          cubeExpect_nonneg (remInf_nonneg θ k p)
        have hinf_le_d : totalInf p ≤ (d : ℝ) := by
          calc totalInf p ≤ (d : ℝ) * cubeVar p := hdeg.totalInf_le_mul_cubeVar
            _ ≤ (d : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left
                (cubeVar_le_one_of_abs_le_one (hbound hp)) (Nat.cast_nonneg d)
            _ = (d : ℝ) := mul_one _
        have hbad_prod : (k : ℝ) * γ * cubeExpect (badInd θ k p) ≤ (d : ℝ) := by
          dsimp [γ]
          linarith
        have h2d_le : 2 * (d : ℝ) ≤ δ * ((k : ℝ) * γ) := by
          have := (div_le_iff₀ hδγ_pos).mp hk_ge_half
          linarith
        have hkγ_pos : 0 < (k : ℝ) * γ := mul_pos hk_pos hγ
        have hbad_le : cubeExpect (badInd θ k p) ≤ δ / 2 := by
          have hmul : ((k : ℝ) * γ) * (2 * cubeExpect (badInd θ k p)) ≤ ((k : ℝ) * γ) * δ := by
            nlinarith
          have h2 : 2 * cubeExpect (badInd θ k p) ≤ δ := le_of_mul_le_mul_left hmul hkγ_pos
          linarith
        have herr := simTree_err_le_badInd_add hθ.le hε k p
        rw [hθ_div] at herr
        linarith

/-! ### The Aaronson–Ambainis Conjecture and Unconditional Degree-1 Case -/

/-- **Aaronson–Ambainis conjecture**: there exist universal constants $c, \alpha, \beta > 0$ such
that every function $p : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to [-1, 1]$ of Walsh–Fourier degree
at most $d \ge 1$ satisfies $c\,\mathrm{Var}[p]^\alpha / d^\beta \le \max_i \mathrm{Inf}_i(p)$. -/
def AaronsonAmbainisConjecture : Prop :=
  ∃ (c α β : ℝ), 0 < c ∧ 0 < α ∧ 0 < β ∧
    ∀ (n d : ℕ) (p : Ω[Fin n] → ℝ), 1 ≤ d → HasFourierDegreeLE d p →
      (∀ x, |p x| ≤ 1) → c * (cubeVar p) ^ α / (d : ℝ) ^ β ≤ maxCoordInf p

/-- Definitional formula for `BooleanFunction.AaronsonAmbainisConjecture`. -/
theorem aaronsonAmbainisConjecture_def :
    AaronsonAmbainisConjecture =
      (∃ (c α β : ℝ), 0 < c ∧ 0 < α ∧ 0 < β ∧
        ∀ (n d : ℕ) (p : Ω[Fin n] → ℝ), 1 ≤ d → HasFourierDegreeLE d p →
          (∀ x, |p x| ≤ 1) → c * (cubeVar p) ^ α / (d : ℝ) ^ β ≤ maxCoordInf p) := by
  rfl

/-- Unfolding characterization of `BooleanFunction.AaronsonAmbainisConjecture`. -/
theorem aaronsonAmbainisConjecture_iff :
    AaronsonAmbainisConjecture ↔
      ∃ (c α β : ℝ), 0 < c ∧ 0 < α ∧ 0 < β ∧
        ∀ (n d : ℕ) (p : Ω[Fin n] → ℝ), 1 ≤ d → HasFourierDegreeLE d p →
          (∀ x, |p x| ≤ 1) → c * (cubeVar p) ^ α / (d : ℝ) ^ β ≤ maxCoordInf p := by
  rfl

/-- Equivalence between `BooleanFunction.AaronsonAmbainisConjecture` and the existential coordinate
formulation over nonempty hypercubes $n \ge 1$. -/
theorem aaronsonAmbainisConjecture_iff_exists_coord :
    AaronsonAmbainisConjecture ↔
      ∃ (c α β : ℝ), 0 < c ∧ 0 < α ∧ 0 < β ∧
        ∀ (n d : ℕ) (p : Ω[Fin n] → ℝ), 1 ≤ n → 1 ≤ d → HasFourierDegreeLE d p →
          (∀ x, |p x| ≤ 1) →
          ∃ i : Fin n, c * (cubeVar p) ^ α / (d : ℝ) ^ β ≤ coordInf i p := by
  refine ⟨fun ⟨c, α, β, hc, hα, hβ, h⟩ ↦ ⟨c, α, β, hc, hα, hβ, fun n d p hn hd hdeg hb ↦ ?_⟩,
    fun ⟨c, α, β, hc, hα, hβ, h⟩ ↦ ⟨c, α, β, hc, hα, hβ, fun n d p hd hdeg hb ↦ ?_⟩⟩
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    obtain ⟨i, hi⟩ := exists_coordInf_eq_maxCoordInf p
    exact ⟨i, (h n d p hd hdeg hb).trans_eq hi.symm⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [cubeVar_fin_zero p, Real.zero_rpow hα.ne', mul_zero, zero_div]
      exact maxCoordInf_nonneg p
    · obtain ⟨i, hi⟩ := h n d p hn hd hdeg hb
      exact hi.trans (coordInf_le_maxCoordInf i p)

/-- **Unconditional degree-$1$ Aaronson–Ambainis inequality**: every affine function
$p : (\iota \to \mathrm{Bool}) \to [-1, 1]$ of Walsh–Fourier degree at most $1$ satisfies
$\mathrm{Var}[p]^2 \le \max_i \mathrm{Inf}_i(p)$. -/
theorem HasFourierDegreeLE.cubeVar_sq_le_maxCoordInf {ι : Type*} [Fintype ι]
    {p : Ω[ι] → ℝ} (hdeg : HasFourierDegreeLE 1 p) (hbound : ∀ x, |p x| ≤ 1) :
    (cubeVar p) ^ 2 ≤ maxCoordInf p := by
  have hnorm_le : ‖p‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ by
    simpa [Real.norm_eq_abs] using hbound x
  have hbh : ∑ S : Finset ι, |fourierCoeff p S| ≤ 1 :=
    hdeg.sum_abs_fourierCoeff_le_norm.trans hnorm_le
  classical
  have hvar_eq : cubeVar p = ∑ i : ι, fourierCoeff p {i} ^ 2 := by
    rw [cubeVar_eq_sum_fourierCoeff_sq]
    have hsub : ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.Nonempty), fourierCoeff p S ^ 2 =
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard 1, fourierCoeff p S ^ 2 := by
      symm
      refine Finset.sum_subset ?_ fun S hmem hnot ↦ ?_
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, Finset.card_pos.mp (by omega)⟩
      · rw [Finset.mem_filter] at hmem
        rw [Finset.mem_powersetCard] at hnot
        have hgt : 1 < S.card := by
          have hpos : 0 < S.card := Finset.card_pos.mpr hmem.2
          have hne1 : S.card ≠ 1 := fun h1 ↦ hnot ⟨Finset.subset_univ S, h1⟩
          omega
        rw [hasFourierDegreeLE_iff.mp hdeg S hgt, sq, zero_mul]
    rw [hsub, Finset.powersetCard_one, Finset.sum_map]
    rfl
  have hsum_abs : ∑ i : ι, |fourierCoeff p {i}| ≤ 1 := by
    have hmap : ∑ i : ι, |fourierCoeff p {i}| =
        ∑ S ∈ Finset.univ.map ⟨fun i : ι ↦ ({i} : Finset ι), Finset.singleton_injective⟩,
          |fourierCoeff p S| := by
      rw [Finset.sum_map]; rfl
    calc ∑ i : ι, |fourierCoeff p {i}|
        ≤ ∑ S : Finset ι, |fourierCoeff p S| := by
          rw [hmap]
          exact Finset.sum_le_univ_sum_of_nonneg fun S ↦ abs_nonneg _
      _ ≤ 1 := hbh
  have hcoeff_le : ∀ i : ι, |fourierCoeff p {i}| ≤ Real.sqrt (maxCoordInf p) := by
    intro i
    have hsq_le : fourierCoeff p {i} ^ 2 ≤ maxCoordInf p := by
      refine (le_trans ?_ (coordInf_le_maxCoordInf i p))
      rw [coordInf_eq_sum_fourierCoeff_sq]
      exact Finset.single_le_sum (fun S _ ↦ sq_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  have hvar_le : cubeVar p ≤ Real.sqrt (maxCoordInf p) := by
    rw [hvar_eq]
    calc ∑ i : ι, fourierCoeff p {i} ^ 2
        = ∑ i : ι, |fourierCoeff p {i}| * |fourierCoeff p {i}| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← sq, sq_abs]
      _ ≤ ∑ i : ι, |fourierCoeff p {i}| * Real.sqrt (maxCoordInf p) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoeff_le i) (abs_nonneg _)
      _ = (∑ i : ι, |fourierCoeff p {i}|) * Real.sqrt (maxCoordInf p) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * Real.sqrt (maxCoordInf p) :=
          mul_le_mul_of_nonneg_right hsum_abs (Real.sqrt_nonneg _)
      _ = Real.sqrt (maxCoordInf p) := one_mul _
  calc (cubeVar p) ^ 2
      ≤ (Real.sqrt (maxCoordInf p)) ^ 2 := pow_le_pow_left₀ (cubeVar_nonneg p) hvar_le 2
    _ = maxCoordInf p := Real.sq_sqrt (maxCoordInf_nonneg p)

end BooleanFunction

/-! ### Quantum Query Acceptance-Probability Degree Bound and Simulation Conjecture -/

namespace QuantumQuery

open scoped BigOperators BooleanFunction

private lemma hasFourierDegreeLE_sum {ι α : Type*} [Fintype ι] {d : ℕ}
    (S : Finset α) {f : α → (ι → Bool) → ℝ}
    (hf : ∀ a ∈ S, BooleanFunction.HasFourierDegreeLE d (f a)) :
    BooleanFunction.HasFourierDegreeLE d (fun x ↦ ∑ a ∈ S, f a x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using BooleanFunction.hasFourierDegreeLE_const (ι := ι) d 0
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma hasFourierDegreeLE_of_dependsOnlyOn {ι : Type*} [Fintype ι]
    {J : Finset ι} {f : (ι → Bool) → ℝ} (hf : BooleanFunction.DependsOnlyOn J f) :
    BooleanFunction.HasFourierDegreeLE J.card f := by
  rw [BooleanFunction.hasFourierDegreeLE_iff]
  intro S hS
  refine BooleanFunction.dependsOnlyOn_iff_fourierCoeff_eq_zero.mp hf S fun hsub ↦ ?_
  exact absurd (Finset.card_le_card hsub) (not_le_of_gt hS)

private lemma hasFourierDegreeLE_queryPerm_ind {n : ℕ} (Q : QuantumQuery (Fin n) Bool)
    (t r : Fin (2 ^ Q.m)) :
    BooleanFunction.HasFourierDegreeLE 1
      (fun x : Fin n → Bool ↦ if Q.queryPerm x t = r then (1 : ℝ) else 0) := by
  classical
  let p := registerEquiv Q.hm t
  let i := p.1
  let a := p.2.1
  let y := p.2.2
  have ht : t = (registerEquiv Q.hm).symm (i, a, y) := by
    change t = (registerEquiv Q.hm).symm (registerEquiv Q.hm t)
    exact ((registerEquiv Q.hm).symm_apply_apply t).symm
  by_cases hi : i ∈ Q.Z
  · let j₀ : Fin n := Q.τ ⟨i, hi⟩
    have hdep : BooleanFunction.DependsOnlyOn {j₀}
        (fun x : Fin n → Bool ↦ if Q.queryPerm x t = r then (1 : ℝ) else 0) := by
      rw [BooleanFunction.dependsOnlyOn_iff]
      intro x₁ x₂ hx
      have hxj : x₁ j₀ = x₂ j₀ := hx j₀ (Finset.mem_singleton_self j₀)
      have hp1 : Q.queryPerm x₁ t =
          (registerEquiv Q.hm).symm (i, addMod a (Q.β (x₁ j₀)), y) := by
        rw [ht, Q.queryPerm_apply_register_mem x₁ hi a y]
      have hp2 : Q.queryPerm x₂ t =
          (registerEquiv Q.hm).symm (i, addMod a (Q.β (x₂ j₀)), y) := by
        rw [ht, Q.queryPerm_apply_register_mem x₂ hi a y]
      rw [hp1, hp2, hxj]
    simpa using hasFourierDegreeLE_of_dependsOnlyOn hdep
  · have hconst : (fun x : Fin n → Bool ↦ if Q.queryPerm x t = r then (1 : ℝ) else 0) =
        fun _ ↦ if t = r then (1 : ℝ) else 0 := by
      ext x
      have hp : Q.queryPerm x t = t := by
        rw [ht, Q.queryPerm_apply_register_notMem x hi a y]
      rw [hp]
    rw [hconst]
    exact BooleanFunction.hasFourierDegreeLE_const 1 _

private lemma ofLp_sum {α : Type*} {m : ℕ} (S : Finset α) (g : α → QubitHilbert m)
    (r : Fin (2 ^ m)) :
    (∑ a ∈ S, g a).ofLp r = ∑ a ∈ S, (g a).ofLp r := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma qubitHilbert_eq_sum_single {m : ℕ} (v : QubitHilbert m) :
    v = ∑ t : Fin (2 ^ m), v.ofLp t • EuclideanSpace.single t (1 : ℂ) := by
  ext r
  rw [ofLp_sum]
  simp [EuclideanSpace.single]

private lemma evalOpAux_re_im_hasFourierDegreeLE {n : ℕ} (Q : QuantumQuery (Fin n) Bool)
    (ψ₀ : QubitHilbert Q.m) :
    ∀ (k : ℕ) (U : Fin (k + 1) → (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m))
      (s : Fin (2 ^ Q.m)),
      BooleanFunction.HasFourierDegreeLE k
        (fun x : Fin n → Bool ↦ ((evalOpAux Q x k U ψ₀).ofLp s).re) ∧
      BooleanFunction.HasFourierDegreeLE k
        (fun x : Fin n → Bool ↦ ((evalOpAux Q x k U ψ₀).ofLp s).im)
  | 0, U, s =>
    ⟨BooleanFunction.hasFourierDegreeLE_const 0 (((U 0 ψ₀).ofLp s).re),
      BooleanFunction.hasFourierDegreeLE_const 0 (((U 0 ψ₀).ofLp s).im)⟩
  | k + 1, U, s => by
    let φ : (Fin n → Bool) → QubitHilbert Q.m :=
      fun x ↦ evalOpAux Q x k (fun j ↦ U j.castSucc) ψ₀
    let V : QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m := U (Fin.last (k + 1))
    let c : Fin (2 ^ Q.m) → ℂ := fun r ↦ (V (EuclideanSpace.single r (1 : ℂ))).ofLp s
    let ind : Fin (2 ^ Q.m) → Fin (2 ^ Q.m) → (Fin n → Bool) → ℝ :=
      fun t r x ↦ if Q.queryPerm x t = r then 1 else 0
    have hexpand : ∀ x : Fin n → Bool,
        (evalOpAux Q x (k + 1) U ψ₀).ofLp s =
          ∑ t : Fin (2 ^ Q.m), ∑ r : Fin (2 ^ Q.m),
            (φ x).ofLp t * (ind t r x : ℂ) * c r := by
      intro x
      have hstep : evalOpAux Q x (k + 1) U ψ₀ = V (Q.unitary x (φ x)) := rfl
      have hφ_eq := qubitHilbert_eq_sum_single (φ x)
      have hmap : V (Q.unitary x (φ x)) =
          ∑ t : Fin (2 ^ Q.m),
            (φ x).ofLp t • V (EuclideanSpace.single (Q.queryPerm x t) (1 : ℂ)) := by
        conv_lhs => rw [hφ_eq]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [map_smul, unitary_single, map_smul]
      rw [hstep, hmap, ofLp_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change (φ x).ofLp t * (V (EuclideanSpace.single (Q.queryPerm x t) (1 : ℂ))).ofLp s = _
      have hite : (V (EuclideanSpace.single (Q.queryPerm x t) (1 : ℂ))).ofLp s =
          ∑ r : Fin (2 ^ Q.m), (ind t r x : ℂ) * c r := by
        symm
        rw [Finset.sum_eq_single (Q.queryPerm x t)]
        · simp [ind, c]
        · intro r _ hr
          simp [ind, hr.symm]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      rw [hite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have ih := evalOpAux_re_im_hasFourierDegreeLE Q ψ₀ k (fun j ↦ U j.castSucc)
    refine ⟨?_, ?_⟩
    · have hre_eq : (fun x : Fin n → Bool ↦ ((evalOpAux Q x (k + 1) U ψ₀).ofLp s).re) =
          fun x ↦ ∑ t : Fin (2 ^ Q.m), ∑ r : Fin (2 ^ Q.m),
            ((c r).re * ((φ x).ofLp t).re - (c r).im * ((φ x).ofLp t).im) * ind t r x := by
        ext x
        rw [hexpand x, Complex.re_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [Complex.mul_re, Complex.mul_im]
        ring
      rw [hre_eq]
      refine hasFourierDegreeLE_sum Finset.univ fun t _ ↦ ?_
      refine hasFourierDegreeLE_sum Finset.univ fun r _ ↦ ?_
      have hlin := ((ih t).1.smul (c r).re).sub ((ih t).2.smul (c r).im)
      exact hlin.mul (hasFourierDegreeLE_queryPerm_ind Q t r)
    · have him_eq : (fun x : Fin n → Bool ↦ ((evalOpAux Q x (k + 1) U ψ₀).ofLp s).im) =
          fun x ↦ ∑ t : Fin (2 ^ Q.m), ∑ r : Fin (2 ^ Q.m),
            ((c r).im * ((φ x).ofLp t).re + (c r).re * ((φ x).ofLp t).im) * ind t r x := by
        ext x
        rw [hexpand x, Complex.im_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [Complex.mul_re, Complex.mul_im]
        ring
      rw [him_eq]
      refine hasFourierDegreeLE_sum Finset.univ fun t _ ↦ ?_
      refine hasFourierDegreeLE_sum Finset.univ fun r _ ↦ ?_
      have hlin := ((ih t).1.smul (c r).im).add ((ih t).2.smul (c r).re)
      exact hlin.mul (hasFourierDegreeLE_queryPerm_ind Q t r)

/-- **Quantum query acceptance-probability degree bound**: for any quantum query algorithm $A$ on
$\mathrm{Fin}\,n \to \mathrm{Bool}$ and any output event $C \subseteq G$, the acceptance
probability $x \mapsto A.\mathrm{prob}\,x\,C$ has Walsh–Fourier degree at most
$2\,A.\mathrm{numQueries}$. -/
theorem QuantumAlgorithm.hasFourierDegreeLE_prob {n : ℕ} {G : Type*}
    (A : QuantumAlgorithm (Fin n) Bool G) (C : Set G) :
    BooleanFunction.HasFourierDegreeLE (2 * A.numQueries) (fun x ↦ A.prob x C) := by
  classical
  have hprob : (fun x : Fin n → Bool ↦ A.prob x C) =
      fun x ↦ ∑ s ∈ Finset.univ.filter (fun s ↦ A.output s ∈ C),
        ‖(A.finalState x).ofLp s‖ ^ 2 := by
    ext x
    exact A.prob_def x C
  rw [hprob]
  refine hasFourierDegreeLE_sum _ fun s _ ↦ ?_
  obtain ⟨hre, him⟩ := evalOpAux_re_im_hasFourierDegreeLE A.query
    (EuclideanSpace.single A.initState (1 : ℂ)) A.numQueries A.unitaries s
  have hsq : (fun x : Fin n → Bool ↦ ‖(A.finalState x).ofLp s‖ ^ 2) =
      fun x ↦ ((A.finalState x).ofLp s).re * ((A.finalState x).ofLp s).re +
        ((A.finalState x).ofLp s).im * ((A.finalState x).ofLp s).im := by
    ext x
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hsq, two_mul]
  exact (hre.mul hre).add (him.mul him)

/-- **Quantum query simulation conjecture**: there exist universal constants $C, a, b, c > 0$ such
that every Boolean quantum query algorithm $A$ on $\mathrm{Fin}\,n \to \mathrm{Bool}$ making at
most $t \ge 1$ queries can be $\varepsilon$-approximated on at least a $1 - \delta$ fraction of
inputs by a deterministic decision tree of depth at most $C\,t^a / (\varepsilon^b\,\delta^c)$. -/
def SimulationConjecture : Prop :=
  ∃ (C a b c : ℝ), 0 < C ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
    ∀ (n t : ℕ) (A : QuantumQuery.QuantumAlgorithm (Fin n) Bool Bool),
      1 ≤ t → A.numQueries ≤ t →
      ∀ (ε δ : ℝ), 0 < ε → 0 < δ →
        ∃ T : QueryComplexity.DTree (Fin n) Bool ℝ,
          (T.depth : ℝ) ≤ C * (t : ℝ) ^ a / (ε ^ b * δ ^ c) ∧
          1 - δ ≤ BooleanFunction.cubeExpect (fun x ↦ by
            classical exact if |T.eval x - A.prob x {true}| ≤ ε then 1 else 0)

/-- Definitional formula for `QuantumQuery.SimulationConjecture`. -/
theorem simulationConjecture_def :
    SimulationConjecture =
      (∃ (C a b c : ℝ), 0 < C ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
        ∀ (n t : ℕ) (A : QuantumQuery.QuantumAlgorithm (Fin n) Bool Bool),
          1 ≤ t → A.numQueries ≤ t →
          ∀ (ε δ : ℝ), 0 < ε → 0 < δ →
            ∃ T : QueryComplexity.DTree (Fin n) Bool ℝ,
              (T.depth : ℝ) ≤ C * (t : ℝ) ^ a / (ε ^ b * δ ^ c) ∧
              1 - δ ≤ BooleanFunction.cubeExpect (fun x ↦ by
                classical exact if |T.eval x - A.prob x {true}| ≤ ε then 1 else 0)) := by
  rfl

/-- Unfolding characterization of `QuantumQuery.SimulationConjecture`. -/
theorem simulationConjecture_iff :
    SimulationConjecture ↔
      ∃ (C a b c : ℝ), 0 < C ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
        ∀ (n t : ℕ) (A : QuantumQuery.QuantumAlgorithm (Fin n) Bool Bool),
          1 ≤ t → A.numQueries ≤ t →
          ∀ (ε δ : ℝ), 0 < ε → 0 < δ →
            ∃ T : QueryComplexity.DTree (Fin n) Bool ℝ,
              (T.depth : ℝ) ≤ C * (t : ℝ) ^ a / (ε ^ b * δ ^ c) ∧
              1 - δ ≤ BooleanFunction.cubeExpect (fun x ↦ by
                classical exact if |T.eval x - A.prob x {true}| ≤ ε then 1 else 0) := by
  rfl

end QuantumQuery

namespace BooleanFunction

open scoped BooleanFunction
local notation "Ω[" ι "]" => (ι → Bool)

/-- **The Aaronson–Ambainis conjecture implies the quantum query simulation conjecture**: combining
the polynomial degree bound on quantum acceptance probabilities with the adaptive decision-tree
simulation theorem yields classical decision-tree simulation of bounded-query quantum algorithms on
almost all inputs. -/
theorem AaronsonAmbainisConjecture.imp_simulationConjecture
    (hAA : AaronsonAmbainisConjecture) : QuantumQuery.SimulationConjecture := by
  obtain ⟨c₀, α, β, hc₀, hα, hβ, hAA_bound⟩ := hAA
  let P : ∀ n : ℕ, Set (Ω[Fin n] → ℝ) := fun n ↦ {q | ∀ x, |q x| ≤ 1}
  have hclosed : IsRestrictionClosed P := fun n q hq i b y ↦ abs_restrictCoord_le hq y
  have hbound : ∀ ⦃n : ℕ⦄ ⦃q : Ω[Fin n] → ℝ⦄, q ∈ P n → ∀ x, |q x| ≤ 1 := fun _ _ hq x ↦ hq x
  let w : ℕ → ℝ → ℝ := fun d v ↦ c₀ * v ^ α / ((max d 1 : ℕ) : ℝ) ^ β
  have hw_deg : ∀ ⦃d₁ d₂ : ℕ⦄ ⦃v : ℝ⦄, d₁ ≤ d₂ → 0 ≤ v → w d₂ v ≤ w d₁ v := by
    intro d₁ d₂ v hd hv
    dsimp [w]
    have hm1 : 1 ≤ max d₁ 1 := le_max_right d₁ 1
    have hm12 : ((max d₁ 1 : ℕ) : ℝ) ≤ ((max d₂ 1 : ℕ) : ℝ) := by
      exact_mod_cast max_le_max_right 1 hd
    have hpow1 : 0 < ((max d₁ 1 : ℕ) : ℝ) ^ β := by
      have : (0 : ℝ) < ((max d₁ 1 : ℕ) : ℝ) := by exact_mod_cast hm1
      positivity
    have hpow_le : ((max d₁ 1 : ℕ) : ℝ) ^ β ≤ ((max d₂ 1 : ℕ) : ℝ) ^ β :=
      Real.rpow_le_rpow (by positivity) hm12 hβ.le
    have hnum_nn : 0 ≤ c₀ * v ^ α := mul_nonneg hc₀.le (Real.rpow_nonneg hv α)
    exact div_le_div_of_nonneg_left hnum_nn hpow1 hpow_le
  have hw_var : ∀ ⦃d : ℕ⦄ ⦃v₁ v₂ : ℝ⦄, 0 ≤ v₁ → v₁ ≤ v₂ → w d v₁ ≤ w d v₂ := by
    intro d v₁ v₂ hv₁ hv₁₂
    dsimp [w]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv₁ hv₁₂ hα.le) hc₀.le
  have hw_inf : ∀ ⦃n d : ℕ⦄ ⦃q : Ω[Fin n] → ℝ⦄,
      q ∈ P n → HasFourierDegreeLE d q → w d (cubeVar q) ≤ maxCoordInf q := by
    intro n d q hq hdeg
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have htot := hdeg.totalInf_le_mul_cubeVar
      have hle := cubeVar_le_totalInf q
      have hv0 : cubeVar q = 0 := by
        simp at htot
        linarith [cubeVar_nonneg q]
      dsimp [w]
      rw [hv0, Real.zero_rpow hα.ne', mul_zero, zero_div]
      exact maxCoordInf_nonneg q
    · dsimp [w]
      rw [max_eq_left hd]
      exact hAA_bound n d q hd hdeg hq
  refine ⟨8 * (2 : ℝ) ^ α * (2 : ℝ) ^ β / c₀, 1 + β, 2 * α, 1 + α,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro n t A ht hAt ε δ hε hδ
  let p : Ω[Fin n] → ℝ := fun x ↦ A.prob x {true}
  have hp : p ∈ P n := fun x ↦ by
    rw [abs_of_nonneg (A.prob_nonneg x {true})]
    exact A.prob_le_one x {true}
  have hdeg : HasFourierDegreeLE (2 * t) p :=
    (A.hasFourierDegreeLE_prob {true}).mono (Nat.mul_le_mul_left 2 hAt)
  have hθ_pos : 0 < ε ^ 2 * δ / 2 := by positivity
  have h2t_ge : 1 ≤ 2 * t := by omega
  have hw_pos : 0 < w (2 * t) (ε ^ 2 * δ / 2) := by
    dsimp [w]
    rw [max_eq_left h2t_ge]
    have ht_pos : (0 : ℝ) < ((2 * t : ℕ) : ℝ) := by exact_mod_cast h2t_ge
    positivity
  obtain ⟨T, hdepth, hgood⟩ := exists_dtree_approx_of_maxCoordInf_ge P hclosed hbound w
    hw_deg hw_var hw_inf hp hdeg hε hδ hw_pos
  refine ⟨T, hdepth.trans_eq ?_, hgood⟩
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  dsimp [w]
  rw [max_eq_left h2t_ge, Nat.cast_mul, Nat.cast_ofNat]
  have heps : (ε ^ 2 * δ / 2) ^ α = ε ^ (2 * α) * δ ^ α / (2 : ℝ) ^ α := by
    rw [Real.div_rpow (by positivity) zero_le_two, Real.mul_rpow (sq_nonneg ε) hδ.le,
      ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le, Nat.cast_ofNat]
  have h2t_pow : (2 * (t : ℝ)) ^ β = (2 : ℝ) ^ β * (t : ℝ) ^ β :=
    Real.mul_rpow zero_le_two ht_pos.le
  have ht_add : (t : ℝ) ^ (1 + β) = (t : ℝ) * (t : ℝ) ^ β := by
    rw [Real.rpow_add ht_pos, Real.rpow_one]
  have hδ_add : δ ^ (1 + α) = δ * δ ^ α := by
    rw [Real.rpow_add hδ, Real.rpow_one]
  rw [heps, h2t_pow, ht_add, hδ_add]
  have h2α : (2 : ℝ) ^ α ≠ 0 := by positivity
  have h2β : (2 : ℝ) ^ β ≠ 0 := by positivity
  have htβ : (t : ℝ) ^ β ≠ 0 := by positivity
  have hε2α : ε ^ (2 * α) ≠ 0 := by positivity
  have hδα : δ ^ α ≠ 0 := by positivity
  field_simp [hc₀.ne', hδ.ne']
  ring

end BooleanFunction
