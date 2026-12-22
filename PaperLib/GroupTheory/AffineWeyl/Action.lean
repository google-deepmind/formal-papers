module

public import PaperLib.GroupTheory.AffineWeyl.Cartan
public import PaperLib.GroupTheory.AffineWeyl.SignedPermC
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Affine Weyl Group Actions, Pohozaev Invariance, and Nonnegative Matrix Orbits

Simple-reflection actions of the affine Weyl groups of types $\mathbf{A}_n^{(1)}$ and
$\mathbf{C}_n^{(1),t}$ on $\mathbb{R}^{n+1}$, Coxeter presentations via `PresentedGroup`,
Pohozaev quadratic-form invariance and even-integer parity at $\bm{\mu} = \mathbf{1}$,
matrix orbits with Vieta nonnegativity and $\Gamma_N^{\mathbf{A}} = \Gamma_{\mathbf{A}}$,
cyclic-shift equivariance, and nontrivial non-vacuity witnesses.

## Main declarations

- `AffineWeyl.reflA`, `AffineWeyl.reflA_apply_eq_add_cyc`, `AffineWeyl.reflCt`,
  `AffineWeyl.reflCt_apply_zero`, `AffineWeyl.reflCt_apply_last`, `AffineWeyl.reflCt_apply_mid`:
  simple reflection permutations on `Fin (n + 1) → ℝ`.
- `AffineWeyl.reflA_comm`, `AffineWeyl.reflA_braid`, `AffineWeyl.reflCt_comm`,
  `AffineWeyl.reflCt_braid`, `AffineWeyl.reflCt_edge_zero`, `AffineWeyl.reflCt_edge_last`:
  Coxeter relations for `reflA` and `reflCt` when `2 ≤ n`.
- `AffineWeyl.affineWeylRelsA`, `AffineWeyl.AffineWeylGroupA`, `AffineWeyl.genA`,
  `AffineWeyl.actionA`, `AffineWeyl.affineWeylRelsCt`, `AffineWeyl.AffineWeylGroupCt`,
  `AffineWeyl.genCt`, `AffineWeyl.actionCt`: `PresentedGroup` presentations and homomorphisms.
- `AffineWeyl.applyWordA`, `AffineWeyl.orbitA`, `AffineWeyl.IsSimplestChainA`,
  `AffineWeyl.applyWordCt`, `AffineWeyl.orbitCt`, `AffineWeyl.IsSimplestChainCt`:
  word evaluation, orbits $\Gamma_{\mathbf{A}}(\bm{\mu})$ and $\Gamma_{\mathbf{C}^t}(\bm{\mu})$,
  and minimal-length chains.
- `AffineWeyl.satisfiesPohozaevA_of_mem_orbitA`, `AffineWeyl.satisfiesPohozaevCt_of_mem_orbitCt`,
  `AffineWeyl.exists_even_int_of_mem_orbitA_one`, `AffineWeyl.exists_even_int_of_mem_orbitCt_one`:
  Pohozaev invariance and even-integer parity.
- `AffineWeyl.matReflA`, `AffineWeyl.matEval`, `AffineWeyl.matOrbitA`,
  `AffineWeyl.matPohozaevSetA`, `AffineWeyl.matOrbitA_nonneg`,
  `AffineWeyl.exists_natMatrix_of_mem_orbitA`, `AffineWeyl.matPohozaevSetA_eq_matOrbitA`:
  integer linear-form matrices, Vieta nonnegativity, and
  $\Gamma_N^{\mathbf{A}} = \Gamma_{\mathbf{A}}$.
- `AffineWeyl.reflA_comp_cyclicShiftPerm`, `AffineWeyl.comp_cyclicShiftPerm_mem_orbitA_iff`,
  `AffineWeyl.comp_cyclicShiftPerm_symm_mem_orbitA_iff`: cyclic-shift equivariance.

## References

* Leilei Cui, Zhaohu Nie, Wen Yang, *Affine Toda system of $\mathbf{A}$ and $\mathbf{C}^t$ type:
  compactness and affine Weyl group*, arXiv:2305.01221 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace AffineWeyl

/-! ### Section 1: Reflection Permutations `reflA` and `reflCt` -/

/-- Simple reflection permutation of type $\mathbf{A}_n^{(1)}$ at `i` and parameter `μ`. -/
def reflA (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    Equiv.Perm (Fin (n + 1) → ℝ) :=
  Function.Involutive.toPerm
    (fun σ j ↦
      if j = i then 2 * μ i - ∑ t, (affineCartanA n i t : ℝ) * σ t + σ i else σ j)
    fun σ ↦ by
      ext j; dsimp only; by_cases hji : j = i
      · subst hji; rw [ite_eq_left rfl]
        have hsp (f : Fin (n + 1) → ℝ) : ∑ t, (affineCartanA n j t : ℝ) * f t =
            2 * f j + ∑ t ∈ Finset.univ.erase j, (affineCartanA n j t : ℝ) * f t := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), affineCartanA_apply,
            ite_eq_left rfl]
          norm_num
        have her : ∑ t ∈ Finset.univ.erase j, (affineCartanA n j t : ℝ) *
            (if t = j then 2 * μ j - ∑ s, (affineCartanA n j s : ℝ) * σ s + σ j else σ t) =
            ∑ t ∈ Finset.univ.erase j, (affineCartanA n j t : ℝ) * σ t :=
          Finset.sum_congr rfl fun t ht ↦ by rw [ite_eq_right (Finset.mem_erase.mp ht).1]
        have hS := hsp σ; rw [hsp, ite_eq_left rfl, her]; linarith
      · rw [ite_eq_right hji, ite_eq_right hji]

theorem reflA_def (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : reflA n μ i =
    { toFun := fun σ j ↦
        if j = i then 2 * μ i - ∑ t, (affineCartanA n i t : ℝ) * σ t + σ i else σ j
      invFun := fun σ j ↦
        if j = i then 2 * μ i - ∑ t, (affineCartanA n i t : ℝ) * σ t + σ i else σ j
      left_inv := (reflA n μ i).left_inv, right_inv := (reflA n μ i).right_inv } := rfl

@[simp, grind =] theorem reflA_apply (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (σ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : reflA n μ i σ j =
      if j = i then 2 * μ i - ∑ t : Fin (n + 1), (affineCartanA n i t : ℝ) * σ t + σ i
      else σ j := rfl

/-- Evaluation of `reflA n μ i σ` at `i`. -/
theorem reflA_apply_self (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (σ : Fin (n + 1) → ℝ) : reflA n μ i σ i =
      2 * μ i - ∑ t : Fin (n + 1), (affineCartanA n i t : ℝ) * σ t + σ i :=
  ite_eq_left rfl

/-- Evaluation of `reflA n μ i σ` at `j ≠ i`. -/
theorem reflA_apply_ne (n : ℕ) (μ : Fin (n + 1) → ℝ) {i j : Fin (n + 1)} (hj : j ≠ i)
    (σ : Fin (n + 1) → ℝ) : reflA n μ i σ j = σ j := ite_eq_right hj

@[simp] theorem reflA_symm (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (reflA n μ i).symm = reflA n μ i := rfl
@[simp] theorem reflA_inv (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (reflA n μ i)⁻¹ = reflA n μ i := rfl
@[simp] theorem reflA_mul_self (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    reflA n μ i * reflA n μ i = 1 := Equiv.ext fun σ ↦ (reflA n μ i).left_inv σ
@[simp] theorem reflA_sq (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    reflA n μ i ^ 2 = 1 := by rw [sq, reflA_mul_self]

/-- For `2 ≤ n`, `reflA n μ i σ i = 2 * μ i + σ (cycPrev n i) + σ (cycNext n i) - σ i`. -/
theorem reflA_apply_eq_add_cyc {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    reflA n μ i σ i = 2 * μ i + σ (cycPrev n i) + σ (cycNext n i) - σ i := by
  rw [reflA_apply_self, affineCartanA_mulVec_apply hn]; ring

/-- Simple reflection permutation of type $\mathbf{C}_n^{(1),t}$ at `i` and parameter `μ`. -/
def reflCt (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    Equiv.Perm (Fin (n + 1) → ℝ) :=
  Function.Involutive.toPerm
    (fun σ j ↦
      if j = i then 2 * μ i - ∑ t, (affineCartanCt n i t : ℝ) * σ t + σ i else σ j)
    fun σ ↦ by
      ext j; dsimp only; by_cases hji : j = i
      · subst hji; rw [ite_eq_left rfl]
        have hsp (f : Fin (n + 1) → ℝ) : ∑ t, (affineCartanCt n j t : ℝ) * f t =
            2 * f j + ∑ t ∈ Finset.univ.erase j, (affineCartanCt n j t : ℝ) * f t := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), affineCartanCt_apply,
            ite_eq_left rfl]
          norm_num
        have her : ∑ t ∈ Finset.univ.erase j, (affineCartanCt n j t : ℝ) *
            (if t = j then 2 * μ j - ∑ s, (affineCartanCt n j s : ℝ) * σ s + σ j else σ t) =
            ∑ t ∈ Finset.univ.erase j, (affineCartanCt n j t : ℝ) * σ t :=
          Finset.sum_congr rfl fun t ht ↦ by rw [ite_eq_right (Finset.mem_erase.mp ht).1]
        have hS := hsp σ; rw [hsp, ite_eq_left rfl, her]; linarith
      · rw [ite_eq_right hji, ite_eq_right hji]

theorem reflCt_def (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : reflCt n μ i =
    { toFun := fun σ j ↦
        if j = i then 2 * μ i - ∑ t, (affineCartanCt n i t : ℝ) * σ t + σ i else σ j
      invFun := fun σ j ↦
        if j = i then 2 * μ i - ∑ t, (affineCartanCt n i t : ℝ) * σ t + σ i else σ j
      left_inv := (reflCt n μ i).left_inv, right_inv := (reflCt n μ i).right_inv } := rfl

@[simp, grind =] theorem reflCt_apply (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (σ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : reflCt n μ i σ j =
      if j = i then 2 * μ i - ∑ t : Fin (n + 1), (affineCartanCt n i t : ℝ) * σ t + σ i
      else σ j := rfl

/-- Evaluation of `reflCt n μ i σ` at `i`. -/
theorem reflCt_apply_self (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (σ : Fin (n + 1) → ℝ) : reflCt n μ i σ i =
      2 * μ i - ∑ t : Fin (n + 1), (affineCartanCt n i t : ℝ) * σ t + σ i :=
  ite_eq_left rfl

/-- Evaluation of `reflCt n μ i σ` at `j ≠ i`. -/
theorem reflCt_apply_ne (n : ℕ) (μ : Fin (n + 1) → ℝ) {i j : Fin (n + 1)} (hj : j ≠ i)
    (σ : Fin (n + 1) → ℝ) : reflCt n μ i σ j = σ j := ite_eq_right hj

@[simp] theorem reflCt_symm (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (reflCt n μ i).symm = reflCt n μ i := rfl
@[simp] theorem reflCt_inv (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (reflCt n μ i)⁻¹ = reflCt n μ i := rfl
@[simp] theorem reflCt_mul_self (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    reflCt n μ i * reflCt n μ i = 1 := Equiv.ext fun σ ↦ (reflCt n μ i).left_inv σ
@[simp] theorem reflCt_sq (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    reflCt n μ i ^ 2 = 1 := by rw [sq, reflCt_mul_self]

/-- For `2 ≤ n`, `reflCt n μ 0 σ 0 = 2 * μ 0 + 2 * σ 1 - σ 0`. -/
theorem reflCt_apply_zero {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ) :
    reflCt n μ ⟨0, Nat.succ_pos n⟩ σ ⟨0, Nat.succ_pos n⟩ =
      2 * μ ⟨0, Nat.succ_pos n⟩ + 2 * σ ⟨1, by omega⟩ - σ ⟨0, Nat.succ_pos n⟩ := by
  rw [reflCt_apply_self, affineCartanCt_mulVec_apply hn]; simp; ring

/-- For `2 ≤ n`, `reflCt n μ n σ n = 2 * μ n + 2 * σ (n - 1) - σ n`. -/
theorem reflCt_apply_last {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ) :
    reflCt n μ ⟨n, Nat.lt_succ_self n⟩ σ ⟨n, Nat.lt_succ_self n⟩ =
      2 * μ ⟨n, Nat.lt_succ_self n⟩ + 2 * σ ⟨n - 1, by omega⟩ -
        σ ⟨n, Nat.lt_succ_self n⟩ := by
  rw [reflCt_apply_self, affineCartanCt_mulVec_apply hn,
    dite_eq_right (by omega : ¬ ((n : ℕ) = 0)),
    dite_eq_right (by omega : ¬ (0 < (n : ℕ) ∧ n < n))]; ring

/-- For `2 ≤ n` and `0 < i < n`, `reflCt n μ i σ i` equals
`2 * μ i + σ (i - 1) + σ (i + 1) - σ i`. -/
theorem reflCt_apply_mid {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ) {i : Fin (n + 1)}
    (h0 : 0 < i.val) (hn_lt : i.val < n) : reflCt n μ i σ i =
      2 * μ i + σ ⟨i.val - 1, by omega⟩ + σ ⟨i.val + 1, by omega⟩ - σ i := by
  rw [reflCt_apply_self, affineCartanCt_mulVec_apply hn,
    dite_eq_right (by omega : i.val ≠ 0), dite_eq_left ⟨h0, hn_lt⟩]; ring

/-! ### Section 2: Coxeter Relations and `PresentedGroup` Realizations -/

private lemma sq_eq_one_of_comm {G : Type*} [Group G] {a b : G} (ha : a * a = 1)
    (hb : b * b = 1) (hcomm : a * b = b * a) : (a * b) ^ 2 = 1 := by
  calc (a * b) ^ 2 = a * (b * a) * b := by simp only [sq]; group
    _ = (a * a) * (b * b) := by rw [← hcomm]; group
    _ = 1 := by rw [ha, hb, mul_one]

private lemma comm_of_sq_eq_one {G : Type*} [Group G] {a b : G} (ha : a ^ 2 = 1)
    (hb : b ^ 2 = 1) (hab : (a * b) ^ 2 = 1) : a * b = b * a := by
  calc a * b = a * (a * b) ^ 2 * b := by rw [hab, mul_one]
    _ = (a * a) * (b * a) * (b * b) := by simp only [sq]; group
    _ = b * a := by rw [← sq, ← sq, ha, hb, one_mul, mul_one]

private lemma braid_of_cube_eq_one {G : Type*} [Group G] {a b : G} (ha : a ^ 2 = 1)
    (hb : b ^ 2 = 1) (hab : (a * b) ^ 3 = 1) : a * b * a = b * a * b := by
  have ha' : a * a = 1 := by rwa [← sq]
  have hb' : b * b = 1 := by rwa [← sq]
  calc a * b * a = (a * b * a) * (b * (a * a) * b) := by rw [ha', mul_one, hb', mul_one]
    _ = (a * b * a * b * a) * ((b * b) * (a * b)) := by rw [hb', one_mul]; group
    _ = (a * b) ^ 3 * (b * a * b) := by rw [pow_succ, pow_succ, pow_one]; group
    _ = b * a * b := by rw [hab, one_mul]

private lemma cube_of_braid {G : Type*} [Group G] {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (hbraid : a * b * a = b * a * b) : (a * b) ^ 3 = 1 := by
  calc (a * b) ^ 3 = (a * b * a) * (b * a * b) := by rw [pow_succ, pow_succ, pow_one]; group
    _ = (a * b * a) * (a * b * a) := by rw [hbraid]
    _ = a * (b * ((a * a) * (b * a))) := by group
    _ = (a * (b * b)) * a := by rw [ha, one_mul]; group
    _ = 1 := by rw [hb, mul_one, ha]

private lemma perm_braid_two_coord {α : Type*} {i j : α} (hij : i ≠ j)
    (P Q : Equiv.Perm (α → ℝ)) (u v : (α → ℝ) → ℝ)
    (hP_i : ∀ σ, P σ i = u σ + σ j - σ i) (hP_ne : ∀ σ {k}, k ≠ i → P σ k = σ k)
    (hQ_j : ∀ σ, Q σ j = v σ + σ i - σ j) (hQ_ne : ∀ σ {k}, k ≠ j → Q σ k = σ k)
    (huP : ∀ σ, u (P σ) = u σ) (huQ : ∀ σ, u (Q σ) = u σ)
    (hvP : ∀ σ, v (P σ) = v σ) (hvQ : ∀ σ, v (Q σ) = v σ) : P * Q * P = Q * P * Q := by
  classical
  ext σ k; simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hki : k = i
  · subst hki; rw [hP_i, huQ, huP, hQ_j, hvP, hP_ne _ hij.symm, hQ_ne _ hij, hP_i,
      hQ_ne _ hij, hP_i, huQ, hQ_j, hQ_ne _ hij]; ring
  · by_cases hkj : k = j
    · subst hkj; rw [hP_ne _ hij.symm, hQ_j, hvP, hP_i, hP_ne _ hij.symm,
        hQ_j, hvP, hvQ, hP_i, huQ, hP_ne _ hij.symm, hQ_ne _ hij]; ring
    · simp only [hP_ne _ hki, hQ_ne _ hkj]

/-- For `2 ≤ n`, `reflA n μ i` and `reflA n μ j` commute when
`j ∉ {i, cycNext n i, cycPrev n i}`. -/
theorem reflA_comm {n : ℕ} (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ) {i j : Fin (n + 1)}
    (hne : j ≠ i) (hnext : j ≠ cycNext n i) (hprev : j ≠ cycPrev n i) :
    reflA n μ i * reflA n μ j = reflA n μ j * reflA n μ i := by
  have hin : i ≠ cycNext n j := fun h ↦ hprev (by rw [h, cycPrev_cycNext])
  have hip : i ≠ cycPrev n j := fun h ↦ hnext (by rw [h, cycNext_cycPrev])
  ext σ k; simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hki : k = i
  · subst hki; rw [reflA_apply_eq_add_cyc hn, reflA_apply_ne n μ hne.symm,
      reflA_apply_ne n μ hprev.symm, reflA_apply_ne n μ hnext.symm,
      reflA_apply_ne n μ hne.symm, reflA_apply_eq_add_cyc hn]
  · by_cases hkj : k = j
    · subst hkj; rw [reflA_apply_ne n μ hne, reflA_apply_eq_add_cyc hn,
        reflA_apply_eq_add_cyc hn, reflA_apply_ne n μ hne,
        reflA_apply_ne n μ hip.symm, reflA_apply_ne n μ hin.symm]
    · simp only [reflA_apply_ne n μ hki, reflA_apply_ne n μ hkj]

/-- For `2 ≤ n`, `(reflA n μ i * reflA n μ j) ^ 2 = 1` for non-adjacent distinct `i, j`. -/
theorem reflA_mul_sq_eq_one {n : ℕ} (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ) {i j : Fin (n + 1)}
    (hne : j ≠ i) (hnext : j ≠ cycNext n i) (hprev : j ≠ cycPrev n i) :
    (reflA n μ i * reflA n μ j) ^ 2 = 1 :=
  sq_eq_one_of_comm (reflA_mul_self n μ i) (reflA_mul_self n μ j)
    (reflA_comm hn μ hne hnext hprev)

private lemma reflA_braid_next {n : ℕ} (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : reflA n μ i * reflA n μ (cycNext n i) * reflA n μ i =
      reflA n μ (cycNext n i) * reflA n μ i * reflA n μ (cycNext n i) := by
  let j := cycNext n i
  have hpi : cycPrev n i ≠ i := cycPrev_ne_self (by omega) i
  have hpj : cycPrev n i ≠ j := (cycNext_ne_cycPrev hn i).symm
  have hni : cycNext n j ≠ i := fun h ↦ (cycNext_ne_cycPrev hn i)
    (by have hp := congrArg (cycPrev n) h; rwa [cycPrev_cycNext] at hp)
  refine perm_braid_two_coord (cycNext_ne_self (by omega) i).symm (reflA n μ i) (reflA n μ j)
    (fun σ ↦ 2 * μ i + σ (cycPrev n i)) (fun σ ↦ 2 * μ j + σ (cycNext n j))
    (fun σ ↦ reflA_apply_eq_add_cyc hn μ σ i) (fun σ k hk ↦ reflA_apply_ne n μ hk σ)
    (fun σ ↦ by rw [reflA_apply_eq_add_cyc hn, cycPrev_cycNext]; ring)
    (fun σ k hk ↦ reflA_apply_ne n μ hk σ)
    (fun σ ↦ by rw [reflA_apply_ne n μ hpi]) (fun σ ↦ by rw [reflA_apply_ne n μ hpj])
    (fun σ ↦ by rw [reflA_apply_ne n μ hni])
    (fun σ ↦ by rw [reflA_apply_ne n μ (cycNext_ne_self (by omega) j)])

/-- For `2 ≤ n`, `reflA n μ i` and `reflA n μ j` satisfy the braid relation when adjacent. -/
theorem reflA_braid {n : ℕ} (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ) {i j : Fin (n + 1)}
    (hadj : j = cycNext n i ∨ j = cycPrev n i) :
    reflA n μ i * reflA n μ j * reflA n μ i = reflA n μ j * reflA n μ i * reflA n μ j := by
  rcases hadj with rfl | rfl
  · exact reflA_braid_next hn μ i
  · simpa [cycNext_cycPrev] using (reflA_braid_next hn μ (cycPrev n i)).symm

/-- For `2 ≤ n`, `(reflA n μ i * reflA n μ j) ^ 3 = 1` when
`j = cycNext n i ∨ j = cycPrev n i`. -/
theorem reflA_mul_cube_eq_one {n : ℕ} (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ)
    {i j : Fin (n + 1)} (hadj : j = cycNext n i ∨ j = cycPrev n i) :
    (reflA n μ i * reflA n μ j) ^ 3 = 1 :=
  cube_of_braid (reflA_mul_self n μ i) (reflA_mul_self n μ j) (reflA_braid hn μ hadj)

private lemma reflCt_apply_of_dist_gt_one {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ)
    {i j : Fin (n + 1)} (hsep : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    reflCt n μ i (reflCt n μ j σ) i = reflCt n μ i σ i := by
  have hne : ∀ {k : Fin (n + 1)}, (k.val = i.val ∨ k.val + 1 = i.val ∨ i.val + 1 = k.val) →
      k ≠ j := fun hk hkj ↦ by subst hkj; omega
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · obtain rfl : i = ⟨0, Nat.succ_pos n⟩ := Fin.ext h0
    rw [reflCt_apply_zero hn, reflCt_apply_zero hn, reflCt_apply_ne n μ (hne (Or.inl rfl)),
      reflCt_apply_ne n μ (hne (Or.inr (Or.inr rfl)))]
  · by_cases hlast : i.val = n
    · obtain rfl : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      rw [reflCt_apply_last hn, reflCt_apply_last hn, reflCt_apply_ne n μ (hne (Or.inl rfl)),
        reflCt_apply_ne n μ (hne (Or.inr (Or.inl (by dsimp; omega))))]
    · have hm : 0 < i.val ∧ i.val < n :=
        ⟨Nat.pos_of_ne_zero h0, Nat.lt_of_le_of_ne (by omega) hlast⟩
      rw [reflCt_apply_mid hn _ _ hm.1 hm.2, reflCt_apply_mid hn _ _ hm.1 hm.2,
        reflCt_apply_ne n μ (hne (Or.inl rfl)),
        reflCt_apply_ne n μ (hne (Or.inr (Or.inl (by dsimp; omega)))),
        reflCt_apply_ne n μ (hne (Or.inr (Or.inr rfl)))]

/-- For `2 ≤ n`, `reflCt n μ i` and `reflCt n μ j` commute when `|i - j| > 1`. -/
theorem reflCt_comm {n : ℕ} (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ) {i j : Fin (n + 1)}
    (hsep : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    reflCt n μ i * reflCt n μ j = reflCt n μ j * reflCt n μ i := by
  have hij : i ≠ j := fun h ↦ by subst h; omega
  ext σ k; simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hki : k = i
  · subst hki; rw [reflCt_apply_of_dist_gt_one hn μ σ hsep, reflCt_apply_ne n μ hij]
  · by_cases hkj : k = j
    · subst hkj; rw [reflCt_apply_ne n μ hij.symm, reflCt_apply_of_dist_gt_one hn μ σ hsep.symm]
    · simp only [reflCt_apply_ne n μ hki, reflCt_apply_ne n μ hkj]

/-- For `2 ≤ n`, `(reflCt n μ i * reflCt n μ j) ^ 2 = 1` when `|i - j| > 1`. -/
theorem reflCt_mul_sq_eq_one {n : ℕ} (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ) {i j : Fin (n + 1)}
    (hsep : i.val + 1 < j.val ∨ j.val + 1 < i.val) : (reflCt n μ i * reflCt n μ j) ^ 2 = 1 :=
  sq_eq_one_of_comm (reflCt_mul_self n μ i) (reflCt_mul_self n μ j) (reflCt_comm hn μ hsep)

private lemma reflCt_braid_step {n : ℕ} (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ)
    {i j : Fin (n + 1)} (hi : 1 ≤ i.val) (hij : j.val = i.val + 1) (hj : j.val < n) :
    reflCt n μ i * reflCt n μ j * reflCt n μ i =
      reflCt n μ j * reflCt n μ i * reflCt n μ j := by
  let a : Fin (n + 1) := ⟨i.val - 1, by omega⟩; let b : Fin (n + 1) := ⟨j.val + 1, by omega⟩
  refine perm_braid_two_coord (Fin.ne_of_val_ne (by omega)) (reflCt n μ i) (reflCt n μ j)
    (fun σ ↦ 2 * μ i + σ a) (fun σ ↦ 2 * μ j + σ b)
    (fun σ ↦ by rw [reflCt_apply_mid hn μ σ hi (by omega), show (⟨i.val + 1, by omega⟩ :
      Fin (n + 1)) = j from Fin.ext hij.symm])
    (fun σ k hk ↦ reflCt_apply_ne n μ hk σ)
    (fun σ ↦ by rw [reflCt_apply_mid hn μ σ (by omega) hj, show (⟨j.val - 1, by omega⟩ :
      Fin (n + 1)) = i from Fin.ext (by dsimp; omega)]; ring)
    (fun σ k hk ↦ reflCt_apply_ne n μ hk σ)
    (fun σ ↦ by rw [reflCt_apply_ne n μ (Fin.ne_of_val_ne (by dsimp [a]; omega))])
    (fun σ ↦ by rw [reflCt_apply_ne n μ (Fin.ne_of_val_ne (by dsimp [a]; omega))])
    (fun σ ↦ by rw [reflCt_apply_ne n μ (Fin.ne_of_val_ne (by dsimp [b]; omega))])
    (fun σ ↦ by rw [reflCt_apply_ne n μ (Fin.ne_of_val_ne (by dsimp [b]; omega))])

/-- For `2 ≤ n` and interior adjacent `i, j`, `reflCt n μ i` and `reflCt n μ j` braid. -/
theorem reflCt_braid {n : ℕ} (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ) {i j : Fin (n + 1)}
    (hadj : (1 ≤ i.val ∧ j.val = i.val + 1 ∧ j.val < n) ∨
      (1 ≤ j.val ∧ i.val = j.val + 1 ∧ i.val < n)) :
    reflCt n μ i * reflCt n μ j * reflCt n μ i =
      reflCt n μ j * reflCt n μ i * reflCt n μ j :=
  hadj.elim (fun h ↦ reflCt_braid_step hn μ h.1 h.2.1 h.2.2)
    fun h ↦ (reflCt_braid_step hn μ h.1 h.2.1 h.2.2).symm

/-- For `2 ≤ n` and interior adjacent `i, j`, `(reflCt n μ i * reflCt n μ j) ^ 3 = 1`. -/
theorem reflCt_mul_cube_eq_one {n : ℕ} (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ)
    {i j : Fin (n + 1)} (hadj : (1 ≤ i.val ∧ j.val = i.val + 1 ∧ j.val < n) ∨
      (1 ≤ j.val ∧ i.val = j.val + 1 ∧ i.val < n)) :
    (reflCt n μ i * reflCt n μ j) ^ 3 = 1 :=
  cube_of_braid (reflCt_mul_self n μ i) (reflCt_mul_self n μ j) (reflCt_braid hn μ hadj)

private lemma perm_pow4_two_coord {α : Type*} {i j : α} (hij : i ≠ j)
    (P Q : Equiv.Perm (α → ℝ)) (u : ℝ) (v : (α → ℝ) → ℝ)
    (hQ_i : ∀ σ, Q σ i = u + 2 * σ j - σ i) (hQ_ne : ∀ σ {k}, k ≠ i → Q σ k = σ k)
    (hP_j : ∀ σ, P σ j = v σ + σ i - σ j) (hP_ne : ∀ σ {k}, k ≠ j → P σ k = σ k)
    (hvP : ∀ σ, v (P σ) = v σ) (hvQ : ∀ σ, v (Q σ) = v σ) : (P * Q) ^ 4 = 1 := by
  classical
  have hPQ_i (τ : α → ℝ) : P (Q τ) i = u + 2 * τ j - τ i := by rw [hP_ne _ hij, hQ_i]
  have hPQ_j (τ : α → ℝ) : P (Q τ) j = v τ + u + τ j - τ i := by
    rw [hP_j, hvQ, hQ_i, hQ_ne _ hij.symm]; ring
  have hvPQ (τ : α → ℝ) : v (P (Q τ)) = v τ := by rw [hvP, hvQ]
  have h2i (τ : α → ℝ) : P (Q (P (Q τ))) i = 2 * u + 2 * v τ - τ i := by
    rw [hPQ_i, hPQ_i, hPQ_j]; ring
  have h2j (τ : α → ℝ) : P (Q (P (Q τ))) j = u + 2 * v τ - τ j := by
    rw [hPQ_j, hvPQ, hPQ_i, hPQ_j]; ring
  ext σ k
  rw [show (P * Q) ^ 4 = ((P * Q) * (P * Q)) * ((P * Q) * (P * Q)) by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq]
  by_cases hki : k = i
  · subst hki; rw [h2i, hvPQ, hvPQ, h2i]; ring
  · by_cases hkj : k = j
    · subst hkj; rw [h2j, hvPQ, hvPQ, h2j]; ring
    · simp only [hP_ne _ hkj, hQ_ne _ hki]

/-- For `2 ≤ n`, `(reflCt n μ 1 * reflCt n μ 0) ^ 4 = 1`. -/
theorem reflCt_edge_zero {n : ℕ} (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ) :
    (reflCt n μ ⟨1, by omega⟩ * reflCt n μ ⟨0, by omega⟩) ^ 4 = 1 :=
  perm_pow4_two_coord (Fin.ne_of_val_ne (by simp))
    (reflCt n μ ⟨1, by omega⟩) (reflCt n μ ⟨0, by omega⟩)
    (2 * μ ⟨0, by omega⟩) (fun σ ↦ 2 * μ ⟨1, by omega⟩ + σ ⟨2, by omega⟩)
    (fun σ ↦ reflCt_apply_zero hn μ σ) (fun σ k hk ↦ reflCt_apply_ne n μ hk σ)
    (fun σ ↦ by
      have hm := reflCt_apply_mid hn μ σ (i := ⟨1, by omega⟩)
        (by dsimp; omega) (by dsimp; omega)
      dsimp only at hm; rw [hm]; ring)
    (fun σ k hk ↦ reflCt_apply_ne n μ hk σ)
    (fun σ ↦ by rw [reflCt_apply_ne n μ (Fin.ne_of_val_ne (by simp))])
    (fun σ ↦ by rw [reflCt_apply_ne n μ (Fin.ne_of_val_ne (by simp))])

/-- For `2 ≤ n`, `(reflCt n μ (n - 1) * reflCt n μ n) ^ 4 = 1`. -/
theorem reflCt_edge_last {n : ℕ} (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ) :
    (reflCt n μ ⟨n - 1, by omega⟩ * reflCt n μ ⟨n, by omega⟩) ^ 4 = 1 :=
  perm_pow4_two_coord (Fin.ne_of_val_ne (by simp; omega))
    (reflCt n μ ⟨n - 1, by omega⟩) (reflCt n μ ⟨n, by omega⟩)
    (2 * μ ⟨n, by omega⟩) (fun σ ↦ 2 * μ ⟨n - 1, by omega⟩ + σ ⟨n - 2, by omega⟩)
    (fun σ ↦ reflCt_apply_last hn μ σ) (fun σ k hk ↦ reflCt_apply_ne n μ hk σ)
    (fun σ ↦ by
      have hm := reflCt_apply_mid hn μ σ (i := ⟨n - 1, by omega⟩)
        (by dsimp; omega) (by dsimp; omega)
      dsimp only at hm
      rw [hm, show (⟨n - 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨n - 2, by omega⟩ from
        Fin.ext (by dsimp; omega),
        show (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ from
        Fin.ext (by dsimp; omega)])
    (fun σ k hk ↦ reflCt_apply_ne n μ hk σ)
    (fun σ ↦ by rw [reflCt_apply_ne n μ (Fin.ne_of_val_ne (by simp; omega))])
    (fun σ ↦ by rw [reflCt_apply_ne n μ (Fin.ne_of_val_ne (by simp; omega))])

/-- Defining Coxeter relations of type $\mathbf{A}_n^{(1)}$ in `FreeGroup (Fin (n + 1))`. -/
def affineWeylRelsA (n : ℕ) : Set (FreeGroup (Fin (n + 1))) :=
  {r | (∃ i : Fin (n + 1), r = FreeGroup.of i ^ 2) ∨
    (∃ i j : Fin (n + 1), (j = cycNext n i ∨ j = cycPrev n i) ∧
      r = (FreeGroup.of i * FreeGroup.of j) ^ 3) ∨
    (∃ i j : Fin (n + 1), (j ≠ i ∧ j ≠ cycNext n i ∧ j ≠ cycPrev n i) ∧
      r = (FreeGroup.of i * FreeGroup.of j) ^ 2)}

theorem affineWeylRelsA_def (n : ℕ) : affineWeylRelsA n =
    {r | (∃ i, r = FreeGroup.of i ^ 2) ∨
      (∃ i j, (j = cycNext n i ∨ j = cycPrev n i) ∧
        r = (FreeGroup.of i * FreeGroup.of j) ^ 3) ∨
      (∃ i j, (j ≠ i ∧ j ≠ cycNext n i ∧ j ≠ cycPrev n i) ∧
        r = (FreeGroup.of i * FreeGroup.of j) ^ 2)} := rfl

/-- The affine Weyl group $\mathbf{G}_{\mathbf{A}}$ of type $\mathbf{A}_n^{(1)}$. -/
abbrev AffineWeylGroupA (n : ℕ) := PresentedGroup (affineWeylRelsA n)

/-- The `i`-th Coxeter generator of `AffineWeylGroupA n`. -/
def genA (n : ℕ) (i : Fin (n + 1)) : AffineWeylGroupA n := PresentedGroup.of i

theorem genA_def (n : ℕ) (i : Fin (n + 1)) : genA n i = PresentedGroup.of i := rfl

@[simp] theorem genA_sq (n : ℕ) (i : Fin (n + 1)) : genA n i ^ 2 = 1 := by
  simpa [genA, PresentedGroup.of, map_pow] using
    PresentedGroup.one_of_mem (rels := affineWeylRelsA n) (Or.inl ⟨i, rfl⟩)
@[simp] theorem genA_mul_self (n : ℕ) (i : Fin (n + 1)) : genA n i * genA n i = 1 := by
  rw [← sq, genA_sq]
@[simp] theorem genA_inv (n : ℕ) (i : Fin (n + 1)) : (genA n i)⁻¹ = genA n i :=
  inv_eq_of_mul_eq_one_right (genA_mul_self n i)

/-- Distant generators of `AffineWeylGroupA n` satisfy `(genA n i * genA n j) ^ 2 = 1`. -/
theorem genA_mul_sq_eq_one (n : ℕ) {i j : Fin (n + 1)}
    (h : j ≠ i ∧ j ≠ cycNext n i ∧ j ≠ cycPrev n i) : (genA n i * genA n j) ^ 2 = 1 := by
  simpa [genA, PresentedGroup.of, map_pow, map_mul] using
    PresentedGroup.one_of_mem (rels := affineWeylRelsA n) (Or.inr (Or.inr ⟨i, j, h, rfl⟩))

/-- Distant generators of `AffineWeylGroupA n` commute. -/
theorem genA_comm (n : ℕ) {i j : Fin (n + 1)}
    (h : j ≠ i ∧ j ≠ cycNext n i ∧ j ≠ cycPrev n i) :
    genA n i * genA n j = genA n j * genA n i :=
  comm_of_sq_eq_one (genA_sq n i) (genA_sq n j) (genA_mul_sq_eq_one n h)

/-- Adjacent generators of `AffineWeylGroupA n` satisfy `(genA n i * genA n j) ^ 3 = 1`. -/
theorem genA_mul_cube_eq_one (n : ℕ) {i j : Fin (n + 1)}
    (hadj : j = cycNext n i ∨ j = cycPrev n i) : (genA n i * genA n j) ^ 3 = 1 := by
  simpa [genA, PresentedGroup.of, map_pow, map_mul] using
    PresentedGroup.one_of_mem (rels := affineWeylRelsA n) (Or.inr (Or.inl ⟨i, j, hadj, rfl⟩))

/-- Adjacent generators of `AffineWeylGroupA n` satisfy the braid relation. -/
theorem genA_braid (n : ℕ) {i j : Fin (n + 1)} (hadj : j = cycNext n i ∨ j = cycPrev n i) :
    genA n i * genA n j * genA n i = genA n j * genA n i * genA n j :=
  braid_of_cube_eq_one (genA_sq n i) (genA_sq n j) (genA_mul_cube_eq_one n hadj)

/-- For `2 ≤ n`, the Coxeter action `AffineWeylGroupA n →* Equiv.Perm (Fin (n + 1) → ℝ)`. -/
def actionA (n : ℕ) (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ) :
    AffineWeylGroupA n →* Equiv.Perm (Fin (n + 1) → ℝ) :=
  PresentedGroup.toGroup (f := reflA n μ) fun r hr ↦ by
    rcases hr with ⟨i, rfl⟩ | ⟨i, j, hadj, rfl⟩ | ⟨i, j, hsep, rfl⟩
    · simp [reflA_sq]
    · simp [reflA_mul_cube_eq_one hn μ hadj]
    · simp [reflA_mul_sq_eq_one hn μ hsep.1 hsep.2.1 hsep.2.2]

@[simp] theorem actionA_genA (n : ℕ) (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    actionA n hn μ (genA n i) = reflA n μ i := PresentedGroup.toGroup.of _

/-- Defining formula for `AffineWeyl.actionA`. -/
theorem actionA_def (n : ℕ) (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ) :
    actionA n hn μ = PresentedGroup.toGroup (f := reflA n μ) (fun r hr ↦ by
      rcases hr with ⟨i, rfl⟩ | ⟨i, j, hadj, rfl⟩ | ⟨i, j, hsep, rfl⟩
      · simp [reflA_sq]
      · simp [reflA_mul_cube_eq_one hn μ hadj]
      · simp [reflA_mul_sq_eq_one hn μ hsep.1 hsep.2.1 hsep.2.2]) := rfl

/-- Defining Coxeter relations of type $\mathbf{C}_n^{(1),t}$ in `FreeGroup (Fin (n + 1))`. -/
def affineWeylRelsCt (n : ℕ) : Set (FreeGroup (Fin (n + 1))) :=
  {r | (∃ i : Fin (n + 1), r = FreeGroup.of i ^ 2) ∨
    (∃ i j : Fin (n + 1), (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
      r = (FreeGroup.of i * FreeGroup.of j) ^ 2) ∨
    (∃ i j : Fin (n + 1), 1 ≤ i.val ∧ j.val = i.val + 1 ∧ j.val < n ∧
      r = (FreeGroup.of i * FreeGroup.of j) ^ 3) ∨
    (∃ hn : 2 ≤ n, r = (FreeGroup.of ⟨1, by omega⟩ * FreeGroup.of ⟨0, by omega⟩) ^ 4) ∨
    (∃ hn : 2 ≤ n, r = (FreeGroup.of ⟨n - 1, by omega⟩ * FreeGroup.of ⟨n, by omega⟩) ^ 4)}

theorem affineWeylRelsCt_def (n : ℕ) : affineWeylRelsCt n =
    {r | (∃ i, r = FreeGroup.of i ^ 2) ∨
      (∃ i j, (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
        r = (FreeGroup.of i * FreeGroup.of j) ^ 2) ∨
      (∃ i j, 1 ≤ i.val ∧ j.val = i.val + 1 ∧ j.val < n ∧
        r = (FreeGroup.of i * FreeGroup.of j) ^ 3) ∨
      (∃ hn : 2 ≤ n, r = (FreeGroup.of ⟨1, by omega⟩ * FreeGroup.of ⟨0, by omega⟩) ^ 4) ∨
      (∃ hn : 2 ≤ n, r = (FreeGroup.of ⟨n - 1, by omega⟩ * FreeGroup.of ⟨n, by omega⟩) ^ 4)} := rfl

/-- The affine Weyl group $\mathbf{G}_{\mathbf{C}^t}$ of type $\mathbf{C}_n^{(1),t}$. -/
abbrev AffineWeylGroupCt (n : ℕ) := PresentedGroup (affineWeylRelsCt n)

/-- The `i`-th Coxeter generator of `AffineWeylGroupCt n`. -/
def genCt (n : ℕ) (i : Fin (n + 1)) : AffineWeylGroupCt n := PresentedGroup.of i

theorem genCt_def (n : ℕ) (i : Fin (n + 1)) : genCt n i = PresentedGroup.of i := rfl

@[simp] theorem genCt_sq (n : ℕ) (i : Fin (n + 1)) : genCt n i ^ 2 = 1 := by
  simpa [genCt, PresentedGroup.of, map_pow] using
    PresentedGroup.one_of_mem (rels := affineWeylRelsCt n) (Or.inl ⟨i, rfl⟩)
@[simp] theorem genCt_mul_self (n : ℕ) (i : Fin (n + 1)) : genCt n i * genCt n i = 1 := by
  rw [← sq, genCt_sq]
@[simp] theorem genCt_inv (n : ℕ) (i : Fin (n + 1)) : (genCt n i)⁻¹ = genCt n i :=
  inv_eq_of_mul_eq_one_right (genCt_mul_self n i)

/-- Distant generators of `AffineWeylGroupCt n` satisfy `(genCt n i * genCt n j) ^ 2 = 1`. -/
theorem genCt_mul_sq_eq_one (n : ℕ) {i j : Fin (n + 1)}
    (hsep : i.val + 1 < j.val ∨ j.val + 1 < i.val) : (genCt n i * genCt n j) ^ 2 = 1 := by
  simpa [genCt, PresentedGroup.of, map_pow, map_mul] using
    PresentedGroup.one_of_mem (rels := affineWeylRelsCt n) (Or.inr (Or.inl ⟨i, j, hsep, rfl⟩))

/-- Distant generators of `AffineWeylGroupCt n` commute. -/
theorem genCt_comm (n : ℕ) {i j : Fin (n + 1)} (hsep : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    genCt n i * genCt n j = genCt n j * genCt n i :=
  comm_of_sq_eq_one (genCt_sq n i) (genCt_sq n j) (genCt_mul_sq_eq_one n hsep)

/-- Interior adjacent generators of `AffineWeylGroupCt n` satisfy the braid relation. -/
theorem genCt_braid (n : ℕ) {i j : Fin (n + 1)}
    (hadj : (1 ≤ i.val ∧ j.val = i.val + 1 ∧ j.val < n) ∨
      (1 ≤ j.val ∧ i.val = j.val + 1 ∧ i.val < n)) :
    genCt n i * genCt n j * genCt n i = genCt n j * genCt n i * genCt n j := by
  rcases hadj with ⟨hi, hij, hj⟩ | ⟨hj, hji, hi⟩
  · have h3 : (genCt n i * genCt n j) ^ 3 = 1 := by
      simpa [genCt, PresentedGroup.of, map_pow, map_mul] using PresentedGroup.one_of_mem
        (rels := affineWeylRelsCt n) (Or.inr (Or.inr (Or.inl ⟨i, j, hi, hij, hj, rfl⟩)))
    exact braid_of_cube_eq_one (genCt_sq n i) (genCt_sq n j) h3
  · have h3 : (genCt n j * genCt n i) ^ 3 = 1 := by
      simpa [genCt, PresentedGroup.of, map_pow, map_mul] using PresentedGroup.one_of_mem
        (rels := affineWeylRelsCt n) (Or.inr (Or.inr (Or.inl ⟨j, i, hj, hji, hi, rfl⟩)))
    exact (braid_of_cube_eq_one (genCt_sq n j) (genCt_sq n i) h3).symm

/-- For `2 ≤ n`, `(genCt n 1 * genCt n 0) ^ 4 = 1`. -/
theorem genCt_edge_zero {n : ℕ} (hn : 2 ≤ n) :
    (genCt n ⟨1, by omega⟩ * genCt n ⟨0, by omega⟩) ^ 4 = 1 := by
  simpa [genCt, PresentedGroup.of, map_pow, map_mul] using PresentedGroup.one_of_mem
    (rels := affineWeylRelsCt n) (Or.inr (Or.inr (Or.inr (Or.inl ⟨hn, rfl⟩))))

/-- For `2 ≤ n`, `(genCt n (n - 1) * genCt n n) ^ 4 = 1`. -/
theorem genCt_edge_last {n : ℕ} (hn : 2 ≤ n) :
    (genCt n ⟨n - 1, by omega⟩ * genCt n ⟨n, by omega⟩) ^ 4 = 1 := by
  simpa [genCt, PresentedGroup.of, map_pow, map_mul] using PresentedGroup.one_of_mem
    (rels := affineWeylRelsCt n) (Or.inr (Or.inr (Or.inr (Or.inr ⟨hn, rfl⟩))))

/-- For `2 ≤ n`, the Coxeter action
`AffineWeylGroupCt n →* Equiv.Perm (Fin (n + 1) → ℝ)`. -/
def actionCt (n : ℕ) (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ) :
    AffineWeylGroupCt n →* Equiv.Perm (Fin (n + 1) → ℝ) :=
  PresentedGroup.toGroup (f := reflCt n μ) fun r hr ↦ by
    rcases hr with ⟨i, rfl⟩ | ⟨i, j, hsep, rfl⟩ | ⟨i, j, hi, hij, hj, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp [reflCt_sq]
    · simp [reflCt_mul_sq_eq_one hn μ hsep]
    · simp [reflCt_mul_cube_eq_one hn μ (Or.inl ⟨hi, hij, hj⟩)]
    · simpa using reflCt_edge_zero hn μ
    · simpa using reflCt_edge_last hn μ

@[simp] theorem actionCt_genCt (n : ℕ) (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : actionCt n hn μ (genCt n i) = reflCt n μ i :=
  PresentedGroup.toGroup.of _

/-- Defining formula for `AffineWeyl.actionCt`. -/
theorem actionCt_def (n : ℕ) (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ) :
    actionCt n hn μ = PresentedGroup.toGroup (f := reflCt n μ) (fun r hr ↦ by
      rcases hr with ⟨i, rfl⟩ | ⟨i, j, hsep, rfl⟩ | ⟨i, j, hi, hij, hj, rfl⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simp [reflCt_sq]
      · simp [reflCt_mul_sq_eq_one hn μ hsep]
      · simp [reflCt_mul_cube_eq_one hn μ (Or.inl ⟨hi, hij, hj⟩)]
      · simpa using reflCt_edge_zero hn μ
      · simpa using reflCt_edge_last hn μ) := rfl

/-! ### Section 3: Word Application, Orbits, and Simplest Chains -/

/-- Right-to-left application of `w : List (Fin (n + 1))` via `reflA n μ`. -/
def applyWordA (n : ℕ) (μ : Fin (n + 1) → ℝ) (w : List (Fin (n + 1)))
    (σ : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := w.foldr (fun i acc ↦ reflA n μ i acc) σ

theorem applyWordA_def (n : ℕ) (μ : Fin (n + 1) → ℝ) (w : List (Fin (n + 1)))
    (σ : Fin (n + 1) → ℝ) :
    applyWordA n μ w σ = w.foldr (fun i acc ↦ reflA n μ i acc) σ := rfl
@[simp, grind =] theorem applyWordA_nil (n : ℕ) (μ : Fin (n + 1) → ℝ)
    (σ : Fin (n + 1) → ℝ) : applyWordA n μ [] σ = σ := rfl
@[simp, grind =] theorem applyWordA_cons (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (w : List (Fin (n + 1))) (σ : Fin (n + 1) → ℝ) :
    applyWordA n μ (i :: w) σ = reflA n μ i (applyWordA n μ w σ) := rfl
@[simp] theorem applyWordA_append (n : ℕ) (μ : Fin (n + 1) → ℝ)
    (w₁ w₂ : List (Fin (n + 1))) (σ : Fin (n + 1) → ℝ) :
    applyWordA n μ (w₁ ++ w₂) σ = applyWordA n μ w₁ (applyWordA n μ w₂ σ) := by
  induction w₁ with | nil => rfl | cons i w₁ ih => simp [ih]
theorem applyWordA_singleton (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (σ : Fin (n + 1) → ℝ) : applyWordA n μ [i] σ = reflA n μ i σ := rfl

/-- Right-to-left application of `w : List (Fin (n + 1))` via `reflCt n μ`. -/
def applyWordCt (n : ℕ) (μ : Fin (n + 1) → ℝ) (w : List (Fin (n + 1)))
    (σ : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := w.foldr (fun i acc ↦ reflCt n μ i acc) σ

theorem applyWordCt_def (n : ℕ) (μ : Fin (n + 1) → ℝ) (w : List (Fin (n + 1)))
    (σ : Fin (n + 1) → ℝ) :
    applyWordCt n μ w σ = w.foldr (fun i acc ↦ reflCt n μ i acc) σ := rfl
@[simp, grind =] theorem applyWordCt_nil (n : ℕ) (μ : Fin (n + 1) → ℝ)
    (σ : Fin (n + 1) → ℝ) : applyWordCt n μ [] σ = σ := rfl
@[simp, grind =] theorem applyWordCt_cons (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (w : List (Fin (n + 1))) (σ : Fin (n + 1) → ℝ) :
    applyWordCt n μ (i :: w) σ = reflCt n μ i (applyWordCt n μ w σ) := rfl
@[simp] theorem applyWordCt_append (n : ℕ) (μ : Fin (n + 1) → ℝ)
    (w₁ w₂ : List (Fin (n + 1))) (σ : Fin (n + 1) → ℝ) :
    applyWordCt n μ (w₁ ++ w₂) σ = applyWordCt n μ w₁ (applyWordCt n μ w₂ σ) := by
  induction w₁ with | nil => rfl | cons i w₁ ih => simp [ih]
theorem applyWordCt_singleton (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (σ : Fin (n + 1) → ℝ) : applyWordCt n μ [i] σ = reflCt n μ i σ := rfl

/-- The affine Weyl orbit $\Gamma_{\mathbf{A}}(\bm{\mu})$ generated from `0` by `reflA n μ i`. -/
def orbitA (n : ℕ) (μ : Fin (n + 1) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {σ | ∃ w : List (Fin (n + 1)), applyWordA n μ w 0 = σ}

theorem orbitA_def (n : ℕ) (μ : Fin (n + 1) → ℝ) :
    orbitA n μ = {σ | ∃ w : List (Fin (n + 1)), applyWordA n μ w 0 = σ} := rfl
theorem mem_orbitA_iff {n : ℕ} {μ σ : Fin (n + 1) → ℝ} :
    σ ∈ orbitA n μ ↔ ∃ w : List (Fin (n + 1)), applyWordA n μ w 0 = σ := Iff.rfl
@[simp] theorem zero_mem_orbitA (n : ℕ) (μ : Fin (n + 1) → ℝ) :
    (0 : Fin (n + 1) → ℝ) ∈ orbitA n μ := ⟨[], rfl⟩
/-- `orbitA n μ` is closed under `reflA n μ i`. -/
theorem reflA_mem_orbitA {n : ℕ} {μ σ : Fin (n + 1) → ℝ} (h : σ ∈ orbitA n μ)
    (i : Fin (n + 1)) : reflA n μ i σ ∈ orbitA n μ := by
  rcases h with ⟨w, rfl⟩; exact ⟨i :: w, rfl⟩
/-- `orbitA n μ` is closed under `applyWordA n μ w`. -/
theorem applyWordA_mem_orbitA {n : ℕ} {μ σ : Fin (n + 1) → ℝ} (h : σ ∈ orbitA n μ)
    (w : List (Fin (n + 1))) : applyWordA n μ w σ ∈ orbitA n μ := by
  rcases h with ⟨w₀, rfl⟩; exact ⟨w ++ w₀, applyWordA_append n μ w w₀ 0⟩

/-- Induction principle for `orbitA n μ` along `reflA n μ i`. -/
@[elab_as_elim] theorem orbitA_induction {n : ℕ} {μ : Fin (n + 1) → ℝ}
    {P : (Fin (n + 1) → ℝ) → Prop} (h0 : P 0)
    (hrefl : ∀ {σ}, σ ∈ orbitA n μ → ∀ i : Fin (n + 1), P σ → P (reflA n μ i σ))
    {σ : Fin (n + 1) → ℝ} (hσ : σ ∈ orbitA n μ) : P σ := by
  rcases hσ with ⟨w, rfl⟩
  induction w with | nil => exact h0 | cons i w ih => exact hrefl ⟨w, rfl⟩ i ih

private lemma action_map_prod {n : ℕ} {G X : Type*} [Group G] (gen : Fin (n + 1) → G)
    (act : G →* Equiv.Perm X) (applyW : List (Fin (n + 1)) → X → X)
    (hnil : ∀ x, applyW [] x = x)
    (hcons : ∀ i w x, applyW (i :: w) x = act (gen i) (applyW w x))
    (w : List (Fin (n + 1))) (x : X) : act (w.map gen).prod x = applyW w x := by
  induction w with
  | nil => simp [hnil]
  | cons i w ih => rw [List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply, ih, hcons]

private lemma orbit_iff_action {n : ℕ} {G X : Type*} [Group G] (gen : Fin (n + 1) → G)
    (hgen_surj : Subgroup.closure (Set.range gen) = ⊤) (hgen_inv : ∀ i, (gen i)⁻¹ = gen i)
    (act : G →* Equiv.Perm X) (applyW : List (Fin (n + 1)) → X → X)
    (hnil : ∀ x, applyW [] x = x)
    (hcons : ∀ i w x, applyW (i :: w) x = act (gen i) (applyW w x))
    (x₀ x : X) :
    (∃ w : List (Fin (n + 1)), applyW w x₀ = x) ↔ ∃ g : G, act g x₀ = x := by
  have hrev (w : List (Fin (n + 1))) : (w.reverse.map gen).prod = (w.map gen).prod⁻¹ := by
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ih, List.map_cons, List.prod_cons, mul_inv_rev, hgen_inv i]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨(w.map gen).prod, action_map_prod gen act applyW hnil hcons w x₀⟩
  · rintro ⟨g, rfl⟩
    have hg : g ∈ Subgroup.closure (Set.range gen) := hgen_surj ▸ Subgroup.mem_top g
    have hprod : ∃ w : List (Fin (n + 1)), (w.map gen).prod = g := by
      induction hg using Subgroup.closure_induction with
      | mem _ hy => rcases hy with ⟨i, rfl⟩; exact ⟨[i], by simp⟩
      | one => exact ⟨[], by simp⟩
      | mul _ _ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨w₁, rfl⟩; rcases ih₂ with ⟨w₂, rfl⟩
        exact ⟨w₁ ++ w₂, by simp⟩
      | inv _ _ ih => rcases ih with ⟨w, rfl⟩; exact ⟨w.reverse, hrev w⟩
    rcases hprod with ⟨w, rfl⟩
    exact ⟨w, (action_map_prod gen act applyW hnil hcons w x₀).symm⟩

/-- For `2 ≤ n`, `orbitA n μ` coincides with the group orbit of `0` under `actionA n hn μ`. -/
theorem mem_orbitA_iff_actionA {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ) :
    σ ∈ orbitA n μ ↔ ∃ g : AffineWeylGroupA n, actionA n hn μ g 0 = σ :=
  orbit_iff_action (genA n) (PresentedGroup.closure_range_of _) (genA_inv n) (actionA n hn μ)
    (applyWordA n μ) (applyWordA_nil n μ) (fun i w x ↦ by simp) 0 σ

/-- The affine Weyl orbit $\Gamma_{\mathbf{C}^t}(\bm{\mu})$ generated from `0` by `reflCt`. -/
def orbitCt (n : ℕ) (μ : Fin (n + 1) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {σ | ∃ w : List (Fin (n + 1)), applyWordCt n μ w 0 = σ}

theorem orbitCt_def (n : ℕ) (μ : Fin (n + 1) → ℝ) :
    orbitCt n μ = {σ | ∃ w : List (Fin (n + 1)), applyWordCt n μ w 0 = σ} := rfl
theorem mem_orbitCt_iff {n : ℕ} {μ σ : Fin (n + 1) → ℝ} :
    σ ∈ orbitCt n μ ↔ ∃ w : List (Fin (n + 1)), applyWordCt n μ w 0 = σ := Iff.rfl
@[simp] theorem zero_mem_orbitCt (n : ℕ) (μ : Fin (n + 1) → ℝ) :
    (0 : Fin (n + 1) → ℝ) ∈ orbitCt n μ := ⟨[], rfl⟩
/-- `orbitCt n μ` is closed under `reflCt n μ i`. -/
theorem reflCt_mem_orbitCt {n : ℕ} {μ σ : Fin (n + 1) → ℝ} (h : σ ∈ orbitCt n μ)
    (i : Fin (n + 1)) : reflCt n μ i σ ∈ orbitCt n μ := by
  rcases h with ⟨w, rfl⟩; exact ⟨i :: w, rfl⟩
/-- `orbitCt n μ` is closed under `applyWordCt n μ w`. -/
theorem applyWordCt_mem_orbitCt {n : ℕ} {μ σ : Fin (n + 1) → ℝ} (h : σ ∈ orbitCt n μ)
    (w : List (Fin (n + 1))) : applyWordCt n μ w σ ∈ orbitCt n μ := by
  rcases h with ⟨w₀, rfl⟩; exact ⟨w ++ w₀, applyWordCt_append n μ w w₀ 0⟩

/-- Induction principle for `orbitCt n μ` along `reflCt n μ i`. -/
@[elab_as_elim] theorem orbitCt_induction {n : ℕ} {μ : Fin (n + 1) → ℝ}
    {P : (Fin (n + 1) → ℝ) → Prop} (h0 : P 0)
    (hrefl : ∀ {σ}, σ ∈ orbitCt n μ → ∀ i : Fin (n + 1), P σ → P (reflCt n μ i σ))
    {σ : Fin (n + 1) → ℝ} (hσ : σ ∈ orbitCt n μ) : P σ := by
  rcases hσ with ⟨w, rfl⟩
  induction w with | nil => exact h0 | cons i w ih => exact hrefl ⟨w, rfl⟩ i ih

/-- For `2 ≤ n`, `orbitCt n μ` coincides with the group orbit of `0` under `actionCt n hn μ`. -/
theorem mem_orbitCt_iff_actionCt {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ) :
    σ ∈ orbitCt n μ ↔ ∃ g : AffineWeylGroupCt n, actionCt n hn μ g 0 = σ :=
  orbit_iff_action (genCt n) (PresentedGroup.closure_range_of _) (genCt_inv n) (actionCt n hn μ)
    (applyWordCt n μ) (applyWordCt_nil n μ) (fun i w x ↦ by simp) 0 σ

/-- A generator word `w` is a simplest chain of type $\mathbf{A}$ for `μ` if no strictly shorter
word produces the same vector `applyWordA n μ w 0`. -/
def IsSimplestChainA (n : ℕ) (μ : Fin (n + 1) → ℝ) (w : List (Fin (n + 1))) : Prop :=
  ∀ w' : List (Fin (n + 1)), w'.length < w.length → applyWordA n μ w' 0 ≠ applyWordA n μ w 0

theorem isSimplestChainA_def (n : ℕ) (μ : Fin (n + 1) → ℝ) (w : List (Fin (n + 1))) :
    IsSimplestChainA n μ w = (∀ w' : List (Fin (n + 1)), w'.length < w.length →
      applyWordA n μ w' 0 ≠ applyWordA n μ w 0) := rfl
@[simp, grind =] theorem isSimplestChainA_iff (n : ℕ) (μ : Fin (n + 1) → ℝ)
    (w : List (Fin (n + 1))) : IsSimplestChainA n μ w ↔
      ∀ w' : List (Fin (n + 1)), w'.length < w.length →
        applyWordA n μ w' 0 ≠ applyWordA n μ w 0 := Iff.rfl

private lemma exists_min_length_word {n : ℕ} {α : Type*} (eval : List α → Fin (n + 1) → ℝ)
    {σ : Fin (n + 1) → ℝ} (hσ : ∃ w, eval w = σ) :
    ∃ w : List α, (∀ w', w'.length < w.length → eval w' ≠ eval w) ∧ eval w = σ := by
  classical
  have hex : ∃ k : ℕ, ∃ w : List α, w.length = k ∧ eval w = σ := by
    rcases hσ with ⟨w, hw⟩; exact ⟨w.length, w, rfl, hw⟩
  obtain ⟨w, hlen, hw⟩ := Nat.find_spec hex
  exact ⟨w, fun w' hlt heq ↦ Nat.find_min hex (hlen ▸ hlt) ⟨w', rfl, heq.trans hw⟩, hw⟩

/-- Every element of `orbitA n μ` is realized by a simplest chain. -/
theorem exists_simplestChainA_of_mem_orbitA {n : ℕ} {μ σ : Fin (n + 1) → ℝ}
    (hσ : σ ∈ orbitA n μ) :
    ∃ w : List (Fin (n + 1)), IsSimplestChainA n μ w ∧ applyWordA n μ w 0 = σ :=
  exists_min_length_word (fun w ↦ applyWordA n μ w 0) hσ

/-- A generator word `w` is a simplest chain of type $\mathbf{C}^t$ for `μ` if no strictly
shorter word produces the same vector `applyWordCt n μ w 0`. -/
def IsSimplestChainCt (n : ℕ) (μ : Fin (n + 1) → ℝ) (w : List (Fin (n + 1))) : Prop :=
  ∀ w' : List (Fin (n + 1)), w'.length < w.length →
    applyWordCt n μ w' 0 ≠ applyWordCt n μ w 0

theorem isSimplestChainCt_def (n : ℕ) (μ : Fin (n + 1) → ℝ) (w : List (Fin (n + 1))) :
    IsSimplestChainCt n μ w = (∀ w' : List (Fin (n + 1)), w'.length < w.length →
      applyWordCt n μ w' 0 ≠ applyWordCt n μ w 0) := rfl
@[simp, grind =] theorem isSimplestChainCt_iff (n : ℕ) (μ : Fin (n + 1) → ℝ)
    (w : List (Fin (n + 1))) : IsSimplestChainCt n μ w ↔
      ∀ w' : List (Fin (n + 1)), w'.length < w.length →
        applyWordCt n μ w' 0 ≠ applyWordCt n μ w 0 := Iff.rfl

/-- Every element of `orbitCt n μ` is realized by a simplest chain. -/
theorem exists_simplestChainCt_of_mem_orbitCt {n : ℕ} {μ σ : Fin (n + 1) → ℝ}
    (hσ : σ ∈ orbitCt n μ) :
    ∃ w : List (Fin (n + 1)), IsSimplestChainCt n μ w ∧ applyWordCt n μ w 0 = σ :=
  exists_min_length_word (fun w ↦ applyWordCt n μ w 0) hσ

/-! ### Section 4: Pohozaev Invariance and Even-Integer Parity -/

private lemma cartanRefl_quad_invariant {n : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (w : Fin (n + 1) → ℝ) (hdiag : ∀ i, K i i = 2)
    (hsymm : ∀ j k, w j * (K j k : ℝ) = w k * (K k j : ℝ))
    (μ σ σ' : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (hσ' : ∀ j, σ' j = if j = i then 2 * μ i - ∑ t, (K i t : ℝ) * σ t + σ i else σ j) :
    (∑ j, w j * σ' j * (∑ k, (K j k : ℝ) * σ' k - 2 * μ j) -
        2 * ∑ j, w j * μ j * σ' j) =
      (∑ j, w j * σ j * (∑ k, (K j k : ℝ) * σ k - 2 * μ j) -
        2 * ∑ j, w j * μ j * σ j) := by
  have hQ (τ : Fin (n + 1) → ℝ) :
      ∑ j, w j * τ j * (∑ k, (K j k : ℝ) * τ k - 2 * μ j) - 2 * ∑ j, w j * μ j * τ j =
      (∑ j, ∑ k, w j * (K j k : ℝ) * τ j * τ k) - 4 * ∑ j, w j * μ j * τ j := by
    have hpt (j : Fin (n + 1)) : w j * τ j * (∑ k, (K j k : ℝ) * τ k - 2 * μ j) -
        2 * (w j * μ j * τ j) =
        (∑ k, w j * (K j k : ℝ) * τ j * τ k) - 4 * (w j * μ j * τ j) := by
      rw [mul_sub, Finset.mul_sum]
      have hs : ∑ k, w j * τ j * ((K j k : ℝ) * τ k) =
          ∑ k, w j * (K j k : ℝ) * τ j * τ k := Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs]; ring
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hpt j
  have hsplit (τ : Fin (n + 1) → ℝ) : ∑ j, ∑ k, w j * (K j k : ℝ) * τ j * τ k =
      2 * w i * τ i ^ 2 + 2 * w i * τ i * ∑ k ∈ Finset.univ.erase i, (K i k : ℝ) * τ k +
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
        w j * (K j k : ℝ) * τ j * τ k := by
    have h1 : ∑ k, w i * (K i k : ℝ) * τ i * τ k =
        2 * w i * τ i ^ 2 + w i * τ i * ∑ k ∈ Finset.univ.erase i, (K i k : ℝ) * τ k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag, Finset.mul_sum]
      congr 1; · push_cast; ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 (j : Fin (n + 1)) : ∑ k, w j * (K j k : ℝ) * τ j * τ k =
        w i * (K i j : ℝ) * τ j * τ i +
          ∑ k ∈ Finset.univ.erase i, w j * (K j k : ℝ) * τ j * τ k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hsymm j i]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h1]
    simp_rw [h2, Finset.sum_add_distrib]
    have h3 : ∑ j ∈ Finset.univ.erase i, w i * (K i j : ℝ) * τ j * τ i =
        w i * τ i * ∑ j ∈ Finset.univ.erase i, (K i j : ℝ) * τ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h3]; ring
  have hlin : ∑ j, w j * μ j * σ' j - ∑ j, w j * μ j * σ j =
      w i * μ i * (σ' i - σ i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hz : ∑ j ∈ Finset.univ.erase i, (w j * μ j * σ' j - w j * μ j * σ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hσ' j, ite_eq_right (Finset.mem_erase.mp hj).1, sub_self]
    rw [hz, add_zero]; ring
  have her : ∑ k ∈ Finset.univ.erase i, (K i k : ℝ) * σ' k =
      ∑ k ∈ Finset.univ.erase i, (K i k : ℝ) * σ k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hσ' k, ite_eq_right (Finset.mem_erase.mp hk).1]
  have hdd : ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
        w j * (K j k : ℝ) * σ' j * σ' k =
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
        w j * (K j k : ℝ) * σ j * σ k :=
    Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ by
      rw [hσ' j, ite_eq_right (Finset.mem_erase.mp hj).1,
        hσ' k, ite_eq_right (Finset.mem_erase.mp hk).1]
  have hsum : σ' i + σ i + ∑ k ∈ Finset.univ.erase i, (K i k : ℝ) * σ k = 2 * μ i := by
    have hsp : ∑ t : Fin (n + 1), (K i t : ℝ) * σ t =
        2 * σ i + ∑ k ∈ Finset.univ.erase i, (K i k : ℝ) * σ k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag]; norm_num
    have hsi := hσ' i; rw [ite_eq_left rfl] at hsi; linarith
  rw [hQ σ', hQ σ, hsplit σ', hsplit σ, her, hdd]
  linear_combination 2 * w i * (σ' i - σ i) * hsum - 4 * hlin

/-- For `2 ≤ n`, `reflA n μ i` preserves `SatisfiesPohozaevA n μ`. -/
theorem satisfiesPohozaevA_reflA_iff {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    SatisfiesPohozaevA n μ (reflA n μ i σ) ↔ SatisfiesPohozaevA n μ σ := by
  rw [satisfiesPohozaevA_iff_cartan hn, satisfiesPohozaevA_iff_cartan hn]
  have hinv := cartanRefl_quad_invariant (affineCartanA n) (fun _ ↦ 1)
    (fun k ↦ by simp) (fun j k ↦ by
      rw [one_mul, one_mul]; exact congrArg Int.cast ((affineCartanA_isSymm n).apply k j))
    μ σ (reflA n μ i σ) i (reflA_apply n μ i σ)
  simp only [one_mul] at hinv; constructor <;> intro h <;> linarith

/-- For `2 ≤ n`, every vector in `orbitA n μ` satisfies `SatisfiesPohozaevA n μ`. -/
theorem satisfiesPohozaevA_of_mem_orbitA {n : ℕ} (hn : 2 ≤ n) {μ σ : Fin (n + 1) → ℝ}
    (h : σ ∈ orbitA n μ) : SatisfiesPohozaevA n μ σ :=
  orbitA_induction (by simp [satisfiesPohozaevA_iff])
    (fun _ i ih ↦ (satisfiesPohozaevA_reflA_iff hn μ _ i).mpr ih) h

/-- For `2 ≤ n`, `reflCt n μ i` preserves `SatisfiesPohozaevCt n μ`. -/
theorem satisfiesPohozaevCt_reflCt_iff {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    SatisfiesPohozaevCt n μ (reflCt n μ i σ) ↔ SatisfiesPohozaevCt n μ σ := by
  rw [satisfiesPohozaevCt_iff_cartan hn, satisfiesPohozaevCt_iff_cartan hn]
  have hsymm (j k : Fin (n + 1)) :
      (ctWeight n j : ℝ) * (affineCartanCt n j k : ℝ) =
        (ctWeight n k : ℝ) * (affineCartanCt n k j : ℝ) := by
    norm_cast; simp only [ctWeight_apply, affineCartanCt_apply]
    by_cases hjk : j = k
    · subst hjk; rfl
    · simp only [hjk, ↓reduceIte, Ne.symm hjk]; split_ifs <;> omega
  have hinv := cartanRefl_quad_invariant (affineCartanCt n) (fun k ↦ (ctWeight n k : ℝ))
    (fun k ↦ by simp) hsymm μ σ (reflCt n μ i σ) i (reflCt_apply n μ i σ)
  constructor <;> intro h <;> linarith

/-- For `2 ≤ n`, every vector in `orbitCt n μ` satisfies `SatisfiesPohozaevCt n μ`. -/
theorem satisfiesPohozaevCt_of_mem_orbitCt {n : ℕ} (hn : 2 ≤ n) {μ σ : Fin (n + 1) → ℝ}
    (h : σ ∈ orbitCt n μ) : SatisfiesPohozaevCt n μ σ :=
  orbitCt_induction (by simp [satisfiesPohozaevCt_iff])
    (fun _ i ih ↦ (satisfiesPohozaevCt_reflCt_iff hn μ _ i).mpr ih) h

private lemma cartanRefl_even_int {n : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    {μ σ σ' : Fin (n + 1) → ℝ} (hμ : ∀ i, ∃ a : ℤ, μ i = a)
    (hσ : ∀ j, ∃ m : ℤ, σ j = 2 * (m : ℝ)) (i : Fin (n + 1))
    (hσ' : ∀ j, σ' j = if j = i then 2 * μ i - ∑ t, (K i t : ℝ) * σ t + σ i else σ j) :
    ∀ j, ∃ m : ℤ, σ' j = 2 * (m : ℝ) := by
  choose a ha using hμ; choose m hm using hσ; intro j
  by_cases hji : j = i
  · subst hji; refine ⟨a j - ∑ t : Fin (n + 1), K j t * m t + m j, ?_⟩
    rw [hσ' j, ite_eq_left rfl, ha j, hm j]; simp_rw [hm]; push_cast
    rw [show ∑ t, (K j t : ℝ) * (2 * (m t : ℝ)) = 2 * ∑ t, (K j t : ℝ) * (m t : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  · exact ⟨m j, by rw [hσ' j, ite_eq_right hji, hm j]⟩

/-- If every entry of `μ` is an integer, every entry of `σ ∈ orbitA n μ` is an even integer. -/
theorem exists_even_int_of_mem_orbitA_int {n : ℕ} {μ σ : Fin (n + 1) → ℝ}
    (hμ : ∀ i, ∃ a : ℤ, μ i = a) (hσ : σ ∈ orbitA n μ) :
    ∀ i, ∃ m : ℤ, σ i = 2 * (m : ℝ) :=
  orbitA_induction (fun _ ↦ ⟨0, by simp⟩)
    (fun _ i ih ↦ cartanRefl_even_int (affineCartanA n) hμ ih i (reflA_apply n μ i _)) hσ

/-- Every coordinate of `σ ∈ orbitA n (fun _ ↦ 1)` is an even integer. -/
theorem exists_even_int_of_mem_orbitA_one {n : ℕ} {σ : Fin (n + 1) → ℝ}
    (hσ : σ ∈ orbitA n (fun _ ↦ 1)) : ∀ i, ∃ m : ℤ, σ i = 2 * (m : ℝ) :=
  exists_even_int_of_mem_orbitA_int (fun _ ↦ ⟨1, by simp⟩) hσ

/-- If every entry of `μ` is an integer, every entry of `σ ∈ orbitCt n μ`
is an even integer. -/
theorem exists_even_int_of_mem_orbitCt_int {n : ℕ} {μ σ : Fin (n + 1) → ℝ}
    (hμ : ∀ i, ∃ a : ℤ, μ i = a) (hσ : σ ∈ orbitCt n μ) :
    ∀ i, ∃ m : ℤ, σ i = 2 * (m : ℝ) :=
  orbitCt_induction (fun _ ↦ ⟨0, by simp⟩)
    (fun _ i ih ↦ cartanRefl_even_int (affineCartanCt n) hμ ih i (reflCt_apply n μ i _)) hσ

/-- Every coordinate of `σ ∈ orbitCt n (fun _ ↦ 1)` is an even integer. -/
theorem exists_even_int_of_mem_orbitCt_one {n : ℕ} {σ : Fin (n + 1) → ℝ}
    (hσ : σ ∈ orbitCt n (fun _ ↦ 1)) : ∀ i, ∃ m : ℤ, σ i = 2 * (m : ℝ) :=
  exists_even_int_of_mem_orbitCt_int (fun _ ↦ ⟨1, by simp⟩) hσ

/-! ### Section 5: Matrix Orbit, Vieta Nonnegativity, and Pohozaev Characterization -/

/-- Matrix-level simple reflection of type $\mathbf{A}_n^{(1)}$ updating row `i` of `N`. -/
def matReflA (n : ℕ) (i : Fin (n + 1)) (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun r j ↦ if r = i then
    (if i = j then 1 else 0) - ∑ s : Fin (n + 1), affineCartanA n i s * N s j + N i j else N r j

theorem matReflA_def (n : ℕ) (i : Fin (n + 1)) (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    matReflA n i N = Matrix.of fun r j ↦ if r = i then
      (if i = j then 1 else 0) - ∑ s : Fin (n + 1), affineCartanA n i s * N s j + N i j
      else N r j := rfl
@[simp, grind =] theorem matReflA_apply (n : ℕ) (i : Fin (n + 1))
    (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (r j : Fin (n + 1)) :
    matReflA n i N r j = if r = i then
      (if i = j then 1 else 0) - ∑ s : Fin (n + 1), affineCartanA n i s * N s j + N i j
      else N r j := rfl
/-- Evaluation of `matReflA n i N` on row `i`. -/
theorem matReflA_apply_self (n : ℕ) (i : Fin (n + 1)) (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (j : Fin (n + 1)) : matReflA n i N i j =
      (if i = j then 1 else 0) - ∑ s : Fin (n + 1), affineCartanA n i s * N s j + N i j :=
  ite_eq_left rfl
/-- Evaluation of `matReflA n i N` on row `r ≠ i`. -/
theorem matReflA_apply_ne (n : ℕ) {i r : Fin (n + 1)} (hr : r ≠ i)
    (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (j : Fin (n + 1)) :
    matReflA n i N r j = N r j := ite_eq_right hr

@[simp] theorem matReflA_involutive (n : ℕ) (i : Fin (n + 1))
    (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : matReflA n i (matReflA n i N) = N := by
  ext r j; by_cases hri : r = i
  · subst hri
    have hsp (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
        ∑ s : Fin (n + 1), affineCartanA n r s * M s j =
          2 * M r j + ∑ s ∈ Finset.univ.erase r, affineCartanA n r s * M s j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), affineCartanA_apply, ite_eq_left rfl]
    have her : ∑ s ∈ Finset.univ.erase r, affineCartanA n r s * matReflA n r N s j =
        ∑ s ∈ Finset.univ.erase r, affineCartanA n r s * N s j :=
      Finset.sum_congr rfl fun s hs ↦ by rw [matReflA_apply_ne n (Finset.mem_erase.mp hs).1]
    have hm := matReflA_apply_self n r N j
    rw [matReflA_apply_self, hsp, her]; linarith [hsp N]
  · rw [matReflA_apply_ne n hri, matReflA_apply_ne n hri]

/-- For `2 ≤ n`, row `i` of `matReflA n i N` equals
`(if i = j then 1 else 0) + N (cycPrev n i) j + N (cycNext n i) j - N i j`. -/
theorem matReflA_apply_eq_add_cyc {n : ℕ} (hn : 2 ≤ n) (i : Fin (n + 1))
    (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (j : Fin (n + 1)) :
    matReflA n i N i j =
      (if i = j then 1 else 0) + N (cycPrev n i) j + N (cycNext n i) j - N i j := by
  have hm := affineCartanA_mulVec_apply hn (fun s ↦ N s j) i
  simp only [Int.cast_id] at hm; rw [matReflA_apply_self, hm]; ring

/-- Linear evaluation `σ_i = 2 ∑_j N_{i j} μ_j` associated with `N`. -/
def matEval (n : ℕ) (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (μ : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ := fun i ↦ 2 * ∑ j : Fin (n + 1), (N i j : ℝ) * μ j

theorem matEval_def (n : ℕ) (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (μ : Fin (n + 1) → ℝ) :
    matEval n N μ = fun i ↦ 2 * ∑ j : Fin (n + 1), (N i j : ℝ) * μ j := rfl
@[simp, grind =] theorem matEval_apply (n : ℕ) (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    matEval n N μ i = 2 * ∑ j : Fin (n + 1), (N i j : ℝ) * μ j := rfl
@[simp] theorem matEval_zero (n : ℕ) (μ : Fin (n + 1) → ℝ) : matEval n 0 μ = 0 := by
  ext i; simp [matEval]

/-- Matrix reflection `matReflA` intertwines `matEval` with `reflA`. -/
theorem matEval_matReflA (n : ℕ) (i : Fin (n + 1))
    (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (μ : Fin (n + 1) → ℝ) :
    matEval n (matReflA n i N) μ = reflA n μ i (matEval n N μ) := by
  ext r; by_cases hri : r = i
  · subst hri; rw [matEval_apply, reflA_apply_self]
    have hrow (j : Fin (n + 1)) : ((matReflA n r N r j : ℤ) : ℝ) * μ j =
        ((if r = j then μ j else 0) -
          ∑ s : Fin (n + 1), (affineCartanA n r s : ℝ) * ((N s j : ℝ) * μ j)) +
          (N r j : ℝ) * μ j := by
      rw [matReflA_apply_self]; push_cast; rw [add_mul, sub_mul, Finset.sum_mul]
      rw [show (if r = j then (1 : ℝ) else 0) * μ j = if r = j then μ j else 0 by
        split_ifs <;> simp]
      congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ r)]
    rw [Finset.sum_comm]
    simp_rw [show ∀ s, (∑ j, (affineCartanA n r s : ℝ) * ((N s j : ℝ) * μ j)) =
        (affineCartanA n r s : ℝ) * ∑ j, (N s j : ℝ) * μ j from fun s ↦ by
          rw [← Finset.mul_sum],
      matEval_apply]
    rw [show ∑ s, (affineCartanA n r s : ℝ) * (2 * ∑ j, (N s j : ℝ) * μ j) =
        2 * ∑ s, (affineCartanA n r s : ℝ) * ∑ j, (N s j : ℝ) * μ j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  · rw [matEval_apply, reflA_apply_ne n μ hri, matEval_apply]
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun j _ ↦ by rw [matReflA_apply_ne n hri])

/-- Right-to-left application of `w : List (Fin (n + 1))` via `matReflA n`. -/
def applyMatWordA (n : ℕ) (w : List (Fin (n + 1))) (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := w.foldr (matReflA n) N

theorem applyMatWordA_def (n : ℕ) (w : List (Fin (n + 1)))
    (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    applyMatWordA n w N = w.foldr (matReflA n) N := rfl
@[simp, grind =] theorem applyMatWordA_nil (n : ℕ) (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    applyMatWordA n [] N = N := rfl
@[simp, grind =] theorem applyMatWordA_cons (n : ℕ) (i : Fin (n + 1)) (w : List (Fin (n + 1)))
    (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    applyMatWordA n (i :: w) N = matReflA n i (applyMatWordA n w N) := rfl
@[simp] theorem applyMatWordA_append (n : ℕ) (w₁ w₂ : List (Fin (n + 1)))
    (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    applyMatWordA n (w₁ ++ w₂) N = applyMatWordA n w₁ (applyMatWordA n w₂ N) := by
  induction w₁ with | nil => rfl | cons i w₁ ih => simp [ih]

/-- Word evaluation `matEval` intertwines `applyMatWordA` with `applyWordA`. -/
theorem matEval_applyMatWordA (n : ℕ) (w : List (Fin (n + 1)))
    (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (μ : Fin (n + 1) → ℝ) :
    matEval n (applyMatWordA n w N) μ = applyWordA n μ w (matEval n N μ) := by
  induction w with | nil => rfl | cons i w ih => simp [matEval_matReflA, ih]

/-- The matrix orbit generated from `0` by simple reflections `matReflA n i`. -/
def matOrbitA (n : ℕ) : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :=
  {N | ∃ w : List (Fin (n + 1)), applyMatWordA n w 0 = N}

theorem matOrbitA_def (n : ℕ) :
    matOrbitA n = {N | ∃ w : List (Fin (n + 1)), applyMatWordA n w 0 = N} := rfl
theorem mem_matOrbitA_iff {n : ℕ} {N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} :
    N ∈ matOrbitA n ↔ ∃ w : List (Fin (n + 1)), applyMatWordA n w 0 = N := Iff.rfl
@[simp] theorem zero_mem_matOrbitA (n : ℕ) :
    (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) ∈ matOrbitA n := ⟨[], rfl⟩
/-- `matOrbitA n` is closed under `matReflA n i`. -/
theorem matReflA_mem_matOrbitA {n : ℕ} {N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (h : N ∈ matOrbitA n) (i : Fin (n + 1)) : matReflA n i N ∈ matOrbitA n := by
  rcases h with ⟨w, rfl⟩; exact ⟨i :: w, rfl⟩

/-- Induction principle for `matOrbitA n` along `matReflA n i`. -/
@[elab_as_elim] theorem matOrbitA_induction {n : ℕ}
    {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ → Prop} (h0 : P 0)
    (hrefl : ∀ {N}, N ∈ matOrbitA n → ∀ i : Fin (n + 1), P N → P (matReflA n i N))
    {N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hN : N ∈ matOrbitA n) : P N := by
  rcases hN with ⟨w, rfl⟩
  induction w with | nil => exact h0 | cons i w ih => exact hrefl ⟨w, rfl⟩ i ih

/-- Evaluating `N ∈ matOrbitA n` at `μ` yields an element of `orbitA n μ`. -/
theorem matEval_mem_orbitA {n : ℕ} {N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hN : N ∈ matOrbitA n) (μ : Fin (n + 1) → ℝ) : matEval n N μ ∈ orbitA n μ := by
  rcases hN with ⟨w, rfl⟩; exact ⟨w, by simpa using (matEval_applyMatWordA n w 0 μ).symm⟩

/-- Every element of `orbitA n μ` arises as `matEval n N μ` for some `N ∈ matOrbitA n`. -/
theorem exists_matOrbitA_eq_of_mem_orbitA {n : ℕ} {μ σ : Fin (n + 1) → ℝ}
    (hσ : σ ∈ orbitA n μ) : ∃ N ∈ matOrbitA n, matEval n N μ = σ := by
  rcases hσ with ⟨w, rfl⟩
  exact ⟨applyMatWordA n w 0, ⟨w, rfl⟩, by simpa using matEval_applyMatWordA n w 0 μ⟩

/-- The set $\Gamma_N^{\mathbf{A}}$ of entrywise nonnegative matrices `N` whose evaluation
`matEval n N μ` satisfies `SatisfiesPohozaevA n μ` for every `μ`. -/
def matPohozaevSetA (n : ℕ) : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :=
  {N | (∀ i j, 0 ≤ N i j) ∧
    ∀ μ : Fin (n + 1) → ℝ, SatisfiesPohozaevA n μ (matEval n N μ)}

theorem matPohozaevSetA_def (n : ℕ) : matPohozaevSetA n = {N | (∀ i j, 0 ≤ N i j) ∧
    ∀ μ : Fin (n + 1) → ℝ, SatisfiesPohozaevA n μ (matEval n N μ)} := rfl
@[simp, grind =] theorem mem_matPohozaevSetA_iff {n : ℕ}
    {N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} : N ∈ matPohozaevSetA n ↔
      (∀ i j, 0 ≤ N i j) ∧ ∀ μ, SatisfiesPohozaevA n μ (matEval n N μ) := Iff.rfl
theorem zero_mem_matPohozaevSetA (n : ℕ) :
    (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) ∈ matPohozaevSetA n :=
  ⟨fun _ _ ↦ le_refl 0, fun _ ↦ by simp [satisfiesPohozaevA_iff]⟩

private lemma matPohozaevSetA_col_sq_sum {n : ℕ} {N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hN : N ∈ matPohozaevSetA n) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), (N i j - N (cycNext n i) j) ^ 2 = 2 * N j j := by
  let μ₀ : Fin (n + 1) → ℝ := Pi.single j (1 : ℝ)
  have hp := hN.2 μ₀; rw [satisfiesPohozaevA_iff] at hp
  have heval (i : Fin (n + 1)) : matEval n N μ₀ i = 2 * (N i j : ℝ) := by
    rw [matEval_apply, Finset.sum_eq_single j (fun k _ hkj ↦ by simp [μ₀, hkj])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    dsimp only [μ₀]; rw [Pi.single_eq_same, mul_one]
  have hrhs : ∑ i : Fin (n + 1), μ₀ i * matEval n N μ₀ i = 2 * (N j j : ℝ) := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [μ₀, hkj])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    dsimp only [μ₀]; rw [Pi.single_eq_same, one_mul, heval]
  rw [hrhs] at hp; simp_rw [heval] at hp
  have hcast : ((∑ i : Fin (n + 1), (N i j - N (cycNext n i) j) ^ 2 : ℤ) : ℝ) =
      ((2 * N j j : ℤ) : ℝ) := by
    push_cast
    have hlhs : ∑ i : Fin (n + 1), (2 * (N i j : ℝ) - 2 * (N (cycNext n i) j : ℝ)) ^ 2 =
        4 * ∑ i : Fin (n + 1), ((N i j : ℝ) - (N (cycNext n i) j : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  exact_mod_cast hcast

private lemma int_le_sq (z : ℤ) : z ≤ z ^ 2 := by
  rcases le_or_gt z 0 with h | h <;> nlinarith

private lemma sum_Ico_sub_succ (f : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; ring

private lemma path_sq_lower_bound {n : ℕ} (hn : 2 ≤ n) (v : Fin (n + 1) → ℤ)
    {m : Fin (n + 1)} (hm0 : 0 < m.val) :
    v ⟨1, by omega⟩ ^ 2 + v ⟨n, by omega⟩ ^ 2 +
        ∑ i ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase ⟨n, by omega⟩,
          (v i - v (cycNext n i)) ^ 2 ≥ 2 * v m := by
  let f : ℕ → ℤ := fun k ↦ if hk : k < n + 1 then v ⟨k, hk⟩ else 0
  have hf_eq {k : ℕ} (hk : k < n + 1) : f k = v ⟨k, hk⟩ := dite_eq_left hk
  have hsum_Ico : ∑ i ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase ⟨n, by omega⟩,
        (v i - v (cycNext n i)) ^ 2 = ∑ k ∈ Finset.Ico 1 n, (f k - f (k + 1)) ^ 2 := by
    refine Finset.sum_bij (fun i _ ↦ i.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ ?_
    · intro i hi; rcases Finset.mem_erase.mp hi with ⟨hin, hi0⟩
      have hi0v : i.val ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hi0).1 (Fin.ext hv)
      have hinv : i.val ≠ n := fun hv ↦ hin (Fin.ext hv)
      have := i.isLt; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro k hk; have hkb := Finset.mem_Ico.mp hk
      exact ⟨⟨k, by omega⟩, Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega),
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩⟩, rfl⟩
    · intro i hi; rcases Finset.mem_erase.mp hi with ⟨hin, _⟩
      have hinv : i.val ≠ n := fun hv ↦ hin (Fin.ext hv)
      have hnext_eq : cycNext n i = ⟨i.val + 1, by have := i.isLt; omega⟩ := by
        ext; rw [val_cycNext]; exact Nat.mod_eq_of_lt (by omega)
      rw [hf_eq i.isLt, hf_eq (by have := i.isLt; omega), hnext_eq]
  have hsplit := (Finset.sum_Ico_consecutive (fun k ↦ (f k - f (k + 1)) ^ 2)
    (by omega : 1 ≤ m.val) (by have := m.isLt; omega : m.val ≤ n)).symm
  have hleft : ∑ k ∈ Finset.Ico 1 m.val, (f k - f (k + 1)) ^ 2 ≥ f m.val - f 1 := by
    calc ∑ k ∈ Finset.Ico 1 m.val, (f k - f (k + 1)) ^ 2
        ≥ ∑ k ∈ Finset.Ico 1 m.val, (f (k + 1) - f k) := Finset.sum_le_sum fun k _ ↦ by
            have h := int_le_sq (f (k + 1) - f k)
            rw [show (f (k + 1) - f k) ^ 2 = (f k - f (k + 1)) ^ 2 by ring] at h; omega
      _ = f m.val - f 1 := sum_Ico_sub_succ f (by omega)
  have hright : ∑ k ∈ Finset.Ico m.val n, (f k - f (k + 1)) ^ 2 ≥ f m.val - f n := by
    calc ∑ k ∈ Finset.Ico m.val n, (f k - f (k + 1)) ^ 2
        ≥ ∑ k ∈ Finset.Ico m.val n, (f k - f (k + 1)) :=
            Finset.sum_le_sum fun k _ ↦ int_le_sq (f k - f (k + 1))
      _ = -(∑ k ∈ Finset.Ico m.val n, (f (k + 1) - f k)) := by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = f m.val - f n := by rw [sum_Ico_sub_succ f (by have := m.isLt; omega)]; ring
  rw [hsum_Ico, hsplit, ← hf_eq (by omega : 1 < n + 1), ← hf_eq (by omega : n < n + 1),
    ← hf_eq m.isLt]
  linarith [int_le_sq (f 1), int_le_sq (f n)]

/-- Vieta nonnegativity step: for `2 ≤ n` and `N ∈ matPohozaevSetA n`, row `i₀` of
`matReflA n i₀ N` has nonnegative integer entries. -/
theorem matReflA_entry_nonneg_of_mem_matPohozaevSetA {n : ℕ} (hn : 2 ≤ n)
    {N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hN : N ∈ matPohozaevSetA n)
    (i₀ j : Fin (n + 1)) : 0 ≤ matReflA n i₀ N i₀ j := by
  rw [matReflA_apply_eq_add_cyc hn]
  have hcol := matPohozaevSetA_col_sq_sum hN j
  have hsplit : ∑ i : Fin (n + 1), (N i j - N (cycNext n i) j) ^ 2 =
      (N i₀ j - N (cycNext n i₀) j) ^ 2 + (N (cycPrev n i₀) j - N i₀ j) ^ 2 +
      ∑ i ∈ (Finset.univ.erase i₀).erase (cycPrev n i₀),
        (N i j - N (cycNext n i) j) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
        ⟨cycPrev_ne_self (by omega) i₀, Finset.mem_univ _⟩), cycNext_cycPrev, add_assoc]
  set x := N i₀ j; set a := N (cycPrev n i₀) j; set b := N (cycNext n i₀) j
  set Sr := ∑ i ∈ (Finset.univ.erase i₀).erase (cycPrev n i₀),
    (N i j - N (cycNext n i) j) ^ 2
  have hx0 : 0 ≤ x := hN.1 i₀ j; have ha0 : 0 ≤ a := hN.1 (cycPrev n i₀) j
  have hb0 : 0 ≤ b := hN.1 (cycNext n i₀) j
  have hS0 : 0 ≤ Sr := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hji : i₀ = j
  · subst hji; rw [ite_eq_left rfl]
    rcases eq_or_lt_of_le hx0 with _ | hx_pos
    · linarith
    · have hprod : 0 ≤ 2 * x * (1 + a + b - x) := by
        rw [show 2 * x * (1 + a + b - x) = a ^ 2 + b ^ 2 + Sr by linarith]; nlinarith
      exact nonneg_of_mul_nonneg_right hprod (by omega)
  · rw [ite_eq_right hji]
    rcases eq_or_lt_of_le hx0 with _ | hx_pos
    · linarith
    · let p := cyclicShiftPerm n i₀; let v : Fin (n + 1) → ℤ := fun k ↦ N (p k) j
      have hp1 : p ⟨1, by omega⟩ = cycNext n i₀ := by
        ext; simp only [p, val_cyclicShiftPerm_apply, val_cycNext]; ring_nf
      have hpn : p ⟨n, by omega⟩ = cycPrev n i₀ := by
        ext; simp only [p, val_cyclicShiftPerm_apply, val_cycPrev]; ring_nf
      have hp0 : p 0 = i₀ := by ext; simp [p, Nat.mod_eq_of_lt i₀.isLt]
      have hS_eq : ∑ i ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase ⟨n, by omega⟩,
            (v i - v (cycNext n i)) ^ 2 = Sr := by
        refine Finset.sum_bij (fun k _ ↦ p k) ?_ (fun _ _ _ _ h ↦ p.injective h) ?_ ?_
        · intro k hk; rcases Finset.mem_erase.mp hk with ⟨hkn, hk0⟩
          exact Finset.mem_erase.mpr ⟨fun h ↦ hkn (p.injective (h.trans hpn.symm)),
            Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hk0).1
              (p.injective (h.trans hp0.symm)), Finset.mem_univ _⟩⟩
        · intro i hi; rcases Finset.mem_erase.mp hi with ⟨hip, hii⟩
          exact ⟨p.symm i, Finset.mem_erase.mpr
            ⟨fun h ↦ hip (by rw [← hpn, ← h, Equiv.apply_symm_apply]),
              Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hii).1
                (by rw [← hp0, ← h, Equiv.apply_symm_apply]), Finset.mem_univ _⟩⟩,
            Equiv.apply_symm_apply p i⟩
        · intro k _
          have hnxt : p (cycNext n k) = cycNext n (p k) := by
            simpa [p, cycNext_def] using cyclicShiftPerm_next n i₀ k
          simp [v, hnxt]
      let m := p.symm j
      have hm0 : 0 < m.val := Nat.pos_of_ne_zero fun hm_zero ↦ by
        have hm' : m = 0 := Fin.ext hm_zero
        exact hji (by rw [← hp0, ← hm', Equiv.apply_symm_apply])
      have hlb := path_sq_lower_bound hn v hm0
      have hv1 : v ⟨1, by omega⟩ = b := by simp [v, hp1, b]
      have hvn : v ⟨n, by omega⟩ = a := by simp [v, hpn, a]
      have hvm : v m = N j j := by simp [v, m]
      rw [hv1, hvn, hS_eq, hvm] at hlb
      have hprod : 0 ≤ 2 * x * (a + b - x) := by
        rw [show 2 * x * (a + b - x) = a ^ 2 + b ^ 2 + Sr - 2 * N j j by linarith]; omega
      linarith [nonneg_of_mul_nonneg_right hprod (by omega)]

/-- For `2 ≤ n`, `matPohozaevSetA n` is closed under `matReflA n i₀`. -/
theorem matReflA_mem_matPohozaevSetA {n : ℕ} (hn : 2 ≤ n)
    {N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hN : N ∈ matPohozaevSetA n)
    (i₀ : Fin (n + 1)) : matReflA n i₀ N ∈ matPohozaevSetA n := by
  refine ⟨fun r j ↦ ?_, fun μ ↦ ?_⟩
  · by_cases hri : r = i₀
    · subst hri; exact matReflA_entry_nonneg_of_mem_matPohozaevSetA hn hN r j
    · rw [matReflA_apply_ne n hri]; exact hN.1 r j
  · rw [matEval_matReflA, satisfiesPohozaevA_reflA_iff hn]; exact hN.2 μ

/-- Every matrix in `matOrbitA n` is entrywise nonnegative when `2 ≤ n`. -/
theorem matOrbitA_nonneg {n : ℕ} (hn : 2 ≤ n) {N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hN : N ∈ matOrbitA n) : ∀ i j, 0 ≤ N i j :=
  (matOrbitA_induction (P := fun M ↦ M ∈ matPohozaevSetA n)
    (zero_mem_matPohozaevSetA n) (fun _ i ih ↦ matReflA_mem_matPohozaevSetA hn ih i) hN).1

/-- For `2 ≤ n`, every `σ ∈ orbitA n μ` has the form `σ_i = 2 ∑_j N_{i j} μ_j`
for some matrix `N` over `ℕ`. -/
theorem exists_natMatrix_of_mem_orbitA {n : ℕ} (hn : 2 ≤ n) {μ σ : Fin (n + 1) → ℝ}
    (hσ : σ ∈ orbitA n μ) :
    ∃ N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ,
      ∀ i, σ i = 2 * ∑ j, (N i j : ℝ) * μ j := by
  obtain ⟨M, hM, hMeval⟩ := exists_matOrbitA_eq_of_mem_orbitA hσ
  refine ⟨Matrix.of fun i j ↦ (M i j).toNat, fun i ↦ ?_⟩
  rw [← hMeval, matEval_apply]
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Matrix.of_apply, ← Int.cast_natCast ((M i j).toNat),
    Int.toNat_of_nonneg (matOrbitA_nonneg hn hM i j)]

private def matWeight {n : ℕ} (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : ℕ :=
  ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (N i j).toNat

private lemma mem_matOrbitA_of_mem_matPohozaevSetA_aux {n : ℕ} (hn : 2 ≤ n) :
    ∀ k : ℕ, ∀ N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
      N ∈ matPohozaevSetA n → matWeight N ≤ k → N ∈ matOrbitA n := by
  intro k; induction k with
  | zero =>
    intro N hN hk
    have hzero : N = 0 := by
      ext i j; rw [Matrix.zero_apply]
      have hle : (N i j).toNat ≤ matWeight N :=
        (Finset.single_le_sum (f := fun j ↦ (N i j).toNat) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i ↦ ∑ j, (N i j).toNat) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i))
      have hnn := hN.1 i j; omega
    exact hzero ▸ zero_mem_matOrbitA n
  | succ k ih =>
    intro N hN hk
    by_cases hzero : ∀ i j, N i j = 0
    · exact (by ext i j; exact hzero i j : N = 0) ▸ zero_mem_matOrbitA n
    · push Not at hzero; rcases hzero with ⟨i₁, j₁, hne⟩
      let s : Fin (n + 1) → ℤ := fun i ↦ ∑ j : Fin (n + 1), N i j
      have hs_nn : ∀ i, 0 ≤ s i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hN.1 i j
      have hs_pos : 0 < ∑ i : Fin (n + 1), s i := by
        have h1 : 0 < N i₁ j₁ := lt_of_le_of_ne (hN.1 i₁ j₁) (Ne.symm hne)
        have h2 := Finset.single_le_sum (f := fun j ↦ N i₁ j) (fun j _ ↦ hN.1 i₁ j)
          (Finset.mem_univ j₁)
        have h3 := Finset.single_le_sum (f := s) (fun i _ ↦ hs_nn i) (Finset.mem_univ i₁)
        linarith
      have hp := (satisfiesPohozaevA_iff_cartan hn (fun _ ↦ 1) (matEval n N (fun _ ↦ 1))).mp
        (hN.2 (fun _ ↦ 1))
      simp_rw [show ∀ i, matEval n N (fun _ ↦ 1) i = 2 * (s i : ℝ) by
        intro i; simp [matEval_apply, s],
        show ∀ i, ∑ j : Fin (n + 1), (affineCartanA n i j : ℝ) * (2 * (s j : ℝ)) =
          2 * (2 * (s i : ℝ) - (s (cycPrev n i) : ℝ) - (s (cycNext n i) : ℝ)) by
        intro i; rw [affineCartanA_mulVec_apply hn (fun j ↦ 2 * (s j : ℝ)) i]; ring] at hp
      have hZ : ∑ i, s i * (2 * s i - s (cycPrev n i) - s (cycNext n i)) = 2 * ∑ i, s i := by
        have hcast :
            ((∑ i, s i * (2 * s i - s (cycPrev n i) - s (cycNext n i)) : ℤ) : ℝ) =
              ((2 * ∑ i, s i : ℤ) : ℝ) := by
          push_cast
          have h1 : ∑ i : Fin (n + 1), 2 * (s i : ℝ) *
                (2 * (2 * (s i : ℝ) - (s (cycPrev n i) : ℝ) -
                  (s (cycNext n i) : ℝ)) - 2 * 1) =
              4 * ∑ i, (s i : ℝ) *
                (2 * (s i : ℝ) - (s (cycPrev n i) : ℝ) - (s (cycNext n i) : ℝ)) -
              4 * ∑ i, (s i : ℝ) := by
            simp_rw [show ∀ i, 2 * (s i : ℝ) *
                (2 * (2 * (s i : ℝ) - (s (cycPrev n i) : ℝ) -
                  (s (cycNext n i) : ℝ)) - 2 * 1) =
                4 * ((s i : ℝ) * (2 * (s i : ℝ) - (s (cycPrev n i) : ℝ) -
                  (s (cycNext n i) : ℝ))) - 4 * (s i : ℝ) from fun _ ↦ by ring,
              Finset.sum_sub_distrib, ← Finset.mul_sum]
          have h2 : 2 * ∑ i : Fin (n + 1), (1 : ℝ) * (2 * (s i : ℝ)) =
              4 * ∑ i, (s i : ℝ) := by
            simp_rw [one_mul, ← Finset.mul_sum]; ring
          linarith
        exact_mod_cast hcast
      have hex_drop : ∃ i₀ : Fin (n + 1),
          2 ≤ 2 * s i₀ - s (cycPrev n i₀) - s (cycNext n i₀) := by
        by_contra hno; push Not at hno
        have hle : ∑ i, s i * (2 * s i - s (cycPrev n i) - s (cycNext n i)) ≤ ∑ i, s i :=
          Finset.sum_le_sum fun i _ ↦ by nlinarith [hs_nn i, hno i]
        linarith
      rcases hex_drop with ⟨i₀, hi₀⟩
      let N' := matReflA n i₀ N
      have hN' : N' ∈ matPohozaevSetA n := matReflA_mem_matPohozaevSetA hn hN i₀
      have hwt_lt : matWeight N' < matWeight N := by
        have hwt_cast (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hM : ∀ i j, 0 ≤ M i j) :
            (matWeight M : ℤ) = ∑ i, ∑ j, M i j := by
          unfold matWeight; push_cast
          exact Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (hM i j)
        have hrow_N' : ∑ j, N' i₀ j = 1 + s (cycPrev n i₀) + s (cycNext n i₀) - s i₀ := by
          have hpt (j : Fin (n + 1)) : N' i₀ j = (if i₀ = j then 1 else 0) +
              N (cycPrev n i₀) j + N (cycNext n i₀) j - N i₀ j :=
            matReflA_apply_eq_add_cyc hn i₀ N j
          simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
            ite_eq_left (Finset.mem_univ i₀), s]
        have hdiff_Z : (matWeight N' : ℤ) < (matWeight N : ℤ) := by
          rw [hwt_cast N' hN'.1, hwt_cast N hN.1,
            ← Finset.add_sum_erase Finset.univ (fun i ↦ ∑ j, N' i j) (Finset.mem_univ i₀),
            ← Finset.add_sum_erase Finset.univ (fun i ↦ ∑ j, N i j) (Finset.mem_univ i₀)]
          have hsum_er : ∑ i ∈ Finset.univ.erase i₀, ∑ j, N' i j =
              ∑ i ∈ Finset.univ.erase i₀, ∑ j, N i j :=
            Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun j _ ↦
              matReflA_apply_ne n (Finset.mem_erase.mp hr).1 N j
          rw [hsum_er, hrow_N']; change _ < s i₀ + _; omega
        exact_mod_cast hdiff_Z
      rw [← matReflA_involutive n i₀ N]
      exact matReflA_mem_matOrbitA (ih N' hN' (by omega)) i₀

/-- For `2 ≤ n`, the Pohozaev nonnegative matrix set $\Gamma_N^{\mathbf{A}}$ coincides with
`matOrbitA n`. -/
theorem matPohozaevSetA_eq_matOrbitA {n : ℕ} (hn : 2 ≤ n) : matPohozaevSetA n = matOrbitA n :=
  Set.Subset.antisymm (fun N hN ↦ mem_matOrbitA_of_mem_matPohozaevSetA_aux hn (matWeight N) N hN
    le_rfl) fun _ hN ↦ matOrbitA_induction (zero_mem_matPohozaevSetA n)
      (fun _ i ih ↦ matReflA_mem_matPohozaevSetA hn ih i) hN

/-! ### Section 6: Cyclic Shift Equivariance -/

private lemma affineCartanA_cyclicShiftPerm (n : ℕ) (r i t : Fin (n + 1)) :
    affineCartanA n (cyclicShiftPerm n r i) (cyclicShiftPerm n r t) = affineCartanA n i t := by
  have hnext (a b : Fin (n + 1)) :
      cycNext n (cyclicShiftPerm n r a) = cyclicShiftPerm n r b ↔ cycNext n a = b := by
    have hs : cyclicShiftPerm n r (cycNext n a) = cycNext n (cyclicShiftPerm n r a) := by
      simpa [cycNext_def] using cyclicShiftPerm_next n r a
    rw [← hs]; exact (cyclicShiftPerm n r).injective.eq_iff
  simp only [affineCartanA_apply, (cyclicShiftPerm n r).injective.eq_iff, hnext]

/-- Cyclic index shifts intertwine `reflA n μ` and `reflA n (μ ∘ cyclicShiftPerm n r)`. -/
theorem reflA_comp_cyclicShiftPerm (n : ℕ) (r : Fin (n + 1))
    (μ σ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    reflA n (μ ∘ cyclicShiftPerm n r) i (σ ∘ cyclicShiftPerm n r) =
      reflA n μ (cyclicShiftPerm n r i) σ ∘ cyclicShiftPerm n r := by
  ext k; simp only [Function.comp_apply, reflA_apply, (cyclicShiftPerm n r).injective.eq_iff]
  split_ifs with hki
  · subst hki
    rw [(Equiv.sum_comp (cyclicShiftPerm n r)
      (fun t ↦ (affineCartanA n (cyclicShiftPerm n r k) t : ℝ) * σ t)).symm]
    refine congrArg
      (fun S ↦ 2 * μ (cyclicShiftPerm n r k) - S + σ (cyclicShiftPerm n r k))
      (Finset.sum_congr rfl fun t _ ↦ by rw [affineCartanA_cyclicShiftPerm])
  · rfl

private lemma applyWordA_comp_cyclicShiftPerm (n : ℕ) (r : Fin (n + 1))
    (μ σ : Fin (n + 1) → ℝ) (w : List (Fin (n + 1))) :
    applyWordA n (μ ∘ cyclicShiftPerm n r) w (σ ∘ cyclicShiftPerm n r) =
      applyWordA n μ (w.map (cyclicShiftPerm n r)) σ ∘ cyclicShiftPerm n r := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [applyWordA_cons, List.map_cons, ih, reflA_comp_cyclicShiftPerm]

/-- Orbit membership in `orbitA` is invariant under precomposition with
`cyclicShiftPerm n r`. -/
theorem comp_cyclicShiftPerm_mem_orbitA_iff {n : ℕ} (r : Fin (n + 1))
    (μ σ : Fin (n + 1) → ℝ) :
    σ ∘ cyclicShiftPerm n r ∈ orbitA n (μ ∘ cyclicShiftPerm n r) ↔
      σ ∈ orbitA n μ := by
  constructor
  · rintro ⟨w, hw⟩; refine ⟨w.map (cyclicShiftPerm n r), ?_⟩
    have h := applyWordA_comp_cyclicShiftPerm n r μ 0 w
    rw [show (0 : Fin (n + 1) → ℝ) ∘ cyclicShiftPerm n r = 0 from rfl, hw] at h
    ext k; have hk := (congrFun h ((cyclicShiftPerm n r).symm k)).symm
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hk; exact hk
  · rintro ⟨w, hw⟩; refine ⟨w.map (cyclicShiftPerm n r).symm, ?_⟩
    have h := applyWordA_comp_cyclicShiftPerm n r μ 0 (w.map (cyclicShiftPerm n r).symm)
    rw [show (0 : Fin (n + 1) → ℝ) ∘ cyclicShiftPerm n r = 0 from rfl, List.map_map] at h
    have hmap : w.map (cyclicShiftPerm n r ∘ (cyclicShiftPerm n r).symm) = w := by
      simp only [Function.comp_def, Equiv.apply_symm_apply, List.map_id']
    rw [hmap, hw] at h; exact h

/-- Orbit membership in `orbitA` is invariant under precomposition with
`(cyclicShiftPerm n r).symm`. -/
theorem comp_cyclicShiftPerm_symm_mem_orbitA_iff {n : ℕ} (r : Fin (n + 1))
    (μ σ : Fin (n + 1) → ℝ) :
    σ ∘ (cyclicShiftPerm n r).symm ∈ orbitA n (μ ∘ (cyclicShiftPerm n r).symm) ↔
      σ ∈ orbitA n μ := by
  rw [cyclicShiftPerm_symm]; exact comp_cyclicShiftPerm_mem_orbitA_iff _ μ σ

/-! ### Section 7: Non-Vacuity `[Nontrivial]` Witnesses -/

/-- Nonzero positive witness for `orbitA 2` on `Fin 3 → ℝ`. -/
theorem exists_mem_orbitA_ne_zero : ∃ μ σ : Fin 3 → ℝ, σ ≠ 0 ∧ σ ∈ orbitA 2 μ := by
  let μ : Fin 3 → ℝ := ![1, 1, 1]
  refine ⟨μ, reflA 2 μ 0 0, fun h ↦ ?_, reflA_mem_orbitA (zero_mem_orbitA 2 μ) 0⟩
  have h0 := congrFun h 0; rw [reflA_apply_self] at h0; norm_num [μ] at h0

/-- Negative witness showing `orbitA 2` is non-tautological on `Fin 3 → ℝ`. -/
theorem exists_notMem_orbitA : ∃ μ σ : Fin 3 → ℝ, σ ∉ orbitA 2 μ := by
  refine ⟨![1, 1, 1], ![1, 0, 0], fun h ↦ ?_⟩
  have hp := satisfiesPohozaevA_of_mem_orbitA (by decide : 2 ≤ 2) h
  rw [satisfiesPohozaevA_iff, Fin.sum_univ_three, Fin.sum_univ_three,
    show cycNext 2 0 = 1 by decide, show cycNext 2 1 = 2 by decide,
    show cycNext 2 2 = 0 by decide] at hp
  norm_num at hp

/-- Nonzero positive witness for `orbitCt 2` on `Fin 3 → ℝ`. -/
theorem exists_mem_orbitCt_ne_zero :
    ∃ μ σ : Fin 3 → ℝ, σ ≠ 0 ∧ σ ∈ orbitCt 2 μ := by
  let μ : Fin 3 → ℝ := ![1, 1, 1]
  refine ⟨μ, reflCt 2 μ 0 0, fun h ↦ ?_, reflCt_mem_orbitCt (zero_mem_orbitCt 2 μ) 0⟩
  have h0 := congrFun h 0; rw [reflCt_apply_self] at h0; norm_num [μ] at h0

/-- Negative witness showing `orbitCt 2` is non-tautological on `Fin 3 → ℝ`. -/
theorem exists_notMem_orbitCt : ∃ μ σ : Fin 3 → ℝ, σ ∉ orbitCt 2 μ := by
  refine ⟨![1, 1, 1], ![1, 0, 0], fun h ↦ ?_⟩
  have hp := satisfiesPohozaevCt_of_mem_orbitCt (by decide : 2 ≤ 2) h
  rw [satisfiesPohozaevCt_iff, Fin.sum_univ_two, Fin.sum_univ_three,
    show ctWeight 2 0 = 1 by decide, show ctWeight 2 1 = 2 by decide,
    show ctWeight 2 2 = 1 by decide] at hp
  norm_num at hp

/-- Nonzero positive witness for `matOrbitA 2` on `Matrix (Fin 3) (Fin 3) ℤ`. -/
theorem exists_mem_matOrbitA_ne_zero :
    ∃ N : Matrix (Fin 3) (Fin 3) ℤ, N ≠ 0 ∧ N ∈ matOrbitA 2 := by
  refine ⟨matReflA 2 0 0, fun h ↦ ?_, matReflA_mem_matOrbitA (zero_mem_matOrbitA 2) 0⟩
  have h00 := congrFun (congrFun h 0) 0; simp [matReflA_apply] at h00

/-- Negative witness showing `matOrbitA 2` is non-tautological on `Matrix (Fin 3) (Fin 3) ℤ`. -/
theorem exists_notMem_matOrbitA : ∃ N : Matrix (Fin 3) (Fin 3) ℤ, N ∉ matOrbitA 2 := by
  refine ⟨Matrix.of (fun _ _ ↦ -1), fun h ↦ ?_⟩
  have h00 := matOrbitA_nonneg (by decide : 2 ≤ 2) h 0 0; norm_num at h00

end AffineWeyl
