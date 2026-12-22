module

public import PaperLib.Analysis.BanachLocalTheory.BleiMixedNorm
public import PaperLib.Analysis.BooleanFunction.FigielProjection

/-!
# The Discrete Bohnenblust–Hille Polynomial Inequality on the Boolean Hypercube

Formalizes the discrete Bohnenblust–Hille inequality for real bounded-degree polynomials on the
Boolean hypercube $(\iota \to \mathrm{Bool}) \to \mathbb{R}$, proved under standard Lean axioms by
combining the affine coordinate maximum principle for multilinear extensions, multilinear
polarization, the multilinear Bohnenblust–Hille inequality `TauCeti.bh_multilinearMap_rpow_le` at
exponent $\frac{2d}{d + 1}$, and Figiel's Rademacher projection inequality:

1. **Multilinear extension of homogeneous level-$k$ Walsh polynomials (`levelMultilinearEval`)**:
   extension of $f^{=k}$ to $\iota \to \mathbb{R}$ and the affine coordinate maximum principle
   `|levelMultilinearEval k f z| ≤ ‖fourierLevelProj k f‖` on $[-1, 1]^\iota$.
2. **Symmetric multilinear form and polarization (`symmLevelCoeff`, `levelMultilinearForm`)**:
   diagonal reduction to `levelMultilinearEval`, permutation symmetry, the general multilinear
   polarization identity over $\mathrm{Fin}\,k \to \mathrm{Bool}$, and the operator-norm bound
   `|levelMultilinearForm k f y| ≤ (k ^ k / k!) * ‖fourierLevelProj k f‖` on the unit ball of
   $\mathrm{Fin}\,n \to \mathbb{R}$.
3. **Homogeneous and full discrete Bohnenblust–Hille inequalities**: finite $\ell_q \le \ell_p$
   monotonicity, homogeneous level-$k$ $\ell_{2k / (k + 1)}$ coefficient bounds, the explicit
   bounded-degree bound with `bhPolyConst d`, the sharp degree-1 bound, and the optimal
   dimension-free Bohnenblust–Hille constant `discreteBohnenblustHilleConst d` ($\ge 1$, $= 1$
   at $d = 1$) with its least-constant characterization.
4. **Non-vacuity and sharpness witnesses**: exact degree-1 attainment on `Fin 2 → Bool`, nontrivial
   degree-2 Hadamard/Walsh witness establishing `√2 ≤ discreteBohnenblustHilleConst 2`,
   necessity of `HasFourierDegreeLE d f`, and Kahane–Salem–Zygmund sharpness proving that
   `2 * d / (d + 1)` is the least dimension-free exponent for every $d \ge 1$.

## Main declarations

- `BooleanFunction.levelMultilinearEval`, `BooleanFunction.levelMultilinearEval_def`,
  `BooleanFunction.levelMultilinearEval_boolSign`,
  `BooleanFunction.abs_levelMultilinearEval_le_norm`: multilinear extension of $f^{=k}$ and affine
  coordinate maximum principle on $[-1, 1]^\iota$.
- `BooleanFunction.symmLevelCoeff`, `BooleanFunction.levelMultilinearForm`,
  `BooleanFunction.levelMultilinearForm_single`, `BooleanFunction.levelMultilinearForm_diag`,
  `BooleanFunction.levelMultilinearForm_comp_perm`, `BooleanFunction.multilinear_polarization`,
  `BooleanFunction.abs_levelMultilinearForm_le`: symmetric multilinear representation,
  polarization identity, and operator-norm bound.
- `BooleanFunction.sum_abs_rpow_le_of_le`, `BooleanFunction.sum_univ_abs_rpow_le_of_le`,
  `BooleanFunction.sum_powersetCard_rpow_fourierCoeff_le`, `BooleanFunction.bhPolyConst`,
  `BooleanFunction.one_le_bhPolyConst`,
  `BooleanFunction.HasFourierDegreeLE.sum_rpow_fourierCoeff_le`,
  `BooleanFunction.HasFourierDegreeLE.sum_abs_fourierCoeff_le_norm`: $\ell_q \le \ell_p$
  monotonicity, level-$k$ and full discrete Bohnenblust–Hille inequalities, and sharp degree-1
  bound.
- `BooleanFunction.discreteBohnenblustHilleConst`,
  `BooleanFunction.one_le_discreteBohnenblustHilleConst`,
  `BooleanFunction.discreteBohnenblustHilleConst_le_bhPolyConst`,
  `BooleanFunction.discreteBohnenblustHilleConst_le_of_forall`,
  `BooleanFunction.HasFourierDegreeLE.sum_rpow_fourierCoeff_le_sharp`,
  `BooleanFunction.HasFourierDegreeLE.sum_rpow_fourierCoeff_le_sharp_of_le_card`,
  `BooleanFunction.discreteBohnenblustHilleConst_one`: optimal dimension-free Bohnenblust–Hille
  constant and sharp discrete Bohnenblust–Hille inequality.
- `BooleanFunction.exists_d_one_bohnenblustHille_attainment`,
  `BooleanFunction.exists_d_two_bohnenblustHille_witness`,
  `BooleanFunction.sqrt_two_le_discreteBohnenblustHilleConst_two`,
  `BooleanFunction.not_forall_sum_rpow_fourierCoeff_le_without_degree`,
  `BooleanFunction.not_forall_sum_rpow_fourierCoeff_le_sharp_without_degree`,
  `BooleanFunction.not_exists_const_forall_sum_rpow_fourierCoeff_le_of_lt_bhExponent`:
  non-vacuity, lower bound on $B_2$, degree-hypothesis sharpness, and exponent optimality.

## References

* Alexandros Eskenazis, Haonan Zhang, *Approximation of polynomials from Walsh tail spaces*,
  arXiv:2311.09021 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true boolSign_not boolSign_mul_self
  abs_boolSign)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

private lemma norm_eq_of_fintype {ι : Type*} (inst₁ inst₂ : Fintype Ω[ι]) (f : Ω[ι] → ℝ) :
    @norm (Ω[ι] → ℝ) (@SeminormedAddCommGroup.toNorm _ (@Pi.seminormedAddCommGroup _ _ inst₁ _)) f =
      @norm (Ω[ι] → ℝ) (@SeminormedAddCommGroup.toNorm _ (@Pi.seminormedAddCommGroup _ _ inst₂ _))
        f := by
  obtain rfl := Subsingleton.elim inst₁ inst₂; rfl

private lemma sum_eq_of_fintype {α : Type*} (inst₁ inst₂ : Fintype α) (f : α → ℝ) :
    @Finset.sum α ℝ _ (@Finset.univ α inst₁) f = @Finset.sum α ℝ _ (@Finset.univ α inst₂) f := by
  obtain rfl := Subsingleton.elim inst₁ inst₂; rfl

/-! ### Section 1: Multilinear Extension and Affine Coordinate Maximum Principle -/

section MultilinearExtension

variable {ι : Type*} [Fintype ι]

/-- Real multilinear extension of the homogeneous level-$k$ Walsh–Fourier projection $f^{=k}$
to $z \in \mathbb{R}^\iota$:
$\widetilde{f^{=k}}(z) := \sum_{|S| = k} \widehat{f}(S)\,\prod_{i \in S} z_i$. -/
def levelMultilinearEval (k : ℕ) (f : Ω[ι] → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, fourierCoeff f S * ∏ i ∈ S, z i

/-- Definitional unfolding of `BooleanFunction.levelMultilinearEval`. -/
lemma levelMultilinearEval_def (k : ℕ) (f : Ω[ι] → ℝ) (z : ι → ℝ) :
    levelMultilinearEval k f z =
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, fourierCoeff f S * ∏ i ∈ S, z i := rfl

/-- Evaluating `BooleanFunction.levelMultilinearEval` on Boolean sign vectors reproduces the
homogeneous level-$k$ Walsh–Fourier projection `BooleanFunction.fourierLevelProj`. -/
theorem levelMultilinearEval_boolSign (k : ℕ) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    levelMultilinearEval k f (fun i ↦ σ (x i)) = fourierLevelProj k f x := by
  simp_rw [levelMultilinearEval_def, fourierLevelProj_def, walshChar_def]

/-- Evaluation of `BooleanFunction.levelMultilinearEval` on the zero function vanishes. -/
@[simp, grind =]
lemma levelMultilinearEval_zero (k : ℕ) (z : ι → ℝ) :
    levelMultilinearEval k (0 : Ω[ι] → ℝ) z = 0 := by simp [levelMultilinearEval_def]

/-- Additivity of `BooleanFunction.levelMultilinearEval` in the Boolean function argument. -/
lemma levelMultilinearEval_add (k : ℕ) (f g : Ω[ι] → ℝ) (z : ι → ℝ) :
    levelMultilinearEval k (fun x ↦ f x + g x) z =
      levelMultilinearEval k f z + levelMultilinearEval k g z := by
  simp_rw [levelMultilinearEval_def, fourierCoeff_add, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `BooleanFunction.levelMultilinearEval` in the function argument. -/
lemma levelMultilinearEval_smul (k : ℕ) (c : ℝ) (f : Ω[ι] → ℝ) (z : ι → ℝ) :
    levelMultilinearEval k (fun x ↦ c * f x) z = c * levelMultilinearEval k f z := by
  simp_rw [levelMultilinearEval_def, fourierCoeff_smul, mul_assoc, Finset.mul_sum]

private lemma levelMultilinearEval_update [DecidableEq ι] (k : ℕ) (f : Ω[ι] → ℝ)
    (z : ι → ℝ) (i : ι) :
    ∃ a b : ℝ, ∀ t : ℝ, levelMultilinearEval k f (Function.update z i t) = a + b * t := by
  let P := (Finset.univ : Finset ι).powersetCard k
  refine ⟨∑ S ∈ P.filter (fun S ↦ i ∉ S), fourierCoeff f S * ∏ j ∈ S, z j,
    ∑ S ∈ P.filter (fun S ↦ i ∈ S), fourierCoeff f S * ∏ j ∈ S.erase i, z j, fun t ↦ ?_⟩
  rw [levelMultilinearEval_def, ← Finset.sum_filter_add_sum_filter_not P (fun S ↦ i ∈ S), add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun S hS ↦ congrArg (fourierCoeff f S * ·)
      (Finset.prod_congr rfl fun j hj ↦
        Function.update_of_ne (fun hji ↦ (Finset.mem_filter.mp hS).2 (by rw [← hji]; exact hj)) t z)
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hprod : ∏ j ∈ S, Function.update z i t j = t * ∏ j ∈ S.erase i, z j := by
      rw [← Finset.mul_prod_erase S _ (Finset.mem_filter.mp hS).2, Function.update_self]
      exact congrArg (t * ·) (Finset.prod_congr rfl fun j hj ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hj) t z)
    rw [hprod]; ring

private lemma abs_levelMultilinearEval_le_of_aux (k : ℕ) (f : Ω[ι] → ℝ) {M : ℝ}
    (hM : ∀ x : Ω[ι], |fourierLevelProj k f x| ≤ M) (s : Finset ι) :
    ∀ z : ι → ℝ, (∀ j ∉ s, z j = 1 ∨ z j = -1) → (∀ j ∈ s, |z j| ≤ 1) →
      |levelMultilinearEval k f z| ≤ M := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro z hz_bool _
    let x : Ω[ι] := fun j ↦ if z j = 1 then false else true
    have hzx : (fun j ↦ σ (x j)) = z := funext fun j ↦ by
      dsimp [x]
      rcases hz_bool j (Finset.notMem_empty j) with h1 | hm1
      · simp [h1, boolSign_false]
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [hm1, hne, boolSign_true]
    rw [← hzx, levelMultilinearEval_boolSign]; exact hM x
  | insert i s hi ih =>
    intro z hz_out hz_in
    have ih_branch (t : ℝ) (ht : t = 1 ∨ t = -1) :
        |levelMultilinearEval k f (Function.update z i t)| ≤ M := by
      refine ih (Function.update z i t) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · by_cases hji : j = i
        · subst hji; simpa using ht
        · rw [Function.update_of_ne hji]
          exact hz_out j (fun hm ↦ hj ((Finset.mem_insert.mp hm).resolve_left hji))
      · rw [Function.update_of_ne (fun h ↦ hi (by rw [← h]; exact hj))]
        exact hz_in j (Finset.mem_insert_of_mem hj)
    have hpos := ih_branch 1 (Or.inl rfl)
    have hneg := ih_branch (-1) (Or.inr rfl)
    obtain ⟨a, b, hab⟩ := levelMultilinearEval_update k f z i
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hz_in i (Finset.mem_insert_self i s))
    have hw1 : 0 ≤ (1 + z i) / 2 := by linarith
    have hw2 : 0 ≤ (1 - z i) / 2 := by linarith
    have hcomb : levelMultilinearEval k f z =
        ((1 + z i) / 2) * levelMultilinearEval k f (Function.update z i 1) +
          ((1 - z i) / 2) * levelMultilinearEval k f (Function.update z i (-1)) := by
      have h0 := hab (z i); rw [Function.update_eq_self] at h0; rw [h0, hab 1, hab (-1)]; ring
    rw [hcomb]
    calc |((1 + z i) / 2) * levelMultilinearEval k f (Function.update z i 1) +
          ((1 - z i) / 2) * levelMultilinearEval k f (Function.update z i (-1))|
        ≤ ((1 + z i) / 2) * |levelMultilinearEval k f (Function.update z i 1)| +
            ((1 - z i) / 2) * |levelMultilinearEval k f (Function.update z i (-1))| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw2]
      _ ≤ ((1 + z i) / 2) * M + ((1 - z i) / 2) * M := by gcongr
      _ = M := by ring

/-- **Affine coordinate maximum principle**: for every $z \in [-1, 1]^\iota$, the multilinear
extension `BooleanFunction.levelMultilinearEval` satisfies
$|\widetilde{f^{=k}}(z)| \le \|f^{=k}\|_\infty$. -/
theorem abs_levelMultilinearEval_le_norm (k : ℕ) (f : Ω[ι] → ℝ) {z : ι → ℝ}
    (hz : ∀ i, |z i| ≤ 1) :
    |levelMultilinearEval k f z| ≤ ‖fourierLevelProj k f‖ :=
  abs_levelMultilinearEval_le_of_aux k f
    (fun x ↦ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fourierLevelProj k f) x)
    Finset.univ z (fun j hj ↦ absurd (Finset.mem_univ j) hj) (fun j _ ↦ hz j)

end MultilinearExtension

/-! ### Section 2: Symmetric Multilinear Form and Polarization -/

section SymmetricMultilinearForm

/-- Symmetrized tensor coefficient `symmLevelCoeff f i` of the homogeneous level-$k$ Walsh
polynomial $f^{=k}$, equal to $\widehat{f}(\mathrm{im}(i)) / k!$ when $i : \mathrm{Fin}\,k \to
\mathrm{Fin}\,n$ is injective and $0$ otherwise. -/
def symmLevelCoeff {k n : ℕ} (f : Ω[Fin n] → ℝ) (i : Fin k → Fin n) : ℝ :=
  if Function.Injective i then fourierCoeff f (Finset.univ.image i) / (k.factorial : ℝ) else 0

/-- Definitional unfolding of `BooleanFunction.symmLevelCoeff`. -/
lemma symmLevelCoeff_def {k n : ℕ} (f : Ω[Fin n] → ℝ) (i : Fin k → Fin n) :
    symmLevelCoeff f i =
      if Function.Injective i then fourierCoeff f (Finset.univ.image i) / (k.factorial : ℝ)
      else 0 := rfl

/-- Evaluation of `BooleanFunction.symmLevelCoeff` on an injective tuple $i$. -/
@[simp, grind =]
lemma symmLevelCoeff_of_injective {k n : ℕ} (f : Ω[Fin n] → ℝ) {i : Fin k → Fin n}
    (hi : Function.Injective i) :
    symmLevelCoeff f i = fourierCoeff f (Finset.univ.image i) / (k.factorial : ℝ) := by
  simp [symmLevelCoeff_def, hi]

/-- Vanishing of `BooleanFunction.symmLevelCoeff` on a non-injective tuple $i$. -/
@[simp, grind =]
lemma symmLevelCoeff_of_not_injective {k n : ℕ} (f : Ω[Fin n] → ℝ) {i : Fin k → Fin n}
    (hi : ¬ Function.Injective i) : symmLevelCoeff f i = 0 := by simp [symmLevelCoeff_def, hi]

/-- Permutation invariance of `BooleanFunction.symmLevelCoeff`. -/
lemma symmLevelCoeff_comp_perm {k n : ℕ} (f : Ω[Fin n] → ℝ) (π : Equiv.Perm (Fin k))
    (i : Fin k → Fin n) : symmLevelCoeff f (i ∘ π) = symmLevelCoeff f i := by
  have hinj : Function.Injective (i ∘ π) ↔ Function.Injective i := by
    refine ⟨fun h a b hab ↦ ?_, fun h ↦ h.comp π.injective⟩
    have h' := h (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hab :
      (i ∘ π) (π.symm a) = (i ∘ π) (π.symm b))
    simpa only [Equiv.apply_symm_apply] using congrArg π h'
  have him : Finset.univ.image (i ∘ π) = Finset.univ.image i := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨π r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨π.symm r, by simpa using hr⟩⟩
  by_cases hi : Function.Injective i
  · rw [symmLevelCoeff_of_injective f (hinj.mpr hi), symmLevelCoeff_of_injective f hi, him]
  · rw [symmLevelCoeff_of_not_injective f (fun h ↦ hi (hinj.mp h)),
      symmLevelCoeff_of_not_injective f hi]

private lemma prod_update_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (m : ι → Fin n → ℝ) (r₀ : ι) (v : Fin n → ℝ) (i : ι → Fin n) :
    (∏ r : ι, Function.update m r₀ v r (i r)) =
      v (i r₀) * ∏ r ∈ Finset.univ.erase r₀, m r (i r) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ Function.update m r₀ v r (i r))
    (Finset.mem_univ r₀), Function.update_self]
  exact congrArg (v (i r₀) * ·)
    (Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)])

/-- Symmetric $k$-linear form associated with the homogeneous level-$k$ Walsh polynomial $f^{=k}$
on $\mathrm{Fin}\,n \to \mathbb{R}$. -/
def levelMultilinearForm (k : ℕ) {n : ℕ} (f : Ω[Fin n] → ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ Fin n → ℝ) ℝ where
  toFun x := ∑ i : Fin k → Fin n, symmLevelCoeff f i * ∏ r : Fin k, x r (i r)
  map_update_add' m r₀ a b := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [prod_update_apply m r₀ (a + b) i, prod_update_apply m r₀ a i,
      prod_update_apply m r₀ b i, Pi.add_apply]; ring
  map_update_smul' m r₀ c a := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [prod_update_apply m r₀ (c • a) i, prod_update_apply m r₀ a i, Pi.smul_apply, smul_eq_mul]
    ring

/-- Definitional evaluation formula for `BooleanFunction.levelMultilinearForm`. -/
lemma levelMultilinearForm_def (k : ℕ) {n : ℕ} (f : Ω[Fin n] → ℝ) (x : Fin k → Fin n → ℝ) :
    levelMultilinearForm k f x =
      ∑ i : Fin k → Fin n, symmLevelCoeff f i * ∏ r : Fin k, x r (i r) := rfl

/-- Evaluation of `BooleanFunction.levelMultilinearForm` on standard basis vectors `Pi.single`
recovers `BooleanFunction.symmLevelCoeff`. -/
@[simp]
theorem levelMultilinearForm_single (k : ℕ) {n : ℕ} (f : Ω[Fin n] → ℝ) (i : Fin k → Fin n) :
    levelMultilinearForm k f (fun r ↦ Pi.single (i r) (1 : ℝ)) = symmLevelCoeff f i := by
  rw [levelMultilinearForm_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    obtain ⟨r₀, hr₀⟩ : ∃ r : Fin k, j r ≠ i r := by by_contra! hall; exact hji (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀]), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma card_injective_image_eq {k n : ℕ} {S : Finset (Fin n)} (hS : S.card = k) :
    ((Finset.univ : Finset (Fin k → Fin n)).filter
        (fun i ↦ Function.Injective i ∧ Finset.univ.image i = S)).card = k.factorial := by
  let fiber := (Finset.univ : Finset (Fin k → Fin n)).filter
    (fun i ↦ Function.Injective i ∧ Finset.univ.image i = S)
  let eS : S ≃ Fin k := S.equivFin.trans (finCongr hS)
  let equivPerm : {i : Fin k → Fin n // i ∈ fiber} ≃ Equiv.Perm (Fin k) :=
    { toFun := fun ⟨i, hi⟩ ↦
        let hm := (Finset.mem_filter.mp hi).2
        let iS : Fin k → S := fun r ↦ ⟨i r, hm.2 ▸ Finset.mem_image_of_mem i (Finset.mem_univ r)⟩
        (Equiv.ofBijective iS ((Fintype.bijective_iff_injective_and_card iS).mpr
          ⟨fun _ _ hab ↦ hm.1 (congrArg Subtype.val hab), by simp [Fintype.card_coe, hS]⟩)).trans eS
      invFun := fun π ↦
        let i : Fin k → Fin n := fun r ↦ (eS.symm (π r)).val
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun _ _ hab ↦ π.injective (eS.symm.injective (Subtype.ext hab)),
          by ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, i]
             exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (eS.symm (π r)).property,
               fun hj ↦ ⟨π.symm (eS ⟨j, hj⟩), by simp⟩⟩⟩⟩
      left_inv := fun _ ↦ by ext r; simp [eS]
      right_inv := fun _ ↦ by ext r; simp [eS] }
  rw [← Fintype.card_coe fiber, Fintype.card_congr equivPerm, Fintype.card_perm, Fintype.card_fin]

private lemma sum_injective_level_eq_sum_powersetCard {k n : ℕ} (g : Finset (Fin n) → ℝ) :
    (∑ i ∈ (Finset.univ : Finset (Fin k → Fin n)).filter Function.Injective,
        g (Finset.univ.image i)) =
      (k.factorial : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, g S := by
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin k → Fin n)).filter Function.Injective,
      Finset.univ.image i ∈ (Finset.univ : Finset (Fin n)).powersetCard k := fun i hi ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hi).2, Finset.card_fin]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun i ↦ g (Finset.univ.image i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hfilt :
      ((Finset.univ : Finset (Fin k → Fin n)).filter Function.Injective).filter
          (fun i ↦ Finset.univ.image i = S) =
        (Finset.univ : Finset (Fin k → Fin n)).filter
          (fun i ↦ Function.Injective i ∧ Finset.univ.image i = S) := by ext i; simp
  rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
    Finset.sum_const, nsmul_eq_mul, hfilt,
    card_injective_image_eq (Finset.mem_powersetCard.mp hS).2]

/-- On the diagonal $x = (z, \dots, z)$, `BooleanFunction.levelMultilinearForm` coincides with
`BooleanFunction.levelMultilinearEval`. -/
@[simp]
theorem levelMultilinearForm_diag (k : ℕ) {n : ℕ} (f : Ω[Fin n] → ℝ) (z : Fin n → ℝ) :
    levelMultilinearForm k f (fun _ ↦ z) = levelMultilinearEval k f z := by
  rw [levelMultilinearForm_def]
  have hite :
      (∑ i : Fin k → Fin n, symmLevelCoeff f i * ∏ r : Fin k, z (i r)) =
        ∑ i ∈ (Finset.univ : Finset (Fin k → Fin n)).filter Function.Injective,
          (fourierCoeff f (Finset.univ.image i) / (k.factorial : ℝ)) *
            ∏ j ∈ Finset.univ.image i, z j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : Function.Injective i
    · simp only [hi, ↓reduceIte, symmLevelCoeff_of_injective f hi,
        Finset.prod_image (fun a _ b _ hab ↦ hi hab)]
    · simp only [hi, ↓reduceIte, symmLevelCoeff_of_not_injective f hi, zero_mul]
  rw [hite, sum_injective_level_eq_sum_powersetCard (fun S ↦
    (fourierCoeff f S / (k.factorial : ℝ)) * ∏ j ∈ S, z j), Finset.mul_sum,
    levelMultilinearEval_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac_ne]

/-- Permutation symmetry of `BooleanFunction.levelMultilinearForm`. -/
theorem levelMultilinearForm_comp_perm (k : ℕ) {n : ℕ} (f : Ω[Fin n] → ℝ)
    (π : Equiv.Perm (Fin k)) (x : Fin k → Fin n → ℝ) :
    levelMultilinearForm k f (fun r ↦ x (π r)) = levelMultilinearForm k f x := by
  rw [levelMultilinearForm_def, levelMultilinearForm_def]
  let e : (Fin k → Fin n) ≃ (Fin k → Fin n) :=
    ⟨fun j ↦ j ∘ π, fun j ↦ j ∘ π.symm, fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [e]
  rw [symmLevelCoeff_comp_perm, Fintype.prod_equiv (π : Fin k ≃ Fin k)
    (fun r ↦ x (π r) (j (π r))) (fun r ↦ x r (j r)) (fun _ ↦ rfl)]

private lemma sum_bool_prod_mul_comp {k : ℕ} (s : Fin k → Fin k) :
    (∑ ε : Fin k → Bool, (∏ r : Fin k, σ (ε r)) * ∏ r : Fin k, σ (ε (s r))) =
      if Function.Bijective s then (2 : ℝ) ^ k else 0 := by
  split_ifs with hs
  · let π : Equiv.Perm (Fin k) := Equiv.ofBijective s hs
    have hterm (ε : Fin k → Bool) :
        (∏ r : Fin k, σ (ε r)) * ∏ r : Fin k, σ (ε (s r)) = 1 := by
      rw [Fintype.prod_equiv (π : Fin k ≃ Fin k) (fun r ↦ σ (ε (s r)))
        (fun r ↦ σ (ε r)) (fun _ ↦ rfl), ← Finset.prod_mul_distrib]
      simp [boolSign_mul_self]
    simp [hterm]
  · obtain ⟨t, ht⟩ := not_forall.mp (fun hsurj ↦
      hs ((Fintype.bijective_iff_surjective_and_card s).mpr ⟨hsurj, rfl⟩))
    have ht' : ∀ r : Fin k, s r ≠ t := not_exists.mp ht
    have hflip :
        (∑ ε : Fin k → Bool, (∏ r : Fin k, σ (ε r)) * ∏ r : Fin k, σ (ε (s r))) =
          -(∑ ε : Fin k → Bool, (∏ r : Fin k, σ (ε r)) * ∏ r : Fin k, σ (ε (s r))) := by
      conv_lhs => rw [← (flipCoordEquiv t).sum_comp]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      have h1 : (∏ r : Fin k, σ (flipCoordEquiv t ε r)) = -(∏ r : Fin k, σ (ε r)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
        simp only [flipCoordEquiv_apply, flipCoord_same, boolSign_not, neg_mul]
        congr 2
        exact Finset.prod_congr rfl fun r hr ↦ by rw [flipCoord_of_ne ε (Finset.ne_of_mem_erase hr)]
      have h2 : (∏ r : Fin k, σ (flipCoordEquiv t ε (s r))) = ∏ r : Fin k, σ (ε (s r)) :=
        Finset.prod_congr rfl fun r _ ↦ by rw [flipCoordEquiv_apply, flipCoord_of_ne ε (ht' r)]
      rw [h1, h2, neg_mul]
    linarith

private lemma card_filter_bijective_fin (k : ℕ) :
    ((Finset.univ : Finset (Fin k → Fin k)).filter Function.Bijective).card = k.factorial := by
  let S := (Finset.univ : Finset (Fin k → Fin k)).filter Function.Bijective
  let e : {s : Fin k → Fin k // s ∈ S} ≃ Equiv.Perm (Fin k) :=
    ⟨fun s ↦ Equiv.ofBijective s.val (Finset.mem_filter.mp s.property).2,
     fun π ↦ ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.bijective⟩⟩,
     fun _ ↦ Subtype.ext rfl, fun _ ↦ Equiv.ext fun _ ↦ rfl⟩
  rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

/-- **Multilinear polarization identity**: for every symmetric real $k$-linear form $T$ on a real
vector space $E$ and every $y : \mathrm{Fin}\,k \to E$,
$\sum_{\varepsilon : \mathrm{Fin}\,k \to \mathrm{Bool}} (\prod_r \sigma(\varepsilon_r))\,
T\bigl(\sum_r \sigma(\varepsilon_r) y_r, \dots, \sum_r \sigma(\varepsilon_r) y_r\bigr) =
2^k k!\, T(y)$. -/
theorem multilinear_polarization {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ E) ℝ)
    (hT : ∀ (π : Equiv.Perm (Fin k)) (x : Fin k → E), T (fun r ↦ x (π r)) = T x)
    (y : Fin k → E) :
    ∑ ε : Fin k → Bool,
        (∏ r : Fin k, σ (ε r)) * T (fun _ ↦ ∑ r : Fin k, σ (ε r) • y r) =
      (2 : ℝ) ^ k * (k.factorial : ℝ) * T y := by
  have hexp (ε : Fin k → Bool) :
      T (fun _ ↦ ∑ r : Fin k, σ (ε r) • y r) =
        ∑ s : Fin k → Fin k, (∏ r : Fin k, σ (ε (s r))) * T (fun r ↦ y (s r)) := by
    rw [T.map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [T.map_smul_univ (fun r ↦ σ (ε (s r))) (fun r ↦ y (s r)), smul_eq_mul]
      simp only [RingHom.id_apply]
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ s : Fin k → Fin k, ∑ ε : Fin k → Bool,
          (∏ r : Fin k, σ (ε r)) * ((∏ r : Fin k, σ (ε (s r))) * T (fun r ↦ y (s r)))) =
        ∑ s : Fin k → Fin k,
          (∑ ε : Fin k → Bool, (∏ r : Fin k, σ (ε r)) * ∏ r : Fin k, σ (ε (s r))) *
            T (fun r ↦ y (s r)) :=
    Finset.sum_congr rfl fun s _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ε _ ↦ by ring
  rw [hswap]; simp_rw [sum_bool_prod_mul_comp]
  have hbij :
      (∑ s : Fin k → Fin k, (if Function.Bijective s then (2 : ℝ) ^ k else 0) *
          T (fun r ↦ y (s r))) =
        ∑ s ∈ (Finset.univ : Finset (Fin k → Fin k)).filter Function.Bijective,
          (2 : ℝ) ^ k * T y := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hs
    · exact congrArg ((2 : ℝ) ^ k * ·) (hT (Equiv.ofBijective s hs) y)
    · rw [zero_mul]
  rw [hbij, Finset.sum_const, nsmul_eq_mul, card_filter_bijective_fin k]; ring

/-- Polarization operator-norm bound for `BooleanFunction.levelMultilinearForm`: whenever
$\|y_r\|_\infty \le 1$ for all $r : \mathrm{Fin}\,k$,
$|L_k(f)(y)| \le \frac{k^k}{k!} \|f^{=k}\|_\infty$. -/
theorem abs_levelMultilinearForm_le (k : ℕ) {n : ℕ} (f : Ω[Fin n] → ℝ)
    {y : Fin k → Fin n → ℝ} (hy : ∀ r, ‖y r‖ ≤ 1) :
    |levelMultilinearForm k f y| ≤ ((k : ℝ) ^ k / (k.factorial : ℝ)) * ‖fourierLevelProj k f‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [show y = fun _ ↦ (0 : Fin n → ℝ) from funext fun r ↦ Fin.elim0 r, levelMultilinearForm_diag,
      show levelMultilinearEval 0 f (0 : Fin n → ℝ) =
        levelMultilinearEval 0 f (fun _ ↦ σ false) by simp [levelMultilinearEval_def],
      levelMultilinearEval_boolSign]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (fourierLevelProj 0 f) (fun _ ↦ false)
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hpol := multilinear_polarization (levelMultilinearForm k f)
    (fun π x ↦ levelMultilinearForm_comp_perm k f π x) y
  have hterm (ε : Fin k → Bool) :
      |(∏ r : Fin k, σ (ε r)) *
          levelMultilinearForm k f (fun _ ↦ ∑ r : Fin k, σ (ε r) • y r)| ≤
        (k : ℝ) ^ k * ‖fourierLevelProj k f‖ := by
    let zε : Fin n → ℝ := (1 / (k : ℝ)) • ∑ r : Fin k, σ (ε r) • y r
    have hscale : (fun _ : Fin k ↦ ∑ r : Fin k, σ (ε r) • y r) =
        fun _ : Fin k ↦ (k : ℝ) • zε := funext fun _ ↦ by
      dsimp [zε]; rw [smul_smul, mul_one_div_cancel hk_real.ne', one_smul]
    have hmap : levelMultilinearForm k f (fun _ ↦ ∑ r : Fin k, σ (ε r) • y r) =
        (k : ℝ) ^ k * levelMultilinearEval k f zε := by
      rw [hscale, (levelMultilinearForm k f).map_smul_univ (fun _ ↦ (k : ℝ)) (fun _ ↦ zε),
        smul_eq_mul, levelMultilinearForm_diag]
      simp only [RingHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hzε_bnd : ∀ j : Fin n, |zε j| ≤ 1 := fun j ↦ by
      rw [show zε j = (1 / (k : ℝ)) * ∑ r : Fin k, σ (ε r) * y r j by
        simp [zε, Finset.sum_apply, smul_eq_mul], abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / k)]
      calc (1 / (k : ℝ)) * |∑ r : Fin k, σ (ε r) * y r j|
          ≤ (1 / (k : ℝ)) * ∑ r : Fin k, |σ (ε r) * y r j| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (k : ℝ)) * ∑ _r : Fin k, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
            rw [abs_mul, abs_boolSign, one_mul]
            simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg zero_le_one).mp (hy r) j
        _ = 1 := by simp [hk_real.ne']
    have hprod_abs : |∏ r : Fin k, σ (ε r)| = 1 := by rw [Finset.abs_prod]; simp
    rw [abs_mul, hprod_abs, one_mul, hmap, abs_mul, abs_of_nonneg (by positivity)]
    have hle := abs_levelMultilinearEval_le_norm k f hzε_bnd
    rw [norm_eq_of_fintype instFintypeBoolCube Pi.instFintype] at hle
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hsum_le :
      (2 : ℝ) ^ k * (k.factorial : ℝ) * |levelMultilinearForm k f y| ≤
        (2 : ℝ) ^ k * ((k : ℝ) ^ k * ‖fourierLevelProj k f‖) := by
    have hden_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) := by positivity
    calc (2 : ℝ) ^ k * (k.factorial : ℝ) * |levelMultilinearForm k f y|
        = |(2 : ℝ) ^ k * (k.factorial : ℝ) * levelMultilinearForm k f y| := by
          rw [abs_mul, abs_of_nonneg hden_nn]
      _ = |∑ ε : Fin k → Bool, (∏ r : Fin k, σ (ε r)) *
            levelMultilinearForm k f (fun _ ↦ ∑ r : Fin k, σ (ε r) • y r)| := by rw [hpol]
      _ ≤ ∑ ε : Fin k → Bool, |(∏ r : Fin k, σ (ε r)) *
            levelMultilinearForm k f (fun _ ↦ ∑ r : Fin k, σ (ε r) • y r)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ε : Fin k → Bool, (k : ℝ) ^ k * ‖fourierLevelProj k f‖ :=
          Finset.sum_le_sum fun ε _ ↦ hterm ε
      _ = (2 : ℝ) ^ k * ((k : ℝ) ^ k * ‖fourierLevelProj k f‖) := by simp
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_mul_eq_mul_div, le_div_iff₀ hfac]; nlinarith

end SymmetricMultilinearForm

/-! ### Section 3: Homogeneous and Full Discrete Bohnenblust–Hille Inequalities -/

section BohnenblustHilleInequalities

/-- Finite $\ell_q \le \ell_p$ monotonicity for $0 < p \le q$:
$(\sum_{s \in S} |a(s)|^q)^{1/q} \le (\sum_{s \in S} |a(s)|^p)^{1/p}$. -/
theorem sum_abs_rpow_le_of_le {α : Type*} (S : Finset α) (a : α → ℝ) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) :
    (∑ s ∈ S, |a s| ^ q) ^ (1 / q) ≤ (∑ s ∈ S, |a s| ^ p) ^ (1 / p) := by
  have hq : 0 < q := hp.trans_le hpq
  set M : ℝ := (∑ s ∈ S, |a s| ^ p) ^ (1 / p)
  have hM_nn : 0 ≤ M :=
    Real.rpow_nonneg (Finset.sum_nonneg fun s _ ↦ Real.rpow_nonneg (abs_nonneg (a s)) p) _
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hsum0 : ∑ s ∈ S, |a s| ^ p = 0 :=
      (Real.rpow_eq_zero (Finset.sum_nonneg fun s _ ↦ Real.rpow_nonneg (abs_nonneg (a s)) p)
        (one_div_ne_zero hp.ne')).mp hM0.symm
    have hq0 : ∑ s ∈ S, |a s| ^ q = 0 := Finset.sum_eq_zero fun s hs ↦ by
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
        Real.rpow_nonneg (abs_nonneg (a t)) p).mp hsum0 s hs
      rw [abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg (a s)) hp.ne').mp hp0),
        abs_zero, Real.zero_rpow hq.ne']
    rw [hq0, Real.zero_rpow (one_div_ne_zero hq.ne'), ← hM0]
  · have hMp : ∑ s ∈ S, |a s| ^ p = M ^ p := by
      dsimp [M]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun s _ ↦ Real.rpow_nonneg (abs_nonneg (a s)) p),
        one_div_mul_cancel hp.ne', Real.rpow_one]
    have hpoint : ∀ s ∈ S, (|a s| / M) ^ q ≤ (|a s| / M) ^ p := fun s hs ↦ by
      have hdiv_pow : (|a s| / M) ^ p ≤ 1 := by
        rw [Real.div_rpow (abs_nonneg (a s)) hM_pos.le,
          div_le_one (Real.rpow_pos_of_pos hM_pos p), ← hMp]
        exact Finset.single_le_sum (fun t _ ↦ Real.rpow_nonneg (abs_nonneg (a t)) p) hs
      have hle1 : |a s| / M ≤ 1 := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hM_pos.le) p)
          hdiv_pow (one_div_nonneg.mpr hp.le)
        rwa [← Real.rpow_mul (div_nonneg (abs_nonneg _) hM_pos.le), mul_one_div_cancel hp.ne',
          Real.rpow_one, Real.one_rpow] at hpow
      rcases eq_or_lt_of_le (div_nonneg (abs_nonneg (a s)) hM_pos.le) with h0 | hpos
      · rw [← h0, Real.zero_rpow hq.ne', Real.zero_rpow hp.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hle1 hpq
    have hdiv_sum : (∑ s ∈ S, |a s| ^ q) / M ^ q ≤ 1 := by
      calc (∑ s ∈ S, |a s| ^ q) / M ^ q
          = ∑ s ∈ S, (|a s| / M) ^ q := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ ↦
              (Real.div_rpow (abs_nonneg (a s)) hM_pos.le q).symm
        _ ≤ ∑ s ∈ S, (|a s| / M) ^ p := Finset.sum_le_sum hpoint
        _ = (∑ s ∈ S, |a s| ^ p) / M ^ p := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ ↦
              Real.div_rpow (abs_nonneg (a s)) hM_pos.le p
        _ = 1 := by rw [hMp, div_self (Real.rpow_pos_of_pos hM_pos p).ne']
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun s _ ↦ Real.rpow_nonneg (abs_nonneg (a s)) q)
      ((div_le_one (Real.rpow_pos_of_pos hM_pos q)).mp hdiv_sum) (one_div_nonneg.mpr hq.le)
    rwa [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one] at hpow

/-- `[Fintype ι]` specialization of finite $\ell_q \le \ell_p$ monotonicity for $0 < p \le q$. -/
theorem sum_univ_abs_rpow_le_of_le {ι : Type*} [Fintype ι] (a : ι → ℝ) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) :
    (∑ i : ι, |a i| ^ q) ^ (1 / q) ≤ (∑ i : ι, |a i| ^ p) ^ (1 / p) :=
  sum_abs_rpow_le_of_le Finset.univ a hp hpq

private lemma fourierCoeff_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (f : Ω[ι] → ℝ) (T : Finset ι') :
    fourierCoeff (fun y : Ω[ι'] ↦ f (y ∘ e.symm)) T = fourierCoeff f (T.map e.toEmbedding) := by
  let eΩ : Ω[ι'] ≃ Ω[ι] :=
    ⟨fun y ↦ y ∘ e.symm, fun x ↦ x ∘ e, fun _ ↦ funext fun _ ↦ by simp,
      fun _ ↦ funext fun _ ↦ by simp⟩
  have hwalsh : ∀ y : Ω[ι'], walshChar T y = walshChar (T.map e.toEmbedding) (eΩ y) := fun y ↦ by
    rw [walshChar_def, walshChar_def, Finset.prod_map]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [eΩ]
  rw [fourierCoeff_def, cubeInner_def, cubeExpect_def, fourierCoeff_def, cubeInner_def,
    cubeExpect_def, Fintype.card_congr e]
  congr 1
  calc ∑ y : Ω[ι'], f (y ∘ e.symm) * walshChar T y
      = ∑ y : Ω[ι'], f (eΩ y) * walshChar (T.map e.toEmbedding) (eΩ y) :=
        Finset.sum_congr rfl fun y _ ↦ by rw [hwalsh y]; rfl
    _ = ∑ x : Ω[ι], f x * walshChar (T.map e.toEmbedding) x :=
        eΩ.sum_comp (fun x ↦ f x * walshChar (T.map e.toEmbedding) x)

private lemma norm_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (f : Ω[ι] → ℝ) : ‖fun y : Ω[ι'] ↦ f (y ∘ e.symm)‖ = ‖f‖ := by
  let g : Ω[ι'] → ℝ := fun y ↦ f (y ∘ e.symm)
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun y ↦ by
      simpa only [Real.norm_eq_abs, g] using norm_le_pi_norm f (y ∘ e.symm))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg g)).mpr fun x ↦ ?_)
  have hx : f x = g (x ∘ e) := by dsimp [g]; congr 1; ext i; simp
  rw [hx]; simpa only [Real.norm_eq_abs] using norm_le_pi_norm g (x ∘ e)

private lemma hasFourierDegreeLE_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) {d : ℕ} {f : Ω[ι] → ℝ} (hf : HasFourierDegreeLE d f) :
    HasFourierDegreeLE d (fun y : Ω[ι'] ↦ f (y ∘ e.symm)) := fun T hT ↦ by
  rw [fourierCoeff_comp_equiv]; exact hf (T.map e.toEmbedding) (by simpa using hT)

private lemma sum_rpow_fourierCoeff_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (f : Ω[ι] → ℝ) (q : ℝ) :
    ∑ T : Finset ι', |fourierCoeff (fun y : Ω[ι'] ↦ f (y ∘ e.symm)) T| ^ q =
      ∑ S : Finset ι, |fourierCoeff f S| ^ q :=
  Finset.sum_bij (fun T _ ↦ T.map e.toEmbedding) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Finset.map_injective e.toEmbedding h)
    (fun S _ ↦ ⟨S.map e.symm.toEmbedding, Finset.mem_univ _, by ext i; simp⟩)
    (fun T _ ↦ by rw [fourierCoeff_comp_equiv])

private lemma sum_powersetCard_rpow_fourierCoeff_le_fin {k n : ℕ} (hk : 1 ≤ k)
    (f : Ω[Fin n] → ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        |fourierCoeff f S| ^ TauCeti.bhExponent k) ^ (1 / TauCeti.bhExponent k) ≤
      (Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k * ‖fourierLevelProj k f‖ := by
  set p : ℝ := TauCeti.bhExponent k
  have hp0 : 0 < p := by
    have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    dsimp [p]; rw [TauCeti.bhExponent_def]; positivity
  have hbh := TauCeti.bh_multilinearMap_rpow_le hk (levelMultilinearForm k f)
    (by positivity : 0 ≤ ((k : ℝ) ^ k / (k.factorial : ℝ)) * ‖fourierLevelProj k f‖)
    (fun y hy ↦ abs_levelMultilinearForm_le k f hy)
  simp_rw [levelMultilinearForm_single] at hbh
  set c : ℝ := (k.factorial : ℝ)
  have hc1 : 1 ≤ c := Nat.one_le_cast.mpr (Nat.factorial_pos k)
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  have hsum_eq :
      (∑ i : Fin k → Fin n, |symmLevelCoeff f i| ^ p) =
        (c / c ^ p) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          |fourierCoeff f S| ^ p := by
    have hsplit :
        (∑ i : Fin k → Fin n, |symmLevelCoeff f i| ^ p) =
          ∑ i ∈ (Finset.univ : Finset (Fin k → Fin n)).filter Function.Injective,
            (|fourierCoeff f (Finset.univ.image i)| / c) ^ p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : Function.Injective i
      · simp only [hi, ↓reduceIte, symmLevelCoeff_of_injective f hi, abs_div]
        rw [show (k.factorial : ℝ) = c from rfl, abs_of_pos hc0]
      · simp only [hi, ↓reduceIte, symmLevelCoeff_of_not_injective f hi, abs_zero,
          Real.zero_rpow hp0.ne']
    rw [hsplit, sum_injective_level_eq_sum_powersetCard (fun S ↦ (|fourierCoeff f S| / c) ^ p)]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    change c * (|fourierCoeff f S| / c) ^ p = (c / c ^ p) * |fourierCoeff f S| ^ p
    rw [Real.div_rpow (abs_nonneg _) hc0.le]; ring
  have hpow_eq :
      (∑ i : Fin k → Fin n, |symmLevelCoeff f i| ^ p) ^ (1 / p) =
        (c ^ (1 / p) / c) * (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          |fourierCoeff f S| ^ p) ^ (1 / p) := by
    rw [hsum_eq, Real.mul_rpow (div_nonneg hc0.le (Real.rpow_nonneg hc0.le p))
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
      Real.div_rpow hc0.le (Real.rpow_nonneg hc0.le p),
      ← Real.rpow_mul hc0.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [hpow_eq] at hbh
  have hc_one : 1 ≤ c ^ (1 / p) := Real.one_le_rpow hc1 (by positivity)
  have hcoeff_pos : 0 < c ^ (1 / p) / c := div_pos (zero_lt_one.trans_le hc_one) hc0
  calc (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, |fourierCoeff f S| ^ p) ^ (1 / p)
      = (c / c ^ (1 / p)) * ((c ^ (1 / p) / c) *
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            |fourierCoeff f S| ^ p) ^ (1 / p)) := by field_simp [hc0.ne', hcoeff_pos.ne']
    _ ≤ (c / c ^ (1 / p)) *
          ((Real.sqrt 3) ^ (k - 1) * (((k : ℝ) ^ k / c) * ‖fourierLevelProj k f‖)) :=
        mul_le_mul_of_nonneg_left hbh (by positivity)
    _ = ((Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k * ‖fourierLevelProj k f‖) / c ^ (1 / p) := by
        field_simp [hc0.ne']
    _ ≤ (Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k * ‖fourierLevelProj k f‖ :=
        div_le_self (by positivity) hc_one

/-- **Homogeneous level-$k$ Bohnenblust–Hille inequality** on $(\iota \to \mathrm{Bool}) \to
\mathbb{R}$: for $k \ge 1$,
$\bigl(\sum_{|S| = k} |\widehat{f}(S)|^{2k/(k+1)}\bigr)^{(k+1)/(2k)} \le
(\sqrt{3})^{k-1} k^k \|f^{=k}\|_\infty$. -/
theorem sum_powersetCard_rpow_fourierCoeff_le {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1 ≤ k)
    (f : Ω[ι] → ℝ) :
    (∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
        |fourierCoeff f S| ^ TauCeti.bhExponent k) ^ (1 / TauCeti.bhExponent k) ≤
      (Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k * ‖fourierLevelProj k f‖ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let g : Ω[Fin (Fintype.card ι)] → ℝ := fun y ↦ f (y ∘ e.symm)
  have hfin := sum_powersetCard_rpow_fourierCoeff_le_fin hk g
  have hbij : ∀ (h : Finset ι → ℝ) (h' : Finset (Fin (Fintype.card ι)) → ℝ),
      (∀ T, h' T = h (T.map e.toEmbedding)) →
      ∑ T ∈ (Finset.univ : Finset (Fin (Fintype.card ι))).powersetCard k, h' T =
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, h S := fun h h' hcomp ↦
    Finset.sum_bij (fun T _ ↦ T.map e.toEmbedding)
      (fun _ hT ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        simpa using (Finset.mem_powersetCard.mp hT).2⟩)
      (fun _ _ _ _ heq ↦ Finset.map_injective e.toEmbedding heq)
      (fun S hS ↦ ⟨S.map e.symm.toEmbedding,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          simpa using (Finset.mem_powersetCard.mp hS).2⟩, by ext i; simp⟩)
      (fun T _ ↦ hcomp T)
  have hsum_eq := hbij (fun S ↦ |fourierCoeff f S| ^ TauCeti.bhExponent k)
    (fun T ↦ |fourierCoeff g T| ^ TauCeti.bhExponent k) (fun T ↦ by rw [fourierCoeff_comp_equiv])
  have hproj_eq : (fun y : Ω[Fin (Fintype.card ι)] ↦ fourierLevelProj k f (y ∘ e.symm)) =
      fourierLevelProj k g := by
    ext y; rw [fourierLevelProj_def, fourierLevelProj_def]
    exact (hbij _ _ fun T ↦ by
      rw [fourierCoeff_comp_equiv, walshChar_def, walshChar_def, Finset.prod_map]
      exact congrArg (fourierCoeff f (T.map e.toEmbedding) * ·)
        (Finset.prod_congr rfl fun j _ ↦ by simp)).symm
  have hnorm_eq : ‖fourierLevelProj k g‖ = ‖fourierLevelProj k f‖ := by
    rw [← hproj_eq, norm_eq_of_fintype Pi.instFintype instFintypeBoolCube, norm_comp_equiv]
  rwa [hsum_eq, hnorm_eq] at hfin

/-- Explicit bounded-degree Bohnenblust–Hille polynomial constant obtained by summing the
homogeneous level-$k$ bounds with Figiel's Rademacher projection constants $|\tilde{c}(d, k)|$. -/
def bhPolyConst (d : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    if k = 0 then 1
    else (Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k * |Polynomial.Chebyshev.chebyshevTildeCoeff d k|

/-- Definitional unfolding of `BooleanFunction.bhPolyConst`. -/
lemma bhPolyConst_def (d : ℕ) :
    bhPolyConst d =
      ∑ k ∈ Finset.range (d + 1),
        if k = 0 then 1
        else (Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k *
          |Polynomial.Chebyshev.chebyshevTildeCoeff d k| := rfl

/-- Every value of `BooleanFunction.bhPolyConst` satisfies `1 ≤ bhPolyConst d`. -/
theorem one_le_bhPolyConst (d : ℕ) : 1 ≤ bhPolyConst d := by
  rw [bhPolyConst_def, Finset.sum_range_succ']
  simp only [↓reduceIte]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range d,
      if k + 1 = 0 then (1 : ℝ)
      else (Real.sqrt 3) ^ (k + 1 - 1) * ((k + 1 : ℕ) : ℝ) ^ (k + 1) *
        |Polynomial.Chebyshev.chebyshevTildeCoeff d (k + 1)| :=
    Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity
  linarith

/-- Every value of `BooleanFunction.bhPolyConst` is strictly positive. -/
theorem bhPolyConst_pos (d : ℕ) : 0 < bhPolyConst d :=
  zero_lt_one.trans_le (one_le_bhPolyConst d)

/-- Value at degree $0$: `bhPolyConst 0 = 1`. -/
@[simp]
lemma bhPolyConst_zero : bhPolyConst 0 = 1 := by simp [bhPolyConst_def]

/-- Value at degree $1$: `bhPolyConst 1 = 2`. -/
@[simp]
lemma bhPolyConst_one : bhPolyConst 1 = 2 := by
  rw [bhPolyConst_def, Finset.sum_range_succ, Finset.sum_range_one,
    Polynomial.Chebyshev.chebyshevTildeCoeff_self]
  norm_num

/-- **Discrete Bohnenblust–Hille polynomial inequality** (explicit constant `bhPolyConst d`):
for any finite index type $\iota$, degree $d \ge 1$, and $f : (\iota \to \mathrm{Bool}) \to
\mathbb{R}$ with Walsh–Fourier degree at most $d$,
$\bigl(\sum_{S \subseteq \iota} |\widehat{f}(S)|^{2d/(d+1)}\bigr)^{(d+1)/(2d)} \le
\mathrm{bhPolyConst}(d)\,\|f\|_\infty$. -/
theorem HasFourierDegreeLE.sum_rpow_fourierCoeff_le {ι : Type*} [Fintype ι] {d : ℕ}
    (hd : 1 ≤ d) {f : Ω[ι] → ℝ} (hf : HasFourierDegreeLE d f) :
    (∑ S : Finset ι, |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
        (1 / TauCeti.bhExponent d) ≤
      bhPolyConst d * ‖f‖ := by
  set p : ℝ := TauCeti.bhExponent d
  have hp1 : 1 ≤ p := TauCeti.one_le_bhExponent hd
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hdeg_split :
      (∑ S : Finset ι, |fourierCoeff f S| ^ p) =
        ∑ k ∈ Finset.range (d + 1),
          ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, |fourierCoeff f S| ^ p := by
    have hfilt :
        (∑ S : Finset ι, |fourierCoeff f S| ^ p) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), |fourierCoeff f S| ^ p := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot ↦ ?_
      rw [hf S (lt_of_not_ge fun hle ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hle⟩)),
        abs_zero, Real.zero_rpow hp0.ne']
    rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset ι ↦ S.card)
      (fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), h⟩⟩
  let a : ℕ → ℝ := fun k ↦
    (∑ S ∈ (Finset.univ : Finset ι).powersetCard k, |fourierCoeff f S| ^ p) ^ (1 / p)
  have ha_pow (k : ℕ) :
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, |fourierCoeff f S| ^ p = a k ^ p := by
    dsimp [a]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hsum_levels :
      (∑ S : Finset ι, |fourierCoeff f S| ^ p) ^ (1 / p) ≤ ∑ k ∈ Finset.range (d + 1), a k := by
    rw [hdeg_split]; simp_rw [ha_pow]
    have ha_nn (k : ℕ) : 0 ≤ a k := Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
    have hmono := sum_abs_rpow_le_of_le (Finset.range (d + 1)) a zero_lt_one hp1
    simp_rw [abs_of_nonneg (ha_nn _), Real.rpow_one, div_one] at hmono
    simpa only [Real.rpow_one] using hmono
  have hterm (k : ℕ) (hk : k ∈ Finset.range (d + 1)) :
      a k ≤ (if k = 0 then 1
        else (Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k *
          |Polynomial.Chebyshev.chebyshevTildeCoeff d k|) * ‖f‖ := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [↓reduceIte, one_mul]
      have ha0 : a 0 = |fourierCoeff f ∅| := by
        dsimp [a]; rw [Finset.powersetCard_zero, Finset.sum_singleton,
          ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      rw [ha0, fourierCoeff_empty]
      exact (abs_cubeExpect_le f).trans ((cubeExpect_mono fun x ↦ by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm f x).trans_eq (cubeExpect_const ‖f‖))
    · simp only [hk_pos.ne', ↓reduceIte]
      have hpk_pos : 0 < TauCeti.bhExponent k := by
        have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk_pos
        rw [TauCeti.bhExponent_def]; positivity
      calc a k
          ≤ (∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
              |fourierCoeff f S| ^ TauCeti.bhExponent k) ^ (1 / TauCeti.bhExponent k) :=
            sum_abs_rpow_le_of_le ((Finset.univ : Finset ι).powersetCard k) (fourierCoeff f)
              hpk_pos (TauCeti.bhExponent_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        _ ≤ (Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k * ‖fourierLevelProj k f‖ :=
            sum_powersetCard_rpow_fourierCoeff_le hk_pos f
        _ ≤ (Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k *
              (|Polynomial.Chebyshev.chebyshevTildeCoeff d k| * ‖f‖) :=
            mul_le_mul_of_nonneg_left (hf.norm_fourierLevelProj_le k) (by positivity)
        _ = (Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k *
              |Polynomial.Chebyshev.chebyshevTildeCoeff d k| * ‖f‖ := by ring
  calc (∑ S : Finset ι, |fourierCoeff f S| ^ p) ^ (1 / p)
      ≤ ∑ k ∈ Finset.range (d + 1), a k := hsum_levels
    _ ≤ ∑ k ∈ Finset.range (d + 1),
          (if k = 0 then 1 else (Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k *
            |Polynomial.Chebyshev.chebyshevTildeCoeff d k|) * ‖f‖ := Finset.sum_le_sum hterm
    _ = bhPolyConst d * ‖f‖ := by rw [← Finset.sum_mul, bhPolyConst_def]

/-- **Sharp degree-1 discrete Bohnenblust–Hille inequality**: every affine Walsh polynomial
(`HasFourierDegreeLE 1 f`) satisfies $\sum_{S \subseteq \iota} |\widehat{f}(S)| \le \|f\|_\infty$.
-/
theorem HasFourierDegreeLE.sum_abs_fourierCoeff_le_norm {ι : Type*} [Fintype ι]
    {f : Ω[ι] → ℝ} (hf : HasFourierDegreeLE 1 f) :
    ∑ S : Finset ι, |fourierCoeff f S| ≤ ‖f‖ := by
  classical
  have hsum_split :
      ∑ S : Finset ι, |fourierCoeff f S| =
        |fourierCoeff f ∅| + ∑ i : ι, |fourierCoeff f {i}| := by
    have hfilt :
        ∑ S : Finset ι, |fourierCoeff f S| =
          ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ 1), |fourierCoeff f S| := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot ↦ ?_
      rw [hf S (lt_of_not_ge fun hle ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hle⟩)),
        abs_zero]
    have hset :
        Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ 1) =
          insert ∅ ((Finset.univ : Finset ι).powersetCard 1) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_powersetCard, Finset.subset_univ, ← Finset.card_eq_zero]; omega
    rw [hfilt, hset, Finset.sum_insert (by simp), Finset.powersetCard_one, Finset.sum_map]; simp
  let s₀ : ℝ := if 0 ≤ fourierCoeff f ∅ then 1 else -1
  have hs₀_abs : |s₀| = 1 := by dsimp [s₀]; split_ifs <;> norm_num
  have hs₀_empty : s₀ * fourierCoeff f ∅ = |fourierCoeff f ∅| := by
    dsimp [s₀]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  let x : Ω[ι] := fun i ↦ if 0 ≤ s₀ * fourierCoeff f {i} then false else true
  have hs₀_single (i : ι) : s₀ * (fourierCoeff f {i} * σ (x i)) = |fourierCoeff f {i}| := by
    dsimp [x]; split_ifs with h
    · rw [boolSign_false, mul_one, ← abs_of_nonneg h, abs_mul, hs₀_abs, one_mul]
    · rw [boolSign_true, mul_neg_one, mul_neg, ← abs_of_neg (lt_of_not_ge h), abs_mul,
        hs₀_abs, one_mul]
  have hfx : s₀ * f x = |fourierCoeff f ∅| + ∑ i : ι, |fourierCoeff f {i}| := by
    rw [(eq_fourierTruncProj_of_hasFourierDegreeLE hf x).trans (fourierTruncProj_one_eq f x),
      mul_add, hs₀_empty, Finset.mul_sum]
    exact congrArg (|fourierCoeff f ∅| + ·) (Finset.sum_congr rfl fun i _ ↦ hs₀_single i)
  have hnn : 0 ≤ |fourierCoeff f ∅| + ∑ i : ι, |fourierCoeff f {i}| :=
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [← hfx] at hnn
  rw [hsum_split, ← hfx, ← abs_of_nonneg hnn, abs_mul, hs₀_abs, one_mul,
    norm_eq_of_fintype instFintypeBoolCube Pi.instFintype f]
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm f x

/-- The optimal dimension-free discrete Bohnenblust–Hille constant $B_d$ for degree-$d$ real
polynomials on the Boolean hypercube, defined as the infimum of all constants $C \ge 0$ valid
across all ambient dimensions $n \ge d$. -/
def discreteBohnenblustHilleConst (d : ℕ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ {n : ℕ}, d ≤ n → ∀ f : Ω[Fin n] → ℝ, HasFourierDegreeLE d f →
    (∑ S : Finset (Fin n), |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
      (1 / TauCeti.bhExponent d) ≤ C * ‖f‖}

/-- Definitional unfolding of `BooleanFunction.discreteBohnenblustHilleConst`. -/
lemma discreteBohnenblustHilleConst_def (d : ℕ) :
    discreteBohnenblustHilleConst d =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ {n : ℕ}, d ≤ n → ∀ f : Ω[Fin n] → ℝ, HasFourierDegreeLE d f →
        (∑ S : Finset (Fin n), |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
          (1 / TauCeti.bhExponent d) ≤ C * ‖f‖} := rfl

private lemma bhPolyConst_mem_bhSet {d : ℕ} (hd : 1 ≤ d) :
    bhPolyConst d ∈
      {C : ℝ | 0 ≤ C ∧ ∀ {n : ℕ}, d ≤ n → ∀ f : Ω[Fin n] → ℝ, HasFourierDegreeLE d f →
        (∑ S : Finset (Fin n), |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
          (1 / TauCeti.bhExponent d) ≤ C * ‖f‖} :=
  ⟨(one_le_bhPolyConst d).trans' zero_le_one, fun _ _ hf ↦ by
    simpa only [norm_eq_of_fintype instFintypeBoolCube Pi.instFintype] using
      hf.sum_rpow_fourierCoeff_le hd⟩

/-- For every $d \ge 1$, `discreteBohnenblustHilleConst d ≥ 1` (tested on the constant
function $1$). -/
theorem one_le_discreteBohnenblustHilleConst {d : ℕ} (hd : 1 ≤ d) :
    1 ≤ discreteBohnenblustHilleConst d := by
  have hp0 : 0 < TauCeti.bhExponent d := by
    have hdR : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    rw [TauCeti.bhExponent_def]; positivity
  rw [discreteBohnenblustHilleConst_def]
  refine le_csInf ⟨bhPolyConst d, bhPolyConst_mem_bhSet hd⟩ fun C hC ↦ ?_
  let f1 : Ω[Fin d] → ℝ := fun _ ↦ 1
  have hf1_norm : ‖f1‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num [f1])
    (by simpa only [f1, Real.norm_eq_abs, abs_one] using norm_le_pi_norm f1 (fun _ ↦ false))
  have hf1_sum :
      (∑ S : Finset (Fin d), |fourierCoeff f1 S| ^ TauCeti.bhExponent d) ^
          (1 / TauCeti.bhExponent d) = 1 := by
    have hterm (S : Finset (Fin d)) :
        |fourierCoeff f1 S| ^ TauCeti.bhExponent d = if S = ∅ then 1 else 0 := by
      dsimp [f1]; rw [fourierCoeff_const]
      by_cases hS : S = ∅
      · subst hS; simp
      · simp [Finset.ne_empty_iff_nonempty.mp hS, hS, Real.zero_rpow hp0.ne']
    simp_rw [hterm]; simp [Real.one_rpow]
  have h1 := hC.2 le_rfl f1 (hasFourierDegreeLE_const d 1)
  rwa [hf1_sum, hf1_norm, mul_one] at h1

/-- For every $d \ge 1$, `0 < discreteBohnenblustHilleConst d`. -/
theorem discreteBohnenblustHilleConst_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < discreteBohnenblustHilleConst d :=
  zero_lt_one.trans_le (one_le_discreteBohnenblustHilleConst hd)

/-- Upper bound `discreteBohnenblustHilleConst d ≤ bhPolyConst d` for all $d \ge 1$. -/
theorem discreteBohnenblustHilleConst_le_bhPolyConst {d : ℕ} (hd : 1 ≤ d) :
    discreteBohnenblustHilleConst d ≤ bhPolyConst d := by
  rw [discreteBohnenblustHilleConst_def]
  exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ (bhPolyConst_mem_bhSet hd)

/-- Least-constant characterization of `BooleanFunction.discreteBohnenblustHilleConst`: any
dimension-free bound $C \ge 0$ valid for all $n \ge d$ satisfies
`discreteBohnenblustHilleConst d ≤ C`. -/
theorem discreteBohnenblustHilleConst_le_of_forall {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ {n : ℕ}, d ≤ n → ∀ f : Ω[Fin n] → ℝ, HasFourierDegreeLE d f →
      (∑ S : Finset (Fin n), |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
        (1 / TauCeti.bhExponent d) ≤ C * ‖f‖) :
    discreteBohnenblustHilleConst d ≤ C := by
  rw [discreteBohnenblustHilleConst_def]
  exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hC, h⟩

/-- **Sharp discrete Bohnenblust–Hille inequality**: for all $1 \le d \le n$ and every
polynomial $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ of Walsh–Fourier degree at
most $d$,
$\bigl(\sum_{S \subseteq [n]} |\widehat{f}(S)|^{2d/(d+1)}\bigr)^{(d+1)/(2d)} \le
B_d\,\|f\|_\infty$. -/
theorem HasFourierDegreeLE.sum_rpow_fourierCoeff_le_sharp {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {f : Ω[Fin n] → ℝ} (hf : HasFourierDegreeLE d f) :
    (∑ S : Finset (Fin n), |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
        (1 / TauCeti.bhExponent d) ≤
      discreteBohnenblustHilleConst d * ‖f‖ := by
  have hp0 : 0 < TauCeti.bhExponent d := by
    have hdR : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    rw [TauCeti.bhExponent_def]; positivity
  set lhs : ℝ := (∑ S : Finset (Fin n), |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
    (1 / TauCeti.bhExponent d)
  rcases eq_or_lt_of_le (norm_nonneg f) with h0 | hpos
  · have hf0 : f = 0 := norm_eq_zero.mp h0.symm
    have hlhs0 : lhs = 0 := by
      dsimp [lhs]; simp [hf0, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
    rw [hlhs0, ← h0, mul_zero]
  · rw [← div_le_iff₀ hpos, discreteBohnenblustHilleConst_def]
    refine le_csInf ⟨bhPolyConst d, bhPolyConst_mem_bhSet hd⟩ fun C hC ↦ ?_
    exact (div_le_iff₀ hpos).mpr (hC.2 hdn f hf)

/-- Arbitrary-index sharp discrete Bohnenblust–Hille inequality for finite types $\iota$ with
$d \le |\iota|$. -/
theorem HasFourierDegreeLE.sum_rpow_fourierCoeff_le_sharp_of_le_card {ι : Type*} [Fintype ι]
    {d : ℕ} (hd : 1 ≤ d) (hdι : d ≤ Fintype.card ι) {f : Ω[ι] → ℝ} (hf : HasFourierDegreeLE d f) :
    (∑ S : Finset ι, |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
        (1 / TauCeti.bhExponent d) ≤
      discreteBohnenblustHilleConst d * ‖f‖ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let g : Ω[Fin (Fintype.card ι)] → ℝ := fun y ↦ f (y ∘ e.symm)
  have hfin := (hasFourierDegreeLE_comp_equiv e hf).sum_rpow_fourierCoeff_le_sharp hd hdι
  rw [sum_rpow_fourierCoeff_comp_equiv e f] at hfin
  rwa [norm_eq_of_fintype Pi.instFintype instFintypeBoolCube g, norm_comp_equiv e f] at hfin

/-- Exact degree-1 sharp Bohnenblust–Hille constant: `discreteBohnenblustHilleConst 1 = 1`. -/
@[simp]
theorem discreteBohnenblustHilleConst_one : discreteBohnenblustHilleConst 1 = 1 := by
  refine le_antisymm ?_ (one_le_discreteBohnenblustHilleConst le_rfl)
  refine discreteBohnenblustHilleConst_le_of_forall zero_le_one fun _ f hf ↦ ?_
  simpa only [TauCeti.bhExponent_one, Real.rpow_one, div_one, one_mul,
    norm_eq_of_fintype instFintypeBoolCube Pi.instFintype f] using
    hf.sum_abs_fourierCoeff_le_norm

end BohnenblustHilleInequalities

/-! ### Section 4: Non-Vacuity, Lower Bounds, and Sharpness Witnesses -/

section Witnesses

private lemma finset_fin2_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by revert S; decide

private lemma sum_finset_fin2 (g : Finset (Fin 2) → ℝ) :
    ∑ S : Finset (Fin 2), g S = g ∅ + g {0} + g {1} + g Finset.univ := by
  have hU : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by decide
  rw [hU, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private def dOneAttainWitness (x : Ω[Fin 2]) : ℝ := 1 + σ (x 0) + σ (x 1)

private lemma dOneAttainWitness_eq_sum (x : Ω[Fin 2]) :
    dOneAttainWitness x = walshChar ∅ x + walshChar {0} x + walshChar {1} x := by
  simp [dOneAttainWitness]

private lemma norm_dOneAttainWitness : ‖dOneAttainWitness‖ = 3 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun x ↦ ?_) ?_
  · rw [Real.norm_eq_abs, dOneAttainWitness]
    calc |1 + σ (x 0) + σ (x 1)| ≤ |1 + σ (x 0)| + |σ (x 1)| := abs_add_le _ _
      _ ≤ |1| + |σ (x 0)| + |σ (x 1)| := by linarith [abs_add_le (1 : ℝ) (σ (x 0))]
      _ = 3 := by simp [abs_boolSign]; norm_num
  · have hval : |dOneAttainWitness (fun _ ↦ false)| = 3 := by
      norm_num [dOneAttainWitness, boolSign_false]
    rw [← hval]; simpa only [Real.norm_eq_abs] using norm_le_pi_norm dOneAttainWitness _

private lemma fourierCoeff_dOneAttainWitness_eval :
    fourierCoeff dOneAttainWitness ∅ = 1 ∧ fourierCoeff dOneAttainWitness {0} = 1 ∧
      fourierCoeff dOneAttainWitness {1} = 1 ∧ fourierCoeff dOneAttainWitness Finset.univ = 0 := by
  have hfun : dOneAttainWitness = fun x ↦ walshChar ∅ x + walshChar {0} x + walshChar {1} x :=
    funext dOneAttainWitness_eq_sum
  simp_rw [hfun, fourierCoeff_add, fourierCoeff_walshChar]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [show (∅ : Finset (Fin 2)) ≠ {0} by decide,
    show (∅ : Finset (Fin 2)) ≠ {1} by decide, show ({0} : Finset (Fin 2)) ≠ {1} by decide,
    show (∅ : Finset (Fin 2)) ≠ Finset.univ by decide,
    show ({0} : Finset (Fin 2)) ≠ Finset.univ by decide,
    show ({1} : Finset (Fin 2)) ≠ Finset.univ by decide]

private def hadamardQuadWitness (x : Ω[Fin 2]) : ℝ :=
  1 + σ (x 0) + σ (x 1) - σ (x 0) * σ (x 1)

private lemma hadamardQuadWitness_eq_sum (x : Ω[Fin 2]) :
    hadamardQuadWitness x =
      walshChar ∅ x + walshChar {0} x + walshChar {1} x - walshChar Finset.univ x := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [hadamardQuadWitness, walshChar_empty, walshChar_singleton, walshChar_singleton,
    walshChar_def, huniv, Finset.prod_pair (by decide)]

private lemma fourierCoeff_hadamardQuadWitness (S : Finset (Fin 2)) :
    fourierCoeff hadamardQuadWitness S = if S = Finset.univ then -1 else 1 := by
  have hfun : hadamardQuadWitness =
      fun x ↦ walshChar ∅ x + walshChar {0} x + walshChar {1} x - walshChar Finset.univ x :=
    funext hadamardQuadWitness_eq_sum
  rw [hfun, fourierCoeff_sub, fourierCoeff_add, fourierCoeff_add, fourierCoeff_walshChar,
    fourierCoeff_walshChar, fourierCoeff_walshChar, fourierCoeff_walshChar]
  rcases finset_fin2_cases S with rfl | rfl | rfl | rfl <;>
    simp [show (∅ : Finset (Fin 2)) ≠ {0} by decide,
      show (∅ : Finset (Fin 2)) ≠ {1} by decide, show ({0} : Finset (Fin 2)) ≠ {1} by decide,
      show (∅ : Finset (Fin 2)) ≠ Finset.univ by decide,
      show ({0} : Finset (Fin 2)) ≠ Finset.univ by decide,
      show ({1} : Finset (Fin 2)) ≠ Finset.univ by decide,
      show (Finset.univ : Finset (Fin 2)) ≠ ∅ by decide,
      show (Finset.univ : Finset (Fin 2)) ≠ {0} by decide,
      show (Finset.univ : Finset (Fin 2)) ≠ {1} by decide]

private lemma abs_hadamardQuadWitness (x : Ω[Fin 2]) : |hadamardQuadWitness x| = 2 := by
  rw [hadamardQuadWitness]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> norm_num [boolSign_false, boolSign_true]

private lemma norm_hadamardQuadWitness : ‖hadamardQuadWitness‖ = 2 :=
  le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_two).mpr fun x ↦ by
      simpa only [Real.norm_eq_abs, abs_hadamardQuadWitness] using le_rfl)
    (by simpa only [Real.norm_eq_abs, abs_hadamardQuadWitness] using
      norm_le_pi_norm hadamardQuadWitness (fun _ ↦ false))

/-- **Active degree-1 attainment witness**: on `Fin 2 → Bool`,
$f(x) = 1 + \sigma(x_0) + \sigma(x_1)$ has degree at most $1$, sup-norm $3$, and attains exact
equality in the sharp degree-1 Bohnenblust–Hille inequality with $3 = B_1 \|f\|_\infty$. -/
theorem exists_d_one_bohnenblustHille_attainment :
    ∃ f : Ω[Fin 2] → ℝ, HasFourierDegreeLE 1 f ∧ ‖f‖ = 3 ∧
      (∑ S : Finset (Fin 2), |fourierCoeff f S| ^ TauCeti.bhExponent 1) ^
        (1 / TauCeti.bhExponent 1) = 3 ∧
      (∑ S : Finset (Fin 2), |fourierCoeff f S| ^ TauCeti.bhExponent 1) ^
        (1 / TauCeti.bhExponent 1) = discreteBohnenblustHilleConst 1 * ‖f‖ := by
  have hsum :
      (∑ S : Finset (Fin 2), |fourierCoeff dOneAttainWitness S| ^ TauCeti.bhExponent 1) ^
        (1 / TauCeti.bhExponent 1) = 3 := by
    simp only [TauCeti.bhExponent_one, Real.rpow_one, div_one]
    rw [sum_finset_fin2]
    rcases fourierCoeff_dOneAttainWitness_eval with ⟨h0, h1, h2, h3⟩
    rw [h0, h1, h2, h3]; norm_num
  refine ⟨dOneAttainWitness, ?_, norm_dOneAttainWitness, hsum, ?_⟩
  · rw [show dOneAttainWitness = fun x ↦ walshChar ∅ x + walshChar {0} x + walshChar {1} x from
      funext dOneAttainWitness_eq_sum]
    exact ((hasFourierDegreeLE_walshChar (d := 1) (S := ∅) (by simp)).add
      (hasFourierDegreeLE_walshChar (d := 1) (S := {0}) (by simp))).add
      (hasFourierDegreeLE_walshChar (d := 1) (S := {1}) (by simp))
  · rw [hsum, discreteBohnenblustHilleConst_one, norm_dOneAttainWitness, one_mul]

/-- **Nontrivial degree-2 Hadamard/Walsh witness** on `Fin 2 → Bool`: the quadratic Walsh
polynomial $f(x) = 1 + \sigma(x_0) + \sigma(x_1) - \sigma(x_0)\sigma(x_1)$ has degree at most $2$,
sup-norm $2$, and $\ell_{4/3}$ Fourier norm $2\sqrt{2}$. -/
theorem exists_d_two_bohnenblustHille_witness :
    ∃ f : Ω[Fin 2] → ℝ, HasFourierDegreeLE 2 f ∧ ‖f‖ = 2 ∧
      (∑ S : Finset (Fin 2), |fourierCoeff f S| ^ TauCeti.bhExponent 2) ^
        (1 / TauCeti.bhExponent 2) = 2 * Real.sqrt 2 := by
  refine ⟨hadamardQuadWitness, fun S hS ↦ ?_, norm_hadamardQuadWitness, ?_⟩
  · have hle : S.card ≤ 2 := by simpa using S.card_le_univ
    omega
  · have hterm (S : Finset (Fin 2)) :
        |fourierCoeff hadamardQuadWitness S| ^ TauCeti.bhExponent 2 = 1 := by
      rw [fourierCoeff_hadamardQuadWitness]; split_ifs <;> norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      nsmul_eq_mul, mul_one, TauCeti.bhExponent_two]
    rw [show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num,
      show ((2 ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul zero_le_two, show (2 : ℝ) * (3 / 4) = 1 + 1 / 2 by norm_num,
      Real.rpow_add two_pos, Real.rpow_one, Real.sqrt_eq_rpow]

/-- Lower bound $\sqrt{2} \le B_2$ (hence $1 < B_2$) on the sharp degree-2 discrete
Bohnenblust–Hille constant. -/
theorem sqrt_two_le_discreteBohnenblustHilleConst_two :
    Real.sqrt 2 ≤ discreteBohnenblustHilleConst 2 ∧ 1 < discreteBohnenblustHilleConst 2 := by
  obtain ⟨f, hf_deg, hf_norm, hf_sum⟩ := exists_d_two_bohnenblustHille_witness
  have hbh := hf_deg.sum_rpow_fourierCoeff_le_sharp (by decide) le_rfl
  rw [hf_sum, hf_norm] at hbh
  have hsqrt : Real.sqrt 2 ≤ discreteBohnenblustHilleConst 2 := by linarith
  exact ⟨hsqrt, ((Real.lt_sqrt zero_le_one).mpr (by norm_num)).trans_le hsqrt⟩

/-- **Sharpness of `HasFourierDegreeLE` in `discreteBohnenblustHilleConst` bound**: dropping the
degree assumption fails even at $d = 1$ on `Fin 2 → Bool` via `hadamardQuadWitness` ($4 > 2$). -/
theorem not_forall_sum_rpow_fourierCoeff_le_sharp_without_degree :
    ¬ ∀ (d n : ℕ), 1 ≤ d → d ≤ n → ∀ f : Ω[Fin n] → ℝ,
      (∑ S : Finset (Fin n), |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
          (1 / TauCeti.bhExponent d) ≤
        discreteBohnenblustHilleConst d * ‖f‖ := by
  intro h
  have h12 := h 1 2 le_rfl (by decide) hadamardQuadWitness
  have hsum :
      (∑ S : Finset (Fin 2), |fourierCoeff hadamardQuadWitness S| ^ TauCeti.bhExponent 1) ^
          (1 / TauCeti.bhExponent 1) = 4 := by
    simp only [TauCeti.bhExponent_one, Real.rpow_one, div_one]
    have hterm (S : Finset (Fin 2)) : |fourierCoeff hadamardQuadWitness S| = 1 := by
      rw [fourierCoeff_hadamardQuadWitness]; split_ifs <;> norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      nsmul_eq_mul, mul_one]; norm_num
  rw [hsum, discreteBohnenblustHilleConst_one, norm_hadamardQuadWitness] at h12
  norm_num at h12

private def hadamardQuadTensor (x : Ω[Fin 4]) : ℝ :=
  hadamardQuadWitness (fun i : Fin 2 ↦ x (Fin.castAdd 2 i)) *
    hadamardQuadWitness (fun i : Fin 2 ↦ x (Fin.natAdd 2 i))

private def splitFin4Equiv : Ω[Fin 4] ≃ Ω[Fin 2] × Ω[Fin 2] where
  toFun x := (fun i ↦ x (Fin.castAdd 2 i), fun i ↦ x (Fin.natAdd 2 i))
  invFun p j := if hj : j.val < 2 then p.1 ⟨j.val, hj⟩ else p.2 ⟨j.val - 2, by omega⟩
  left_inv x := funext fun j ↦ by
    dsimp; split_ifs with hj
    · exact congrArg x (Fin.ext rfl)
    · exact congrArg x (Fin.ext (by simp; omega))
  right_inv p := Prod.ext (funext fun i ↦ by dsimp; simp [i.isLt])
    (funext fun i ↦ by dsimp; split_ifs with hi <;> simp at hi <;> [omega; simp])

private lemma abs_fourierCoeff_hadamardQuadTensor (S : Finset (Fin 4)) :
    |fourierCoeff hadamardQuadTensor S| = 1 := by
  let embL : Fin 2 ↪ Fin 4 := Fin.castAddEmb 2
  let embR : Fin 2 ↪ Fin 4 := Fin.natAddEmb 2
  let A : Finset (Fin 2) := Finset.univ.filter (fun i : Fin 2 ↦ embL i ∈ S)
  let B : Finset (Fin 2) := Finset.univ.filter (fun i : Fin 2 ↦ embR i ∈ S)
  have hwalsh (x : Ω[Fin 4]) :
      walshChar S x = walshChar A (splitFin4Equiv x).1 * walshChar B (splitFin4Equiv x).2 := by
    have hS : S = A.map embL ∪ B.map embR := by
      ext k
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, A, B]
      refine ⟨fun hk ↦ ?_, ?_⟩
      · by_cases hk2 : k.val < 2
        · have hkeq : embL ⟨k.val, hk2⟩ = k := Fin.ext rfl
          exact Or.inl ⟨⟨k.val, hk2⟩, by rw [hkeq]; exact hk, hkeq⟩
        · have hkeq : embR ⟨k.val - 2, by omega⟩ = k := by
            refine Fin.ext ?_; change 2 + (k.val - 2) = k.val; omega
          exact Or.inr ⟨⟨k.val - 2, by omega⟩, by rw [hkeq]; exact hk, hkeq⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> assumption
    have hdisj : Disjoint (A.map embL) (B.map embR) := by
      rw [Finset.disjoint_left]; intro k hkA hkB
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hkA
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hkB
      have h1 : (embL i).val < 2 := i.isLt
      have h2 : 2 ≤ (embR j).val := by change 2 ≤ 2 + j.val; omega
      omega
    conv_lhs => rw [hS]
    rw [walshChar_def, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]; rfl
  have hcoeff_eq : fourierCoeff hadamardQuadTensor S =
      fourierCoeff hadamardQuadWitness A * fourierCoeff hadamardQuadWitness B := by
    rw [fourierCoeff_def, cubeInner_def, cubeExpect_def, fourierCoeff_def, cubeInner_def,
      cubeExpect_def, fourierCoeff_def, cubeInner_def, cubeExpect_def,
      sum_eq_of_fintype instFintypeBoolCube Pi.instFintype,
      sum_eq_of_fintype instFintypeBoolCube Pi.instFintype,
      sum_eq_of_fintype instFintypeBoolCube Pi.instFintype]
    simp_rw [hadamardQuadTensor, hwalsh]
    have hsum : (∑ x : Ω[Fin 4], (hadamardQuadWitness (splitFin4Equiv x).1 *
          hadamardQuadWitness (splitFin4Equiv x).2) *
          (walshChar A (splitFin4Equiv x).1 * walshChar B (splitFin4Equiv x).2)) =
        (∑ xL : Ω[Fin 2], hadamardQuadWitness xL * walshChar A xL) *
          (∑ xR : Ω[Fin 2], hadamardQuadWitness xR * walshChar B xR) := by
      rw [splitFin4Equiv.sum_comp (fun p ↦ (hadamardQuadWitness p.1 * hadamardQuadWitness p.2) *
        (walshChar A p.1 * walshChar B p.2)), Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xL _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun xR _ ↦ by ring
    change (∑ x : Ω[Fin 4], (hadamardQuadWitness (splitFin4Equiv x).1 *
          hadamardQuadWitness (splitFin4Equiv x).2) *
          (walshChar A (splitFin4Equiv x).1 * walshChar B (splitFin4Equiv x).2)) /
        (2 : ℝ) ^ Fintype.card (Fin 4) = _
    rw [hsum, Fintype.card_fin, Fintype.card_fin, div_mul_div_comm, ← pow_add]
  rw [hcoeff_eq, abs_mul, fourierCoeff_hadamardQuadWitness, fourierCoeff_hadamardQuadWitness]
  split_ifs <;> norm_num

/-- **Sharpness of `HasFourierDegreeLE` in `HasFourierDegreeLE.sum_rpow_fourierCoeff_le`**:
the degree hypothesis cannot be dropped (tested at $d = 1$ on `ULift (Fin 4) → Bool` via the
tensor square of `hadamardQuadWitness`, where $\sum_S |\widehat{g}(S)| = 16 > 8 =
\mathrm{bhPolyConst}(1)\,\|g\|_\infty$). -/
theorem not_forall_sum_rpow_fourierCoeff_le_without_degree :
    ¬ ∀ {ι : Type*} [Fintype ι] (d : ℕ), 1 ≤ d → ∀ f : Ω[ι] → ℝ,
      (∑ S : Finset ι, |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
          (1 / TauCeti.bhExponent d) ≤
        bhPolyConst d * ‖f‖ := by
  intro h
  have hnorm_fin4 : ‖hadamardQuadTensor‖ = 4 := by
    have habs (x : Ω[Fin 4]) : |hadamardQuadTensor x| = 4 := by
      rw [hadamardQuadTensor, abs_mul, abs_hadamardQuadWitness, abs_hadamardQuadWitness]; norm_num
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun x ↦ by
      simpa only [Real.norm_eq_abs, habs] using le_rfl)
      (by simpa only [Real.norm_eq_abs, habs] using
        norm_le_pi_norm hadamardQuadTensor (fun _ ↦ false))
  let e : Fin 4 ≃ ULift (Fin 4) := Equiv.ulift.symm
  let g' : Ω[ULift (Fin 4)] → ℝ := fun y ↦ hadamardQuadTensor (y ∘ e)
  have h1 := h (ι := ULift (Fin 4)) 1 le_rfl g'
  have hsum_g' :
      (∑ S : Finset (ULift (Fin 4)), |fourierCoeff g' S| ^ TauCeti.bhExponent 1) ^
          (1 / TauCeti.bhExponent 1) = 16 := by
    simp only [TauCeti.bhExponent_one, Real.rpow_one, div_one]
    have hcoeff_g' (S : Finset (ULift (Fin 4))) : |fourierCoeff g' S| = 1 := by
      have hcomp := fourierCoeff_comp_equiv e.symm hadamardQuadTensor S
      change |fourierCoeff g' S| = 1
      rw [show g' = fun y : Ω[ULift (Fin 4)] ↦ hadamardQuadTensor (y ∘ e.symm.symm) from rfl, hcomp]
      exact abs_fourierCoeff_hadamardQuadTensor _
    simp_rw [hcoeff_g', Finset.sum_const, Finset.card_univ, Fintype.card_finset,
      Fintype.card_ulift, Fintype.card_fin, nsmul_eq_mul, mul_one]; norm_num
  have hnorm_g' : ‖g'‖ = 4 := by
    have hcomp := norm_comp_equiv e.symm hadamardQuadTensor
    change ‖g'‖ = 4
    rw [norm_eq_of_fintype Pi.instFintype instFintypeBoolCube g',
      show g' = fun y : Ω[ULift (Fin 4)] ↦ hadamardQuadTensor (y ∘ e.symm.symm) from rfl, hcomp,
      norm_eq_of_fintype instFintypeBoolCube Pi.instFintype hadamardQuadTensor, hnorm_fin4]
  rw [hsum_g', bhPolyConst_one, norm_eq_of_fintype instFintypeBoolCube Pi.instFintype g',
    hnorm_g'] at h1
  norm_num at h1

private lemma oddDoubleFactorial_le_two_mul_pow (m : ℕ) :
    TauCeti.oddDoubleFactorial m ≤ (2 * (m : ℝ)) ^ m := by
  rw [TauCeti.oddDoubleFactorial_def]
  calc ∏ j ∈ Finset.range m, (2 * (j : ℝ) + 1)
      ≤ ∏ _j ∈ Finset.range m, (2 * (m : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ by
          have hjmR : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
          linarith
    _ = (2 * (m : ℝ)) ^ m := by rw [Finset.prod_const, Finset.card_range]

private lemma exists_le_expect {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    ∃ a : α, g a ≤ 𝔼 x : α, g x := by
  by_contra! hall
  have hlt : 𝔼 _x : α, (𝔼 y : α, g y) < 𝔼 x : α, g x :=
    Finset.expect_lt_expect (fun x _ ↦ (hall x).le)
      ⟨Classical.arbitrary α, Finset.mem_univ _, hall (Classical.arbitrary α)⟩
  rw [Finset.expect_const Finset.univ_nonempty] at hlt; exact lt_irrefl _ hlt

/-- **Optimality of the Bohnenblust–Hille exponent** $2d / (d + 1)$ (`eq:bh` sharpness):
for every degree $d \ge 1$, every smaller exponent $0 < q < 2d / (d + 1)$, and every constant
$C \in \mathbb{R}$, there exist $n \ge d$ and a degree-$d$ Walsh polynomial $f : (\mathrm{Fin}\,n
\to \mathrm{Bool}) \to \mathbb{R}$ such that
$C\,\|f\|_\infty < \bigl(\sum_{S \subseteq [n]} |\widehat{f}(S)|^q\bigr)^{1/q}$. -/
theorem not_exists_const_forall_sum_rpow_fourierCoeff_le_of_lt_bhExponent {d : ℕ} (hd : 1 ≤ d)
    {q : ℝ} (hq0 : 0 < q) (hq : q < TauCeti.bhExponent d) (C : ℝ) :
    ∃ n : ℕ, d ≤ n ∧ ∃ f : Ω[Fin n] → ℝ, HasFourierDegreeLE d f ∧
      C * ‖f‖ < (∑ S : Finset (Fin n), |fourierCoeff f S| ^ q) ^ (1 / q) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hq_ineq : ((d : ℝ) + 1) / 2 < (d : ℝ) / q := by
    rw [TauCeti.bhExponent_def, lt_div_iff₀ (by positivity)] at hq
    rw [div_lt_div_iff₀ zero_lt_two hq0]; linarith
  set δ : ℝ := (d : ℝ) / q - ((d : ℝ) + 1) / 2
  have hδ : 0 < δ := sub_pos.mpr hq_ineq
  set B : ℝ := 2 * Real.sqrt d * max C 1
  have hB : 0 < B := by have := Real.sqrt_pos.mpr hd_pos; have := le_max_right C 1; positivity
  let k : ℕ := Nat.ceil (1 / δ) + 1
  have hkδ : 1 ≤ (k : ℝ) * δ := by
    have hk_ge : (Nat.ceil (1 / δ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
    have h1 := mul_le_mul_of_nonneg_right ((Nat.le_ceil (1 / δ)).trans hk_ge) hδ.le
    rwa [one_div_mul_cancel hδ.ne'] at h1
  let A : ℕ := Nat.ceil B + 2
  have hAB : B < (A : ℝ) := (Nat.le_ceil B).trans_lt (by exact_mod_cast (by omega : Nat.ceil B < A))
  let M : ℕ := A ^ k
  have hM1 : 1 ≤ M := Nat.one_le_pow k A (by omega)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hM_delta : B < (M : ℝ) ^ δ := by
    have hAr : (1 : ℝ) ≤ A := by exact_mod_cast (by omega : 1 ≤ A)
    rw [show (M : ℝ) ^ δ = (A : ℝ) ^ ((k : ℝ) * δ) by
      simp only [M, Nat.cast_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ A)]]
    exact hAB.trans_le (by simpa using Real.rpow_le_rpow_of_exponent_le hAr hkδ)
  let I : Type := Fin d → Fin M
  let fε (ε : I → ℤˣ) (x : Ω[Fin d × Fin M]) : ℝ :=
    ∑ i : I, ((ε i : ℤ) : ℝ) * ∏ r : Fin d, σ (x (r, i r))
  let S_i (i : I) : Finset (Fin d × Fin M) := Finset.univ.image (fun r : Fin d ↦ (r, i r))
  have hS_inj_r (i : I) : Function.Injective (fun r : Fin d ↦ (r, i r)) :=
    fun _ _ hab ↦ (Prod.ext_iff.mp hab).1
  have hS_inj : Function.Injective S_i := fun i₁ i₂ heq ↦ funext fun r ↦ by
    have hmem : (r, i₁ r) ∈ S_i i₂ := by
      rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
    obtain ⟨r', _, hr'⟩ := Finset.mem_image.mp hmem
    rcases Prod.ext_iff.mp hr' with ⟨hrr', hii⟩; dsimp at hrr' hii
    rw [hrr'] at hii; exact hii.symm
  have hfε_walsh (ε : I → ℤˣ) : fε ε = fun x ↦ ∑ i : I, ((ε i : ℤ) : ℝ) * walshChar (S_i i) x :=
    funext fun x ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [walshChar_def, Finset.prod_image (fun _ _ _ _ hab ↦ hS_inj_r i hab)]
  have hfε_deg (ε : I → ℤˣ) : HasFourierDegreeLE d (fε ε) := fun T hT ↦ by
    rw [hfε_walsh ε, fourierCoeff_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hcard : (S_i i).card = d := by
        dsimp [S_i]; rw [Finset.card_image_of_injective _ (hS_inj_r i), Finset.card_fin]
      rw [fourierCoeff_smul, hasFourierDegreeLE_walshChar (le_of_eq hcard) T hT, mul_zero]
  have hfε_rpow_ge (ε : I → ℤˣ) :
      (M : ℝ) ^ ((d : ℝ) / q) ≤
        (∑ T : Finset (Fin d × Fin M), |fourierCoeff (fε ε) T| ^ q) ^ (1 / q) := by
    have him_sum :
        (∑ T ∈ Finset.univ.image S_i, |fourierCoeff (fε ε) T| ^ q) = (M : ℝ) ^ d := by
      rw [Finset.sum_image (fun _ _ _ _ hab ↦ hS_inj hab)]
      have h1 (i : I) : |fourierCoeff (fε ε) (S_i i)| ^ q = 1 := by
        have hcf : fourierCoeff (fε ε) (S_i i) = ((ε i : ℤ) : ℝ) := by
          rw [hfε_walsh ε, fourierCoeff_sum]; simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by
            simp [show S_i j ≠ S_i i from fun heq ↦ hji (hS_inj heq)])
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
        rw [hcf]; rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
      simp [h1, I]
    have hpow := Real.rpow_le_rpow (by positivity)
      (him_sum ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q))
      (one_div_nonneg.mpr hq0.le)
    rwa [← Real.rpow_natCast (M : ℝ) d, ← Real.rpow_mul hM_pos.le, mul_one_div] at hpow
  let m : ℕ := d * M
  have hmoment (x : Ω[Fin d × Fin M]) :
      (𝔼 ε : I → ℤˣ, |fε ε x| ^ (2 * m)) ≤ (2 * (m : ℝ)) ^ m * ((M : ℝ) ^ d) ^ m := by
    let a_x : I → ℝ := fun i ↦ ∏ r : Fin d, σ (x (r, i r))
    have hf_eq (ε : I → ℤˣ) : fε ε x = ∑ i : I, ε i • a_x i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [a_x, Units.smul_def, zsmul_eq_mul]
    simp_rw [hf_eq]
    have hk_bound := TauCeti.expect_abs_sum_units_smul_pow_two_mul_le m a_x
    have h2norm : ‖WithLp.toLp 2 a_x‖ ^ (2 * m) = ((M : ℝ) ^ d) ^ m := by
      have hsq : ‖WithLp.toLp 2 a_x‖ ^ 2 = (M : ℝ) ^ d := by
        have hL2 := PiLp.norm_sq_eq_of_L2 (fun _ : I ↦ ℝ) (WithLp.toLp 2 a_x)
        have ha_sq (i : I) : ‖a_x i‖ ^ 2 = 1 := by
          rw [Real.norm_eq_abs, sq_abs, sq]; dsimp [a_x]
          rw [← Finset.prod_mul_distrib]; simp [boolSign_mul_self]
        simp_rw [ha_sq] at hL2; simpa [I] using hL2
      rw [pow_mul, hsq]
    rw [h2norm] at hk_bound
    exact hk_bound.trans (mul_le_mul_of_nonneg_right (oddDoubleFactorial_le_two_mul_pow m)
      (by positivity))
  have hexp_sum :
      (𝔼 ε : I → ℤˣ, ∑ x : Ω[Fin d × Fin M], |fε ε x| ^ (2 * m)) ≤
        (4 * (d : ℝ) * (M : ℝ) ^ (d + 1)) ^ m := by
    rw [Finset.expect_sum_comm]
    calc ∑ x : Ω[Fin d × Fin M], 𝔼 ε : I → ℤˣ, |fε ε x| ^ (2 * m)
        ≤ ∑ _x : Ω[Fin d × Fin M], (2 * (m : ℝ)) ^ m * ((M : ℝ) ^ d) ^ m :=
          Finset.sum_le_sum fun x _ ↦ hmoment x
      _ = (2 : ℝ) ^ m * ((2 * (m : ℝ)) ^ m * ((M : ℝ) ^ d) ^ m) := by simp [m]
      _ = (4 * (d : ℝ) * (M : ℝ) ^ (d + 1)) ^ m := by
          rw [← mul_pow, ← mul_pow]; congr 1
          have hmR : (m : ℝ) = (d : ℝ) * (M : ℝ) := by push_cast [m]; rfl
          rw [hmR, pow_succ]; ring
  obtain ⟨ε₀, hε₀⟩ := exists_le_expect (fun ε : I → ℤˣ ↦
    ∑ x : Ω[Fin d × Fin M], |fε ε x| ^ (2 * m))
  have hnorm_ε₀ : ‖fε ε₀‖ ≤ 2 * Real.sqrt d * (M : ℝ) ^ (((d : ℝ) + 1) / 2) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs]
    have hx_pow : (|fε ε₀ x| ^ 2) ^ m ≤ (4 * (d : ℝ) * (M : ℝ) ^ (d + 1)) ^ m := by
      rw [← pow_mul]
      exact (Finset.single_le_sum (fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
        (Finset.mem_univ x)).trans (hε₀.trans hexp_sum)
    have hsqrt := Real.sqrt_le_sqrt
      ((pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) (Nat.mul_pos hd hM1).ne').mp hx_pow)
    rw [Real.sqrt_sq (abs_nonneg _)] at hsqrt
    refine hsqrt.trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 from by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      Real.sqrt_eq_rpow ((M : ℝ) ^ (d + 1)), ← Real.rpow_natCast (M : ℝ) (d + 1),
      ← Real.rpow_mul hM_pos.le,
      show (((d + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) = ((d : ℝ) + 1) / 2 by push_cast; ring]
  let e : Fin (d * M) ≃ Fin d × Fin M := finProdFinEquiv.symm
  let g : Ω[Fin (d * M)] → ℝ := fun y ↦ fε ε₀ (y ∘ e.symm)
  refine ⟨d * M, Nat.le_mul_of_pos_right d hM1, g, hasFourierDegreeLE_comp_equiv e (hfε_deg ε₀),
    ?_⟩
  have hnorm_g : ‖g‖ ≤ 2 * Real.sqrt d * (M : ℝ) ^ (((d : ℝ) + 1) / 2) := by
    dsimp [g]
    rw [norm_eq_of_fintype Pi.instFintype instFintypeBoolCube, norm_comp_equiv e (fε ε₀),
      norm_eq_of_fintype instFintypeBoolCube Pi.instFintype]
    exact hnorm_ε₀
  have hstrict : C * ‖g‖ < (M : ℝ) ^ ((d : ℝ) / q) := by
    calc C * ‖g‖
        ≤ max C 1 * ‖g‖ := mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg g)
      _ ≤ max C 1 * (2 * Real.sqrt d * (M : ℝ) ^ (((d : ℝ) + 1) / 2)) :=
          mul_le_mul_of_nonneg_left hnorm_g (le_trans zero_le_one (le_max_right C 1))
      _ = B * (M : ℝ) ^ (((d : ℝ) + 1) / 2) := by dsimp [B]; ring
      _ < (M : ℝ) ^ δ * (M : ℝ) ^ (((d : ℝ) + 1) / 2) :=
          mul_lt_mul_of_pos_right hM_delta (Real.rpow_pos_of_pos hM_pos _)
      _ = (M : ℝ) ^ ((d : ℝ) / q) := by
          rw [← Real.rpow_add hM_pos]; congr 1; dsimp [δ]; ring
  refine hstrict.trans_le ?_
  rw [sum_rpow_fourierCoeff_comp_equiv e (fε ε₀) q]
  exact hfε_rpow_ge ε₀

end Witnesses

end BooleanFunction

end
