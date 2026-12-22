module

public import PaperLib.Analysis.BooleanFunction.Influence
public import PaperLib.Analysis.BooleanFunction.Junta

import Mathlib.Combinatorics.SetFamily.HarrisKleitman

/-!
# Directed Hypercube Isoperimetry, Distance to Monotonicity, and Sensitivity Sharpness

Coordinate-bijection and disjoint-sum order isomorphisms of the Boolean hypercube,
$\{0, 1\}$-valued Boolean acceptance probability, variance, influences, and Hamming distance,
the $\{0, 1\}$-valued Kahn–Kalai–Linial maximal-influence theorem, distance to monotonicity,
pointwise negative and positive sensitivity, negative coordinate and total influences, the
Goldreich–Goldwasser–Lehman–Ron–Samorodnitsky directed Poincaré inequality, the Khot–Minzer–Safra
bipartite monotone–antimonotone distance formula (via the Harris–Kleitman correlation inequality),
and low-dimensional base cases and hypothesis-sharpness witnesses for the Eldan–Gross and directed
Talagrand inequalities.

## Main declarations

- `BooleanFunction.cubeCongr`, `BooleanFunction.cubeExpect_comp_cubeCongr`,
  `BooleanFunction.sumCubeOrderIso`, `BooleanFunction.cubeExpect_sum_elim`: coordinate-bijection
  and disjoint-sum order isomorphisms of the Boolean hypercube and Fubini expectation splitting.
- `BooleanFunction.boolProb`, `BooleanFunction.boolVar`, `BooleanFunction.boolCoordInf`,
  `BooleanFunction.boolTotalInf`, `BooleanFunction.boolDist`,
  `BooleanFunction.four_mul_boolVar_le_boolTotalInf`,
  `BooleanFunction.boolVar_pos_iff_sum_boolCoordInf_sq_pos`,
  `BooleanFunction.exists_boolCoordInf_ge_kkl`,
  `BooleanFunction.exists_boolCoordInf_ge_kkl_fin`: $\{0, 1\}$-Boolean functionals,
  spectral/combinatorial undirected bridges, and the $\{0, 1\}$-valued Kahn–Kalai–Linial
  maximal-influence theorem.
- `BooleanFunction.monotoneBoolFuns`, `BooleanFunction.monoDist`,
  `BooleanFunction.negSensitiveCoords`, `BooleanFunction.negSensitivity`,
  `BooleanFunction.posSensitiveCoords`, `BooleanFunction.posSensitivity`,
  `BooleanFunction.negCoordInf`, `BooleanFunction.negTotalInf`, `BooleanFunction.maxNegCoordInf`:
  finite cone of monotone Boolean functions, distance to monotonicity $\varepsilon(f)$, directed
  sensitivities, and negative influences.
- `BooleanFunction.monoDist_le_negTotalInf`,
  `BooleanFunction.monoDist_le_two_mul_cubeExpect_negSensitivity`,
  `BooleanFunction.monotone_iff_forall_negCoordInf_eq_zero`,
  `BooleanFunction.monoDist_pos_iff_sum_negCoordInf_sq_pos`,
  `BooleanFunction.sq_cubeExpect_sqrt_negSensitivity_le_half_negTotalInf`,
  `BooleanFunction.monoDist_le_two_mul_sqrt_card_mul_cubeExpect_sqrt_negSensitivity`: the
  Goldreich–Goldwasser–Lehman–Ron–Samorodnitsky directed Poincaré inequality and Cauchy–Schwarz
  dimension consequences.
- `BooleanFunction.monoDist_bipartite_eq`,
  `BooleanFunction.cubeExpect_boolVar_le_monoDist_bipartite`,
  `BooleanFunction.monoDist_bipartite_le_two_mul_cubeExpect_boolVar`,
  `Antitone.monoDist_eq_min_boolProb`, `Antitone.boolVar_le_monoDist`,
  `Antitone.monoDist_le_two_mul_boolVar`: the Khot–Minzer–Safra bipartite monotone–antimonotone
  distance formula and single-cube antitone specialization.
- `BooleanFunction.eldan_gross_of_card_le_one`, `BooleanFunction.eldan_gross_const_le`,
  `BooleanFunction.not_forall_eldan_gross_of_gt`, `BooleanFunction.spikeWitness`,
  `BooleanFunction.one_half_le_cubeVar_spikeWitness`,
  `BooleanFunction.cubeExpect_sqrt_pointwiseSensitivity_spikeWitness`,
  `BooleanFunction.tendsto_cubeExpect_sqrt_pointwiseSensitivity_spikeWitness`,
  `BooleanFunction.exists_real_cubeExpect_sqrt_pointwiseSensitivity_lt_mul_cubeVar`,
  `BooleanFunction.monoDist_le_cubeExpect_sqrt_negSensitivity_of_card_le_one`,
  `BooleanFunction.directed_talagrand_const_le_one`,
  `BooleanFunction.not_forall_directed_talagrand_of_one_lt`,
  `BooleanFunction.boolVar_dictator_and_negSensitivity_eq_zero`,
  `BooleanFunction.monoDist_antiDictator_and_posSensitivity_eq_zero`: standard Lean axioms
  low-dimensional
  base cases, optimal constant bounds, and range/variance/orientation sharpness witnesses.

## References

* Quentin Dubroff, Shivam Nadimpalli, Bhargav Narayanan, *A Counterexample to a Directed KKL
  Inequality*, arXiv:2210.02035 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanFunction

open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true boolSign_not
  boolSign_eq_one_or_neg_one)
local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Coordinate-Bijection and Disjoint-Sum Cube Order Isomorphisms -/

section CubeOrderIso
/-- Order isomorphism $\Omega_{\iota_1} \simeq_{\mathrm{ord}} \Omega_{\iota_2}$ induced by a
coordinate bijection $e : \iota_1 \simeq \iota_2$, sending $x \mapsto x \circ e^{-1}$ with inverse
$y \mapsto y \circ e$. -/
def cubeCongr {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) : Ω[ι₁] ≃o Ω[ι₂] where
  toFun x := x ∘ e.symm
  invFun y := y ∘ e
  left_inv x := funext fun i ↦ by simp
  right_inv y := funext fun j ↦ by simp
  map_rel_iff' := by
    intro x y; exact ⟨fun h i ↦ by simpa using h (e i), fun h j ↦ h (e.symm j)⟩
lemma cubeCongr_def {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (x : Ω[ι₁]) : cubeCongr e x = x ∘ e.symm := rfl
@[simp, grind =] lemma cubeCongr_apply {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (x : Ω[ι₁]) (j : ι₂) :
    cubeCongr e x j = x (e.symm j) := rfl
@[simp, grind =] lemma cubeCongr_symm_apply {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (y : Ω[ι₂]) (i : ι₁) :
    (cubeCongr e).symm y i = y (e i) := rfl
lemma cubeCongr_symm {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) : (cubeCongr e).symm = cubeCongr e.symm := rfl
@[simp] lemma cubeCongr_refl (ι : Type*) : cubeCongr (Equiv.refl ι) = OrderIso.refl Ω[ι] := by
  ext; rfl
lemma cubeCongr_trans {ι₁ ι₂ ι₃ : Type*} (e₁ : ι₁ ≃ ι₂) (e₂ : ι₂ ≃ ι₃) :
    cubeCongr (e₁.trans e₂) = (cubeCongr e₁).trans (cubeCongr e₂) := by ext; rfl
/-- Order isomorphism $\Omega_{\iota_1 \oplus \iota_2} \simeq_{\mathrm{ord}}
\Omega_{\iota_1} \times \Omega_{\iota_2}$ splitting a configuration on $\iota_1 \oplus \iota_2$
into its left and right restrictions, with inverse `Sum.elim`. -/
def sumCubeOrderIso (ι₁ ι₂ : Type*) : Ω[ι₁ ⊕ ι₂] ≃o (Ω[ι₁] × Ω[ι₂]) where
  toFun z := (fun i ↦ z (Sum.inl i), fun j ↦ z (Sum.inr j))
  invFun p := Sum.elim p.1 p.2
  left_inv z := by ext (i | j) <;> rfl
  right_inv p := by cases p; rfl
  map_rel_iff' := by intro z₁ z₂; simp [Prod.le_def, Pi.le_def, Sum.forall]
lemma sumCubeOrderIso_def (ι₁ ι₂ : Type*) (z : Ω[ι₁ ⊕ ι₂]) :
    sumCubeOrderIso ι₁ ι₂ z = (fun i ↦ z (Sum.inl i), fun j ↦ z (Sum.inr j)) := rfl
@[simp, grind =] lemma sumCubeOrderIso_apply (ι₁ ι₂ : Type*) (z : Ω[ι₁ ⊕ ι₂]) :
    sumCubeOrderIso ι₁ ι₂ z = (fun i ↦ z (Sum.inl i), fun j ↦ z (Sum.inr j)) := rfl
@[simp, grind =] lemma sumCubeOrderIso_symm_apply (ι₁ ι₂ : Type*) (p : Ω[ι₁] × Ω[ι₂]) :
    (sumCubeOrderIso ι₁ ι₂).symm p = Sum.elim p.1 p.2 := rfl
end CubeOrderIso

section CoordHelpers
variable {ι : Type*} [DecidableEq ι]
private lemma flipCoord_congr_dec (i : ι) (x : Ω[ι]) :
    (@flipCoord ι (Classical.decEq ι) i x) = flipCoord i x := by convert rfl
private lemma update_congr_dec_bool (x : Ω[ι]) (i : ι) (b : Bool) :
    (@Function.update ι (fun _ ↦ Bool) (Classical.decEq ι) x i b) = Function.update x i b := by
  convert rfl
private lemma le_flipCoord_iff (i : ι) (x : Ω[ι]) : x ≤ flipCoord i x ↔ x i = false := by
  refine ⟨fun h ↦ ?_, fun h j ↦ ?_⟩
  · have hi := h i; rw [flipCoord_same] at hi
    cases hxi : x i
    · rfl
    · rw [hxi] at hi; exact False.elim ((by decide : ¬ (true ≤ false)) hi)
  · by_cases hj : j = i <;> [subst hj; skip]
    · rw [h]; exact Bool.false_le _
    · rw [flipCoord_of_ne x hj]
private lemma flipCoord_update_false (i : ι) (x : Ω[ι]) :
    flipCoord i (Function.update x i false) = Function.update x i true := by
  ext j; rw [flipCoord_apply]; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
private lemma flipCoord_update_comm {i j : ι} (hij : j ≠ i) (x : Ω[ι]) (b : Bool) :
    flipCoord j (Function.update x i b) = Function.update (flipCoord j x) i b := by
  ext k
  by_cases hkj : k = j
  · subst hkj; rw [flipCoord_same, Function.update_of_ne hij, Function.update_of_ne hij,
      flipCoord_same]
  · rw [flipCoord_of_ne _ hkj]
    by_cases hki : k = i <;> [subst hki; skip] <;> simp [*, flipCoord_of_ne x hkj]
end CoordHelpers

noncomputable section

section CubeExpectCongrAndSum
private lemma univ_boolCube_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (@Finset.univ Ω[ι] instFintypeBoolCube) = (@Finset.univ Ω[ι] Pi.instFintype) := by
  ext x; simp [@Finset.mem_univ _ Pi.instFintype]
/-- Uniform expectation on the Boolean hypercube is invariant under reindexing coordinates along
any equivalence $e : \iota_1 \simeq \iota_2$. -/
theorem cubeExpect_comp_cubeCongr {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → ℝ) : cubeExpect (fun x ↦ f (cubeCongr e x)) = cubeExpect f := by
  rw [cubeExpect_def, cubeExpect_def, Fintype.card_congr e, ← (cubeCongr e).toEquiv.sum_comp f]; rfl
/-- Fubini product expectation identity on $\Omega_{\iota_1 \oplus \iota_2}$: uniform expectation
over $\iota_1 \oplus \iota_2$ equals iterated uniform expectation over $\Omega_{\iota_1}$ and
$\Omega_{\iota_2}$ via `Sum.elim`. -/
theorem cubeExpect_sum_elim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (F : Ω[ι₁ ⊕ ι₂] → ℝ) :
    cubeExpect F =
      cubeExpect (fun x : Ω[ι₁] ↦ cubeExpect (fun y : Ω[ι₂] ↦ F (Sum.elim x y))) := by
  rw [cubeExpect_def, Fintype.card_sum, pow_add, mul_comm ((2 : ℝ) ^ Fintype.card ι₁),
    ← (sumCubeOrderIso ι₁ ι₂).symm.toEquiv.sum_comp F]
  change (∑ p : Ω[ι₁] × Ω[ι₂], F (Sum.elim p.1 p.2)) /
    (2 ^ Fintype.card ι₂ * 2 ^ Fintype.card ι₁) = _
  rw [Fintype.sum_prod_type, ← div_div]
  simp_rw [cubeExpect_def, div_eq_mul_inv, Finset.sum_mul]
private lemma cubeCongr_flipCoord {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (i : ι₁) (x : Ω[ι₁]) :
    cubeCongr e (flipCoord i x) = flipCoord (e i) (cubeCongr e x) := by
  ext j
  rw [cubeCongr_apply, flipCoord_apply, flipCoord_apply, cubeCongr_apply, cubeCongr_apply,
    e.symm_apply_apply]
  by_cases hj : j = e i
  · subst hj; simp
  · simp [hj, show e.symm j ≠ i from fun h ↦ hj (by rw [← h, e.apply_symm_apply])]
/-- Pointwise undirected sensitivity commutes with coordinate reindexing along
`BooleanFunction.cubeCongr`. -/
theorem pointwiseSensitivity_comp_cubeCongr {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {α : Type*} [DecidableEq α] (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → α) (x : Ω[ι₁]) :
    pointwiseSensitivity (fun z ↦ f (cubeCongr e z)) x =
      pointwiseSensitivity f (cubeCongr e x) := by
  rw [pointwiseSensitivity_def, pointwiseSensitivity_def]
  have hmap : (sensitiveCoords (fun z ↦ f (cubeCongr e z)) x).map e.toEmbedding =
      sensitiveCoords f (cubeCongr e x) := by
    ext j; simp only [Finset.mem_map_equiv, mem_sensitiveCoords_iff]
    rw [cubeCongr_flipCoord, e.apply_symm_apply]
  rw [← hmap, Finset.card_map]
end CubeExpectCongrAndSum

/-! ### $\{0, 1\}$-Boolean Functionals and Undirected Bridges -/

section BoolFunctionals
variable {ι : Type*} [Fintype ι]
/-- Acceptance probability $p(f) := \mathbb{E}_{x \in \Omega_\iota}[(f(x)).\mathrm{toReal}]$ of a
$\{0, 1\}$-Boolean function $f : \Omega_\iota \to \mathrm{Bool}$. -/
def boolProb (f : Ω[ι] → Bool) : ℝ := cubeExpect (fun x ↦ (f x).toReal)
lemma boolProb_def (f : Ω[ι] → Bool) : boolProb f = cubeExpect (fun x ↦ (f x).toReal) := rfl
lemma boolProb_eq_card_filter_div (f : Ω[ι] → Bool) :
    boolProb f = ((Finset.univ.filter (fun x : Ω[ι] ↦ f x = true)).card : ℝ) /
      (2 : ℝ) ^ Fintype.card ι := by
  rw [boolProb_def, cubeExpect_def]; simp_rw [Bool.toReal_def]; rw [Finset.sum_boole]
@[simp, grind =] lemma boolProb_const_false : boolProb (fun _ : Ω[ι] ↦ false) = 0 := by
  simp [boolProb_def]
@[simp, grind =] lemma boolProb_const_true : boolProb (fun _ : Ω[ι] ↦ true) = 1 := by
  simp [boolProb_def]
lemma boolProb_nonneg (f : Ω[ι] → Bool) : 0 ≤ boolProb f :=
  cubeExpect_nonneg fun x ↦ Bool.toReal_nonneg (f x)
lemma boolProb_le_one (f : Ω[ι] → Bool) : boolProb f ≤ 1 :=
  (cubeExpect_mono fun x ↦ Bool.toReal_le_one (f x)).trans_eq (cubeExpect_const 1)
lemma boolProb_not (f : Ω[ι] → Bool) : boolProb (fun x ↦ !f x) = 1 - boolProb f := by
  simp_rw [boolProb_def, Bool.toReal_not, cubeExpect_sub, cubeExpect_const]
/-- Expectation of the $\pm 1$ sign encoding $\sigma \circ f$:
$\mathbb{E}_x[\sigma(f(x))] = 1 - 2\,p(f)$. -/
theorem cubeExpect_boolSign_comp (f : Ω[ι] → Bool) :
    cubeExpect (fun x ↦ σ (f x)) = 1 - 2 * boolProb f := by
  simp_rw [boolSign_eq_one_sub_two_mul_toReal, cubeExpect_sub, cubeExpect_const, cubeExpect_smul,
    ← boolProb_def]
private lemma boolProb_eq_zero_iff {f : Ω[ι] → Bool} :
    boolProb f = 0 ↔ ∀ x : Ω[ι], f x = false := by
  rw [boolProb_def, cubeExpect_eq_zero_iff_of_nonneg (fun x ↦ Bool.toReal_nonneg (f x))]
  exact forall_congr' fun x ↦ by cases f x <;> simp
private lemma boolProb_eq_one_iff {f : Ω[ι] → Bool} :
    boolProb f = 1 ↔ ∀ x : Ω[ι], f x = true := by
  have hnot := @boolProb_eq_zero_iff ι _ (fun x ↦ !f x)
  rw [boolProb_not, sub_eq_zero] at hnot
  refine ⟨fun h x ↦ ?_, fun h ↦ (hnot.mpr fun x ↦ by simp [h x]).symm⟩
  have hx := hnot.mp h.symm x; cases hfx : f x <;> simp_all
/-- $\{0, 1\}$-Boolean variance $\mathrm{Var}_{0, 1}(f) :=
\mathrm{Var}((f(\cdot)).\mathrm{toReal})$ of $f : \Omega_\iota \to \mathrm{Bool}$. -/
def boolVar (f : Ω[ι] → Bool) : ℝ := cubeVar (fun x ↦ (f x).toReal)
lemma boolVar_def (f : Ω[ι] → Bool) : boolVar f = cubeVar (fun x ↦ (f x).toReal) := rfl
/-- Bernoulli variance identity $\mathrm{Var}_{0, 1}(f) = p(f)\,(1 - p(f))$. -/
theorem boolVar_eq_boolProb_mul_one_sub (f : Ω[ι] → Bool) :
    boolVar f = boolProb f * (1 - boolProb f) := by
  rw [boolVar_def, cubeVar_eq_sub]
  simp_rw [Bool.toReal_pow_eq_toReal _ two_ne_zero, ← boolProb_def]; ring
/-- Sign-encoding variance bridge $\mathrm{Var}(\sigma \circ f) = 4\,\mathrm{Var}_{0, 1}(f)$. -/
theorem cubeVar_boolSign_comp (f : Ω[ι] → Bool) :
    cubeVar (fun x ↦ σ (f x)) = 4 * boolVar f := by
  have hfun : (fun x : Ω[ι] ↦ σ (f x)) = fun x ↦ (-2 : ℝ) * (f x).toReal + 1 :=
    funext fun x ↦ by rw [boolSign_eq_one_sub_two_mul_toReal]; ring
  rw [hfun, cubeVar_add_const, cubeVar_smul, ← boolVar_def]; ring
lemma boolVar_nonneg (f : Ω[ι] → Bool) : 0 ≤ boolVar f := cubeVar_nonneg _
/-- Every $\{0, 1\}$-Boolean function has $\{0, 1\}$-variance at most $1 / 4$. -/
theorem boolVar_le_one_fourth (f : Ω[ι] → Bool) : boolVar f ≤ 1 / 4 := by
  rw [boolVar_eq_boolProb_mul_one_sub]; nlinarith [sq_nonneg (boolProb f - 1 / 2)]
@[simp] lemma boolVar_const (b : Bool) : boolVar (fun _ : Ω[ι] ↦ b) = 0 := cubeVar_const b.toReal
@[simp] lemma boolVar_not (f : Ω[ι] → Bool) : boolVar (fun x ↦ !f x) = boolVar f := by
  rw [boolVar_eq_boolProb_mul_one_sub, boolProb_not, boolVar_eq_boolProb_mul_one_sub]; ring
/-- A $\{0, 1\}$-Boolean function has strictly positive variance iff it is non-constant. -/
theorem boolVar_pos_iff_exists_ne {f : Ω[ι] → Bool} :
    0 < boolVar f ↔ ∃ x y : Ω[ι], f x ≠ f y := by
  rw [boolVar_eq_boolProb_mul_one_sub]
  have hp0 : 0 ≤ boolProb f := boolProb_nonneg f
  have hp1 : boolProb f ≤ 1 := boolProb_le_one f
  refine ⟨fun hpos ↦ ?_, fun ⟨x, y, hne⟩ ↦ ?_⟩
  · have hp_ne0 : boolProb f ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
    have hp_ne1 : boolProb f ≠ 1 := fun h1 ↦ by
      rw [h1, sub_self, mul_zero] at hpos; exact lt_irrefl 0 hpos
    obtain ⟨x, hx⟩ := not_forall.mp (mt boolProb_eq_zero_iff.mpr hp_ne0)
    obtain ⟨y, hy⟩ := not_forall.mp (mt boolProb_eq_one_iff.mpr hp_ne1)
    exact ⟨x, y, by simp [Bool.eq_true_of_ne_false hx, Bool.eq_false_iff.mpr hy]⟩
  · have h0 : boolProb f ≠ 0 := fun h0 ↦ hne (by
      rw [boolProb_eq_zero_iff.mp h0 x, boolProb_eq_zero_iff.mp h0 y])
    have h1 : boolProb f ≠ 1 := fun h1 ↦ hne (by
      rw [boolProb_eq_one_iff.mp h1 x, boolProb_eq_one_iff.mp h1 y])
    exact mul_pos (lt_of_le_of_ne hp0 h0.symm) (sub_pos.mpr (lt_of_le_of_ne hp1 h1))
/-- Coordinate influence $\mathrm{Inf}_i(f) := \mathrm{Inf}_i(\sigma \circ f)$ of coordinate
$i \in \iota$ on $f : \Omega_\iota \to \mathrm{Bool}$. -/
def boolCoordInf (i : ι) (f : Ω[ι] → Bool) : ℝ := coordInf i (fun x ↦ σ (f x))
lemma boolCoordInf_def (i : ι) (f : Ω[ι] → Bool) :
    boolCoordInf i f = coordInf i (fun x ↦ σ (f x)) := rfl
/-- Total influence $\mathrm{Inf}(f) := \mathrm{Inf}(\sigma \circ f) =
\sum_{i \in \iota} \mathrm{Inf}_i(f)$ of $f : \Omega_\iota \to \mathrm{Bool}$. -/
def boolTotalInf (f : Ω[ι] → Bool) : ℝ := totalInf (fun x ↦ σ (f x))
lemma boolTotalInf_def (f : Ω[ι] → Bool) : boolTotalInf f = totalInf (fun x ↦ σ (f x)) := rfl
lemma boolTotalInf_eq_sum_boolCoordInf (f : Ω[ι] → Bool) :
    boolTotalInf f = ∑ i : ι, boolCoordInf i f := totalInf_def _
/-- Combinatorial edge-flip formula $\mathrm{Inf}_i(f) = \Pr_x[f(x) \ne f(x^{\oplus i})]$. -/
theorem boolCoordInf_eq_cubeExpect_ne [DecidableEq ι] (i : ι) (f : Ω[ι] → Bool) :
    boolCoordInf i f = cubeExpect (fun x ↦ if f x ≠ f (flipCoord i x) then (1 : ℝ) else 0) :=
  coordInf_boolSign_comp f i
/-- Average sensitivity formula $\mathrm{Inf}(f) = \mathbb{E}_x[\mathrm{sens}_f(x)]$. -/
theorem boolTotalInf_eq_cubeExpect_pointwiseSensitivity [DecidableEq ι] (f : Ω[ι] → Bool) :
    boolTotalInf f = cubeExpect (fun x ↦ (pointwiseSensitivity f x : ℝ)) :=
  totalInf_boolSign_comp f
lemma boolCoordInf_nonneg (i : ι) (f : Ω[ι] → Bool) : 0 ≤ boolCoordInf i f := coordInf_nonneg i _
lemma boolCoordInf_le_one (i : ι) (f : Ω[ι] → Bool) : boolCoordInf i f ≤ 1 :=
  (isBoolValued_iff.mpr fun x ↦ boolSign_eq_one_or_neg_one (f x)).coordInf_le_one i
lemma boolTotalInf_nonneg (f : Ω[ι] → Bool) : 0 ≤ boolTotalInf f := totalInf_nonneg _
/-- Undirected $\{0, 1\}$ Poincaré inequality $4\,\mathrm{Var}_{0, 1}(f) \le \mathrm{Inf}(f)$. -/
theorem four_mul_boolVar_le_boolTotalInf (f : Ω[ι] → Bool) : 4 * boolVar f ≤ boolTotalInf f := by
  rw [← cubeVar_boolSign_comp, boolTotalInf_def]; exact cubeVar_le_totalInf _
/-- Undirected $\{0, 1\}$ variance-influence bound $\mathrm{Var}_{0, 1}(f) \le \mathrm{Inf}(f)$. -/
theorem boolVar_le_boolTotalInf (f : Ω[ι] → Bool) : boolVar f ≤ boolTotalInf f := by
  linarith [four_mul_boolVar_le_boolTotalInf f, boolVar_nonneg f]
/-- Strictly positive $\{0, 1\}$-variance is equivalent to strictly positive sum of squared
coordinate influences:
$\mathrm{Var}_{0, 1}(f) > 0 \iff \sum_{i \in \iota} \mathrm{Inf}_i(f)^2 > 0$. -/
theorem boolVar_pos_iff_sum_boolCoordInf_sq_pos {f : Ω[ι] → Bool} :
    0 < boolVar f ↔ 0 < ∑ i : ι, boolCoordInf i f ^ 2 := by
  refine ⟨fun hpos ↦ ?_, fun hsq ↦ ?_⟩
  · have htot : 0 < ∑ i : ι, boolCoordInf i f := by
      rw [← boolTotalInf_eq_sum_boolCoordInf]; linarith [four_mul_boolVar_le_boolTotalInf f]
    obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset ι), 0 < boolCoordInf i f := by
      by_contra! hall; exact not_le_of_gt htot (Finset.sum_nonpos hall)
    exact lt_of_lt_of_le (sq_pos_of_pos hi)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (boolCoordInf j f)) (Finset.mem_univ i))
  · classical
    obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset ι), boolCoordInf i f ≠ 0 := by
      by_contra! hall; simp [hall] at hsq
    rw [boolCoordInf_eq_cubeExpect_ne] at hi
    have hnot : ¬ ∀ x : Ω[ι], (if f x ≠ f (flipCoord i x) then (1 : ℝ) else 0) = 0 :=
      mt (cubeExpect_eq_zero_iff_of_nonneg fun _ ↦ by split_ifs <;> norm_num).mpr hi
    obtain ⟨x, hx⟩ := not_forall.mp hnot
    have hne : f x ≠ f (flipCoord i x) := by by_contra heq; simp [heq] at hx
    exact boolVar_pos_iff_exists_ne.mpr ⟨x, flipCoord i x, hne⟩
/-- Normalized Hamming distance $\mathrm{dist}(f, g) := \Pr_{x \in \Omega_\iota}[f(x) \ne g(x)]$
between $f, g : \Omega_\iota \to \mathrm{Bool}$. -/
def boolDist (f g : Ω[ι] → Bool) : ℝ :=
  cubeDisagreeProb (fun x ↦ (f x).toReal) (fun x ↦ (g x).toReal)
lemma boolDist_def (f g : Ω[ι] → Bool) :
    boolDist f g = cubeDisagreeProb (fun x ↦ (f x).toReal) (fun x ↦ (g x).toReal) := rfl
/-- Uniform indicator-expectation representation of `BooleanFunction.boolDist`. -/
theorem boolDist_eq_cubeExpect_ne (f g : Ω[ι] → Bool) :
    boolDist f g = cubeExpect (fun x ↦ if f x ≠ g x then (1 : ℝ) else 0) := by
  rw [boolDist_def, cubeDisagreeProb_def]
  exact congr_arg cubeExpect (funext fun x ↦ by cases f x <;> cases g x <;> simp)
@[simp, grind =] lemma boolDist_self (f : Ω[ι] → Bool) : boolDist f f = 0 :=
  cubeDisagreeProb_self _
lemma boolDist_comm (f g : Ω[ι] → Bool) : boolDist f g = boolDist g f :=
  cubeDisagreeProb_comm _ _
lemma boolDist_nonneg (f g : Ω[ι] → Bool) : 0 ≤ boolDist f g := cubeDisagreeProb_nonneg _ _
lemma boolDist_le_one (f g : Ω[ι] → Bool) : boolDist f g ≤ 1 := cubeDisagreeProb_le_one _ _
@[simp, grind =] lemma boolDist_eq_zero_iff {f g : Ω[ι] → Bool} : boolDist f g = 0 ↔ f = g := by
  rw [boolDist_def, cubeDisagreeProb_eq_zero_iff, funext_iff, funext_iff]
  exact forall_congr' fun x ↦ by cases f x <;> cases g x <;> simp
/-- Triangle inequality for normalized Hamming distance `BooleanFunction.boolDist`. -/
theorem boolDist_triangle (f g h : Ω[ι] → Bool) : boolDist f h ≤ boolDist f g + boolDist g h :=
  cubeDisagreeProb_triangle _ _ _
@[simp] lemma boolDist_const_false (f : Ω[ι] → Bool) : boolDist f (fun _ ↦ false) = boolProb f := by
  rw [boolDist_eq_cubeExpect_ne, boolProb_def]
  exact congr_arg cubeExpect (funext fun x ↦ by cases f x <;> simp)
@[simp] lemma boolDist_const_true (f : Ω[ι] → Bool) :
    boolDist f (fun _ ↦ true) = 1 - boolProb f := by
  rw [boolDist_eq_cubeExpect_ne, boolProb_def, ← cubeExpect_const (ι := ι) 1, ← cubeExpect_sub]
  exact congr_arg cubeExpect (funext fun x ↦ by cases f x <;> simp)
end BoolFunctionals

section BoolKKL
/-- **Kahn–Kalai–Linial Influence Theorem for $\{0, 1\}$-Boolean Functions**: on any nonempty
finite index type $\iota$, every Boolean function $f : \Omega_\iota \to \mathrm{Bool}$ admits a
coordinate $i \in \iota$ such that
$\frac{\mathrm{Var}_{0, 1}(f)}{4\,\log 3}\,\frac{\log |\iota|}{|\iota|} \le \mathrm{Inf}_i(f)$. -/
theorem exists_boolCoordInf_ge_kkl {ι : Type*} [Fintype ι] [Nonempty ι] (f : Ω[ι] → Bool) :
    ∃ i : ι,
      (boolVar f / (4 * Real.log 3)) *
        (Real.log (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ)) ≤ boolCoordInf i f := by
  have hbool : IsBoolValued (fun x : Ω[ι] ↦ σ (f x)) :=
    isBoolValued_iff.mpr fun x ↦ boolSign_eq_one_or_neg_one (f x)
  obtain ⟨i, hi⟩ := hbool.exists_coordInf_ge_kkl
  have hdiv : 4 * boolVar f / (16 * Real.log 3) = boolVar f / (4 * Real.log 3) := by
    rw [show (16 : ℝ) * Real.log 3 = 4 * (4 * Real.log 3) by ring]
    exact mul_div_mul_left (boolVar f) (4 * Real.log 3) (by norm_num)
  refine ⟨i, ?_⟩
  simpa only [cubeVar_boolSign_comp, ← boolCoordInf_def, hdiv] using hi

/-- Existential-constant hypercube form of the $\{0, 1\}$-Boolean Kahn–Kalai–Linial theorem on
$\mathrm{Fin}\,n$: there exists an absolute constant $c > 0$ (specifically $c = 1 / (4\,\log 3)$)
such that for every $n \ge 1$ and $f : \Omega_{\mathrm{Fin}\,n} \to \mathrm{Bool}$, some coordinate
$i \in \mathrm{Fin}\,n$ satisfies
$c\,\bigl(\mathrm{Var}_{0, 1}(f)\,\frac{\log n}{n}\bigr) \le \mathrm{Inf}_i(f)$. -/
theorem exists_boolCoordInf_ge_kkl_fin :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (f : Ω[Fin n] → Bool),
        ∃ i : Fin n,
          c * (boolVar f * (Real.log (n : ℝ) / (n : ℝ))) ≤ boolCoordInf i f := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨1 / (4 * Real.log 3), by positivity, fun n hn f ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := exists_boolCoordInf_ge_kkl f
  rw [Fintype.card_fin] at hi
  exact ⟨i, (le_of_eq (by ring)).trans hi⟩
end BoolKKL

section BoolFunctionalsCongr
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
@[simp] lemma boolProb_comp_cubeCongr (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → Bool) :
    boolProb (fun x ↦ f (cubeCongr e x)) = boolProb f :=
  cubeExpect_comp_cubeCongr e (fun y ↦ (f y).toReal)
@[simp] lemma boolVar_comp_cubeCongr (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → Bool) :
    boolVar (fun x ↦ f (cubeCongr e x)) = boolVar f := by
  simp only [boolVar_eq_boolProb_mul_one_sub, boolProb_comp_cubeCongr]
@[simp] lemma boolCoordInf_comp_cubeCongr (e : ι₁ ≃ ι₂) (i : ι₁) (f : Ω[ι₂] → Bool) :
    boolCoordInf i (fun x ↦ f (cubeCongr e x)) = boolCoordInf (e i) f := by
  classical
  rw [boolCoordInf_eq_cubeExpect_ne, boolCoordInf_eq_cubeExpect_ne]
  simp_rw [cubeCongr_flipCoord]
  exact cubeExpect_comp_cubeCongr e (fun y ↦ if f y ≠ f (flipCoord (e i) y) then (1 : ℝ) else 0)
@[simp] lemma boolTotalInf_comp_cubeCongr (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → Bool) :
    boolTotalInf (fun x ↦ f (cubeCongr e x)) = boolTotalInf f := by
  rw [boolTotalInf_eq_sum_boolCoordInf, boolTotalInf_eq_sum_boolCoordInf]
  simp_rw [boolCoordInf_comp_cubeCongr]; exact e.sum_comp (fun j ↦ boolCoordInf j f)
@[simp] lemma boolDist_comp_cubeCongr (e : ι₁ ≃ ι₂) (f g : Ω[ι₂] → Bool) :
    boolDist (fun x ↦ f (cubeCongr e x)) (fun x ↦ g (cubeCongr e x)) = boolDist f g := by
  rw [boolDist_eq_cubeExpect_ne, boolDist_eq_cubeExpect_ne]
  exact cubeExpect_comp_cubeCongr e (fun y ↦ if f y ≠ g y then (1 : ℝ) else 0)
end BoolFunctionalsCongr

/-! ### Distance to Monotonicity, Directed Sensitivities, and Negative Influences -/

section MonotonicityAndNegInf
variable {ι : Type*} [Fintype ι]
variable (ι) in
/-- Finite cone $\mathcal{M}_\iota$ of monotone functions $\Omega_\iota \to \mathrm{Bool}$. -/
def monotoneBoolFuns : Finset (Ω[ι] → Bool) := by classical exact Finset.univ.filter Monotone
variable (ι) in
lemma monotoneBoolFuns_def :
    monotoneBoolFuns ι = (by classical exact Finset.univ.filter Monotone) := rfl
@[simp, grind =] lemma mem_monotoneBoolFuns_iff {g : Ω[ι] → Bool} :
    g ∈ monotoneBoolFuns ι ↔ Monotone g := by rw [monotoneBoolFuns_def]; classical simp
lemma monotoneBoolFuns_nonempty : (monotoneBoolFuns ι).Nonempty :=
  ⟨fun _ ↦ false, mem_monotoneBoolFuns_iff.mpr monotone_const⟩
/-- Distance to monotonicity $\varepsilon(f) := \min_{g \in \mathcal{M}_\iota} \mathrm{dist}(f, g)$
of $f : \Omega_\iota \to \mathrm{Bool}$. -/
def monoDist (f : Ω[ι] → Bool) : ℝ :=
  (monotoneBoolFuns ι).inf' monotoneBoolFuns_nonempty (fun g ↦ boolDist f g)
lemma monoDist_def (f : Ω[ι] → Bool) :
    monoDist f = (monotoneBoolFuns ι).inf' monotoneBoolFuns_nonempty (fun g ↦ boolDist f g) := rfl
lemma monoDist_le_of_monotone {f g : Ω[ι] → Bool} (hg : Monotone g) :
    monoDist f ≤ boolDist f g := by
  rw [monoDist_def]; exact Finset.inf'_le _ (mem_monotoneBoolFuns_iff.mpr hg)
/-- Attainment of distance to monotonicity: there exists a monotone $g : \Omega_\iota \to
\mathrm{Bool}$ with $\mathrm{dist}(f, g) = \varepsilon(f)$. -/
theorem exists_monotone_boolDist_eq_monoDist (f : Ω[ι] → Bool) :
    ∃ g : Ω[ι] → Bool, Monotone g ∧ boolDist f g = monoDist f := by
  obtain ⟨g, hg, hmin⟩ :=
    Finset.exists_mem_eq_inf' monotoneBoolFuns_nonempty (fun g : Ω[ι] → Bool ↦ boolDist f g)
  exact ⟨g, mem_monotoneBoolFuns_iff.mp hg, hmin.symm⟩
lemma le_monoDist_iff {f : Ω[ι] → Bool} {c : ℝ} :
    c ≤ monoDist f ↔ ∀ g : Ω[ι] → Bool, Monotone g → c ≤ boolDist f g := by
  rw [monoDist_def, Finset.le_inf'_iff]; simp only [mem_monotoneBoolFuns_iff]
lemma monoDist_nonneg (f : Ω[ι] → Bool) : 0 ≤ monoDist f :=
  le_monoDist_iff.mpr fun g _ ↦ boolDist_nonneg f g
/-- Comparing against the constant monotone functions bounds $\varepsilon(f)$ by
$\min(p(f), 1 - p(f))$. -/
theorem monoDist_le_min_boolProb (f : Ω[ι] → Bool) :
    monoDist f ≤ min (boolProb f) (1 - boolProb f) :=
  le_min
    (by simpa only [boolDist_const_false] using
      monoDist_le_of_monotone (f := f) (g := fun _ ↦ false) monotone_const)
    (by simpa only [boolDist_const_true] using
      monoDist_le_of_monotone (f := f) (g := fun _ ↦ true) monotone_const)
/-- Every Boolean function has distance at most $1 / 2$ to monotonicity. -/
theorem monoDist_le_one_half (f : Ω[ι] → Bool) : monoDist f ≤ 1 / 2 := by
  have h := monoDist_le_min_boolProb f
  linarith [min_le_left (boolProb f) (1 - boolProb f),
    min_le_right (boolProb f) (1 - boolProb f)]
lemma _root_.Monotone.monoDist_eq_zero {f : Ω[ι] → Bool} (hf : Monotone f) : monoDist f = 0 :=
  le_antisymm ((monoDist_le_of_monotone hf).trans_eq (boolDist_self f)) (monoDist_nonneg f)
@[simp, grind =] theorem monoDist_eq_zero_iff {f : Ω[ι] → Bool} : monoDist f = 0 ↔ Monotone f := by
  refine ⟨fun h0 ↦ ?_, fun hf ↦ hf.monoDist_eq_zero⟩
  obtain ⟨g, hg, hdist⟩ := exists_monotone_boolDist_eq_monoDist f
  rw [h0, boolDist_eq_zero_iff] at hdist; rwa [hdist]
lemma monoDist_pos_iff {f : Ω[ι] → Bool} : 0 < monoDist f ↔ ¬ Monotone f := by
  rw [← monoDist_eq_zero_iff]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (monoDist_nonneg f) (Ne.symm h)⟩
/-- Negatively sensitive coordinate set
$S^-_f(x) := \{i \in \iota : f(x^{\oplus i}) < f(x) \text{ and } x \le x^{\oplus i}\}$. -/
def negSensitiveCoords (f : Ω[ι] → Bool) (x : Ω[ι]) : Finset ι :=
  by classical exact Finset.univ.filter (fun i ↦ f (flipCoord i x) < f x ∧ x ≤ flipCoord i x)
lemma negSensitiveCoords_def (f : Ω[ι] → Bool) (x : Ω[ι]) :
    negSensitiveCoords f x =
      (by classical exact
        Finset.univ.filter (fun i ↦ f (flipCoord i x) < f x ∧ x ≤ flipCoord i x)) := rfl
/-- Pointwise negative sensitivity $\mathrm{sens}^-_f(x) := |S^-_f(x)|$. -/
def negSensitivity (f : Ω[ι] → Bool) (x : Ω[ι]) : ℕ := (negSensitiveCoords f x).card
lemma negSensitivity_def (f : Ω[ι] → Bool) (x : Ω[ι]) :
    negSensitivity f x = (negSensitiveCoords f x).card := rfl
/-- Positively (upward) sensitive coordinate set
$S^+_f(x) := \{i \in \iota : f(x) < f(x^{\oplus i}) \text{ and } x \le x^{\oplus i}\}$. -/
def posSensitiveCoords (f : Ω[ι] → Bool) (x : Ω[ι]) : Finset ι :=
  by classical exact Finset.univ.filter (fun i ↦ f x < f (flipCoord i x) ∧ x ≤ flipCoord i x)
lemma posSensitiveCoords_def (f : Ω[ι] → Bool) (x : Ω[ι]) :
    posSensitiveCoords f x =
      (by classical exact
        Finset.univ.filter (fun i ↦ f x < f (flipCoord i x) ∧ x ≤ flipCoord i x)) := rfl
/-- Pointwise upward positive sensitivity $\mathrm{sens}^+_f(x) := |S^+_f(x)|$. -/
def posSensitivity (f : Ω[ι] → Bool) (x : Ω[ι]) : ℕ := (posSensitiveCoords f x).card
lemma posSensitivity_def (f : Ω[ι] → Bool) (x : Ω[ι]) :
    posSensitivity f x = (posSensitiveCoords f x).card := rfl
lemma mem_negSensitiveCoords_iff [DecidableEq ι] {f : Ω[ι] → Bool} {x : Ω[ι]} {i : ι} :
    i ∈ negSensitiveCoords f x ↔ f (flipCoord i x) < f x ∧ x ≤ flipCoord i x := by
  rw [negSensitiveCoords_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipCoord_congr_dec]
lemma mem_posSensitiveCoords_iff [DecidableEq ι] {f : Ω[ι] → Bool} {x : Ω[ι]} {i : ι} :
    i ∈ posSensitiveCoords f x ↔ f x < f (flipCoord i x) ∧ x ≤ flipCoord i x := by
  rw [posSensitiveCoords_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipCoord_congr_dec]
lemma mem_negSensitiveCoords_iff_eq [DecidableEq ι] {f : Ω[ι] → Bool} {x : Ω[ι]} {i : ι} :
    i ∈ negSensitiveCoords f x ↔ x i = false ∧ f x = true ∧ f (flipCoord i x) = false := by
  rw [mem_negSensitiveCoords_iff, le_flipCoord_iff, and_comm]
  refine and_congr_right' ?_; cases f (flipCoord i x) <;> cases f x <;> decide
lemma negSensitivity_le_pointwiseSensitivity [DecidableEq ι] (f : Ω[ι] → Bool) (x : Ω[ι]) :
    negSensitivity f x ≤ pointwiseSensitivity f x := by
  rw [negSensitivity_def, pointwiseSensitivity_def]
  exact Finset.card_le_card fun i hi ↦
    mem_sensitiveCoords_iff.mpr (mem_negSensitiveCoords_iff.mp hi).1.ne'
lemma negSensitivity_le_card (f : Ω[ι] → Bool) (x : Ω[ι]) :
    negSensitivity f x ≤ Fintype.card ι := by
  rw [negSensitivity_def]; exact (negSensitiveCoords f x).card_le_univ
lemma _root_.Monotone.negSensitiveCoords_eq_empty {f : Ω[ι] → Bool} (hf : Monotone f) (x : Ω[ι]) :
    negSensitiveCoords f x = ∅ := by
  classical
  ext i; simp only [mem_negSensitiveCoords_iff, Finset.notMem_empty, iff_false]
  exact fun ⟨hlt, hle⟩ ↦ not_lt_of_ge (hf hle) hlt
lemma _root_.Monotone.negSensitivity_eq_zero {f : Ω[ι] → Bool} (hf : Monotone f) (x : Ω[ι]) :
    negSensitivity f x = 0 := by
  rw [negSensitivity_def, hf.negSensitiveCoords_eq_empty, Finset.card_empty]
lemma _root_.Antitone.posSensitiveCoords_eq_empty {f : Ω[ι] → Bool} (hf : Antitone f) (x : Ω[ι]) :
    posSensitiveCoords f x = ∅ := by
  classical
  ext i; simp only [mem_posSensitiveCoords_iff, Finset.notMem_empty, iff_false]
  exact fun ⟨hlt, hle⟩ ↦ not_lt_of_ge (hf hle) hlt
lemma _root_.Antitone.posSensitivity_eq_zero {f : Ω[ι] → Bool} (hf : Antitone f) (x : Ω[ι]) :
    posSensitivity f x = 0 := by
  rw [posSensitivity_def, hf.posSensitiveCoords_eq_empty, Finset.card_empty]
/-- Negative coordinate influence $\mathrm{Inf}^-_i(f) := 2^{-(|\iota| - 1)}\,|\{x \in \Omega_\iota
: f(x^{\oplus i}) < f(x) \text{ and } x \le x^{\oplus i}\}|$. -/
def negCoordInf (i : ι) (f : Ω[ι] → Bool) : ℝ :=
  by classical exact
    ((Finset.univ.filter
      (fun x : Ω[ι] ↦ f (flipCoord i x) < f x ∧ x ≤ flipCoord i x)).card : ℝ) /
      (2 : ℝ) ^ (Fintype.card ι - 1)
lemma negCoordInf_def (i : ι) (f : Ω[ι] → Bool) :
    negCoordInf i f =
      (by classical exact
        ((Finset.univ.filter
          (fun x : Ω[ι] ↦ f (flipCoord i x) < f x ∧ x ≤ flipCoord i x)).card : ℝ) /
          (2 : ℝ) ^ (Fintype.card ι - 1)) := rfl
/-- Total negative influence $\mathrm{Inf}^-(f) := \sum_{i \in \iota} \mathrm{Inf}^-_i(f)$. -/
def negTotalInf (f : Ω[ι] → Bool) : ℝ := ∑ i : ι, negCoordInf i f
lemma negTotalInf_def (f : Ω[ι] → Bool) : negTotalInf f = ∑ i : ι, negCoordInf i f := rfl
/-- Maximal negative coordinate influence $\max_{i \in \iota} \mathrm{Inf}^-_i(f)$, equal to $0$
when $\iota$ is empty. -/
def maxNegCoordInf (f : Ω[ι] → Bool) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' h (fun i ↦ negCoordInf i f) else 0
lemma maxNegCoordInf_def (f : Ω[ι] → Bool) :
    maxNegCoordInf f = if h : (Finset.univ : Finset ι).Nonempty then
      Finset.univ.sup' h (fun i ↦ negCoordInf i f) else 0 := rfl
/-- Explicit filter-cardinality formula for `BooleanFunction.negCoordInf`. -/
theorem negCoordInf_eq_card_div [DecidableEq ι] (i : ι) (f : Ω[ι] → Bool) :
    negCoordInf i f =
      ((Finset.univ.filter
        (fun x : Ω[ι] ↦ f (flipCoord i x) < f x ∧ x ≤ flipCoord i x)).card : ℝ) /
        (2 : ℝ) ^ (Fintype.card ι - 1) := by
  rw [negCoordInf_def]; congr 2; refine congr_arg Finset.card ?_; ext x; simp [flipCoord_congr_dec]
/-- Expectation representation $\mathrm{Inf}^-_i(f) = 2\,\Pr_x[i \in S^-_f(x)]$. -/
theorem negCoordInf_eq_two_mul_cubeExpect [DecidableEq ι] (i : ι) (f : Ω[ι] → Bool) :
    negCoordInf i f =
      2 * cubeExpect (fun x ↦ if i ∈ negSensitiveCoords f x then (1 : ℝ) else 0) := by
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hpow : (2 : ℝ) ^ Fintype.card ι = 2 * (2 : ℝ) ^ (Fintype.card ι - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hcard]
    rw [pow_succ']
  rw [negCoordInf_eq_card_div, cubeExpect_def, Finset.sum_boole, hpow]
  have hflt : (@Finset.univ Ω[ι] Pi.instFintype).filter
      (fun x : Ω[ι] ↦ f (flipCoord i x) < f x ∧ x ≤ flipCoord i x) =
      (@Finset.univ Ω[ι] instFintypeBoolCube).filter
        (fun x : Ω[ι] ↦ i ∈ negSensitiveCoords f x) := by
    ext x; simp [@Finset.mem_univ _ Pi.instFintype, mem_negSensitiveCoords_iff]
  rw [hflt]; field_simp
/-- Double-counting identity $\mathrm{Inf}^-(f) = 2\,\mathbb{E}_x[\mathrm{sens}^-_f(x)]$. -/
theorem negTotalInf_eq_two_mul_cubeExpect_negSensitivity (f : Ω[ι] → Bool) :
    negTotalInf f = 2 * cubeExpect (fun x ↦ (negSensitivity f x : ℝ)) := by
  classical
  rw [negTotalInf_def]
  simp_rw [negCoordInf_eq_two_mul_cubeExpect, ← Finset.mul_sum, ← cubeExpect_sum]
  refine congr_arg (2 * ·) (congr_arg cubeExpect (funext fun x ↦ ?_))
  rw [negSensitivity_def, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
lemma negCoordInf_nonneg (i : ι) (f : Ω[ι] → Bool) : 0 ≤ negCoordInf i f := by
  classical
  rw [negCoordInf_eq_two_mul_cubeExpect]
  exact mul_nonneg zero_le_two (cubeExpect_nonneg fun _ ↦ by split_ifs <;> norm_num)
lemma negCoordInf_le_maxNegCoordInf (i : ι) (f : Ω[ι] → Bool) :
    negCoordInf i f ≤ maxNegCoordInf f := by
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [maxNegCoordInf_def, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ negCoordInf j f) (Finset.mem_univ i)
lemma maxNegCoordInf_nonneg (f : Ω[ι] → Bool) : 0 ≤ maxNegCoordInf f := by
  rw [maxNegCoordInf_def]; split_ifs with hne
  · obtain ⟨i, hi⟩ := hne
    exact (negCoordInf_nonneg i f).trans (Finset.le_sup' (fun j ↦ negCoordInf j f) hi)
  · exact le_rfl
/-- Every negative coordinate influence is bounded above by the corresponding undirected
coordinate influence: $\mathrm{Inf}^-_i(f) \le \mathrm{Inf}_i(f)$. -/
theorem negCoordInf_le_boolCoordInf (i : ι) (f : Ω[ι] → Bool) :
    negCoordInf i f ≤ boolCoordInf i f := by
  classical
  let g : Ω[ι] → ℝ := fun x ↦ if i ∈ negSensitiveCoords f x then 1 else 0
  have h2 : 2 * cubeExpect g = cubeExpect (fun x ↦ g x + g (flipCoord i x)) := by
    rw [cubeExpect_add, cubeExpect_flipCoord]; ring
  rw [negCoordInf_eq_two_mul_cubeExpect, h2, boolCoordInf_eq_cubeExpect_ne]
  refine cubeExpect_mono fun x ↦ ?_; dsimp [g]
  simp only [mem_negSensitiveCoords_iff_eq, flipCoord_same, flipCoord_flipCoord]
  cases hxi : x i <;> cases hfx : f x <;> cases hflip : f (flipCoord i x) <;> norm_num
/-- For an antitone Boolean function $f : \Omega_\iota \to \mathrm{Bool}$, negative and undirected
coordinate influences coincide at every coordinate: $\mathrm{Inf}^-_i(f) = \mathrm{Inf}_i(f)$. -/
theorem _root_.Antitone.negCoordInf_eq_boolCoordInf {f : Ω[ι] → Bool} (hf : Antitone f) (i : ι) :
    negCoordInf i f = boolCoordInf i f := by
  classical
  let g : Ω[ι] → ℝ := fun x ↦ if i ∈ negSensitiveCoords f x then 1 else 0
  have h2 : 2 * cubeExpect g = cubeExpect (fun x ↦ g x + g (flipCoord i x)) := by
    rw [cubeExpect_add, cubeExpect_flipCoord]; ring
  rw [negCoordInf_eq_two_mul_cubeExpect, h2, boolCoordInf_eq_cubeExpect_ne]
  refine congr_arg cubeExpect (funext fun x ↦ ?_); dsimp [g]
  simp only [mem_negSensitiveCoords_iff_eq, flipCoord_same, flipCoord_flipCoord]
  cases hxi : x i
  · have hanti : f (flipCoord i x) ≤ f x := hf ((le_flipCoord_iff i x).mpr hxi)
    cases hfx : f x <;> cases hflip : f (flipCoord i x)
    · norm_num
    · rw [hfx, hflip] at hanti; exact False.elim ((by decide : ¬ (true ≤ false)) hanti)
    · norm_num [hxi]
    · norm_num
  · have hle : flipCoord i x ≤ x := by
      have h0 : flipCoord i x i = false := by simp [hxi]
      simpa only [flipCoord_flipCoord] using (le_flipCoord_iff i (flipCoord i x)).mpr h0
    have hanti : f x ≤ f (flipCoord i x) := hf hle
    cases hfx : f x <;> cases hflip : f (flipCoord i x)
    · norm_num
    · norm_num [hxi]
    · rw [hfx, hflip] at hanti; exact False.elim ((by decide : ¬ (true ≤ false)) hanti)
    · norm_num
lemma _root_.Monotone.negCoordInf_eq_zero {f : Ω[ι] → Bool} (hf : Monotone f) (i : ι) :
    negCoordInf i f = 0 := by
  classical
  rw [negCoordInf_eq_two_mul_cubeExpect]; simp [hf.negSensitiveCoords_eq_empty]
end MonotonicityAndNegInf

section MonotonicityCongr
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
@[simp] theorem monoDist_comp_cubeCongr (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → Bool) :
    monoDist (fun x ↦ f (cubeCongr e x)) = monoDist f := by
  refine le_antisymm (le_monoDist_iff.mpr fun g hg ↦
    (monoDist_le_of_monotone (hg.comp (cubeCongr e).monotone)).trans_eq
      (boolDist_comp_cubeCongr e f g)) (le_monoDist_iff.mpr fun g' hg' ↦ ?_)
  have hg : Monotone (fun y : Ω[ι₂] ↦ g' ((cubeCongr e).symm y)) :=
    hg'.comp (cubeCongr e).symm.monotone
  have hdist : boolDist f (fun y ↦ g' ((cubeCongr e).symm y)) =
      boolDist (fun x ↦ f (cubeCongr e x)) g' := by
    rw [← boolDist_comp_cubeCongr e f (fun y ↦ g' ((cubeCongr e).symm y))]; congr 1; ext x; simp
  exact (monoDist_le_of_monotone hg).trans_eq hdist
private lemma map_negSensitiveCoords_comp_cubeCongr (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → Bool) (x : Ω[ι₁]) :
    (negSensitiveCoords (fun z ↦ f (cubeCongr e z)) x).map e.toEmbedding =
      negSensitiveCoords f (cubeCongr e x) := by
  classical
  ext j; simp only [Finset.mem_map_equiv, mem_negSensitiveCoords_iff]
  rw [cubeCongr_flipCoord, e.apply_symm_apply, ← (cubeCongr e).map_rel_iff, cubeCongr_flipCoord,
    e.apply_symm_apply]
@[simp] theorem negSensitivity_comp_cubeCongr (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → Bool) (x : Ω[ι₁]) :
    negSensitivity (fun z ↦ f (cubeCongr e z)) x = negSensitivity f (cubeCongr e x) := by
  rw [negSensitivity_def, negSensitivity_def,
    ← map_negSensitiveCoords_comp_cubeCongr e f x, Finset.card_map]
@[simp] theorem negCoordInf_comp_cubeCongr (e : ι₁ ≃ ι₂) (i : ι₁) (f : Ω[ι₂] → Bool) :
    negCoordInf i (fun x ↦ f (cubeCongr e x)) = negCoordInf (e i) f := by
  classical
  rw [negCoordInf_eq_two_mul_cubeExpect, negCoordInf_eq_two_mul_cubeExpect,
    ← cubeExpect_comp_cubeCongr e
      (fun y ↦ if e i ∈ negSensitiveCoords f y then (1 : ℝ) else 0)]
  refine congr_arg (2 * ·) (congr_arg cubeExpect (funext fun x ↦ ?_))
  simp only [← map_negSensitiveCoords_comp_cubeCongr e f x, Finset.mem_map_equiv,
    e.symm_apply_apply]
@[simp] theorem negTotalInf_comp_cubeCongr (e : ι₁ ≃ ι₂) (f : Ω[ι₂] → Bool) :
    negTotalInf (fun x ↦ f (cubeCongr e x)) = negTotalInf f := by
  rw [negTotalInf_def, negTotalInf_def]; simp_rw [negCoordInf_comp_cubeCongr]
  exact e.sum_comp (fun j ↦ negCoordInf j f)
end MonotonicityCongr

/-! ### Directed Poincaré Inequality via Coordinate Sorting -/

section DirectedPoincare
variable {ι : Type*} [Fintype ι]
private def coordSort [DecidableEq ι] (i : ι) (h : Ω[ι] → Bool) (x : Ω[ι]) : Bool :=
  if x i then h (Function.update x i false) || h (Function.update x i true)
  else h (Function.update x i false) && h (Function.update x i true)
private lemma boolDist_coordSort_eq [DecidableEq ι] (i : ι) (h : Ω[ι] → Bool) :
    boolDist h (coordSort i h) = negCoordInf i h := by
  rw [boolDist_eq_cubeExpect_ne, negCoordInf_eq_two_mul_cubeExpect, ← cubeExpect_smul,
    cubeExpect_split_coord i,
    cubeExpect_split_coord i (fun x ↦ 2 * if i ∈ negSensitiveCoords h x then (1 : ℝ) else 0)]
  refine congr_arg cubeExpect (funext fun x ↦ ?_)
  simp only [update_congr_dec_bool, coordSort, Function.update_self, Function.update_idem,
    mem_negSensitiveCoords_iff_eq, flipCoord_update_false]
  cases h (Function.update x i false) <;> cases h (Function.update x i true) <;> norm_num
private lemma negCoordInf_coordSort_same [DecidableEq ι] (i : ι) (h : Ω[ι] → Bool) :
    negCoordInf i (coordSort i h) = 0 := by
  rw [negCoordInf_eq_two_mul_cubeExpect, cubeExpect_split_coord i]
  have hpt : (fun x : Ω[ι] ↦
      ((if i ∈ negSensitiveCoords (coordSort i h)
          (@Function.update ι (fun _ ↦ Bool) (Classical.decEq ι) x i false) then (1 : ℝ) else 0) +
       (if i ∈ negSensitiveCoords (coordSort i h)
          (@Function.update ι (fun _ ↦ Bool) (Classical.decEq ι) x i true) then (1 : ℝ) else 0)) /
        2) = fun _ ↦ 0 := funext fun x ↦ by
    have hu_tf : Function.update (Function.update x i true) i false = Function.update x i false :=
      funext fun j ↦ by by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
    simp only [update_congr_dec_bool, mem_negSensitiveCoords_iff_eq, flipCoord_update_false,
      coordSort, Function.update_self, Function.update_idem, hu_tf]
    cases h (Function.update x i false) <;> cases h (Function.update x i true) <;> norm_num
  rw [hpt, cubeExpect_const, mul_zero]
private lemma negCoordInf_coordSort_le [DecidableEq ι] (i j : ι) (h : Ω[ι] → Bool) :
    negCoordInf j (coordSort i h) ≤ negCoordInf j h := by
  by_cases hij : j = i
  · subst hij; rw [negCoordInf_coordSort_same]; exact negCoordInf_nonneg j h
  · rw [negCoordInf_eq_two_mul_cubeExpect, negCoordInf_eq_two_mul_cubeExpect]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [cubeExpect_split_coord i,
      cubeExpect_split_coord i (fun x ↦ if j ∈ negSensitiveCoords h x then (1 : ℝ) else 0)]
    refine cubeExpect_mono fun x ↦ ?_
    simp only [update_congr_dec_bool, mem_negSensitiveCoords_iff_eq, Function.update_of_ne hij,
      flipCoord_update_comm hij]
    by_cases hxj : x j = false
    · simp only [hxj, true_and, coordSort, Function.update_self, Function.update_idem]
      cases h (Function.update x i false) <;> cases h (Function.update x i true) <;>
        cases h (Function.update (flipCoord j x) i false) <;>
        cases h (Function.update (flipCoord j x) i true) <;> norm_num
    · simp [hxj]
private lemma monotone_of_forall_negCoordInf_eq_zero {h : Ω[ι] → Bool}
    (hall : ∀ i : ι, negCoordInf i h = 0) : Monotone h := by
  classical
  have hstep : ∀ (i : ι) (x : Ω[ι]), x i = false → h x ≤ h (flipCoord i x) := fun i x hxi ↦ by
    have h0 := hall i
    rw [negCoordInf_eq_two_mul_cubeExpect, mul_eq_zero,
      cubeExpect_eq_zero_iff_of_nonneg (fun _ ↦ by split_ifs <;> norm_num)] at h0
    have hx := h0.resolve_left two_ne_zero x
    have hnot : i ∉ negSensitiveCoords h x := fun hm ↦ by simp [hm] at hx
    rw [mem_negSensitiveCoords_iff_eq] at hnot
    cases hhx : h x
    · exact Bool.false_le _
    · cases hfl : h (flipCoord i x) <;> [exact False.elim (hnot ⟨hxi, hhx, hfl⟩); exact le_rfl]
  suffices ∀ (n : ℕ) (x y : Ω[ι]), x ≤ y → (boolSupport y \ boolSupport x).card = n → h x ≤ h y by
    exact fun x y hxy ↦ this (boolSupport y \ boolSupport x).card x y hxy rfl
  intro n; induction n with
  | zero =>
    intro x y hxy hcard
    have hsub : boolSupport x ⊆ boolSupport y := (boolSupportOrderIso ι).map_rel_iff.mpr hxy
    rw [boolSupport_inj.mp (le_antisymm hsub
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)))]
  | succ n ih =>
    intro x y hxy hcard
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (boolSupport y \ boolSupport x).card)
    rw [Finset.mem_sdiff, mem_boolSupport_iff, mem_boolSupport_iff] at hi
    have hxi : x i = false := Bool.eq_false_iff.mpr hi.2
    let x' : Ω[ι] := flipCoord i x
    have hx'_le_y : x' ≤ y := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [x', hxi, hi.1]
      · simpa only [x', flipCoord_of_ne x hj] using hxy j
    have hsupp : boolSupport x' = insert i (boolSupport x) := by
      ext j; rw [mem_boolSupport_iff, Finset.mem_insert, mem_boolSupport_iff]
      by_cases hj : j = i
      · subst hj; simp [x', hxi]
      · simp [x', hj, flipCoord_of_ne x hj]
    have hsdiff_eq : boolSupport y \ boolSupport x' = (boolSupport y \ boolSupport x).erase i := by
      ext j; rw [hsupp, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff]
      tauto
    have hcard' : (boolSupport y \ boolSupport x').card = n := by
      rw [hsdiff_eq, Finset.card_erase_of_mem
        (Finset.mem_sdiff.mpr ⟨mem_boolSupport_iff.mpr hi.1, mt mem_boolSupport_iff.mp hi.2⟩)]
      omega
    exact (hstep i x hxi).trans (ih x' y hx'_le_y hcard')
/-- **Goldreich–Goldwasser–Lehman–Ron–Samorodnitsky Directed Poincaré Inequality**: for every
finite index type $\iota$ and Boolean function $f : \Omega_\iota \to \mathrm{Bool}$,
$\varepsilon(f) \le \mathrm{Inf}^-(f)$. -/
theorem monoDist_le_negTotalInf (f : Ω[ι] → Bool) : monoDist f ≤ negTotalInf f := by
  classical
  suffices ∀ s : Finset ι, ∃ g : Ω[ι] → Bool, (∀ i ∈ s, negCoordInf i g = 0) ∧
      (∀ j : ι, negCoordInf j g ≤ negCoordInf j f) ∧
      boolDist f g ≤ ∑ i ∈ s, negCoordInf i f by
    obtain ⟨g, hzero, -, hdist⟩ := this Finset.univ
    exact (monoDist_le_of_monotone
      (monotone_of_forall_negCoordInf_eq_zero fun i ↦ hzero i (Finset.mem_univ i))).trans
      (hdist.trans_eq (negTotalInf_def f).symm)
  intro s; induction s using Finset.induction with
  | empty =>
    exact ⟨f, fun _ h ↦ False.elim (Finset.notMem_empty _ h), fun _ ↦ le_rfl,
      by simp [boolDist_self]⟩
  | insert a s ha ih =>
    obtain ⟨g, hzero, hle, hdist⟩ := ih
    refine ⟨coordSort a g, ?_, fun j ↦ (negCoordInf_coordSort_le a j g).trans (hle j), ?_⟩
    · intro i hi; rcases Finset.mem_insert.mp hi with rfl | his
      · exact negCoordInf_coordSort_same i g
      · exact le_antisymm ((negCoordInf_coordSort_le a i g).trans_eq (hzero i his))
          (negCoordInf_nonneg i (coordSort a g))
    · rw [Finset.sum_insert ha]
      calc boolDist f (coordSort a g)
          ≤ boolDist f g + boolDist g (coordSort a g) := boolDist_triangle f g (coordSort a g)
        _ = boolDist f g + negCoordInf a g := by rw [boolDist_coordSort_eq]
        _ ≤ (∑ i ∈ s, negCoordInf i f) + negCoordInf a f := add_le_add hdist (hle a)
        _ = negCoordInf a f + ∑ i ∈ s, negCoordInf i f := add_comm _ _
/-- Average-negative-sensitivity form of the directed Poincaré inequality:
$\varepsilon(f) \le 2\,\mathbb{E}_x[\mathrm{sens}^-_f(x)]$. -/
theorem monoDist_le_two_mul_cubeExpect_negSensitivity (f : Ω[ι] → Bool) :
    monoDist f ≤ 2 * cubeExpect (fun x ↦ (negSensitivity f x : ℝ)) := by
  rw [← negTotalInf_eq_two_mul_cubeExpect_negSensitivity]; exact monoDist_le_negTotalInf f
/-- A Boolean function $f : \Omega_\iota \to \mathrm{Bool}$ is monotone iff every coordinate has
zero negative influence. -/
theorem monotone_iff_forall_negCoordInf_eq_zero {f : Ω[ι] → Bool} :
    Monotone f ↔ ∀ i : ι, negCoordInf i f = 0 :=
  ⟨fun hf i ↦ hf.negCoordInf_eq_zero i, monotone_of_forall_negCoordInf_eq_zero⟩
/-- Distance to monotonicity vanishes iff every coordinate has zero negative influence. -/
theorem monoDist_eq_zero_iff_forall_negCoordInf_eq_zero {f : Ω[ι] → Bool} :
    monoDist f = 0 ↔ ∀ i : ι, negCoordInf i f = 0 := by
  rw [monoDist_eq_zero_iff, monotone_iff_forall_negCoordInf_eq_zero]
/-- Strictly positive distance to monotonicity is equivalent to strictly positive sum of squared
negative coordinate influences:
$\varepsilon(f) > 0 \iff \sum_{i \in \iota} \mathrm{Inf}^-_i(f)^2 > 0$. -/
theorem monoDist_pos_iff_sum_negCoordInf_sq_pos {f : Ω[ι] → Bool} :
    0 < monoDist f ↔ 0 < ∑ i : ι, negCoordInf i f ^ 2 := by
  rw [monoDist_pos_iff, monotone_iff_forall_negCoordInf_eq_zero, not_forall]
  refine ⟨fun ⟨i, hi⟩ ↦ lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (negCoordInf j f)) (Finset.mem_univ i)),
    fun hpos ↦ by by_contra! hall; simp [hall] at hpos⟩
/-- Cauchy–Schwarz bound $(\mathbb{E}_x[\sqrt{\mathrm{sens}^-_f(x)}])^2 \le
\frac{1}{2}\,\mathrm{Inf}^-(f)$. -/
theorem sq_cubeExpect_sqrt_negSensitivity_le_half_negTotalInf (f : Ω[ι] → Bool) :
    (cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ))) ^ 2 ≤
      (1 / 2 : ℝ) * negTotalInf f := by
  have hvar := cubeVar_nonneg (fun x ↦ Real.sqrt (negSensitivity f x : ℝ))
  rw [cubeVar_eq_sub] at hvar; simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hvar
  linarith [negTotalInf_eq_two_mul_cubeExpect_negSensitivity f]
/-- Dimension-dependent square-root negative-sensitivity bound
$\varepsilon(f) \le 2\sqrt{|\iota|}\,\mathbb{E}_x[\sqrt{\mathrm{sens}^-_f(x)}]$. -/
theorem monoDist_le_two_mul_sqrt_card_mul_cubeExpect_sqrt_negSensitivity (f : Ω[ι] → Bool) :
    monoDist f ≤
      2 * Real.sqrt (Fintype.card ι : ℝ) *
        cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) := by
  have hpt : ∀ x : Ω[ι], (negSensitivity f x : ℝ) ≤
      Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (negSensitivity f x : ℝ) := fun x ↦ by
    have hnn : (0 : ℝ) ≤ (negSensitivity f x : ℝ) := Nat.cast_nonneg _
    have hle : (negSensitivity f x : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast negSensitivity_le_card f x
    calc (negSensitivity f x : ℝ)
        = Real.sqrt (negSensitivity f x : ℝ) * Real.sqrt (negSensitivity f x : ℝ) :=
          (Real.mul_self_sqrt hnn).symm
      _ ≤ Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (negSensitivity f x : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)
  calc monoDist f
      ≤ 2 * cubeExpect (fun x ↦ (negSensitivity f x : ℝ)) :=
        monoDist_le_two_mul_cubeExpect_negSensitivity f
    _ ≤ 2 * cubeExpect (fun x ↦
          Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (negSensitivity f x : ℝ)) :=
        mul_le_mul_of_nonneg_left (cubeExpect_mono hpt) zero_le_two
    _ = 2 * Real.sqrt (Fintype.card ι : ℝ) *
          cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) := by
        rw [cubeExpect_smul, mul_assoc]
end DirectedPoincare

/-! ### Khot–Minzer–Safra Bipartite Monotone–Antimonotone Distance Formula -/

section BipartiteDistance
private lemma min_le_boolDist_of_antitone_of_monotone {ι : Type*} [Fintype ι]
    {f g : Ω[ι] → Bool} (hf : Antitone f) (hg : Monotone g) :
    min (boolProb f) (1 - boolProb f) ≤ boolDist f g := by
  classical
  let e : Ω[ι] ≃o Finset ι := boolSupportOrderIso ι
  let 𝒜 : Finset (Finset ι) := Finset.univ.filter (fun A : Finset ι ↦ g (e.symm A) = true)
  let ℬ : Finset (Finset ι) := Finset.univ.filter (fun A : Finset ι ↦ f (e.symm A) = true)
  have h𝒜 : IsUpperSet (𝒜 : Set (Finset ι)) := fun A B hAB hA ↦ by
    simp only [𝒜, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    have hle : true ≤ g (e.symm B) := hA ▸ hg (e.symm.monotone hAB)
    cases hgB : g (e.symm B) <;> [
      (rw [hgB] at hle; exact False.elim ((by decide : ¬ (true ≤ false)) hle)); rfl]
  have hℬ : IsLowerSet (ℬ : Set (Finset ι)) := fun A B hBA hA ↦ by
    simp only [ℬ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    have hle : true ≤ f (e.symm B) := hA ▸ hf (e.symm.monotone hBA)
    cases hfB : f (e.symm B) <;> [
      (rw [hfB] at hle; exact False.elim ((by decide : ¬ (true ≤ false)) hle)); rfl]
  have hhk : (2 : ℝ) ^ Fintype.card ι * ((𝒜 ∩ ℬ).card : ℝ) ≤ (𝒜.card : ℝ) * (ℬ.card : ℝ) := by
    exact_mod_cast h𝒜.card_inter_le_finset hℬ
  have hN : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hprob_eq : ∀ h : Ω[ι] → Bool, boolProb h =
      ((Finset.univ.filter (fun A : Finset ι ↦ h (e.symm A) = true)).card : ℝ) /
        (2 : ℝ) ^ Fintype.card ι := fun h ↦ by
    rw [boolProb_def, cubeExpect_def, univ_boolCube_eq_pi,
      ← e.symm.toEquiv.sum_comp (fun y ↦ (h y).toReal)]
    change (∑ A : Finset ι, (h (e.symm A)).toReal) / 2 ^ Fintype.card ι = _
    simp_rw [Bool.toReal_def]; rw [Finset.sum_boole]
  have hinter_eq : cubeExpect (fun y : Ω[ι] ↦ (f y).toReal * (g y).toReal) =
      ((𝒜 ∩ ℬ).card : ℝ) / (2 : ℝ) ^ Fintype.card ι := by
    rw [cubeExpect_def, univ_boolCube_eq_pi,
      ← e.symm.toEquiv.sum_comp (fun y ↦ (f y).toReal * (g y).toReal)]
    change (∑ A : Finset ι, (f (e.symm A)).toReal * (g (e.symm A)).toReal) /
      2 ^ Fintype.card ι = _
    have hpt : ∀ A : Finset ι, (f (e.symm A)).toReal * (g (e.symm A)).toReal =
        if g (e.symm A) = true ∧ f (e.symm A) = true then 1 else 0 := fun A ↦ by
      cases f (e.symm A) <;> cases g (e.symm A) <;> norm_num
    simp_rw [hpt]; rw [Finset.sum_boole]
    refine congr_arg (fun S : Finset (Finset ι) ↦ (S.card : ℝ) / (2 : ℝ) ^ Fintype.card ι) ?_
    ext A; simp [𝒜, ℬ]
  have hcorr : cubeExpect (fun y : Ω[ι] ↦ (f y).toReal * (g y).toReal) ≤
      boolProb f * boolProb g := by
    rw [hinter_eq, hprob_eq f, hprob_eq g, div_mul_div_comm,
      div_le_div_iff₀ hN (mul_pos hN hN)]
    change ((𝒜 ∩ ℬ).card : ℝ) * (2 ^ Fintype.card ι * 2 ^ Fintype.card ι) ≤
      (ℬ.card : ℝ) * (𝒜.card : ℝ) * 2 ^ Fintype.card ι
    nlinarith
  have hdist_eq : boolDist f g =
      boolProb f + boolProb g - 2 * cubeExpect (fun y : Ω[ι] ↦ (f y).toReal * (g y).toReal) := by
    rw [boolDist_eq_cubeExpect_ne, boolProb_def, boolProb_def, ← cubeExpect_smul,
      ← cubeExpect_add, ← cubeExpect_sub]
    exact congr_arg cubeExpect (funext fun y ↦ by cases f y <;> cases g y <;> norm_num)
  nlinarith [boolProb_nonneg g, boolProb_le_one g,
    min_le_left (boolProb f) (1 - boolProb f), min_le_right (boolProb f) (1 - boolProb f)]
private lemma mul_one_sub_le_min {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (1 - t) ≤ min t (1 - t) := le_min (by nlinarith) (by nlinarith)
private lemma min_le_two_mul_mul_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min t (1 - t) ≤ 2 * (t * (1 - t)) := by
  rcases le_total t (1 / 2) with hle | hge
  · exact (min_le_left t (1 - t)).trans (by nlinarith)
  · exact (min_le_right t (1 - t)).trans (by nlinarith)
/-- **Khot–Minzer–Safra Bipartite Monotone–Antimonotone Distance Formula**: for
$f : \Omega_{\iota_1 \oplus \iota_2} \to \mathrm{Bool}$ monotone in $\Omega_{\iota_1}$ for every
fixed $y \in \Omega_{\iota_2}$ and antitone in $\Omega_{\iota_2}$ for every fixed
$x \in \Omega_{\iota_1}$, $\varepsilon(f) = \mathbb{E}_{x \in \Omega_{\iota_1}}[\min(p(x),
1 - p(x))]$ where $p(x) = \mathbb{E}_{y \in \Omega_{\iota_2}}[(f(x, y)).\mathrm{toReal}]$. -/
theorem monoDist_bipartite_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {f : Ω[ι₁ ⊕ ι₂] → Bool}
    (hmono : ∀ y : Ω[ι₂], Monotone (fun x : Ω[ι₁] ↦ f (Sum.elim x y)))
    (hanti : ∀ x : Ω[ι₁], Antitone (fun y : Ω[ι₂] ↦ f (Sum.elim x y))) :
    monoDist f =
      cubeExpect (fun x : Ω[ι₁] ↦
        min (boolProb (fun y : Ω[ι₂] ↦ f (Sum.elim x y)))
          (1 - boolProb (fun y : Ω[ι₂] ↦ f (Sum.elim x y)))) := by
  let p : Ω[ι₁] → ℝ := fun x ↦ boolProb (fun y : Ω[ι₂] ↦ f (Sum.elim x y))
  refine le_antisymm ?_ ?_
  · have hp_mono : Monotone p := fun x₁ x₂ hx ↦ cubeExpect_mono fun y ↦ by
      dsimp only
      have hle : f (Sum.elim x₁ y) ≤ f (Sum.elim x₂ y) := hmono y hx
      cases hf1 : f (Sum.elim x₁ y) <;> cases hf2 : f (Sum.elim x₂ y) <;>
        simp_all [Bool.le_iff_imp]
    let gStar : Ω[ι₁ ⊕ ι₂] → Bool := fun z ↦ decide (1 / 2 ≤ p (fun i ↦ z (Sum.inl i)))
    have hgStar_mono : Monotone gStar := fun z₁ z₂ hz ↦ by
      have hp12 : p (fun i ↦ z₁ (Sum.inl i)) ≤ p (fun i ↦ z₂ (Sum.inl i)) :=
        hp_mono fun i ↦ hz (Sum.inl i)
      dsimp only [gStar]
      by_cases h1 : 1 / 2 ≤ p (fun i ↦ z₁ (Sum.inl i))
      · rw [decide_eq_true h1, decide_eq_true (h1.trans hp12)]
      · rw [decide_eq_false h1]; exact Bool.false_le _
    refine (monoDist_le_of_monotone hgStar_mono).trans_eq ?_
    rw [boolDist_eq_cubeExpect_ne, cubeExpect_sum_elim]
    refine congr_arg cubeExpect (funext fun x ↦ ?_)
    have hg_eval : ∀ y : Ω[ι₂], gStar (Sum.elim x y) = decide (1 / 2 ≤ p x) := fun _ ↦ rfl
    simp_rw [hg_eval]
    by_cases hx : 1 / 2 ≤ p x
    · rw [decide_eq_true hx, ← boolDist_eq_cubeExpect_ne (fun y ↦ f (Sum.elim x y)) (fun _ ↦ true),
        boolDist_const_true, min_eq_right (by linarith : 1 - p x ≤ p x)]
    · rw [decide_eq_false hx,
        ← boolDist_eq_cubeExpect_ne (fun y ↦ f (Sum.elim x y)) (fun _ ↦ false),
        boolDist_const_false, min_eq_left (by linarith : p x ≤ 1 - p x)]
  · refine le_monoDist_iff.mpr fun g hg ↦ ?_
    rw [boolDist_eq_cubeExpect_ne, cubeExpect_sum_elim]
    refine cubeExpect_mono fun x ↦ ?_; rw [← boolDist_eq_cubeExpect_ne]
    exact min_le_boolDist_of_antitone_of_monotone (hanti x) fun y₁ y₂ hy ↦
      hg (Sum.forall.mpr ⟨fun _ ↦ le_rfl, fun j ↦ hy j⟩)
/-- Lower bound in the Khot–Minzer–Safra bipartite variance sandwich:
$\mathbb{E}_{x \in \Omega_{\iota_1}}[\mathrm{Var}_{0, 1}(f(x, \cdot))] \le \varepsilon(f)$. -/
theorem cubeExpect_boolVar_le_monoDist_bipartite {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {f : Ω[ι₁ ⊕ ι₂] → Bool}
    (hmono : ∀ y : Ω[ι₂], Monotone (fun x : Ω[ι₁] ↦ f (Sum.elim x y)))
    (hanti : ∀ x : Ω[ι₁], Antitone (fun y : Ω[ι₂] ↦ f (Sum.elim x y))) :
    cubeExpect (fun x : Ω[ι₁] ↦ boolVar (fun y : Ω[ι₂] ↦ f (Sum.elim x y))) ≤ monoDist f := by
  rw [monoDist_bipartite_eq hmono hanti]; refine cubeExpect_mono fun x ↦ ?_
  rw [boolVar_eq_boolProb_mul_one_sub]
  exact mul_one_sub_le_min (boolProb_nonneg _) (boolProb_le_one _)
/-- Upper bound in the Khot–Minzer–Safra bipartite variance sandwich:
$\varepsilon(f) \le 2\,\mathbb{E}_{x \in \Omega_{\iota_1}}[\mathrm{Var}_{0, 1}(f(x, \cdot))]$. -/
theorem monoDist_bipartite_le_two_mul_cubeExpect_boolVar
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {f : Ω[ι₁ ⊕ ι₂] → Bool}
    (hmono : ∀ y : Ω[ι₂], Monotone (fun x : Ω[ι₁] ↦ f (Sum.elim x y)))
    (hanti : ∀ x : Ω[ι₁], Antitone (fun y : Ω[ι₂] ↦ f (Sum.elim x y))) :
    monoDist f ≤
      2 * cubeExpect (fun x : Ω[ι₁] ↦ boolVar (fun y : Ω[ι₂] ↦ f (Sum.elim x y))) := by
  rw [monoDist_bipartite_eq hmono hanti, ← cubeExpect_smul]; refine cubeExpect_mono fun x ↦ ?_
  rw [boolVar_eq_boolProb_mul_one_sub]
  exact min_le_two_mul_mul_one_sub (boolProb_nonneg _) (boolProb_le_one _)
/-- For any antitone Boolean function $f : \Omega_\iota \to \mathrm{Bool}$, the distance to
monotonicity equals $\min(p(f), 1 - p(f))$. -/
theorem _root_.Antitone.monoDist_eq_min_boolProb {ι : Type*} [Fintype ι] {f : Ω[ι] → Bool}
    (hf : Antitone f) : monoDist f = min (boolProb f) (1 - boolProb f) := by
  let e : Empty ⊕ ι ≃ ι := Equiv.emptySum Empty ι
  have hsum : ∀ (x : Ω[Empty]) (y : Ω[ι]), cubeCongr e (Sum.elim x y) = y := fun _ _ ↦ by
    ext j; rfl
  have hmono : ∀ y : Ω[ι],
      Monotone (fun x : Ω[Empty] ↦ f (cubeCongr e (Sum.elim x y))) := fun y x₁ x₂ _ ↦ by
    dsimp only; rw [hsum, hsum]
  have hanti : ∀ x : Ω[Empty],
      Antitone (fun y : Ω[ι] ↦ f (cubeCongr e (Sum.elim x y))) := fun x ↦ by
    simpa only [hsum] using hf
  rw [← monoDist_comp_cubeCongr e f, monoDist_bipartite_eq hmono hanti]
  simp only [hsum, cubeExpect_const]
/-- For any antitone Boolean function $f : \Omega_\iota \to \mathrm{Bool}$,
$\mathrm{Var}_{0, 1}(f) \le \varepsilon(f)$. -/
theorem _root_.Antitone.boolVar_le_monoDist {ι : Type*} [Fintype ι] {f : Ω[ι] → Bool}
    (hf : Antitone f) : boolVar f ≤ monoDist f := by
  rw [hf.monoDist_eq_min_boolProb, boolVar_eq_boolProb_mul_one_sub]
  exact mul_one_sub_le_min (boolProb_nonneg f) (boolProb_le_one f)
/-- For any antitone Boolean function $f : \Omega_\iota \to \mathrm{Bool}$,
$\varepsilon(f) \le 2\,\mathrm{Var}_{0, 1}(f)$. -/
theorem _root_.Antitone.monoDist_le_two_mul_boolVar {ι : Type*} [Fintype ι] {f : Ω[ι] → Bool}
    (hf : Antitone f) : monoDist f ≤ 2 * boolVar f := by
  rw [hf.monoDist_eq_min_boolProb, boolVar_eq_boolProb_mul_one_sub]
  exact min_le_two_mul_mul_one_sub (boolProb_nonneg f) (boolProb_le_one f)
end BipartiteDistance

/-! ### Base Cases, Optimal Constant Bounds, and Hypothesis-Sharpness Witnesses -/

section EldanGrossSharpness
private lemma card_eq_one_and_values_of_card_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Ω[ι] → Bool} (hcard : Fintype.card ι ≤ 1) (hvar : 0 < boolVar f) :
    Fintype.card ι = 1 ∧ boolVar f = 1 / 4 ∧ (∑ i : ι, boolCoordInf i f ^ 2) = 1 ∧
      cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ)) = 1 := by
  obtain ⟨x₁, x₂, hne⟩ := boolVar_pos_iff_exists_ne.mp hvar
  have hcard_pos : 0 < Fintype.card ι := by
    by_contra h0
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    exact hne (congr_arg f (funext fun i ↦ hempty.elim i))
  have hc1 : Fintype.card ι = 1 := le_antisymm hcard hcard_pos
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hc1
  have hx_eq : ∀ x : Ω[ι], x = fun _ ↦ x i₀ := fun x ↦ funext fun j ↦ congr_arg x (hi₀ j)
  have hf_ne_const : f (fun _ ↦ false) ≠ f (fun _ ↦ true) := fun heq ↦ hne (by
    rw [hx_eq x₁, hx_eq x₂]; cases x₁ i₀ <;> cases x₂ i₀ <;> simp [heq])
  have hflip_const : ∀ x : Ω[ι], f x ≠ f (flipCoord i₀ x) := fun x ↦ by
    have hx1 : flipCoord i₀ x = fun _ ↦ !(x i₀) := funext fun j ↦ by rw [hi₀ j, flipCoord_same]
    conv_lhs => rw [hx_eq x]
    rw [hx1]; cases x i₀ <;> [exact hf_ne_const; exact hf_ne_const.symm]
  have hinf0 : boolCoordInf i₀ f = 1 := by
    rw [boolCoordInf_eq_cubeExpect_ne]
    simp only [hflip_const, ne_eq, not_false_eq_true, ↓reduceIte, cubeExpect_const]
  have hsum_inf : (∑ i : ι, boolCoordInf i f ^ 2) = 1 := by
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (hi₀ j) hj)
      (fun hm ↦ absurd (Finset.mem_univ i₀) hm), hinf0, one_pow]
  have hsens : ∀ x : Ω[ι], pointwiseSensitivity f x = 1 := fun x ↦ by
    have hset : sensitiveCoords f x = {i₀} := by
      ext j; rw [hi₀ j, Finset.mem_singleton, mem_sensitiveCoords_iff]; simp [hflip_const x]
    rw [pointwiseSensitivity_def, hset, Finset.card_singleton]
  have hprob : boolProb f = 1 / 2 := by
    rw [boolProb_def, cubeExpect_split_coord i₀]
    have hu : ∀ (x : Ω[ι]) (b : Bool), Function.update x i₀ b = fun _ ↦ b := fun x b ↦ by
      ext j; rw [hi₀ j, Function.update_self]
    simp_rw [update_congr_dec_bool, hu]
    cases h0 : f (fun _ ↦ false) <;> cases h1 : f (fun _ ↦ true)
    · exact False.elim (hf_ne_const (by rw [h0, h1]))
    · norm_num [cubeExpect_const]
    · norm_num [cubeExpect_const]
    · exact False.elim (hf_ne_const (by rw [h0, h1]))
  exact ⟨hc1, by rw [boolVar_eq_boolProb_mul_one_sub, hprob]; norm_num, hsum_inf, by simp [hsens]⟩
/-- **Low-Dimensional Eldan–Gross Equality and Validity**: for $|\iota| \le 1$ and every
non-constant $f : \Omega_\iota \to \mathrm{Bool}$, the Eldan–Gross bound holds with equality at
$c = 4 / \sqrt{\log(2 + e)}$. -/
theorem eldan_gross_of_card_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Ω[ι] → Bool}
    (hcard : Fintype.card ι ≤ 1) (hvar : 0 < boolVar f) :
    (4 / Real.sqrt (Real.log (2 + Real.exp 1))) * boolVar f *
        Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : ι, boolCoordInf i f ^ 2)) =
      cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ)) ∧
      (4 / Real.sqrt (Real.log (2 + Real.exp 1))) * boolVar f *
        Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : ι, boolCoordInf i f ^ 2)) ≤
      cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ)) := by
  obtain ⟨-, hvar_eq, hsum_eq, hsens_eq⟩ := card_eq_one_and_values_of_card_le_one hcard hvar
  have hsqrt_ne : Real.sqrt (Real.log (2 + Real.exp 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.log_pos (by linarith [Real.exp_pos 1]))).ne'
  have heq : (4 / Real.sqrt (Real.log (2 + Real.exp 1))) * boolVar f *
      Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : ι, boolCoordInf i f ^ 2)) =
      cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ)) := by
    rw [hvar_eq, hsum_eq, hsens_eq, div_one]; field_simp [hsqrt_ne]
  exact ⟨heq, heq.le⟩
/-- **Optimal Constant Upper Bound for Eldan–Gross**: any universal constant $c \in \mathbb{R}$
valid across all $n \in \mathbb{N}$ and non-constant $f : \Omega_{\mathrm{Fin}\,n} \to
\mathrm{Bool}$ satisfies $c \le 4 / \sqrt{\log(2 + e)}$. -/
theorem eldan_gross_const_le {c : ℝ}
    (hc : ∀ (n : ℕ) (f : Ω[Fin n] → Bool), 0 < boolVar f →
      c * boolVar f *
        Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : Fin n, boolCoordInf i f ^ 2)) ≤
      cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ))) :
    c ≤ 4 / Real.sqrt (Real.log (2 + Real.exp 1)) := by
  let f : Ω[Fin 1] → Bool := fun x ↦ x 0
  have hvar : 0 < boolVar f :=
    boolVar_pos_iff_exists_ne.mpr ⟨fun _ ↦ false, fun _ ↦ true, by decide⟩
  obtain ⟨-, hvar_eq, hsum_eq, hsens_eq⟩ :=
    card_eq_one_and_values_of_card_le_one (by simp : Fintype.card (Fin 1) ≤ 1) hvar
  have h1 := hc 1 f hvar
  rw [hvar_eq, hsum_eq, hsens_eq, div_one] at h1
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (Real.log_pos (by linarith [Real.exp_pos 1])))]
  linarith
/-- No constant $c > 4 / \sqrt{\log(2 + e)}$ can satisfy the Eldan–Gross inequality for all
$(n : \mathbb{N})$ and non-constant $f : \Omega_{\mathrm{Fin}\,n} \to \mathrm{Bool}$. -/
theorem not_forall_eldan_gross_of_gt {c : ℝ} (hc : 4 / Real.sqrt (Real.log (2 + Real.exp 1)) < c) :
    ¬ ∀ (n : ℕ) (f : Ω[Fin n] → Bool), 0 < boolVar f →
      c * boolVar f *
        Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : Fin n, boolCoordInf i f ^ 2)) ≤
      cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ)) :=
  fun hall ↦ not_le_of_gt hc (eldan_gross_const_le hall)
/-- Single-point real spike function $g_n(x) := (\sqrt{2})^n\,\mathbf{1}_{x = 0}$ on
$\Omega_{\mathrm{Fin}\,n}$. -/
def spikeWitness (n : ℕ) (x : Ω[Fin n]) : ℝ :=
  by classical exact if x = (fun _ ↦ false) then (Real.sqrt 2) ^ n else 0
lemma spikeWitness_def (n : ℕ) (x : Ω[Fin n]) :
    spikeWitness n x =
      (by classical exact if x = (fun _ ↦ false) then (Real.sqrt 2) ^ n else 0) := rfl
/-- Exact variance $\mathrm{Var}(g_n) = 1 - 2^{-n}$ of `BooleanFunction.spikeWitness`. -/
theorem cubeVar_spikeWitness (n : ℕ) : cubeVar (spikeWitness n) = 1 - 1 / (2 : ℝ) ^ n := by
  classical
  let z₀ : Ω[Fin n] := fun _ ↦ false
  have hsq2 : ((Real.sqrt 2) ^ n) ^ 2 = (2 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt zero_le_two]
  have hexp1 : cubeExpect (spikeWitness n) = (Real.sqrt 2) ^ n / (2 : ℝ) ^ n := by
    rw [cubeExpect_def, univ_boolCube_eq_pi, Fintype.card_fin,
      Finset.sum_eq_single z₀ (fun x _ hx ↦ by simp [spikeWitness_def, z₀, hx])
        (fun hm ↦ absurd (@Finset.mem_univ _ Pi.instFintype z₀) hm)]
    simp [spikeWitness_def, z₀]
  have hexp2 : cubeExpect (fun x ↦ (spikeWitness n x) ^ 2) = 1 := by
    rw [cubeExpect_def, univ_boolCube_eq_pi, Fintype.card_fin,
      Finset.sum_eq_single z₀ (fun x _ hx ↦ by simp [spikeWitness_def, z₀, hx])
        (fun hm ↦ absurd (@Finset.mem_univ _ Pi.instFintype z₀) hm)]
    simp only [spikeWitness_def, z₀, ↓reduceIte, hsq2]; exact div_self (by positivity)
  rw [cubeVar_eq_sub, hexp2, hexp1, div_pow, hsq2]
  have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2pos]
/-- For every $n \ge 1$, `BooleanFunction.spikeWitness` has variance at least $1 / 2$. -/
theorem one_half_le_cubeVar_spikeWitness {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ≤ cubeVar (spikeWitness n) := by
  rw [cubeVar_spikeWitness]
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ one_le_two hn
  linarith [one_div_le_one_div_of_le zero_lt_two hpow]
/-- Exact expected square-root sensitivity
$\mathbb{E}_x[\sqrt{\mathrm{sens}_{g_n}(x)}] = (n + \sqrt{n}) / 2^n$ of
`BooleanFunction.spikeWitness`. -/
theorem cubeExpect_sqrt_pointwiseSensitivity_spikeWitness (n : ℕ) :
    cubeExpect (fun x ↦
      Real.sqrt (by classical exact (pointwiseSensitivity (spikeWitness n) x : ℝ))) =
      ((n : ℝ) + Real.sqrt (n : ℝ)) / (2 : ℝ) ^ n := by
  classical
  let z₀ : Ω[Fin n] := fun _ ↦ false
  have hc_ne : (Real.sqrt 2) ^ n ≠ 0 := by positivity
  have hval : ∀ x : Ω[Fin n], spikeWitness n x = if x = z₀ then (Real.sqrt 2) ^ n else 0 :=
    fun x ↦ by simp [spikeWitness_def, z₀]
  have hsens_z0 :
      (@pointwiseSensitivity (Fin n) _ _ ℝ (Classical.decEq ℝ) (spikeWitness n) z₀) = n := by
    rw [pointwiseSensitivity_def]
    have huniv : (@sensitiveCoords (Fin n) _ _ ℝ (Classical.decEq ℝ) (spikeWitness n) z₀) =
        Finset.univ := by
      ext i; rw [mem_sensitiveCoords_iff]
      have hne0 : flipCoord i z₀ ≠ z₀ := fun h ↦ by simpa [z₀] using congr_fun h i
      simp [hval, hne0, hc_ne]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hinj : Function.Injective (fun j : Fin n ↦ flipCoord j z₀) := fun j₁ j₂ h12 ↦ by
    by_contra hne; simpa [z₀, flipCoord_of_ne z₀ hne] using congr_fun h12 j₁
  have hsens_wt1 : ∀ j : Fin n,
      (@pointwiseSensitivity (Fin n) _ _ ℝ (Classical.decEq ℝ)
        (spikeWitness n) (flipCoord j z₀)) = 1 := fun j ↦ by
    rw [pointwiseSensitivity_def]
    have hsing : (@sensitiveCoords (Fin n) _ _ ℝ (Classical.decEq ℝ)
        (spikeWitness n) (flipCoord j z₀)) = {j} := by
      ext i; rw [mem_sensitiveCoords_iff, Finset.mem_singleton]
      have hxz0 : flipCoord j z₀ ≠ z₀ := fun h ↦ by simpa [z₀] using congr_fun h j
      simp only [hval (flipCoord j z₀), hxz0, ↓reduceIte, hval (flipCoord i (flipCoord j z₀))]
      by_cases hij : i = j
      · subst hij; simp [hc_ne.symm]
      · have hne0 : flipCoord i (flipCoord j z₀) ≠ z₀ := fun h ↦ by
          have heq := congr_arg (flipCoord i) h
          rw [flipCoord_flipCoord] at heq; exact hij (hinj heq).symm
        simp [hne0, hij]
    rw [hsing, Finset.card_singleton]
  have hsens_other : ∀ x : Ω[Fin n], x ≠ z₀ → (∀ j : Fin n, x ≠ flipCoord j z₀) →
      (@pointwiseSensitivity (Fin n) _ _ ℝ (Classical.decEq ℝ) (spikeWitness n) x) = 0 := by
    intro x hx0 hxj
    rw [pointwiseSensitivity_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi; rw [mem_sensitiveCoords_iff] at hi
    have hfl : flipCoord i x ≠ z₀ := fun h ↦ by
      have heq := congr_arg (flipCoord i) h; rw [flipCoord_flipCoord] at heq; exact hxj i heq
    simp [hval, hx0, hfl] at hi
  let S₁ : Finset Ω[Fin n] := (@Finset.univ (Fin n) _).map ⟨fun j ↦ flipCoord j z₀, hinj⟩
  have hz0_notMem : z₀ ∉ S₁ := by
    simp only [S₁, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rintro ⟨j, hj⟩; simpa [z₀] using congr_fun hj j
  rw [cubeExpect_def, univ_boolCube_eq_pi, Fintype.card_fin]
  have hsub : insert z₀ S₁ ⊆ (@Finset.univ Ω[Fin n] Pi.instFintype) :=
    fun x _ ↦ @Finset.mem_univ _ Pi.instFintype x
  have hsum : (∑ x ∈ (@Finset.univ Ω[Fin n] Pi.instFintype),
      Real.sqrt (@Nat.cast ℝ _ (@pointwiseSensitivity (Fin n) _ _ ℝ (Classical.decEq ℝ)
        (spikeWitness n) x))) = (n : ℝ) + Real.sqrt (n : ℝ) := by
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert hz0_notMem, hsens_z0, Finset.sum_map]; simp [hsens_wt1, add_comm]
    · intro x _ hnot; rw [Finset.mem_insert, not_or] at hnot
      have hno_j : ∀ j : Fin n, x ≠ flipCoord j z₀ := fun j hj ↦
        hnot.2 (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, hj.symm⟩)
      simp [hsens_other x hnot.1 hno_j]
  exact congr_arg (· / (2 : ℝ) ^ n) hsum
private lemma sq_le_two_pow_of_four_le {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hstep : (4 + (k + 1)) ^ 2 ≤ 2 * (4 + k) ^ 2 := by
      have hk : (4 + (k + 1)) ^ 2 + (k ^ 2 + 6 * k + 7) = 2 * (4 + k) ^ 2 := by ring
      omega
    calc (4 + (k + 1)) ^ 2 ≤ 2 * (4 + k) ^ 2 := hstep
      _ ≤ 2 * 2 ^ (4 + k) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (4 + (k + 1)) := by rw [← pow_succ', Nat.add_assoc]
private lemma add_sqrt_div_two_pow_le_two_div {n : ℕ} (hn : 4 ≤ n) :
    ((n : ℝ) + Real.sqrt (n : ℝ)) / (2 : ℝ) ^ n ≤ 2 / (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith : (n : ℝ) ≤ (n : ℝ) ^ 2)).trans_eq (Real.sqrt_sq hn_pos.le)
  have hpow : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by exact_mod_cast sq_le_two_pow_of_four_le hn
  calc ((n : ℝ) + Real.sqrt (n : ℝ)) / (2 : ℝ) ^ n
      ≤ (2 * (n : ℝ)) / (2 : ℝ) ^ n := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (2 * (n : ℝ)) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn_pos) hpow
    _ = 2 / (n : ℝ) := by field_simp [hn_pos.ne']
/-- The expected square-root sensitivity $(n + \sqrt{n}) / 2^n$ of
`BooleanFunction.spikeWitness` tends to $0$ as $n \to \infty$. -/
theorem tendsto_cubeExpect_sqrt_pointwiseSensitivity_spikeWitness :
    Filter.Tendsto
      (fun n : ℕ ↦ cubeExpect (fun x ↦
        Real.sqrt (by classical exact (pointwiseSensitivity (spikeWitness n) x : ℝ))))
      Filter.atTop (nhds 0) := by
  simp_rw [cubeExpect_sqrt_pointwiseSensitivity_spikeWitness]; rw [Metric.tendsto_atTop]
  intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨max 4 N, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_left 4 N).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hgt : 2 / ε < (n : ℝ) := hN.trans_le (by exact_mod_cast (le_max_right 4 N).trans hn)
  have h2n : 2 / (n : ℝ) < ε := (div_lt_iff₀ hn_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hgt])
  exact (add_sqrt_div_two_pow_le_two_div hn4).trans_lt h2n
/-- **Range-Constraint Sharpness for Talagrand / Eldan–Gross**: for every $c > 0$, there exist
$n \ge 1$ and $g : \Omega_{\mathrm{Fin}\,n} \to \mathbb{R}$ with
$\mathbb{E}_x[\sqrt{\mathrm{sens}_g(x)}] < c\,\mathrm{Var}(g)$. -/
theorem exists_real_cubeExpect_sqrt_pointwiseSensitivity_lt_mul_cubeVar {c : ℝ} (hc : 0 < c) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ g : Ω[Fin n] → ℝ,
      cubeExpect (fun x ↦ Real.sqrt (by classical exact (pointwiseSensitivity g x : ℝ))) <
        c * cubeVar g := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / c)
  let n : ℕ := max 4 N
  have hn4 : 4 ≤ n := le_max_left 4 N
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hgt : 4 / c < (n : ℝ) := hN.trans_le (by exact_mod_cast le_max_right 4 N)
  have hlt_half : 2 / (n : ℝ) < c * (1 / 2) :=
    (div_lt_iff₀ hn_pos).mpr (by linarith [(div_lt_iff₀ hc).mp hgt])
  refine ⟨n, hn1, spikeWitness n, ?_⟩
  rw [cubeExpect_sqrt_pointwiseSensitivity_spikeWitness]
  exact (add_sqrt_div_two_pow_le_two_div hn4).trans_lt
    (hlt_half.trans_le (mul_le_mul_of_nonneg_left (one_half_le_cubeVar_spikeWitness hn1) hc.le))
end EldanGrossSharpness

section DirectedTalagrandSharpness
private lemma boolProb_dictator {ι : Type*} [Fintype ι] (i₀ : ι) :
    boolProb (fun x : Ω[ι] ↦ x i₀) = 1 / 2 := by
  rw [boolProb_def, cubeExpect_split_coord i₀]
  have hpt : (fun x : Ω[ι] ↦ by
      classical exact
        ((Function.update x i₀ false i₀).toReal + (Function.update x i₀ true i₀).toReal) / 2) =
      fun _ ↦ (1 / 2 : ℝ) := funext fun _ ↦ by classical simp
  rw [hpt, cubeExpect_const]
private lemma antitone_antiDictator {ι : Type*} (i₀ : ι) :
    Antitone (fun x : Ω[ι] ↦ !(x i₀)) := by
  intro x y hxy; dsimp only
  have hi := hxy i₀
  cases hxi : x i₀ <;> cases hyi : y i₀ <;> simp_all
private lemma negSensitiveCoords_antiDictator {ι : Type*} [Fintype ι] (i₀ : ι) (x : Ω[ι]) :
    negSensitiveCoords (fun y : Ω[ι] ↦ !(y i₀)) x = if x i₀ = false then {i₀} else ∅ := by
  classical
  ext j; rw [mem_negSensitiveCoords_iff_eq]
  by_cases hj : j = i₀
  · subst hj; cases hxj : x j <;> simp [hxj]
  · cases hxi : x i₀ <;> simp [hj, hxi, flipCoord_of_ne x (Ne.symm hj)]
/-- On any finite index type $\iota$ with $i_0 \in \iota$, the anti-dictatorship
$f(x) = \neg x_{i_0}$ has distance $1 / 2$ to monotonicity. -/
theorem monoDist_antiDictator {ι : Type*} [Fintype ι] (i₀ : ι) :
    monoDist (fun x : Ω[ι] ↦ !(x i₀)) = 1 / 2 := by
  rw [(antitone_antiDictator i₀).monoDist_eq_min_boolProb,
    boolProb_not (fun x : Ω[ι] ↦ x i₀), boolProb_dictator i₀]; norm_num
/-- On any finite index type $\iota$ with $i_0 \in \iota$, the anti-dictatorship
$f(x) = \neg x_{i_0}$ has negative coordinate influence $1$ at $i_0$. -/
theorem negCoordInf_antiDictator_same {ι : Type*} [Fintype ι] (i₀ : ι) :
    negCoordInf i₀ (fun x : Ω[ι] ↦ !(x i₀)) = 1 := by
  classical
  rw [negCoordInf_eq_two_mul_cubeExpect]
  have hpt : (fun x : Ω[ι] ↦
      if i₀ ∈ negSensitiveCoords (fun y : Ω[ι] ↦ !(y i₀)) x then (1 : ℝ) else 0) =
      fun x ↦ (!(x i₀)).toReal := funext fun x ↦ by
    rw [negSensitiveCoords_antiDictator]; cases x i₀ <;> simp
  rw [hpt, ← boolProb_def, boolProb_not (fun x : Ω[ι] ↦ x i₀), boolProb_dictator i₀]; norm_num
/-- On any finite index type $\iota$ with $i_0 \in \iota$, the anti-dictatorship
$f(x) = \neg x_{i_0}$ has expected square-root negative sensitivity $1 / 2$. -/
theorem cubeExpect_sqrt_negSensitivity_antiDictator {ι : Type*} [Fintype ι] (i₀ : ι) :
    cubeExpect (fun x : Ω[ι] ↦
      Real.sqrt (negSensitivity (fun y : Ω[ι] ↦ !(y i₀)) x : ℝ)) = 1 / 2 := by
  have hpt : (fun x : Ω[ι] ↦
      Real.sqrt (negSensitivity (fun y : Ω[ι] ↦ !(y i₀)) x : ℝ)) =
      fun x ↦ (!(x i₀)).toReal := funext fun x ↦ by
    rw [negSensitivity_def, negSensitiveCoords_antiDictator]; cases x i₀ <;> simp
  rw [hpt, ← boolProb_def, boolProb_not (fun x : Ω[ι] ↦ x i₀), boolProb_dictator i₀]; norm_num
/-- **Low-Dimensional Directed Talagrand Inequality with Constant $1$**: for $|\iota| \le 1$ and
every Boolean function $f : \Omega_\iota \to \mathrm{Bool}$,
$\varepsilon(f) \le \mathbb{E}_x[\sqrt{\mathrm{sens}^-_f(x)}]$. -/
theorem monoDist_le_cubeExpect_sqrt_negSensitivity_of_card_le_one {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι ≤ 1) (f : Ω[ι] → Bool) :
    monoDist f ≤ cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have hmono : Monotone f := fun x y _ ↦ by
      rw [show x = y from funext fun i ↦ hempty.elim i]
    rw [hmono.monoDist_eq_zero]; exact cubeExpect_nonneg fun _ ↦ Real.sqrt_nonneg _
  · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp (le_antisymm hcard hpos)
    have hx_eq : ∀ x : Ω[ι], x = fun _ ↦ x i₀ := fun x ↦ funext fun j ↦ congr_arg x (hi₀ j)
    by_cases hle : f (fun _ ↦ false) ≤ f (fun _ ↦ true)
    · have hmono : Monotone f := fun x y hxy ↦ by
        rw [hx_eq x, hx_eq y]; have hi := hxy i₀
        cases hxi : x i₀ <;> cases hyi : y i₀
        · exact le_rfl
        · exact hle
        · rw [hxi, hyi] at hi; exact False.elim ((by decide : ¬ (true ≤ false)) hi)
        · exact le_rfl
      rw [hmono.monoDist_eq_zero]; exact cubeExpect_nonneg fun _ ↦ Real.sqrt_nonneg _
    · have hf_anti : f = fun x : Ω[ι] ↦ !(x i₀) := funext fun x ↦ by
        rw [hx_eq x]
        cases hf0 : f (fun _ ↦ false) <;> cases hf1 : f (fun _ ↦ true)
        · exact False.elim (hle (by rw [hf0, hf1]))
        · exact False.elim (hle (by rw [hf0, hf1]; decide))
        · cases x i₀ <;> [exact hf0; exact hf1]
        · exact False.elim (hle (by rw [hf0, hf1]))
      rw [hf_anti, monoDist_antiDictator i₀, cubeExpect_sqrt_negSensitivity_antiDictator i₀]
/-- **Optimal Constant Upper Bound $c \le 1$ for Directed Talagrand**: on any nonempty finite
index type $\iota$, any constant $c \in \mathbb{R}$ satisfying
$c\,\varepsilon(f) \le \mathbb{E}_x[\sqrt{\mathrm{sens}^-_f(x)}]$ for all
$f : \Omega_\iota \to \mathrm{Bool}$ satisfies $c \le 1$. -/
theorem directed_talagrand_const_le_one {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ}
    (hc : ∀ f : Ω[ι] → Bool,
      c * monoDist f ≤ cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ))) : c ≤ 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h := hc (fun x ↦ !(x i₀))
  rw [monoDist_antiDictator i₀, cubeExpect_sqrt_negSensitivity_antiDictator i₀] at h; linarith
/-- No universal constant $c > 1$ can satisfy the directed Talagrand inequality across all
$(n : \mathbb{N})$ and $f : \Omega_{\mathrm{Fin}\,n} \to \mathrm{Bool}$. -/
theorem not_forall_directed_talagrand_of_one_lt {c : ℝ} (hc : 1 < c) :
    ¬ ∀ (n : ℕ) (f : Ω[Fin n] → Bool),
      c * monoDist f ≤ cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) :=
  fun hall ↦ not_le_of_gt hc (directed_talagrand_const_le_one (ι := Fin 1) (hall 1))
/-- **Variance vs. Distance-to-Monotonicity Sharpness**: on any finite index type $\iota$ with
$i_0 \in \iota$, the monotone dictatorship $d(x) = x_{i_0}$ has $\mathrm{Var}_{0, 1}(d) = 1 / 4$
while its pointwise negative sensitivity vanishes everywhere ($\mathrm{sens}^-_d(x) = 0$). -/
theorem boolVar_dictator_and_negSensitivity_eq_zero {ι : Type*} [Fintype ι] (i₀ : ι) :
    boolVar (fun x : Ω[ι] ↦ x i₀) = 1 / 4 ∧
      ∀ x : Ω[ι], negSensitivity (fun y : Ω[ι] ↦ y i₀) x = 0 := by
  have hmono : Monotone (fun y : Ω[ι] ↦ y i₀) := fun _ _ h ↦ h i₀
  refine ⟨?_, fun x ↦ hmono.negSensitivity_eq_zero x⟩
  rw [boolVar_eq_boolProb_mul_one_sub, boolProb_dictator i₀]; norm_num
/-- **Negative vs. Positive Orientation Sharpness**: on any finite index type $\iota$ with
$i_0 \in \iota$, the anti-dictatorship $a(x) = \neg x_{i_0}$ has $\varepsilon(a) = 1 / 2$ while
its upward positive sensitivity vanishes everywhere ($\mathrm{sens}^+_a(x) = 0$). -/
theorem monoDist_antiDictator_and_posSensitivity_eq_zero {ι : Type*} [Fintype ι] (i₀ : ι) :
    monoDist (fun x : Ω[ι] ↦ !(x i₀)) = 1 / 2 ∧
      ∀ x : Ω[ι], posSensitivity (fun y : Ω[ι] ↦ !(y i₀)) x = 0 :=
  ⟨monoDist_antiDictator i₀, fun x ↦ (antitone_antiDictator i₀).posSensitivity_eq_zero x⟩
end DirectedTalagrandSharpness

end
end BooleanFunction
