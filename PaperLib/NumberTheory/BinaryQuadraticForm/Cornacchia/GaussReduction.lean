module

public import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers

/-!
# Constructive Gauss Reduction and Principal-Form Primitive Representations

Every positive definite integral binary quadratic form $f = (a, b, c)$ of discriminant $-D < 0$ is
$\mathrm{SL}_2(\mathbb{Z})$-equivalent to a unique reduced form (`TauCeti.IsReducedForm`). This
module develops:

* constructive Gauss reduction (`gaussShiftExp`, `gaussStepMatrix`, `gaussStep`), strict
  lexicographic descent along `gaussComplexity` in $\mathbb{N} \times_{\mathrm{lex}} \mathbb{N}
  \times_{\mathrm{lex}} \mathbb{N}$, and the terminating reduction pair `gaussReducePair`
  (`gaussReduce`, `gaussReduceMatrix`);
* the form-reduction criterion for primitive representations $f_0(x, y) = m$ by the principal form
  `principalForm (-D)`, explicit coordinate extraction, and the class-number-one prime corollary
  (including specialization to `TauCeti.heegnerDiscriminants`).

## Main declarations

- `TauCeti.BinaryQuadraticForm.gaussShiftExp`, `TauCeti.BinaryQuadraticForm.gaussStepMatrix`,
  `TauCeti.BinaryQuadraticForm.gaussStep`, `TauCeti.BinaryQuadraticForm.gaussComplexity`
- `TauCeti.BinaryQuadraticForm.gaussReducePair`, `TauCeti.BinaryQuadraticForm.gaussReduce`,
  `TauCeti.BinaryQuadraticForm.gaussReduceMatrix`,
  `TauCeti.BinaryQuadraticForm.exists_smul_eq_iff_gaussReduce_eq`
- `TauCeti.BinaryQuadraticForm.exists_isCoprime_eval_principalForm_eq_iff`,
  `TauCeti.BinaryQuadraticForm.isCoprime_and_eval_principalForm_of_gaussReduce_eq`,
  `TauCeti.BinaryQuadraticForm.exists_eval_principalForm_eq_prime_iff_of_card_eq_one`,
  `TauCeti.BinaryQuadraticForm.exists_eval_principalForm_eq_prime_iff_of_mem_heegnerDiscriminants`

## References

* Wolfdieter Lang, *On Positive Integer Descartes-Steiner Curvature Quintuplets*,
  arXiv:2503.08631 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset MulAction
open scoped MatrixGroups

private lemma exists_nat_emod (a : ℤ) {n : ℕ} (hn : 0 < n) :
    ∃ (k : ℤ) (r : ℕ), r < n ∧ (n : ℤ) * k + r = a := by
  have hn_pos : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨a / n, (a % n).natAbs, ?_, ?_⟩
  · have := Int.emod_nonneg a hn_pos.ne'
    have := Int.emod_lt_of_pos a hn_pos
    omega
  · rw [Int.natAbs_of_nonneg (Int.emod_nonneg a hn_pos.ne')]
    exact Int.mul_ediv_add_emod a n

namespace TauCeti.BinaryQuadraticForm

/-! ### Constructive Gauss Reduction Step and Complexity Descent -/

section GaussStep

/-- Centered Gauss translation exponent $\kappa(f) = \lfloor (b + a - 1) / (2 a) \rfloor$ for
$a > 0$, extended by $0$ when $a \le 0$. -/
def gaussShiftExp (f : BinaryQuadraticForm ℤ) : ℤ :=
  if 0 < f.a then (f.b + f.a - 1) / (2 * f.a) else 0

/-- Definitional formula for `gaussShiftExp`. -/
theorem gaussShiftExp_def (f : BinaryQuadraticForm ℤ) :
    f.gaussShiftExp = if 0 < f.a then (f.b + f.a - 1) / (2 * f.a) else 0 := by rw [gaussShiftExp]

/-- When `0 < f.a`, `f.gaussShiftExp` equals `(f.b + f.a - 1) / (2 * f.a)`. -/
@[simp, grind =] theorem gaussShiftExp_of_a_pos {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) :
    f.gaussShiftExp = (f.b + f.a - 1) / (2 * f.a) := by rw [gaussShiftExp, ite_eq_left ha]

/-- When `f.a ≤ 0`, `f.gaussShiftExp` equals `0`. -/
@[simp, grind =] theorem gaussShiftExp_of_a_nonpos {f : BinaryQuadraticForm ℤ} (ha : f.a ≤ 0) :
    f.gaussShiftExp = 0 := by rw [gaussShiftExp, ite_eq_right (not_lt.mpr ha)]

/-- The centered Gauss translation exponent of the zero form is `0`. -/
@[grind =] theorem gaussShiftExp_zero :
    (0 : BinaryQuadraticForm ℤ).gaussShiftExp = 0 := by simp

/-- Transition matrix $\mu_{\mathrm{G}}(f) \in \mathrm{SL}_2(\mathbb{Z})$ of one constructive Gauss
reduction step: $S$ when $a > 0$ and ($c < a$ or ($a = c$ and $b < 0$)), and $T^{\kappa(f)}$
otherwise. -/
def gaussStepMatrix (f : BinaryQuadraticForm ℤ) : SL(2, ℤ) :=
  if 0 < f.a ∧ (f.c < f.a ∨ (f.a = f.c ∧ f.b < 0)) then ModularGroup.S
  else ModularGroup.T ^ f.gaussShiftExp

/-- Definitional formula for `gaussStepMatrix`. -/
theorem gaussStepMatrix_def (f : BinaryQuadraticForm ℤ) :
    f.gaussStepMatrix =
      if 0 < f.a ∧ (f.c < f.a ∨ (f.a = f.c ∧ f.b < 0)) then ModularGroup.S
      else ModularGroup.T ^ f.gaussShiftExp := by rw [gaussStepMatrix]

/-- On the inversion branch (`0 < f.a` and `f.c < f.a ∨ (f.a = f.c ∧ f.b < 0)`), `gaussStepMatrix`
equals `ModularGroup.S`. -/
@[simp] theorem gaussStepMatrix_of_inv {f : BinaryQuadraticForm ℤ}
    (ha : 0 < f.a) (h : f.c < f.a ∨ (f.a = f.c ∧ f.b < 0)) :
    f.gaussStepMatrix = ModularGroup.S := ite_eq_left ⟨ha, h⟩

/-- Outside the inversion branch, `gaussStepMatrix` equals `ModularGroup.T ^ f.gaussShiftExp`. -/
@[simp] theorem gaussStepMatrix_of_not_inv {f : BinaryQuadraticForm ℤ}
    (h : ¬ (0 < f.a ∧ (f.c < f.a ∨ (f.a = f.c ∧ f.b < 0)))) :
    f.gaussStepMatrix = ModularGroup.T ^ f.gaussShiftExp := ite_eq_right h

/-- Constructive Gauss reduction step $\rho_{\mathrm{G}}(f) = \mu_{\mathrm{G}}(f) \cdot f$. -/
def gaussStep (f : BinaryQuadraticForm ℤ) : BinaryQuadraticForm ℤ := f.gaussStepMatrix • f

/-- Definitional formula for `gaussStep`. -/
theorem gaussStep_def (f : BinaryQuadraticForm ℤ) :
    f.gaussStep = f.gaussStepMatrix • f := by rw [gaussStep]

/-- One Gauss reduction step preserves the discriminant of `f`. -/
@[simp, grind =] theorem discrim_gaussStep (f : BinaryQuadraticForm ℤ) :
    f.gaussStep.discrim = f.discrim := discrim_smul _ f

/-- One Gauss reduction step preserves the content of `f`. -/
@[simp, grind =] theorem content_gaussStep (f : BinaryQuadraticForm ℤ) :
    f.gaussStep.content = f.content := content_smul f _

/-- One Gauss reduction step preserves primitivity of `f`. -/
@[simp, grind =] theorem isPrimitive_gaussStep_iff (f : BinaryQuadraticForm ℤ) :
    f.gaussStep.IsPrimitive ↔ f.IsPrimitive := isPrimitive_smul_iff f _

/-- The Gauss reduction step preserves membership in `posDef D`. -/
theorem gaussStep_mem_posDef {D : ℕ} [NeZero D] {f : BinaryQuadraticForm ℤ} (hf : f ∈ posDef D) :
    f.gaussStep ∈ posDef D := (posDef D).smul_mem f.gaussStepMatrix hf

private lemma c_pos_of_a_pos_of_discrim_lt_zero {f : BinaryQuadraticForm ℤ}
    (ha : 0 < f.a) (hd : f.discrim < 0) : 0 < f.c := by
  rw [discrim_def, _root_.discrim] at hd
  nlinarith [sq_nonneg f.b]

/-- For a positive definite integral binary quadratic form (`0 < f.a` and `f.discrim < 0`), one
Gauss reduction step preserves positivity of the leading coefficient. -/
theorem gaussStep_a_pos {f : BinaryQuadraticForm ℤ}
    (ha : 0 < f.a) (hd : f.discrim < 0) : 0 < f.gaussStep.a := by
  rw [gaussStep_def, gaussStepMatrix_def]
  split_ifs with h
  · rw [S_smul]; exact c_pos_of_a_pos_of_discrim_lt_zero ha hd
  · rw [T_zpow_smul]; exact ha

/-- Lexicographic complexity triple
$\bigl(|a|,\, \mathbf{1}_{\neg(-a < b \le a)},\, \mathbf{1}_{b < 0}\bigr) \in
\mathbb{N} \times_{\mathrm{lex}} \mathbb{N} \times_{\mathrm{lex}} \mathbb{N}$ governing termination
of constructive Gauss reduction on positive definite forms. -/
def gaussComplexity (f : BinaryQuadraticForm ℤ) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (f.a.natAbs, toLex (if -f.a < f.b ∧ f.b ≤ f.a then 0 else 1, if 0 ≤ f.b then 0 else 1))

/-- Definitional formula for `gaussComplexity`. -/
theorem gaussComplexity_def (f : BinaryQuadraticForm ℤ) :
    f.gaussComplexity = toLex (f.a.natAbs,
      toLex (if -f.a < f.b ∧ f.b ≤ f.a then 0 else 1, if 0 ≤ f.b then 0 else 1)) := by
  rw [gaussComplexity]

/-- A reduced form with positive leading coefficient has centered translation exponent zero. -/
theorem gaussShiftExp_eq_zero_of_isReducedForm {f : BinaryQuadraticForm ℤ}
    (ha : 0 < f.a) (hf : IsReducedForm f) : f.gaussShiftExp = 0 := by
  obtain ⟨hb, -, hbd⟩ := isReducedForm_iff.mp hf
  rw [abs_le] at hb
  have hba : -f.a < f.b := by
    rcases eq_or_lt_of_le hb.1 with heq | hlt
    · exfalso
      have := hbd (Or.inl (by rw [← heq, abs_neg, abs_of_pos ha]))
      omega
    · exact hlt
  rw [gaussShiftExp_of_a_pos ha]
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

/-- A reduced form with positive leading coefficient has trivial Gauss step matrix `1`. -/
theorem gaussStepMatrix_eq_one_of_isReducedForm {f : BinaryQuadraticForm ℤ}
    (ha : 0 < f.a) (hf : IsReducedForm f) : f.gaussStepMatrix = 1 := by
  obtain ⟨-, hac, hbd⟩ := isReducedForm_iff.mp hf
  have hnotS : ¬ (0 < f.a ∧ (f.c < f.a ∨ (f.a = f.c ∧ f.b < 0))) := by
    rintro ⟨-, hca | ⟨heq, hb0⟩⟩
    · omega
    · have := hbd (Or.inr heq); omega
  rw [gaussStepMatrix_of_not_inv hnotS, gaussShiftExp_eq_zero_of_isReducedForm ha hf, zpow_zero]

/-- If $f$ has $a > 0$, $\mathrm{disc}(f) < 0$, and $f$ is not reduced, then `gaussComplexity`
strictly decreases in $\mathbb{N} \times_{\mathrm{lex}} \mathbb{N} \times_{\mathrm{lex}} \mathbb{N}$
from $f$ to `f.gaussStep`. -/
theorem gaussComplexity_gaussStep_lt {f : BinaryQuadraticForm ℤ}
    (ha : 0 < f.a) (hd : f.discrim < 0) (hnr : ¬ IsReducedForm f) :
    f.gaussStep.gaussComplexity < f.gaussComplexity := by
  have hc : 0 < f.c := c_pos_of_a_pos_of_discrim_lt_zero ha hd
  rw [gaussStep_def, gaussStepMatrix_def]
  split_ifs with hS
  · rw [S_smul]
    rcases hS.2 with hca | ⟨hac, hb0⟩
    · rw [gaussComplexity_def, gaussComplexity_def, Prod.Lex.lt_iff]
      left; dsimp only [ofLex_toLex]; omega
    · rw [gaussComplexity_def, gaussComplexity_def, Prod.Lex.lt_iff]
      right
      refine ⟨by dsimp only [ofLex_toLex]; omega, ?_⟩
      rw [Prod.Lex.lt_iff]; dsimp only [ofLex_toLex]
      by_cases hba : f.b = -f.a
      · left; rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
      · by_cases hmid : -f.a < f.b
        · right; refine ⟨?_, ?_⟩
          · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
        · right; refine ⟨?_, ?_⟩
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
  · rw [T_zpow_smul]
    have hac : f.a ≤ f.c := by omega
    have hacb : f.a = f.c → 0 ≤ f.b := fun heq ↦ by omega
    have hk : f.gaussShiftExp = (f.b + f.a - 1) / (2 * f.a) := gaussShiftExp_of_a_pos ha
    have hrem0 : 0 ≤ (f.b + f.a - 1) % (2 * f.a) := Int.emod_nonneg _ (by omega)
    have hrem1 : (f.b + f.a - 1) % (2 * f.a) < 2 * f.a := by
      simpa [abs_of_pos (by omega : 0 < 2 * f.a)] using
        Int.emod_lt_abs (f.b + f.a - 1) (by omega : 2 * f.a ≠ 0)
    have hdiv := Int.mul_ediv_add_emod (f.b + f.a - 1) (2 * f.a)
    have hb' : -f.a < f.b - 2 * f.a * f.gaussShiftExp ∧
        f.b - 2 * f.a * f.gaussShiftExp ≤ f.a := by rw [hk]; omega
    have hnotmid : ¬ (-f.a < f.b ∧ f.b ≤ f.a) := by
      intro hmid; apply hnr; rw [isReducedForm_iff, abs_le]
      refine ⟨⟨by omega, hmid.2⟩, hac, ?_⟩
      rintro (habs | heq)
      · rw [abs_eq (by omega)] at habs; omega
      · exact hacb heq
    rw [gaussComplexity_def, gaussComplexity_def, Prod.Lex.lt_iff]
    right; refine ⟨rfl, ?_⟩
    rw [Prod.Lex.lt_iff]; left; dsimp only [ofLex_toLex]
    rw [ite_eq_left hb', ite_eq_right hnotmid]; omega

/-- For an integral binary quadratic form with $a > 0$ and $\mathrm{disc}(f) < 0$, `f.gaussStep = f`
holds if and only if $f$ is reduced. -/
theorem gaussStep_eq_self_iff {f : BinaryQuadraticForm ℤ}
    (ha : 0 < f.a) (hd : f.discrim < 0) :
    f.gaussStep = f ↔ IsReducedForm f := by
  refine ⟨fun heq ↦ ?_, fun hf ↦ ?_⟩
  · by_contra hnr
    exact lt_irrefl _ (heq ▸ gaussComplexity_gaussStep_lt ha hd hnr)
  · rw [gaussStep_def, gaussStepMatrix_eq_one_of_isReducedForm ha hf, one_smul]

end GaussStep

/-! ### Terminating Gauss Reduction Pair and Orbit Invariance -/

section GaussReduce

/-- Terminating Gauss reduction pair $(\mathrm{red}(f), \gamma_{\mathrm{red}}(f)) \in
\mathrm{BinaryQuadraticForm}\,\mathbb{Z} \times \mathrm{SL}_2(\mathbb{Z})$ obtained by iterating
`gaussStep` along `gaussComplexity` when $a > 0$ and $\mathrm{disc}(f) < 0$, and returning $(f, 1)$
outside that domain or once $f$ is reduced. -/
def gaussReducePair (f : BinaryQuadraticForm ℤ) : BinaryQuadraticForm ℤ × SL(2, ℤ) :=
  if 0 < f.a ∧ f.discrim < 0 then
    if IsReducedForm f then (f, 1)
    else
      let p := gaussReducePair f.gaussStep
      (p.1, p.2 * f.gaussStepMatrix)
  else (f, 1)
termination_by f.gaussComplexity
decreasing_by
  rename_i h hr
  exact gaussComplexity_gaussStep_lt h.1 h.2 hr

/-- Terminating Gauss reduced representative $\mathrm{red}(f)$ of an integral binary quadratic form
$f$. -/
def gaussReduce (f : BinaryQuadraticForm ℤ) : BinaryQuadraticForm ℤ := (gaussReducePair f).1

/-- Transition matrix $\gamma_{\mathrm{red}}(f) \in \mathrm{SL}_2(\mathbb{Z})$ carrying $f$ to its
Gauss reduced form $\mathrm{red}(f) = \gamma_{\mathrm{red}}(f) \cdot f$. -/
def gaussReduceMatrix (f : BinaryQuadraticForm ℤ) : SL(2, ℤ) := (gaussReducePair f).2

/-- Recursive defining equation for `gaussReducePair`. -/
theorem gaussReducePair_def (f : BinaryQuadraticForm ℤ) :
    f.gaussReducePair = if 0 < f.a ∧ f.discrim < 0 then
      if IsReducedForm f then (f, 1)
      else let p := gaussReducePair f.gaussStep; (p.1, p.2 * f.gaussStepMatrix)
    else (f, 1) := by rw [gaussReducePair]

/-- Definitional formula for `gaussReduce`. -/
theorem gaussReduce_def (f : BinaryQuadraticForm ℤ) :
    f.gaussReduce = (gaussReducePair f).1 := by rw [gaussReduce]

/-- Definitional formula for `gaussReduceMatrix`. -/
theorem gaussReduceMatrix_def (f : BinaryQuadraticForm ℤ) :
    f.gaussReduceMatrix = (gaussReducePair f).2 := by rw [gaussReduceMatrix]

/-- Every form satisfies `f.gaussReduce = f.gaussReduceMatrix • f`. -/
theorem gaussReduce_eq_smul (f : BinaryQuadraticForm ℤ) :
    f.gaussReduce = f.gaussReduceMatrix • f := by
  rw [gaussReduce_def, gaussReduceMatrix_def]
  induction f using gaussReducePair.induct with
  | case1 f h hr => rw [gaussReducePair, ite_eq_left h, ite_eq_left hr]; simp
  | case2 f h hr ih =>
    rw [gaussReducePair, ite_eq_left h, ite_eq_right hr]; dsimp only
    rw [ih, mul_smul, ← gaussStep_def]
  | case3 f h => rw [gaussReducePair, ite_eq_right h]; simp

/-- For any integral binary quadratic form with $a > 0$ and $\mathrm{disc}(f) < 0$, `f.gaussReduce`
is reduced. -/
theorem isReducedForm_gaussReduce {f : BinaryQuadraticForm ℤ}
    (ha : 0 < f.a) (hd : f.discrim < 0) : IsReducedForm f.gaussReduce := by
  rw [gaussReduce_def]
  induction f using gaussReducePair.induct with
  | case1 f h hr => rw [gaussReducePair, ite_eq_left h, ite_eq_left hr]; exact hr
  | case2 f h hr ih =>
    rw [gaussReducePair, ite_eq_left h, ite_eq_right hr]
    exact ih (gaussStep_a_pos h.1 h.2) (by rw [discrim_gaussStep]; exact h.2)
  | case3 f h => exact absurd ⟨ha, hd⟩ h

/-- On an already-reduced form `f`, `f.gaussReducePair` returns `(f, 1)`. -/
@[simp] theorem gaussReducePair_of_isReducedForm {f : BinaryQuadraticForm ℤ}
    (hf : IsReducedForm f) : f.gaussReducePair = (f, 1) := by
  rw [gaussReducePair]; split_ifs <;> rfl

/-- Terminating Gauss reduction fixes every already-reduced form. -/
@[simp] theorem gaussReduce_of_isReducedForm {f : BinaryQuadraticForm ℤ}
    (hf : IsReducedForm f) : f.gaussReduce = f := by
  rw [gaussReduce_def, gaussReducePair_of_isReducedForm hf]

/-- On an already-reduced form `f`, the Gauss reduction transition matrix is `1`. -/
@[simp] theorem gaussReduceMatrix_of_isReducedForm {f : BinaryQuadraticForm ℤ}
    (hf : IsReducedForm f) : f.gaussReduceMatrix = 1 := by
  rw [gaussReduceMatrix_def, gaussReducePair_of_isReducedForm hf]

/-- Terminating Gauss reduction preserves the discriminant of `f`. -/
@[simp, grind =] theorem discrim_gaussReduce (f : BinaryQuadraticForm ℤ) :
    f.gaussReduce.discrim = f.discrim := by rw [gaussReduce_eq_smul, discrim_smul]

/-- Terminating Gauss reduction preserves the content of `f`. -/
@[simp, grind =] theorem content_gaussReduce (f : BinaryQuadraticForm ℤ) :
    f.gaussReduce.content = f.content := by rw [gaussReduce_eq_smul, content_smul]

/-- Terminating Gauss reduction preserves primitivity of `f`. -/
@[simp, grind =] theorem isPrimitive_gaussReduce_iff (f : BinaryQuadraticForm ℤ) :
    f.gaussReduce.IsPrimitive ↔ f.IsPrimitive := by
  rw [gaussReduce_eq_smul, isPrimitive_smul_iff]

/-- Terminating Gauss reduction preserves membership in `posDef D`. -/
theorem gaussReduce_mem_posDef {D : ℕ} [NeZero D] {f : BinaryQuadraticForm ℤ}
    (hf : f ∈ posDef D) : f.gaussReduce ∈ posDef D := by
  rw [gaussReduce_eq_smul]; exact (posDef D).smul_mem _ hf

/-- For $a > 0$ and $\mathrm{disc}(f) < 0$, `gaussReduce` is constant along the full
$\mathrm{SL}_2(\mathbb{Z})$-orbit of $f$. -/
@[simp] theorem gaussReduce_smul {f : BinaryQuadraticForm ℤ}
    (ha : 0 < f.a) (hd : f.discrim < 0) (γ : SL(2, ℤ)) :
    (γ • f).gaussReduce = f.gaussReduce := by
  set D : ℕ := (-f.discrim).natAbs
  have : NeZero D := ⟨(Int.natAbs_pos.mpr (neg_pos.mpr hd).ne').ne'⟩
  have hfD : f.discrim = -D := by have := Int.natAbs_of_nonneg (neg_pos.mpr hd).le; omega
  have hf_mem : f ∈ posDef D := mem_posDef.mpr ⟨hfD, ha⟩
  have hγf_mem : γ • f ∈ posDef D := (posDef D).smul_mem γ hf_mem
  have hr₁_mem : (γ • f).gaussReduce ∈ posDef D := gaussReduce_mem_posDef hγf_mem
  have hr₂_mem : f.gaussReduce ∈ posDef D := gaussReduce_mem_posDef hf_mem
  have hr₁ : IsReducedForm (γ • f).gaussReduce :=
    isReducedForm_gaussReduce (mem_posDef.mp hγf_mem).2 (by rw [discrim_smul]; exact hd)
  have hr₂ : IsReducedForm f.gaussReduce := isReducedForm_gaussReduce ha hd
  have heq : (Quotient.mk'' ⟨(γ • f).gaussReduce, hr₁_mem⟩ :
      orbitRel.Quotient SL(2, ℤ) (posDef D)) =
      Quotient.mk'' ⟨f.gaussReduce, hr₂_mem⟩ := by
    refine Quotient.sound' ⟨(γ • f).gaussReduceMatrix * γ * f.gaussReduceMatrix⁻¹, ?_⟩
    ext1; dsimp only [SubMulAction.val_smul]
    rw [mul_smul, mul_smul, inv_smul_eq_iff.mpr (gaussReduce_eq_smul f),
      ← gaussReduce_eq_smul (γ • f)]
  exact congrArg Subtype.val (orbit_mk_injOn_isReducedForm (by exact hr₁) (by exact hr₂) heq)

/-- Two positive definite forms $f_1, f_2 \in \mathrm{posDef}(D)$ are $\mathrm{SL}_2(\mathbb{Z})$-
equivalent if and only if their Gauss reduced forms coincide. -/
theorem exists_smul_eq_iff_gaussReduce_eq {D : ℕ} [NeZero D]
    {f₁ f₂ : BinaryQuadraticForm ℤ} (hf₁ : f₁ ∈ posDef D) (hf₂ : f₂ ∈ posDef D) :
    (∃ γ : SL(2, ℤ), γ • f₁ = f₂) ↔ f₁.gaussReduce = f₂.gaussReduce := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨hd₁, ha₁⟩ := mem_posDef.mp hf₁
    exact hγ ▸ (gaussReduce_smul ha₁ (by have := NeZero.pos D; omega) γ).symm
  · have h1 : (Quotient.mk'' ⟨f₂, hf₂⟩ : orbitRel.Quotient SL(2, ℤ) (posDef D)) =
        Quotient.mk'' ⟨f₂.gaussReduce, gaussReduce_mem_posDef hf₂⟩ :=
      Quotient.sound' ⟨f₂.gaussReduceMatrix⁻¹, Subtype.ext (by
        dsimp only [SubMulAction.val_smul]
        exact inv_smul_eq_iff.mpr (gaussReduce_eq_smul f₂))⟩
    have h2 : (Quotient.mk'' ⟨f₁.gaussReduce, gaussReduce_mem_posDef hf₁⟩ :
        orbitRel.Quotient SL(2, ℤ) (posDef D)) = Quotient.mk'' ⟨f₁, hf₁⟩ :=
      Quotient.sound' ⟨f₁.gaussReduceMatrix, Subtype.ext (by
        dsimp only [SubMulAction.val_smul]
        exact (gaussReduce_eq_smul f₁).symm)⟩
    have hmid : (⟨f₂.gaussReduce, gaussReduce_mem_posDef hf₂⟩ : posDef D) =
        ⟨f₁.gaussReduce, gaussReduce_mem_posDef hf₁⟩ := Subtype.ext heq.symm
    obtain ⟨γ, hγ⟩ := Quotient.exact' (h1.trans ((congrArg Quotient.mk'' hmid).trans h2))
    exact ⟨γ, congrArg Subtype.val hγ⟩

end GaussReduce

/-! ### Principal-Form Primitive Representation Criterion -/

section PrincipalRepresentation

private lemma isReducedForm_principalForm {D : ℕ} (hD : 0 < D)
    (hmod : (-D : ℤ) % 4 = 0 ∨ (-D : ℤ) % 4 = 1) :
    IsReducedForm (principalForm (-D)) := by
  rw [isReducedForm_iff]; simp only [principalForm_a, principalForm_b, principalForm_c]
  have hb0 : 0 ≤ (-D : ℤ) % 2 := Int.emod_nonneg _ (by omega)
  exact ⟨by rw [abs_of_nonneg hb0]; omega, by omega, fun _ ↦ hb0⟩

/-- Explicit coordinate extraction: if $g = (m, r, (r^2 + D) / (4 m))$ reduces via `gaussReduce` to
`principalForm (-D)` with inverse transition matrix $\gamma = \gamma_{\mathrm{red}}(g)^{-1}$, then
$(x, y) = (\gamma_{1,1}, -\gamma_{1,0})$ is a coprime integer pair with $f_0(x, y) = m$. -/
theorem isCoprime_and_eval_principalForm_of_gaussReduce_eq {D m r : ℕ}
    (hr : (⟨(m : ℤ), (r : ℤ), ((r : ℤ) ^ 2 + D) / (4 * (m : ℤ))⟩ :
      BinaryQuadraticForm ℤ).gaussReduce = principalForm (-D)) :
    let g : BinaryQuadraticForm ℤ := ⟨(m : ℤ), (r : ℤ), ((r : ℤ) ^ 2 + D) / (4 * (m : ℤ))⟩
    let γ : SL(2, ℤ) := g.gaussReduceMatrix⁻¹
    IsCoprime (γ 1 1) (-γ 1 0) ∧ (principalForm (-D)).eval (γ 1 1) (-γ 1 0) = m := by
  dsimp only
  set g : BinaryQuadraticForm ℤ := ⟨(m : ℤ), (r : ℤ), ((r : ℤ) ^ 2 + D) / (4 * (m : ℤ))⟩
  set γ : SL(2, ℤ) := g.gaussReduceMatrix⁻¹
  have hγg : γ • principalForm (-D) = g := by rw [← hr, gaussReduce_eq_smul, inv_smul_smul]
  refine ⟨⟨γ 0 0, γ 0 1, by
    have hdet := (Matrix.det_fin_two (γ : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans γ.prop
    linear_combination hdet⟩, ?_⟩
  calc (principalForm (-D)).eval (γ 1 1) (-γ 1 0)
      = (γ • principalForm (-D)).eval 1 0 := by rw [eval_smul]; simp
    _ = m := by rw [hγg, eval_one_zero]

/-- **Principal-form primitive representation criterion**: for $D > 0$ with $-D \equiv 0 \text{ or }
1 \pmod{4}$ and $m > 0$, the principal form `principalForm (-D)` primitively represents $m$ if and
only if there exists $r \in \{0, \dots, 2 m - 1\}$ with $4 m \mid r^2 + D$ such that the form
$(m, r, (r^2 + D)/(4 m))$ Gauss-reduces to `principalForm (-D)`. -/
theorem exists_isCoprime_eval_principalForm_eq_iff {D m : ℕ} (hD : 0 < D)
    (hmod : (-D : ℤ) % 4 = 0 ∨ (-D : ℤ) % 4 = 1) (hm : 0 < m) :
    (∃ x y : ℤ, IsCoprime x y ∧ (principalForm (-D)).eval x y = m) ↔
      ∃ r ∈ Finset.range (2 * m), (4 * (m : ℤ)) ∣ ((r : ℤ) ^ 2 + D) ∧
        (⟨(m : ℤ), (r : ℤ), ((r : ℤ) ^ 2 + D) / (4 * (m : ℤ))⟩ :
          BinaryQuadraticForm ℤ).gaussReduce = principalForm (-D) := by
  have : NeZero D := ⟨hD.ne'⟩
  constructor
  · rintro ⟨x, y, hxy, heval⟩
    obtain ⟨σ, hσa⟩ := exists_smul_a_eq_eval (principalForm (-D)) hxy
    have hσa_eq : (σ • principalForm (-D)).a = m := hσa.trans heval
    obtain ⟨k, r, hr_lt, hdiv_b₁⟩ :=
      exists_nat_emod (σ • principalForm (-D)).b (by omega : 0 < 2 * m)
    set g : BinaryQuadraticForm ℤ := (ModularGroup.T ^ k * σ) • principalForm (-D)
    have hga : g.a = m := by dsimp only [g]; rw [mul_smul, T_zpow_smul]; exact hσa_eq
    have hgb : g.b = r := by
      dsimp only [g]; rw [mul_smul, T_zpow_smul]; dsimp only
      rw [hσa_eq]; push_cast at hdiv_b₁; linear_combination -hdiv_b₁
    have hg_disc : g.discrim = -D := by
      dsimp only [g]; rw [discrim_smul]; exact discrim_principalForm hmod
    have h4mc : 4 * (m : ℤ) * g.c = (r : ℤ) ^ 2 + D := by
      rw [discrim_def, _root_.discrim, hga, hgb] at hg_disc; linear_combination -hg_disc
    have hdvd : (4 * (m : ℤ)) ∣ ((r : ℤ) ^ 2 + D) := ⟨g.c, h4mc.symm⟩
    have hgc : g.c = ((r : ℤ) ^ 2 + D) / (4 * (m : ℤ)) := by
      rw [← h4mc, Int.mul_ediv_cancel_left _ (by positivity)]
    have hg_eq : g = ⟨(m : ℤ), (r : ℤ), ((r : ℤ) ^ 2 + D) / (4 * (m : ℤ))⟩ := by
      ext <;> assumption
    refine ⟨r, Finset.mem_range.mpr hr_lt, hdvd, ?_⟩
    rw [← hg_eq]; dsimp only [g]
    rw [gaussReduce_smul (by simp) (by rw [discrim_principalForm hmod]; omega),
      gaussReduce_of_isReducedForm (isReducedForm_principalForm hD hmod)]
  · rintro ⟨r, -, -, hred⟩
    obtain ⟨hcop, heval⟩ := isCoprime_and_eval_principalForm_of_gaussReduce_eq hred
    exact ⟨_, _, hcop, heval⟩

private lemma isSquare_neg_zmod_four_mul_iff {D m : ℕ} (hm : 0 < m) :
    IsSquare (-D : ZMod (4 * m)) ↔
      ∃ r ∈ Finset.range (2 * m), (4 * (m : ℤ)) ∣ ((r : ℤ) ^ 2 + D) := by
  have : NeZero (4 * m) := ⟨by omega⟩
  constructor
  · rintro ⟨z, hz⟩
    set r0 : ℕ := z.val
    have hr0_lt : r0 < 4 * m := z.val_lt
    have hz_eq : (r0 : ZMod (4 * m)) = z := ZMod.natCast_zmod_val z
    have hdvd0 : (4 * (m : ℤ)) ∣ ((r0 : ℤ) ^ 2 + D) := by
      have hcast : ((4 * m : ℕ) : ℤ) ∣ ((r0 : ℤ) ^ 2 + D) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hz_eq, sq, ← hz]; ring
      simpa using hcast
    by_cases hlt : r0 < 2 * m
    · exact ⟨r0, Finset.mem_range.mpr hlt, hdvd0⟩
    · refine ⟨r0 - 2 * m, Finset.mem_range.mpr (by omega), ?_⟩
      have hcast : ((r0 - 2 * m : ℕ) : ℤ) = (r0 : ℤ) - 2 * (m : ℤ) := by omega
      rw [hcast, show ((r0 : ℤ) - 2 * m) ^ 2 + D =
        ((r0 : ℤ) ^ 2 + D) + 4 * m * ((m : ℤ) - r0) by ring]
      exact dvd_add hdvd0 ⟨(m : ℤ) - r0, rfl⟩
  · rintro ⟨r, -, hdvd⟩
    refine ⟨(r : ZMod (4 * m)), ?_⟩
    have h0 : (((r : ℤ) ^ 2 + D : ℤ) : ZMod (4 * m)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (4 * m)).mpr (by simpa using hdvd)
    push_cast at h0; linear_combination -h0

private lemma exists_isCoprime_eval_principalForm_of_prime {D p : ℕ} (hp : p.Prime)
    (heq : ∃ x y : ℤ, (principalForm (-D)).eval x y = p) :
    ∃ x y : ℤ, IsCoprime x y ∧ (principalForm (-D)).eval x y = p := by
  obtain ⟨x, y, hxy⟩ := heq
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h0; rw [h0.1, h0.2, eval_def] at hxy; simp at hxy
    exact hp.ne_zero (by exact_mod_cast hxy.symm)
  obtain ⟨u, v, huv, _, _, hscale⟩ :=
    exists_isCoprime_eval_eq_gcd_sq_mul (principalForm (-D)) x y hne
  have hdvd : Int.gcd x y ^ 2 ∣ p :=
    Int.natCast_dvd_natCast.mp
      ⟨(principalForm (-D)).eval u v, by push_cast; rw [← hscale, hxy]⟩
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp2
  · have hg1 : Int.gcd x y = 1 := by nlinarith
    exact ⟨u, v, huv, by rw [← hxy, hscale, hg1]; simp⟩
  · exact absurd ⟨Int.gcd x y, by simpa [sq] using hp2.symm⟩ hp.not_isSquare

/-- **Class-number-one prime representation criterion**: if `principalForm (-D)` is the unique
primitive reduced form of discriminant $-D$ (`#(primitiveReducedForms D) = 1`), then a prime $p$ not
dividing $D$ is represented by `principalForm (-D)` if and only if $-D$ is a square modulo $4 p$. -/
theorem exists_eval_principalForm_eq_prime_iff_of_card_eq_one {D p : ℕ} (hD : 0 < D)
    (hmod : (-D : ℤ) % 4 = 0 ∨ (-D : ℤ) % 4 = 1)
    (hcard : #(primitiveReducedForms D) = 1) (hp : p.Prime) (hpD : ¬ p ∣ D) :
    (∃ x y : ℤ, (principalForm (-D)).eval x y = p) ↔ IsSquare (-D : ZMod (4 * p)) := by
  rw [isSquare_neg_zmod_four_mul_iff hp.pos]
  constructor
  · intro hex
    obtain ⟨x, y, hcop, heval⟩ := exists_isCoprime_eval_principalForm_of_prime hp hex
    obtain ⟨r, hr_mem, hdvd, -⟩ :=
      (exists_isCoprime_eval_principalForm_eq_iff hD hmod hp.pos).mp ⟨x, y, hcop, heval⟩
    exact ⟨r, hr_mem, hdvd⟩
  · rintro ⟨r, hr_mem, hdvd⟩
    suffices ∃ x y : ℤ, IsCoprime x y ∧ (principalForm (-D)).eval x y = p from
      let ⟨x, y, _, heval⟩ := this; ⟨x, y, heval⟩
    rw [exists_isCoprime_eval_principalForm_eq_iff hD hmod hp.pos]
    refine ⟨r, hr_mem, hdvd, ?_⟩
    set c : ℤ := ((r : ℤ) ^ 2 + D) / (4 * (p : ℤ))
    set g : BinaryQuadraticForm ℤ := ⟨(p : ℤ), (r : ℤ), c⟩
    have h4pc : 4 * (p : ℤ) * c = (r : ℤ) ^ 2 + D := Int.mul_ediv_cancel' hdvd
    have hg_disc : g.discrim = -D := by
      rw [discrim_def, _root_.discrim]; dsimp only [g]; linear_combination -h4pc
    have hg_prim : g.IsPrimitive := by
      rw [isPrimitive_iff]
      have hg_dvd_p : g.content ∣ p := Int.ofNat_dvd.mp g.content_dvd_a
      rcases (Nat.dvd_prime hp).mp hg_dvd_p with h1 | hcp
      · exact h1
      · exfalso
        have hp_r : (p : ℤ) ∣ r := hcp ▸ g.content_dvd_b
        have hp_D : (p : ℤ) ∣ D := by
          rw [show (D : ℤ) = 4 * (p : ℤ) * c - (r : ℤ) ^ 2 by linear_combination -h4pc]
          exact dvd_sub ⟨4 * c, by ring⟩ (dvd_pow hp_r (by decide))
        exact hpD (by exact_mod_cast hp_D)
    have hred_mem : g.gaussReduce ∈ primitiveReducedForms D := by
      rw [mem_primitiveReducedForms hD.ne']
      exact ⟨by rw [discrim_gaussReduce, hg_disc],
        isReducedForm_gaussReduce (by dsimp only [g]; exact_mod_cast hp.pos)
          (by rw [hg_disc]; omega),
        (isPrimitive_gaussReduce_iff g).mpr hg_prim⟩
    have hf0_mem : principalForm (-D) ∈ primitiveReducedForms D := by
      rw [mem_primitiveReducedForms hD.ne']
      exact ⟨discrim_principalForm hmod, isReducedForm_principalForm hD hmod,
        isPrimitive_principalForm _⟩
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
    rw [hq] at hred_mem hf0_mem
    exact (Finset.mem_singleton.mp hred_mem).trans (Finset.mem_singleton.mp hf0_mem).symm

/-- **Heegner-discriminant prime representation criterion**: for every
$D \in \{3, 4, 7, 8, 11, 19, 43, 67, 163\}$ (`TauCeti.heegnerDiscriminants`), a prime $p \nmid D$
is represented by `principalForm (-D)` if and only if $-D$ is a square modulo $4 p$. -/
theorem exists_eval_principalForm_eq_prime_iff_of_mem_heegnerDiscriminants {D p : ℕ}
    (hD_mem : D ∈ heegnerDiscriminants) (hp : p.Prime) (hpD : ¬ p ∣ D) :
    (∃ x y : ℤ, (principalForm (-D)).eval x y = p) ↔ IsSquare (-D : ZMod (4 * p)) := by
  have hcard := card_primitiveReducedForms_eq_one_of_mem_heegnerDiscriminants hD_mem
  have hD_pos : 0 < D := by rw [mem_heegnerDiscriminants] at hD_mem; omega
  have hmod : (-D : ℤ) % 4 = 0 ∨ (-D : ℤ) % 4 = 1 := by
    rw [mem_heegnerDiscriminants] at hD_mem
    rcases hD_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact exists_eval_principalForm_eq_prime_iff_of_card_eq_one hD_pos hmod hcard hp hpD

end PrincipalRepresentation

end TauCeti.BinaryQuadraticForm
