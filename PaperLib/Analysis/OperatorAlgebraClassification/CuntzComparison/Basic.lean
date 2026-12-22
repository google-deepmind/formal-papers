module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Cuntz Comparison, Cut-Down Functions, and Preorder Calculus

Develops J. Cuntz's comparison preorder $a \precsim_{\mathrm{Cu}} b$ via $\varepsilon$-norm
compressions, the scalar cut-down, plateau, and rational saturation functions, the non-unital
functional cut-down $(a - \varepsilon)_+$, preorder/setoid laws on $A_+$, power and adjoint
equivalences ($a \sim_{\mathrm{Cu}} a^r$, $x^* x \sim_{\mathrm{Cu}} x x^*$), and Loewner
monotonicity ($0 \le a \le b \implies a \precsim_{\mathrm{Cu}} b$).

## Main declarations

- `CStarAlgebra.CuntzSubequiv`, `CStarAlgebra.cuntzSubequiv_iff`, `CStarAlgebra.CuntzEquiv`,
  `CStarAlgebra.cuntzEquiv_iff`, `CStarAlgebra.cutFun`, `CStarAlgebra.plateauFun`,
  `CStarAlgebra.ratSatFun`, `CStarAlgebra.cutDown`: core Cuntz comparison relations, scalar
  auxiliary functions, and functional cut-down $(a - \varepsilon)_+$.
- `CStarAlgebra.cuntzSubequiv_iff_exists_tendsto`, `CStarAlgebra.CuntzSubequiv.refl`,
  `CStarAlgebra.CuntzSubequiv.trans`, `CStarAlgebra.cuntzPositiveSetoid`,
  `CStarAlgebra.CuntzSubequiv.nonneg_left`, `CStarAlgebra.cuntzSubequiv_star_mul_mul`,
  `CStarAlgebra.CuntzSubequiv.map`, `CStarAlgebra.cuntzEquiv_rpow`,
  `CStarAlgebra.cuntzEquiv_norm_sq_smul`, `CStarAlgebra.cuntzEquiv_star_mul_self_comm`,
  `CStarAlgebra.CuntzSubequiv.of_le`: preorder calculus, functoriality, power/adjoint equivalences,
  and Loewner domination.

## References

* Jamie Bell, *Nonamenable groups whose reduced group C*-algebras are not pure*,
  arXiv:2609.10653 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter
open scoped CStarAlgebra Topology

namespace CStarAlgebra

/-! ### Definitions: Cuntz Comparison, Cut-Downs, and Saturation Functions -/

section Definitions
variable {A : Type*} [SeminormedAddCommGroup A] [Mul A] [Star A]

/-- Cuntz subequivalence $a \precsim_{\mathrm{Cu}} b$ via $\varepsilon$-norm compressions. -/
def CuntzSubequiv (a b : A) : Prop := ∀ ε : ℝ, 0 < ε → ∃ d : A, ‖star d * b * d - a‖ < ε

/-- Definitional unfolding of `CuntzSubequiv`. -/
lemma cuntzSubequiv_def (a b : A) : CuntzSubequiv a b =
    ∀ ε : ℝ, 0 < ε → ∃ d : A, ‖star d * b * d - a‖ < ε := rfl

/-- Characterization of `CuntzSubequiv` via $\varepsilon$-approximate norm compressions. -/
@[grind =] lemma cuntzSubequiv_iff {a b : A} :
    CuntzSubequiv a b ↔ ∀ ε : ℝ, 0 < ε → ∃ d : A, ‖star d * b * d - a‖ < ε := Iff.rfl

/-- Cuntz equivalence $a \sim_{\mathrm{Cu}} b$: mutual Cuntz subequivalence. -/
def CuntzEquiv (a b : A) : Prop := CuntzSubequiv a b ∧ CuntzSubequiv b a

/-- Definitional unfolding of `CuntzEquiv`. -/
lemma cuntzEquiv_def (a b : A) : CuntzEquiv a b = (CuntzSubequiv a b ∧ CuntzSubequiv b a) := rfl

/-- Characterization of `CuntzEquiv` as mutual Cuntz subequivalence. -/
@[grind =] lemma cuntzEquiv_iff {a b : A} :
    CuntzEquiv a b ↔ CuntzSubequiv a b ∧ CuntzSubequiv b a := Iff.rfl

/-- Left subequivalence projection $a \sim_{\mathrm{Cu}} b \implies a \precsim_{\mathrm{Cu}} b$. -/
lemma CuntzEquiv.subequiv_left {a b : A} (h : CuntzEquiv a b) : CuntzSubequiv a b := h.1

/-- Right subequivalence projection $a \sim_{\mathrm{Cu}} b \implies b \precsim_{\mathrm{Cu}} a$. -/
lemma CuntzEquiv.subequiv_right {a b : A} (h : CuntzEquiv a b) : CuntzSubequiv b a := h.2

/-- Symmetry of Cuntz equivalence ($a \sim_{\mathrm{Cu}} b \implies b \sim_{\mathrm{Cu}} a$). -/
theorem CuntzEquiv.symm {a b : A} (h : CuntzEquiv a b) : CuntzEquiv b a := ⟨h.2, h.1⟩

/-- Commutativity of Cuntz equivalence ($a \sim_{\mathrm{Cu}} b \iff b \sim_{\mathrm{Cu}} a$). -/
lemma cuntzEquiv_comm {a b : A} : CuntzEquiv a b ↔ CuntzEquiv b a := ⟨.symm, .symm⟩

end Definitions

section ScalarFunctions

/-- Continuous cut-down function $\mathrm{cut}_\varepsilon(t) = \max(t - \varepsilon, 0)$. -/
def cutFun (ε t : ℝ) : ℝ := max (t - ε) 0

/-- Evaluation formula for `cutFun`. -/
@[grind =] lemma cutFun_apply (ε t : ℝ) : cutFun ε t = max (t - ε) 0 := rfl

/-- Continuity of the scalar cut-down function `cutFun ε`. -/
@[fun_prop] lemma continuous_cutFun (ε : ℝ) : Continuous (cutFun ε) :=
  (continuous_id.sub continuous_const).max continuous_const

/-- The scalar cut-down function vanishes at $0$ for $\varepsilon \ge 0$. -/
lemma cutFun_zero_of_nonneg {ε : ℝ} (hε : 0 ≤ ε) : cutFun ε 0 = 0 := max_eq_right (by linarith)

/-- Nonnegativity of `cutFun ε t`. -/
lemma cutFun_nonneg (ε t : ℝ) : 0 ≤ cutFun ε t := le_max_right _ _

/-- Continuous plateau function $g_\varepsilon(t) = \min(\max(t / \varepsilon, 0), 1)$. -/
def plateauFun (ε t : ℝ) : ℝ := min (max (t / ε) 0) 1

/-- Evaluation formula for `plateauFun`. -/
@[grind =] lemma plateauFun_apply (ε t : ℝ) : plateauFun ε t = min (max (t / ε) 0) 1 := rfl

/-- Continuity of the scalar plateau function `plateauFun ε`. -/
@[fun_prop] lemma continuous_plateauFun (ε : ℝ) : Continuous (plateauFun ε) :=
  ((continuous_id.div_const ε).max continuous_const).min continuous_const

/-- The scalar plateau function vanishes at $0$. -/
@[simp] lemma plateauFun_zero (ε : ℝ) : plateauFun ε 0 = 0 := by simp [plateauFun]

/-- Nonnegativity of `plateauFun ε t`. -/
lemma plateauFun_nonneg (ε t : ℝ) : 0 ≤ plateauFun ε t := le_min (le_max_right _ _) zero_le_one

/-- Upper bound `plateauFun ε t ≤ 1`. -/
lemma plateauFun_le_one (ε t : ℝ) : plateauFun ε t ≤ 1 := min_le_right _ _

/-- Antitonicity of `plateauFun ε t` in the positive threshold $\varepsilon > 0$. -/
lemma plateauFun_anti {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h₁₂ : ε₁ ≤ ε₂) (t : ℝ) :
    plateauFun ε₂ t ≤ plateauFun ε₁ t := by
  by_cases ht : t ≤ 0
  · simp [plateauFun, max_eq_right (div_nonpos_of_nonpos_of_nonneg ht hε₁.le),
      max_eq_right (div_nonpos_of_nonpos_of_nonneg ht (lt_of_lt_of_le hε₁ h₁₂).le)]
  · push Not at ht
    exact min_le_min_right 1 (max_le_max_right 0 (div_le_div_of_nonneg_left ht.le hε₁ h₁₂))

/-- Rational saturation function $f_\varepsilon(t) = \max(t, 0) / (\max(t, 0) + \varepsilon)$. -/
def ratSatFun (ε t : ℝ) : ℝ := max t 0 / (max t 0 + ε)

/-- Evaluation formula for `ratSatFun`. -/
@[grind =] lemma ratSatFun_apply (ε t : ℝ) : ratSatFun ε t = max t 0 / (max t 0 + ε) := rfl

/-- Continuity of the rational saturation function `ratSatFun ε` for $\varepsilon > 0$. -/
lemma continuous_ratSatFun {ε : ℝ} (hε : 0 < ε) : Continuous (ratSatFun ε) :=
  Continuous.div (continuous_id.max continuous_const)
    ((continuous_id.max continuous_const).add continuous_const)
    fun t ↦ ne_of_gt (add_pos_of_nonneg_of_pos (le_max_right t 0) hε)

/-- The rational saturation function vanishes at $0$. -/
@[simp] lemma ratSatFun_zero (ε : ℝ) : ratSatFun ε 0 = 0 := by simp [ratSatFun]

/-- Nonnegativity of `ratSatFun ε t` for $\varepsilon > 0$. -/
lemma ratSatFun_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 ≤ ratSatFun ε t :=
  div_nonneg (le_max_right t 0) (add_pos_of_nonneg_of_pos (le_max_right t 0) hε).le

/-- Upper bound `ratSatFun ε t ≤ 1` for $\varepsilon > 0$. -/
lemma ratSatFun_le_one {ε : ℝ} (hε : 0 < ε) (t : ℝ) : ratSatFun ε t ≤ 1 := by
  rw [ratSatFun_apply, div_le_one (add_pos_of_nonneg_of_pos (le_max_right t 0) hε)]; linarith

end ScalarFunctions

section CutDownDef
variable {A : Type*} [NonUnitalRing A] [StarRing A] [TopologicalSpace A] [Module ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
  [NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

/-- Non-unital $\varepsilon$-cut-down $(a - \varepsilon)_+$ via `cfcₙ`. -/
def cutDown (ε : ℝ) (a : A) : A := cfcₙ (cutFun ε) a

/-- Definitional unfolding of `cutDown` as `cfcₙ (cutFun ε)`. -/
lemma cutDown_def (ε : ℝ) (a : A) : cutDown ε a = cfcₙ (cutFun ε) a := rfl

/-- The $\varepsilon$-cut-down of $0$ is $0$. -/
@[simp] lemma cutDown_zero_elem (ε : ℝ) : cutDown ε (0 : A) = 0 := cfcₙ_apply_zero

private lemma cfcₙ_conj_self {a : A} {f g : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0)
    (hg : Continuous g) (hg0 : g 0 = 0) :
    cfcₙ f a * cfcₙ g a * cfcₙ f a = cfcₙ (fun t ↦ f t * g t * f t) a := by
  rw [← cfcₙ_mul f g a hf.continuousOn hf0 hg.continuousOn hg0,
    ← cfcₙ_mul (fun t ↦ f t * g t) f a (hf.mul hg).continuousOn (by simp [hf0]) hf.continuousOn hf0]

end CutDownDef

/-! ### Preorder Calculus, Power and Adjoint Equivalences, and Loewner Domination -/

section PreorderUnordered
variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Sequential criterion for `CuntzSubequiv`: $\exists (d_n),\, \|d_n^* b d_n - a\| \to 0$. -/
theorem cuntzSubequiv_iff_exists_tendsto {a b : A} :
    CuntzSubequiv a b ↔ ∃ d : ℕ → A, Tendsto (fun n ↦ ‖star (d n) * b * d n - a‖) atTop (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨d, hd⟩ ε hε ↦ ?_⟩
  · choose d hd using fun n : ℕ ↦ h (((n : ℝ) + 1)⁻¹) (by positivity)
    refine ⟨d, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩; obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (hd n).trans <| (inv_lt_comm₀ (by positivity) hε).mpr <|
      by linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd ε hε
    exact ⟨d N, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl⟩

/-- Zero is Cuntz subequivalent to every element: $0 \precsim_{\mathrm{Cu}} b$. -/
@[simp] theorem cuntzSubequiv_zero_left (b : A) : CuntzSubequiv 0 b :=
  fun ε hε ↦ ⟨0, by simpa using hε⟩

/-- $a \precsim_{\mathrm{Cu}} 0 \iff a = 0$ in any non-unital $C^*$-algebra. -/
@[simp] theorem cuntzSubequiv_zero_right_iff {a : A} : CuntzSubequiv a 0 ↔ a = 0 :=
  ⟨fun h ↦ norm_eq_zero.mp <| le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ by
    obtain ⟨d, hd⟩ := h ε hε; simpa [zero_add] using hd) (norm_nonneg a),
   by rintro rfl; exact cuntzSubequiv_zero_left 0⟩

/-- Every compression $d^* b d$ is Cuntz subequivalent to $b$. -/
theorem cuntzSubequiv_star_mul_mul (b d : A) : CuntzSubequiv (star d * b * d) b :=
  fun ε hε ↦ ⟨d, by simpa using hε⟩

/-- Functoriality of `CuntzSubequiv` along any non-unital $*$-homomorphism $\varphi : A \to B$. -/
theorem CuntzSubequiv.map {F : Type*} [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B]
    [StarHomClass F A B] (φ : F) {a b : A} (h : CuntzSubequiv a b) : CuntzSubequiv (φ a) (φ b) := by
  intro ε hε; obtain ⟨d, hd⟩ := h ε hε
  have hmap : star (φ d) * φ b * φ d - φ a = φ (star d * b * d - a) := by
    rw [map_sub, map_mul, map_mul, map_star]
  exact ⟨φ d,
    hmap ▸ (NonUnitalStarAlgHom.norm_apply_le (NonUnitalStarAlgHom.ofClass φ) _).trans_lt hd⟩

/-- Functoriality of `CuntzEquiv` along any non-unital $*$-homomorphism $\varphi : A \to B$. -/
theorem CuntzEquiv.map {F : Type*} [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B]
    [StarHomClass F A B] (φ : F) {a b : A} (h : CuntzEquiv a b) : CuntzEquiv (φ a) (φ b) :=
  ⟨h.1.map φ, h.2.map φ⟩

/-- Invariance of Cuntz subequivalence under non-unital $*$-algebra equivalences. -/
theorem cuntzSubequiv_map_equiv_iff (e : A ≃⋆ₐ[ℂ] B) {a b : A} :
    CuntzSubequiv (e a) (e b) ↔ CuntzSubequiv a b :=
  ⟨fun h ↦ by simpa using h.map e.symm.toNonUnitalStarAlgHom, fun h ↦ h.map e.toNonUnitalStarAlgHom⟩

/-- Transitivity of Cuntz subequivalence. -/
theorem CuntzSubequiv.trans {a b c : A} (hab : CuntzSubequiv a b) (hbc : CuntzSubequiv b c) :
    CuntzSubequiv a c := by
  intro ε hε; obtain ⟨x, hx⟩ := hab (ε / 2) (half_pos hε)
  obtain ⟨y, hy⟩ := hbc (ε / (2 * (‖x‖ ^ 2 + 1))) (div_pos hε (by positivity))
  have hdecomp : star (y * x) * c * (y * x) - a =
      star x * (star y * c * y - b) * x + (star x * b * x - a) := by
    simp only [star_mul, mul_sub, sub_mul, mul_assoc]; abel
  have hne : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  have hterm1 : ‖star x * (star y * c * y - b) * x‖ ≤ ε / 2 :=
    calc ‖star x * (star y * c * y - b) * x‖
        ≤ ‖star x‖ * ‖star y * c * y - b‖ * ‖x‖ := norm_mul₃_le
      _ = ‖x‖ ^ 2 * ‖star y * c * y - b‖ := by rw [norm_star]; ring
      _ ≤ (‖x‖ ^ 2 + 1) * (ε / (2 * (‖x‖ ^ 2 + 1))) :=
          mul_le_mul (by linarith) hy.le (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  exact ⟨y * x, hdecomp ▸ (norm_add_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt hterm1 hx).trans_eq (add_halves ε))⟩

/-- Transitivity of Cuntz equivalence. -/
theorem CuntzEquiv.trans {a b c : A} (hab : CuntzEquiv a b) (hbc : CuntzEquiv b c) :
    CuntzEquiv a c := ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

end PreorderUnordered

section PreorderAndEquivalences
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Positivity preservation: $0 \le b$ and $x \precsim_{\mathrm{Cu}} b$ imply $0 \le x$. -/
theorem CuntzSubequiv.nonneg_left {x b : A} (hb : 0 ≤ b) (h : CuntzSubequiv x b) : 0 ≤ x := by
  obtain ⟨d, hd⟩ := cuntzSubequiv_iff_exists_tendsto.mp h
  exact CStarAlgebra.isClosed_nonneg.mem_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr hd)
    (Eventually.of_forall fun n ↦ star_left_conjugate_nonneg hb (d n))

/-- Core functional-calculus power comparison on $A_+$ for $r, s > 0$. -/
theorem cuntzSubequiv_cfcₙ_rpow {a : A} (ha : 0 ≤ a) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    CuntzSubequiv (cfcₙ (fun t : ℝ ↦ max t 0 ^ s) a) (cfcₙ (fun t : ℝ ↦ max t 0 ^ r) a) := by
  have ha_sa : IsSelfAdjoint a := ha.isSelfAdjoint
  let fr : ℝ → ℝ := fun t ↦ max t 0 ^ r; let fs : ℝ → ℝ := fun t ↦ max t 0 ^ s
  have hfr_c : Continuous fr := (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hr.le
  have hfs_c : Continuous fs := (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hs.le
  have hfr0 : fr 0 = 0 := by simp [fr, Real.zero_rpow hr.ne']
  have hfs0 : fs 0 = 0 := by simp [fs, Real.zero_rpow hs.ne']
  intro ε hε; let M : ℝ := (‖a‖ + 1) ^ s; let δ0 : ℝ := (ε / 2) ^ (r / s)
  have hδ0_pos : 0 < δ0 := Real.rpow_pos_of_pos (half_pos hε) _
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (by positivity) _
  let η : ℝ := (ε / 2) * δ0 / M; have hη_pos : 0 < η := by positivity
  let ψ : ℝ → ℝ := fun t ↦ max t 0 ^ (s / 2) / Real.sqrt (max t 0 ^ r + η)
  have hden (t : ℝ) : 0 < max t 0 ^ r + η :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg (le_max_right t 0) r) hη_pos
  have hψ_c : Continuous ψ :=
    Continuous.div ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (half_pos hs).le)
      (Real.continuous_sqrt.comp (hfr_c.add continuous_const))
      fun t ↦ ne_of_gt (Real.sqrt_pos.mpr (hden t))
  have hψ0 : ψ 0 = 0 := by simp [ψ, Real.zero_rpow (half_pos hs).ne']
  refine ⟨cfcₙ ψ a, ?_⟩; rw [(IsSelfAdjoint.cfcₙ (f := ψ) (a := a)).star_eq,
    cfcₙ_conj_self hψ_c hψ0 hfr_c hfr0, ← cfcₙ_sub (fun t ↦ ψ t * fr t * ψ t) fs a
      (((hψ_c.mul hfr_c).mul hψ_c).continuousOn) (by simp [hψ0]) hfs_c.continuousOn hfs0]
  refine norm_cfcₙ_lt fun t ht ↦ ?_; have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg a ha t ht
  have ht_le : t ≤ ‖a‖ := by
    simpa [Real.norm_of_nonneg ht0] using
      NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le a ht ha_sa
  have htr_pos : 0 < t ^ r + η := add_pos_of_nonneg_of_pos (Real.rpow_nonneg ht0 r) hη_pos
  have hval : ψ t * fr t * ψ t - fs t = -(η * t ^ s / (t ^ r + η)) := by
    have hsq1 : t ^ (s / 2) * t ^ (s / 2) = t ^ s := by
      rw [← Real.rpow_add' ht0 (ne_of_gt (by linarith))]; ring_nf
    have hsq2 := Real.mul_self_sqrt htr_pos.le; have hne : t ^ r + η ≠ 0 := htr_pos.ne'
    simp only [ψ, fr, fs, max_eq_left ht0]
    calc (t ^ (s / 2) / Real.sqrt (t ^ r + η)) * t ^ r * (t ^ (s / 2) / Real.sqrt (t ^ r + η)) -
            t ^ s = (t ^ (s / 2) * t ^ (s / 2)) * t ^ r /
            (Real.sqrt (t ^ r + η) * Real.sqrt (t ^ r + η)) - t ^ s := by ring
      _ = -(η * t ^ s / (t ^ r + η)) := by rw [hsq1, hsq2]; field_simp; ring
  rw [hval, norm_neg, Real.norm_of_nonneg
    (div_nonneg (mul_nonneg hη_pos.le (Real.rpow_nonneg ht0 s)) htr_pos.le)]
  by_cases hts : t ^ s < ε / 2
  · have hle1 : η * t ^ s / (t ^ r + η) ≤ t ^ s := (div_le_iff₀ htr_pos).mpr
      (by nlinarith [Real.rpow_nonneg ht0 r, Real.rpow_nonneg ht0 s])
    linarith
  · push Not at hts; have htr_ge : δ0 ≤ t ^ r := by
      have h1 := Real.rpow_le_rpow (by positivity) hts (show 0 ≤ 1 / s by positivity)
      rw [← Real.rpow_mul ht0, mul_one_div_cancel hs.ne', Real.rpow_one] at h1
      have h2 := Real.rpow_le_rpow (by positivity) h1 hr.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_eq_div] at h2
    have hden_ge : δ0 < t ^ r + η := by linarith
    rw [div_lt_iff₀ (lt_trans hδ0_pos hden_ge)]; have hnum_le : η * t ^ s ≤ (ε / 2) * δ0 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 (by linarith) hs.le) hη_pos.le).trans_eq
        (div_mul_cancel₀ _ hM_pos.ne')
    linarith [(mul_lt_mul_of_pos_right (half_lt_self hε) hδ0_pos).trans
      (mul_lt_mul_of_pos_left hden_ge hε)]

private lemma cfcₙ_max_rpow_one_eq_self {a : A} (ha : 0 ≤ a) :
    cfcₙ (fun t : ℝ ↦ max t 0 ^ (1 : ℝ)) a = a := by
  conv_rhs => rw [← cfcₙ_id' ℝ a ha.isSelfAdjoint]
  exact cfcₙ_congr fun t ht ↦ by
    rw [max_eq_left (quasispectrum_nonneg_of_nonneg a ha t ht), Real.rpow_one]

/-- Reflexivity of Cuntz subequivalence on $A_+$. -/
theorem CuntzSubequiv.refl {a : A} (ha : 0 ≤ a) : CuntzSubequiv a a := by
  simpa only [cfcₙ_max_rpow_one_eq_self ha] using cuntzSubequiv_cfcₙ_rpow ha one_pos one_pos

/-- Reflexivity of Cuntz equivalence on $A_+$. -/
theorem CuntzEquiv.refl {a : A} (ha : 0 ≤ a) : CuntzEquiv a a := ⟨.refl ha, .refl ha⟩

variable (A) in
/-- Equivalence relation (`Setoid`) induced by `CuntzEquiv` on $\{a : A // 0 \le a\}$. -/
def cuntzPositiveSetoid : Setoid {a : A // 0 ≤ a} where
  r x y := CuntzEquiv x.val y.val
  iseqv := { refl := fun x ↦ .refl x.property, symm := fun h ↦ h.symm, trans :=
    fun h₁ h₂ ↦ h₁.trans h₂ }

/-- Equivalence relation characterization for `cuntzPositiveSetoid`. -/
@[simp, grind =] lemma cuntzPositiveSetoid_rel_iff {x y : {a : A // 0 ≤ a}} :
    (cuntzPositiveSetoid A).r x y ↔ CuntzEquiv x.val y.val := Iff.rfl

/-- Power equivalence $a \sim_{\mathrm{Cu}} a^r$ on $A_+$ for $r > 0$. -/
theorem cuntzEquiv_rpow {a : A} (ha : 0 ≤ a) {r : ℝ} (hr : 0 < r) :
    CuntzEquiv a (cfcₙ (fun t : ℝ ↦ max t 0 ^ r) a) :=
  ⟨by simpa only [cfcₙ_max_rpow_one_eq_self ha] using cuntzSubequiv_cfcₙ_rpow ha hr one_pos,
   by simpa only [cfcₙ_max_rpow_one_eq_self ha] using cuntzSubequiv_cfcₙ_rpow ha one_pos hr⟩

/-- Positive square-equivalence $a \sim_{\mathrm{Cu}} a^2$ ($a * a$) for $a \in A_+$. -/
theorem cuntzEquiv_mul_self {a : A} (ha : 0 ≤ a) : CuntzEquiv a (a * a) := by
  have hsq : cfcₙ (fun t : ℝ ↦ max t 0 ^ (2 : ℝ)) a = a * a := by
    conv_rhs => rw [(cfcₙ_id' ℝ a ha.isSelfAdjoint).symm]
    rw [← cfcₙ_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) a continuousOn_id rfl continuousOn_id rfl]
    exact cfcₙ_congr fun t ht ↦ by
      rw [max_eq_left (quasispectrum_nonneg_of_nonneg a ha t ht), Real.rpow_ofNat, sq]
  exact hsq ▸ cuntzEquiv_rpow ha two_pos

/-- Positive scalar invariance $a \sim_{\mathrm{Cu}} \|c\|^2 \cdot a$ for $a \in A_+$, $c \ne 0$. -/
theorem cuntzEquiv_norm_sq_smul {a : A} (ha : 0 ≤ a) {c : ℂ} (hc : c ≠ 0) :
    CuntzEquiv a ((‖c‖ ^ 2 : ℝ) • a) := by
  have hsmul (w : ℂ) (x : A) : star (w • x) * a * (w • x) = (‖w‖ ^ 2 : ℝ) • (star x * a * x) := by
    have hnorm : ((‖w‖ ^ 2 : ℝ) : ℂ) = star w * w := by
      rw [← Complex.normSq_eq_norm_sq, Complex.ext_iff]; simp [Complex.normSq_apply]; ring
    rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.coe_smul,
      hnorm]
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨d, hd⟩ := CuntzSubequiv.refl ha ε hε
    have hc_inv : star (c⁻¹ • d) * ((‖c‖ ^ 2 : ℝ) • a) * (c⁻¹ • d) = star d * a * d := by
      rw [mul_smul_comm (‖c‖ ^ 2 : ℝ) (star (c⁻¹ • d)) a, smul_mul_assoc (‖c‖ ^ 2 : ℝ), hsmul,
        smul_smul, norm_inv, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)),
        one_smul]
    exact ⟨c⁻¹ • d, hc_inv ▸ hd⟩
  · have hpos : 0 < ‖c‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hc)
    obtain ⟨d, hd⟩ := CuntzSubequiv.refl ha (ε / ‖c‖ ^ 2) (div_pos hε hpos)
    exact ⟨c • d, by rw [hsmul, ← smul_sub, norm_smul, Real.norm_of_nonneg hpos.le]
                     exact (lt_div_iff₀' hpos).mp hd⟩

/-- Adjoint symmetry of Cuntz equivalence: $x^* x \sim_{\mathrm{Cu}} x x^*$ for every $x \in A$. -/
theorem cuntzEquiv_star_mul_self_comm (x : A) : CuntzEquiv (star x * x) (x * star x) := by
  have hsub (y : A) : CuntzSubequiv (star y * y) (y * star y) :=
    (cuntzEquiv_mul_self (star_mul_self_nonneg y)).subequiv_left.trans
      ((show (star y * y) * (star y * y) = star y * (y * star y) * y by simp only [mul_assoc]) ▸
        cuntzSubequiv_star_mul_mul (y * star y) y)
  exact ⟨hsub x, by simpa only [star_star] using hsub (star x)⟩

open scoped ComplexOrder in
private lemma loewner_rem_norm_sq_le {a b : A} (ha : 0 ≤ a) (hab : a ≤ b) {η : ℝ} (hη : 0 < η) :
    ‖cfcₙ (ratSatFun η) b * CFC.sqrt a - CFC.sqrt a‖ ^ 2 ≤ η / 4 := by
  have hb : 0 ≤ b := ha.trans hab; let e : A := cfcₙ (ratSatFun η) b
  have he_sa : IsSelfAdjoint e := .cfcₙ; have hsa_sqrt := (CFC.sqrt_nonneg a).isSelfAdjoint
  have he_cont : Continuous (ratSatFun η) := continuous_ratSatFun hη
  rw [← Unitization.norm_inr (𝕜 := ℂ) (e * CFC.sqrt a - CFC.sqrt a),
    show (((e * CFC.sqrt a - CFC.sqrt a : A) : A⁺¹)) = (e - 1 : A⁺¹) * ((CFC.sqrt a : A) : A⁺¹) by
      rw [Unitization.inr_sub, Unitization.inr_mul, sub_mul, one_mul],
    sq, ← CStarRing.norm_self_mul_star]
  have hsa_e1 : IsSelfAdjoint (e - 1 : A⁺¹) := (he_sa.inr ℂ).sub (.one A⁺¹)
  have h1 : ((e - 1 : A⁺¹) * ((CFC.sqrt a : A) : A⁺¹)) * star ((e - 1 : A⁺¹) *
      ((CFC.sqrt a : A) : A⁺¹)) = (e - 1 : A⁺¹) * (a : A⁺¹) * (e - 1 : A⁺¹) := by
    rw [star_mul, hsa_e1.star_eq, ← Unitization.inr_star, hsa_sqrt.star_eq]
    calc (e - 1 : A⁺¹) * ((CFC.sqrt a : A) : A⁺¹) * (((CFC.sqrt a : A) : A⁺¹) * (e - 1 : A⁺¹))
        = (e - 1 : A⁺¹) * (((CFC.sqrt a : A) : A⁺¹) * ((CFC.sqrt a : A) : A⁺¹)) *
            (e - 1 : A⁺¹) := by noncomm_ring
      _ = (e - 1 : A⁺¹) * (a : A⁺¹) * (e - 1 : A⁺¹) := by
          rw [← Unitization.inr_mul, CFC.sqrt_mul_sqrt_self a ha]
  rw [h1]; let remFun : ℝ → ℝ := fun t ↦ η ^ 2 * max t 0 / (max t 0 + η) ^ 2
  have hrem_eq : (e - 1 : A⁺¹) * (b : A⁺¹) * (e - 1 : A⁺¹) = ((cfcₙ remFun b : A) : A⁺¹) := by
    rw [Unitization.real_cfcₙ_eq_cfc_inr b remFun (by simp [remFun]),
      show (e : A⁺¹) = cfc (ratSatFun η) (b : A⁺¹) from
        Unitization.real_cfcₙ_eq_cfc_inr b (ratSatFun η) (ratSatFun_zero η),
      show (1 : A⁺¹) = cfc (fun _ : ℝ ↦ (1 : ℝ)) (b : A⁺¹) from
        (cfc_const_one ℝ (b : A⁺¹) (hb.isSelfAdjoint.inr ℂ)).symm,
      ← cfc_sub (ratSatFun η) (fun _ : ℝ ↦ (1 : ℝ)) (b : A⁺¹)
        he_cont.continuousOn continuousOn_const]
    conv_lhs => enter [1, 2]; rw [(cfc_id' ℝ (b : A⁺¹) (hb.isSelfAdjoint.inr ℂ)).symm]
    rw [← cfc_mul (fun t ↦ ratSatFun η t - 1) (fun t : ℝ ↦ t) (b : A⁺¹)
        ((he_cont.sub continuous_const).continuousOn) continuousOn_id,
      ← cfc_mul (fun t ↦ (ratSatFun η t - 1) * t) (fun t ↦ ratSatFun η t - 1) (b : A⁺¹)
        (((he_cont.sub continuous_const).mul continuous_id).continuousOn)
        ((he_cont.sub continuous_const).continuousOn)]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg ℂ b hb) ht
    have hden : t + η ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos ht0 hη)
    simp only [ratSatFun, remFun, max_eq_left ht0]; field_simp; ring
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (hsa_e1.conjugate_le_conjugate (Unitization.inr_mono ℂ hab))
    (hsa_e1.conjugate_nonneg (Unitization.inr_nonneg ℂ a ha))).trans ?_
  rw [hrem_eq, Unitization.norm_inr]; refine norm_cfcₙ_le fun t _ ↦ ?_
  have hm : 0 ≤ max t 0 := le_max_right t 0
  rw [Real.norm_of_nonneg (by dsimp [remFun]; positivity)]; dsimp [remFun]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (max t 0 - η)]

/-- Loewner monotonicity: $0 \le a \le b$ implies $a \precsim_{\mathrm{Cu}} b$. -/
theorem CuntzSubequiv.of_le {a b : A} (ha : 0 ≤ a) (hab : a ≤ b) : CuntzSubequiv a b := by
  have hb : 0 ≤ b := ha.trans hab; intro ε hε
  let η : ℝ := min 1 (ε ^ 2 / (4 * (‖a‖ + 1) ^ 2)); have hη_pos : 0 < η := by positivity
  let wFun : ℝ → ℝ := fun t ↦ Real.sqrt (max t 0) / (max t 0 + η)
  let w : A := cfcₙ wFun b; let e : A := cfcₙ (ratSatFun η) b; let d : A := w * CFC.sqrt a
  have hw_sa : IsSelfAdjoint w := .cfcₙ; have he_sa : IsSelfAdjoint e := .cfcₙ
  have hsa_sqrt : IsSelfAdjoint (CFC.sqrt a) := (CFC.sqrt_nonneg a).isSelfAdjoint
  have hw_cont : Continuous wFun :=
    Continuous.div (Real.continuous_sqrt.comp (continuous_id.max continuous_const))
      ((continuous_id.max continuous_const).add continuous_const)
      fun t ↦ ne_of_gt (add_pos_of_nonneg_of_pos (le_max_right t 0) hη_pos)
  have he_cont : Continuous (ratSatFun η) := continuous_ratSatFun hη_pos
  have hw0 : wFun 0 = 0 := by simp [wFun]
  have hwbw : w * b * w = e * e := by
    conv_lhs => enter [1, 2]; rw [← cfcₙ_id' ℝ b hb.isSelfAdjoint]
    rw [cfcₙ_conj_self hw_cont hw0 (g := fun t : ℝ ↦ t) continuous_id rfl,
      show e * e = cfcₙ (fun t ↦ ratSatFun η t * ratSatFun η t) b from
        (cfcₙ_mul _ _ b he_cont.continuousOn (ratSatFun_zero η)
          he_cont.continuousOn (ratSatFun_zero η)).symm]
    refine cfcₙ_congr fun t ht ↦ ?_; have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg b hb t ht
    have hden : t + η ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos ht0 hη_pos)
    simp only [wFun, ratSatFun, max_eq_left ht0]; field_simp; rw [Real.sq_sqrt ht0, sq]
  have hd_eq : star d * b * d = star (e * CFC.sqrt a) * (e * CFC.sqrt a) := by
    simp only [d, star_mul, hw_sa.star_eq, he_sa.star_eq, hsa_sqrt.star_eq]
    calc CFC.sqrt a * w * b * (w * CFC.sqrt a)
        = CFC.sqrt a * (w * b * w) * CFC.sqrt a := by noncomm_ring
      _ = CFC.sqrt a * e * (e * CFC.sqrt a) := by rw [hwbw]; noncomm_ring
  have he_norm : ‖e‖ ≤ 1 := norm_cfcₙ_le fun t _ ↦ by
    rw [Real.norm_of_nonneg (ratSatFun_nonneg hη_pos t)]; exact ratSatFun_le_one hη_pos t
  have hsqrt_norm : ‖CFC.sqrt a‖ ^ 2 = ‖a‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, hsa_sqrt.star_eq, CFC.sqrt_mul_sqrt_self a ha]
  have hdiff_norm : ‖e * CFC.sqrt a - CFC.sqrt a‖ ≤ Real.sqrt η / 2 :=
    (Real.le_sqrt_of_sq_le (loewner_rem_norm_sq_le ha hab hη_pos)).trans_eq (by
      rw [Real.sqrt_div hη_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  refine ⟨d, ?_⟩; rw [hd_eq]; nth_rw 3 [(show a = star (CFC.sqrt a) * CFC.sqrt a by
    rw [hsa_sqrt.star_eq, CFC.sqrt_mul_sqrt_self a ha])]
  let u : A := e * CFC.sqrt a; let v : A := CFC.sqrt a
  have hu_norm : ‖u‖ ≤ ‖v‖ := (norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_right he_norm (norm_nonneg _)).trans_eq (one_mul _))
  have hv_le : ‖v‖ ≤ ‖a‖ + 1 := by nlinarith [norm_nonneg v, norm_nonneg a, hsqrt_norm]
  have hsqrt_η : Real.sqrt η ≤ ε / (2 * (‖a‖ + 1)) := by
    have hη_le : η ≤ (ε / (2 * (‖a‖ + 1))) ^ 2 :=
      (show (ε / (2 * (‖a‖ + 1))) ^ 2 = ε ^ 2 / (4 * (‖a‖ + 1) ^ 2) by rw [div_pow]; ring_nf) ▸
        min_le_right _ _
    exact (Real.sqrt_le_sqrt hη_le).trans_eq (Real.sqrt_sq (by positivity))
  have hne : ‖a‖ + 1 ≠ 0 := by positivity
  rw [show star u * u - star v * v = star (u - v) * u + star v * (u - v) by simp [sub_mul, mul_sub]]
  calc ‖star (u - v) * u + star v * (u - v)‖ ≤ ‖star (u - v)‖ * ‖u‖ + ‖star v‖ * ‖u - v‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ 2 * ‖v‖ * ‖u - v‖ := by rw [norm_star, norm_star]; nlinarith [norm_nonneg (u - v)]
    _ ≤ 2 * (‖a‖ + 1) * (Real.sqrt η / 2) := by gcongr
    _ ≤ (‖a‖ + 1) * (ε / (2 * (‖a‖ + 1))) := by
        rw [show 2 * (‖a‖ + 1) * (Real.sqrt η / 2) = (‖a‖ + 1) * Real.sqrt η by ring]; gcongr
    _ < ε := by rw [show (‖a‖ + 1) * (ε / (2 * (‖a‖ + 1))) = ε / 2 by field_simp]; linarith

end PreorderAndEquivalences

end CStarAlgebra
