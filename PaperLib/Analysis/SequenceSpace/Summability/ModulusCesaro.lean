module

public import PaperLib.Analysis.SequenceSpace.Summability.LacunaryCesaro
public import PaperLib.Analysis.SequenceSpace.Summability.ModulusFunction

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Modulus-Modulated Strong Cesàro and Statistical Convergence

This module develops modulus-modulated strong Cesàro convergence $N^f(X)$ and Aizpuru–Listán-García–
Rambla-Barreno $f$-statistical convergence $S^f(X)$ in seminormed and normed abelian groups, proves
the general inclusion hierarchy $N^f(X) \subseteq N(X)$, $N^f(X) \subseteq S^f(X)$, and
$S^f(X) \subseteq S(X)$ together with uniqueness of limits for arbitrary Nakano–Maddox modulus
functions, and establishes the León-Saavedra–Listán-García–Pérez Fernández–Romero de la Rosa
compatibility equivalence: in any non-trivial normed abelian group $X$, $N^f(X) = N(X)$ (and
likewise $S^f(X) = S(X)$) holds if and only if $f$ is a compatible modulus function. Concrete
non-compatible unbounded moduli (`Real.lambertW` and $t \mapsto \ln(t + 1)$) witness strict
inclusions $N^{W_0}(\mathbb{R}) \subsetneq N(\mathbb{R})$ and
$S^{\ln(\cdot + 1)}(\mathbb{R}) \subsetneq S(\mathbb{R})$.

## Main definitions

* **Modulus-modulated convergence and sequence spaces**:
  `PaperLib.SequenceSpace.TendstoModulusCesaro`, `PaperLib.SequenceSpace.modulusCesaroSpace`,
  `PaperLib.SequenceSpace.TendstoModulusStat`, `PaperLib.SequenceSpace.modulusStatSpace`.

## Main results

* **Unfolding and identity specializations**:
  `PaperLib.SequenceSpace.tendstoModulusCesaro_def`,
  `PaperLib.SequenceSpace.tendstoModulusCesaro_iff`,
  `PaperLib.SequenceSpace.modulusCesaroSpace_def`,
  `PaperLib.SequenceSpace.mem_modulusCesaroSpace_iff`,
  `PaperLib.SequenceSpace.tendstoModulusStat_def`,
  `PaperLib.SequenceSpace.tendstoModulusStat_iff`,
  `PaperLib.SequenceSpace.modulusStatSpace_def`,
  `PaperLib.SequenceSpace.mem_modulusStatSpace_iff`,
  `PaperLib.SequenceSpace.tendstoModulusCesaro_id_iff`,
  `PaperLib.SequenceSpace.modulusCesaroSpace_id`,
  `PaperLib.SequenceSpace.tendstoModulusStat_id_iff`,
  `PaperLib.SequenceSpace.modulusStatSpace_id`, `PaperLib.SequenceSpace.tendstoModulusCesaro_const`,
  `PaperLib.SequenceSpace.tendstoModulusStat_const`,
  `PaperLib.SequenceSpace.TendstoModulusStat.of_tendsto`,
  `PaperLib.SequenceSpace.TendstoModulusCesaro.of_tendsto`.
* **General inclusions and uniqueness of limits**:
  `PaperLib.SequenceSpace.TendstoModulusCesaro.tendstoStrongCesaro`,
  `PaperLib.SequenceSpace.modulusCesaroSpace_subset_strongCesaroSpace`,
  `PaperLib.SequenceSpace.TendstoModulusCesaro.tendstoModulusStat`,
  `PaperLib.SequenceSpace.modulusCesaroSpace_subset_modulusStatSpace`,
  `PaperLib.SequenceSpace.TendstoModulusStat.tendstoStat`,
  `PaperLib.SequenceSpace.modulusStatSpace_subset_statSpace`,
  `PaperLib.SequenceSpace.TendstoModulusStat.unique`,
  `PaperLib.SequenceSpace.TendstoModulusCesaro.unique`.
* **Compatibility equivalence and strict-inclusion witnesses**:
  `PaperLib.SequenceSpace.TendstoStrongCesaro.tendstoModulusCesaro`,
  `PaperLib.SequenceSpace.tendstoModulusCesaro_iff_tendstoStrongCesaro`,
  `PaperLib.SequenceSpace.modulusCesaroSpace_eq_strongCesaroSpace_of_isCompatibleModulus`,
  `PaperLib.SequenceSpace.TendstoStat.tendstoModulusStat`,
  `PaperLib.SequenceSpace.tendstoModulusStat_iff_tendstoStat`,
  `PaperLib.SequenceSpace.modulusStatSpace_eq_statSpace_of_isCompatibleModulus`,
  `PaperLib.SequenceSpace.isCompatibleModulus_of_modulusStatSpace_eq_statSpace`,
  `PaperLib.SequenceSpace.isCompatibleModulus_of_modulusCesaroSpace_eq_strongCesaroSpace`,
  `PaperLib.SequenceSpace.modulusStatSpace_eq_statSpace_iff`,
  `PaperLib.SequenceSpace.modulusCesaroSpace_eq_strongCesaroSpace_iff`,
  `PaperLib.SequenceSpace.modulusCesaroSpace_lambertW_ssubset_strongCesaroSpace`,
  `PaperLib.SequenceSpace.modulusStatSpace_log_add_one_ssubset_statSpace`.

## References

* J. A. Fridy, *On statistical convergence*, Analysis **5** (1985), no. 4, 301–313,
  `doi:10.1524/anly.1985.5.4.301`.
* I. J. Maddox, *Sequence spaces defined by a modulus*, Math. Proc. Cambridge Philos. Soc. **100**
  (1986), no. 1, 161–166, `doi:10.1017/s0305004100065968`.
* J. Connor, *On strong matrix summability with respect to a modulus and statistical convergence*,
  Canad. Math. Bull. **32** (1989), no. 2, 194–198, `doi:10.4153/cmb-1989-029-3`.
* H. I. Miller, *A measure theoretical subsequence characterization of statistical convergence*,
  Trans. Amer. Math. Soc. **347** (1995), no. 5, 1811–1819, `doi:10.1090/s0002-9947-1995-1260176-6`.
* J. Boos and P. Cass, *Classical and Modern Methods in Summability*, Oxford University Press
  (2000), `doi:10.1093/oso/9780198501657.001.0001`.
* N. L. Carothers, *A Short Course on Banach Space Theory*, Cambridge University Press (2004),
  `doi:10.1017/cbo9780511614057`.
* A. Aizpuru, M. C. Listán-García, and F. Rambla-Barreno, *Density by moduli and statistical
  convergence*, Quaest. Math. **37** (2014), no. 4, 525–530, `doi:10.2989/16073606.2014.894682`.
* F. León-Saavedra, M. C. Listán-García, F. J. Pérez Fernández, and M. P. Romero de la Rosa,
  *On statistical convergence with respect to a modulus*, 2020.
* María del Pilar Romero de la Rosa, *On lacunary statistical convergence and lacunary stron
  Ces\`aro convergence by moduli*, arXiv:2302.10218 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Set
open scoped Topology

namespace PaperLib.SequenceSpace

/-! ### Modulus-modulated strong Cesàro and statistical convergence -/

section Defs

/-- A sequence $x : \mathbb{N} \to X$ is $f$-strong Cesàro convergent to $L \in X$ if
$\frac{1}{f(n)} f\bigl(\sum_{k=1}^n \|x_k - L\|\bigr) \to 0$ as $n \to \infty$. -/
def TendstoModulusCesaro {X : Type*} [SeminormedAddCommGroup X]
    (f : ℝ → ℝ) (x : ℕ → X) (L : X) : Prop :=
  Tendsto (fun n : ℕ ↦ f (∑ k ∈ Finset.Icc 1 n, ‖x k - L‖) / f (n : ℝ)) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.SequenceSpace.TendstoModulusCesaro`. -/
theorem tendstoModulusCesaro_def {X : Type*} [SeminormedAddCommGroup X]
    (f : ℝ → ℝ) (x : ℕ → X) (L : X) :
    TendstoModulusCesaro f x L ↔
      Tendsto (fun n : ℕ ↦ f (∑ k ∈ Finset.Icc 1 n, ‖x k - L‖) / f (n : ℝ)) atTop (𝓝 0) :=
  Iff.rfl

@[grind =]
theorem tendstoModulusCesaro_iff {X : Type*} [SeminormedAddCommGroup X]
    (f : ℝ → ℝ) (x : ℕ → X) (L : X) :
    TendstoModulusCesaro f x L ↔
      Tendsto (fun n : ℕ ↦ f (∑ k ∈ Finset.Icc 1 n, ‖x k - L‖) / f (n : ℝ)) atTop (𝓝 0) :=
  Iff.rfl

/-- The space $N^f(X)$ of $f$-strong Cesàro convergent sequences in a seminormed abelian group
$X$. -/
def modulusCesaroSpace (f : ℝ → ℝ) (X : Type*) [SeminormedAddCommGroup X] : Set (ℕ → X) :=
  {x | ∃ L, TendstoModulusCesaro f x L}

/-- Definitional unfolding of `PaperLib.SequenceSpace.modulusCesaroSpace`. -/
theorem modulusCesaroSpace_def (f : ℝ → ℝ) (X : Type*) [SeminormedAddCommGroup X] :
    modulusCesaroSpace f X = {x | ∃ L, TendstoModulusCesaro f x L} := by
  rfl

@[grind =]
theorem mem_modulusCesaroSpace_iff {X : Type*} [SeminormedAddCommGroup X]
    (f : ℝ → ℝ) (x : ℕ → X) :
    x ∈ modulusCesaroSpace f X ↔ ∃ L, TendstoModulusCesaro f x L :=
  Iff.rfl

/-- A sequence $x : \mathbb{N} \to X$ is $f$-statistically convergent to $L \in X$ (in the sense
of Aizpuru, Listán-García, and Rambla-Barreno) if for every $\varepsilon > 0$,
$\frac{1}{f(n)} f\bigl(\#\{1 \le k \le n : \|x_k - L\| > \varepsilon\}\bigr) \to 0$ as
$n \to \infty$. -/
def TendstoModulusStat {X : Type*} [SeminormedAddCommGroup X]
    (f : ℝ → ℝ) (x : ℕ → X) (L : X) : Prop :=
  ∀ ε > 0, Tendsto (fun n : ℕ ↦
    f (((Finset.Icc 1 n).filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ) / f (n : ℝ)) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.SequenceSpace.TendstoModulusStat`. -/
theorem tendstoModulusStat_def {X : Type*} [SeminormedAddCommGroup X]
    (f : ℝ → ℝ) (x : ℕ → X) (L : X) :
    TendstoModulusStat f x L ↔ ∀ ε > 0, Tendsto (fun n : ℕ ↦
      f (((Finset.Icc 1 n).filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ) / f (n : ℝ)) atTop (𝓝 0) :=
  Iff.rfl

@[grind =]
theorem tendstoModulusStat_iff {X : Type*} [SeminormedAddCommGroup X]
    (f : ℝ → ℝ) (x : ℕ → X) (L : X) :
    TendstoModulusStat f x L ↔ ∀ ε > 0, Tendsto (fun n : ℕ ↦
      f (((Finset.Icc 1 n).filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ) / f (n : ℝ)) atTop (𝓝 0) :=
  Iff.rfl

/-- The space $S^f(X)$ of $f$-statistically convergent sequences in a seminormed abelian group
$X$. -/
def modulusStatSpace (f : ℝ → ℝ) (X : Type*) [SeminormedAddCommGroup X] : Set (ℕ → X) :=
  {x | ∃ L, TendstoModulusStat f x L}

/-- Definitional unfolding of `PaperLib.SequenceSpace.modulusStatSpace`. -/
theorem modulusStatSpace_def (f : ℝ → ℝ) (X : Type*) [SeminormedAddCommGroup X] :
    modulusStatSpace f X = {x | ∃ L, TendstoModulusStat f x L} := by
  rfl

@[grind =]
theorem mem_modulusStatSpace_iff {X : Type*} [SeminormedAddCommGroup X]
    (f : ℝ → ℝ) (x : ℕ → X) :
    x ∈ modulusStatSpace f X ↔ ∃ L, TendstoModulusStat f x L :=
  Iff.rfl

/-- Specialization of $f$-strong Cesàro convergence to the identity modulus $t \mapsto t$ recovers
strong Cesàro convergence. -/
@[simp]
theorem tendstoModulusCesaro_id_iff {X : Type*} [SeminormedAddCommGroup X]
    (x : ℕ → X) (L : X) :
    TendstoModulusCesaro (fun t : ℝ ↦ t) x L ↔ TendstoStrongCesaro x L := by
  rw [tendstoModulusCesaro_def, tendstoStrongCesaro_def]

/-- For the identity modulus $t \mapsto t$, $N^{\mathrm{id}}(X) = N(X)$. -/
@[simp]
theorem modulusCesaroSpace_id (X : Type*) [SeminormedAddCommGroup X] :
    modulusCesaroSpace (fun t : ℝ ↦ t) X = strongCesaroSpace X := by
  ext x
  simp only [mem_modulusCesaroSpace_iff, mem_strongCesaroSpace_iff, tendstoModulusCesaro_id_iff]

/-- Specialization of $f$-statistical convergence to the identity modulus $t \mapsto t$ recovers
statistical convergence. -/
@[simp]
theorem tendstoModulusStat_id_iff {X : Type*} [SeminormedAddCommGroup X]
    (x : ℕ → X) (L : X) :
    TendstoModulusStat (fun t : ℝ ↦ t) x L ↔ TendstoStat x L := by
  rw [tendstoModulusStat_def, tendstoStat_def]

/-- For the identity modulus $t \mapsto t$, $S^{\mathrm{id}}(X) = S(X)$. -/
@[simp]
theorem modulusStatSpace_id (X : Type*) [SeminormedAddCommGroup X] :
    modulusStatSpace (fun t : ℝ ↦ t) X = statSpace X := by
  ext x
  simp only [mem_modulusStatSpace_iff, mem_statSpace_iff, tendstoModulusStat_id_iff]

/-- For every modulus function $f$, the constant sequence $k \mapsto L$ is $f$-strong Cesàro
convergent to $L$. -/
theorem tendstoModulusCesaro_const {X : Type*} [SeminormedAddCommGroup X] {f : ℝ → ℝ}
    (hf : IsModulusFunction f) (L : X) :
    TendstoModulusCesaro f (fun _ ↦ L) L := by
  rw [tendstoModulusCesaro_def]
  simp [hf.map_zero]

/-- For every modulus function $f$, the constant sequence $k \mapsto L$ is $f$-statistically
convergent to $L$. -/
theorem tendstoModulusStat_const {X : Type*} [SeminormedAddCommGroup X] {f : ℝ → ℝ}
    (hf : IsModulusFunction f) (L : X) :
    TendstoModulusStat f (fun _ ↦ L) L := by
  intro ε hε
  refine tendsto_const_nhds.congr fun n ↦ ?_
  have h0 : ((Finset.Icc 1 n).filter (fun _ ↦ ε < ‖L - L‖)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro _ _
    simp [hε.not_gt]
  simp only [h0, Nat.cast_zero, hf.map_zero, zero_div]

/-- For every unbounded modulus function $f$, ordinary convergence $x_k \to L$ implies
$f$-statistical convergence to $L$. -/
theorem TendstoModulusStat.of_tendsto {X : Type*} [SeminormedAddCommGroup X]
    {f : ℝ → ℝ} {x : ℕ → X} {L : X}
    (hf : IsUnboundedModulus f) (hx : Tendsto x atTop (𝓝 L)) :
    TendstoModulusStat f x L := by
  intro ε hε
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp (tendsto_iff_norm_sub_tendsto_zero.mp hx) ε hε
  have hsub : ∀ n : ℕ,
      (Finset.Icc 1 n).filter (fun k ↦ ε < ‖x k - L‖) ⊆ Finset.range N := by
    intro n k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_range]
    by_contra hge
    have hlt := hN k (not_lt.mp hge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    exact (lt_irrefl ε (hk.2.trans hlt)).elim
  have hdiv : Tendsto (fun n : ℕ ↦ f (N : ℝ) / f (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hf.tendsto_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ?_ hdiv
  · exact Eventually.of_forall fun n ↦
      div_nonneg (hf.isModulusFunction.nonneg (Nat.cast_nonneg _))
        (hf.isModulusFunction.nonneg (Nat.cast_nonneg _))
  · exact Eventually.of_forall fun n ↦
      div_le_div_of_nonneg_right
        (hf.isModulusFunction.mono (Nat.cast_nonneg _)
          (Nat.cast_le.mpr ((Finset.card_le_card (hsub n)).trans (by simp))))
        (hf.isModulusFunction.nonneg (Nat.cast_nonneg _))

end Defs

/-! ### General inclusions and uniqueness of limits -/

section InclusionsAndUniqueness

private lemma tendsto_div_nat_zero_of_tendsto_modulus_div_zero {f : ℝ → ℝ}
    (hf : IsModulusFunction f) {A : ℕ → ℝ} (hA : ∀ n, 0 ≤ A n)
    (hlim : Tendsto (fun n : ℕ ↦ f (A n) / f (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ A n / (n : ℝ)) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun n ↦
      ha.trans_le (div_nonneg (hA n) (Nat.cast_nonneg n)),
    fun δ hδ ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_nat_gt (1 / δ)
  have hp_pos : (0 : ℝ) < p := (one_div_pos.mpr hδ).trans hp
  have hinv_lt : 1 / (p : ℝ) < δ := (one_div_lt hp_pos hδ).mpr hp
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (Iio_mem_nhds (one_div_pos.mpr hp_pos))]
    with n hn hfn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlt_inv : A n / (n : ℝ) < 1 / (p : ℝ) := by
    by_contra hge
    have hle_mul : (n : ℝ) ≤ (p : ℝ) * A n := by
      have h1 : 1 / (p : ℝ) ≤ A n / (n : ℝ) := not_lt.mp hge
      rw [div_le_div_iff₀ hp_pos hn_pos, one_mul, mul_comm] at h1
      exact h1
    have hfn_le : f (n : ℝ) ≤ (p : ℝ) * f (A n) :=
      (hf.mono hn_pos.le hle_mul).trans (hf.natMul_le p (hA n))
    have hge_f : 1 / (p : ℝ) ≤ f (A n) / f (n : ℝ) := by
      rw [div_le_div_iff₀ hp_pos (hf.pos hn_pos), one_mul, mul_comm]
      exact hfn_le
    exact (not_le_of_gt hfn hge_f).elim
  exact hlt_inv.trans hinv_lt

section SeminormedInclusions

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Every $f$-strong Cesàro limit for a modulus function $f$ is a strong Cesàro limit. -/
theorem TendstoModulusCesaro.tendstoStrongCesaro {f : ℝ → ℝ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (h : TendstoModulusCesaro f x L) :
    TendstoStrongCesaro x L :=
  tendsto_div_nat_zero_of_tendsto_modulus_div_zero hf
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) h

/-- For every modulus function $f$, $N^f(X) \subseteq N(X)$. -/
theorem modulusCesaroSpace_subset_strongCesaroSpace {f : ℝ → ℝ} (hf : IsModulusFunction f) :
    modulusCesaroSpace f X ⊆ strongCesaroSpace X :=
  fun _ ⟨L, hL⟩ ↦ ⟨L, hL.tendstoStrongCesaro hf⟩

/-- Every $f$-strong Cesàro limit for a modulus function $f$ is an $f$-statistical limit. -/
theorem TendstoModulusCesaro.tendstoModulusStat {f : ℝ → ℝ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (h : TendstoModulusCesaro f x L) :
    TendstoModulusStat f x L := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm_pos_real : (0 : ℝ) < m := (one_div_pos.mpr hε).trans hm
  have hm_pos : 0 < m := Nat.cast_pos.mp hm_pos_real
  have hinv_lt : (m : ℝ)⁻¹ < ε := by
    rw [← one_div]
    exact (one_div_lt hm_pos_real hε).mpr hm
  have hmul : Tendsto (fun n : ℕ ↦
      (m : ℝ) * (f (∑ k ∈ Finset.Icc 1 n, ‖x k - L‖) / f (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul (m : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun n ↦
      div_nonneg (hf.nonneg (Nat.cast_nonneg _)) (hf.nonneg (Nat.cast_nonneg _)))
    (Eventually.of_forall fun n ↦ ?_) hmul
  let C : ℝ := (((Finset.Icc 1 n).filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ)
  let S : ℝ := ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖
  have hC_div_le : C / (m : ℝ) ≤ S := by
    calc C / (m : ℝ)
        = ∑ _k ∈ (Finset.Icc 1 n).filter (fun k ↦ ε < ‖x k - L‖), (m : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ ε < ‖x k - L‖), ‖x k - L‖ :=
          Finset.sum_le_sum fun k hk ↦ (hinv_lt.trans (Finset.mem_filter.mp hk).2).le
      _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ norm_nonneg _
  have hfC_le : f C ≤ (m : ℝ) * f S := by
    have h1 : f C / (m : ℝ) ≤ f (C / (m : ℝ)) := hf.div_nat_ge hm_pos (Nat.cast_nonneg _)
    have h2 : f (C / (m : ℝ)) ≤ f S :=
      hf.mono (div_nonneg (Nat.cast_nonneg _) hm_pos_real.le) hC_div_le
    exact (div_le_iff₀' hm_pos_real).mp (h1.trans h2)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hfC_le (hf.nonneg (Nat.cast_nonneg n))

/-- For every modulus function $f$, $N^f(X) \subseteq S^f(X)$. -/
theorem modulusCesaroSpace_subset_modulusStatSpace {f : ℝ → ℝ} (hf : IsModulusFunction f) :
    modulusCesaroSpace f X ⊆ modulusStatSpace f X :=
  fun _ ⟨L, hL⟩ ↦ ⟨L, hL.tendstoModulusStat hf⟩

/-- Every $f$-statistical limit for a modulus function $f$ is a statistical limit. -/
theorem TendstoModulusStat.tendstoStat {f : ℝ → ℝ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (h : TendstoModulusStat f x L) :
    TendstoStat x L :=
  (tendstoStat_iff x L).mpr fun ε hε ↦ tendsto_div_nat_zero_of_tendsto_modulus_div_zero hf
    (fun _ ↦ Nat.cast_nonneg _) (h ε hε)

/-- For every modulus function $f$, $S^f(X) \subseteq S(X)$. -/
theorem modulusStatSpace_subset_statSpace {f : ℝ → ℝ} (hf : IsModulusFunction f) :
    modulusStatSpace f X ⊆ statSpace X :=
  fun _ ⟨L, hL⟩ ↦ ⟨L, hL.tendstoStat hf⟩

end SeminormedInclusions

section NormedUniqueness

variable {X : Type*} [NormedAddCommGroup X]

/-- In a normed abelian group, $f$-statistical limits are unique for any modulus function $f$. -/
theorem TendstoModulusStat.unique {f : ℝ → ℝ} {x : ℕ → X} {L₁ L₂ : X}
    (hf : IsModulusFunction f) (h₁ : TendstoModulusStat f x L₁)
    (h₂ : TendstoModulusStat f x L₂) : L₁ = L₂ :=
  (h₁.tendstoStat hf).unique (h₂.tendstoStat hf)

/-- In a normed abelian group, $f$-strong Cesàro limits are unique for any modulus function $f$. -/
theorem TendstoModulusCesaro.unique {f : ℝ → ℝ} {x : ℕ → X} {L₁ L₂ : X}
    (hf : IsModulusFunction f) (h₁ : TendstoModulusCesaro f x L₁)
    (h₂ : TendstoModulusCesaro f x L₂) : L₁ = L₂ :=
  (h₁.tendstoStrongCesaro hf).unique (h₂.tendstoStrongCesaro hf)

end NormedUniqueness

end InclusionsAndUniqueness

/-! ### Compatibility equivalence and strict-inclusion witnesses -/

section CompatibilityEquivalence

private lemma tendsto_modulus_div_zero_of_tendsto_div_nat_zero {f : ℝ → ℝ}
    (hf : IsModulusFunction f) (hcomp : IsCompatibleModulus f) {A : ℕ → ℝ} (hA : ∀ n, 0 ≤ A n)
    (hlim : Tendsto (fun n : ℕ ↦ A n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ f (A n) / f (n : ℝ)) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun n ↦
      ha.trans_le (div_nonneg (hf.nonneg (hA n)) (hf.nonneg (Nat.cast_nonneg n))),
    fun δ hδ ↦ ?_⟩
  obtain ⟨ε', hε', hev₁⟩ := hf.isCompatibleModulus_iff_eventually.mp hcomp δ hδ
  filter_upwards [eventually_gt_atTop 0, hev₁, hlim.eventually (Iio_mem_nhds hε')]
    with n hn h1 h2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hAn_le : A n ≤ (n : ℝ) * ε' := by linarith [(div_lt_iff₀ hn_pos).mp h2]
  exact (div_le_div_of_nonneg_right (hf.mono (hA n) hAn_le) (hf.nonneg hn_pos.le)).trans_lt h1

section ForwardCompatibility

variable {X : Type*} [SeminormedAddCommGroup X]

/-- For a compatible modulus function $f$, every strong Cesàro limit is an $f$-strong Cesàro
limit. -/
theorem TendstoStrongCesaro.tendstoModulusCesaro {f : ℝ → ℝ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (hcomp : IsCompatibleModulus f) (h : TendstoStrongCesaro x L) :
    TendstoModulusCesaro f x L :=
  tendsto_modulus_div_zero_of_tendsto_div_nat_zero hf hcomp
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) h

/-- For a compatible modulus function $f$, ordinary convergence $x_k \to L$ implies $f$-strong
Cesàro convergence to $L$. -/
theorem TendstoModulusCesaro.of_tendsto {f : ℝ → ℝ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (hcomp : IsCompatibleModulus f) (hx : Tendsto x atTop (𝓝 L)) :
    TendstoModulusCesaro f x L :=
  (TendstoStrongCesaro.of_tendsto hx).tendstoModulusCesaro hf hcomp

/-- For a compatible modulus function $f$, $f$-strong Cesàro convergence to $L$ is equivalent to
strong Cesàro convergence to $L$. -/
theorem tendstoModulusCesaro_iff_tendstoStrongCesaro {f : ℝ → ℝ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (hcomp : IsCompatibleModulus f) :
    TendstoModulusCesaro f x L ↔ TendstoStrongCesaro x L :=
  ⟨fun h ↦ h.tendstoStrongCesaro hf, fun h ↦ h.tendstoModulusCesaro hf hcomp⟩

/-- For a compatible modulus function $f$, $N^f(X) = N(X)$. -/
theorem modulusCesaroSpace_eq_strongCesaroSpace_of_isCompatibleModulus {f : ℝ → ℝ}
    (hf : IsModulusFunction f) (hcomp : IsCompatibleModulus f) :
    modulusCesaroSpace f X = strongCesaroSpace X :=
  Set.Subset.antisymm (modulusCesaroSpace_subset_strongCesaroSpace hf)
    fun _ ⟨L, hL⟩ ↦ ⟨L, hL.tendstoModulusCesaro hf hcomp⟩

/-- For a compatible modulus function $f$, every statistical limit is an $f$-statistical limit. -/
theorem TendstoStat.tendstoModulusStat {f : ℝ → ℝ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (hcomp : IsCompatibleModulus f) (h : TendstoStat x L) :
    TendstoModulusStat f x L :=
  fun ε hε ↦ tendsto_modulus_div_zero_of_tendsto_div_nat_zero hf hcomp
    (fun _ ↦ Nat.cast_nonneg _) ((tendstoStat_iff x L).mp h ε hε)

/-- For a compatible modulus function $f$, $f$-statistical convergence to $L$ is equivalent to
statistical convergence to $L$. -/
theorem tendstoModulusStat_iff_tendstoStat {f : ℝ → ℝ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (hcomp : IsCompatibleModulus f) :
    TendstoModulusStat f x L ↔ TendstoStat x L :=
  ⟨fun h ↦ h.tendstoStat hf, fun h ↦ h.tendstoModulusStat hf hcomp⟩

/-- For a compatible modulus function $f$, $S^f(X) = S(X)$. -/
theorem modulusStatSpace_eq_statSpace_of_isCompatibleModulus {f : ℝ → ℝ}
    (hf : IsModulusFunction f) (hcomp : IsCompatibleModulus f) :
    modulusStatSpace f X = statSpace X :=
  Set.Subset.antisymm (modulusStatSpace_subset_statSpace hf)
    fun _ ⟨L, hL⟩ ↦ ⟨L, hL.tendstoModulusStat hf hcomp⟩

end ForwardCompatibility

section ConverseCompatibility

private lemma exists_block_params_of_not_isCompatibleModulus {f : ℝ → ℝ}
    (hf : IsModulusFunction f) (hnot : ¬ IsCompatibleModulus f) :
    ∃ (c : ℝ) (n m : ℕ → ℕ), 0 < c ∧
      (∀ j : ℕ, 16 ≤ n j) ∧
      (∀ j : ℕ, 4 ^ (j + 3) * n j < n (j + 1)) ∧
      (∀ j : ℕ, 2 ^ (j + 2) ≤ n j) ∧
      (∀ J : ℕ, 2 ^ J * (∑ i ∈ Finset.range J, n i) ≤ n J) ∧
      (∀ j : ℕ, 2 * m j < n j) ∧
      (∀ j : ℕ, (n j : ℝ) * ((1 / 2 : ℝ) ^ (j + 2)) < (m j : ℝ)) ∧
      (∀ j : ℕ, (m j : ℝ) ≤ (n j : ℝ) * ((1 / 2 : ℝ) ^ (j + 2)) + 1) ∧
      (∀ j : ℕ, c ≤ f ((n j : ℝ) * ((1 / 2 : ℝ) ^ (j + 2))) / f (n j : ℝ)) := by
  have hex_c : ∃ c > 0, ∀ ε > 0, ∃ᶠ k : ℕ in atTop, c ≤ f ((k : ℝ) * ε) / f (k : ℝ) := by
    by_contra h
    refine hnot (hf.isCompatibleModulus_iff_eventually.mpr fun δ hδ ↦ ?_)
    by_contra h2
    refine h ⟨δ, hδ, fun ε hε ↦ ?_⟩
    have hfreq_not : ∃ᶠ k : ℕ in atTop, ¬ (f ((k : ℝ) * ε) / f (k : ℝ) < δ) :=
      Filter.not_eventually.mp fun hev ↦ h2 ⟨ε, hε, hev⟩
    exact hfreq_not.mono fun _ hk ↦ not_lt.mp hk
  obtain ⟨c, hc_pos, hc_freq⟩ := hex_c
  let ε : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + 2)
  have hfreq : ∀ (j M : ℕ), ∃ k ≥ M, c ≤ f ((k : ℝ) * ε j) / f (k : ℝ) := fun j M ↦ by
    obtain ⟨k, hk1, hk2⟩ :=
      ((hc_freq (ε j) (by positivity)).and_eventually (eventually_ge_atTop M)).exists
    exact ⟨k, hk2, hk1⟩
  have hstep : ∀ (j prev : ℕ), ∃ k : ℕ, 4 ^ (j + 3) * prev < k ∧
      c ≤ f ((k : ℝ) * ε (j + 1)) / f (k : ℝ) := fun j prev ↦ by
    obtain ⟨k, hk_ge, hk_c⟩ := hfreq (j + 1) (4 ^ (j + 3) * prev + 1)
    exact ⟨k, hk_ge, hk_c⟩
  let nseq : ℕ → ℕ := Nat.rec (hfreq 0 16).choose (fun j prev ↦ (hstep j prev).choose)
  have hn0 : 16 ≤ nseq 0 := (hfreq 0 16).choose_spec.1
  have hn_step : ∀ j : ℕ, 4 ^ (j + 3) * nseq j < nseq (j + 1) :=
    fun j ↦ (hstep j (nseq j)).choose_spec.1
  have hn_ratio : ∀ j : ℕ, c ≤ f (Nat.cast (nseq j) * ε j) / f (Nat.cast (nseq j)) := by
    intro j
    cases j with
    | zero => exact (hfreq 0 16).choose_spec.2
    | succ j => exact (hstep j (nseq j)).choose_spec.2
  have hn16 : ∀ j : ℕ, 16 ≤ nseq j := by
    intro j
    induction j with
    | zero => exact hn0
    | succ j ih =>
      have hpow : 1 ≤ 4 ^ (j + 3) := Nat.one_le_pow _ _ (by omega)
      have hmul : 16 ≤ 4 ^ (j + 3) * nseq j := (Nat.one_mul 16) ▸ Nat.mul_le_mul hpow ih
      exact hmul.trans (hn_step j).le
  have hn_pow : ∀ j : ℕ, 2 ^ (j + 2) ≤ nseq j := by
    intro j
    induction j with
    | zero =>
      change 4 ≤ nseq 0
      omega
    | succ j ih =>
      have h2le : 2 ≤ 4 ^ (j + 3) :=
        (by norm_num : 2 ≤ 4 ^ 1).trans (Nat.pow_le_pow_right (by omega) (by omega))
      calc 2 ^ (j + 3) = 2 * 2 ^ (j + 2) := by rw [pow_succ']
        _ ≤ 4 ^ (j + 3) * nseq j := Nat.mul_le_mul h2le ih
        _ ≤ nseq (j + 1) := (hn_step j).le
  have hn_sum : ∀ J : ℕ, 2 ^ J * (∑ i ∈ Finset.range J, nseq i) ≤ nseq J := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      have hsum_le : ∑ i ∈ Finset.range J, nseq i ≤ nseq J :=
        (Nat.le_mul_of_pos_left _ (by positivity)).trans ih
      have hsum_succ : ∑ i ∈ Finset.range (J + 1), nseq i ≤ 2 * nseq J := by
        rw [Finset.sum_range_succ]; omega
      have hpow_le : 2 ^ (J + 2) ≤ 4 ^ (J + 3) :=
        (Nat.pow_le_pow_left (by omega) (J + 2)).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      calc 2 ^ (J + 1) * (∑ i ∈ Finset.range (J + 1), nseq i)
          ≤ 2 ^ (J + 1) * (2 * nseq J) := Nat.mul_le_mul_left _ hsum_succ
        _ = 2 ^ (J + 2) * nseq J := by rw [pow_succ]; ring
        _ ≤ 4 ^ (J + 3) * nseq J := Nat.mul_le_mul_right _ hpow_le
        _ ≤ nseq (J + 1) := (hn_step J).le
  let m : ℕ → ℕ := fun j ↦ ⌊(Nat.cast (nseq j) : ℝ) * ε j⌋₊ + 1
  have hm_gt : ∀ j : ℕ, (Nat.cast (nseq j) : ℝ) * ε j < (m j : ℝ) := fun j ↦ by
    dsimp only [m]
    rw [Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  have hm_le : ∀ j : ℕ, (m j : ℝ) ≤ (Nat.cast (nseq j) : ℝ) * ε j + 1 := fun j ↦ by
    dsimp only [m]
    rw [Nat.cast_add_one]
    exact add_le_add_left
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (by positivity))) 1
  have hm_two_lt : ∀ j : ℕ, 2 * m j < nseq j := fun j ↦ by
    have hε_q : ε j ≤ 1 / 4 := by
      calc ε j = (1 / 2 : ℝ) ^ (j + 2) := rfl
        _ ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    have hn16_real : (16 : ℝ) ≤ (Nat.cast (nseq j) : ℝ) := by exact_mod_cast hn16 j
    have hmul_le : (Nat.cast (nseq j) : ℝ) * ε j ≤ (Nat.cast (nseq j) : ℝ) * (1 / 4) :=
      mul_le_mul_of_nonneg_left hε_q (Nat.cast_nonneg _)
    have hcast : ((2 * m j : ℕ) : ℝ) < (Nat.cast (nseq j) : ℝ) := by
      push_cast
      linarith [hm_le j]
    exact Nat.cast_lt.mp hcast
  exact ⟨c, nseq, m, hc_pos, hn16, hn_step, hn_pow, hn_sum, hm_two_lt, hm_gt, hm_le, hn_ratio⟩

private lemma tendstoStrongCesaro_block_counterexample {X : Type*} [NormedAddCommGroup X]
    {n m : ℕ → ℕ} {x₀ : X}
    (hn_step : ∀ j : ℕ, 4 ^ (j + 3) * n j < n (j + 1))
    (hn_pow : ∀ j : ℕ, 2 ^ (j + 2) ≤ n j)
    (hn_sum : ∀ J : ℕ, 2 ^ J * (∑ i ∈ Finset.range J, n i) ≤ n J)
    (hm_two_lt : ∀ j : ℕ, 2 * m j < n j)
    (hm_le : ∀ j : ℕ, (m j : ℝ) ≤ (n j : ℝ) * ((1 / 2 : ℝ) ^ (j + 2)) + 1)
    {x : ℕ → X} (hx_norm : ∀ k, ‖x k‖ ≤ ‖x₀‖)
    (hx_supp : ∀ k, x k ≠ 0 → ∃ i : ℕ, k ∈ Finset.Ioc (n i - m i) (n i)) :
    TendstoStrongCesaro x 0 := by
  classical
  have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun j ↦ by
    have h1 : 1 ≤ 4 ^ (j + 3) := Nat.one_le_pow _ _ (by omega)
    exact (Nat.le_mul_of_pos_left (n j) h1).trans_lt (hn_step j)
  have hleft_mono : StrictMono (fun j : ℕ ↦ n j - m j) :=
    strictMono_nat_of_lt_succ fun j ↦ by
      have h1 : 2 ≤ 4 ^ (j + 3) :=
        (by norm_num : 2 ≤ 4 ^ 1).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : 2 * n j < n (j + 1) :=
        (Nat.mul_le_mul_right (n j) h1).trans_lt (hn_step j)
      have h3 := hm_two_lt (j + 1)
      omega
  rw [tendstoStrongCesaro_iff, tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun k ↦
      ha.trans_le (div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg k)),
    fun δ hδ ↦ ?_⟩
  have hpow_lim : Tendsto (fun M : ℕ ↦ 4 * ‖x₀‖ * ((1 / 2 : ℝ) ^ M)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (4 * ‖x₀‖)
  obtain ⟨M, hM⟩ := (hpow_lim.eventually (Iio_mem_nhds hδ)).exists
  filter_upwards [eventually_gt_atTop (n M)] with K hK
  have hK0 : n 0 - m 0 < K :=
    (Nat.sub_le (n 0) (m 0)).trans_lt ((hn_mono.monotone (Nat.zero_le M)).trans_lt hK)
  have hex : ∃ j : ℕ, K ≤ n (j + 1) - m (j + 1) :=
    ((hleft_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_ge_atTop K)).exists
  let J : ℕ := Nat.find hex
  have hJ_le : K ≤ n (J + 1) - m (J + 1) := Nat.find_spec hex
  have hJ_gt : n J - m J < K := by
    rcases Nat.eq_zero_or_pos J with hJ0 | hJ_pos
    · rw [hJ0]; exact hK0
    · have hmin := Nat.find_min hex (Nat.sub_lt hJ_pos Nat.one_pos)
      rw [Nat.sub_add_cancel hJ_pos] at hmin
      omega
  have hMJ : M ≤ J := by
    have hlt : n M < n (J + 1) := hK.trans_le (hJ_le.trans (Nat.sub_le _ _))
    exact Nat.lt_succ_iff.mp (hn_mono.lt_iff_lt.mp hlt)
  have hsub_supp : (Finset.Icc 1 K).filter (fun k ↦ x k ≠ 0) ⊆
      (Finset.range (J + 1)).biUnion (fun i ↦ Finset.Ioc (n i - m i) (n i)) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨i, hi⟩ := hx_supp k hk.2
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_range.mpr ?_, hi⟩
    exact hleft_mono.lt_iff_lt.mp ((Finset.mem_Ioc.mp hi).1.trans_le (hk.1.2.trans hJ_le))
  have hcard_le : ((Finset.Icc 1 K).filter (fun k ↦ x k ≠ 0)).card ≤
      (∑ i ∈ Finset.range J, n i) + m J := by
    calc ((Finset.Icc 1 K).filter (fun k ↦ x k ≠ 0)).card
        ≤ ((Finset.range (J + 1)).biUnion (fun i ↦ Finset.Ioc (n i - m i) (n i))).card :=
          Finset.card_le_card hsub_supp
      _ ≤ ∑ i ∈ Finset.range (J + 1), (Finset.Ioc (n i - m i) (n i)).card :=
          Finset.card_biUnion_le
      _ = ∑ i ∈ Finset.range (J + 1), m i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Nat.card_Ioc]
          have := hm_two_lt i
          omega
      _ = (∑ i ∈ Finset.range J, m i) + m J := Finset.sum_range_succ _ J
      _ ≤ (∑ i ∈ Finset.range J, n i) + m J :=
          Nat.add_le_add_right (Finset.sum_le_sum fun i _ ↦ by have := hm_two_lt i; omega) _
  have hsum_norm : ∑ k ∈ Finset.Icc 1 K, ‖x k - 0‖ ≤
      ((∑ i ∈ Finset.range J, (n i : ℝ)) + (m J : ℝ)) * ‖x₀‖ := by
    have h1 : ∑ k ∈ Finset.Icc 1 K, ‖x k - 0‖ =
        ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ x k ≠ 0), ‖x k‖ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hxk : x k = 0 <;> simp [hxk]
    rw [h1]
    calc ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ x k ≠ 0), ‖x k‖
        ≤ ∑ _k ∈ (Finset.Icc 1 K).filter (fun k ↦ x k ≠ 0), ‖x₀‖ :=
          Finset.sum_le_sum fun k _ ↦ hx_norm k
      _ = (((Finset.Icc 1 K).filter (fun k ↦ x k ≠ 0)).card : ℝ) * ‖x₀‖ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((∑ i ∈ Finset.range J, (n i : ℝ)) + (m J : ℝ)) * ‖x₀‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact_mod_cast hcard_le
  have hnJ_pos : (0 : ℝ) < (n J : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) (hn_pow J))
  have hK_gt_half : (n J : ℝ) / 2 < (K : ℝ) := by
    have hnat : n J < 2 * K := by have := hm_two_lt J; omega
    have hreal : (n J : ℝ) < 2 * (K : ℝ) := by exact_mod_cast hnat
    linarith
  have hratio_sum : (∑ i ∈ Finset.range J, (n i : ℝ)) / (n J : ℝ) ≤ (1 / 2 : ℝ) ^ J := by
    rw [div_le_iff₀ hnJ_pos]
    have hcast : ((2 ^ J : ℕ) : ℝ) * (∑ i ∈ Finset.range J, (n i : ℝ)) ≤ (n J : ℝ) := by
      exact_mod_cast hn_sum J
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    rw [one_div, inv_pow]
    refine (le_inv_mul_iff₀ hpow_pos).mpr ?_
    simpa [Nat.cast_pow] using hcast
  have hratio_m : (m J : ℝ) / (n J : ℝ) ≤ (1 / 2 : ℝ) ^ J := by
    have hinv_le : 1 / (n J : ℝ) ≤ (1 / 2 : ℝ) ^ (J + 2) := by
      rw [one_div, one_div, inv_pow]
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast hn_pow J
    calc (m J : ℝ) / (n J : ℝ)
        ≤ ((n J : ℝ) * ((1 / 2 : ℝ) ^ (J + 2)) + 1) / (n J : ℝ) :=
          div_le_div_of_nonneg_right (hm_le J) hnJ_pos.le
      _ = (1 / 2 : ℝ) ^ (J + 2) + 1 / (n J : ℝ) := by
          rw [add_div, mul_div_cancel_left₀ _ hnJ_pos.ne']
      _ ≤ (1 / 2 : ℝ) ^ (J + 2) + (1 / 2 : ℝ) ^ (J + 2) := add_le_add_right hinv_le _
      _ = (1 / 2 : ℝ) ^ (J + 1) := by rw [pow_succ]; ring
      _ ≤ (1 / 2 : ℝ) ^ J :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ J)
  have hpow_MJ : (1 / 2 : ℝ) ^ J ≤ (1 / 2 : ℝ) ^ M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hMJ
  calc (∑ k ∈ Finset.Icc 1 K, ‖x k - 0‖) / (K : ℝ)
      ≤ (∑ k ∈ Finset.Icc 1 K, ‖x k - 0‖) / ((n J : ℝ) / 2) :=
        div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (half_pos hnJ_pos) hK_gt_half.le
    _ ≤ (((∑ i ∈ Finset.range J, (n i : ℝ)) + (m J : ℝ)) * ‖x₀‖) / ((n J : ℝ) / 2) :=
        div_le_div_of_nonneg_right hsum_norm (half_pos hnJ_pos).le
    _ = 2 * (((∑ i ∈ Finset.range J, (n i : ℝ)) / (n J : ℝ)) +
          (m J : ℝ) / (n J : ℝ)) * ‖x₀‖ := by
        field_simp [hnJ_pos.ne']
    _ ≤ 2 * ((1 / 2 : ℝ) ^ J + (1 / 2 : ℝ) ^ J) * ‖x₀‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hratio_sum hratio_m) (by norm_num))
          (norm_nonneg _)
    _ = 4 * ‖x₀‖ * ((1 / 2 : ℝ) ^ J) := by ring
    _ ≤ 4 * ‖x₀‖ * ((1 / 2 : ℝ) ^ M) :=
        mul_le_mul_of_nonneg_left hpow_MJ (by positivity)
    _ < δ := hM

private lemma exists_mem_strongCesaroSpace_not_mem_modulusStatSpace
    {X : Type*} [NormedAddCommGroup X] [Nontrivial X] {f : ℝ → ℝ}
    (hf : IsModulusFunction f) (hnot : ¬ IsCompatibleModulus f) :
    ∃ x : ℕ → X, x ∈ strongCesaroSpace X ∧ x ∉ modulusStatSpace f X := by
  classical
  obtain ⟨c, n, m, hc_pos, _hn16, hn_step, hn_pow, hn_sum, hm_two_lt, hm_gt, hm_le, hn_ratio⟩ :=
    exists_block_params_of_not_isCompatibleModulus hf hnot
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let x : ℕ → X := fun k ↦ if ∃ i : ℕ, k ∈ Finset.Ioc (n i - m i) (n i) then x₀ else 0
  have hx_norm : ∀ k, ‖x k‖ ≤ ‖x₀‖ := fun k ↦ by dsimp only [x]; split_ifs <;> simp
  have hx_supp : ∀ k, x k ≠ 0 → ∃ i : ℕ, k ∈ Finset.Ioc (n i - m i) (n i) := fun k hk ↦ by
    by_contra hno
    exact hk (ite_eq_right_iff.mpr fun h ↦ absurd h hno)
  have hx_cesaro : TendstoStrongCesaro x 0 :=
    tendstoStrongCesaro_block_counterexample hn_step hn_pow hn_sum hm_two_lt hm_le hx_norm hx_supp
  refine ⟨x, ⟨0, hx_cesaro⟩, ?_⟩
  rintro ⟨L, hL⟩
  have hL0 : L = 0 := (hL.tendstoStat hf).unique hx_cesaro.tendstoStat
  subst hL0
  have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun j ↦ by
    have h1 : 1 ≤ 4 ^ (j + 3) := Nat.one_le_pow _ _ (by omega)
    exact (Nat.le_mul_of_pos_left (n j) h1).trans_lt (hn_step j)
  let η : ℝ := ‖x₀‖ / 2
  have hη : 0 < η := half_pos hx₀_pos
  have hsubseq : Tendsto (fun j : ℕ ↦
      f (((Finset.Icc 1 (n j)).filter (fun k ↦ η < ‖x k - 0‖)).card : ℝ) /
        f (n j : ℝ)) atTop (𝓝 0) :=
    (hL η hη).comp hn_mono.tendsto_atTop
  have hge_c : ∀ j : ℕ, c ≤
      f (((Finset.Icc 1 (n j)).filter (fun k ↦ η < ‖x k - 0‖)).card : ℝ) / f (n j : ℝ) := by
    intro j
    have hB_sub : Finset.Ioc (n j - m j) (n j) ⊆
        (Finset.Icc 1 (n j)).filter (fun k ↦ η < ‖x k - 0‖) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hk_bounds := Finset.mem_Ioc.mp hk
      have hxk : x k = x₀ := ite_eq_left_iff.mpr fun hno ↦ absurd ⟨j, hk⟩ hno
      refine ⟨⟨by omega, hk_bounds.2⟩, ?_⟩
      rw [hxk, sub_zero]
      exact half_lt_self hx₀_pos
    have hm_le_card : (m j : ℝ) ≤
        (((Finset.Icc 1 (n j)).filter (fun k ↦ η < ‖x k - 0‖)).card : ℝ) := by
      have hcard_nat : m j ≤ ((Finset.Icc 1 (n j)).filter (fun k ↦ η < ‖x k - 0‖)).card := by
        have hcard_B : (Finset.Ioc (n j - m j) (n j)).card = m j := by
          rw [Nat.card_Ioc]; have := hm_two_lt j; omega
        exact hcard_B ▸ Finset.card_le_card hB_sub
      exact_mod_cast hcard_nat
    have hle_arg : (n j : ℝ) * ((1 / 2 : ℝ) ^ (j + 2)) ≤
        (((Finset.Icc 1 (n j)).filter (fun k ↦ η < ‖x k - 0‖)).card : ℝ) :=
      (hm_gt j).le.trans hm_le_card
    exact (hn_ratio j).trans
      (div_le_div_of_nonneg_right (hf.mono (by positivity) hle_arg)
        (hf.nonneg (Nat.cast_nonneg _)))
  linarith [ge_of_tendsto hsubseq (Eventually.of_forall hge_c)]

variable {X : Type*} [NormedAddCommGroup X] [Nontrivial X]

/-- Converse compatibility theorem for statistical convergence: in a non-trivial normed abelian
group $X$, if $S^f(X) = S(X)$ for a modulus function $f$, then $f$ is compatible. -/
theorem isCompatibleModulus_of_modulusStatSpace_eq_statSpace {f : ℝ → ℝ}
    (hf : IsModulusFunction f) (heq : modulusStatSpace f X = statSpace X) :
    IsCompatibleModulus f := by
  by_contra hnot
  obtain ⟨x, hxN, hxSf⟩ :=
    exists_mem_strongCesaroSpace_not_mem_modulusStatSpace (X := X) hf hnot
  exact hxSf (heq.symm ▸ strongCesaroSpace_subset_statSpace hxN)

/-- Converse compatibility theorem for strong Cesàro convergence: in a non-trivial normed abelian
group $X$, if $N^f(X) = N(X)$ for a modulus function $f$, then $f$ is compatible. -/
theorem isCompatibleModulus_of_modulusCesaroSpace_eq_strongCesaroSpace {f : ℝ → ℝ}
    (hf : IsModulusFunction f) (heq : modulusCesaroSpace f X = strongCesaroSpace X) :
    IsCompatibleModulus f := by
  by_contra hnot
  obtain ⟨x, hxN, hxSf⟩ :=
    exists_mem_strongCesaroSpace_not_mem_modulusStatSpace (X := X) hf hnot
  exact hxSf (modulusCesaroSpace_subset_modulusStatSpace hf (heq.symm ▸ hxN))

/-- In any non-trivial normed abelian group $X$, for a modulus function $f$, $S^f(X) = S(X)$ holds
if and only if $f$ is compatible. -/
theorem modulusStatSpace_eq_statSpace_iff {f : ℝ → ℝ} (hf : IsModulusFunction f) :
    modulusStatSpace f X = statSpace X ↔ IsCompatibleModulus f :=
  ⟨isCompatibleModulus_of_modulusStatSpace_eq_statSpace hf,
    modulusStatSpace_eq_statSpace_of_isCompatibleModulus hf⟩

/-- In any non-trivial normed abelian group $X$, for a modulus function $f$, $N^f(X) = N(X)$ holds
if and only if $f$ is compatible. -/
theorem modulusCesaroSpace_eq_strongCesaroSpace_iff {f : ℝ → ℝ} (hf : IsModulusFunction f) :
    modulusCesaroSpace f X = strongCesaroSpace X ↔ IsCompatibleModulus f :=
  ⟨isCompatibleModulus_of_modulusCesaroSpace_eq_strongCesaroSpace hf,
    modulusCesaroSpace_eq_strongCesaroSpace_of_isCompatibleModulus hf⟩

end ConverseCompatibility

section StrictInclusionWitnesses

/-- Because the principal branch `Real.lambertW` ($W_0$) is an unbounded modulus function that is
not compatible, $N^{W_0}(\mathbb{R}) \subsetneq N(\mathbb{R})$. -/
theorem modulusCesaroSpace_lambertW_ssubset_strongCesaroSpace :
    modulusCesaroSpace Real.lambertW ℝ ⊂ strongCesaroSpace ℝ :=
  ssubset_of_subset_of_ne (modulusCesaroSpace_subset_strongCesaroSpace isModulusFunction_lambertW)
    fun heq ↦ not_isCompatibleModulus_lambertW
      (isCompatibleModulus_of_modulusCesaroSpace_eq_strongCesaroSpace
        isModulusFunction_lambertW heq)

/-- Because the logarithmic modulus $x \mapsto \ln(x + 1)$ is not compatible,
$S^{\ln(\cdot + 1)}(\mathbb{R}) \subsetneq S(\mathbb{R})$. -/
theorem modulusStatSpace_log_add_one_ssubset_statSpace :
    modulusStatSpace (fun x : ℝ ↦ Real.log (x + 1)) ℝ ⊂ statSpace ℝ :=
  ssubset_of_subset_of_ne
    (modulusStatSpace_subset_statSpace isModulusFunction_log_add_one)
    fun heq ↦ not_isCompatibleModulus_log_add_one
      (isCompatibleModulus_of_modulusStatSpace_eq_statSpace
        isModulusFunction_log_add_one heq)

end StrictInclusionWitnesses

end CompatibilityEquivalence

end PaperLib.SequenceSpace
