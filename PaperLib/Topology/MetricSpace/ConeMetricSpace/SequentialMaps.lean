module

public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic
public import PaperLib.Topology.FixedPoint.TContraction

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Normal Constants, Huang–Zhang Norm Characterizations, and Cone Sequential Map Regularity

This module extends `PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic` with the attained least
normality constant of a normal cone, the bidirectional Huang–Zhang norm characterizations of cone
sequential convergence, cone Cauchy sequences, and joint sequential continuity of the cone metric
over solid normal cones, and the cone sequential regularity classes
(`PaperLib.ConeMetric.IsConeSeqContinuous`, `PaperLib.ConeMetric.IsConeSubsequentiallyConvergent`,
`PaperLib.ConeMetric.IsConeSequentiallyConvergent`) for self-maps together with their metric-space
equivalences over `(ℝ, Set.Ici 0)`.

## Main definitions

- `PaperLib.ConeMetric.normalConstant`: the least normality constant $K(P)$ of a subset $P$.
- `PaperLib.ConeMetric.IsConeSeqContinuous`,
  `PaperLib.ConeMetric.IsConeSubsequentiallyConvergent`,
  `PaperLib.ConeMetric.IsConeSequentiallyConvergent`: cone sequential regularity classes for
  self-maps.

## Main results

- `PaperLib.ConeMetric.IsCone.one_le_of_isNormalConeWith`,
  `PaperLib.ConeMetric.IsNormalCone.one_le_normalConstant`,
  `PaperLib.ConeMetric.IsNormalConeWith.normalConstant_le`,
  `PaperLib.ConeMetric.IsNormalCone.isNormalConeWith_normalConstant`,
  `PaperLib.ConeMetric.IsNormalCone.isLeast_normalConstant`,
  `PaperLib.ConeMetric.normalConstant_Ici`: lower bound $K \ge 1$ and attainment of the least
  normal constant $K(P)$.
- `PaperLib.ConeMetric.IsNormalConeWith.isSymmetricNormalWith`,
  `PaperLib.ConeMetric.ConvergesTo.comp_strictMono`,
  `PaperLib.ConeMetric.convergesTo_of_tendsto_dist_zero`,
  `PaperLib.ConeMetric.isCauchySeq_of_tendsto_dist_zero`,
  `PaperLib.ConeMetric.convergesTo_iff_tendsto_dist_zero`,
  `PaperLib.ConeMetric.tendsto_dist_zero_of_isCauchySeq`,
  `PaperLib.ConeMetric.isCauchySeq_iff_tendsto_dist_zero`,
  `PaperLib.ConeMetric.tendsto_dist_of_convergesTo`: symmetric normality from normality and the
  complete Huang–Zhang norm characterizations of cone convergence, cone Cauchyness, and continuity
  of $d$.
- `PaperLib.ConeMetric.IsConeSequentiallyConvergent.isConeSubsequentiallyConvergent`,
  `PaperLib.ConeMetric.isConeSeqContinuous_id`,
  `PaperLib.ConeMetric.isConeSequentiallyConvergent_id`,
  `PaperLib.ConeMetric.isConeSubsequentiallyConvergent_id`,
  `PaperLib.ConeMetric.IsConeSeqContinuous.comp`: cone sequential map regularity hierarchy.
- `PaperLib.ConeMetric.isConeSeqContinuous_dist_iff_seqContinuous`,
  `PaperLib.ConeMetric.isConeSeqContinuous_dist_iff`,
  `PaperLib.ConeMetric.isConeSubsequentiallyConvergent_dist_iff`,
  `PaperLib.ConeMetric.isConeSequentiallyConvergent_dist_iff`,
  `PaperLib.ConeMetric.continuous_exp_neg`, `PaperLib.ConeMetric.injective_exp_neg`,
  `PaperLib.ConeMetric.not_isConeSubsequentiallyConvergent_exp_neg`: classical metric-space
  equivalences and exponential counterexample on $\mathbb{R}$.

## References

- L.-G. Huang and X. Zhang, *Cone metric spaces and fixed point theorems of contractive mappings*,
  J. Math. Anal. Appl. **332** (2007), 1468–1476, doi:10.1016/j.jmaa.2005.03.087.
- D. Ilić and V. Rakočević, *Quasi-contraction on a cone metric space*, Appl. Math. Lett. (2008),
  doi:10.1016/j.aml.2008.08.011.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer-Verlag, New York, 2003,
  doi:10.1007/978-0-387-21593-8.
- R. Engelking, *General Topology*, Heldermann Verlag, Berlin, 1989, ISBN 978-3-88538-006-1.
* José R. Morales, Edixon Rojas, *T-Zamfirescu and T-weak contraction mappings on cone metric
  spaces*, arXiv:0909.1255 (2009) (source licensed under CC BY 3.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.ConeMetric

/-! ### Least Normality Constant and Symmetric Normality Bridge -/

section NormalConstantDef

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The *normal constant* of $P \subseteq E$, defined as the infimum of all constants
$K \in \mathbb{R}$ satisfying `IsNormalConeWith P K`. -/
@[expose]
noncomputable def normalConstant (P : Set E) : ℝ :=
  sInf {K : ℝ | IsNormalConeWith P K}

lemma normalConstant_def (P : Set E) :
    normalConstant P = sInf {K : ℝ | IsNormalConeWith P K} := rfl

end NormalConstantDef

section NormalConstant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- Every normality constant $K$ of a cone $P$ in a real normed space satisfies $1 \le K$. -/
theorem IsCone.one_le_of_isNormalConeWith (hP : IsCone P) {K : ℝ} (hK : IsNormalConeWith P K) :
    1 ≤ K := by
  obtain ⟨v, hvP, hv0⟩ := hP.exists_ne_zero
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hle : ‖v‖ ≤ K * ‖v‖ := hK.norm_le (coneLe_zero_left.mpr hvP) (hP.coneLe_refl v)
  exact (le_mul_iff_one_le_left hv_pos).mp hle

private lemma bddBelow_isNormalConeWith (hP : IsCone P) :
    BddBelow {K : ℝ | IsNormalConeWith P K} :=
  ⟨1, fun _ hK ↦ hP.one_le_of_isNormalConeWith hK⟩

/-- The normal constant of a normal cone $P$ satisfies $1 \le K(P)$. -/
theorem IsNormalCone.one_le_normalConstant (hP : IsCone P) (hnorm : IsNormalCone P) :
    1 ≤ normalConstant P :=
  le_csInf hnorm fun _ hK ↦ hP.one_le_of_isNormalConeWith hK

/-- The normal constant $K(P)$ is bounded above by every normality constant $K$ of $P$. -/
theorem IsNormalConeWith.normalConstant_le (hP : IsCone P) {K : ℝ} (hK : IsNormalConeWith P K) :
    normalConstant P ≤ K :=
  csInf_le (bddBelow_isNormalConeWith hP) hK

/-- A normal cone $P$ attains its least normality constant: `IsNormalConeWith P (normalConstant P)`
holds. -/
theorem IsNormalCone.isNormalConeWith_normalConstant (hP : IsCone P) (hnorm : IsNormalCone P) :
    IsNormalConeWith P (normalConstant P) := by
  refine ⟨zero_lt_one.trans_le (hnorm.one_le_normalConstant hP), fun x y hx hxy ↦ ?_⟩
  by_cases hy : y = 0
  · subst hy
    have hx0 : x = 0 := hP.coneLe_antisymm hxy hx
    simp [hx0]
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [← div_le_iff₀ hy_pos]
    exact le_csInf hnorm fun K hK ↦ (div_le_iff₀ hy_pos).mpr (hK.norm_le hx hxy)

/-- The normal constant `normalConstant P` is the least element of `{K | IsNormalConeWith P K}`. -/
theorem IsNormalCone.isLeast_normalConstant (hP : IsCone P) (hnorm : IsNormalCone P) :
    IsLeast {K : ℝ | IsNormalConeWith P K} (normalConstant P) :=
  ⟨hnorm.isNormalConeWith_normalConstant hP, fun _ hK ↦ hK.normalConstant_le hP⟩

/-- Normality with constant $K$ implies symmetric normality with constant $2 K + 1$. -/
theorem IsNormalConeWith.isSymmetricNormalWith {K : ℝ} (hK : IsNormalConeWith P K) :
    IsSymmetricNormalWith P (2 * K + 1) := by
  intro p c hpc hnpc _
  have hpc_nonneg : coneLe P 0 (p + c) := by
    rw [coneLe_iff] at hnpc ⊢
    simpa [sub_neg_eq_add, add_comm] using hnpc
  have hpc_upper : coneLe P (p + c) ((2 : ℝ) • c) := by
    rw [coneLe_iff] at hpc ⊢
    simpa [two_smul, add_sub_add_right_eq_sub] using hpc
  have hsum : ‖p + c‖ ≤ 2 * K * ‖c‖ := by
    have hle := hK.norm_le hpc_nonneg hpc_upper
    rw [norm_smul, Real.norm_of_nonneg zero_le_two] at hle
    linarith
  have htri : ‖p‖ ≤ ‖p + c‖ + ‖c‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (p + c) c
  linarith

end NormalConstant

/-- The normal constant of the standard cone $[0, \infty) \subseteq \mathbb{R}$ equals $1$. -/
@[simp]
theorem normalConstant_Ici : normalConstant (Set.Ici (0 : ℝ)) = 1 :=
  le_antisymm (isNormalConeWith_Ici.normalConstant_le isCone_Ici)
    (isNormalCone_Ici.one_le_normalConstant isCone_Ici)

/-! ### Subsequences and Huang–Zhang Norm Characterizations -/

section Subsequence

variable {X E : Type*} [TopologicalSpace E] [AddCommGroup E] {P : Set E} {d : X → X → E}

/-- Any subsequence of a cone-convergent sequence converges to the same limit. -/
theorem ConvergesTo.comp_strictMono {u : ℕ → X} {x : X} (hu : ConvergesTo P d u x) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : ConvergesTo P d (fun k ↦ u (φ k)) x := by
  intro c hc
  obtain ⟨k₀, hk₀⟩ := hu c hc
  exact ⟨k₀, fun k hk ↦ hk₀ (φ k) (lt_of_lt_of_le hk (hφ.id_le k))⟩

end Subsequence

section SeminormedConeMetricReverse

variable {X E : Type*} [SeminormedAddCommGroup E] {P : Set E} {d : X → X → E}

/-- Norm convergence $d(u_n, x) \to 0$ in $E$ implies cone sequential convergence $u_n \to x$ in
$(X, d)$. -/
theorem convergesTo_of_tendsto_dist_zero {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ d (u n) x) atTop (𝓝 0)) : ConvergesTo P d u x :=
  convergesTo_iff_ge.mpr fun _ hc ↦ eventually_coneLl_of_tendsto_zero hu hc

/-- Joint norm decay $\lim_{n, m \to \infty} d(u_n, u_m) = 0$ implies that $(u_n)$ is a Cauchy
sequence in $(X, d)$. -/
theorem isCauchySeq_of_tendsto_dist_zero {u : ℕ → X}
    (hu : Tendsto (fun p : ℕ × ℕ ↦ d (u p.1) (u p.2)) (atTop ×ˢ atTop) (𝓝 0)) :
    IsCauchySeq P d u := by
  intro c hc
  obtain ⟨δ, hδ, hsub⟩ := exists_norm_lt_imp_sub_mem_interior hc
  have hmem := Metric.tendsto_nhds.mp hu δ hδ
  rw [Filter.Eventually, Filter.mem_prod_iff] at hmem
  obtain ⟨t₁, ht₁, t₂, ht₂, hprod⟩ := hmem
  obtain ⟨N₁, hN₁⟩ := Filter.mem_atTop_sets.mp ht₁
  obtain ⟨N₂, hN₂⟩ := Filter.mem_atTop_sets.mp ht₂
  refine ⟨max N₁ N₂, fun i hi j hj ↦ coneLl_iff.mpr (hsub (d (u i) (u j)) ?_)⟩
  have hij : (i, j) ∈ t₁ ×ˢ t₂ := ⟨hN₁ i (le_of_max_le_left hi), hN₂ j (le_of_max_le_right hj)⟩
  simpa only [Set.mem_ofPred_eq, dist_zero_right] using hprod hij

end SeminormedConeMetricReverse

section HuangZhangNormCharacterizations

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {d : X → X → E}

/-- Huang–Zhang norm characterization of cone convergence: over a solid normal cone $P$, a sequence
$(u_n)$ converges to $x$ in $(X, d)$ if and only if $\lim_{n \to \infty} d(u_n, x) = 0$ in $E$. -/
theorem convergesTo_iff_tendsto_dist_zero (hP : IsCone P) (hsolid : (interior P).Nonempty)
    (hnorm : IsNormalCone P) (hd : IsConeMetric P d) {u : ℕ → X} {x : X} :
    ConvergesTo P d u x ↔ Tendsto (fun n ↦ d (u n) x) atTop (𝓝 0) :=
  let ⟨_, hK⟩ := hnorm
  ⟨tendsto_dist_zero_of_convergesTo hP hsolid hd hK, convergesTo_of_tendsto_dist_zero⟩

/-- Over a solid normal cone, every Cauchy sequence $(u_n)$ in $(X, d)$ satisfies
$\lim_{n, m \to \infty} d(u_n, u_m) = 0$ in the norm topology of $E$. -/
theorem tendsto_dist_zero_of_isCauchySeq (hP : IsCone P) (hsolid : (interior P).Nonempty)
    (hd : IsConeMetric P d) {K : ℝ} (hK : IsNormalConeWith P K) {u : ℕ → X}
    (hu : IsCauchySeq P d u) :
    Tendsto (fun p : ℕ × ℕ ↦ d (u p.1) (u p.2)) (atTop ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, hc, hKc⟩ := exists_mem_interior_mul_norm_lt hP hsolid (k := K) hε
  obtain ⟨N, hN⟩ := hu c (coneLl_zero_left.mpr hc)
  rw [Filter.Eventually, Filter.mem_prod_iff]
  refine ⟨Set.Ici N, Filter.mem_atTop N, Set.Ici N, Filter.mem_atTop N, ?_⟩
  rintro ⟨n, m⟩ ⟨hn, hm⟩
  rw [Set.mem_ofPred_eq, dist_zero_right]
  exact (hK.norm_le (hd.coneLe_zero (u n) (u m))
    (coneLl_imp_coneLe (hN n hn m hm))).trans_lt hKc

/-- Huang–Zhang norm characterization of Cauchy sequences: over a solid normal cone $P$, a sequence
$(u_n)$ is Cauchy in $(X, d)$ if and only if $\lim_{n, m \to \infty} d(u_n, u_m) = 0$ in $E$. -/
theorem isCauchySeq_iff_tendsto_dist_zero (hP : IsCone P) (hsolid : (interior P).Nonempty)
    (hnorm : IsNormalCone P) (hd : IsConeMetric P d) {u : ℕ → X} :
    IsCauchySeq P d u ↔
      Tendsto (fun p : ℕ × ℕ ↦ d (u p.1) (u p.2)) (atTop ×ˢ atTop) (𝓝 0) :=
  let ⟨_, hK⟩ := hnorm
  ⟨tendsto_dist_zero_of_isCauchySeq hP hsolid hd hK, isCauchySeq_of_tendsto_dist_zero⟩

/-- Huang–Zhang sequential continuity of the cone metric: over a solid normal cone $P$, if
$u_n \to x$ and $v_n \to y$ in $(X, d)$, then $d(u_n, v_n) \to d(x, y)$ in the norm topology of
$E$. -/
theorem tendsto_dist_of_convergesTo (hP : IsCone P) (hsolid : (interior P).Nonempty)
    (hnorm : IsNormalCone P) (hd : IsConeMetric P d) {u v : ℕ → X} {x y : X}
    (hu : ConvergesTo P d u x) (hv : ConvergesTo P d v y) :
    Tendsto (fun n ↦ d (u n) (v n)) atTop (𝓝 (d x y)) := by
  obtain ⟨K, hK⟩ := hnorm
  have hsym := hK.isSymmetricNormalWith
  have htu := tendsto_dist_zero_of_convergesTo hP hsolid hd hK hu
  have htv := tendsto_dist_zero_of_convergesTo hP hsolid hd hK hv
  have hbound : ∀ n : ℕ, ‖d (u n) (v n) - d x y‖ ≤ (2 * K + 1) * ‖d (u n) x + d (v n) y‖ :=
    fun n ↦ by
      have hpos := hd.sub_coneLe_add hP (u n) (v n) x y
      have hneg : coneLe P (-(d (u n) (v n) - d x y)) (d (u n) x + d (v n) y) := by
        have h := hd.sub_coneLe_add hP x y (u n) (v n)
        rwa [neg_sub, hd.symm (u n) x, hd.symm (v n) y]
      exact hsym.norm_le hpos hneg (hP.add_mem (hd.mem_cone (u n) x) (hd.mem_cone (v n) y))
  have hzero : Tendsto (fun n ↦ (2 * K + 1) * ‖d (u n) x + d (v n) y‖) atTop (𝓝 0) := by
    simpa using ((htu.add htv).norm.const_mul (2 * K + 1))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun n ↦ norm_nonneg _) hbound hzero)

end HuangZhangNormCharacterizations

/-! ### Cone Sequential Continuity, Subsequential Convergence, and Sequential Convergence -/

section ConeSequentialMaps

variable {X E : Type*} [TopologicalSpace E] [AddCommGroup E]

/-- A self-map $T : X \to X$ on a cone metric space $(X, d)$ is *cone-sequentially continuous* if
$u_n \to x$ in $(X, d)$ implies $T(u_n) \to T(x)$ in $(X, d)$ for every sequence $(u_n)$ and every
$x \in X$. -/
@[expose]
def IsConeSeqContinuous (P : Set E) (d : X → X → E) (T : X → X) : Prop :=
  ∀ u : ℕ → X, ∀ x : X, ConvergesTo P d u x → ConvergesTo P d (fun n ↦ T (u n)) (T x)

lemma isConeSeqContinuous_def (P : Set E) (d : X → X → E) (T : X → X) :
    IsConeSeqContinuous P d T =
      (∀ u : ℕ → X, ∀ x : X,
        ConvergesTo P d u x → ConvergesTo P d (fun n ↦ T (u n)) (T x)) := rfl

@[grind =]
lemma isConeSeqContinuous_iff {P : Set E} {d : X → X → E} {T : X → X} :
    IsConeSeqContinuous P d T ↔
      ∀ u : ℕ → X, ∀ x : X, ConvergesTo P d u x → ConvergesTo P d (fun n ↦ T (u n)) (T x) :=
  Iff.rfl

/-- A self-map $T : X \to X$ on $(X, d)$ is *cone-subsequentially convergent* if every sequence
$(y_n)$ in $X$ whose image $(T(y_n))$ converges in $(X, d)$ admits a convergent subsequence in
$(X, d)$. -/
@[expose]
def IsConeSubsequentiallyConvergent (P : Set E) (d : X → X → E) (T : X → X) : Prop :=
  ∀ y : ℕ → X, (∃ w : X, ConvergesTo P d (fun n ↦ T (y n)) w) →
    ∃ z : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConvergesTo P d (fun k ↦ y (φ k)) z

lemma isConeSubsequentiallyConvergent_def (P : Set E) (d : X → X → E) (T : X → X) :
    IsConeSubsequentiallyConvergent P d T =
      (∀ y : ℕ → X, (∃ w : X, ConvergesTo P d (fun n ↦ T (y n)) w) →
        ∃ z : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConvergesTo P d (fun k ↦ y (φ k)) z) := rfl

@[grind =]
lemma isConeSubsequentiallyConvergent_iff {P : Set E} {d : X → X → E} {T : X → X} :
    IsConeSubsequentiallyConvergent P d T ↔
      ∀ y : ℕ → X, (∃ w : X, ConvergesTo P d (fun n ↦ T (y n)) w) →
        ∃ z : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConvergesTo P d (fun k ↦ y (φ k)) z :=
  Iff.rfl

/-- A self-map $T : X \to X$ on $(X, d)$ is *cone-sequentially convergent* if every sequence
$(y_n)$ in $X$ whose image $(T(y_n))$ converges in $(X, d)$ itself converges in $(X, d)$. -/
@[expose]
def IsConeSequentiallyConvergent (P : Set E) (d : X → X → E) (T : X → X) : Prop :=
  ∀ y : ℕ → X, (∃ w : X, ConvergesTo P d (fun n ↦ T (y n)) w) → ∃ z : X, ConvergesTo P d y z

lemma isConeSequentiallyConvergent_def (P : Set E) (d : X → X → E) (T : X → X) :
    IsConeSequentiallyConvergent P d T =
      (∀ y : ℕ → X, (∃ w : X, ConvergesTo P d (fun n ↦ T (y n)) w) →
        ∃ z : X, ConvergesTo P d y z) := rfl

@[grind =]
lemma isConeSequentiallyConvergent_iff {P : Set E} {d : X → X → E} {T : X → X} :
    IsConeSequentiallyConvergent P d T ↔
      ∀ y : ℕ → X, (∃ w : X, ConvergesTo P d (fun n ↦ T (y n)) w) →
        ∃ z : X, ConvergesTo P d y z :=
  Iff.rfl

/-- Every cone-sequentially convergent self-map is cone-subsequentially convergent. -/
theorem IsConeSequentiallyConvergent.isConeSubsequentiallyConvergent
    {P : Set E} {d : X → X → E} {T : X → X} (hT : IsConeSequentiallyConvergent P d T) :
    IsConeSubsequentiallyConvergent P d T :=
  fun y hy ↦ let ⟨z, hz⟩ := hT y hy; ⟨z, id, strictMono_id, hz⟩

/-- The identity map is cone-sequentially continuous on $(X, d)$. -/
@[simp]
theorem isConeSeqContinuous_id (P : Set E) (d : X → X → E) :
    IsConeSeqContinuous P d (id : X → X) :=
  fun _ _ hu ↦ hu

/-- The identity map is cone-sequentially convergent on $(X, d)$. -/
@[simp]
theorem isConeSequentiallyConvergent_id (P : Set E) (d : X → X → E) :
    IsConeSequentiallyConvergent P d (id : X → X) :=
  fun _ hy ↦ hy

/-- The identity map is cone-subsequentially convergent on $(X, d)$. -/
@[simp]
theorem isConeSubsequentiallyConvergent_id (P : Set E) (d : X → X → E) :
    IsConeSubsequentiallyConvergent P d (id : X → X) :=
  (isConeSequentiallyConvergent_id P d).isConeSubsequentiallyConvergent

/-- Composition of cone-sequentially continuous maps is cone-sequentially continuous. -/
theorem IsConeSeqContinuous.comp {P : Set E} {d : X → X → E} {S T : X → X}
    (hS : IsConeSeqContinuous P d S) (hT : IsConeSeqContinuous P d T) :
    IsConeSeqContinuous P d (S ∘ T) :=
  fun u x hu ↦ hS (fun n ↦ T (u n)) (T x) (hT u x hu)

end ConeSequentialMaps

/-! ### Classical Metric-Space Specialization and Exponential Counterexample -/

section MetricSequentialSpecialization

variable {X : Type*} [MetricSpace X]

/-- Over $(\mathbb{R}, [0, \infty))$, cone sequential continuity for $\mathrm{dist}$ coincides with
`SeqContinuous`. -/
theorem isConeSeqContinuous_dist_iff_seqContinuous {T : X → X} :
    IsConeSeqContinuous (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) T ↔ SeqContinuous T := by
  simp only [isConeSeqContinuous_iff, convergesTo_dist_iff, SeqContinuous]
  exact ⟨fun h x p hx ↦ h x p hx, fun h u x hu ↦ h hu⟩

/-- Over $(\mathbb{R}, [0, \infty))$, cone sequential continuity on a metric space coincides with
`Continuous`. -/
theorem isConeSeqContinuous_dist_iff {T : X → X} :
    IsConeSeqContinuous (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) T ↔ Continuous T := by
  rw [isConeSeqContinuous_dist_iff_seqContinuous, continuous_iff_seqContinuous]

/-- Over $(\mathbb{R}, [0, \infty))$, cone subsequential convergence for $\mathrm{dist}$ coincides
with `IsSubsequentiallyConvergent`. -/
theorem isConeSubsequentiallyConvergent_dist_iff {T : X → X} :
    IsConeSubsequentiallyConvergent (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) T ↔
      IsSubsequentiallyConvergent T := by
  simp only [isConeSubsequentiallyConvergent_iff, convergesTo_dist_iff,
    isSubsequentiallyConvergent_iff]
  exact forall_congr' fun y ↦ imp_congr_right fun _ ↦
    exists_congr fun z ↦ exists_congr fun φ ↦ and_congr_right' Iff.rfl

/-- Over $(\mathbb{R}, [0, \infty))$, cone sequential convergence for $\mathrm{dist}$ coincides with
`IsSequentiallyConvergent`. -/
theorem isConeSequentiallyConvergent_dist_iff {T : X → X} :
    IsConeSequentiallyConvergent (Set.Ici (0 : ℝ)) (dist : X → X → ℝ) T ↔
      IsSequentiallyConvergent T := by
  simp only [isConeSequentiallyConvergent_iff, convergesTo_dist_iff,
    isSequentiallyConvergent_iff]

end MetricSequentialSpecialization

/-- The map $x \mapsto e^{-x}$ on $\mathbb{R}$ is continuous. -/
theorem continuous_exp_neg : Continuous (fun x : ℝ ↦ Real.exp (-x)) :=
  Real.continuous_exp.comp continuous_neg

/-- The map $x \mapsto e^{-x}$ on $\mathbb{R}$ is injective. -/
theorem injective_exp_neg : Function.Injective (fun x : ℝ ↦ Real.exp (-x)) :=
  Real.exp_injective.comp neg_injective

/-- On $(\mathbb{R}, |\cdot|)$ over $(\mathbb{R}, [0, \infty))$, the continuous injective map
$x \mapsto e^{-x}$ is not cone-subsequentially convergent. -/
theorem not_isConeSubsequentiallyConvergent_exp_neg :
    ¬ IsConeSubsequentiallyConvergent (Set.Ici (0 : ℝ)) (dist : ℝ → ℝ → ℝ)
      (fun x : ℝ ↦ Real.exp (-x)) := by
  intro h
  have himg : ConvergesTo (Set.Ici (0 : ℝ)) (dist : ℝ → ℝ → ℝ)
      (fun n : ℕ ↦ Real.exp (-(n : ℝ))) 0 :=
    convergesTo_dist_iff.mpr
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  obtain ⟨z, φ, hφ, hz⟩ := h (fun n : ℕ ↦ (n : ℝ)) ⟨0, himg⟩
  have hdiv : Tendsto (fun k : ℕ ↦ (φ k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.cast_le.mpr (hφ.id_le k)) tendsto_natCast_atTop_atTop
  exact not_tendsto_nhds_of_tendsto_atTop hdiv z (convergesTo_dist_iff.mp hz)

end PaperLib.ConeMetric
