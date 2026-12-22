module

public import PaperLib.Probability.ArakInequality.Progressions
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.Probability.ArakInequality.JohnContainment
import PaperLib.Probability.ArakInequality.ProperRankReduction
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# John-Type Theorems and Proper Embeddings for Generalized Arithmetic Progressions

Proves the published John-type symmetric progression containment theorem and strong properness
embedding theorem of Tao and Vu (*Adv. Math.* 219(2) (2008), 428--449, Theorems 1.6 and 1.8)
under standard Lean axioms (by reduction to `JohnContainment` and `ProperRankReduction`), derives
their integer-lattice finite convex-set and Arak $\gamma_{r,s} \le \beta_{r,m}$ corollaries, and
establishes low-rank base cases and hypothesis-sharpness counterexamples.

## Main declarations

* Base cases and sharpness witnesses (under standard Lean axioms):
  `ProbabilityTheory.johnDilate_pos`,
  `ProbabilityTheory.exists_john_symmGAP_rank_zero`,
  `ProbabilityTheory.exists_proper_symmGAP_rank_one`,
  `ProbabilityTheory.not_proper_symmGAP_zmod_two_dilate_two`,
  `ProbabilityTheory.not_john_symmGAP_unbounded_univ`.
* Tao--Vu generalized arithmetic progression theorems (under standard Lean axioms):
  `ProbabilityTheory.tao_vu_john_symmGAP`,
  `ProbabilityTheory.tao_vu_proper_symmGAP`.
* Integer-lattice and Arak functional corollaries:
  `ProbabilityTheory.tao_vu_john_symmGAP_inter`,
  `ProbabilityTheory.tao_vu_proper_symmGAP_one`,
  `ProbabilityTheory.exists_john_symmGAP_intLattice_of_finite`,
  `ProbabilityTheory.arakGamma_le_arakBeta_of_john`.

## References

* Friedrich Götze, Andrei Yu. Zaitsev, *Improved applications of Arak's inequalities to the
  Littlewood--Offord problem*, arXiv:2304.02268 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Low-Rank Base Cases and Sharpness Counterexamples (Standard Lean Axioms) -/

section BaseAndSharpness

/-- Positivity $(c_1 r)^{3r/2} > 0$ and lower bound $1 \le (c_1 r)^{3r/2}$ for all $c_1 \ge 1$ and
$r \in \mathbb{N}$ (including $r = 0$, where $0^0 = 1$). -/
theorem johnDilate_pos {c₁ : ℝ} (hc₁ : 1 ≤ c₁) (r : ℕ) :
    0 < (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) ∧
      1 ≤ (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hr)
    have hge : 1 ≤ (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hc₁ hr1) (by positivity)
    exact ⟨zero_lt_one.trans_le hge, hge⟩

/-- Rank-$0$ base case of John's progression theorem in $\mathbb{R}^0$: for every nonempty subset
$V \subseteq \mathbb{R}^0$, lattice $\Lambda \le \mathbb{R}^0$, and dilation $t > 0$, the rank-$0$
symmetric GAP `SymmGAP.zero` is proper and satisfies exact equality
$\mathrm{Image}(P) = V \cap \Lambda = \mathrm{Image}(P^t) = t \cdot V$. -/
theorem exists_john_symmGAP_rank_zero {V : Set (EuclideanSpace ℝ (Fin 0))} (hV : V.Nonempty)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 0))) {t : ℝ} (ht : 0 < t) :
    ∃ (l : ℕ) (P : SymmGAP (EuclideanSpace ℝ (Fin 0)) l),
      l ≤ 0 ∧
      P.IsProper ∧
      (∀ i : Fin l, P.gen i ∈ Λ ∧ P.gen i ∈ (0 : ℝ) • V) ∧
      P.image ⊆ V ∩ (Λ : Set (EuclideanSpace ℝ (Fin 0))) ∧
      V ∩ (Λ : Set (EuclideanSpace ℝ (Fin 0))) ⊆ (P.dilate ht).image ∧
      (P.dilate ht).image ⊆ t • V := by
  obtain ⟨v₀, hv₀⟩ := hV
  have hv₀_eq : v₀ = 0 := Subsingleton.elim v₀ 0
  subst hv₀_eq
  refine ⟨0, SymmGAP.zero _, le_rfl, SymmGAP.isProper_zero, fun i ↦ i.elim0, ?_, ?_, ?_⟩
  · rintro x _
    rw [Subsingleton.elim x 0]
    exact ⟨hv₀, Λ.zero_mem⟩
  · rintro x _
    rw [Subsingleton.elim x 0]
    exact (SymmGAP.zero _).dilate ht |>.zero_mem_image
  · rintro x _
    rw [Subsingleton.elim x 0]
    exact ⟨0, hv₀, smul_zero t⟩

/-- Rank-$1$ base case of Tao--Vu's strong properness theorem under standard Lean axioms: in any
torsion-free additive commutative group $E$, every rank-$1$ symmetric GAP $P$ is contained in an
$s$-proper symmetric GAP $Q$ of rank $l \le 1$ with $\mathrm{size}(Q) = \mathrm{size}(P)$. -/
theorem exists_proper_symmGAP_rank_one {E : Type*} [AddCommGroup E] [IsAddTorsionFree E]
    {s : ℕ} (hs : 0 < s) (P : SymmGAP E 1) :
    ∃ (l : ℕ) (Q : SymmGAP E l),
      l ≤ 1 ∧
      P.image ⊆ Q.image ∧
      (Q.dilate (Nat.cast_pos.mpr hs)).IsProper ∧
      Q.size = P.size := by
  by_cases htriv : P.gen 0 = 0 ∨ ⌊P.dims 0⌋₊ = 0
  · have hP_zero : P.image = {0} := by
      ext x
      simp only [SymmGAP.mem_image_iff, Fin.sum_univ_one, Set.mem_singleton_iff]
      refine ⟨?_, fun hx ↦ ⟨0, P.zero_mem_box, by simp [hx]⟩⟩
      rintro ⟨m, hm, rfl⟩
      rcases htriv with hg0 | hfl0
      · simp [hg0]
      · have hm_box := (P.mem_box_iff_int_Icc m).mp hm 0
        rw [hfl0] at hm_box
        simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.mem_singleton] at hm_box
        simp [hm_box]
    refine ⟨0, SymmGAP.zero E, Nat.zero_le 1, ?_, ?_, ?_⟩
    · simp [hP_zero]
    · intro m₁ _ m₂ _ _
      ext i
      exact i.elim0
    · simp [SymmGAP.size_def, hP_zero]
  · push Not at htriv
    rcases htriv with ⟨hg_ne, _⟩
    refine ⟨1, P, le_rfl, Subset.rfl, ?_, rfl⟩
    intro m₁ _ m₂ _ heq
    simp only [SymmGAP.eval_apply, Fin.sum_univ_one, SymmGAP.gen_dilate] at heq
    have hsub : (m₁ 0 - m₂ 0) • P.gen 0 = 0 := by
      rw [sub_zsmul, heq]
      abel
    have hm0 : m₁ 0 = m₂ 0 := by
      by_contra hne
      have hd_ne : (m₁ 0 - m₂ 0).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)
      have hnsmul : (m₁ 0 - m₂ 0).natAbs • P.gen 0 = (m₁ 0 - m₂ 0).natAbs • (0 : E) := by
        rw [smul_zero]
        rcases Int.natAbs_eq (m₁ 0 - m₂ 0) with h | h
        · have hz : ((m₁ 0 - m₂ 0).natAbs : ℤ) • P.gen 0 = 0 := by rwa [← h]
          simpa using hz
        · have hz : -(((m₁ 0 - m₂ 0).natAbs : ℤ) • P.gen 0) = 0 := by
            rw [← neg_zsmul, ← h]
            exact hsub
          simpa using neg_eq_zero.mp hz
      exact hg_ne (eq_of_nsmul_eq_nsmul_of_addCommute hd_ne (AddCommute.all _ _) hnsmul)
    ext j
    rw [Fin.eq_zero j, hm0]

/-- Sharpness of `[IsAddTorsionFree E]` in Tao--Vu's $s$-proper GAP theorem: in the torsion group
$E = \mathrm{ZMod}\,2$, the unit-cube progression $P = (1; 1)$ of rank $1$ admits no symmetric GAP
$Q$ of any rank $l$ satisfying $\mathrm{Image}(P) \subseteq \mathrm{Image}(Q)$ whose $2$-dilate
$Q^2$ is proper. -/
theorem not_proper_symmGAP_zmod_two_dilate_two :
    let P : SymmGAP (ZMod 2) 1 := SymmGAP.unitCube (fun _ ↦ (1 : ZMod 2))
    ¬ ∃ (l : ℕ) (Q : SymmGAP (ZMod 2) l),
      P.image ⊆ Q.image ∧ (Q.dilate zero_lt_two).IsProper := by
  intro P ⟨l, Q, hsub, hprop⟩
  have h1_mem : (1 : ZMod 2) ∈ P.image := by
    rw [SymmGAP.mem_image_unitCube_iff]
    exact ⟨fun _ ↦ 1, fun _ ↦ by simp, by simp⟩
  obtain ⟨m, hm_box, hm_eval⟩ := hsub h1_mem
  have hex : ∃ i : Fin l, m i ≠ 0 ∧ Q.gen i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ j : Fin l, m j • Q.gen j = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hmj : m j = 0
      · simp [hmj]
      · simp [hall j hmj]
    rw [SymmGAP.eval_apply, hzero] at hm_eval
    exact zero_ne_one hm_eval
  obtain ⟨i₀, hmi₀, _⟩ := hex
  have hLi₀ : 1 ≤ Q.dims i₀ := by
    have h1 : (1 : ℤ) ≤ |m i₀| := Int.one_le_abs hmi₀
    have h1r : (1 : ℝ) ≤ |(m i₀ : ℝ)| := by exact_mod_cast h1
    have hbox := hm_box i₀
    have habs : |(m i₀ : ℝ)| ≤ Q.dims i₀ := abs_le.mpr ⟨hbox.1, hbox.2⟩
    exact h1r.trans habs
  classical
  let v : Fin l → ℤ := Pi.single i₀ 2
  have hv_box : v ∈ (Q.dilate zero_lt_two).box := by
    intro j
    dsimp only [v]
    by_cases hj : j = i₀
    · subst hj
      simp only [Pi.single_eq_same, Int.cast_ofNat, SymmGAP.dims_dilate]
      exact ⟨by linarith, by linarith⟩
    · simp only [Pi.single_eq_of_ne hj, Int.cast_zero, SymmGAP.dims_dilate]
      have hpos := Q.dims_pos j
      exact ⟨by linarith, by linarith⟩
  have heval_v : (Q.dilate zero_lt_two).eval v = (Q.dilate zero_lt_two).eval 0 := by
    rw [map_zero, SymmGAP.eval_apply, Finset.sum_eq_single i₀]
    · simp only [v, Pi.single_eq_same, SymmGAP.gen_dilate]
      have h := CharP.cast_eq_zero (ZMod 2) 2
      calc (2 : ℤ) • Q.gen i₀ = ((2 : ℕ) : ZMod 2) * Q.gen i₀ := by simp [two_mul]
        _ = 0 := by rw [h, zero_mul]
    · intro j _ hji
      simp [v, Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have hv_eq_zero : v = 0 := hprop hv_box ((Q.dilate zero_lt_two).zero_mem_box) heval_v
  have h20 := congrFun hv_eq_zero i₀
  simp only [v, Pi.single_eq_same, Pi.zero_apply] at h20
  omega

/-- Sharpness of `IsCompact V` in John's progression theorem: for the unbounded symmetric convex
body $V = \mathbb{R}^1$ and standard integer lattice $\Lambda = \mathbb{Z} \le \mathbb{R}^1$, no
symmetric GAP $P$ and dilation $t > 0$ satisfy $V \cap \Lambda \subseteq \mathrm{Image}(P^t)$. -/
theorem not_john_symmGAP_unbounded_univ {t : ℝ} (ht : 0 < t) :
    let b := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    let Λ := Submodule.span ℤ (Set.range b)
    ¬ ∃ (l : ℕ) (P : SymmGAP (EuclideanSpace ℝ (Fin 1)) l),
      (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∩ (Λ : Set _) ⊆ (P.dilate ht).image := by
  intro b Λ ⟨l, P, hsub⟩
  have hfin : ((Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∩ (Λ : Set _)).Finite :=
    ((P.dilate ht).finite_image).subset hsub
  let f : ℤ → EuclideanSpace ℝ (Fin 1) := fun k ↦ k • b 0
  have hb0 : b 0 0 = 1 := by
    change EuclideanSpace.basisFun (Fin 1) ℝ 0 0 = 1
    rw [EuclideanSpace.basisFun_apply]
    simp
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp only [f, PiLp.smul_apply, hb0, zsmul_eq_mul, mul_one] at h0
    exact Int.cast_injective h0
  have hf_mem : Set.range f ⊆ Set.univ ∩ (Λ : Set _) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨trivial, Λ.smul_mem k (Submodule.subset_span ⟨0, rfl⟩)⟩
  exact Set.infinite_range_of_injective hf_inj (hfin.subset hf_mem)

end BaseAndSharpness

/-! ### 2. Tao--Vu John Containment and Strong-Properness Theorems (Standard Lean Axioms) -/

/-- **Tao--Vu John-type symmetric progression theorem** (T. Tao and V. H. Vu, *John-type theorems
for generalized arithmetic progressions and iterated sumsets*, Adv. Math. 219(2) (2008), 428--449,
Theorem 1.6 and Lemma 2.2): there exists an absolute constant $c_1 \ge 1$ such that for every
dimension $r \in \mathbb{N}_0$, every compact convex symmetric body $V \subseteq \mathbb{R}^r$ with
nonempty interior, and every full-rank discrete $\mathbb{Z}$-lattice $\Lambda \subseteq
\mathbb{R}^r$, setting $t = (c_1 r)^{3r/2} > 0$, there exist a rank $l \le r$ and a symmetric GAP
$P$ in $\mathbb{R}^r$ whose $\mathbb{R}$-linearly independent generators belong to
$\Lambda \cap (r \cdot V)$ and satisfy
$\mathrm{Image}(P) \subseteq V \cap \Lambda \subseteq \mathrm{Image}(P^t) \subseteq t \cdot V$. -/
theorem tao_vu_john_symmGAP :
    ∃ c₁ : ℝ, 1 ≤ c₁ ∧
      ∀ (r : ℕ) {V : Set (EuclideanSpace ℝ (Fin r))},
        IsCompact V → Convex ℝ V → (∀ x ∈ V, -x ∈ V) → (interior V).Nonempty →
        ∀ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r)))
          [DiscreteTopology Λ] [IsZLattice ℝ Λ]
          {t : ℝ}, t = (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) → ∀ (ht : 0 < t),
          ∃ (l : ℕ) (P : SymmGAP (EuclideanSpace ℝ (Fin r)) l),
            l ≤ r ∧
            LinearIndependent ℝ P.gen ∧
            (∀ i : Fin l, P.gen i ∈ Λ ∧ P.gen i ∈ (r : ℝ) • V) ∧
            P.image ⊆ V ∧
            (∀ x ∈ V, x ∈ Λ → x ∈ (P.dilate ht).image) ∧
            (P.dilate ht).image ⊆ t • V :=
  ⟨2, by norm_num, fun r _ hV_comp hV_conv hV_symm hV_int Λ _ _ _ ht_eq ht ↦
    exists_john_symmGAP_lattice_containment r hV_comp hV_conv hV_symm hV_int Λ ht_eq ht⟩

/-- **Tao--Vu strong properness theorem for symmetric generalized arithmetic progressions**
(T. Tao and V. H. Vu, *John-type theorems for generalized arithmetic progressions and iterated
sumsets*, Adv. Math. 219(2) (2008), 428--449, Theorem 1.8): there exists an absolute constant
$c_2 \ge 1$ such that for every torsion-free additive commutative group $E$, every rank
$r \in \mathbb{N}_0$, every dilation integer $s \ge 1$, and every symmetric GAP $P$ of rank $r$ in
$E$, there exist a rank $l \le r$ and a symmetric GAP $Q$ of rank $l$ in $E$ containing
$\mathrm{Image}(P)$ whose $s$-dilate $Q^s$ is proper and whose size satisfies
$\mathrm{size}(Q) \le (s (c_2 r)^{6 r})^r\,\mathrm{size}(P)$. -/
theorem tao_vu_proper_symmGAP :
    ∃ c₂ : ℝ, 1 ≤ c₂ ∧
      ∀ {E : Type*} [AddCommGroup E] [IsAddTorsionFree E]
        (r : ℕ) {s : ℕ} (hs : 0 < s) (P : SymmGAP E r),
        ∃ (l : ℕ) (Q : SymmGAP E l),
          l ≤ r ∧
          P.image ⊆ Q.image ∧
          (Q.dilate (Nat.cast_pos.mpr hs)).IsProper ∧
          (Q.size : ℝ) ≤ ((s : ℝ) * (c₂ * (r : ℝ)) ^ (6 * r)) ^ r * (P.size : ℝ) :=
  exists_proper_symmGAP_of_torsionFree

/-! ### 3. Lattice Intersection and Arak Functional Corollaries -/

private lemma eval_injective_of_linearIndependent {r l : ℕ}
    {P : SymmGAP (EuclideanSpace ℝ (Fin r)) l} (hli : LinearIndependent ℝ P.gen) :
    Function.Injective P.eval := by
  intro m₁ m₂ heq
  have hsum : ∑ i : Fin l, ((m₁ i - m₂ i : ℤ) : ℝ) • P.gen i = 0 := by
    have hsub : P.eval m₁ - P.eval m₂ = 0 := sub_eq_zero.mpr heq
    rw [SymmGAP.eval_apply, SymmGAP.eval_apply, ← Finset.sum_sub_distrib] at hsub
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsub
    rw [Int.cast_sub, sub_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  have hzero := Fintype.linearIndependent_iff.mp hli (fun i ↦ ((m₁ i - m₂ i : ℤ) : ℝ)) hsum
  ext i
  exact sub_eq_zero.mp (Int.cast_eq_zero.mp (hzero i))

/-- Direct lattice-intersection formulation of `tao_vu_john_symmGAP`:
$\mathrm{Image}(P) \subseteq V \cap \Lambda \subseteq \mathrm{Image}(P^t) \subseteq
(t \cdot V) \cap \Lambda$. -/
theorem tao_vu_john_symmGAP_inter :
    ∃ c₁ : ℝ, 1 ≤ c₁ ∧
      ∀ (r : ℕ) {V : Set (EuclideanSpace ℝ (Fin r))},
        IsCompact V → Convex ℝ V → (∀ x ∈ V, -x ∈ V) → (interior V).Nonempty →
        ∀ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r)))
          [DiscreteTopology Λ] [IsZLattice ℝ Λ]
          {t : ℝ}, t = (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) → ∀ (ht : 0 < t),
          ∃ (l : ℕ) (P : SymmGAP (EuclideanSpace ℝ (Fin r)) l),
            l ≤ r ∧
            P.IsProper ∧
            (∀ i : Fin l, P.gen i ∈ Λ ∧ P.gen i ∈ (r : ℝ) • V) ∧
            P.image ⊆ V ∩ (Λ : Set (EuclideanSpace ℝ (Fin r))) ∧
            V ∩ (Λ : Set (EuclideanSpace ℝ (Fin r))) ⊆ (P.dilate ht).image ∧
            (P.dilate ht).image ⊆ (t • V) ∩ (Λ : Set (EuclideanSpace ℝ (Fin r))) := by
  obtain ⟨c₁, hc₁, hjohn⟩ := tao_vu_john_symmGAP
  refine ⟨c₁, hc₁, fun r {V} hV_comp hV_conv hV_symm hV_int Λ _ _ {t} ht_eq ht ↦ ?_⟩
  obtain ⟨l, P, hlr, hli, hgen, himgV, hcov, hdilV⟩ :=
    hjohn r hV_comp hV_conv hV_symm hV_int Λ ht_eq ht
  have hprop : P.IsProper := fun _ _ _ _ heq ↦ eval_injective_of_linearIndependent hli heq
  have himgΛ : ∀ {u : ℝ} (hu : 0 < u), (P.dilate hu).image ⊆ (Λ : Set _) := by
    rintro u hu _ ⟨m, _, rfl⟩
    rw [SetLike.mem_coe, SymmGAP.eval_apply]
    exact Λ.sum_mem fun i _ ↦ Λ.smul_mem (m i) (by simpa [SymmGAP.gen_dilate] using (hgen i).1)
  have hPΛ : P.image ⊆ (Λ : Set _) := by
    rintro _ ⟨m, _, rfl⟩
    rw [SetLike.mem_coe, SymmGAP.eval_apply]
    exact Λ.sum_mem fun i _ ↦ Λ.smul_mem (m i) (hgen i).1
  exact ⟨l, P, hlr, hprop, hgen, subset_inter himgV hPΛ,
    fun x hx ↦ hcov x hx.1 hx.2, subset_inter hdilV (himgΛ ht)⟩

/-- Specialization of `tao_vu_proper_symmGAP` to $s = 1$: every symmetric GAP $P$ of rank $r$ in a
torsion-free additive commutative group $E$ is contained in a proper symmetric GAP $Q$ of rank
$l \le r$ with $\mathrm{size}(Q) \le (c_2 r)^{6 r^2}\,\mathrm{size}(P)$. -/
theorem tao_vu_proper_symmGAP_one :
    ∃ c₂ : ℝ, 1 ≤ c₂ ∧
      ∀ {E : Type*} [AddCommGroup E] [IsAddTorsionFree E] (r : ℕ) (P : SymmGAP E r),
        ∃ (l : ℕ) (Q : SymmGAP E l),
          l ≤ r ∧
          P.image ⊆ Q.image ∧
          Q.IsProper ∧
          (Q.size : ℝ) ≤ (c₂ * (r : ℝ)) ^ (6 * r ^ 2) * (P.size : ℝ) := by
  obtain ⟨c₂, hc₂, htv⟩ := tao_vu_proper_symmGAP
  refine ⟨c₂, hc₂, fun {E} _ _ r P ↦ ?_⟩
  obtain ⟨l, Q, hlr, hsub, hprop1, hsize⟩ := htv r Nat.one_pos P
  have hprop : Q.IsProper := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hdil : ∀ {m : Fin l → ℤ},
        m ∈ Q.box → m ∈ (Q.dilate (Nat.cast_pos.mpr Nat.one_pos)).box :=
      fun hm j ↦ by simpa [SymmGAP.dims_dilate] using hm j
    exact hprop1 (hdil hm₁) (hdil hm₂) heq
  refine ⟨l, Q, hlr, hsub, hprop, hsize.trans_eq ?_⟩
  rw [Nat.cast_one, one_mul, ← pow_mul, sq]
  ring_nf

private def toEucInt (r : ℕ) : (Fin r → ℤ) →+ EuclideanSpace ℝ (Fin r) where
  toFun ν := WithLp.toLp 2 fun j ↦ (ν j : ℝ)
  map_zero' := by ext j; simp
  map_add' μ ν := by ext j; simp

private lemma toEucInt_injective (r : ℕ) : Function.Injective (toEucInt r) := by
  intro μ ν heq
  ext j
  have hj := congrArg (fun x : EuclideanSpace ℝ (Fin r) ↦ x j) heq
  exact Int.cast_injective hj

private lemma mem_stdIntLattice_iff (r : ℕ) (x : EuclideanSpace ℝ (Fin r)) :
    x ∈ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin r) ℝ).toBasis) ↔
      ∃ ν : Fin r → ℤ, toEucInt r ν = x := by
  let b := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
  rw [b.mem_span_iff_repr_mem ℤ x]
  constructor
  · intro hx
    choose ν hν using hx
    refine ⟨ν, ?_⟩
    ext j
    have hrepr : b.repr x j = x j := by
      simp [b, EuclideanSpace.basisFun_toBasis]
    simpa [toEucInt, hrepr] using hν j
  · rintro ⟨ν, rfl⟩ i
    refine ⟨ν i, ?_⟩
    simp [b, toEucInt, EuclideanSpace.basisFun_toBasis]

/-- Finite integer-point corollary of `tao_vu_john_symmGAP`: for any symmetric convex set
$V \subseteq \mathbb{R}^r$ containing $0$ whose integer intersection $F = \{\nu \in \mathbb{Z}^r :
\nu \in V\}$ is finite, and any padding radius $\delta > 0$, there exists a symmetric GAP
$P$ of rank $l \le r$ in $\mathbb{Z}^r$ with injective evaluation map (so $P$ and every dilate
$P^u$ are proper) such that $\mathrm{Image}(P) \subseteq F \subseteq \mathrm{Image}(P^t)$
($t = (c_1 r)^{3r/2}$), every generator of $P$ embeds into $r \cdot (V + \overline{B}(0, \delta))$,
every element of $\mathrm{Image}(P^t)$ embeds into $t \cdot (V + \overline{B}(0, \delta))$, and
$\mathrm{size}(P^t) \le (2 t + 1)^r |F|$. -/
theorem exists_john_symmGAP_intLattice_of_finite :
    ∃ c₁ : ℝ, 1 ≤ c₁ ∧
      ∀ (r : ℕ) {V : Set (EuclideanSpace ℝ (Fin r))},
        Convex ℝ V → (∀ x ∈ V, -x ∈ V) →
        (0 : EuclideanSpace ℝ (Fin r)) ∈ V →
        {ν : Fin r → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V}.Finite →
        ∀ {δ : ℝ}, 0 < δ →
        ∀ {t : ℝ}, t = (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) → ∀ (ht : 0 < t),
          ∃ (l : ℕ) (P : SymmGAP (Fin r → ℤ) l),
            l ≤ r ∧
            Function.Injective P.eval ∧
            P.image ⊆ {ν : Fin r → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V} ∧
            {ν : Fin r → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V} ⊆ (P.dilate ht).image ∧
            (∀ i : Fin l, WithLp.toLp 2 (fun j ↦ (P.gen i j : ℝ)) ∈
              (r : ℝ) • (V + Metric.closedBall 0 δ)) ∧
            (∀ ν ∈ (P.dilate ht).image, WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈
              t • (V + Metric.closedBall 0 δ)) ∧
            ((P.dilate ht).size : ℝ) ≤
              (2 * t + 1) ^ r *
                ({ν : Fin r → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V}.ncard : ℝ) := by
  obtain ⟨c₁, hc₁, hjohn⟩ := tao_vu_john_symmGAP
  refine ⟨c₁, hc₁, fun r {V} hV_conv hV_symm hV_zero hfin {δ} hδ {t} ht_eq ht ↦ ?_⟩
  let b := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
  let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r)) := Submodule.span ℤ (Set.range b)
  let F : Set (Fin r → ℤ) := {ν : Fin r → ℤ | toEucInt r ν ∈ V}
  have hF_fin : F.Finite := hfin
  let FE : Set (EuclideanSpace ℝ (Fin r)) := toEucInt r '' F
  have hFE_fin : FE.Finite := hF_fin.image (toEucInt r)
  have h0F : (0 : Fin r → ℤ) ∈ F := by
    change toEucInt r 0 ∈ V
    rw [map_zero]
    exact hV_zero
  have h0FE : (0 : EuclideanSpace ℝ (Fin r)) ∈ FE := ⟨0, h0F, map_zero (toEucInt r)⟩
  have hFE_sub_V : FE ⊆ V := by rintro _ ⟨ν, hν, rfl⟩; exact hν
  have hFE_symm : ∀ x ∈ FE, -x ∈ FE := by
    rintro _ ⟨ν, hν, rfl⟩
    refine ⟨-ν, ?_, map_neg (toEucInt r) ν⟩
    change toEucInt r (-ν) ∈ V
    rw [map_neg]
    exact hV_symm _ hν
  let W : Set (EuclideanSpace ℝ (Fin r)) := convexHull ℝ FE
  have hW_comp : IsCompact W := hFE_fin.isCompact_convexHull (𝕜 := ℝ)
  have hW_cl : IsClosed W := hW_comp.isClosed
  have hW_conv : Convex ℝ W := convex_convexHull ℝ FE
  have h0W : (0 : EuclideanSpace ℝ (Fin r)) ∈ W := subset_convexHull ℝ FE h0FE
  have hW_nonempty : W.Nonempty := ⟨0, h0W⟩
  have hW_sub_V : W ⊆ V := convexHull_min hFE_sub_V hV_conv
  have hW_symm : ∀ x ∈ W, -x ∈ W := by
    have hconv_neg : Convex ℝ (-W) := fun x hx y hy a b ha hb hab ↦ by
      rw [Set.mem_neg] at hx hy ⊢
      simpa [smul_neg, neg_add_rev, add_comm] using hW_conv hx hy ha hb hab
    have hsub : W ⊆ -W := convexHull_min (fun x hx ↦
      Set.mem_neg.mpr (subset_convexHull ℝ FE (hFE_symm x hx))) hconv_neg
    intro x hx
    exact Set.mem_neg.mp (hsub hx)
  -- Separate compact `W` from the finite set of non-`V` lattice points inside `W + closedBall 0 1`
  let B₁ : Set (EuclideanSpace ℝ (Fin r)) := W + Metric.closedBall 0 1
  have hB₁_bdd : Bornology.IsBounded B₁ :=
    hW_comp.isBounded.add Metric.isBounded_closedBall
  have hlat_fin : (B₁ ∩ (Λ : Set _)).Finite := ZSpan.setFinite_inter b hB₁_bdd
  let F_bad : Set (EuclideanSpace ℝ (Fin r)) := (B₁ ∩ (Λ : Set _)) \ V
  have hbad_fin : F_bad.Finite := hlat_fin.subset Set.sdiff_subset
  have hbad_dist : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ y ∈ F_bad, ε₀ < Metric.infDist y W := by
    classical
    let fbad : Finset (EuclideanSpace ℝ (Fin r)) := hbad_fin.toFinset
    by_cases hemp : fbad = ∅
    · refine ⟨1, zero_lt_one, le_rfl, fun y hy ↦ ?_⟩
      have : y ∈ fbad := hbad_fin.mem_toFinset.mpr hy
      rw [hemp] at this
      exact absurd this (Finset.notMem_empty y)
    · have hne : fbad.Nonempty := Finset.ne_empty_iff_nonempty.mp hemp
      let dmin : ℝ := fbad.inf' hne fun y ↦ Metric.infDist y W
      have hdmin_pos : 0 < dmin := by
        dsimp only [dmin]
        rw [Finset.lt_inf'_iff]
        intro y hy
        have hy_bad : y ∈ F_bad := hbad_fin.mem_toFinset.mp hy
        have hy_notW : y ∉ W := fun hyW ↦ hy_bad.2 (hW_sub_V hyW)
        exact (hW_cl.notMem_iff_infDist_pos hW_nonempty).mp hy_notW
      refine ⟨min 1 (dmin / 2), lt_min zero_lt_one (half_pos hdmin_pos), min_le_left _ _,
        fun y hy ↦ ?_⟩
      have hy_in : y ∈ fbad := hbad_fin.mem_toFinset.mpr hy
      have hle : dmin ≤ Metric.infDist y W := Finset.inf'_le _ hy_in
      linarith [min_le_right 1 (dmin / 2)]
  obtain ⟨ε₀, hε₀_pos, hε₀_le1, hε₀_sep⟩ := hbad_dist
  set ε : ℝ := min ε₀ δ
  have hε_pos : 0 < ε := lt_min hε₀_pos hδ
  have hε_le_δ : ε ≤ δ := min_le_right _ _
  have hε_le_1 : ε ≤ 1 := (min_le_left _ _).trans hε₀_le1
  let Wε : Set (EuclideanSpace ℝ (Fin r)) := W + Metric.closedBall 0 ε
  have hWε_comp : IsCompact Wε := hW_comp.add (isCompact_closedBall 0 ε)
  have hWε_conv : Convex ℝ Wε := hW_conv.add (convex_closedBall 0 ε)
  have hWε_symm : ∀ x ∈ Wε, -x ∈ Wε := by
    rintro _ ⟨w, hw, z, hz, rfl⟩
    refine ⟨-w, hW_symm w hw, -z, ?_, by ext j; simp; ring⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hWε_int : (interior Wε).Nonempty := by
    refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 ε, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hε_pos⟩⟩
    intro z hz
    exact ⟨0, h0W, z, Metric.ball_subset_closedBall hz, zero_add z⟩
  have hWε_sub_pad : Wε ⊆ V + Metric.closedBall 0 δ :=
    Set.add_subset_add hW_sub_V (Metric.closedBall_subset_closedBall hε_le_δ)
  have hWε_lat : ∀ x : EuclideanSpace ℝ (Fin r),
      (x ∈ Wε ∧ x ∈ Λ) ↔ x ∈ FE := by
    intro x
    constructor
    · rintro ⟨⟨w, hw, z, hz, rfl⟩, hxΛ⟩
      have hxB₁ : w + z ∈ B₁ :=
        ⟨w, hw, z, Metric.closedBall_subset_closedBall hε_le_1 hz, rfl⟩
      have hxV : w + z ∈ V := by
        by_contra hx_notV
        have hx_bad : w + z ∈ F_bad := ⟨⟨hxB₁, hxΛ⟩, hx_notV⟩
        have hgt := hε₀_sep (w + z) hx_bad
        have hle : Metric.infDist (w + z) W ≤ ε := by
          calc Metric.infDist (w + z) W
              ≤ dist (w + z) w := Metric.infDist_le_dist_of_mem hw
            _ = ‖z‖ := by simp [dist_eq_norm]
            _ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        linarith [min_le_left ε₀ δ]
      obtain ⟨ν, hν_eq⟩ := (mem_stdIntLattice_iff r (w + z)).mp hxΛ
      refine ⟨ν, ?_, hν_eq⟩
      change toEucInt r ν ∈ V
      rwa [hν_eq]
    · rintro ⟨ν, hν, rfl⟩
      refine ⟨⟨toEucInt r ν, subset_convexHull ℝ FE ⟨ν, hν, rfl⟩, 0,
        Metric.mem_closedBall_self hε_pos.le, add_zero _⟩, ?_⟩
      exact (mem_stdIntLattice_iff r _).mpr ⟨ν, rfl⟩
  obtain ⟨l, PE, hlr, hPE_li, hPE_gen, hPE_img, hPE_cov, hPE_dil⟩ :=
    hjohn r hWε_comp hWε_conv hWε_symm hWε_int Λ ht_eq ht
  have hPE_inj : Function.Injective PE.eval := eval_injective_of_linearIndependent hPE_li
  have hgen_int : ∀ i : Fin l, ∃ g : Fin r → ℤ, toEucInt r g = PE.gen i :=
    fun i ↦ (mem_stdIntLattice_iff r (PE.gen i)).mp (hPE_gen i).1
  choose g hg_eq using hgen_int
  let P : SymmGAP (Fin r → ℤ) l :=
    { dims := PE.dims
      dims_pos := PE.dims_pos
      gen := g }
  have hmap_eval : ∀ m : Fin l → ℤ, toEucInt r (P.eval m) = PE.eval m := by
    intro m
    simp only [SymmGAP.eval_apply, map_sum, map_zsmul, P, hg_eq]
  have hP_inj : Function.Injective P.eval := fun m₁ m₂ heq ↦
    hPE_inj (by rw [← hmap_eval, ← hmap_eval, heq])
  have hP_prop : P.IsProper := fun _ _ _ _ heq ↦ hP_inj heq
  have hP_sub : P.image ⊆ F := by
    rintro _ ⟨m, hm, rfl⟩
    have hmemWε : PE.eval m ∈ Wε := hPE_img ⟨m, hm, rfl⟩
    have hmemΛ : PE.eval m ∈ Λ := by
      rw [← hmap_eval]
      exact (mem_stdIntLattice_iff r _).mpr ⟨P.eval m, rfl⟩
    obtain ⟨ν, hνF, hν_eq⟩ := (hWε_lat (PE.eval m)).mp ⟨hmemWε, hmemΛ⟩
    have heq_int : ν = P.eval m :=
      toEucInt_injective r (hν_eq.trans (hmap_eval m).symm)
    rwa [← heq_int]
  have hF_sub : F ⊆ (P.dilate ht).image := by
    intro ν hν
    have hx := (hWε_lat (toEucInt r ν)).mpr ⟨ν, hν, rfl⟩
    obtain ⟨m, hm, hm_eq⟩ := hPE_cov (toEucInt r ν) hx.1 hx.2
    refine ⟨m, hm, ?_⟩
    apply toEucInt_injective r
    simpa [SymmGAP.gen_dilate] using (hmap_eval m).trans hm_eq
  have hgen_pad : ∀ i : Fin l,
      toEucInt r (P.gen i) ∈ (r : ℝ) • (V + Metric.closedBall 0 δ) := by
    intro i
    change toEucInt r (g i) ∈ _
    rw [hg_eq i]
    exact Set.smul_set_mono hWε_sub_pad (hPE_gen i).2
  have hdil_pad : ∀ ν ∈ (P.dilate ht).image,
      toEucInt r ν ∈ t • (V + Metric.closedBall 0 δ) := by
    rintro _ ⟨m, hm, rfl⟩
    have hmem : (PE.dilate ht).eval m ∈ (PE.dilate ht).image := ⟨m, hm, rfl⟩
    have heq_eval : toEucInt r ((P.dilate ht).eval m) = (PE.dilate ht).eval m := by
      simpa [SymmGAP.eval_apply, SymmGAP.gen_dilate] using hmap_eval m
    rw [heq_eval]
    exact Set.smul_set_mono hWε_sub_pad (hPE_dil hmem)
  have hsize_dil : ((P.dilate ht).size : ℝ) ≤ (2 * t + 1) ^ r * (F.ncard : ℝ) := by
    have ht_ge1 : 1 ≤ t := ht_eq ▸ (johnDilate_pos hc₁ r).2
    have h1 : ((P.dilate ht).size : ℝ) ≤
        ((∏ j : Fin l, (2 * ⌊t * P.dims j⌋₊ + 1) : ℕ) : ℝ) := by
      exact_mod_cast P.size_dilate_le ht
    have h2 := P.prod_dilate_le_mul_prod ht
    have hprod_eq : (∏ j : Fin l, (2 * ⌊P.dims j⌋₊ + 1) : ℕ) = P.size :=
      (P.isProper_iff_size_eq_prod.mp hP_prop).symm
    have hsize_le : (P.size : ℝ) ≤ (F.ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hP_sub hF_fin
    have hpow : (2 * t + 1) ^ l ≤ (2 * t + 1) ^ r :=
      pow_le_pow_right₀ (by linarith) hlr
    calc ((P.dilate ht).size : ℝ)
        ≤ ((∏ j : Fin l, (2 * ⌊t * P.dims j⌋₊ + 1) : ℕ) : ℝ) := h1
      _ ≤ (2 * t + 1) ^ l * ((∏ j : Fin l, (2 * ⌊P.dims j⌋₊ + 1) : ℕ) : ℝ) := h2
      _ = (2 * t + 1) ^ l * (P.size : ℝ) := by rw [hprod_eq]
      _ ≤ (2 * t + 1) ^ r * (F.ncard : ℝ) :=
          mul_le_mul hpow hsize_le (Nat.cast_nonneg _) (by positivity)
  exact ⟨l, P, hlr, hP_inj, hP_sub, hF_sub, hgen_pad, hdil_pad, hsize_dil⟩

/-- Quantitative domination $\gamma_{r,s}(W, \tau) \le \beta_{r,m}(W, \tau)$ derived from
`exists_john_symmGAP_intLattice_of_finite`: with $B_r = (2 (c_1 r)^{3r/2} + 1)^r$ and
$m = \max(1, \lfloor s / B_r \rfloor)$, every CGAP in $\mathcal{K}_{r,m}$ is contained in an
element of $\mathcal{P}_{r,s}$, while $1 / m \le 2 B_r / s$. -/
theorem arakGamma_le_arakBeta_of_john :
    ∃ c₁ : ℝ, 1 ≤ c₁ ∧
      ∀ (r : ℕ) {s : ℕ}, 0 < s → ∀ (W : Measure ℝ) [IsFiniteMeasure W] (τ : ℝ),
        ∃ m : ℕ, 0 < m ∧
          arakGamma r s W τ ≤ arakBeta r m W τ ∧
          1 / (m : ℝ) ≤
            2 * (2 * (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) + 1) ^ r / (s : ℝ) := by
  obtain ⟨c₁, hc₁, hjohn⟩ := exists_john_symmGAP_intLattice_of_finite
  refine ⟨c₁, hc₁, fun r {s} hs W _ τ ↦ ?_⟩
  set t : ℝ := (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2)
  have ht : 0 < t := (johnDilate_pos hc₁ r).1
  set Br : ℝ := (2 * t + 1) ^ r
  have hBr_pos : 0 < Br := by positivity
  set m : ℕ := max 1 ⌊(s : ℝ) / Br⌋₊
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  refine ⟨m, hm_pos, ?_, ?_⟩
  · refine le_csInf ⟨_, {0}, isCGAP_singleton_zero r hm_pos, rfl⟩ ?_
    rintro _ ⟨K, hK, rfl⟩
    by_cases hlt : (s : ℝ) < Br
    · have hfl0 : ⌊(s : ℝ) / Br⌋₊ = 0 :=
        Nat.floor_eq_zero.mpr ((div_lt_one hBr_pos).mpr hlt)
      have hm1 : m = 1 := by simp [m, hfl0]
      have hK_zero : K = {0} := by
        have h0K : (0 : ℝ) ∈ K := hK.zero_mem
        have hcard1 : K.ncard ≤ 1 := hm1 ▸ hK.ncard_le
        exact Set.eq_singleton_iff_unique_mem.mpr ⟨h0K, fun x hx ↦ by
          by_contra hne
          have hsub : ({x, 0} : Set ℝ) ⊆ K := fun y hy ↦ by
            rcases hy with rfl | rfl <;> assumption
          have h2 : 2 ≤ K.ncard := by
            have := Set.ncard_le_ncard hsub hK.finite
            rwa [Set.ncard_pair hne] at this
          omega⟩
      rw [hK_zero]
      exact arakGamma_le_of_isGAPProj (isGAPProj_singleton_zero r hs) W τ
    · push Not at hlt
      have hfl_pos : 1 ≤ ⌊(s : ℝ) / Br⌋₊ :=
        (Nat.le_floor_iff (by positivity)).mpr (by simpa using (one_le_div hBr_pos).mpr hlt)
      have hm_eq : m = ⌊(s : ℝ) / Br⌋₊ := max_eq_right hfl_pos
      have hmBr : (m : ℝ) * Br ≤ (s : ℝ) := by
        rw [hm_eq]
        exact (le_div_iff₀ hBr_pos).mp (Nat.floor_le (by positivity))
      obtain ⟨h, V, _, hV_conv, hV_symm, hV_zero, hfin, hcard, rfl⟩ := hK
      obtain ⟨l, P, hlr, _, _, hF_sub, _, _, hsize_dil⟩ :=
        hjohn r hV_conv hV_symm hV_zero hfin zero_lt_one rfl ht
      have hsize_s : (P.dilate ht).size ≤ s := by
        have hreal : ((P.dilate ht).size : ℝ) ≤ (s : ℝ) := by
          calc ((P.dilate ht).size : ℝ)
              ≤ Br * ({ν : Fin r → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V}.ncard : ℝ) :=
                hsize_dil
            _ ≤ Br * (m : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hBr_pos.le
            _ = (m : ℝ) * Br := mul_comm _ _
            _ ≤ (s : ℝ) := hmBr
        exact_mod_cast hreal
      let K' : Set ℝ := {x : ℝ | ∃ ν ∈ (P.dilate ht).image, x = ∑ j : Fin r, (ν j : ℝ) * h j}
      have hK'_proj : IsGAPProj r s K' := isGAPProj_of_le_rank hlr h (P.dilate ht) hsize_s
      have hsub_K : {x : ℝ | ∃ ν : Fin r → ℤ,
          WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V ∧ x = ∑ j : Fin r, (ν j : ℝ) * h j} ⊆ K' := by
        rintro x ⟨ν, hν, rfl⟩
        exact ⟨ν, hF_sub hν, rfl⟩
      refine (arakGamma_le_of_isGAPProj hK'_proj W τ).trans ?_
      exact measureReal_mono (Set.compl_subset_compl.mpr (closedNhbd_mono_set hsub_K τ))
        (measure_ne_top W _)
  · have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    by_cases hlt : (s : ℝ) < Br
    · have h1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_pos
      calc 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ h1 hm_real_pos.le
        _ ≤ Br / (s : ℝ) := (one_le_div hs_pos).mpr hlt.le
        _ ≤ 2 * Br / (s : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hs_pos.le
    · push Not at hlt
      have hdiv_ge1 : 1 ≤ (s : ℝ) / Br := (one_le_div hBr_pos).mpr hlt
      have hfl_lt : (s : ℝ) / Br < (⌊(s : ℝ) / Br⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hfl_ge1 : (1 : ℝ) ≤ (⌊(s : ℝ) / Br⌋₊ : ℝ) := by
        have h1 : 1 ≤ ⌊(s : ℝ) / Br⌋₊ :=
          (Nat.le_floor_iff (by positivity)).mpr (by simpa using hdiv_ge1)
        exact_mod_cast h1
      have hm_ge : (⌊(s : ℝ) / Br⌋₊ : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast le_max_right 1 ⌊(s : ℝ) / Br⌋₊
      have hs_le : (s : ℝ) / Br ≤ 2 * (m : ℝ) := by linarith
      have hs_le' : (s : ℝ) ≤ 2 * (m : ℝ) * Br := (div_le_iff₀ hBr_pos).mp hs_le
      rw [div_le_div_iff₀ hm_real_pos hs_pos]
      linarith

end ProbabilityTheory

end
