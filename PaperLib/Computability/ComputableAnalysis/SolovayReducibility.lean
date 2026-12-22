/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.ComputableAnalysis.LeftComputableReal

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Computability.Reduce
import TauCeti.Computability.RE

/-!
# Solovay and S2a Reducibilities on Real Numbers

This module develops computably approximable real numbers ($\Delta^0_2$ reals), Solovay
reducibility, and $S_{2a}$-reducibility over $\mathbb{R}$:

- **Computably approximable reals** (`IsComputablyApproximableReal`): real limits of computable
  sequences of rational numbers, containing all left- and right-computable reals and all rationals,
  closed under negation, addition, and subtraction, yet forming only a countable subset of
  $\mathbb{R}$ (and hence omitting reals in $[0, 1)$).
- **Solovay reducibility** (`IsSolovayReducibleWith`, `IsSolovayReducible`): existence of a
  partial recursive rational map $g : \mathbb{Q} \rightharpoonup \mathbb{Q}$ satisfying
  $0 < \alpha - g(q) < c(\beta - q)$ for all rationals $q < \beta$, with constant positivity,
  left-limit approximation, reflexivity, transitivity, and downward closure of
  `IsLeftComputableReal`.
- **$S_{2a}$-reducibility** (`IsS2aReducibleWith`, `IsS2aReducible`): synchronous computable
  rational approximations $a_n \to \alpha$ and $b_n \to \beta$ satisfying
  $|\alpha - a_n| \le c (|\beta - b_n| + 2^{-n})$ for all $n \in \mathbb{N}$, together with the
  implication from Solovay reducibility over computably approximable targets (for left-computable
  constants $c$, arbitrarily tight constants $c' > c$, and unparametrized reducibility) and the
  strict separation witnessing two computably approximable reals that are $S_{2a}$-reducible but
  not Solovay reducible.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Computability.IsComputablyApproximableReal`: real numbers obtained as limits of computable
  sequences of rational numbers.
* `Computability.IsSolovayReducibleWith`, `Computability.IsSolovayReducible`: Solovay reducibility
  with an explicit constant $c \in \mathbb{R}$ and unparametrized Solovay reducibility
  $\alpha \le_{\mathrm{S}} \beta$.
* `Computability.IsS2aReducibleWith`, `Computability.IsS2aReducible`: $S_{2a}$-reducibility with
  an explicit constant $c \in \mathbb{R}$ and unparametrized $S_{2a}$-reducibility
  $\alpha \le_{S_{2a}} \beta$.

## Main results

* `Computability.IsLeftComputableReal.isComputablyApproximableReal`,
  `Computability.IsRightComputableReal.isComputablyApproximableReal`,
  `Computability.IsComputablyApproximableReal.neg`,
  `Computability.IsComputablyApproximableReal.add`,
  `Computability.IsComputablyApproximableReal.sub`,
  `Computability.exists_not_isComputablyApproximableReal_Ico`: closure properties and countability
  separation for computably approximable reals.
* `Computability.IsSolovayReducibleWith.pos_const`,
  `Computability.IsSolovayReducibleWith.tendsto_left`,
  `Computability.isSolovayReducible_refl`, `Computability.IsSolovayReducible.trans`,
  `Computability.IsLeftComputableReal.of_isSolovayReducibleWith`: preorder properties of Solovay
  reducibility and downward closure of left-computable reals.
* `Computability.isS2aReducibleWith_of_isSolovayReducibleWith`,
  `Computability.isS2aReducibleWith_of_isSolovayReducibleWith_lt`,
  `Computability.isS2aReducible_of_isSolovayReducible`: Solovay reducibility implies
  $S_{2a}$-reducibility on computably approximable targets.
* `Computability.exists_isS2aReducible_and_not_isSolovayReducible`: strict separation witnessing
  computably approximable reals with $\alpha \le_{S_{2a}} \beta$ and $\alpha \not\le_{\mathrm{S}}
  \beta$.

## References

* C. S. Calude, P. Hertling, B. Khoussainov, and Y. Wang, *Recursively enumerable reals and
  Chaitin $\Omega$ numbers*, Theoretical Computer Science **255** (2001), 125–149,
  `doi:10.1016/s0304-3975(99)00159-0`.
* X. Zheng and R. Rettinger, *On the extensions of Solovay-reducibility*, Computing and
  Combinatorics (COCOON 2004), Lecture Notes in Computer Science, Springer, Berlin, 2004,
  `doi:10.1007/978-3-540-27798-9_39`.
* R. G. Downey and D. R. Hirschfeldt, *Algorithmic Randomness and Complexity*, Theory and
  Applications of Computability, Springer, New York, 2010, ISBN 978-0-387-95567-4.
* Ivan Titov, *Solovay reducibility implies S2a-reducibility*, arXiv:2408.04074 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Topology

namespace Computability

/-! ### Computably approximable real numbers -/

section ComputablyApproximable

private abbrev encodeRat (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q

private abbrev encodeInt (z : ℤ) : ℕ := @Encodable.encode ℤ Primcodable.toEncodable z

private lemma ofNat_encodeRat (q : ℚ) : Denumerable.ofNat ℚ (encodeRat q) = q :=
  Denumerable.ofNat_encode q

private lemma ofNat_encodeInt (z : ℤ) : Denumerable.ofNat ℤ (encodeInt z) = z :=
  Denumerable.ofNat_encode z

/-- A real number $x \in \mathbb{R}$ is computably approximable ($\Delta^0_2$) if it is the limit
of a computable sequence of rational numbers. -/
def IsComputablyApproximableReal (x : ℝ) : Prop :=
  ∃ a : ℕ → ℚ, Computable a ∧ Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 x)

/-- Definitional equality for `IsComputablyApproximableReal`. -/
theorem isComputablyApproximableReal_def (x : ℝ) :
    IsComputablyApproximableReal x =
      ∃ a : ℕ → ℚ, Computable a ∧ Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 x) := by
  rfl

/-- Unfolding equivalence for `IsComputablyApproximableReal`. -/
@[simp, grind =]
theorem isComputablyApproximableReal_iff {x : ℝ} :
    IsComputablyApproximableReal x ↔
      ∃ a : ℕ → ℚ, Computable a ∧ Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 x) :=
  Iff.rfl

/-- Every left-computable real number is computably approximable. -/
theorem IsLeftComputableReal.isComputablyApproximableReal {x : ℝ}
    (hx : IsLeftComputableReal x) : IsComputablyApproximableReal x :=
  let ⟨a, ha, _, ht⟩ := isLeftComputableReal_iff.mp hx; ⟨a, ha, ht⟩

/-- Every right-computable real number is computably approximable. -/
theorem IsRightComputableReal.isComputablyApproximableReal {x : ℝ}
    (hx : IsRightComputableReal x) : IsComputablyApproximableReal x :=
  let ⟨b, hb, _, ht⟩ := isRightComputableReal_iff.mp hx; ⟨b, hb, ht⟩

/-- Every rational number $q \in \mathbb{Q}$ is computably approximable. -/
theorem isComputablyApproximableReal_ratCast (q : ℚ) : IsComputablyApproximableReal (q : ℝ) :=
  ⟨fun _ ↦ q, Computable.const q, tendsto_const_nhds⟩

/-- Computably approximable real numbers are closed under negation. -/
theorem IsComputablyApproximableReal.neg {x : ℝ} (hx : IsComputablyApproximableReal x) :
    IsComputablyApproximableReal (-x) :=
  let ⟨a, ha, ht⟩ := hx
  ⟨fun n ↦ -a n, computable_rat_neg.comp ha, by simpa only [Rat.cast_neg] using ht.neg⟩

/-- Computably approximable real numbers are closed under addition. -/
theorem IsComputablyApproximableReal.add {x y : ℝ}
    (hx : IsComputablyApproximableReal x) (hy : IsComputablyApproximableReal y) :
    IsComputablyApproximableReal (x + y) :=
  let ⟨a, ha, hta⟩ := hx; let ⟨b, hb, htb⟩ := hy
  ⟨fun n ↦ a n + b n, computable_rat_add.comp ha hb,
    by simpa only [Rat.cast_add] using hta.add htb⟩

/-- Computably approximable real numbers are closed under subtraction. -/
theorem IsComputablyApproximableReal.sub {x y : ℝ}
    (hx : IsComputablyApproximableReal x) (hy : IsComputablyApproximableReal y) :
    IsComputablyApproximableReal (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Positive non-vacuity witness for `IsComputablyApproximableReal`. -/
theorem exists_isComputablyApproximableReal : ∃ x : ℝ, IsComputablyApproximableReal x :=
  ⟨0, by simpa only [Rat.cast_zero] using isComputablyApproximableReal_ratCast 0⟩

/-- There exists a real number $\alpha \in [0, 1)$ that is not computably approximable, by
countability of computable rational sequences and uncountability of $[0, 1)$. -/
theorem exists_not_isComputablyApproximableReal_Ico :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ ¬ IsComputablyApproximableReal α := by
  classical
  let S : Set ℝ := {x : ℝ | IsComputablyApproximableReal x}
  let codeOf : S → {f : ℕ → ℕ // Computable f} := fun x ↦
    ⟨fun n ↦ encodeRat (Classical.choose x.property n),
      Computable.encode.comp (Classical.choose_spec x.property).1⟩
  have hinj : Function.Injective codeOf := fun x y hxy ↦ by
    have hseq : (fun n ↦ (Classical.choose x.property n : ℝ)) =
        fun n ↦ (Classical.choose y.property n : ℝ) := funext fun n ↦ by
      have hn : encodeRat (Classical.choose x.property n) =
          encodeRat (Classical.choose y.property n) :=
        congr_fun (congrArg Subtype.val hxy) n
      have hq := congrArg (Denumerable.ofNat ℚ) hn
      rw [ofNat_encodeRat, ofNat_encodeRat] at hq
      exact congrArg Rat.cast hq
    have htx := (Classical.choose_spec x.property).2
    have hty := (Classical.choose_spec y.property).2
    rw [hseq] at htx
    exact Subtype.ext (tendsto_nhds_unique htx hty)
  have hcount_S : S.Countable := Set.countable_coe_iff.mp (hinj.countable)
  have hunc : ¬ (Set.Ico (0 : ℝ) 1).Countable := by
    rw [Cardinal.Real.Ico_countable_iff]; norm_num
  have hnot_sub : ¬ Set.Ico (0 : ℝ) 1 ⊆ S := fun hsub ↦ hunc (hcount_S.mono hsub)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨α, ⟨h0, h1⟩, hnot⟩ := hnot_sub
  exact ⟨α, h0, h1, hnot⟩

/-- Negative non-tautology witness for `IsComputablyApproximableReal`. -/
theorem exists_not_isComputablyApproximableReal : ∃ α : ℝ, ¬ IsComputablyApproximableReal α :=
  let ⟨α, _, _, h⟩ := exists_not_isComputablyApproximableReal_Ico; ⟨α, h⟩

end ComputablyApproximable

/-! ### Solovay reducibility -/

section SolovayReducibility

/-- A real number $\alpha$ is Solovay reducible to $\beta$ with constant $c \in \mathbb{R}$ if
there exists a partial recursive function $g : \mathbb{Q} \rightharpoonup \mathbb{Q}$ such that
for every rational $q < \beta$, $g(q)$ converges and satisfies
$0 < \alpha - g(q) < c (\beta - q)$. -/
def IsSolovayReducibleWith (c α β : ℝ) : Prop :=
  ∃ g : ℚ →. ℚ, Partrec g ∧
    ∀ q : ℚ, (q : ℝ) < β → ∃ y ∈ g q, 0 < α - (y : ℝ) ∧ α - (y : ℝ) < c * (β - q)

/-- Definitional equality for `IsSolovayReducibleWith`. -/
theorem isSolovayReducibleWith_def (c α β : ℝ) :
    IsSolovayReducibleWith c α β =
      ∃ g : ℚ →. ℚ, Partrec g ∧
        ∀ q : ℚ, (q : ℝ) < β → ∃ y ∈ g q, 0 < α - (y : ℝ) ∧ α - (y : ℝ) < c * (β - q) := by
  rfl

/-- Unfolding equivalence for `IsSolovayReducibleWith`. -/
@[simp, grind =]
theorem isSolovayReducibleWith_iff {c α β : ℝ} :
    IsSolovayReducibleWith c α β ↔
      ∃ g : ℚ →. ℚ, Partrec g ∧
        ∀ q : ℚ, (q : ℝ) < β → ∃ y ∈ g q, 0 < α - (y : ℝ) ∧ α - (y : ℝ) < c * (β - q) :=
  Iff.rfl

/-- A real number $\alpha$ is Solovay reducible to $\beta$ ($\alpha \le_{\mathrm{S}} \beta$) if
`IsSolovayReducibleWith c α β` holds for some constant $c \in \mathbb{R}$. -/
def IsSolovayReducible (α β : ℝ) : Prop :=
  ∃ c : ℝ, IsSolovayReducibleWith c α β

/-- Definitional equality for `IsSolovayReducible`. -/
theorem isSolovayReducible_def (α β : ℝ) :
    IsSolovayReducible α β = ∃ c : ℝ, IsSolovayReducibleWith c α β := by rfl

/-- Unfolding equivalence for `IsSolovayReducible`. -/
@[simp, grind =]
theorem isSolovayReducible_iff {α β : ℝ} :
    IsSolovayReducible α β ↔ ∃ c : ℝ, IsSolovayReducibleWith c α β := Iff.rfl

/-- Every witnessing constant $c$ of `IsSolovayReducibleWith c α β` is strictly positive. -/
theorem IsSolovayReducibleWith.pos_const {c α β : ℝ} (h : IsSolovayReducibleWith c α β) :
    0 < c := by
  obtain ⟨g, -, hg⟩ := h
  obtain ⟨q, hq⟩ := exists_rat_lt β
  obtain ⟨y, -, hpos, hlt⟩ := hg q hq
  exact pos_of_mul_pos_left (hpos.trans hlt) (sub_nonneg.mpr hq.le)

/-- `IsSolovayReducibleWith` is monotone in the constant $c$. -/
theorem IsSolovayReducibleWith.mono_const {c c' α β : ℝ} (hcc' : c ≤ c')
    (h : IsSolovayReducibleWith c α β) : IsSolovayReducibleWith c' α β :=
  let ⟨g, hg, hspec⟩ := h
  ⟨g, hg, fun q hq ↦
    let ⟨y, hy, hpos, hlt⟩ := hspec q hq
    ⟨y, hy, hpos, hlt.trans_le (mul_le_mul_of_nonneg_right hcc' (sub_nonneg.mpr hq.le))⟩⟩

/-- Approximating $\beta$ from the left by rationals drives the Solovay witness values $g(q)$
arbitrarily close to $\alpha$. -/
theorem IsSolovayReducibleWith.tendsto_left {c α β : ℝ} (h : IsSolovayReducibleWith c α β) :
    ∃ g : ℚ →. ℚ, Partrec g ∧
      ∀ ε > 0, ∃ δ > 0, ∀ q : ℚ, β - δ < (q : ℝ) → (q : ℝ) < β →
        ∃ y ∈ g q, |α - (y : ℝ)| < ε := by
  have hc : 0 < c := h.pos_const
  obtain ⟨g, hg, hspec⟩ := h
  refine ⟨g, hg, fun ε hε ↦ ⟨ε / c, div_pos hε hc, fun q hq1 hq2 ↦ ?_⟩⟩
  obtain ⟨y, hy, hpos, hlt⟩ := hspec q hq2
  refine ⟨y, hy, ?_⟩
  rw [abs_of_pos hpos]
  exact hlt.trans
    (((mul_lt_mul_iff_right₀ hc).mpr (by linarith)).trans_eq (mul_div_cancel₀ ε hc.ne'))

/-- For every $c > 1$ and $\alpha \in \mathbb{R}$, $\alpha$ is Solovay reducible to itself with
constant $c$ via the identity partial function on $\mathbb{Q}$. -/
theorem isSolovayReducibleWith_refl_of_one_lt {α c : ℝ} (hc : 1 < c) :
    IsSolovayReducibleWith c α α :=
  ⟨Part.some, Computable.id.partrec, fun q hq ↦
    ⟨q, Part.mem_some _, sub_pos.mpr hq, by nlinarith⟩⟩

/-- Solovay reducibility is reflexive on $\mathbb{R}$. -/
theorem isSolovayReducible_refl (α : ℝ) : IsSolovayReducible α α :=
  ⟨2, isSolovayReducibleWith_refl_of_one_lt (by norm_num)⟩

/-- Solovay reducibility composes multiplicatively in the constant $c$. -/
theorem IsSolovayReducibleWith.trans {c₁ c₂ α β γ : ℝ}
    (h₁ : IsSolovayReducibleWith c₁ α β) (h₂ : IsSolovayReducibleWith c₂ β γ) :
    IsSolovayReducibleWith (c₁ * c₂) α γ := by
  have hc₁ : 0 < c₁ := h₁.pos_const
  obtain ⟨g₁, hg₁, hspec₁⟩ := h₁
  obtain ⟨g₂, hg₂, hspec₂⟩ := h₂
  refine ⟨fun q ↦ (g₂ q).bind g₁, Partrec.bind hg₂ (hg₁.comp Computable.snd).to₂, fun q hq ↦ ?_⟩
  obtain ⟨z, hz, hz_pos, hz_lt⟩ := hspec₂ q hq
  obtain ⟨y, hy, hy_pos, hy_lt⟩ := hspec₁ z (sub_pos.mp hz_pos)
  refine ⟨y, Part.mem_bind_iff.mpr ⟨z, hz, hy⟩, hy_pos, ?_⟩
  calc α - (y : ℝ) < c₁ * (β - z) := hy_lt
    _ < c₁ * (c₂ * (γ - q)) := mul_lt_mul_of_pos_left hz_lt hc₁
    _ = c₁ * c₂ * (γ - q) := by ring

/-- Solovay reducibility is transitive on $\mathbb{R}$. -/
theorem IsSolovayReducible.trans {α β γ : ℝ}
    (h₁ : IsSolovayReducible α β) (h₂ : IsSolovayReducible β γ) :
    IsSolovayReducible α γ :=
  let ⟨c₁, hc₁⟩ := h₁; let ⟨c₂, hc₂⟩ := h₂
  ⟨c₁ * c₂, hc₁.trans hc₂⟩

/-- Downward closure of left-computable reals under Solovay reducibility: if $\beta$ is
left-computable and $\alpha \le_{\mathrm{S}}^c \beta$, then $\alpha$ is left-computable. -/
theorem IsLeftComputableReal.of_isSolovayReducibleWith {c α β : ℝ}
    (hβ : IsLeftComputableReal β) (hS : IsSolovayReducibleWith c α β) :
    IsLeftComputableReal α := by
  have hc : 0 < c := hS.pos_const
  obtain ⟨g, hg, hspec⟩ := hS
  obtain ⟨b, hb_comp, hb_strict, hb_tend⟩ := isLeftComputableReal_iff_strictMono.mp hβ
  have hb_lt : ∀ n : ℕ, (b n : ℝ) < β := fun n ↦
    lt_of_lt_of_le (Rat.cast_lt.mpr (hb_strict (Nat.lt_succ_self n)))
      (ge_of_tendsto hb_tend (Filter.eventually_ge_atTop (n + 1) |>.mono fun m hm ↦
        Rat.cast_le.mpr (hb_strict.monotone hm)))
  have hdom : ∀ n : ℕ, (g (b n)).Dom := fun n ↦
    let ⟨y, hy, _⟩ := hspec (b n) (hb_lt n)
    Part.dom_iff_mem.mpr ⟨y, hy⟩
  let a : ℕ → ℚ := fun n ↦ (g (b n)).get (hdom n)
  have ha_mem : ∀ n : ℕ, a n ∈ g (b n) := fun n ↦ Part.get_mem (hdom n)
  have ha_comp : Computable a := (hg.comp hb_comp).of_eq_tot ha_mem
  have ha_spec : ∀ n : ℕ, 0 < α - (a n : ℝ) ∧ α - (a n : ℝ) < c * (β - b n) := fun n ↦ by
    obtain ⟨y, hy, h1, h2⟩ := hspec (b n) (hb_lt n)
    rw [Part.mem_unique (ha_mem n) hy]
    exact ⟨h1, h2⟩
  refine isLeftComputableReal_iff_rePred_lt.mpr ?_
  have hpred : ComputablePred fun p : ℚ × ℕ ↦ p.1 < a p.2 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, Computable.fst.pair (ha_comp.comp Computable.snd), fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  refine (ComputablePred.rePred_exists (p := fun r n ↦ r < a n) hpred).of_eq fun r ↦
    ⟨fun ⟨n, hrn⟩ ↦ ?_, fun hr ↦ ?_⟩
  · exact (Rat.cast_lt (K := ℝ).mpr hrn).trans (sub_pos.mp (ha_spec n).1)
  · have htend0 : Filter.Tendsto (fun n ↦ c * (β - (b n : ℝ))) Filter.atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero] using
        (tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := β)).sub hb_tend)
    obtain ⟨n, hn⟩ := (htend0.eventually (gt_mem_nhds (sub_pos.mpr hr))).exists
    exact ⟨n, Rat.cast_lt (K := ℝ).mp (by linarith [(ha_spec n).2])⟩

/-- Positive non-vacuity witness for `IsSolovayReducible`. -/
theorem exists_isSolovayReducible : ∃ α β : ℝ, IsSolovayReducible α β :=
  ⟨0, 0, isSolovayReducible_refl 0⟩

/-- Negative non-tautology witness for `IsSolovayReducible`. -/
theorem exists_not_isSolovayReducible : ∃ α β : ℝ, ¬ IsSolovayReducible α β := by
  obtain ⟨α, hnot⟩ := exists_not_isLeftComputableReal
  refine ⟨α, 0, fun ⟨c, hc⟩ ↦ ?_⟩
  exact hnot (IsLeftComputableReal.of_isSolovayReducibleWith
    (by simpa only [Rat.cast_zero] using isLeftComputableReal_ratCast 0) hc)

end SolovayReducibility

/-! ### $S_{2a}$-reducibility -/

section S2aReducibility

/-- A real number $\alpha$ is $S_{2a}$-reducible to $\beta$ with constant $c \in \mathbb{R}$ if
there exist computable rational sequences $a, b : \mathbb{N} \to \mathbb{Q}$ converging to
$\alpha$ and $\beta$ respectively such that
$|\alpha - a_n| \le c (|\beta - b_n| + 2^{-n})$ for all $n \in \mathbb{N}$. -/
def IsS2aReducibleWith (c α β : ℝ) : Prop :=
  ∃ a b : ℕ → ℚ, Computable a ∧ Computable b ∧
    Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 α) ∧
    Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 β) ∧
    ∀ n : ℕ, |α - (a n : ℝ)| ≤ c * (|β - (b n : ℝ)| + (2 : ℝ) ^ (-(n : ℤ)))

/-- Definitional equality for `IsS2aReducibleWith`. -/
theorem isS2aReducibleWith_def (c α β : ℝ) :
    IsS2aReducibleWith c α β =
      ∃ a b : ℕ → ℚ, Computable a ∧ Computable b ∧
        Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 α) ∧
        Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 β) ∧
        ∀ n : ℕ, |α - (a n : ℝ)| ≤ c * (|β - (b n : ℝ)| + (2 : ℝ) ^ (-(n : ℤ))) := by
  rfl

/-- Unfolding equivalence for `IsS2aReducibleWith`. -/
@[simp, grind =]
theorem isS2aReducibleWith_iff {c α β : ℝ} :
    IsS2aReducibleWith c α β ↔
      ∃ a b : ℕ → ℚ, Computable a ∧ Computable b ∧
        Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 α) ∧
        Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 β) ∧
        ∀ n : ℕ, |α - (a n : ℝ)| ≤ c * (|β - (b n : ℝ)| + (2 : ℝ) ^ (-(n : ℤ))) :=
  Iff.rfl

/-- A real number $\alpha$ is $S_{2a}$-reducible to $\beta$ ($\alpha \le_{S_{2a}} \beta$) if
`IsS2aReducibleWith c α β` holds for some constant $c \in \mathbb{R}$. -/
def IsS2aReducible (α β : ℝ) : Prop :=
  ∃ c : ℝ, IsS2aReducibleWith c α β

/-- Definitional equality for `IsS2aReducible`. -/
theorem isS2aReducible_def (α β : ℝ) :
    IsS2aReducible α β = ∃ c : ℝ, IsS2aReducibleWith c α β := by rfl

/-- Unfolding equivalence for `IsS2aReducible`. -/
@[simp, grind =]
theorem isS2aReducible_iff {α β : ℝ} :
    IsS2aReducible α β ↔ ∃ c : ℝ, IsS2aReducibleWith c α β := Iff.rfl

/-- If $\alpha$ is $S_{2a}$-reducible to $\beta$ with constant $c$, then $\alpha$ is computably
approximable. -/
theorem IsS2aReducibleWith.isComputablyApproximableReal_left {c α β : ℝ}
    (h : IsS2aReducibleWith c α β) : IsComputablyApproximableReal α :=
  let ⟨a, _, ha, _, hta, _⟩ := h; ⟨a, ha, hta⟩

/-- If $\alpha$ is $S_{2a}$-reducible to $\beta$ with constant $c$, then $\beta$ is computably
approximable. -/
theorem IsS2aReducibleWith.isComputablyApproximableReal_right {c α β : ℝ}
    (h : IsS2aReducibleWith c α β) : IsComputablyApproximableReal β :=
  let ⟨_, b, _, hb, _, htb, _⟩ := h; ⟨b, hb, htb⟩

/-- Every witnessing constant $c$ of `IsS2aReducibleWith c α β` is nonnegative. -/
theorem IsS2aReducibleWith.nonneg_const {c α β : ℝ} (h : IsS2aReducibleWith c α β) :
    0 ≤ c := by
  obtain ⟨a, b, -, -, -, -, hle⟩ := h
  have h0 := (abs_nonneg (α - (a 0 : ℝ))).trans (hle 0)
  have hpos : 0 < |β - (b 0 : ℝ)| + (2 : ℝ) ^ (-(0 : ℤ)) := by
    have : (2 : ℝ) ^ (-(0 : ℤ)) = 1 := by norm_num
    linarith [abs_nonneg (β - (b 0 : ℝ))]
  exact nonneg_of_mul_nonneg_left h0 hpos

/-- `IsS2aReducibleWith` is monotone in the constant $c$. -/
theorem IsS2aReducibleWith.mono_const {c c' α β : ℝ} (hcc' : c ≤ c')
    (h : IsS2aReducibleWith c α β) : IsS2aReducibleWith c' α β :=
  let ⟨a, b, ha, hb, hta, htb, hle⟩ := h
  ⟨a, b, ha, hb, hta, htb, fun n ↦
    (hle n).trans (mul_le_mul_of_nonneg_right hcc'
      (add_nonneg (abs_nonneg _) (zpow_nonneg (by positivity) _)))⟩

/-- Every computably approximable real number is $S_{2a}$-reducible to itself with constant
$1$. -/
theorem isS2aReducibleWith_refl {α : ℝ} (hα : IsComputablyApproximableReal α) :
    IsS2aReducibleWith 1 α α :=
  let ⟨a, ha, hta⟩ := hα
  ⟨a, a, ha, ha, hta, hta, fun n ↦ by
    rw [one_mul]; exact le_add_of_nonneg_right (zpow_nonneg (by positivity) _)⟩

/-- Every computably approximable real number is $S_{2a}$-reducible to itself with any constant
$c \ge 1$. -/
theorem isS2aReducibleWith_refl_of_one_le {α c : ℝ}
    (hα : IsComputablyApproximableReal α) (hc : 1 ≤ c) :
    IsS2aReducibleWith c α α :=
  (isS2aReducibleWith_refl hα).mono_const hc

/-- $S_{2a}$-reducibility is reflexive on computably approximable real numbers. -/
theorem isS2aReducible_refl {α : ℝ} (hα : IsComputablyApproximableReal α) :
    IsS2aReducible α α :=
  ⟨1, isS2aReducibleWith_refl hα⟩

/-- Positive non-vacuity witness for `IsS2aReducible`. -/
theorem exists_isS2aReducible : ∃ α β : ℝ, IsS2aReducible α β :=
  ⟨0, 0, isS2aReducible_refl
    (by simpa only [Rat.cast_zero] using isComputablyApproximableReal_ratCast 0)⟩

/-- Negative non-tautology witness for `IsS2aReducible`. -/
theorem exists_not_isS2aReducible : ∃ α β : ℝ, ¬ IsS2aReducible α β :=
  let ⟨α, hnot⟩ := exists_not_isComputablyApproximableReal
  ⟨α, α, fun ⟨_, hc⟩ ↦ hnot hc.isComputablyApproximableReal_left⟩

end S2aReducibility

/-! ### Implication from Solovay to $S_{2a}$ reducibility and strict separation -/

section SolovayToS2aAndSeparation

private lemma computable_rat_floor : Computable (Int.floor : ℚ → ℤ) := by
  have hz : Computable fun p : ℚ × ℕ ↦ (Denumerable.ofNat ℤ p.2 : ℚ) :=
    computable_rat_ofInt.comp ((Primrec.ofNat ℤ).to_comp.comp Computable.snd)
  have hpred : ComputablePred fun p : ℚ × ℕ ↦
      (Denumerable.ofNat ℤ p.2 : ℚ) ≤ p.1 ∧ p.1 < (Denumerable.ofNat ℤ p.2 : ℚ) + 1 :=
    (ComputablePred.computable_of_manyOneReducible
        ⟨_, hz.pair Computable.fst, fun _ ↦ Iff.rfl⟩ computablePred_rat_le).and
      (ComputablePred.computable_of_manyOneReducible
        ⟨_, Computable.fst.pair (computable_rat_add.comp hz (Computable.const 1)),
          fun _ ↦ Iff.rfl⟩ computablePred_rat_lt)
  have hex : ∀ q : ℚ, ∃ k : ℕ,
      (Denumerable.ofNat ℤ k : ℚ) ≤ q ∧ q < (Denumerable.ofNat ℤ k : ℚ) + 1 :=
    fun q ↦ ⟨encodeInt ⌊q⌋, by rw [ofNat_encodeInt]; exact ⟨Int.floor_le q, Int.lt_floor_add_one q⟩⟩
  exact ((Primrec.ofNat ℤ).to_comp.comp (Computable.find hpred hex)).of_eq fun q ↦
    (Int.floor_eq_iff.mpr (Nat.find_spec (hex q))).symm

private lemma primrec_two_pow : Primrec fun n : ℕ ↦ (2 : ℕ) ^ n :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂).of_eq fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      change 2 * Nat.rec 1 (fun a b ↦ 2 * (a, b).2) n = 2 ^ (n + 1)
      rw [ih, pow_succ, mul_comm]

private def evalRatOfCode (code : Nat.Partrec.Code) (s : ℕ) (q : ℚ) : Option ℚ :=
  (Nat.Partrec.Code.evaln s code (encodeRat q)).map (Denumerable.ofNat ℚ)

private lemma computable_evalRatOfCode (code : Nat.Partrec.Code) :
    Computable₂ (evalRatOfCode code) :=
  Computable₂.mk <| Computable.option_map
    (Nat.Partrec.Code.primrec_evaln.to_comp.comp
      ((Computable.fst.pair (Computable.const code)).pair
        (Computable.encode.comp Computable.snd)))
    ((Computable.ofNat ℚ).comp Computable.snd).to₂

private lemma evalRatOfCode_sound {g : ℚ →. ℚ} {code : Nat.Partrec.Code}
    (hcode : code.eval = fun k ↦ (g (Denumerable.ofNat ℚ k)).map encodeRat)
    {s : ℕ} {q y : ℚ} (hy : evalRatOfCode code s q = some y) : y ∈ g q := by
  simp only [evalRatOfCode, Option.map_eq_some_iff] at hy
  obtain ⟨e, he, rfl⟩ := hy
  have he_eval : e ∈ code.eval (encodeRat q) := Nat.Partrec.Code.evaln_sound he
  rw [hcode] at he_eval
  dsimp only at he_eval
  rw [ofNat_encodeRat, Part.mem_map_iff] at he_eval
  obtain ⟨y', hy', rfl⟩ := he_eval
  rwa [ofNat_encodeRat]

private lemma evalRatOfCode_complete {g : ℚ →. ℚ} {code : Nat.Partrec.Code}
    (hcode : code.eval = fun k ↦ (g (Denumerable.ofNat ℚ k)).map encodeRat)
    {q y : ℚ} (hy : y ∈ g q) :
    ∃ t : ℕ, ∀ s ≥ t, evalRatOfCode code s q = some y := by
  have he : encodeRat y ∈ code.eval (encodeRat q) := by
    rw [hcode]; dsimp only; rw [ofNat_encodeRat, Part.mem_map_iff]; exact ⟨y, hy, rfl⟩
  obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp he
  refine ⟨t, fun s hs ↦ ?_⟩
  have hs_eq : Nat.Partrec.Code.evaln s code (encodeRat q) = some (encodeRat y) :=
    Nat.Partrec.Code.evaln_mono hs ht
  simp only [evalRatOfCode, hs_eq, Option.map_some, ofNat_encodeRat]

private lemma tendsto_two_zpow_neg :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) Filter.atTop (𝓝 0) := by
  simpa only [zpow_neg, zpow_natCast, inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)

private def solovayM0 (b₀ : ℕ → ℚ) (ns : ℕ × ℕ) : ℤ :=
  ⌊(b₀ ns.2 - 1) * (2 : ℚ) ^ (ns.1 + 2)⌋

private lemma computable_solovayM0 {b₀ : ℕ → ℚ} (hb₀ : Computable b₀) :
    Computable (solovayM0 b₀) :=
  computable_rat_floor.comp <|
    computable_rat_mul.comp
      (computable_rat_sub.comp (hb₀.comp Computable.snd) (Computable.const 1))
      (computable_rat_pow.comp (Computable.const 2)
        (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 2)))

private def solovayGridPt (b₀ : ℕ → ℚ) (ns : ℕ × ℕ) (i : ℕ) : ℚ :=
  ((solovayM0 b₀ ns + (i : ℤ) : ℤ) : ℚ) * (2⁻¹ : ℚ) ^ (ns.1 + 2)

private lemma computable₂_solovayGridPt {b₀ : ℕ → ℚ} (hb₀ : Computable b₀) :
    Computable₂ (solovayGridPt b₀) :=
  Computable₂.mk <| computable_rat_mul.comp
    (computable_rat_ofInt.comp (primrec_int_add.to_comp.comp
      ((computable_solovayM0 hb₀).comp Computable.fst)
      (primrec_int_ofNat.to_comp.comp Computable.snd)))
    (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ))
      (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.fst) (Computable.const 2)))

private def solovayStepRel (b₀ c₀ : ℕ → ℚ) (code : Nat.Partrec.Code)
    (p : (((ℕ × ℕ) × ℕ) × ℚ) × ℕ) : Prop :=
  let ns := p.1.1.1; let d := p.1.1.2; let yk := p.1.2; let i := p.2
  ∃ yi : ℚ, evalRatOfCode code ns.2 (solovayGridPt b₀ ns i) = some yi ∧
    yk - yi < c₀ ns.2 *
      (solovayGridPt b₀ ns d - solovayGridPt b₀ ns i + (2⁻¹ : ℚ) ^ (ns.1 + 2)) ∧
    yi - yk < c₀ ns.2 * (2⁻¹ : ℚ) ^ (ns.1 + 2)

private lemma computablePred_solovayStepRel {b₀ c₀ : ℕ → ℚ} (hb₀ : Computable b₀)
    (hc₀ : Computable c₀) (code : Nat.Partrec.Code) :
    ComputablePred (solovayStepRel b₀ c₀ code) := by
  let A := (((ℕ × ℕ) × ℕ) × ℚ) × ℕ
  let P := A × ℚ
  have hgrid := computable₂_solovayGridPt hb₀
  let fns : P → ℕ × ℕ := fun p ↦ p.1.1.1.1
  have hns : Computable fns :=
    Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  let fd : P → ℕ := fun p ↦ p.1.1.1.2
  have hd : Computable fd :=
    Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  let fyk : P → ℚ := fun p ↦ p.1.1.2
  have hyk : Computable fyk :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  let fi : P → ℕ := fun p ↦ p.1.2
  have hi : Computable fi := Computable.snd.comp Computable.fst
  let fc0s : P → ℚ := fun p ↦ c₀ (fns p).2
  have hc0s : Computable fc0s := hc₀.comp (Computable.snd.comp hns)
  let fpow : P → ℚ := fun p ↦ (2⁻¹ : ℚ) ^ ((fns p).1 + 2)
  have hpow : Computable fpow :=
    computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ))
      (Primrec.nat_add.to_comp.comp (Computable.fst.comp hns) (Computable.const 2))
  let flhs1 : P → ℚ := fun p ↦ fyk p - p.2
  have hlhs1 : Computable flhs1 := computable_rat_sub.comp hyk Computable.snd
  let frhs1 : P → ℚ := fun p ↦
    fc0s p * (solovayGridPt b₀ (fns p) (fd p) - solovayGridPt b₀ (fns p) (fi p) + fpow p)
  have hrhs1 : Computable frhs1 :=
    computable_rat_mul.comp hc0s (computable_rat_add.comp
      (computable_rat_sub.comp (hgrid.comp hns hd) (hgrid.comp hns hi)) hpow)
  have hq1 : ComputablePred fun p : P ↦ flhs1 p < frhs1 p :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun p ↦ (flhs1 p, frhs1 p), hlhs1.pair hrhs1, fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  let flhs2 : P → ℚ := fun p ↦ p.2 - fyk p
  have hlhs2 : Computable flhs2 := computable_rat_sub.comp Computable.snd hyk
  let frhs2 : P → ℚ := fun p ↦ fc0s p * fpow p
  have hrhs2 : Computable frhs2 := computable_rat_mul.comp hc0s hpow
  have hq2 : ComputablePred fun p : P ↦ flhs2 p < frhs2 p :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun p ↦ (flhs2 p, frhs2 p), hlhs2.pair hrhs2, fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  let fev : A → Option ℚ := fun p ↦
    evalRatOfCode code p.1.1.1.2 (solovayGridPt b₀ p.1.1.1 p.2)
  have hev : Computable fev :=
    (computable_evalRatOfCode code).comp
      (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
      (hgrid.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd)
  exact (ComputablePred.exists_eq_some_and hev (hq1.and hq2)).of_eq fun p ↦ Iff.rfl

private def solovayGoodIdx (b₀ c₀ : ℕ → ℚ) (code : Nat.Partrec.Code)
    (nsd : (ℕ × ℕ) × ℕ) : Prop :=
  |solovayGridPt b₀ nsd.1 nsd.2 - b₀ nsd.1.2| ≤ (2⁻¹ : ℚ) ^ (nsd.1.1 + 1) ∧
    ∃ yk : ℚ, evalRatOfCode code nsd.1.2 (solovayGridPt b₀ nsd.1 nsd.2) = some yk ∧
      ∀ i < nsd.2 + 1, solovayStepRel b₀ c₀ code ((nsd, yk), i)

private lemma computablePred_solovayGoodIdx {b₀ c₀ : ℕ → ℚ} (hb₀ : Computable b₀)
    (hc₀ : Computable c₀) (code : Nat.Partrec.Code) :
    ComputablePred (solovayGoodIdx b₀ c₀ code) := by
  have hgrid := computable₂_solovayGridPt hb₀
  let flhs : (ℕ × ℕ) × ℕ → ℚ := fun nsd ↦ |solovayGridPt b₀ nsd.1 nsd.2 - b₀ nsd.1.2|
  have hlhs : Computable flhs :=
    computable_rat_abs.comp (computable_rat_sub.comp
      (hgrid.comp Computable.fst Computable.snd)
      (hb₀.comp (Computable.snd.comp Computable.fst)))
  let frhs : (ℕ × ℕ) × ℕ → ℚ := fun nsd ↦ (2⁻¹ : ℚ) ^ (nsd.1.1 + 1)
  have hrhs : Computable frhs :=
    computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ))
      (Computable.succ.comp (Computable.fst.comp Computable.fst))
  have hball : ComputablePred fun nsd : (ℕ × ℕ) × ℕ ↦ flhs nsd ≤ frhs nsd :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun nsd ↦ (flhs nsd, frhs nsd), hlhs.pair hrhs, fun _ ↦ Iff.rfl⟩ computablePred_rat_le
  have hexNot :=
    (ComputablePred.exists_lt (p := fun nsdy i ↦ ¬ solovayStepRel b₀ c₀ code (nsdy, i))
      (computablePred_solovayStepRel hb₀ hc₀ code).not).not
  let fmap : ((ℕ × ℕ) × ℕ) × ℚ → (((ℕ × ℕ) × ℕ) × ℚ) × ℕ := fun nsdy ↦ (nsdy, nsdy.1.2 + 1)
  have hfmap : Computable fmap :=
    Computable.id.pair (Computable.succ.comp (Computable.snd.comp Computable.fst))
  have hforAll : ComputablePred fun nsdy : ((ℕ × ℕ) × ℕ) × ℚ ↦
      ∀ i < nsdy.1.2 + 1, solovayStepRel b₀ c₀ code (nsdy, i) :=
    (ComputablePred.computable_of_manyOneReducible ⟨fmap, hfmap, fun _ ↦ Iff.rfl⟩ hexNot).of_eq
      fun nsdy ↦ by simp only [fmap, not_exists, not_and, not_not]
  let fev2 : (ℕ × ℕ) × ℕ → Option ℚ := fun nsd ↦
    evalRatOfCode code nsd.1.2 (solovayGridPt b₀ nsd.1 nsd.2)
  have hev2 : Computable fev2 :=
    (computable_evalRatOfCode code).comp (Computable.snd.comp Computable.fst)
      (hgrid.comp Computable.fst Computable.snd)
  exact (hball.and (ComputablePred.exists_eq_some_and hev2 hforAll)).of_eq fun nsd ↦ Iff.rfl

private def solovayGoodStage (b₀ c₀ : ℕ → ℚ) (code : Nat.Partrec.Code) (N₀ : ℕ)
    (ns : ℕ × ℕ) : Prop :=
  N₀ ≤ ns.2 ∧ ns.1 ≤ ns.2 ∧ ∃ d < 2 ^ (ns.1 + 2) + 4, solovayGoodIdx b₀ c₀ code (ns, d)

private lemma computablePred_solovayGoodStage {b₀ c₀ : ℕ → ℚ} (hb₀ : Computable b₀)
    (hc₀ : Computable c₀) (code : Nat.Partrec.Code) (N₀ : ℕ) :
    ComputablePred (solovayGoodStage b₀ c₀ code N₀) := by
  have hN₀ : ComputablePred fun ns : ℕ × ℕ ↦ N₀ ≤ ns.2 :=
    (Primrec.nat_le.comp (Primrec.const N₀) Primrec.snd).computablePred
  have hns : ComputablePred fun ns : ℕ × ℕ ↦ ns.1 ≤ ns.2 :=
    (Primrec.nat_le.comp Primrec.fst Primrec.snd).computablePred
  let fB : ℕ × ℕ → (ℕ × ℕ) × ℕ := fun ns ↦ (ns, 2 ^ (ns.1 + 2) + 4)
  have hfB : Computable fB :=
    Computable.id.pair (Primrec.nat_add.to_comp.comp
      (primrec_two_pow.to_comp.comp (Primrec.nat_add.to_comp.comp Computable.fst
        (Computable.const 2))) (Computable.const 4))
  have hexD : ComputablePred fun ns : ℕ × ℕ ↦
      ∃ d < 2 ^ (ns.1 + 2) + 4, solovayGoodIdx b₀ c₀ code (ns, d) :=
    ComputablePred.computable_of_manyOneReducible ⟨fB, hfB, fun _ ↦ Iff.rfl⟩
      (ComputablePred.exists_lt (p := fun ns d ↦ solovayGoodIdx b₀ c₀ code (ns, d))
        (computablePred_solovayGoodIdx hb₀ hc₀ code))
  exact (hN₀.and (hns.and hexD)).of_eq fun ns ↦ Iff.rfl

private lemma two_inv_pow_eq_zpow (k : ℕ) :
    ((2 : ℝ)⁻¹) ^ k = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]

private lemma four_le_two_pow_add_two (n : ℕ) : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
  have h : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

private lemma two_zpow_neg_add_three_mul (n : ℕ) :
    (2 : ℝ) ^ (-((n + 3 : ℕ) : ℤ)) * (2 : ℝ) ^ (n + 2) = 1 / 2 := by
  rw [show -((n + 3 : ℕ) : ℤ) = (-1 : ℤ) + -((n + 2 : ℕ) : ℤ) by omega,
    zpow_add₀ (by norm_num), mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  norm_num

private noncomputable def dyadicLeftIdx (β : ℝ) (n : ℕ) : ℤ :=
  ⌈β * (2 : ℝ) ^ (n + 2)⌉ - 1

private noncomputable def dyadicLeftApprox (β : ℝ) (n : ℕ) : ℚ :=
  (dyadicLeftIdx β n : ℚ) * (2⁻¹ : ℚ) ^ (n + 2)

private lemma dyadicLeftApprox_lt (β : ℝ) (n : ℕ) :
    (dyadicLeftApprox β n : ℝ) < β := by
  have hpow_inv : (2 : ℝ)⁻¹ ^ (n + 2) * (2 : ℝ) ^ (n + 2) = 1 := by
    rw [← mul_pow]; norm_num
  have hceil : (dyadicLeftIdx β n : ℝ) < β * (2 : ℝ) ^ (n + 2) := by
    push_cast [dyadicLeftIdx]; linarith [Int.ceil_lt_add_one (β * (2 : ℝ) ^ (n + 2))]
  calc (dyadicLeftApprox β n : ℝ)
      = (dyadicLeftIdx β n : ℝ) * (2 : ℝ)⁻¹ ^ (n + 2) := by
        push_cast [dyadicLeftApprox]; rfl
    _ < (β * (2 : ℝ) ^ (n + 2)) * (2 : ℝ)⁻¹ ^ (n + 2) :=
        mul_lt_mul_of_pos_right hceil (by positivity)
    _ = β := by rw [mul_assoc, mul_comm ((2 : ℝ) ^ (n + 2)), hpow_inv, mul_one]

private lemma sub_dyadicLeftApprox_le (β : ℝ) (n : ℕ) :
    β - (dyadicLeftApprox β n : ℝ) ≤ (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
  have hpow_inv : (2 : ℝ)⁻¹ ^ (n + 2) * (2 : ℝ) ^ (n + 2) = 1 := by
    rw [← mul_pow]; norm_num
  have hceil : β * (2 : ℝ) ^ (n + 2) ≤ (dyadicLeftIdx β n : ℝ) + 1 := by
    push_cast [dyadicLeftIdx]; linarith [Int.le_ceil (β * (2 : ℝ) ^ (n + 2))]
  calc β - (dyadicLeftApprox β n : ℝ)
      = (β * (2 : ℝ) ^ (n + 2) - (dyadicLeftIdx β n : ℝ)) * (2 : ℝ)⁻¹ ^ (n + 2) := by
        push_cast [dyadicLeftApprox]
        rw [sub_mul, mul_assoc β, mul_comm ((2 : ℝ) ^ (n + 2)), hpow_inv, mul_one]
    _ ≤ 1 * (2 : ℝ)⁻¹ ^ (n + 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by rw [one_mul, two_inv_pow_eq_zpow]

private lemma exists_solovayGoodStage {c α β : ℝ} {b₀ c₀ : ℕ → ℚ} {g : ℚ →. ℚ}
    {code : Nat.Partrec.Code} (hc_pos : 0 < c)
    (hb₀_tend : Filter.Tendsto (fun n ↦ (b₀ n : ℝ)) Filter.atTop (𝓝 β))
    (hc₀_tend : Filter.Tendsto (fun n ↦ (c₀ n : ℝ)) Filter.atTop (𝓝 c))
    (hg_spec : ∀ q : ℚ, (q : ℝ) < β → ∃ y ∈ g q, 0 < α - (y : ℝ) ∧ α - (y : ℝ) < c * (β - q))
    (hcode : code.eval = fun k ↦ (g (Denumerable.ofNat ℚ k)).map encodeRat)
    (N₀ n : ℕ) : ∃ s : ℕ, solovayGoodStage b₀ c₀ code N₀ (n, s) := by
  classical
  -- Step 1: Locate the dyadic left-approximation `rj` immediately below `β`.
  let j : ℤ := dyadicLeftIdx β n
  let rj : ℚ := dyadicLeftApprox β n
  have hj_lt : (rj : ℝ) < β := dyadicLeftApprox_lt β n
  have hβ_le : β - (rj : ℝ) ≤ (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := sub_dyadicLeftApprox_le β n
  have h2n3 : (2 : ℝ) ^ (-((n + 3 : ℕ) : ℤ)) * (2 : ℝ) ^ (n + 2) = 1 / 2 :=
    two_zpow_neg_add_three_mul n
  have h2_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := four_le_two_pow_add_two n
  obtain ⟨S₁, hS₁⟩ :=
    Metric.tendsto_atTop.mp hb₀_tend ((2 : ℝ) ^ (-((n + 3 : ℕ) : ℤ))) (zpow_pos (by norm_num) _)
  have hm_bnds : ∀ s ≥ S₁,
      solovayM0 b₀ (n, s) ≤ j ∧ j - solovayM0 b₀ (n, s) < (2 : ℤ) ^ (n + 2) + 4 := by
    intro s hs
    have hdist_abs := abs_lt.mp (by simpa only [Real.dist_eq, abs_sub_comm] using hS₁ s hs)
    have hfl_le : (solovayM0 b₀ (n, s) : ℝ) ≤ ((b₀ s - 1 : ℚ) : ℝ) * (2 : ℝ) ^ (n + 2) := by
      dsimp only [solovayM0]; exact_mod_cast Int.floor_le ((b₀ s - 1) * (2 : ℚ) ^ (n + 2))
    have hfl_gt : ((b₀ s - 1 : ℚ) : ℝ) * (2 : ℝ) ^ (n + 2) - 1 < (solovayM0 b₀ (n, s) : ℝ) := by
      have h := Int.lt_floor_add_one ((b₀ s - 1) * (2 : ℚ) ^ (n + 2))
      have hR : ((b₀ s - 1 : ℚ) : ℝ) * (2 : ℝ) ^ (n + 2) < (solovayM0 b₀ (n, s) : ℝ) + 1 := by
        dsimp only [solovayM0]; exact_mod_cast h
      linarith
    have hceil1 : β * (2 : ℝ) ^ (n + 2) ≤ (j : ℝ) + 1 := by
      push_cast [j, dyadicLeftIdx]; linarith [Int.le_ceil (β * (2 : ℝ) ^ (n + 2))]
    have hceil2 : (j : ℝ) < β * (2 : ℝ) ^ (n + 2) := by
      push_cast [j, dyadicLeftIdx]; linarith [Int.ceil_lt_add_one (β * (2 : ℝ) ^ (n + 2))]
    have hb_hi : ((b₀ s - 1 : ℚ) : ℝ) * (2 : ℝ) ^ (n + 2) <
        β * (2 : ℝ) ^ (n + 2) + 1 / 2 - (2 : ℝ) ^ (n + 2) := by
      push_cast; nlinarith [hdist_abs.1, h2n3]
    have hb_lo : β * (2 : ℝ) ^ (n + 2) - 1 / 2 - (2 : ℝ) ^ (n + 2) <
        ((b₀ s - 1 : ℚ) : ℝ) * (2 : ℝ) ^ (n + 2) := by
      push_cast; nlinarith [hdist_abs.2, h2n3]
    have h1R : (solovayM0 b₀ (n, s) : ℝ) ≤ (j : ℝ) := by linarith
    have h2R : ((j - solovayM0 b₀ (n, s) : ℤ) : ℝ) < (((2 : ℤ) ^ (n + 2) + 4 : ℤ) : ℝ) := by
      push_cast; linarith
    exact ⟨Int.cast_le (R := ℝ).mp h1R, Int.cast_lt (R := ℝ).mp h2R⟩
  -- Step 2: Uniformly wait for `code` to halt and `c₀` to exceed the strict Solovay ratios on the
  -- finite dyadic window `[kLo, j]`.
  let kLo : ℤ := Int.floor ((β - 2) * (2 : ℝ) ^ (n + 2))
  let lenK : ℕ := (j - kLo + 1).toNat
  have hkLo_le : kLo ≤ j := by
    have hfl : (kLo : ℝ) ≤ (β - 2) * (2 : ℝ) ^ (n + 2) := Int.floor_le _
    have hceil : β * (2 : ℝ) ^ (n + 2) - 1 ≤ (j : ℝ) := by
      push_cast [j, dyadicLeftIdx]; linarith [Int.le_ceil (β * (2 : ℝ) ^ (n + 2))]
    exact Int.cast_le (R := ℝ).mp (by linarith)
  let pt : ℕ → ℚ := fun t ↦ ((kLo + (t : ℤ) : ℤ) : ℚ) * (2⁻¹ : ℚ) ^ (n + 2)
  have hpt_last : pt (lenK - 1) = rj := by
    dsimp only [pt, rj, dyadicLeftApprox]
    congr 1; exact_mod_cast (show kLo + ((lenK - 1 : ℕ) : ℤ) = j by omega)
  have hpt_lt : ∀ t < lenK, (pt t : ℝ) < β := fun t ht ↦ by
    have hle : kLo + (t : ℤ) ≤ j := by omega
    have hleR : (pt t : ℝ) ≤ (rj : ℝ) := by
      push_cast [pt, rj, dyadicLeftApprox]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
    exact hleR.trans_lt hj_lt
  choose y hy_mem hy_pos hy_lt using fun t (ht : t < lenK) ↦ hg_spec (pt t) (hpt_lt t ht)
  choose T hT using fun t : Fin lenK ↦ evalRatOfCode_complete hcode (hy_mem t.val t.isLt)
  let S_eval : ℕ := Finset.univ.sup T
  have h_strict : ∀ t (ht : t < lenK),
      ((y (lenK - 1) (by omega) : ℝ) - (y t ht : ℝ)) <
          c * ((rj : ℝ) - (pt t : ℝ) + (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))) ∧
        ((y t ht : ℝ) - (y (lenK - 1) (by omega) : ℝ)) <
          c * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
    intro t ht
    have hy_last_mem : y (lenK - 1) (by omega) ∈ g rj := by
      rw [← hpt_last]; exact hy_mem (lenK - 1) (by omega)
    obtain ⟨y', hy', hy'_pos, hy'_lt⟩ := hg_spec rj hj_lt
    have hy_last_eq := Part.mem_unique hy_last_mem hy'
    have hy_last_pos : 0 < α - (y (lenK - 1) (by omega) : ℝ) := hy_last_eq ▸ hy'_pos
    have hy_last_lt : α - (y (lenK - 1) (by omega) : ℝ) < c * (β - (rj : ℝ)) :=
      hy_last_eq ▸ hy'_lt
    constructor
    · calc (y (lenK - 1) (by omega) : ℝ) - (y t ht : ℝ)
          < α - (y t ht : ℝ) := by linarith [hy_last_pos]
        _ < c * (β - (pt t : ℝ)) := hy_lt t ht
        _ = c * ((rj : ℝ) - (pt t : ℝ) + (β - (rj : ℝ))) := by ring
        _ ≤ c * ((rj : ℝ) - (pt t : ℝ) + (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))) :=
          mul_le_mul_of_nonneg_left (by linarith [hβ_le]) hc_pos.le
    · calc (y t ht : ℝ) - (y (lenK - 1) (by omega) : ℝ)
          < α - (y (lenK - 1) (by omega) : ℝ) := by linarith [hy_pos t ht]
        _ < c * (β - (rj : ℝ)) := hy_last_lt
        _ ≤ c * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left hβ_le hc_pos.le
  have hc_wait : ∀ t : Fin lenK, ∃ M : ℕ, ∀ s ≥ M,
      ((y (lenK - 1) (by omega) : ℝ) - (y t.val t.isLt : ℝ)) <
        (c₀ s : ℝ) * ((rj : ℝ) - (pt t.val : ℝ) + (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))) ∧
      ((y t.val t.isLt : ℝ) - (y (lenK - 1) (by omega) : ℝ)) <
        (c₀ s : ℝ) * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
    intro t
    have ht1 := hc₀_tend.mul
      (tendsto_const_nhds (x := (rj : ℝ) - (pt t.val : ℝ) + (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))))
    have ht2 := hc₀_tend.mul (tendsto_const_nhds (x := (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))))
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
      (ht1.eventually (lt_mem_nhds (h_strict t.val t.isLt).1))
    obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp
      (ht2.eventually (lt_mem_nhds (h_strict t.val t.isLt).2))
    exact ⟨max M₁ M₂, fun s hs ↦
      ⟨hM₁ s ((le_max_left _ _).trans hs), hM₂ s ((le_max_right _ _).trans hs)⟩⟩
  choose Tc hTc using hc_wait
  let S_c : ℕ := Finset.univ.sup Tc
  -- Step 3: Take `S` past all thresholds and verify `solovayGoodIdx` at grid index `d`.
  let S := max (max N₀ n) (max S₁ (max S_eval S_c))
  refine ⟨S, (le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  have hS₁_le : S₁ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hS_eval : S_eval ≤ S :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hS_c : S_c ≤ S :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hm_le, hm_diff⟩ := hm_bnds S hS₁_le
  let d : ℕ := (j - solovayM0 b₀ (n, S)).toNat
  have hd_eq : solovayM0 b₀ (n, S) + (d : ℤ) = j := by dsimp only [d]; omega
  have hd_lt : d < 2 ^ (n + 2) + 4 := by
    have h1 : (d : ℤ) < (2 : ℤ) ^ (n + 2) + 4 := by dsimp only [d]; omega
    exact_mod_cast h1
  have hgrid_eq : solovayGridPt b₀ (n, S) d = rj := by
    dsimp only [solovayGridPt, rj, dyadicLeftApprox]; rw [hd_eq]
  have hdist : |β - (b₀ S : ℝ)| < (2 : ℝ) ^ (-((n + 3 : ℕ) : ℤ)) := by
    simpa only [Real.dist_eq, abs_sub_comm] using hS₁ S hS₁_le
  have hkLo_m₀ : kLo ≤ solovayM0 b₀ (n, S) := by
    have hfl1 : (kLo : ℝ) ≤ (β - 2) * (2 : ℝ) ^ (n + 2) := Int.floor_le _
    have hfl2 : ((b₀ S - 1 : ℚ) : ℝ) * (2 : ℝ) ^ (n + 2) - 1 < (solovayM0 b₀ (n, S) : ℝ) := by
      have h := Int.lt_floor_add_one ((b₀ S - 1) * (2 : ℚ) ^ (n + 2))
      have hR : ((b₀ S - 1 : ℚ) : ℝ) * (2 : ℝ) ^ (n + 2) < (solovayM0 b₀ (n, S) : ℝ) + 1 := by
        dsimp only [solovayM0]; exact_mod_cast h
      linarith
    have hb_lo : β - 1 - (2 : ℝ) ^ (-((n + 3 : ℕ) : ℤ)) < ((b₀ S - 1 : ℚ) : ℝ) := by
      rw [Rat.cast_sub, Rat.cast_one]; linarith [(abs_lt.mp hdist).2]
    have hmul : (β - 2) * (2 : ℝ) ^ (n + 2) <
        ((b₀ S - 1 : ℚ) : ℝ) * (2 : ℝ) ^ (n + 2) - 1 := by
      nlinarith [h2n3, h2_ge]
    exact (Int.cast_lt (R := ℝ).mp (by linarith)).le
  have hball : |solovayGridPt b₀ (n, S) d - b₀ S| ≤ (2⁻¹ : ℚ) ^ (n + 1) := by
    rw [hgrid_eq]
    have htri : |(rj : ℝ) - (b₀ S : ℝ)| ≤ |(rj : ℝ) - β| + |β - (b₀ S : ℝ)| := by
      simpa only [sub_add_sub_cancel] using abs_add_le ((rj : ℝ) - β) (β - (b₀ S : ℝ))
    have hrj_abs : |(rj : ℝ) - β| ≤ (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hj_lt.le), neg_sub]; exact hβ_le
    have hsum : (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((n + 3 : ℕ) : ℤ)) ≤
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
      have h1 : (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) = (1 / 2) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
        rw [show -((n + 2 : ℕ) : ℤ) = (-1 : ℤ) + -((n + 1 : ℕ) : ℤ) by omega,
          zpow_add₀ (by norm_num)]; norm_num
      have h2 : (2 : ℝ) ^ (-((n + 3 : ℕ) : ℤ)) = (1 / 4) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
        rw [show -((n + 3 : ℕ) : ℤ) = (-2 : ℤ) + -((n + 1 : ℕ) : ℤ) by omega,
          zpow_add₀ (by norm_num)]; norm_num
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := zpow_pos (by norm_num) _
      linarith
    have hR : |(rj : ℝ) - (b₀ S : ℝ)| ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
      linarith [htri, hrj_abs, hdist, hsum, two_inv_pow_eq_zpow (n + 1)]
    exact Rat.cast_le (K := ℝ).mp (by push_cast; exact hR)
  have hlast_eval : evalRatOfCode code S rj = some (y (lenK - 1) (by omega)) := by
    rw [← hpt_last]
    exact hT ⟨lenK - 1, by omega⟩ S ((Finset.le_sup (Finset.mem_univ _)).trans hS_eval)
  refine ⟨d, hd_lt, hball, y (lenK - 1) (by omega), hgrid_eq ▸ hlast_eval, fun i hi ↦ ?_⟩
  have hi' : i ≤ d := by dsimp only at hi; omega
  have hd' : (d : ℤ) = j - solovayM0 b₀ (n, S) := by dsimp only [d]; omega
  let t : ℕ := (solovayM0 b₀ (n, S) - kLo).toNat + i
  have ht_lt : t < lenK := by dsimp only [t, lenK]; omega
  have hgrid_pt : solovayGridPt b₀ (n, S) i = pt t := by
    dsimp only [solovayGridPt, pt, t]
    congr 1; exact_mod_cast (by omega : solovayM0 b₀ (n, S) + (i : ℤ) = kLo + (t : ℤ))
  refine ⟨y t ht_lt, ?_, ?_, ?_⟩
  · dsimp only; rw [hgrid_pt]
    exact hT ⟨t, ht_lt⟩ S ((Finset.le_sup (Finset.mem_univ _)).trans hS_eval)
  · have hltR := (hTc ⟨t, ht_lt⟩ S ((Finset.le_sup (Finset.mem_univ _)).trans hS_c)).1
    dsimp only at hltR ⊢; rw [← hgrid_eq, ← hgrid_pt, ← two_inv_pow_eq_zpow (n + 2)] at hltR
    exact Rat.cast_lt (K := ℝ).mp (by push_cast; exact hltR)
  · have hltR := (hTc ⟨t, ht_lt⟩ S ((Finset.le_sup (Finset.mem_univ _)).trans hS_c)).2
    dsimp only at hltR ⊢; rw [← two_inv_pow_eq_zpow (n + 2)] at hltR
    exact Rat.cast_lt (K := ℝ).mp (by push_cast; exact hltR)

private lemma solovay_s2a_bound_of_goodIdx {c α β : ℝ} {b₀ c₀ : ℕ → ℚ} {g : ℚ →. ℚ}
    {code : Nat.Partrec.Code} (hc_pos : 0 < c) (hc₀_le : ∀ s : ℕ, (c₀ s : ℝ) ≤ c)
    (hg_spec : ∀ q : ℚ, (q : ℝ) < β → ∃ y ∈ g q, 0 < α - (y : ℝ) ∧ α - (y : ℝ) < c * (β - q))
    (hcode : code.eval = fun k ↦ (g (Denumerable.ofNat ℚ k)).map encodeRat)
    {n s d : ℕ} (hclose : |β - (b₀ s : ℝ)| < 1 / 2)
    (hgood : solovayGoodIdx b₀ c₀ code ((n, s), d)) :
    let bn := solovayGridPt b₀ (n, s) d
    let an := (evalRatOfCode code s bn).getD 0
    |α - (an : ℝ)| ≤ c * (|β - (bn : ℝ)| + (2 : ℝ) ^ (-(n : ℤ))) := by
  intro bn an
  obtain ⟨-, yk, hyk_eval, hstep⟩ := hgood
  have ha_eq : an = yk := by dsimp only [an, bn]; rw [hyk_eval, Option.getD_some]
  rw [ha_eq]
  have hyk_mem : yk ∈ g bn := evalRatOfCode_sound hcode hyk_eval
  -- Case 1: `bn < β` — the Solovay hypothesis applies directly to `bn`.
  by_cases hlt_β : (bn : ℝ) < β
  · obtain ⟨y', hy', hy'_pos, hy'_lt⟩ := hg_spec bn hlt_β
    rw [Part.mem_unique hyk_mem hy', abs_of_pos hy'_pos, abs_of_pos (sub_pos.mpr hlt_β)]
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℤ)) := zpow_nonneg (by norm_num) _
    linarith [mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnonneg :
      β - (bn : ℝ) ≤ β - (bn : ℝ) + (2 : ℝ) ^ (-(n : ℤ))) hc_pos.le]
  -- Case 2: `β ≤ bn` — compare `yk` against the dyadic left-approximation `rj < β` in the grid.
  · have hle_bn : β ≤ (bn : ℝ) := not_lt.mp hlt_β
    let j : ℤ := dyadicLeftIdx β n
    let rj : ℚ := dyadicLeftApprox β n
    have hrj_lt : (rj : ℝ) < β := dyadicLeftApprox_lt β n
    have hβ_rj : β - (rj : ℝ) ≤ (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := sub_dyadicLeftApprox_le β n
    have hm₀_lt_j : solovayM0 b₀ (n, s) < j := by
      have hdist := abs_lt.mp hclose
      have hfl_le : (solovayM0 b₀ (n, s) : ℝ) ≤ ((b₀ s - 1 : ℚ) : ℝ) * (2 : ℝ) ^ (n + 2) := by
        dsimp only [solovayM0]; exact_mod_cast Int.floor_le ((b₀ s - 1) * (2 : ℚ) ^ (n + 2))
      have hceil : β * (2 : ℝ) ^ (n + 2) - 1 ≤ (j : ℝ) := by
        push_cast [j, dyadicLeftIdx]; linarith [Int.le_ceil (β * (2 : ℝ) ^ (n + 2))]
      have h2_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := four_le_two_pow_add_two n
      have hb_hi : ((b₀ s - 1 : ℚ) : ℝ) * (2 : ℝ) ^ (n + 2) <
          β * (2 : ℝ) ^ (n + 2) - (1 / 2) * (2 : ℝ) ^ (n + 2) := by
        push_cast; nlinarith [hdist.1]
      exact Int.cast_lt (R := ℝ).mp (by linarith)
    have hj_lt_d : j < solovayM0 b₀ (n, s) + (d : ℤ) := by
      have hrj_lt_bQ : rj < bn := Rat.cast_lt (K := ℝ).mp (hrj_lt.trans_le hle_bn)
      dsimp only [bn, solovayGridPt, rj, dyadicLeftApprox] at hrj_lt_bQ
      have hmul :=
        lt_of_mul_lt_mul_right hrj_lt_bQ (by positivity : (0 : ℚ) ≤ (2⁻¹ : ℚ) ^ (n + 2))
      exact_mod_cast hmul
    let i : ℕ := (j - solovayM0 b₀ (n, s)).toNat
    have hi_lt : i < d + 1 := by dsimp only [i]; omega
    have hgrid_i : solovayGridPt b₀ (n, s) i = rj := by
      dsimp only [solovayGridPt, rj, dyadicLeftApprox, i]
      congr 1; exact_mod_cast (by omega : solovayM0 b₀ (n, s) + (i : ℤ) = j)
    dsimp only [solovayStepRel] at hstep
    obtain ⟨yi, hyi_eval, hyk_sub_yi, hyi_sub_yk⟩ := hstep i hi_lt
    change evalRatOfCode code s (solovayGridPt b₀ (n, s) i) = some yi at hyi_eval
    change yk - yi < c₀ s *
      (solovayGridPt b₀ (n, s) d - solovayGridPt b₀ (n, s) i + (2⁻¹ : ℚ) ^ (n + 2)) at hyk_sub_yi
    change yi - yk < c₀ s * (2⁻¹ : ℚ) ^ (n + 2) at hyi_sub_yk
    rw [hgrid_i] at hyi_eval hyk_sub_yi
    obtain ⟨y', hy', hy'_pos, hy'_lt⟩ := hg_spec rj hrj_lt
    rw [Part.mem_unique (evalRatOfCode_sound hcode hyi_eval) hy'] at hyk_sub_yi hyi_sub_yk
    have hc₀_bnd : (c₀ s : ℝ) ≤ c := hc₀_le s
    have hzpow2 : (2 : ℝ)⁻¹ ^ (n + 2) = (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) :=
      two_inv_pow_eq_zpow (n + 2)
    have hzpow_half : (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) ≤
        (2 : ℝ) ^ (-(n : ℤ)) := by
      have h1 : (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
        rw [show -((n + 2 : ℕ) : ℤ) = (-2 : ℤ) + -(n : ℤ) by omega, zpow_add₀ (by norm_num)]
        norm_num
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos (by norm_num) _
      linarith
    have hyk_hi : (yk : ℝ) - α ≤ c * (|β - (bn : ℝ)| + (2 : ℝ) ^ (-(n : ℤ))) := by
      have hR : (yk : ℝ) - (y' : ℝ) < (c₀ s : ℝ) *
          ((bn : ℝ) - (rj : ℝ) + (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))) := by
        have h := Rat.cast_lt (K := ℝ).mpr hyk_sub_yi
        push_cast at h; rw [hzpow2] at h; exact h
      have hbrj_nonneg : 0 ≤ (bn : ℝ) - (rj : ℝ) + (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
        have h1 : (0 : ℝ) ≤ (bn : ℝ) - (rj : ℝ) := sub_nonneg.mpr (hrj_lt.le.trans hle_bn)
        linarith [zpow_pos (a := (2 : ℝ)) (by norm_num) (-((n + 2 : ℕ) : ℤ))]
      have hdist_step : (bn : ℝ) - (rj : ℝ) + (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) ≤
          |β - (bn : ℝ)| + (2 : ℝ) ^ (-(n : ℤ)) := by
        rw [abs_of_nonpos (sub_nonpos.mpr hle_bn), neg_sub]
        linarith [hβ_rj, hzpow_half]
      exact le_of_lt <| by
        calc (yk : ℝ) - α < (yk : ℝ) - (y' : ℝ) := by linarith [hy'_pos]
          _ < (c₀ s : ℝ) * ((bn : ℝ) - (rj : ℝ) + (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))) := hR
          _ ≤ c * ((bn : ℝ) - (rj : ℝ) + (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_right hc₀_bnd hbrj_nonneg
          _ ≤ c * (|β - (bn : ℝ)| + (2 : ℝ) ^ (-(n : ℤ))) :=
            mul_le_mul_of_nonneg_left hdist_step hc_pos.le
    have hyk_lo : α - (yk : ℝ) ≤ c * (|β - (bn : ℝ)| + (2 : ℝ) ^ (-(n : ℤ))) := by
      have hR : (y' : ℝ) - (yk : ℝ) < (c₀ s : ℝ) * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
        have h := Rat.cast_lt (K := ℝ).mpr hyi_sub_yk
        push_cast at h; rw [hzpow2] at h; exact h
      have hc_step : (c₀ s : ℝ) * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) ≤
          c * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) :=
        mul_le_mul_of_nonneg_right hc₀_bnd (zpow_nonneg (by norm_num) _)
      have hrj_step : α - (y' : ℝ) < c * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) :=
        hy'_lt.trans_le (mul_le_mul_of_nonneg_left hβ_rj hc_pos.le)
      exact le_of_lt <| by
        calc α - (yk : ℝ) = (α - (y' : ℝ)) + ((y' : ℝ) - (yk : ℝ)) := by ring
          _ < c * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) + c * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
            linarith [hc_step]
          _ ≤ c * (2 : ℝ) ^ (-(n : ℤ)) := by
            have := mul_le_mul_of_nonneg_left hzpow_half hc_pos.le; linarith
          _ ≤ c * (|β - (bn : ℝ)| + (2 : ℝ) ^ (-(n : ℤ))) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hc_pos.le
    exact abs_le.mpr ⟨by linarith [hyk_hi], by linarith [hyk_lo]⟩

/-- **Solovay-to-$S_{2a}$ implication with a left-computable constant**: if $\beta$ is computably
approximable, $c$ is left-computable, and $\alpha \le_{\mathrm{S}}^c \beta$, then $\alpha$ is
computably approximable and $\alpha \le_{S_{2a}}^c \beta$. -/
theorem isS2aReducibleWith_of_isSolovayReducibleWith {c α β : ℝ}
    (hβ : IsComputablyApproximableReal β) (hc : IsLeftComputableReal c)
    (hS : IsSolovayReducibleWith c α β) :
    IsComputablyApproximableReal α ∧ IsS2aReducibleWith c α β := by
  classical
  -- Step 1: Extract computable approximations `b₀ → β`, `c₀ ↑ c`, and a code for `g`.
  have hc_pos : 0 < c := hS.pos_const
  obtain ⟨b₀, hb₀_comp, hb₀_tend⟩ := isComputablyApproximableReal_iff.mp hβ
  obtain ⟨c₀, hc₀_comp, hc₀_mono, hc₀_tend⟩ := isLeftComputableReal_iff.mp hc
  have hc₀_le : ∀ s : ℕ, (c₀ s : ℝ) ≤ c := fun s ↦
    ge_of_tendsto hc₀_tend (Filter.eventually_ge_atTop s |>.mono fun t ht ↦
      Rat.cast_le.mpr (hc₀_mono ht))
  obtain ⟨g, hg_part, hg_spec⟩ := hS
  let fg : ℕ →. ℕ := fun k ↦ (g (Denumerable.ofNat ℚ k)).map encodeRat
  have hfg : Nat.Partrec fg := Partrec.nat_iff.mp <|
    (hg_part.comp (Computable.ofNat ℚ)).map (Computable.encode.comp Computable.snd).to₂
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp hfg
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hb₀_tend (1 / 2) (by norm_num)
  have hN₀_b : ∀ s ≥ N₀, |β - (b₀ s : ℝ)| < 1 / 2 := fun s hs ↦ by
    simpa only [Real.dist_eq, abs_sub_comm] using hN₀ s hs
  -- Step 2: Search computably for a verified stage `sSeq n` and grid index `dSeq n`.
  have hgridPt_comp : Computable₂ (solovayGridPt b₀) := computable₂_solovayGridPt hb₀_comp
  have hgoodIdx_pred : ComputablePred (solovayGoodIdx b₀ c₀ code) :=
    computablePred_solovayGoodIdx hb₀_comp hc₀_comp code
  have hgoodStage_pred : ComputablePred (solovayGoodStage b₀ c₀ code N₀) :=
    computablePred_solovayGoodStage hb₀_comp hc₀_comp code N₀
  have hex_s : ∀ n : ℕ, ∃ s : ℕ, solovayGoodStage b₀ c₀ code N₀ (n, s) :=
    exists_solovayGoodStage hc_pos hb₀_tend hc₀_tend hg_spec hcode N₀
  let sSeq : ℕ → ℕ := fun n ↦ Nat.find (hex_s n)
  have hsSeq_comp : Computable sSeq :=
    Computable.find (ComputablePred.computable_of_manyOneReducible
      ⟨_, Computable.fst.pair Computable.snd, fun _ ↦ Iff.rfl⟩ hgoodStage_pred) hex_s
  have hex_d : ∀ n : ℕ, ∃ d : ℕ, d < 2 ^ (n + 2) + 4 ∧
      solovayGoodIdx b₀ c₀ code ((n, sSeq n), d) := fun n ↦
    (Nat.find_spec (hex_s n)).2.2
  let dSeq : ℕ → ℕ := fun n ↦ Nat.find (hex_d n)
  have hdSeq_comp : Computable dSeq := by
    have hpred : ComputablePred fun nd : ℕ × ℕ ↦
        nd.2 < 2 ^ (nd.1 + 2) + 4 ∧ solovayGoodIdx b₀ c₀ code ((nd.1, sSeq nd.1), nd.2) :=
      (Primrec.nat_lt.comp Primrec.snd
        (Primrec.nat_add.comp (primrec_two_pow.comp (Primrec.nat_add.comp Primrec.fst
          (Primrec.const 2))) (Primrec.const 4))).computablePred.and
        (ComputablePred.computable_of_manyOneReducible
          ⟨_, (Computable.fst.pair (hsSeq_comp.comp Computable.fst)).pair Computable.snd,
            fun _ ↦ Iff.rfl⟩ hgoodIdx_pred)
    exact Computable.find hpred hex_d
  let b : ℕ → ℚ := fun n ↦ solovayGridPt b₀ (n, sSeq n) (dSeq n)
  have hb_comp : Computable b := hgridPt_comp.comp (Computable.id.pair hsSeq_comp) hdSeq_comp
  let a : ℕ → ℚ := fun n ↦ (evalRatOfCode code (sSeq n) (b n)).getD 0
  have ha_comp : Computable a := Primrec.option_getD.to_comp.comp
    ((computable_evalRatOfCode code).comp hsSeq_comp hb_comp) (Computable.const 0)
  have hs_spec : ∀ n : ℕ, N₀ ≤ sSeq n ∧ n ≤ sSeq n ∧
      solovayGoodIdx b₀ c₀ code ((n, sSeq n), dSeq n) := fun n ↦
    ⟨(Nat.find_spec (hex_s n)).1, (Nat.find_spec (hex_s n)).2.1, (Nat.find_spec (hex_d n)).2⟩
  -- Step 3: Show `b → β` and verify the pointwise `S2a` inequality.
  have hb_tend : Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 β) := by
    have hs_tend : Filter.Tendsto sSeq Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦ hn.trans (hs_spec n).2.1⟩
    have hb₀_sub : Filter.Tendsto (fun n ↦ (b₀ (sSeq n) : ℝ)) Filter.atTop (𝓝 β) :=
      hb₀_tend.comp hs_tend
    have hdiff_tend : Filter.Tendsto (fun n ↦ (b n : ℝ) - (b₀ (sSeq n) : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by
          have hle : |(b n : ℝ) - (b₀ (sSeq n) : ℝ)| ≤ ((2⁻¹ : ℝ)) ^ (n + 1) := by
            have h := Rat.cast_le (K := ℝ).mpr (hs_spec n).2.2.1
            push_cast at h; exact h
          simpa only [Real.norm_eq_abs] using hle)
        (by simpa only [Function.comp_def] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by positivity)
            (by norm_num)).comp (Filter.tendsto_add_atTop_nat 1))
    simpa only [sub_add_cancel, zero_add] using hdiff_tend.add hb₀_sub
  have hineq : ∀ n : ℕ, |α - (a n : ℝ)| ≤ c * (|β - (b n : ℝ)| + (2 : ℝ) ^ (-(n : ℤ))) :=
    fun n ↦ solovay_s2a_bound_of_goodIdx hc_pos hc₀_le hg_spec hcode
      (hN₀_b (sSeq n) (hs_spec n).1) (hs_spec n).2.2
  -- Step 4: Deduce `a → α` from the `S2a` bound and conclude.
  have ha_tend : Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 α) := by
    have hdiff0 : Filter.Tendsto (fun n ↦ α - (a n : ℝ)) Filter.atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa only [Real.norm_eq_abs] using hineq n) ?_
      have hb0 : Filter.Tendsto (fun n ↦ |β - (b n : ℝ)|) Filter.atTop (𝓝 0) := by
        simpa only [sub_self, abs_zero] using ((tendsto_const_nhds (x := β)).sub hb_tend).abs
      simpa only [add_zero, mul_zero] using
        (tendsto_const_nhds (x := c)).mul (hb0.add tendsto_two_zpow_neg)
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := α)).sub hdiff0
  have hS2a : IsS2aReducibleWith c α β := ⟨a, b, ha_comp, hb_comp, ha_tend, hb_tend, hineq⟩
  exact ⟨hS2a.isComputablyApproximableReal_left, hS2a⟩

/-- **Solovay-to-$S_{2a}$ implication for any strictly larger constant**: if $\beta$ is computably
approximable, $c < c'$, and $\alpha \le_{\mathrm{S}}^c \beta$, then $\alpha$ is computably
approximable and $\alpha \le_{S_{2a}}^{c'} \beta$. -/
theorem isS2aReducibleWith_of_isSolovayReducibleWith_lt {c c' α β : ℝ}
    (hβ : IsComputablyApproximableReal β) (hcc' : c < c')
    (hS : IsSolovayReducibleWith c α β) :
    IsComputablyApproximableReal α ∧ IsS2aReducibleWith c' α β := by
  obtain ⟨r, hcr, hrc'⟩ := exists_rat_btwn hcc'
  obtain ⟨hα, hS2a⟩ := isS2aReducibleWith_of_isSolovayReducibleWith hβ
    (isLeftComputableReal_ratCast r) (hS.mono_const hcr.le)
  exact ⟨hα, hS2a.mono_const hrc'.le⟩

/-- **Solovay-to-$S_{2a}$ implication**: every real number $\alpha$ Solovay reducible to a
computably approximable real number $\beta$ is computably approximable and $S_{2a}$-reducible to
$\beta$. -/
theorem isS2aReducible_of_isSolovayReducible {α β : ℝ}
    (hβ : IsComputablyApproximableReal β) (hS : IsSolovayReducible α β) :
    IsComputablyApproximableReal α ∧ IsS2aReducible α β := by
  obtain ⟨c, hc⟩ := hS
  obtain ⟨hα, hS2a⟩ := isS2aReducibleWith_of_isSolovayReducibleWith_lt hβ (lt_add_one c) hc
  exact ⟨hα, ⟨c + 1, hS2a⟩⟩

/-- **Strict separation of $S_{2a}$-reducibility from Solovay reducibility**: there exist
computably approximable real numbers $\alpha, \beta \in \mathbb{R}$ such that
$\alpha \le_{S_{2a}} \beta$ yet $\alpha \not\le_{\mathrm{S}} \beta$. -/
theorem exists_isS2aReducible_and_not_isSolovayReducible :
    ∃ α β : ℝ, IsComputablyApproximableReal α ∧ IsComputablyApproximableReal β ∧
      IsS2aReducible α β ∧ ¬ IsSolovayReducible α β := by
  obtain ⟨β, hβL, hβnotR⟩ := exists_isLeftComputableReal_and_not_isRightComputableReal
  have hβCA : IsComputablyApproximableReal β := hβL.isComputablyApproximableReal
  refine ⟨-β, β, hβCA.neg, hβCA, ?_, ?_⟩
  · obtain ⟨b, hb, hbt⟩ := isComputablyApproximableReal_iff.mp hβCA
    refine ⟨1, fun n ↦ -b n, b, computable_rat_neg.comp hb, hb,
      by simpa only [Rat.cast_neg] using hbt.neg, hbt, fun n ↦ ?_⟩
    dsimp only
    rw [Rat.cast_neg, one_mul, show -β - -((b n : ℝ)) = -(β - (b n : ℝ)) by ring, abs_neg]
    exact le_add_of_nonneg_right (zpow_nonneg (by positivity) _)
  · intro ⟨c, hc⟩
    exact hβnotR (isLeftComputableReal_neg_iff.mp
      (IsLeftComputableReal.of_isSolovayReducibleWith hβL hc))

end SolovayToS2aAndSeparation

end Computability
