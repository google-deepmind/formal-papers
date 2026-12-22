module

public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.ComputableAnalysis.LeftComputableReal
public import PaperLib.Computability.ComputableAnalysis.WordMachine
public import PaperLib.Computability.KolmogorovComplexity.PrefixCode

import TauCeti.Computability.RE

/-!
# Left-C.E. Functions, Tree Supermartingales, and Ville's Prefix-Free Inequalities

This module develops computability-theoretic and discrete probabilistic foundations for algorithmic
randomness over binary strings `List Bool`, building on `Primcodable ℚ`
(`Mathlib.Data.Rat.Denumerable` and
`PaperLib.Computability.ComputableAnalysis.EffectiveEncoding`),
`PaperLib.Computability.ComputableAnalysis.LeftComputableReal`, and
`PaperLib.Computability.KolmogorovComplexity.PrefixCode`:

- **Left-c.e. reals and functions**: `Computability.IsLeftCE` and `Computability.IsLeftCEReal`
  characterize functions and reals with `REPred` strict rational lower cuts, closed under
  computable composition, evaluation, addition, positive rational scaling, computable rational
  thresholds (`Computability.rePred_gt_rat_of_isLeftCE`), and monotone computable rational limits
  (`Computability.isLeftCE_of_tendsto_computable_rat`), with existence and separation witnesses.
- **Tree supermartingales, martingales, and Ville's inequalities**:
  `Computability.IsSupermartingale` and `Computability.IsMartingale` formalize nonnegative binary
  tree processes with closure under constants, addition, nonnegative scaling, and infinite series,
  path and level bounds, and Ville's prefix-free cut inequalities in `ℝ≥0∞` and `ℝ`.

## Main declarations

- `Computability.IsLeftCE`, `Computability.IsLeftCEReal`,
  `Computability.isLeftCE_of_tendsto_computable_rat`, `Computability.rePred_gt_rat_of_isLeftCE`,
  `Computability.exists_isLeftCEReal`, `Computability.exists_not_isLeftCEReal`,
  `Computability.exists_isLeftCE`, `Computability.exists_not_isLeftCE`.
- `Computability.IsSupermartingale`, `Computability.IsMartingale`,
  `Computability.isSupermartingale_tsum`, `Computability.isMartingale_tsum`,
  `Computability.IsSupermartingale.sum_two_inv_pow_mul_le`,
  `Computability.IsSupermartingale.tsum_two_inv_pow_mul_le`,
  `Computability.IsSupermartingale.tsum_ennreal_two_inv_pow_mul_le`,
  `Computability.IsSupermartingale.tsum_ennreal_two_inv_pow_le_of_forall_ge`,
  `Computability.IsSupermartingale.tsum_two_inv_pow_le_of_forall_ge`,
  `Computability.summable_apply_of_isSupermartingale`,
  `Computability.summable_apply_of_isMartingale`.
- `Computability.IsCESupermartingale`, `Computability.IsCEMartingale`, `Computability.SucceedsOn`,
  `Computability.succeedsOn_iff_iSup_ereal_eq_top`, `Computability.succeedsOn_iff_not_bddAbove`,
  `Computability.succeedsOn_iff_forall_gt`, `Computability.succeedsOn_iff_forall_two_pow_gt`,
  `Computability.succeedsOn_iff_forall_two_pow_le`.
-/

public section

namespace Computability

section LeftCE

private lemma rePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun a ↦ p a ∧ q a) :=
  (hp.bind (hq.comp Computable.fst).to₂).of_eq fun a ↦ Part.ext fun u ↦ by cases u; simp

private lemma rePred_exists {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → β → Prop} (hp : REPred fun x : α × β ↦ p x.1 x.2) :
    REPred (fun a ↦ ∃ b, p a b) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.bind_decode₂_iff.mp hp)
  have hdom : ∀ (a : α) (b : β),
      p a b ↔ ∃ k : ℕ, (c.evaln k (Encodable.encode (a, b))).isSome = true := fun a b ↦ by
    have hd : (c.eval (Encodable.encode (a, b))).Dom ↔ p a b := by
      have hq := congr_arg Part.Dom (congr_fun hc (Encodable.encode (a, b)))
      rw [Encodable.decode₂_encode (a, b)] at hq
      simpa [Part.assert] using hq
    rw [← hd, Part.dom_iff_mem]
    simp only [Nat.Partrec.Code.evaln_complete, Option.mem_def, Option.isSome_iff_exists]
    exact ⟨fun ⟨x, k, hk⟩ ↦ ⟨k, x, hk⟩, fun ⟨k, x, hk⟩ ↦ ⟨x, k, hk⟩⟩
  have hdec : Computable (fun x : α × ℕ ↦ (Encodable.decode x.2.unpair.1 : Option β)) :=
    Primrec.decode.to_comp.comp
      (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp Computable.snd))
  have heval : PrimrecPred (fun y : (α × ℕ) × β ↦
      (c.evaln y.1.2.unpair.2 (Encodable.encode (y.1.1, y.2))).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))).pair
        (Primrec.const c)).pair
        (Primrec.encode.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)))))
      (Primrec.const true)
  let Q (a : α) (n : ℕ) : Prop := ∃ b : β, Encodable.decode n.unpair.1 = some b ∧
    (c.evaln n.unpair.2 (Encodable.encode (a, b))).isSome = true
  have hQ : ComputablePred (fun x : α × ℕ ↦ Q x.1 x.2) :=
    ComputablePred.exists_eq_some_and hdec heval.computablePred
  refine (ComputablePred.rePred_exists (p := Q) hQ).of_eq fun a ↦ ⟨?_, ?_⟩
  · rintro ⟨n, b, -, hk⟩; exact ⟨b, (hdom a b).mpr ⟨n.unpair.2, hk⟩⟩
  · rintro ⟨b, hb⟩
    obtain ⟨k, hk⟩ := (hdom a b).mp hb
    exact ⟨Nat.pair (Encodable.encode b) k, b, by simp, by simpa using hk⟩

/-- A real-valued function `f : α → ℝ` on `[Primcodable α]` is left-c.e. if
`{(a, q) : α × ℚ | (q : ℝ) < f a}` is recursively enumerable (`REPred`). -/
@[expose] def IsLeftCE {α : Type*} [Primcodable α] (f : α → ℝ) : Prop :=
  REPred (fun p : α × ℚ ↦ (p.2 : ℝ) < f p.1)

/-- Definitional unfolding of `Computability.IsLeftCE`. -/
lemma isLeftCE_def {α : Type*} [Primcodable α] (f : α → ℝ) :
    IsLeftCE f = REPred (fun p : α × ℚ ↦ (p.2 : ℝ) < f p.1) := rfl

/-- Logical characterization of `Computability.IsLeftCE`. -/
@[simp, grind =] lemma isLeftCE_iff {α : Type*} [Primcodable α] {f : α → ℝ} :
    IsLeftCE f ↔ REPred (fun p : α × ℚ ↦ (p.2 : ℝ) < f p.1) := Iff.rfl

/-- A real number `x : ℝ` is left-c.e. if `{q : ℚ | (q : ℝ) < x}` is recursively enumerable
(`REPred`). -/
@[expose] def IsLeftCEReal (x : ℝ) : Prop := IsLeftComputableReal x

/-- Definitional unfolding of `Computability.IsLeftCEReal`. -/
lemma isLeftCEReal_def (x : ℝ) : IsLeftCEReal x = REPred (fun q : ℚ ↦ (q : ℝ) < x) :=
  propext isLeftComputableReal_iff_rePred_lt

/-- Logical characterization of `Computability.IsLeftCEReal`. -/
@[simp, grind =] lemma isLeftCEReal_iff {x : ℝ} :
    IsLeftCEReal x ↔ REPred (fun q : ℚ ↦ (q : ℝ) < x) :=
  isLeftComputableReal_iff_rePred_lt

/-- Pointwise evaluation of a left-c.e. function yields a left-c.e. real number. -/
lemma IsLeftCE.apply {α : Type*} [Primcodable α] {f : α → ℝ} (hf : IsLeftCE f) (a : α) :
    IsLeftCEReal (f a) :=
  isLeftComputableReal_iff_rePred_lt.mpr
    (Partrec.comp hf ((Computable.const a).pair Computable.id))

/-- A constant function taking a left-c.e. real value on a `Primcodable` domain is left-c.e. -/
lemma IsLeftCEReal.isLeftCE_const {α : Type*} [Primcodable α] {x : ℝ} (hx : IsLeftCEReal x) :
    IsLeftCE (fun _ : α ↦ x) :=
  Partrec.comp (isLeftComputableReal_iff_rePred_lt.mp hx) Computable.snd

/-- On a nonempty `Primcodable` domain `α`, `x` is left-c.e. iff `fun _ : α ↦ x` is left-c.e. -/
theorem isLeftCEReal_iff_isLeftCE_const {α : Type*} [Primcodable α] [Nonempty α] {x : ℝ} :
    IsLeftCEReal x ↔ IsLeftCE (fun _ : α ↦ x) :=
  ⟨IsLeftCEReal.isLeftCE_const, fun h ↦ h.apply (Classical.arbitrary α)⟩

/-- Precomposition of a left-c.e. function with a computable map preserves `IsLeftCE`. -/
theorem IsLeftCE.comp {α β : Type*} [Primcodable α] [Primcodable β]
    {f : β → ℝ} (hf : IsLeftCE f) {g : α → β} (hg : Computable g) :
    IsLeftCE (fun a ↦ f (g a)) :=
  Partrec.comp hf ((hg.comp Computable.fst).pair Computable.snd)

/-- Rational coercion `(Rat.cast : ℚ → ℝ)` is a left-c.e. function. -/
theorem isLeftCE_ratCast : IsLeftCE (Rat.cast : ℚ → ℝ) := by
  obtain ⟨flt, hflt, heq⟩ := ComputablePred.computable_iff.mp computablePred_rat_lt
  have hcp : ComputablePred (fun p : ℚ × ℚ ↦ (p.2 : ℝ) < (p.1 : ℝ)) :=
    ComputablePred.computable_iff.mpr
      ⟨fun p ↦ flt (p.2, p.1), hflt.comp (Computable.snd.pair Computable.fst),
        funext fun p ↦ propext (Rat.cast_lt.trans (Eq.to_iff (congr_fun heq (p.2, p.1))))⟩
  exact hcp.to_re

/-- Every rational number coerced to `ℝ` is a left-c.e. real number. -/
theorem isLeftCEReal_ratCast (q : ℚ) : IsLeftCEReal (q : ℝ) := isLeftComputableReal_ratCast q

/-- Pointwise sum of two left-c.e. functions on the same `Primcodable` domain is left-c.e. -/
theorem IsLeftCE.add {α : Type*} [Primcodable α] {f g : α → ℝ}
    (hf : IsLeftCE f) (hg : IsLeftCE g) : IsLeftCE (fun a ↦ f a + g a) := by
  have h1 : REPred (fun x : (α × ℚ) × ℚ ↦ (x.2 : ℝ) < f x.1.1) :=
    Partrec.comp hf ((Computable.fst.comp Computable.fst).pair Computable.snd)
  have hsub : Computable (fun x : (α × ℚ) × ℚ ↦ x.1.2 - x.2) :=
    computable_rat_sub.comp (Computable.snd.comp Computable.fst) Computable.snd
  have h2 : REPred (fun x : (α × ℚ) × ℚ ↦ ((x.1.2 - x.2 : ℚ) : ℝ) < g x.1.1) :=
    Partrec.comp hg ((Computable.fst.comp Computable.fst).pair hsub)
  let P (p : α × ℚ) (r : ℚ) : Prop := (r : ℝ) < f p.1 ∧ ((p.2 - r : ℚ) : ℝ) < g p.1
  refine (rePred_exists (p := P) (rePred_and h1 h2)).of_eq fun ⟨a, q⟩ ↦ ⟨?_, ?_⟩
  · rintro ⟨r, hr₁, hr₂⟩; rw [Rat.cast_sub] at hr₂; linarith
  · intro hlt
    obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (sub_lt_iff_lt_add.mpr hlt)
    exact ⟨r, hr₂, by rw [Rat.cast_sub]; linarith⟩

/-- Pointwise multiplication of a left-c.e. function by a positive rational preserves `IsLeftCE`. -/
theorem IsLeftCE.rat_mul_of_pos {α : Type*} [Primcodable α] {f : α → ℝ} (hf : IsLeftCE f)
    {c : ℚ} (hc : 0 < c) : IsLeftCE (fun a ↦ (c : ℝ) * f a) := by
  have hdiv : Computable (fun p : α × ℚ ↦ (p.1, p.2 / c)) :=
    Computable.fst.pair (computable_rat_div.comp Computable.snd (Computable.const c))
  refine (Partrec.comp hf hdiv).of_eq fun ⟨_, _⟩ ↦ ?_
  dsimp only; rw [Rat.cast_div, div_lt_iff₀' (Rat.cast_pos.mpr hc)]

/-- **Monotone rational approximation criterion**: if `g : ℕ → α → ℚ` is computable, pointwise
monotone in `s : ℕ`, and converges pointwise to `f : α → ℝ`, then `f` is left-c.e. -/
theorem isLeftCE_of_tendsto_computable_rat {α : Type*} [Primcodable α] {f : α → ℝ}
    (g : ℕ → α → ℚ) (hg : Computable₂ g) (hmono : ∀ a : α, Monotone (fun s ↦ g s a))
    (htend : ∀ a : α, Filter.Tendsto (fun s ↦ (g s a : ℝ)) Filter.atTop (nhds (f a))) :
    IsLeftCE f := by
  let P (p : α × ℚ) (s : ℕ) : Prop := p.2 < g s p.1
  have hpred : ComputablePred (fun x : (α × ℚ) × ℕ ↦ P x.1 x.2) := by
    obtain ⟨flt, hflt, heq⟩ := ComputablePred.computable_iff.mp computablePred_rat_lt
    exact ComputablePred.computable_iff.mpr
      ⟨fun x ↦ flt (x.1.2, g x.2 x.1.1),
        hflt.comp ((Computable.snd.comp Computable.fst).pair
          (hg.comp Computable.snd (Computable.fst.comp Computable.fst))),
        funext fun x ↦ congr_fun heq (x.1.2, g x.2 x.1.1)⟩
  refine (ComputablePred.rePred_exists (p := P) hpred).of_eq fun ⟨a, q⟩ ↦ ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    exact (Rat.cast_lt.mpr hs).trans_le (ge_of_tendsto (htend a)
      (Filter.eventually_atTop.mpr ⟨s, fun _ hst ↦ Rat.cast_le.mpr (hmono a hst)⟩))
  · intro hlt
    obtain ⟨s, hs⟩ := ((htend a).eventually (Ioi_mem_nhds hlt)).exists
    exact ⟨s, Rat.cast_lt.mp hs⟩

/-- If `f : α → ℝ` is left-c.e. and `t : α → ℚ` is computable, `{a | (t a : ℝ) < f a}` is `REPred`.
-/
theorem rePred_gt_rat_of_isLeftCE {α : Type*} [Primcodable α] {f : α → ℝ} (hf : IsLeftCE f)
    {t : α → ℚ} (ht : Computable t) : REPred (fun a : α ↦ (t a : ℝ) < f a) :=
  Partrec.comp hf (Computable.id.pair ht)

/-- Non-vacuity witness: there exists a left-c.e. real number. -/
theorem exists_isLeftCEReal : ∃ x : ℝ, IsLeftCEReal x :=
  ⟨0, by simpa using isLeftCEReal_ratCast 0⟩

/-- Non-tautology witness: there exists a real number that is not left-c.e. -/
theorem exists_not_isLeftCEReal : ∃ x : ℝ, ¬ IsLeftCEReal x :=
  exists_not_isLeftComputableReal

/-- Non-vacuity witness: there exists a left-c.e. function on binary strings `List Bool`. -/
theorem exists_isLeftCE : ∃ f : List Bool → ℝ, IsLeftCE f :=
  ⟨fun σ ↦ ((σ.length : ℚ) : ℝ),
    isLeftCE_ratCast.comp (computable_rat_ofNat.comp Primrec.list_length.to_comp)⟩

/-- Non-tautology witness: there exists a function `List Bool → ℝ` that is not left-c.e. -/
theorem exists_not_isLeftCE : ∃ f : List Bool → ℝ, ¬ IsLeftCE f :=
  let ⟨x, hx⟩ := exists_not_isLeftCEReal
  ⟨fun _ ↦ x, fun hf ↦ hx (hf.apply [])⟩

end LeftCE

section TreeMartingale

open InformationTheory
open scoped ENNReal

/-- A nonnegative function `d : List Bool → ℝ` on the binary tree is a *tree supermartingale* if
for every `σ : List Bool`, `d (σ ++ [false]) + d (σ ++ [true]) ≤ 2 * d σ`. -/
@[expose] def IsSupermartingale (d : List Bool → ℝ) : Prop :=
  (∀ σ : List Bool, 0 ≤ d σ) ∧
    ∀ σ : List Bool, d (σ ++ [false]) + d (σ ++ [true]) ≤ 2 * d σ

/-- Definitional unfolding of `Computability.IsSupermartingale`. -/
lemma isSupermartingale_def (d : List Bool → ℝ) :
    IsSupermartingale d = ((∀ σ : List Bool, 0 ≤ d σ) ∧
      ∀ σ : List Bool, d (σ ++ [false]) + d (σ ++ [true]) ≤ 2 * d σ) := rfl

/-- Logical characterization of `Computability.IsSupermartingale`. -/
@[simp, grind =] lemma isSupermartingale_iff {d : List Bool → ℝ} :
    IsSupermartingale d ↔ (∀ σ : List Bool, 0 ≤ d σ) ∧
      ∀ σ : List Bool, d (σ ++ [false]) + d (σ ++ [true]) ≤ 2 * d σ := Iff.rfl

/-- Every tree supermartingale takes nonnegative values on all binary strings. -/
lemma IsSupermartingale.nonneg {d : List Bool → ℝ} (hd : IsSupermartingale d) (σ : List Bool) :
    0 ≤ d σ := hd.1 σ

/-- One-step averaging inequality for a tree supermartingale. -/
lemma IsSupermartingale.step_le {d : List Bool → ℝ} (hd : IsSupermartingale d)
    (σ : List Bool) : d (σ ++ [false]) + d (σ ++ [true]) ≤ 2 * d σ := hd.2 σ

/-- A nonnegative function `d : List Bool → ℝ` on the binary tree is a *tree martingale* if for
every `σ : List Bool`, `d (σ ++ [false]) + d (σ ++ [true]) = 2 * d σ`. -/
@[expose] def IsMartingale (d : List Bool → ℝ) : Prop :=
  (∀ σ : List Bool, 0 ≤ d σ) ∧
    ∀ σ : List Bool, d (σ ++ [false]) + d (σ ++ [true]) = 2 * d σ

/-- Definitional unfolding of `Computability.IsMartingale`. -/
lemma isMartingale_def (d : List Bool → ℝ) :
    IsMartingale d = ((∀ σ : List Bool, 0 ≤ d σ) ∧
      ∀ σ : List Bool, d (σ ++ [false]) + d (σ ++ [true]) = 2 * d σ) := rfl

/-- Logical characterization of `Computability.IsMartingale`. -/
@[simp, grind =] lemma isMartingale_iff {d : List Bool → ℝ} :
    IsMartingale d ↔ (∀ σ : List Bool, 0 ≤ d σ) ∧
      ∀ σ : List Bool, d (σ ++ [false]) + d (σ ++ [true]) = 2 * d σ := Iff.rfl

/-- Every tree martingale takes nonnegative values on all binary strings. -/
lemma IsMartingale.nonneg {d : List Bool → ℝ} (hd : IsMartingale d) (σ : List Bool) :
    0 ≤ d σ := hd.1 σ

/-- One-step averaging identity for a tree martingale. -/
lemma IsMartingale.step_eq {d : List Bool → ℝ} (hd : IsMartingale d) (σ : List Bool) :
    d (σ ++ [false]) + d (σ ++ [true]) = 2 * d σ := hd.2 σ

/-- Every tree martingale is a tree supermartingale. -/
lemma IsMartingale.isSupermartingale {d : List Bool → ℝ} (hd : IsMartingale d) :
    IsSupermartingale d := ⟨hd.1, fun σ ↦ (hd.2 σ).le⟩

/-- Every nonnegative constant function on `List Bool` is a tree martingale. -/
theorem isMartingale_const {c : ℝ} (hc : 0 ≤ c) : IsMartingale (fun _ ↦ c) :=
  ⟨fun _ ↦ hc, fun _ ↦ (two_mul c).symm⟩

/-- Pointwise sum of two tree supermartingales is a tree supermartingale. -/
theorem IsSupermartingale.add {d₁ d₂ : List Bool → ℝ}
    (hd₁ : IsSupermartingale d₁) (hd₂ : IsSupermartingale d₂) :
    IsSupermartingale (fun σ ↦ d₁ σ + d₂ σ) :=
  ⟨fun σ ↦ add_nonneg (hd₁.nonneg σ) (hd₂.nonneg σ),
    fun σ ↦ by linarith [hd₁.step_le σ, hd₂.step_le σ]⟩

/-- Pointwise sum of two tree martingales is a tree martingale. -/
theorem IsMartingale.add {d₁ d₂ : List Bool → ℝ}
    (hd₁ : IsMartingale d₁) (hd₂ : IsMartingale d₂) :
    IsMartingale (fun σ ↦ d₁ σ + d₂ σ) :=
  ⟨fun σ ↦ add_nonneg (hd₁.nonneg σ) (hd₂.nonneg σ),
    fun σ ↦ by linarith [hd₁.step_eq σ, hd₂.step_eq σ]⟩

/-- Nonnegative real scaling preserves `Computability.IsSupermartingale`. -/
theorem IsSupermartingale.smul_of_nonneg {d : List Bool → ℝ} (hd : IsSupermartingale d)
    {c : ℝ} (hc : 0 ≤ c) : IsSupermartingale (fun σ ↦ c * d σ) :=
  ⟨fun σ ↦ mul_nonneg hc (hd.nonneg σ), fun σ ↦ by
    calc c * d (σ ++ [false]) + c * d (σ ++ [true])
        = c * (d (σ ++ [false]) + d (σ ++ [true])) := (mul_add _ _ _).symm
      _ ≤ c * (2 * d σ) := mul_le_mul_of_nonneg_left (hd.step_le σ) hc
      _ = 2 * (c * d σ) := by ring⟩

/-- Nonnegative real scaling preserves `Computability.IsMartingale`. -/
theorem IsMartingale.smul_of_nonneg {d : List Bool → ℝ} (hd : IsMartingale d)
    {c : ℝ} (hc : 0 ≤ c) : IsMartingale (fun σ ↦ c * d σ) :=
  ⟨fun σ ↦ mul_nonneg hc (hd.nonneg σ), fun σ ↦ by
    calc c * d (σ ++ [false]) + c * d (σ ++ [true])
        = c * (d (σ ++ [false]) + d (σ ++ [true])) := (mul_add _ _ _).symm
      _ = c * (2 * d σ) := by rw [hd.step_eq σ]
      _ = 2 * (c * d σ) := by ring⟩

/-- Appending any single bit `b : Bool` increases a tree supermartingale by at most a factor `2`. -/
lemma IsSupermartingale.append_singleton_le {d : List Bool → ℝ} (hd : IsSupermartingale d)
    (σ : List Bool) (b : Bool) : d (σ ++ [b]) ≤ 2 * d σ := by
  cases b
  · linarith [hd.step_le σ, hd.nonneg (σ ++ [true])]
  · linarith [hd.step_le σ, hd.nonneg (σ ++ [false])]

/-- Path growth bound for a tree supermartingale: `d σ ≤ 2 ^ σ.length * d []`. -/
theorem IsSupermartingale.le_two_pow_mul_nil {d : List Bool → ℝ} (hd : IsSupermartingale d)
    (σ : List Bool) : d σ ≤ (2 : ℝ) ^ σ.length * d [] := by
  induction σ using List.reverseRecOn with
  | nil => simp
  | append_singleton σ b ih =>
    rw [List.length_append, List.length_singleton, pow_succ', mul_assoc]
    exact (hd.append_singleton_le σ b).trans (mul_le_mul_of_nonneg_left ih zero_le_two)

private def appendBitEmb (b : Bool) : List Bool ↪ List Bool where
  toFun σ := σ ++ [b]
  inj' _ _ h := List.append_inj_left' h rfl

@[simp] private lemma appendBitEmb_apply (b : Bool) (σ : List Bool) :
    appendBitEmb b σ = σ ++ [b] := rfl

private lemma stringsOfLength_succ_append (n : ℕ) :
    stringsOfLength (n + 1) =
      (stringsOfLength n).map (appendBitEmb false) ∪
        (stringsOfLength n).map (appendBitEmb true) := by
  ext τ
  simp only [mem_stringsOfLength, Finset.mem_union, Finset.mem_map, appendBitEmb_apply]
  refine ⟨fun hlen ↦ ?_, ?_⟩
  · induction τ using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton σ b _ =>
      rw [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
      cases b
      · exact Or.inl ⟨σ, hlen, rfl⟩
      · exact Or.inr ⟨σ, hlen, rfl⟩
  · rintro (⟨σ, rfl, rfl⟩ | ⟨σ, rfl, rfl⟩) <;> simp

private lemma disjoint_stringsOfLength_map_append (n : ℕ) :
    Disjoint ((stringsOfLength n).map (appendBitEmb false))
      ((stringsOfLength n).map (appendBitEmb true)) := by
  rw [Finset.disjoint_left]
  intro τ h₁ h₂
  rcases Finset.mem_map.mp h₁ with ⟨σ₁, -, rfl⟩
  rcases Finset.mem_map.mp h₂ with ⟨σ₂, -, h⟩
  simp at h

/-- Exact level-sum identity for a tree martingale:
`∑ σ ∈ stringsOfLength n, d σ = 2 ^ n * d []`. -/
theorem IsMartingale.sum_stringsOfLength_eq {d : List Bool → ℝ}
    (hd : IsMartingale d) (n : ℕ) :
    ∑ σ ∈ stringsOfLength n, d σ = (2 : ℝ) ^ n * d [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stringsOfLength_succ_append, Finset.sum_union (disjoint_stringsOfLength_map_append n),
      Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib]
    simp only [appendBitEmb_apply, hd.step_eq, ← Finset.mul_sum, ih, pow_succ', mul_assoc]

/-- Level-sum upper bound for a tree supermartingale:
`∑ σ ∈ stringsOfLength n, d σ ≤ 2 ^ n * d []`. -/
theorem IsSupermartingale.sum_stringsOfLength_le {d : List Bool → ℝ}
    (hd : IsSupermartingale d) (n : ℕ) :
    ∑ σ ∈ stringsOfLength n, d σ ≤ (2 : ℝ) ^ n * d [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stringsOfLength_succ_append, Finset.sum_union (disjoint_stringsOfLength_map_append n),
      Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib]
    simp only [appendBitEmb_apply]
    calc ∑ σ ∈ stringsOfLength n, (d (σ ++ [false]) + d (σ ++ [true]))
        ≤ ∑ σ ∈ stringsOfLength n, 2 * d σ := Finset.sum_le_sum fun σ _ ↦ hd.step_le σ
      _ = 2 * ∑ σ ∈ stringsOfLength n, d σ := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ((2 : ℝ) ^ n * d []) := mul_le_mul_of_nonneg_left ih zero_le_two
      _ = (2 : ℝ) ^ (n + 1) * d [] := by rw [pow_succ', mul_assoc]

/-- If `(d i [])_i` is summable in `ℝ` for a family of tree supermartingales `d i`, then
`(d i σ)_i` is summable in `ℝ` at every binary word `σ : List Bool`. -/
theorem summable_apply_of_isSupermartingale {ι : Type*} {d : ι → List Bool → ℝ}
    (hd : ∀ i, IsSupermartingale (d i)) (hsum : Summable (fun i ↦ d i [])) (σ : List Bool) :
    Summable (fun i ↦ d i σ) :=
  Summable.of_nonneg_of_le (fun i ↦ (hd i).nonneg σ) (fun i ↦ (hd i).le_two_pow_mul_nil σ)
    (hsum.mul_left ((2 : ℝ) ^ σ.length))

/-- If `(d i [])_i` is summable in `ℝ` for a family of tree martingales `d i`, then `(d i σ)_i` is
summable in `ℝ` at every binary word `σ : List Bool`. -/
theorem summable_apply_of_isMartingale {ι : Type*} {d : ι → List Bool → ℝ}
    (hd : ∀ i, IsMartingale (d i)) (hsum : Summable (fun i ↦ d i [])) (σ : List Bool) :
    Summable (fun i ↦ d i σ) :=
  summable_apply_of_isSupermartingale (fun i ↦ (hd i).isSupermartingale) hsum σ

/-- Pointwise infinite series closure for tree supermartingales under root summability. -/
theorem isSupermartingale_tsum {ι : Type*} {d : ι → List Bool → ℝ}
    (hd : ∀ i, IsSupermartingale (d i)) (hsum : Summable (fun i ↦ d i [])) :
    IsSupermartingale (fun σ ↦ ∑' i, d i σ) := by
  have hs : ∀ σ, Summable (fun i ↦ d i σ) := summable_apply_of_isSupermartingale hd hsum
  refine ⟨fun σ ↦ tsum_nonneg fun i ↦ (hd i).nonneg σ, fun σ ↦ ?_⟩
  calc (∑' i, d i (σ ++ [false])) + (∑' i, d i (σ ++ [true]))
      = ∑' i, (d i (σ ++ [false]) + d i (σ ++ [true])) :=
        ((hs (σ ++ [false])).tsum_add (hs (σ ++ [true]))).symm
    _ ≤ ∑' i, 2 * d i σ :=
        ((hs (σ ++ [false])).add (hs (σ ++ [true]))).tsum_le_tsum
          (fun i ↦ (hd i).step_le σ) ((hs σ).mul_left 2)
    _ = 2 * ∑' i, d i σ := tsum_mul_left

/-- Pointwise infinite series closure for tree martingales under root summability. -/
theorem isMartingale_tsum {ι : Type*} {d : ι → List Bool → ℝ}
    (hd : ∀ i, IsMartingale (d i)) (hsum : Summable (fun i ↦ d i [])) :
    IsMartingale (fun σ ↦ ∑' i, d i σ) := by
  have hs : ∀ σ, Summable (fun i ↦ d i σ) :=
    summable_apply_of_isSupermartingale (fun i ↦ (hd i).isSupermartingale) hsum
  refine ⟨fun σ ↦ tsum_nonneg fun i ↦ (hd i).nonneg σ, fun σ ↦ ?_⟩
  calc (∑' i, d i (σ ++ [false])) + (∑' i, d i (σ ++ [true]))
      = ∑' i, (d i (σ ++ [false]) + d i (σ ++ [true])) :=
        ((hs (σ ++ [false])).tsum_add (hs (σ ++ [true]))).symm
    _ = ∑' i, 2 * d i σ := by simp_rw [(hd _).step_eq σ]
    _ = 2 * ∑' i, d i σ := tsum_mul_left

private lemma sum_two_inv_pow_mul_le_of_prefix {d : List Bool → ℝ} (hd : IsSupermartingale d) :
    ∀ (k : ℕ) (ρ : List Bool) {F : Finset (List Bool)},
      IsPrefixFree (F : Set (List Bool)) → (∀ σ ∈ F, ρ <+: σ) →
      (∀ σ ∈ F, σ.length ≤ ρ.length + k) →
      ∑ σ ∈ F, (2 : ℝ)⁻¹ ^ σ.length * d σ ≤ (2 : ℝ)⁻¹ ^ ρ.length * d ρ
  | 0, ρ, F, _, hpref, hlen => by
    have heq : ∀ σ ∈ F, σ = ρ := fun σ hσ ↦ by
      obtain ⟨t, rfl⟩ := hpref σ hσ
      have ht : t = [] := List.eq_nil_of_length_eq_zero <| by
        have hl := hlen (ρ ++ t) hσ; rw [List.length_append] at hl; omega
      simp [ht]
    by_cases hρ : ρ ∈ F
    · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hρ, heq⟩, Finset.sum_singleton]
    · have hemp : F = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦ hρ (heq σ hσ ▸ hσ)
      rw [hemp, Finset.sum_empty]
      exact mul_nonneg (by positivity) (hd.nonneg ρ)
  | k + 1, ρ, F, hF, hpref, hlen => by
    by_cases hρ : ρ ∈ F
    · have huniq : ∀ σ ∈ F, σ = ρ := fun σ hσ ↦ (hF ρ hρ σ hσ (hpref σ hσ)).symm
      rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hρ, huniq⟩, Finset.sum_singleton]
    · let Fb (b : Bool) := F.filter (fun σ ↦ ρ ++ [b] <+: σ)
      have hdisj : Disjoint (Fb false) (Fb true) := by
        rw [Finset.disjoint_left]; intro σ h₀ h₁
        rcases (Finset.mem_filter.mp h₀).2, (Finset.mem_filter.mp h₁).2 with
          ⟨⟨t₀, ht₀⟩, ⟨t₁, ht₁⟩⟩
        rw [List.append_assoc] at ht₀ ht₁
        have heq := List.append_cancel_left (ht₀.trans ht₁.symm); simp at heq
      have hunion : F = Fb false ∪ Fb true := by
        ext σ; simp only [Fb, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun hσ ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        obtain ⟨t, rfl⟩ := hpref σ hσ
        rcases t with _ | ⟨b, u⟩
        · simp only [List.append_nil] at hσ; exact False.elim (hρ hσ)
        · cases b
          · exact Or.inl ⟨hσ, u, by simp [List.append_assoc]⟩
          · exact Or.inr ⟨hσ, u, by simp [List.append_assoc]⟩
      have ihb (b : Bool) : ∑ σ ∈ Fb b, (2 : ℝ)⁻¹ ^ σ.length * d σ ≤
          (2 : ℝ)⁻¹ ^ (ρ ++ [b]).length * d (ρ ++ [b]) :=
        sum_two_inv_pow_mul_le_of_prefix hd k (ρ ++ [b])
          (hF.anti fun _ h ↦ (Finset.mem_filter.mp h).1)
          (fun _ hσ ↦ (Finset.mem_filter.mp hσ).2) fun σ hσ ↦ by
            have hl := hlen σ (Finset.mem_filter.mp hσ).1
            rw [List.length_append, List.length_singleton]; omega
      rw [hunion, Finset.sum_union hdisj]
      calc (∑ σ ∈ Fb false, (2 : ℝ)⁻¹ ^ σ.length * d σ) +
            ∑ σ ∈ Fb true, (2 : ℝ)⁻¹ ^ σ.length * d σ
          ≤ (2 : ℝ)⁻¹ ^ (ρ ++ [false]).length * d (ρ ++ [false]) +
              (2 : ℝ)⁻¹ ^ (ρ ++ [true]).length * d (ρ ++ [true]) :=
            add_le_add (ihb false) (ihb true)
        _ = (2 : ℝ)⁻¹ ^ ρ.length * (2 : ℝ)⁻¹ *
              (d (ρ ++ [false]) + d (ρ ++ [true])) := by
            simp only [List.length_append, List.length_singleton, pow_succ]; ring
        _ ≤ (2 : ℝ)⁻¹ ^ ρ.length * (2 : ℝ)⁻¹ * (2 * d ρ) :=
            mul_le_mul_of_nonneg_left (hd.step_le ρ) (by positivity)
        _ = (2 : ℝ)⁻¹ ^ ρ.length * d ρ := by
            rw [mul_assoc, inv_mul_cancel_left₀ two_ne_zero]

/-- **Ville's finite prefix-free cut inequality**: for any tree supermartingale `d` and any finite
prefix-free set `F` of binary strings, `∑ σ ∈ F, 2⁻¹ ^ σ.length * d σ ≤ d []`. -/
theorem IsSupermartingale.sum_two_inv_pow_mul_le {d : List Bool → ℝ} (hd : IsSupermartingale d)
    {F : Finset (List Bool)} (hF : IsPrefixFree (F : Set (List Bool))) :
    ∑ σ ∈ F, (2 : ℝ)⁻¹ ^ σ.length * d σ ≤ d [] := by
  simpa using sum_two_inv_pow_mul_le_of_prefix hd (F.sup List.length) [] hF
    (fun _ _ ↦ List.nil_prefix)
    (fun σ hσ ↦ by simpa using Finset.le_sup (f := List.length) hσ)

private lemma coe_map_subtype_subset {S : Set (List Bool)} (F : Finset S) :
    ((F.map (Function.Embedding.subtype _) : Finset (List Bool)) : Set (List Bool)) ⊆ S := by
  intro _ hx; rcases Finset.mem_map.mp hx with ⟨y, -, rfl⟩; exact y.property

/-- For any tree supermartingale `d` and prefix-free set `S`, the weighted Kraft family
`σ ↦ (2 : ℝ)⁻¹ ^ σ.1.length * d σ.1` is summable on `S`. -/
theorem IsSupermartingale.summable_two_inv_pow_mul {d : List Bool → ℝ}
    (hd : IsSupermartingale d) {S : Set (List Bool)} (hS : IsPrefixFree S) :
    Summable (fun σ : S ↦ (2 : ℝ)⁻¹ ^ σ.val.length * d σ.val) :=
  summable_of_sum_le (c := d [])
    (fun σ ↦ mul_nonneg (by positivity) (hd.nonneg σ.val)) fun F ↦ by
      simpa using hd.sum_two_inv_pow_mul_le (hS.anti (coe_map_subtype_subset F))

/-- **Ville's prefix-free cut inequality in `ℝ`**: for any tree supermartingale `d` and
prefix-free set `S` (summable by `IsSupermartingale.summable_two_inv_pow_mul`),
`∑' σ : S, (2 : ℝ)⁻¹ ^ σ.1.length * d σ.1 ≤ d []`. -/
theorem IsSupermartingale.tsum_two_inv_pow_mul_le {d : List Bool → ℝ} (hd : IsSupermartingale d)
    {S : Set (List Bool)} (hS : IsPrefixFree S) :
    (∑' σ : S, (2 : ℝ)⁻¹ ^ σ.val.length * d σ.val) ≤ d [] :=
  Real.tsum_le_of_sum_le (fun σ ↦ mul_nonneg (by positivity) (hd.nonneg σ.val)) fun F ↦ by
    simpa using hd.sum_two_inv_pow_mul_le (hS.anti (coe_map_subtype_subset F))

/-- **Ville's prefix-free cut inequality in `ℝ≥0∞`**: for any tree supermartingale `d` and
prefix-free set `S`, the `ℝ≥0∞` weighted Kraft series over `S` is at most `ENNReal.ofReal (d [])`.
-/
theorem IsSupermartingale.tsum_ennreal_two_inv_pow_mul_le {d : List Bool → ℝ}
    (hd : IsSupermartingale d) {S : Set (List Bool)} (hS : IsPrefixFree S) :
    (∑' σ : S, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length * ENNReal.ofReal (d σ.val)) ≤
      ENNReal.ofReal (d []) := by
  rw [tsum_eq_iSup_sum]; refine iSup_le fun F ↦ ?_
  have hEq : (∑ σ ∈ F, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length * ENNReal.ofReal (d σ.val)) =
      ENNReal.ofReal (∑ τ ∈ F.map (Function.Embedding.subtype _), (2 : ℝ)⁻¹ ^ τ.length * d τ) := by
    rw [Finset.sum_map, ENNReal.ofReal_sum_of_nonneg fun σ _ ↦
      mul_nonneg (by positivity) (hd.nonneg σ.val)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Function.Embedding.subtype_apply, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  rw [hEq]
  exact ENNReal.ofReal_le_ofReal (hd.sum_two_inv_pow_mul_le (hS.anti (coe_map_subtype_subset F)))

/-- **Ville's threshold Kraft inequality in `ℝ≥0∞`**: if `d` is a tree supermartingale, `S` is
prefix-free, `0 < a`, and `∀ σ ∈ S, a ≤ d σ`, then
`∑' σ : S, (2 : ℝ≥0∞)⁻¹ ^ σ.1.length ≤ ENNReal.ofReal (d [] / a)`. -/
theorem IsSupermartingale.tsum_ennreal_two_inv_pow_le_of_forall_ge {d : List Bool → ℝ}
    (hd : IsSupermartingale d) {S : Set (List Bool)} (hS : IsPrefixFree S) {a : ℝ} (ha : 0 < a)
    (hge : ∀ σ ∈ S, a ≤ d σ) :
    (∑' σ : S, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length) ≤ ENNReal.ofReal (d [] / a) := by
  have hd' : IsSupermartingale (fun σ ↦ a⁻¹ * d σ) :=
    hd.smul_of_nonneg (inv_nonneg.mpr ha.le)
  calc (∑' σ : S, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length)
      ≤ ∑' σ : S, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length * ENNReal.ofReal (a⁻¹ * d σ.val) := by
        refine tsum_le_tsum fun σ ↦ ?_
        have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (a⁻¹ * d σ.val) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ((inv_mul_cancel₀ ha.ne').symm.trans_le
            (mul_le_mul_of_nonneg_left (hge σ.val σ.property) (inv_nonneg.mpr ha.le)))
        simpa using mul_le_mul_right h1 ((2 : ℝ≥0∞)⁻¹ ^ σ.val.length)
    _ ≤ ENNReal.ofReal (a⁻¹ * d []) := hd'.tsum_ennreal_two_inv_pow_mul_le hS
    _ = ENNReal.ofReal (d [] / a) := by rw [inv_mul_eq_div]

/-- **Ville's threshold Kraft inequality in `ℝ`**: if `d` is a tree supermartingale, `S` is
prefix-free (summable by `IsPrefixFree.summable_two_inv_pow_length`), `0 < a`, and
`∀ σ ∈ S, a ≤ d σ`, then `∑' σ : S, (2 : ℝ)⁻¹ ^ σ.1.length ≤ d [] / a`. -/
theorem IsSupermartingale.tsum_two_inv_pow_le_of_forall_ge {d : List Bool → ℝ}
    (hd : IsSupermartingale d) {S : Set (List Bool)} (hS : IsPrefixFree S) {a : ℝ} (ha : 0 < a)
    (hge : ∀ σ ∈ S, a ≤ d σ) :
    (∑' σ : S, (2 : ℝ)⁻¹ ^ σ.val.length) ≤ d [] / a := by
  have hd' : IsSupermartingale (fun σ ↦ a⁻¹ * d σ) :=
    hd.smul_of_nonneg (inv_nonneg.mpr ha.le)
  calc (∑' σ : S, (2 : ℝ)⁻¹ ^ σ.val.length)
      ≤ ∑' σ : S, (2 : ℝ)⁻¹ ^ σ.val.length * (a⁻¹ * d σ.val) := by
        refine hS.summable_two_inv_pow_length.tsum_le_tsum (fun σ ↦ ?_)
          (hd'.summable_two_inv_pow_mul hS)
        have h1 : (1 : ℝ) ≤ a⁻¹ * d σ.val :=
          (inv_mul_cancel₀ ha.ne').symm.trans_le
            (mul_le_mul_of_nonneg_left (hge σ.val σ.property) (inv_nonneg.mpr ha.le))
        have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ σ.val.length := by positivity
        simpa using mul_le_mul_of_nonneg_left h1 hpow
    _ ≤ a⁻¹ * d [] := hd'.tsum_two_inv_pow_mul_le hS
    _ = d [] / a := inv_mul_eq_div a (d [])

/-- Non-vacuity witness: there exists a tree martingale on `List Bool`. -/
theorem exists_isMartingale : ∃ d : List Bool → ℝ, IsMartingale d :=
  ⟨fun _ ↦ 1, isMartingale_const zero_le_one⟩

/-- Separation witness: there exists a tree supermartingale that is not a tree martingale. -/
theorem exists_isSupermartingale_not_isMartingale :
    ∃ d : List Bool → ℝ, IsSupermartingale d ∧ ¬ IsMartingale d := by
  refine ⟨fun σ ↦ if σ = [] then 1 else 0, ⟨fun σ ↦ ?_, fun σ ↦ ?_⟩, fun hm ↦ ?_⟩
  · dsimp only; split_ifs <;> positivity
  · dsimp only
    have hf : σ ++ [false] ≠ [] := List.append_ne_nil_of_right_ne_nil σ (by decide)
    have ht : σ ++ [true] ≠ [] := List.append_ne_nil_of_right_ne_nil σ (by decide)
    simp only [hf, ht, ↓reduceIte]; split_ifs <;> norm_num
  · have hstep := hm.step_eq []; norm_num at hstep

/-- Non-tautology witness: there exists a function `List Bool → ℝ` that is not a tree
supermartingale. -/
theorem exists_not_isSupermartingale : ∃ d : List Bool → ℝ, ¬ IsSupermartingale d :=
  ⟨fun _ ↦ -1, fun hd ↦ by linarith [hd.nonneg []]⟩

end TreeMartingale

section LeftCEMartingaleAndSuccess

/-- Left-c.e. tree supermartingale (`IsSupermartingale d ∧ IsLeftCE d`) on `List Bool`. -/
@[expose] def IsCESupermartingale (d : List Bool → ℝ) : Prop := IsSupermartingale d ∧ IsLeftCE d

/-- Definitional unfolding of `Computability.IsCESupermartingale`. -/
lemma isCESupermartingale_def (d : List Bool → ℝ) :
    IsCESupermartingale d = (IsSupermartingale d ∧ IsLeftCE d) := rfl

/-- Logical characterization of `Computability.IsCESupermartingale`. -/
@[simp, grind =] lemma isCESupermartingale_iff {d : List Bool → ℝ} :
    IsCESupermartingale d ↔ IsSupermartingale d ∧ IsLeftCE d := Iff.rfl

/-- Underlying tree supermartingale property of a left-c.e. supermartingale. -/
lemma IsCESupermartingale.isSupermartingale {d : List Bool → ℝ} (hd : IsCESupermartingale d) :
    IsSupermartingale d := hd.1

/-- Underlying left-c.e. regularity of a left-c.e. supermartingale. -/
lemma IsCESupermartingale.isLeftCE {d : List Bool → ℝ} (hd : IsCESupermartingale d) :
    IsLeftCE d := hd.2

/-- Pointwise sum of two left-c.e. supermartingales is a left-c.e. supermartingale. -/
theorem IsCESupermartingale.add {d₁ d₂ : List Bool → ℝ} (hd₁ : IsCESupermartingale d₁)
    (hd₂ : IsCESupermartingale d₂) : IsCESupermartingale (fun σ ↦ d₁ σ + d₂ σ) :=
  ⟨hd₁.isSupermartingale.add hd₂.isSupermartingale, hd₁.isLeftCE.add hd₂.isLeftCE⟩

/-- Scaling a left-c.e. supermartingale by a positive rational preserves `IsCESupermartingale`. -/
theorem IsCESupermartingale.rat_mul_of_pos {d : List Bool → ℝ} (hd : IsCESupermartingale d)
    {c : ℚ} (hc : 0 < c) : IsCESupermartingale (fun σ ↦ (c : ℝ) * d σ) :=
  ⟨hd.isSupermartingale.smul_of_nonneg (Rat.cast_nonneg.mpr hc.le), hd.isLeftCE.rat_mul_of_pos hc⟩

/-- Left-c.e. tree martingale (`IsMartingale d ∧ IsLeftCE d`) on `List Bool`. -/
@[expose] def IsCEMartingale (d : List Bool → ℝ) : Prop := IsMartingale d ∧ IsLeftCE d

/-- Definitional unfolding of `Computability.IsCEMartingale`. -/
lemma isCEMartingale_def (d : List Bool → ℝ) :
    IsCEMartingale d = (IsMartingale d ∧ IsLeftCE d) := rfl

/-- Logical characterization of `Computability.IsCEMartingale`. -/
@[simp, grind =] lemma isCEMartingale_iff {d : List Bool → ℝ} :
    IsCEMartingale d ↔ IsMartingale d ∧ IsLeftCE d := Iff.rfl

/-- Underlying tree martingale property of a left-c.e. martingale. -/
lemma IsCEMartingale.isMartingale {d : List Bool → ℝ} (hd : IsCEMartingale d) :
    IsMartingale d := hd.1

/-- Underlying left-c.e. regularity of a left-c.e. martingale. -/
lemma IsCEMartingale.isLeftCE {d : List Bool → ℝ} (hd : IsCEMartingale d) : IsLeftCE d := hd.2

/-- Every left-c.e. martingale is a left-c.e. supermartingale. -/
lemma IsCEMartingale.isCESupermartingale {d : List Bool → ℝ} (hd : IsCEMartingale d) :
    IsCESupermartingale d := ⟨hd.isMartingale.isSupermartingale, hd.isLeftCE⟩

/-- Pointwise sum of two left-c.e. martingales is a left-c.e. martingale. -/
theorem IsCEMartingale.add {d₁ d₂ : List Bool → ℝ} (hd₁ : IsCEMartingale d₁)
    (hd₂ : IsCEMartingale d₂) : IsCEMartingale (fun σ ↦ d₁ σ + d₂ σ) :=
  ⟨hd₁.isMartingale.add hd₂.isMartingale, hd₁.isLeftCE.add hd₂.isLeftCE⟩

/-- Scaling a left-c.e. martingale by a positive rational preserves `IsCEMartingale`. -/
theorem IsCEMartingale.rat_mul_of_pos {d : List Bool → ℝ} (hd : IsCEMartingale d)
    {c : ℚ} (hc : 0 < c) : IsCEMartingale (fun σ ↦ (c : ℝ) * d σ) :=
  ⟨hd.isMartingale.smul_of_nonneg (Rat.cast_nonneg.mpr hc.le), hd.isLeftCE.rat_mul_of_pos hc⟩

/-- Every nonnegative rational constant function on `List Bool` is a left-c.e. martingale. -/
theorem isCEMartingale_ratCast_of_nonneg {q : ℚ} (hq : 0 ≤ q) :
    IsCEMartingale (fun _ ↦ (q : ℝ)) :=
  ⟨isMartingale_const (Rat.cast_nonneg.mpr hq), (isLeftCEReal_ratCast q).isLeftCE_const⟩

/-- Unbounded capital growth `∀ B : ℝ, ∃ n : ℕ, B ≤ d (prefixWord X n)` along `X : ℕ → Bool`. -/
@[expose] def SucceedsOn (d : List Bool → ℝ) (X : ℕ → Bool) : Prop :=
  ∀ B : ℝ, ∃ n : ℕ, B ≤ d (prefixWord X n)

/-- Definitional unfolding of `Computability.SucceedsOn`. -/
lemma succeedsOn_def (d : List Bool → ℝ) (X : ℕ → Bool) :
    SucceedsOn d X = (∀ B : ℝ, ∃ n : ℕ, B ≤ d (prefixWord X n)) := rfl

/-- Logical characterization of `Computability.SucceedsOn`. -/
@[simp, grind =] lemma succeedsOn_iff {d : List Bool → ℝ} {X : ℕ → Bool} :
    SucceedsOn d X ↔ ∀ B : ℝ, ∃ n : ℕ, B ≤ d (prefixWord X n) := Iff.rfl

/-- `SucceedsOn d X` holds iff `{d (prefixWord X n) | n : ℕ}` is not bounded above in `ℝ`. -/
theorem succeedsOn_iff_not_bddAbove {d : List Bool → ℝ} {X : ℕ → Bool} :
    SucceedsOn d X ↔ ¬ BddAbove (Set.range (fun n : ℕ ↦ d (prefixWord X n))) := by
  rw [succeedsOn_iff, not_bddAbove_iff]; refine ⟨fun h B ↦ ?_, fun h B ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h (B + 1); exact ⟨d (prefixWord X n), ⟨n, rfl⟩, by linarith⟩
  · obtain ⟨_, ⟨n, rfl⟩, hn⟩ := h B; exact ⟨n, hn.le⟩

/-- `SucceedsOn d X` holds iff `d` strictly exceeds every real threshold along `X`. -/
theorem succeedsOn_iff_forall_gt {d : List Bool → ℝ} {X : ℕ → Bool} :
    SucceedsOn d X ↔ ∀ B : ℝ, ∃ n : ℕ, B < d (prefixWord X n) := by
  rw [succeedsOn_iff]; refine ⟨fun h B ↦ ?_, fun h B ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h (B + 1); exact ⟨n, by linarith⟩
  · obtain ⟨n, hn⟩ := h B; exact ⟨n, hn.le⟩

/-- `SucceedsOn d X` holds iff the extended-real supremum `⨆ n : ℕ, (d (prefixWord X n) : EReal)`
equals `⊤`. -/
theorem succeedsOn_iff_iSup_ereal_eq_top {d : List Bool → ℝ} {X : ℕ → Bool} :
    SucceedsOn d X ↔ (⨆ n : ℕ, (d (prefixWord X n) : EReal)) = ⊤ := by
  rw [succeedsOn_iff_forall_gt, iSup_eq_top]
  refine ⟨fun h b hb ↦ ?_, fun h B ↦ ?_⟩
  · induction b with
    | bot => exact ⟨0, EReal.bot_lt_coe _⟩
    | coe r =>
      obtain ⟨n, hn⟩ := h r
      exact ⟨n, EReal.coe_lt_coe_iff.mpr hn⟩
    | top => exact (lt_irrefl ⊤ hb).elim
  · obtain ⟨n, hn⟩ := h (B : EReal) (EReal.coe_lt_top B)
    exact ⟨n, EReal.coe_lt_coe_iff.mp hn⟩

/-- `SucceedsOn d X` holds iff `d` strictly exceeds every natural threshold along `X`. -/
theorem succeedsOn_iff_forall_nat_gt {d : List Bool → ℝ} {X : ℕ → Bool} :
    SucceedsOn d X ↔ ∀ k : ℕ, ∃ n : ℕ, (k : ℝ) < d (prefixWord X n) := by
  rw [succeedsOn_iff]; refine ⟨fun h k ↦ ?_, fun h B ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h ((k : ℝ) + 1); exact ⟨n, by linarith⟩
  · obtain ⟨n, hn⟩ := h ⌈B⌉₊; exact ⟨n, (Nat.le_ceil B).trans hn.le⟩

/-- `SucceedsOn d X` holds iff `d` strictly exceeds every dyadic power `2 ^ m` along `X`. -/
theorem succeedsOn_iff_forall_two_pow_gt {d : List Bool → ℝ} {X : ℕ → Bool} :
    SucceedsOn d X ↔ ∀ m : ℕ, ∃ n : ℕ, (2 : ℝ) ^ m < d (prefixWord X n) := by
  rw [succeedsOn_iff_forall_nat_gt]; refine ⟨fun h m ↦ ?_, fun h k ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h (2 ^ m); exact ⟨n, by simpa using hn⟩
  · obtain ⟨n, hn⟩ := h k
    exact ⟨n, (by exact_mod_cast k.lt_two_pow_self.le : (k : ℝ) ≤ (2 : ℝ) ^ k).trans_lt hn⟩

/-- `SucceedsOn d X` holds iff `d` attains at least every dyadic power `2 ^ m` along `X`. -/
theorem succeedsOn_iff_forall_two_pow_le {d : List Bool → ℝ} {X : ℕ → Bool} :
    SucceedsOn d X ↔ ∀ m : ℕ, ∃ n : ℕ, (2 : ℝ) ^ m ≤ d (prefixWord X n) := by
  rw [succeedsOn_iff_forall_two_pow_gt]; refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h m; exact ⟨n, hn.le⟩
  · obtain ⟨n, hn⟩ := h (m + 1)
    refine ⟨n, lt_of_lt_of_le ?_ hn⟩
    exact pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self m)

/-- Positive constant-multiple domination preserves `Computability.SucceedsOn`. -/
theorem SucceedsOn.mono_const_mul {d₁ d₂ : List Bool → ℝ} {X : ℕ → Bool} (h : SucceedsOn d₁ X)
    {c : ℝ} (hc : 0 < c) (hle : ∀ σ : List Bool, c * d₁ σ ≤ d₂ σ) : SucceedsOn d₂ X := by
  rw [succeedsOn_iff] at h ⊢; intro B; obtain ⟨n, hn⟩ := h (B / c)
  exact ⟨n, ((mul_div_cancel₀ B hc.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left hn hc.le)).trans (hle (prefixWord X n))⟩

/-- Pointwise monotonicity of `Computability.SucceedsOn`. -/
theorem SucceedsOn.mono {d₁ d₂ : List Bool → ℝ} {X : ℕ → Bool}
    (h : SucceedsOn d₁ X) (hle : ∀ σ : List Bool, d₁ σ ≤ d₂ σ) : SucceedsOn d₂ X :=
  h.mono_const_mul one_pos fun σ ↦ by simpa using hle σ

/-- Non-vacuity witness: there exists a left-c.e. martingale on `List Bool`. -/
theorem exists_isCEMartingale : ∃ d : List Bool → ℝ, IsCEMartingale d :=
  ⟨fun _ ↦ 1, by simpa using isCEMartingale_ratCast_of_nonneg (q := 1) zero_le_one⟩

/-- Separation witness: there exists a left-c.e. supermartingale that is not a left-c.e.
martingale. -/
theorem exists_isCESupermartingale_not_isCEMartingale :
    ∃ d : List Bool → ℝ, IsCESupermartingale d ∧ ¬ IsCEMartingale d := by
  let g : List Bool → ℚ := fun σ ↦ if σ = [] then 1 else 0
  have hg : Computable g :=
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const ([] : List Bool)))
      (Primrec.const (1 : ℚ)) (Primrec.const (0 : ℚ))).to_comp
  refine ⟨fun σ ↦ (g σ : ℝ), ⟨⟨fun σ ↦ ?_, fun σ ↦ ?_⟩, isLeftCE_ratCast.comp hg⟩, fun hm ↦ ?_⟩
  · dsimp only [g]; split_ifs <;> positivity
  · dsimp only [g]
    have hf : σ ++ [false] ≠ [] := List.append_ne_nil_of_right_ne_nil σ (by decide)
    have ht : σ ++ [true] ≠ [] := List.append_ne_nil_of_right_ne_nil σ (by decide)
    simp only [hf, ht, ↓reduceIte]; split_ifs <;> norm_num
  · have hstep := hm.isMartingale.step_eq []
    dsimp only [g] at hstep; norm_num at hstep

/-- Non-tautology witness: there exists a function `List Bool → ℝ` that is not a left-c.e.
supermartingale. -/
theorem exists_not_isCESupermartingale : ∃ d : List Bool → ℝ, ¬ IsCESupermartingale d :=
  ⟨fun _ ↦ -1, fun hd ↦ by linarith [hd.isSupermartingale.nonneg []]⟩

end LeftCEMartingaleAndSuccess

end Computability
