module

public import PaperLib.Analysis.SequenceSpace.LacunaryStatistical.Modulus
public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.Basic
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lacunary Index Sequences and Order-`β` Convergence Spaces

This module defines Freedman–Sember–Raphael lacunary index sequences (`PaperLib.LacunaryIndexSeq`),
constructs the canonical dyadic and square lacunary sequences (`PaperLib.LacunaryIndexSeq.dyadic`,
`PaperLib.LacunaryIndexSeq.squares`), defines order-`β` statistical convergence
(`PaperLib.Filter.IsOrderStatisticallyConvergentTo`), lacunary statistical convergence
(`PaperLib.Filter.IsLacunaryStatConvergentTo`), strong `(p, β)`-Cesàro summability
(`PaperLib.Filter.IsStrongCesaroSummableTo`), strong lacunary summability
(`PaperLib.Filter.IsStrongLacunarySummableTo`), and Nakano modulus lacunary summability
(`PaperLib.Filter.IsModulusLacunarySummableTo`), proves order monotonicity, limit uniqueness for
`β ∈ (0, 1]`, non-uniqueness for `β > 1` (`PaperLib.Filter.isLacunaryStatConvergentTo_alternating`),
and establishes `EReal` `liminf`/`limsup` bridge characterizations.

## Main declarations

* `PaperLib.LacunaryIndexSeq`, `PaperLib.LacunaryIndexSeq.instFunLike`,
  `PaperLib.LacunaryIndexSeq.coe_mk`, `PaperLib.LacunaryIndexSeq.toFun_eq_coe`,
  `PaperLib.LacunaryIndexSeq.map_zero`, `PaperLib.LacunaryIndexSeq.strictMono`,
  `PaperLib.LacunaryIndexSeq.mono`, `PaperLib.LacunaryIndexSeq.lt_succ`,
  `PaperLib.LacunaryIndexSeq.le_self`, `PaperLib.LacunaryIndexSeq.pos_of_pos`,
  `PaperLib.LacunaryIndexSeq.tendsto_atTop`: bundled lacunary sequences.
* `PaperLib.LacunaryIndexSeq.block`, `PaperLib.LacunaryIndexSeq.block_def`,
  `PaperLib.LacunaryIndexSeq.block_zero`, `PaperLib.LacunaryIndexSeq.mem_block_iff`,
  `PaperLib.LacunaryIndexSeq.pos_of_mem_block`, `PaperLib.LacunaryIndexSeq.block_subset_Ioc`,
  `PaperLib.LacunaryIndexSeq.block_disjoint`, `PaperLib.LacunaryIndexSeq.biUnion_block_eq_Ioc`,
  `PaperLib.LacunaryIndexSeq.exists_mem_block_of_pos`,
  `PaperLib.LacunaryIndexSeq.exists_mem_block_of_gt`,
  `PaperLib.LacunaryIndexSeq.sum_block_eq_sum_Ioc`: block decomposition API.
* `PaperLib.LacunaryIndexSeq.blockLen`, `PaperLib.LacunaryIndexSeq.blockLen_def`,
  `PaperLib.LacunaryIndexSeq.card_block`, `PaperLib.LacunaryIndexSeq.blockLen_zero`,
  `PaperLib.LacunaryIndexSeq.blockLen_pos`, `PaperLib.LacunaryIndexSeq.blockLen_le`,
  `PaperLib.LacunaryIndexSeq.sum_blockLen_eq`, `PaperLib.LacunaryIndexSeq.tendsto_blockLen`,
  `PaperLib.LacunaryIndexSeq.tendsto_blockLen_real`, `PaperLib.LacunaryIndexSeq.ratio`,
  `PaperLib.LacunaryIndexSeq.ratio_def`, `PaperLib.LacunaryIndexSeq.ratio_of_le_one`,
  `PaperLib.LacunaryIndexSeq.ratio_of_two_le`,
  `PaperLib.LacunaryIndexSeq.one_lt_ratio_of_two_le`,
  `PaperLib.LacunaryIndexSeq.ratio_nonneg`: block lengths and ratios.
* `PaperLib.LacunaryIndexSeq.dyadic`, `PaperLib.LacunaryIndexSeq.squares` and their evaluation,
  block-length, and ratio-limit lemmas.
* `PaperLib.Filter.lacunaryCount`, `PaperLib.Filter.IsOrderStatisticallyConvergentTo`,
  `PaperLib.Filter.IsLacunaryStatConvergentTo`, `PaperLib.Filter.IsStrongCesaroSummableTo`,
  `PaperLib.Filter.IsStrongLacunarySummableTo`, `PaperLib.Filter.IsModulusLacunarySummableTo`,
  order monotonicity, limit uniqueness for `β ∈ (0, 1]`, and
  `PaperLib.Filter.isLacunaryStatConvergentTo_alternating`.
* `PaperLib.Filter.liminf_coe_gt_iff`, `PaperLib.Filter.liminf_coe_pos_iff`,
  `PaperLib.Filter.limsup_coe_lt_top_iff`: `EReal` `liminf`/`limsup` bridge characterizations.

## References

* A. R. Freedman, J. J. Sember, and M. Raphael, *Some Cesàro-Type Summability Spaces*,
  Proc. London Math. Soc. (3) 37 (1978), 508–520, `doi:10.1112/plms/s3-37.3.508`.
* J. A. Fridy, *On Statistical Convergence*, Analysis 5 (1985), 301–313,
  `doi:10.1524/anly.1985.5.4.301`.
* J. A. Fridy and C. Orhan, *Lacunary Statistical Convergence*, Pacific J. Math. 160 (1993),
  43–51, `doi:10.2140/pjm.1993.160.43`.
* H. Şengül and M. Et, *On Lacunary Statistical Convergence of Order α*, Acta Math. Sci. 34B
  (2014), 473–482, `doi:10.1016/s0252-9602(14)60021-7`.
* J. Boos and P. Cass, *Classical and Modern Methods in Summability*, Oxford University Press,
  Oxford, 2000, `doi:10.1093/oso/9780198501657.001.0001`.
* Hıfsı Altınok, Damla Yağdıran, *Lacunary statistical convergence of order beta in difference
  sequences of fuzzy numbers*, arXiv:1509.04529 (2015) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology

namespace PaperLib

/-- A Freedman–Sember–Raphael lacunary index sequence: a strictly increasing sequence
`θ : ℕ → ℕ` with `θ 0 = 0` whose block lengths `θ r - θ (r - 1)` tend to `+∞`. -/
@[ext]
structure LacunaryIndexSeq where
  /-- Construct a bundled `LacunaryIndexSeq` from its underlying sequence and axioms. -/
  mk ::
  /-- Underlying strictly increasing sequence starting at `0`. -/
  toFun : ℕ → ℕ
  /-- Initial normalization `θ 0 = 0`. -/
  map_zero' : toFun 0 = 0
  /-- Strict monotonicity of the index sequence. -/
  strictMono' : StrictMono toFun
  /-- Unbounded block-length growth `θ r - θ (r - 1) → +∞`. -/
  tendsto_blockLen' :
    _root_.Filter.Tendsto (fun r : ℕ ↦ toFun r - toFun (r - 1))
      _root_.Filter.atTop _root_.Filter.atTop

namespace LacunaryIndexSeq

/-- Bundled lacunary index sequences coerce to maps `ℕ → ℕ`. -/
instance instFunLike : FunLike LacunaryIndexSeq ℕ ℕ where
  coe := LacunaryIndexSeq.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Coercing `LacunaryIndexSeq.mk` to `ℕ → ℕ` recovers the underlying function. -/
@[simp]
theorem coe_mk (f : ℕ → ℕ) (h0 : f 0 = 0) (hmono : StrictMono f)
    (htend : _root_.Filter.Tendsto (fun r : ℕ ↦ f r - f (r - 1))
      _root_.Filter.atTop _root_.Filter.atTop) :
    ⇑(mk f h0 hmono htend) = f :=
  rfl

/-- Coercing a `LacunaryIndexSeq` to `ℕ → ℕ` agrees with `toFun`. -/
@[simp]
theorem toFun_eq_coe (θ : LacunaryIndexSeq) : θ.toFun = θ :=
  rfl

/-- Initial normalization `θ 0 = 0`. -/
@[simp]
theorem map_zero (θ : LacunaryIndexSeq) : θ 0 = 0 :=
  θ.map_zero'

/-- Strict monotonicity of a lacunary index sequence. -/
theorem strictMono (θ : LacunaryIndexSeq) : StrictMono θ :=
  θ.strictMono'

/-- Monotonicity of a lacunary index sequence. -/
theorem mono (θ : LacunaryIndexSeq) : Monotone θ :=
  θ.strictMono.monotone

/-- Successor strict inequality `θ r < θ (r + 1)`. -/
theorem lt_succ (θ : LacunaryIndexSeq) (r : ℕ) : θ r < θ (r + 1) :=
  θ.strictMono (Nat.lt_succ_self r)

/-- Every index satisfies `r ≤ θ r`. -/
theorem le_self (θ : LacunaryIndexSeq) (r : ℕ) : r ≤ θ r :=
  θ.strictMono.id_le r

/-- Strict positivity `0 < θ r` whenever `0 < r`. -/
theorem pos_of_pos (θ : LacunaryIndexSeq) {r : ℕ} (hr : 0 < r) : 0 < θ r := by
  rw [← θ.map_zero]
  exact θ.strictMono hr

/-- A lacunary index sequence tends to `+∞`. -/
theorem tendsto_atTop (θ : LacunaryIndexSeq) :
    _root_.Filter.Tendsto θ _root_.Filter.atTop _root_.Filter.atTop :=
  θ.strictMono.tendsto_atTop

/-- The `r`-th lacunary block `(θ (r - 1), θ r]` in `ℕ` (empty at `r = 0`). -/
@[expose]
def block (θ : LacunaryIndexSeq) (r : ℕ) : Finset ℕ :=
  Finset.Ioc (θ (r - 1)) (θ r)

/-- Definitional unfolding of `PaperLib.LacunaryIndexSeq.block`. -/
theorem block_def (θ : LacunaryIndexSeq) (r : ℕ) :
    θ.block r = Finset.Ioc (θ (r - 1)) (θ r) :=
  rfl

/-- The zeroth lacunary block is empty. -/
@[simp]
theorem block_zero (θ : LacunaryIndexSeq) : θ.block 0 = ∅ := by
  simp [block_def]

/-- Membership characterization for the `r`-th lacunary block (`1 ≤ r`). -/
theorem mem_block_iff (θ : LacunaryIndexSeq) {r k : ℕ} (_hr : 1 ≤ r) :
    k ∈ θ.block r ↔ θ (r - 1) < k ∧ k ≤ θ r := by
  rw [block_def, Finset.mem_Ioc]

/-- Every element of a lacunary block is strictly positive. -/
theorem pos_of_mem_block (θ : LacunaryIndexSeq) {r k : ℕ} (hk : k ∈ θ.block r) : 0 < k := by
  rw [block_def, Finset.mem_Ioc] at hk
  exact lt_of_le_of_lt (Nat.zero_le _) hk.1

/-- Every lacunary block `θ.block r` is contained in `(0, θ r]`. -/
theorem block_subset_Ioc (θ : LacunaryIndexSeq) (r : ℕ) :
    θ.block r ⊆ Finset.Ioc 0 (θ r) := by
  intro k hk
  rw [block_def, Finset.mem_Ioc] at hk
  exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) hk.1, hk.2⟩

/-- Distinct lacunary blocks are disjoint. -/
theorem block_disjoint (θ : LacunaryIndexSeq) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (θ.block i) (θ.block j) := by
  rw [Finset.disjoint_left]
  intro k hki hkj
  rw [block_def, Finset.mem_Ioc] at hki hkj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : i ≤ j - 1 := Nat.le_sub_one_of_lt hlt
    have hθ : θ i ≤ θ (j - 1) := θ.mono hle
    omega
  · have hle : j ≤ i - 1 := Nat.le_sub_one_of_lt hgt
    have hθ : θ j ≤ θ (i - 1) := θ.mono hle
    omega

/-- The union of the first `r` lacunary blocks equals `(0, θ r]`. -/
theorem biUnion_block_eq_Ioc (θ : LacunaryIndexSeq) (r : ℕ) :
    (Finset.Icc 1 r).biUnion θ.block = Finset.Ioc 0 (θ r) := by
  induction r with
  | zero => simp [θ.map_zero]
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.biUnion_insert, ih]
    ext k
    simp only [Finset.mem_union, block_def, Finset.mem_Ioc, Nat.add_sub_cancel]
    have hle : θ r ≤ θ (r + 1) := (θ.lt_succ r).le
    omega

/-- Every positive natural number belongs to some block `θ.block r` with `1 ≤ r`. -/
theorem exists_mem_block_of_pos (θ : LacunaryIndexSeq) {n : ℕ} (hn : 0 < n) :
    ∃ r : ℕ, 1 ≤ r ∧ n ∈ θ.block r := by
  have hmem : n ∈ Finset.Ioc 0 (θ n) := Finset.mem_Ioc.mpr ⟨hn, θ.le_self n⟩
  rw [← θ.biUnion_block_eq_Ioc n, Finset.mem_biUnion] at hmem
  rcases hmem with ⟨r, hr, hnr⟩
  exact ⟨r, (Finset.mem_Icc.mp hr).1, hnr⟩

/-- Every natural number strictly above `θ 1` belongs to some block `θ.block r` with `2 ≤ r`. -/
theorem exists_mem_block_of_gt (θ : LacunaryIndexSeq) {n : ℕ} (hn : θ 1 < n) :
    ∃ r : ℕ, 2 ≤ r ∧ n ∈ θ.block r := by
  obtain ⟨r, hr1, hnr⟩ := θ.exists_mem_block_of_pos (lt_of_le_of_lt (Nat.zero_le _) hn)
  refine ⟨r, ?_, hnr⟩
  rcases eq_or_lt_of_le hr1 with rfl | hrgt
  · rw [θ.mem_block_iff le_rfl] at hnr
    omega
  · exact hrgt

/-- Summing a function over the first `r` blocks equals summing over `(0, θ r]`. -/
theorem sum_block_eq_sum_Ioc {M : Type*} [AddCommMonoid M] (θ : LacunaryIndexSeq) (r : ℕ)
    (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 r, ∑ k ∈ θ.block j, f k = ∑ k ∈ Finset.Ioc 0 (θ r), f k := by
  rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ θ.block_disjoint hij), θ.biUnion_block_eq_Ioc]

/-- Length `h_r = θ r - θ (r - 1)` of the `r`-th lacunary block. -/
@[expose]
def blockLen (θ : LacunaryIndexSeq) (r : ℕ) : ℕ :=
  θ r - θ (r - 1)

/-- Definitional unfolding of `PaperLib.LacunaryIndexSeq.blockLen`. -/
theorem blockLen_def (θ : LacunaryIndexSeq) (r : ℕ) :
    θ.blockLen r = θ r - θ (r - 1) :=
  rfl

/-- The cardinality of `θ.block r` equals `θ.blockLen r`. -/
@[simp]
theorem card_block (θ : LacunaryIndexSeq) (r : ℕ) : (θ.block r).card = θ.blockLen r := by
  rw [block_def, blockLen_def, Nat.card_Ioc]

/-- The zeroth block length is `0`. -/
@[simp]
theorem blockLen_zero (θ : LacunaryIndexSeq) : θ.blockLen 0 = 0 := by
  simp [blockLen_def]

/-- Every block `r ≥ 1` has length at least `1`. -/
theorem blockLen_pos (θ : LacunaryIndexSeq) {r : ℕ} (hr : 1 ≤ r) : 1 ≤ θ.blockLen r := by
  rw [blockLen_def]
  have hlt : θ (r - 1) < θ r := θ.strictMono (Nat.sub_lt hr Nat.one_pos)
  omega

/-- Every block length is bounded above by `θ r`. -/
theorem blockLen_le (θ : LacunaryIndexSeq) (r : ℕ) : θ.blockLen r ≤ θ r :=
  Nat.sub_le _ _

/-- Identity `θ (r - 1) + θ.blockLen r = θ r` for `1 ≤ r`. -/
theorem add_blockLen_eq (θ : LacunaryIndexSeq) {r : ℕ} (hr : 1 ≤ r) :
    θ (r - 1) + θ.blockLen r = θ r := by
  rw [blockLen_def]
  have hle : θ (r - 1) ≤ θ r := (θ.strictMono (Nat.sub_lt hr Nat.one_pos)).le
  omega

/-- The sum of the first `r` block lengths equals `θ r`. -/
theorem sum_blockLen_eq (θ : LacunaryIndexSeq) (r : ℕ) :
    ∑ j ∈ Finset.Icc 1 r, θ.blockLen j = θ r := by
  have h := θ.sum_block_eq_sum_Ioc r (fun _ : ℕ ↦ (1 : ℕ))
  simpa [card_block, Nat.card_Ioc, θ.map_zero] using h

/-- The block-length sequence `θ.blockLen` tends to `+∞`. -/
theorem tendsto_blockLen (θ : LacunaryIndexSeq) :
    _root_.Filter.Tendsto θ.blockLen _root_.Filter.atTop _root_.Filter.atTop :=
  θ.tendsto_blockLen'

/-- The real-valued block-length sequence `(θ.blockLen r : ℝ)` tends to `+∞`. -/
theorem tendsto_blockLen_real (θ : LacunaryIndexSeq) :
    _root_.Filter.Tendsto (fun r : ℕ ↦ (θ.blockLen r : ℝ))
      _root_.Filter.atTop _root_.Filter.atTop :=
  tendsto_natCast_atTop_atTop.comp θ.tendsto_blockLen

/-- Lacunary block ratio `q_r = θ r / θ (r - 1)` for `r ≥ 2`, totalized to `0` for `r ≤ 1`. -/
@[expose]
noncomputable def ratio (θ : LacunaryIndexSeq) (r : ℕ) : ℝ :=
  if r ≤ 1 then 0 else (θ r : ℝ) / (θ (r - 1) : ℝ)

/-- Definitional unfolding of `PaperLib.LacunaryIndexSeq.ratio`. -/
theorem ratio_def (θ : LacunaryIndexSeq) (r : ℕ) :
    θ.ratio r = if r ≤ 1 then 0 else (θ r : ℝ) / (θ (r - 1) : ℝ) :=
  rfl

/-- For `r ≤ 1`, `θ.ratio r = 0`. -/
theorem ratio_of_le_one (θ : LacunaryIndexSeq) {r : ℕ} (hr : r ≤ 1) : θ.ratio r = 0 := by
  rw [ratio_def, ite_eq_left (by omega)]

/-- For `r ≥ 2`, `θ.ratio r = θ r / θ (r - 1)`. -/
theorem ratio_of_two_le (θ : LacunaryIndexSeq) {r : ℕ} (hr : 2 ≤ r) :
    θ.ratio r = (θ r : ℝ) / (θ (r - 1) : ℝ) := by
  rw [ratio_def, ite_eq_right (by omega)]

/-- For `r ≥ 2`, `1 < θ.ratio r`. -/
theorem one_lt_ratio_of_two_le (θ : LacunaryIndexSeq) {r : ℕ} (hr : 2 ≤ r) : 1 < θ.ratio r := by
  rw [θ.ratio_of_two_le hr]
  have hpos : (0 : ℝ) < (θ (r - 1) : ℝ) :=
    Nat.cast_pos.mpr (θ.pos_of_pos (by omega))
  have hlt : (θ (r - 1) : ℝ) < (θ r : ℝ) :=
    Nat.cast_lt.mpr (θ.strictMono (by omega))
  exact (one_lt_div hpos).mpr hlt

/-- Every lacunary ratio `θ.ratio r` is nonnegative. -/
theorem ratio_nonneg (θ : LacunaryIndexSeq) (r : ℕ) : 0 ≤ θ.ratio r := by
  by_cases hr : r ≤ 1
  · rw [θ.ratio_of_le_one hr]
  · rw [θ.ratio_of_two_le (by omega)]
    positivity

/-- Ratio excess identity `θ.ratio r - 1 = θ.blockLen r / θ (r - 1)` for `r ≥ 2`. -/
theorem ratio_sub_one_of_two_le (θ : LacunaryIndexSeq) {r : ℕ} (hr : 2 ≤ r) :
    θ.ratio r - 1 = (θ.blockLen r : ℝ) / (θ (r - 1) : ℝ) := by
  rw [θ.ratio_of_two_le hr]
  have hpos : (θ (r - 1) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (θ.pos_of_pos (by omega))).ne'
  have hadd : (θ (r - 1) : ℝ) + (θ.blockLen r : ℝ) = (θ r : ℝ) := by
    exact_mod_cast θ.add_blockLen_eq (by omega)
  rw [← hadd, add_div, div_self hpos, add_sub_cancel_left]

/-! ### Standard lacunary witnesses -/

/-- The canonical dyadic lacunary sequence `0 ↦ 0`, `r + 1 ↦ 2 ^ (r + 1)`. -/
def dyadic : LacunaryIndexSeq where
  toFun
    | 0 => 0
    | r + 1 => 2 ^ (r + 1)
  map_zero' := rfl
  strictMono' := by
    refine strictMono_nat_of_lt_succ fun r ↦ ?_
    cases r with
    | zero => decide
    | succ r => exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self (r + 1))
  tendsto_blockLen' := by
    refine _root_.Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 2, fun r hr ↦ ?_⟩
    rcases r with _ | _ | r
    · omega
    · omega
    · have hpow : 2 ^ (r + 2) - 2 ^ (r + 1) = 2 ^ (r + 1) := by
        rw [pow_succ']
        omega
      have hge : r + 1 ≤ 2 ^ (r + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      change N ≤ 2 ^ (r + 2) - 2 ^ (r + 1)
      rw [hpow]
      omega

/-- At `0`, `PaperLib.LacunaryIndexSeq.dyadic` evaluates to `0`. -/
theorem dyadic_zero : dyadic 0 = 0 := by
  rfl

/-- For `0 < r`, `PaperLib.LacunaryIndexSeq.dyadic r = 2 ^ r`. -/
@[simp]
theorem dyadic_apply_pos {r : ℕ} (hr : 0 < r) : dyadic r = 2 ^ r := by
  cases r with
  | zero => exact absurd hr (lt_irrefl 0)
  | succ r => rfl

/-- The first block length of `PaperLib.LacunaryIndexSeq.dyadic` is `2`. -/
theorem blockLen_dyadic_one : dyadic.blockLen 1 = 2 := by
  rw [blockLen_def]
  simp

/-- For `r ≥ 2`, `dyadic.blockLen r = 2 ^ (r - 1)`. -/
theorem blockLen_dyadic_of_two_le {r : ℕ} (hr : 2 ≤ r) : dyadic.blockLen r = 2 ^ (r - 1) := by
  rw [blockLen_def, dyadic_apply_pos (by omega), dyadic_apply_pos (by omega)]
  have heq : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  omega

/-- For `r ≥ 2`, `dyadic.ratio r = 2`. -/
theorem ratio_dyadic_of_two_le {r : ℕ} (hr : 2 ≤ r) : dyadic.ratio r = 2 := by
  rw [ratio_of_two_le dyadic hr, dyadic_apply_pos (by omega), dyadic_apply_pos (by omega)]
  have hpos : (0 : ℝ) < (2 ^ (r - 1) : ℕ) := by positivity
  have heq : (2 ^ r : ℕ) = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  rw [heq, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hpos.ne']

/-- The dyadic block ratios converge to `2`. -/
theorem tendsto_ratio_dyadic : _root_.Filter.Tendsto dyadic.ratio _root_.Filter.atTop (𝓝 2) :=
  tendsto_const_nhds.congr' <| (_root_.Filter.eventually_ge_atTop 2).mono fun _ hr ↦
    (ratio_dyadic_of_two_le hr).symm

/-- The sub-exponential square lacunary sequence `r ↦ r ^ 2`. -/
def squares : LacunaryIndexSeq where
  toFun r := r ^ 2
  map_zero' := by decide
  strictMono' _ _ h := Nat.pow_lt_pow_left h (by decide)
  tendsto_blockLen' := by
    refine _root_.Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun r hr ↦ ?_⟩
    rcases r with _ | r
    · omega
    · simp only [Nat.add_sub_cancel, add_sq, mul_one, one_pow]
      omega

/-- Pointwise evaluation of `PaperLib.LacunaryIndexSeq.squares`. -/
@[simp]
theorem squares_apply (r : ℕ) : squares r = r ^ 2 := by
  rfl

/-- For `r ≥ 1`, `squares.blockLen r = 2 * r - 1`. -/
theorem blockLen_squares {r : ℕ} (hr : 1 ≤ r) : squares.blockLen r = 2 * r - 1 := by
  rw [blockLen_def, squares_apply, squares_apply]
  rcases r with _ | r
  · omega
  · simp only [Nat.add_sub_cancel, add_sq, mul_one, one_pow]
    omega

/-- The square lacunary ratios converge to `1`. -/
theorem tendsto_ratio_squares : _root_.Filter.Tendsto squares.ratio _root_.Filter.atTop (𝓝 1) := by
  have hsub : _root_.Filter.Tendsto (fun r : ℕ ↦ 1 - 1 / (r : ℝ)) _root_.Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hinv : _root_.Filter.Tendsto (fun r : ℕ ↦ (1 - 1 / (r : ℝ))⁻¹)
      _root_.Filter.atTop (𝓝 1) := by
    simpa using hsub.inv₀ one_ne_zero
  have hsq : _root_.Filter.Tendsto (fun r : ℕ ↦ ((1 - 1 / (r : ℝ))⁻¹) ^ 2)
      _root_.Filter.atTop (𝓝 1) := by
    simpa using hinv.pow 2
  refine hsq.congr' <| (_root_.Filter.eventually_ge_atTop 2).mono fun r hr ↦ ?_
  rw [ratio_of_two_le squares hr, squares_apply, squares_apply]
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  push_cast
  rw [hr1]
  have hne : (r : ℝ) - 1 ≠ 0 := by linarith
  field_simp

end LacunaryIndexSeq

namespace Filter

open _root_.Filter Set

/-! ### Lacunary counting and order-`β` convergence spaces -/

/-- Number of elements of `K ⊆ ℕ` lying in the `r`-th lacunary block `θ.block r`. -/
@[expose]
noncomputable def lacunaryCount (θ : LacunaryIndexSeq) (K : Set ℕ) (r : ℕ) : ℕ := by
  classical exact ((θ.block r).filter (· ∈ K)).card

/-- Definitional unfolding of `PaperLib.Filter.lacunaryCount`. -/
theorem lacunaryCount_def (θ : LacunaryIndexSeq) (K : Set ℕ) (r : ℕ) :
    lacunaryCount θ K r = by classical exact ((θ.block r).filter (· ∈ K)).card :=
  rfl

/-- Filter-cardinality formula for `PaperLib.Filter.lacunaryCount` under an arbitrary
`DecidablePred`. -/
theorem lacunaryCount_eq_card_filter (θ : LacunaryIndexSeq) (K : Set ℕ)
    [DecidablePred (· ∈ K)] (r : ℕ) :
    lacunaryCount θ K r = ((θ.block r).filter (· ∈ K)).card := by
  classical
  rw [lacunaryCount_def, Finset.card_filter, Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- `PaperLib.Filter.lacunaryCount` of `Set.univ` equals the block length `θ.blockLen r`. -/
@[simp]
theorem lacunaryCount_univ (θ : LacunaryIndexSeq) (r : ℕ) :
    lacunaryCount θ Set.univ r = θ.blockLen r := by
  rw [lacunaryCount_def]
  simp

/-- `PaperLib.Filter.lacunaryCount` of `∅` is `0`. -/
@[simp]
theorem lacunaryCount_empty (θ : LacunaryIndexSeq) (r : ℕ) :
    lacunaryCount θ ∅ r = 0 := by
  rw [lacunaryCount_def]
  simp

/-- Every block count satisfies `lacunaryCount θ K r ≤ θ.blockLen r`. -/
theorem lacunaryCount_le_blockLen (θ : LacunaryIndexSeq) (K : Set ℕ) (r : ℕ) :
    lacunaryCount θ K r ≤ θ.blockLen r := by
  classical
  rw [lacunaryCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (θ.card_block r)

/-- Monotonicity of `PaperLib.Filter.lacunaryCount` with respect to set inclusion. -/
theorem lacunaryCount_mono_set (θ : LacunaryIndexSeq) {K₁ K₂ : Set ℕ} (h : K₁ ⊆ K₂) (r : ℕ) :
    lacunaryCount θ K₁ r ≤ lacunaryCount θ K₂ r := by
  classical
  rw [lacunaryCount_eq_card_filter, lacunaryCount_eq_card_filter]
  exact Finset.card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, h hk.2⟩

/-- Finite subadditivity of `PaperLib.Filter.lacunaryCount` under union. -/
theorem lacunaryCount_union_le (θ : LacunaryIndexSeq) (K₁ K₂ : Set ℕ) (r : ℕ) :
    lacunaryCount θ (K₁ ∪ K₂) r ≤ lacunaryCount θ K₁ r + lacunaryCount θ K₂ r := by
  classical
  rw [lacunaryCount_eq_card_filter, lacunaryCount_eq_card_filter, lacunaryCount_eq_card_filter]
  refine (Finset.card_le_card fun k hk ↦ ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Set.mem_union, Finset.mem_union] at hk ⊢
  rcases hk.2 with h1 | h2
  · exact Or.inl ⟨hk.1, h1⟩
  · exact Or.inr ⟨hk.1, h2⟩

/-- Every block count is bounded above by the one-based prefix count at `θ r`. -/
theorem lacunaryCount_le_prefixCardIcc (θ : LacunaryIndexSeq) (K : Set ℕ) (r : ℕ) :
    lacunaryCount θ K r ≤ _root_.Dynamics.prefixCardIcc K (θ r) := by
  classical
  rw [lacunaryCount_eq_card_filter, _root_.Dynamics.prefixCardIcc_eq_card_filter]
  refine Finset.card_le_card fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk ⊢
  have hIoc := θ.block_subset_Ioc r hk.1
  rw [Finset.mem_Ioc] at hIoc
  exact ⟨Finset.mem_Icc.mpr ⟨hIoc.1, hIoc.2⟩, hk.2⟩

/-- Summing `lacunaryCount θ K` over `1..r` recovers `Dynamics.prefixCardIcc K (θ r)`. -/
theorem sum_lacunaryCount_eq_prefixCardIcc (θ : LacunaryIndexSeq) (K : Set ℕ) (r : ℕ) :
    ∑ j ∈ Finset.Icc 1 r, lacunaryCount θ K j = _root_.Dynamics.prefixCardIcc K (θ r) := by
  classical
  rw [_root_.Dynamics.prefixCardIcc_eq_card_filter]
  have hIcc : Finset.Icc 1 (θ r) = Finset.Ioc 0 (θ r) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hIcc]
  have hsum :
      ∑ j ∈ Finset.Icc 1 r, lacunaryCount θ K j =
        ∑ j ∈ Finset.Icc 1 r, ∑ k ∈ θ.block j, (if k ∈ K then 1 else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lacunaryCount_eq_card_filter, Finset.card_filter]
  rw [hsum, θ.sum_block_eq_sum_Ioc r (fun k ↦ if k ∈ K then (1 : ℕ) else 0), Finset.card_filter]

/-- Monotonicity in order `β` of normalized block density ratios for `1 ≤ r`. -/
theorem lacunary_density_ratio_mono (θ : LacunaryIndexSeq) (K : Set ℕ) {α β : ℝ}
    (hαβ : α ≤ β) {r : ℕ} (hr : 1 ≤ r) :
    (lacunaryCount θ K r : ℝ) / (θ.blockLen r : ℝ) ^ β ≤
      (lacunaryCount θ K r : ℝ) / (θ.blockLen r : ℝ) ^ α := by
  have hlen : (1 : ℝ) ≤ (θ.blockLen r : ℝ) := by exact_mod_cast θ.blockLen_pos hr
  have hpow : (θ.blockLen r : ℝ) ^ α ≤ (θ.blockLen r : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hlen hαβ
  have hpos : 0 < (θ.blockLen r : ℝ) ^ α := Real.rpow_pos_of_pos (by linarith) α
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hpow

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Statistical convergence of order `β` in a pseudo-metric space: for every `ε > 0`,
`n ^ (-β) * |{1 ≤ k ≤ n : ε ≤ dist (x k) a}| → 0` as `n → ∞`. -/
@[expose]
def IsOrderStatisticallyConvergentTo (β : ℝ) (x : ℕ → X) (a : X) : Prop :=
  ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦
    (by classical exact (((Finset.Ioc 0 n).filter (fun k ↦ ε ≤ dist (x k) a)).card : ℝ)) /
      (n : ℝ) ^ β) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.Filter.IsOrderStatisticallyConvergentTo`. -/
theorem isOrderStatisticallyConvergentTo_def (β : ℝ) (x : ℕ → X) (a : X) :
    IsOrderStatisticallyConvergentTo β x a =
      ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦
        (by classical exact
          (((Finset.Ioc 0 n).filter (fun k ↦ ε ≤ dist (x k) a)).card : ℝ)) /
          (n : ℝ) ^ β) atTop (𝓝 0) :=
  rfl

/-- Characterization equivalence for `PaperLib.Filter.IsOrderStatisticallyConvergentTo`. -/
@[grind =]
theorem isOrderStatisticallyConvergentTo_iff {β : ℝ} {x : ℕ → X} {a : X} :
    IsOrderStatisticallyConvergentTo β x a ↔
      ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦
        (by classical exact
          (((Finset.Ioc 0 n).filter (fun k ↦ ε ≤ dist (x k) a)).card : ℝ)) /
          (n : ℝ) ^ β) atTop (𝓝 0) :=
  Iff.rfl

/-- Characterization of `PaperLib.Filter.IsOrderStatisticallyConvergentTo` via
`Dynamics.prefixCardIcc`. -/
theorem isOrderStatisticallyConvergentTo_iff_prefixCardIcc {β : ℝ} {x : ℕ → X} {a : X} :
    IsOrderStatisticallyConvergentTo β x a ↔
      ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦
        (_root_.Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} n : ℝ) / (n : ℝ) ^ β)
        atTop (𝓝 0) := by
  classical
  rw [isOrderStatisticallyConvergentTo_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  have hcongr : ∀ n : ℕ,
      (by classical exact
        (((Finset.Ioc 0 n).filter (fun k ↦ ε ≤ dist (x k) a)).card : ℝ)) / (n : ℝ) ^ β =
      (_root_.Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} n : ℝ) / (n : ℝ) ^ β := fun n ↦ by
    congr 1
    rw [_root_.Dynamics.prefixCardIcc_eq_card_filter]
    have hIcc : Finset.Icc 1 n = Finset.Ioc 0 n := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [hIcc]
    convert rfl
  exact tendsto_congr hcongr

/-- Order-`1` statistical convergence coincides with classical statistical convergence
`PaperLib.Filter.IsStatisticallyConvergentTo`. -/
theorem isOrderStatisticallyConvergentTo_one_iff {x : ℕ → X} {a : X} :
    IsOrderStatisticallyConvergentTo 1 x a ↔
      IsStatisticallyConvergentTo x a := by
  classical
  rw [isOrderStatisticallyConvergentTo_iff_prefixCardIcc,
    isStatisticallyConvergentTo_iff_tendsto_prefixCardIcc]
  refine forall₂_congr fun ε _ ↦ ?_
  have hsub : ∀ N : ℕ, 1 ≤ N →
      (_root_.Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} N : ℝ) / (N : ℝ) ^ (1 : ℝ) =
        1 - (_root_.Dynamics.prefixCardIcc {k : ℕ | dist (x k) a < ε} N : ℝ) / (N : ℝ) := by
    intro N hN
    rw [Real.rpow_one, _root_.Dynamics.prefixCardIcc_eq_card_filter,
      _root_.Dynamics.prefixCardIcc_eq_card_filter]
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsplit :
        ((Finset.Icc 1 N).filter (fun k ↦ k ∈ {k : ℕ | ε ≤ dist (x k) a})).card +
          ((Finset.Icc 1 N).filter (fun k ↦ k ∈ {k : ℕ | dist (x k) a < ε})).card = N := by
      have hdisj : Disjoint
          ((Finset.Icc 1 N).filter (fun k ↦ k ∈ {k : ℕ | ε ≤ dist (x k) a}))
          ((Finset.Icc 1 N).filter (fun k ↦ k ∈ {k : ℕ | dist (x k) a < ε})) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hk1 hk2
        linarith
      have hunion :
          ((Finset.Icc 1 N).filter (fun k ↦ k ∈ {k : ℕ | ε ≤ dist (x k) a})) ∪
            ((Finset.Icc 1 N).filter (fun k ↦ k ∈ {k : ℕ | dist (x k) a < ε})) =
            Finset.Icc 1 N := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro hk
          rcases le_or_gt ε (dist (x k) a) with h | h
          · exact Or.inl ⟨hk, h⟩
          · exact Or.inr ⟨hk, h⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]
      omega
    have hsplitR :
        (((Finset.Icc 1 N).filter (fun k ↦ k ∈ {k : ℕ | ε ≤ dist (x k) a})).card : ℝ) +
          (((Finset.Icc 1 N).filter (fun k ↦ k ∈ {k : ℕ | dist (x k) a < ε})).card : ℝ) =
          (N : ℝ) := by
      exact_mod_cast hsplit
    field_simp
    linarith
  constructor
  · intro h
    have h1 : Tendsto (fun N : ℕ ↦
        1 - (_root_.Dynamics.prefixCardIcc {k : ℕ | ε ≤ dist (x k) a} N : ℝ) /
          (N : ℝ) ^ (1 : ℝ))
        atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h
    refine h1.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    rw [hsub N hN, sub_sub_cancel]
  · intro h
    have h1 : Tendsto (fun N : ℕ ↦
        1 - (_root_.Dynamics.prefixCardIcc {k : ℕ | dist (x k) a < ε} N : ℝ) / (N : ℝ))
        atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h
    refine h1.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    rw [← hsub N hN]

/-- Every constant sequence is order-`β` statistically convergent to its value. -/
@[simp]
theorem isOrderStatisticallyConvergentTo_const (β : ℝ) (a : X) :
    IsOrderStatisticallyConvergentTo β (fun _ : ℕ ↦ a) a := by
  rw [isOrderStatisticallyConvergentTo_iff_prefixCardIcc]
  intro ε hε
  have hzero : (fun n : ℕ ↦
      (_root_.Dynamics.prefixCardIcc {_k : ℕ | ε ≤ dist a a} n : ℝ) / (n : ℝ) ^ β) =
      fun _ ↦ 0 := by
    ext n
    have hset : {_k : ℕ | ε ≤ dist a a} = ∅ := by
      ext _k
      simp [dist_self, hε]
    rw [hset, _root_.Dynamics.prefixCardIcc_empty, Nat.cast_zero, zero_div]
  rw [hzero]
  exact tendsto_const_nhds

/-- Lacunary statistical convergence of order `β` with respect to `θ`: for every `ε > 0`,
`h_r ^ (-β) * |{k ∈ θ.block r : ε ≤ dist (x k) a}| → 0` as `r → ∞`. -/
@[expose]
def IsLacunaryStatConvergentTo (θ : LacunaryIndexSeq) (β : ℝ) (x : ℕ → X) (a : X) : Prop :=
  ∀ ε > 0, Tendsto
    (fun r : ℕ ↦ (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) / (θ.blockLen r : ℝ) ^ β)
    atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.Filter.IsLacunaryStatConvergentTo`. -/
theorem isLacunaryStatConvergentTo_def (θ : LacunaryIndexSeq) (β : ℝ) (x : ℕ → X) (a : X) :
    IsLacunaryStatConvergentTo θ β x a =
      ∀ ε > 0, Tendsto
        (fun r : ℕ ↦ (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) /
          (θ.blockLen r : ℝ) ^ β)
        atTop (𝓝 0) :=
  rfl

/-- Characterization equivalence for `PaperLib.Filter.IsLacunaryStatConvergentTo`. -/
@[grind =]
theorem isLacunaryStatConvergentTo_iff {θ : LacunaryIndexSeq} {β : ℝ} {x : ℕ → X} {a : X} :
    IsLacunaryStatConvergentTo θ β x a ↔
      ∀ ε > 0, Tendsto
        (fun r : ℕ ↦ (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) /
          (θ.blockLen r : ℝ) ^ β)
        atTop (𝓝 0) :=
  Iff.rfl

/-- Every constant sequence is lacunary statistically convergent of order `β` to its value. -/
@[simp]
theorem isLacunaryStatConvergentTo_const (θ : LacunaryIndexSeq) (β : ℝ) (a : X) :
    IsLacunaryStatConvergentTo θ β (fun _ : ℕ ↦ a) a := by
  rw [isLacunaryStatConvergentTo_iff]
  intro ε hε
  have hset : {_k : ℕ | ε ≤ dist a a} = ∅ := by
    ext _k
    simp [dist_self, hε]
  rw [hset]
  simp

/-- Strong `p`-Cesàro summability of order `β`:
`n ^ (-β) * ∑ k ∈ Finset.Ioc 0 n, dist (x k) a ^ p → 0` as `n → ∞`. -/
@[expose]
def IsStrongCesaroSummableTo (p β : ℝ) (x : ℕ → X) (a : X) : Prop :=
  Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Ioc 0 n, dist (x k) a ^ p) / (n : ℝ) ^ β) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.Filter.IsStrongCesaroSummableTo`. -/
theorem isStrongCesaroSummableTo_def (p β : ℝ) (x : ℕ → X) (a : X) :
    IsStrongCesaroSummableTo p β x a =
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Ioc 0 n, dist (x k) a ^ p) / (n : ℝ) ^ β)
        atTop (𝓝 0) :=
  rfl

/-- Characterization equivalence for `PaperLib.Filter.IsStrongCesaroSummableTo`. -/
@[grind =]
theorem isStrongCesaroSummableTo_iff {p β : ℝ} {x : ℕ → X} {a : X} :
    IsStrongCesaroSummableTo p β x a ↔
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Ioc 0 n, dist (x k) a ^ p) / (n : ℝ) ^ β)
        atTop (𝓝 0) :=
  Iff.rfl

/-- Every constant sequence is strongly `(p, β)`-Cesàro summable to its value when `0 < p`. -/
theorem isStrongCesaroSummableTo_const {p : ℝ} (hp : 0 < p) (β : ℝ) (a : X) :
    IsStrongCesaroSummableTo p β (fun _ : ℕ ↦ a) a := by
  rw [isStrongCesaroSummableTo_iff]
  simp [dist_self, Real.zero_rpow hp.ne']

/-- Strong `N_θ^β(p)`-summability:
`h_r ^ (-β) * ∑ k ∈ θ.block r, dist (x k) a ^ p → 0` as `r → ∞`. -/
@[expose]
def IsStrongLacunarySummableTo (θ : LacunaryIndexSeq) (p β : ℝ) (x : ℕ → X) (a : X) : Prop :=
  Tendsto (fun r : ℕ ↦ (∑ k ∈ θ.block r, dist (x k) a ^ p) / (θ.blockLen r : ℝ) ^ β)
    atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.Filter.IsStrongLacunarySummableTo`. -/
theorem isStrongLacunarySummableTo_def (θ : LacunaryIndexSeq) (p β : ℝ) (x : ℕ → X) (a : X) :
    IsStrongLacunarySummableTo θ p β x a =
      Tendsto (fun r : ℕ ↦ (∑ k ∈ θ.block r, dist (x k) a ^ p) / (θ.blockLen r : ℝ) ^ β)
        atTop (𝓝 0) :=
  rfl

/-- Characterization equivalence for `PaperLib.Filter.IsStrongLacunarySummableTo`. -/
@[grind =]
theorem isStrongLacunarySummableTo_iff {θ : LacunaryIndexSeq} {p β : ℝ} {x : ℕ → X} {a : X} :
    IsStrongLacunarySummableTo θ p β x a ↔
      Tendsto (fun r : ℕ ↦ (∑ k ∈ θ.block r, dist (x k) a ^ p) / (θ.blockLen r : ℝ) ^ β)
        atTop (𝓝 0) :=
  Iff.rfl

/-- Every constant sequence is strongly `N_θ^β(p)`-summable to its value when `0 < p`. -/
theorem isStrongLacunarySummableTo_const (θ : LacunaryIndexSeq) {p : ℝ} (hp : 0 < p)
    (β : ℝ) (a : X) :
    IsStrongLacunarySummableTo θ p β (fun _ : ℕ ↦ a) a := by
  rw [isStrongLacunarySummableTo_iff]
  simp [dist_self, Real.zero_rpow hp.ne']

/-- Strong `w_p^β(θ, f)`-modulus lacunary summability:
`h_r ^ (-β) * ∑ k ∈ θ.block r, (f (dist (x k) a)) ^ p k → 0` as `r → ∞`. -/
@[expose]
def IsModulusLacunarySummableTo (θ : LacunaryIndexSeq) (f : ModulusFun) (p : ℕ → ℝ) (β : ℝ)
    (x : ℕ → X) (a : X) : Prop :=
  Tendsto (fun r : ℕ ↦ (∑ k ∈ θ.block r, (f (dist (x k) a)) ^ p k) / (θ.blockLen r : ℝ) ^ β)
    atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.Filter.IsModulusLacunarySummableTo`. -/
theorem isModulusLacunarySummableTo_def (θ : LacunaryIndexSeq) (f : ModulusFun) (p : ℕ → ℝ)
    (β : ℝ) (x : ℕ → X) (a : X) :
    IsModulusLacunarySummableTo θ f p β x a =
      Tendsto
        (fun r : ℕ ↦ (∑ k ∈ θ.block r, (f (dist (x k) a)) ^ p k) / (θ.blockLen r : ℝ) ^ β)
        atTop (𝓝 0) :=
  rfl

/-- Characterization equivalence for `PaperLib.Filter.IsModulusLacunarySummableTo`. -/
@[grind =]
theorem isModulusLacunarySummableTo_iff {θ : LacunaryIndexSeq} {f : ModulusFun} {p : ℕ → ℝ}
    {β : ℝ} {x : ℕ → X} {a : X} :
    IsModulusLacunarySummableTo θ f p β x a ↔
      Tendsto
        (fun r : ℕ ↦ (∑ k ∈ θ.block r, (f (dist (x k) a)) ^ p k) / (θ.blockLen r : ℝ) ^ β)
        atTop (𝓝 0) :=
  Iff.rfl

/-- Every constant sequence is strongly `w_p^β(θ, f)`-summable to its value when `p k > 0` for
all `k`. -/
theorem isModulusLacunarySummableTo_const (θ : LacunaryIndexSeq) (f : ModulusFun) {p : ℕ → ℝ}
    (hp : ∀ k : ℕ, 0 < p k) (β : ℝ) (a : X) :
    IsModulusLacunarySummableTo θ f p β (fun _ : ℕ ↦ a) a := by
  rw [isModulusLacunarySummableTo_iff]
  have hsum : ∀ r : ℕ, ∑ k ∈ θ.block r, (f (dist a a)) ^ p k = 0 := fun r ↦
    Finset.sum_eq_zero fun k _ ↦ by
      rw [dist_self, f.map_zero, Real.zero_rpow (hp k).ne']
  simp_rw [hsum]
  simp

/-! ### Order monotonicity, limit uniqueness (`β ∈ (0, 1]`), and `β > 1` breakdown -/

/-- Order monotonicity of statistical convergence: `0 < α ≤ β` implies `S^α ⊆ S^β`. -/
theorem IsOrderStatisticallyConvergentTo.mono_order {α β : ℝ} {x : ℕ → X} {a : X}
    (_hα : 0 < α) (hαβ : α ≤ β) (hx : IsOrderStatisticallyConvergentTo α x a) :
    IsOrderStatisticallyConvergentTo β x a := by
  rw [isOrderStatisticallyConvergentTo_iff_prefixCardIcc] at hx ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hx ε hε)
    (Eventually.of_forall fun _ ↦ by positivity)
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ α ≤ (n : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hn1 hαβ
  have hpos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos (by linarith) α
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hpow

/-- Order monotonicity of lacunary statistical convergence: `0 < α ≤ β` implies
`S_θ^α ⊆ S_θ^β`. -/
theorem IsLacunaryStatConvergentTo.mono_order {θ : LacunaryIndexSeq} {α β : ℝ} {x : ℕ → X}
    {a : X} (_hα : 0 < α) (hαβ : α ≤ β) (hx : IsLacunaryStatConvergentTo θ α x a) :
    IsLacunaryStatConvergentTo θ β x a := by
  rw [isLacunaryStatConvergentTo_iff] at hx ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hx ε hε)
    (Eventually.of_forall fun _ ↦ by positivity)
    ((eventually_ge_atTop 1).mono fun r hr ↦ lacunary_density_ratio_mono θ _ hαβ hr)

/-- Order monotonicity of strong Cesàro summability: `0 < α ≤ β` implies `w_p^α ⊆ w_p^β`. -/
theorem IsStrongCesaroSummableTo.mono_order {p α β : ℝ} {x : ℕ → X} {a : X}
    (_hα : 0 < α) (hαβ : α ≤ β) (hx : IsStrongCesaroSummableTo p α x a) :
    IsStrongCesaroSummableTo p β x a := by
  rw [isStrongCesaroSummableTo_iff] at hx ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
    (Eventually.of_forall fun _ ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ α ≤ (n : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hn1 hαβ
  have hpos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos (by linarith) α
  exact div_le_div_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _) hpos hpow

/-- Any two `S^β`-limits `a, b` of the same sequence (`0 < β ≤ 1`) satisfy `dist a b = 0`. -/
theorem IsOrderStatisticallyConvergentTo.dist_eq_zero {β : ℝ} {x : ℕ → X} {a b : X}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : IsOrderStatisticallyConvergentTo β x a)
    (hb : IsOrderStatisticallyConvergentTo β x b) :
    dist a b = 0 := by
  have ha1 : IsStatisticallyConvergentTo x a :=
    isOrderStatisticallyConvergentTo_one_iff.mp (ha.mono_order hβ0 hβ1)
  have hb1 : IsStatisticallyConvergentTo x b :=
    isOrderStatisticallyConvergentTo_one_iff.mp (hb.mono_order hβ0 hβ1)
  exact ha1.dist_eq_zero hb1

/-- Any two `S_θ^β`-limits `a, b` of the same sequence (`0 < β ≤ 1`) satisfy `dist a b = 0`. -/
theorem IsLacunaryStatConvergentTo.dist_eq_zero {θ : LacunaryIndexSeq} {β : ℝ} {x : ℕ → X}
    {a b : X} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : IsLacunaryStatConvergentTo θ β x a)
    (hb : IsLacunaryStatConvergentTo θ β x b) :
    dist a b = 0 := by
  by_contra hne
  have hpos : 0 < dist a b := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
  let ε : ℝ := dist a b / 2
  have hε : 0 < ε := half_pos hpos
  have ha1 := (isLacunaryStatConvergentTo_iff.mp (ha.mono_order hβ0 hβ1)) ε hε
  have hb1 := (isLacunaryStatConvergentTo_iff.mp (hb.mono_order hβ0 hβ1)) ε hε
  have hsum : Tendsto (fun r : ℕ ↦
      (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) / (θ.blockLen r : ℝ) ^ (1 : ℝ) +
      (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) b} r : ℝ) / (θ.blockLen r : ℝ) ^ (1 : ℝ))
      atTop (𝓝 0) := by
    simpa only [add_zero] using ha1.add hb1
  have hcover : Set.univ ⊆ {k : ℕ | ε ≤ dist (x k) a} ∪ {k : ℕ | ε ≤ dist (x k) b} := by
    intro k _
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have htri : dist a b < dist a b := by
      calc dist a b ≤ dist a (x k) + dist (x k) b := dist_triangle _ _ _
        _ = dist (x k) a + dist (x k) b := by rw [dist_comm a (x k)]
        _ < ε + ε := add_lt_add hnot.1 hnot.2
        _ = dist a b := add_halves _
    exact (lt_irrefl _ htri)
  have hge : ∀ r : ℕ, 1 ≤ r →
      (1 : ℝ) ≤ (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) /
          (θ.blockLen r : ℝ) ^ (1 : ℝ) +
        (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) b} r : ℝ) /
          (θ.blockLen r : ℝ) ^ (1 : ℝ) := fun r hr ↦ by
    have hlen : (0 : ℝ) < (θ.blockLen r : ℝ) := Nat.cast_pos.mpr (θ.blockLen_pos hr)
    have hcnt : θ.blockLen r ≤
        lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r +
          lacunaryCount θ {k : ℕ | ε ≤ dist (x k) b} r := by
      calc θ.blockLen r = lacunaryCount θ Set.univ r := (lacunaryCount_univ θ r).symm
        _ ≤ lacunaryCount θ ({k : ℕ | ε ≤ dist (x k) a} ∪ {k : ℕ | ε ≤ dist (x k) b}) r :=
            lacunaryCount_mono_set θ hcover r
        _ ≤ _ := lacunaryCount_union_le θ _ _ r
    have hcntR : (θ.blockLen r : ℝ) ≤
        (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) a} r : ℝ) +
          (lacunaryCount θ {k : ℕ | ε ≤ dist (x k) b} r : ℝ) := by
      exact_mod_cast hcnt
    rw [Real.rpow_one, ← add_div, le_div_iff₀ hlen, one_mul]
    exact hcntR
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto hsum ((eventually_ge_atTop 1).mono hge)
  linarith

private lemma rpow_add_le_two_rpow_mul {p u v : ℝ} (hp : 0 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ p ≤ 2 ^ p * (u ^ p + v ^ p) := by
  have hle : u + v ≤ 2 * max u v := by
    linarith [le_max_left u v, le_max_right u v]
  calc (u + v) ^ p ≤ (2 * max u v) ^ p :=
        Real.rpow_le_rpow (add_nonneg hu hv) hle hp.le
    _ = 2 ^ p * (max u v) ^ p := Real.mul_rpow zero_le_two (le_max_of_le_left hu)
    _ ≤ 2 ^ p * (u ^ p + v ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p)
        rcases le_total u v with huv | hvu
        · rw [max_eq_right huv]
          exact le_add_of_nonneg_left (Real.rpow_nonneg hu p)
        · rw [max_eq_left hvu]
          exact le_add_of_nonneg_right (Real.rpow_nonneg hv p)

/-- Any two `w_p^β`-limits `a, b` of the same sequence (`0 < p`, `0 < β ≤ 1`) satisfy
`dist a b = 0`. -/
theorem IsStrongCesaroSummableTo.dist_eq_zero {p β : ℝ} {x : ℕ → X} {a b : X}
    (hp : 0 < p) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : IsStrongCesaroSummableTo p β x a)
    (hb : IsStrongCesaroSummableTo p β x b) :
    dist a b = 0 := by
  have ha1 := isStrongCesaroSummableTo_iff.mp (ha.mono_order hβ0 hβ1)
  have hb1 := isStrongCesaroSummableTo_iff.mp (hb.mono_order hβ0 hβ1)
  have hsum : Tendsto (fun n : ℕ ↦ 2 ^ p *
      ((∑ k ∈ Finset.Ioc 0 n, dist (x k) a ^ p) / (n : ℝ) ^ (1 : ℝ) +
       (∑ k ∈ Finset.Ioc 0 n, dist (x k) b ^ p) / (n : ℝ) ^ (1 : ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (ha1.add hb1).const_mul (2 ^ p)
  have hle : dist a b ^ p ≤ 0 := by
    refine ge_of_tendsto hsum ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Real.rpow_one, ← add_div, ← Finset.sum_add_distrib]
    have hpt : ∀ k ∈ Finset.Ioc 0 n,
        dist a b ^ p ≤ 2 ^ p * (dist (x k) a ^ p + dist (x k) b ^ p) := fun k _ ↦ by
      have htri : dist a b ≤ dist (x k) a + dist (x k) b := by
        simpa only [dist_comm a (x k)] using dist_triangle a (x k) b
      exact (Real.rpow_le_rpow dist_nonneg htri hp.le).trans
        (rpow_add_le_two_rpow_mul hp dist_nonneg dist_nonneg)
    have hsum_le :
        ((Finset.Ioc 0 n).card : ℝ) * dist a b ^ p ≤
          2 ^ p * ∑ k ∈ Finset.Ioc 0 n, (dist (x k) a ^ p + dist (x k) b ^ p) := by
      calc ((Finset.Ioc 0 n).card : ℝ) * dist a b ^ p
          = ∑ _ ∈ Finset.Ioc 0 n, dist a b ^ p := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ioc 0 n, 2 ^ p * (dist (x k) a ^ p + dist (x k) b ^ p) :=
            Finset.sum_le_sum hpt
        _ = 2 ^ p * ∑ k ∈ Finset.Ioc 0 n, (dist (x k) a ^ p + dist (x k) b ^ p) := by
            rw [Finset.mul_sum]
    have hcard : ((Finset.Ioc 0 n).card : ℝ) = (n : ℝ) := by
      rw [Nat.card_Ioc, Nat.sub_zero]
    rw [hcard] at hsum_le
    rw [← mul_div_assoc, le_div_iff₀ hnpos]
    linarith
  have hpow0 : dist a b ^ p = 0 := le_antisymm hle (Real.rpow_nonneg dist_nonneg p)
  exact (Real.rpow_eq_zero dist_nonneg hp.ne').mp hpow0

/-- Any two `N_θ^β(p)`-limits `a, b` of the same sequence (`0 < p`, `0 < β ≤ 1`) satisfy
`dist a b = 0`. -/
theorem IsStrongLacunarySummableTo.dist_eq_zero {θ : LacunaryIndexSeq} {p β : ℝ} {x : ℕ → X}
    {a b : X} (hp : 0 < p) (_hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ha : IsStrongLacunarySummableTo θ p β x a) (hb : IsStrongLacunarySummableTo θ p β x b) :
    dist a b = 0 := by
  have ha' := isStrongLacunarySummableTo_iff.mp ha
  have hb' := isStrongLacunarySummableTo_iff.mp hb
  have hsum : Tendsto (fun r : ℕ ↦ 2 ^ p *
      ((∑ k ∈ θ.block r, dist (x k) a ^ p) / (θ.blockLen r : ℝ) ^ β +
       (∑ k ∈ θ.block r, dist (x k) b ^ p) / (θ.blockLen r : ℝ) ^ β)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (ha'.add hb').const_mul (2 ^ p)
  have hle : dist a b ^ p ≤ 0 := by
    refine ge_of_tendsto hsum ((eventually_ge_atTop 1).mono fun r hr ↦ ?_)
    have hlen1 : (1 : ℝ) ≤ (θ.blockLen r : ℝ) := by exact_mod_cast θ.blockLen_pos hr
    have hpow_le : (θ.blockLen r : ℝ) ^ β ≤ (θ.blockLen r : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlen1 hβ1
    have hpow_pos : 0 < (θ.blockLen r : ℝ) ^ β := Real.rpow_pos_of_pos (by linarith) β
    rw [← add_div, ← Finset.sum_add_distrib]
    have hpt : ∀ k ∈ θ.block r,
        dist a b ^ p ≤ 2 ^ p * (dist (x k) a ^ p + dist (x k) b ^ p) := fun k _ ↦ by
      have htri : dist a b ≤ dist (x k) a + dist (x k) b := by
        simpa only [dist_comm a (x k)] using dist_triangle a (x k) b
      exact (Real.rpow_le_rpow dist_nonneg htri hp.le).trans
        (rpow_add_le_two_rpow_mul hp dist_nonneg dist_nonneg)
    have hsum_le :
        (θ.blockLen r : ℝ) * dist a b ^ p ≤
          2 ^ p * ∑ k ∈ θ.block r, (dist (x k) a ^ p + dist (x k) b ^ p) := by
      calc (θ.blockLen r : ℝ) * dist a b ^ p
          = ∑ _ ∈ θ.block r, dist a b ^ p := by
            rw [Finset.sum_const, nsmul_eq_mul, θ.card_block r]
        _ ≤ ∑ k ∈ θ.block r, 2 ^ p * (dist (x k) a ^ p + dist (x k) b ^ p) :=
            Finset.sum_le_sum hpt
        _ = 2 ^ p * ∑ k ∈ θ.block r, (dist (x k) a ^ p + dist (x k) b ^ p) := by
            rw [Finset.mul_sum]
    have hdiv :
        dist a b ^ p ≤ ((θ.blockLen r : ℝ) * dist a b ^ p) / (θ.blockLen r : ℝ) ^ β := by
      rw [le_div_iff₀ hpow_pos, mul_comm (dist a b ^ p)]
      exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (dist_nonneg (x := a) (y := b)) p)
    refine hdiv.trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsum_le hpow_pos.le
  have hpow0 : dist a b ^ p = 0 := le_antisymm hle (Real.rpow_nonneg dist_nonneg p)
  exact (Real.rpow_eq_zero dist_nonneg hp.ne').mp hpow0

/-- Failure of limit uniqueness for `β > 1`: for any `a, b : X`, the alternating sequence
`k ↦ if Even k then a else b` converges lacunary statistically of order `β` to both `a` and `b`.
-/
theorem isLacunaryStatConvergentTo_alternating (θ : LacunaryIndexSeq) {β : ℝ} (hβ : 1 < β)
    (a b : X) :
    IsLacunaryStatConvergentTo θ β (fun k ↦ if Even k then a else b) a ∧
      IsLacunaryStatConvergentTo θ β (fun k ↦ if Even k then a else b) b := by
  have hlim : ∀ (y : ℕ → X) (c : X), IsLacunaryStatConvergentTo θ β y c := by
    intro y c
    rw [isLacunaryStatConvergentTo_iff]
    intro ε _
    have hneg : Tendsto (fun r : ℕ ↦ (θ.blockLen r : ℝ) ^ (-(β - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).comp θ.tendsto_blockLen_real
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hneg
      (Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_ge_atTop 1).mono fun r hr ↦ ?_)
    have hpos : (0 : ℝ) < (θ.blockLen r : ℝ) := Nat.cast_pos.mpr (θ.blockLen_pos hr)
    have hcnt : (lacunaryCount θ {k : ℕ | ε ≤ dist (y k) c} r : ℝ) ≤ (θ.blockLen r : ℝ) := by
      exact_mod_cast lacunaryCount_le_blockLen θ _ r
    have hpow_eq : (θ.blockLen r : ℝ) / (θ.blockLen r : ℝ) ^ β =
        (θ.blockLen r : ℝ) ^ (-(β - 1)) := by
      have h1 : (θ.blockLen r : ℝ) = (θ.blockLen r : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      conv_lhs => lhs; rw [h1]
      rw [← Real.rpow_sub hpos, show (1 : ℝ) - β = -(β - 1) by ring]
    calc (lacunaryCount θ {k : ℕ | ε ≤ dist (y k) c} r : ℝ) / (θ.blockLen r : ℝ) ^ β
        ≤ (θ.blockLen r : ℝ) / (θ.blockLen r : ℝ) ^ β :=
          div_le_div_of_nonneg_right hcnt (Real.rpow_nonneg hpos.le β)
      _ = (θ.blockLen r : ℝ) ^ (-(β - 1)) := hpow_eq
  exact ⟨hlim _ a, hlim _ b⟩

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- Uniqueness of the `S^β`-limit in any metric space for `0 < β ≤ 1`. -/
theorem IsOrderStatisticallyConvergentTo.unique {β : ℝ} {x : ℕ → X} {a b : X}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : IsOrderStatisticallyConvergentTo β x a)
    (hb : IsOrderStatisticallyConvergentTo β x b) : a = b :=
  _root_.dist_eq_zero.mp (ha.dist_eq_zero hβ0 hβ1 hb)

/-- Uniqueness of the `S_θ^β`-limit in any metric space for `0 < β ≤ 1`. -/
theorem IsLacunaryStatConvergentTo.unique {θ : LacunaryIndexSeq} {β : ℝ} {x : ℕ → X} {a b : X}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : IsLacunaryStatConvergentTo θ β x a)
    (hb : IsLacunaryStatConvergentTo θ β x b) : a = b :=
  _root_.dist_eq_zero.mp (ha.dist_eq_zero hβ0 hβ1 hb)

/-- Uniqueness of the `w_p^β`-limit in any metric space for `0 < p` and `0 < β ≤ 1`. -/
theorem IsStrongCesaroSummableTo.unique {p β : ℝ} {x : ℕ → X} {a b : X}
    (hp : 0 < p) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : IsStrongCesaroSummableTo p β x a)
    (hb : IsStrongCesaroSummableTo p β x b) : a = b :=
  _root_.dist_eq_zero.mp (ha.dist_eq_zero hp hβ0 hβ1 hb)

/-- Uniqueness of the `N_θ^β(p)`-limit in any metric space for `0 < p` and `0 < β ≤ 1`. -/
theorem IsStrongLacunarySummableTo.unique {θ : LacunaryIndexSeq} {p β : ℝ} {x : ℕ → X}
    {a b : X} (hp : 0 < p) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ha : IsStrongLacunarySummableTo θ p β x a) (hb : IsStrongLacunarySummableTo θ p β x b) :
    a = b :=
  _root_.dist_eq_zero.mp (ha.dist_eq_zero hp hβ0 hβ1 hb)

end Metric

/-! ### `EReal` `liminf`/`limsup` bridge characterizations -/

/-- Characterization of `(c : EReal) < Filter.liminf (fun r ↦ (u r : EReal)) Filter.atTop` for
real-valued sequences `u : ℕ → ℝ`. -/
theorem liminf_coe_gt_iff {u : ℕ → ℝ} {c : ℝ} :
    (c : EReal) < _root_.Filter.liminf (fun r ↦ (u r : EReal)) _root_.Filter.atTop ↔
      ∃ δ > 0, ∀ᶠ r in _root_.Filter.atTop, c + δ ≤ u r := by
  constructor
  · intro hlt
    rw [_root_.Filter.liminf_eq] at hlt
    obtain ⟨b, hb, hcb⟩ := exists_lt_of_lt_csSup
      (s := {a : EReal | ∀ᶠ r in _root_.Filter.atTop, a ≤ (u r : EReal)})
      ⟨⊥, Eventually.of_forall fun _ ↦ bot_le⟩ hlt
    cases b using EReal.rec with
    | bot => exact absurd hcb (not_lt_of_ge bot_le)
    | top =>
      obtain ⟨r, hr⟩ := hb.exists
      exact absurd (lt_of_lt_of_le (EReal.coe_lt_top (u r)) hr) (lt_irrefl _)
    | coe y =>
      have hcy : c < y := EReal.coe_lt_coe_iff.mp hcb
      refine ⟨y - c, sub_pos.mpr hcy, hb.mono fun r hr ↦ ?_⟩
      simpa only [add_sub_cancel] using EReal.coe_le_coe_iff.mp hr
  · rintro ⟨δ, hδ, hev⟩
    have hle :
        ((c + δ : ℝ) : EReal) ≤
          _root_.Filter.liminf (fun r ↦ (u r : EReal)) _root_.Filter.atTop :=
      _root_.Filter.le_liminf_of_le (by isBoundedDefault)
        (hev.mono fun r hr ↦ EReal.coe_le_coe hr)
    exact lt_of_lt_of_le (EReal.coe_lt_coe (lt_add_of_pos_right c hδ)) hle

/-- Characterization of `(0 : EReal) < Filter.liminf (fun r ↦ (u r : EReal)) Filter.atTop` for
real-valued sequences `u : ℕ → ℝ`. -/
theorem liminf_coe_pos_iff {u : ℕ → ℝ} :
    (0 : EReal) < _root_.Filter.liminf (fun r ↦ (u r : EReal)) _root_.Filter.atTop ↔
      ∃ c > 0, ∀ᶠ r in _root_.Filter.atTop, c ≤ u r := by
  simpa only [EReal.coe_zero, zero_add] using (liminf_coe_gt_iff (u := u) (c := 0))

/-- Characterization of `Filter.limsup (fun r ↦ (u r : EReal)) Filter.atTop < ⊤` for
real-valued sequences `u : ℕ → ℝ`. -/
theorem limsup_coe_lt_top_iff {u : ℕ → ℝ} :
    _root_.Filter.limsup (fun r ↦ (u r : EReal)) _root_.Filter.atTop < ⊤ ↔
      ∃ M : ℝ, ∀ᶠ r in _root_.Filter.atTop, u r ≤ M := by
  constructor
  · intro hlt
    rw [_root_.Filter.limsup_eq] at hlt
    obtain ⟨b, hb, hbt⟩ := exists_lt_of_csInf_lt
      (s := {a : EReal | ∀ᶠ r in _root_.Filter.atTop, (u r : EReal) ≤ a})
      ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩ hlt
    cases b using EReal.rec with
    | top => exact absurd hbt (lt_irrefl _)
    | bot =>
      obtain ⟨r, hr⟩ := hb.exists
      exact absurd (lt_of_lt_of_le (EReal.bot_lt_coe (u r)) hr) (lt_irrefl _)
    | coe M =>
      exact ⟨M, hb.mono fun r hr ↦ EReal.coe_le_coe_iff.mp hr⟩
  · rintro ⟨M, hev⟩
    have hle :
        _root_.Filter.limsup (fun r ↦ (u r : EReal)) _root_.Filter.atTop ≤ (M : EReal) :=
      _root_.Filter.limsup_le_of_le (by isBoundedDefault)
        (hev.mono fun r hr ↦ EReal.coe_le_coe hr)
    exact lt_of_le_of_lt hle (EReal.coe_lt_top M)

end Filter

end PaperLib
