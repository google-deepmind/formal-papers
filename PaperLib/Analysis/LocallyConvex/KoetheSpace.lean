/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Basic
public import PaperLib.Analysis.LocallyConvex.SCBS
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.PSeries

/-!
# Solid Banach Sequence Spaces, Köthe Matrices, and General $\ell$-Köthe Echelon Spaces

Solid Banach sequence spaces (`IsSolidBanachSequenceSpace`), Köthe matrices (`IsKoetheMatrix`,
`IsPositiveKoetheMatrix`), the Grothendieck–Pietsch condition (`IsGrothendieckPietsch`), general
$\ell$-Köthe Fréchet echelon spaces `KoetheSpace 𝕜 L a` ($\lambda^\ell(A)$), the canonical bridge
`KoetheSpace.equivKotheSeqSpaceLp` to `KotheSeqSpace`, and the Abdeljawad–Yurdakul theorem
(`KoetheSpace.hasSCBS`).

## Main declarations

- `IsSolidBanachSequenceSpace`, `IsSolidBanachSequenceSpace.single`,
  `IsSolidBanachSequenceSpace.norm_apply_mul_norm_single_le`,
  `IsSolidBanachSequenceSpace.evalCLM`, `IsSolidBanachSequenceSpace.restrict`,
  `lp.instIsSolidBanachSequenceSpace`, `isSolidBanachSequenceSpace_lp_one`
- `IsKoetheMatrix`, `IsPositiveKoetheMatrix`, `IsGrothendieckPietsch`,
  `isGrothendieckPietsch_iff_summable_div`, `rapidlyDecreasingMatrix`, `constOneMatrix`,
  `isGrothendieckPietsch_rapidlyDecreasingMatrix`, `not_isGrothendieckPietsch_constOneMatrix`
- `KoetheSpace`, `KoetheSpace.weightMap`, `KoetheSpace.seminorm`, `KoetheSpace.withSeminorms`,
  `KoetheSpace.monotone_seminorm`, `KoetheSpace.t2Space`, `KoetheSpace.completeSpace`,
  `KoetheSpace.isFrechetSpace`, `KoetheSpace.evalCLM`, `KoetheSpace.single`,
  `KoetheSpace.restrict`, `KoetheSpace.denseRange_weightMap_lp`
- `KoetheSpace.equivKotheSeqSpaceLp`, `KoetheSpace.equivKotheSeqSpaceLpOfReal`,
  `KoetheSpace.equivKotheSeqSpaceLpOne`: canonical topological linear isomorphisms bridging
  `KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a` and `KotheSeqSpace 𝕜 a p.toReal` for `1 ≤ p < ∞`.
- `KoetheSpace.hasSCBS`, `KoetheSpace.isFrechetSpace_and_hasSCBS_rapidlyDecreasing`
-/

public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### Solid Banach sequence spaces -/

section SolidBanachSequenceSpace

/-- A Banach space `L` of scalar sequences `ℕ → 𝕜` (via `CoeFun`) is a **solid Banach
sequence space** over `[RCLike 𝕜]` if coordinate evaluation is `𝕜`-linear and separates
points, `L` is closed under coordinatewise domination with monotone norm (`solid`), and `L`
contains each coordinate unit vector `eₙ` with positive norm (`exists_single`). -/
class IsSolidBanachSequenceSpace (𝕜 L : Type*) [RCLike 𝕜]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L] [CompleteSpace L]
    [CoeFun L (fun _ ↦ ℕ → 𝕜)] : Prop where
  /-- Sequences in `L` are determined by their coordinates. -/
  ext : ∀ x y : L, (∀ n : ℕ, x n = y n) → x = y
  /-- Addition in `L` is coordinatewise. -/
  coe_add : ∀ x y : L, ∀ n : ℕ, (x + y) n = x n + y n
  /-- Scalar multiplication in `L` is coordinatewise. -/
  coe_smul : ∀ (c : 𝕜) (x : L) (n : ℕ), (c • x) n = c * x n
  /-- Coordinatewise domination keeps sequences in `L` without increasing norm. -/
  solid : ∀ (x : L) (y : ℕ → 𝕜), (∀ n, ‖y n‖ ≤ ‖x n‖) →
    ∃ z : L, (∀ n, z n = y n) ∧ ‖z‖ ≤ ‖x‖
  /-- For every index `n`, `L` contains a nonzero unit coordinate vector supported at `n`. -/
  exists_single : ∀ n : ℕ, ∃ e : L,
    e n = 1 ∧ (∀ m, m ≠ n → e m = 0) ∧ 0 < ‖e‖

namespace IsSolidBanachSequenceSpace

section BasicAPI

variable {𝕜 L : Type*} [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
  [CompleteSpace L] [CoeFun L (fun _ ↦ ℕ → 𝕜)] [IsSolidBanachSequenceSpace 𝕜 L]

@[simp, grind =] theorem coe_zero (n : ℕ) : (0 : L) n = 0 := by
  rw [← zero_smul 𝕜 (0 : L), coe_smul (𝕜 := 𝕜), zero_mul]

@[simp, grind =] theorem coe_neg (x : L) (n : ℕ) : (-x) n = -x n := by
  rw [← neg_one_smul 𝕜 x, coe_smul (𝕜 := 𝕜), neg_one_mul]

@[simp, grind =] theorem coe_sub (x y : L) (n : ℕ) : (x - y) n = x n - y n := by
  rw [sub_eq_add_neg, coe_add (𝕜 := 𝕜), coe_neg (𝕜 := 𝕜), sub_eq_add_neg]

@[simp, grind =] theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → L) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coe_zero (𝕜 := 𝕜)]
  | insert i s his ih => simp [his, coe_add (𝕜 := 𝕜), ih]

variable (𝕜 L) in
/-- The canonical `n`-th coordinate unit vector in a solid Banach sequence space `L`. -/
noncomputable def single (n : ℕ) : L := (exists_single (𝕜 := 𝕜) (L := L) n).choose

private theorem single_spec (n : ℕ) :
    (single 𝕜 L n) n = 1 ∧ (∀ m, m ≠ n → (single 𝕜 L n) m = 0) ∧
      0 < ‖single 𝕜 L n‖ :=
  (exists_single (𝕜 := 𝕜) (L := L) n).choose_spec

@[simp, grind =] theorem single_apply_self (n : ℕ) : (single 𝕜 L n) n = 1 :=
  (single_spec (𝕜 := 𝕜) (L := L) n).1

theorem single_apply_ne {m n : ℕ} (hmn : m ≠ n) : (single 𝕜 L n) m = 0 :=
  (single_spec (𝕜 := 𝕜) (L := L) n).2.1 m hmn

theorem norm_single_pos (n : ℕ) : 0 < ‖single 𝕜 L n‖ :=
  (single_spec (𝕜 := 𝕜) (L := L) n).2.2

theorem norm_single_ne_zero (n : ℕ) : ‖single 𝕜 L n‖ ≠ 0 :=
  (norm_single_pos (𝕜 := 𝕜) (L := L) n).ne'

@[simp] theorem single_apply (m n : ℕ) [Decidable (m = n)] :
    (single 𝕜 L n) m = if m = n then 1 else 0 := by
  split_ifs with h
  · subst h; exact single_apply_self m
  · exact single_apply_ne h

/-- Coordinate evaluation bound `‖x n‖ * ‖single 𝕜 L n‖ ≤ ‖x‖` in any solid Banach
sequence space `L`. -/
theorem norm_apply_mul_norm_single_le (x : L) (n : ℕ) :
    ‖x n‖ * ‖single 𝕜 L n‖ ≤ ‖x‖ := by
  classical
  obtain ⟨z, hz, hz_norm⟩ := solid x (fun m ↦ if m = n then x n else 0) fun m ↦ by
    split_ifs with hm <;> [subst hm; skip] <;> simp
  have hzx : z = x n • single 𝕜 L n := ext (𝕜 := 𝕜) z _ fun m ↦ by
    rw [hz m, coe_smul (𝕜 := 𝕜), single_apply]; split_ifs <;> simp
  simpa only [hzx, norm_smul] using hz_norm

variable (𝕜 L) in
/-- Coordinate evaluation at `n` as a `𝕜`-linear map on `L`. -/
@[expose]
def evalLM (n : ℕ) : L →ₗ[𝕜] 𝕜 where
  toFun x := x n
  map_add' x y := coe_add (𝕜 := 𝕜) x y n
  map_smul' c x := by simp [coe_smul (𝕜 := 𝕜)]

@[simp, grind =] theorem evalLM_apply (n : ℕ) (x : L) : evalLM 𝕜 L n x = x n := rfl

variable (𝕜 L) in
/-- Coordinate evaluation at `n` as a continuous `𝕜`-linear map `L →L[𝕜] 𝕜`. -/
@[expose]
noncomputable def evalCLM (n : ℕ) : L →L[𝕜] 𝕜 :=
  (evalLM 𝕜 L n).mkContinuous ‖single 𝕜 L n‖⁻¹ fun x ↦ by
    rw [evalLM_apply, inv_mul_eq_div, le_div_iff₀ (norm_single_pos (𝕜 := 𝕜) (L := L) n)]
    exact norm_apply_mul_norm_single_le x n

@[simp, grind =] theorem evalCLM_apply (n : ℕ) (x : L) : evalCLM 𝕜 L n x = x n := rfl

theorem norm_evalCLM_le (n : ℕ) : ‖evalCLM 𝕜 L n‖ ≤ ‖single 𝕜 L n‖⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (norm_nonneg _)) _

variable (𝕜 L) in
/-- Coordinate cutoff projection onto a subset `S : Set ℕ` as a contractive continuous linear
operator `L →L[𝕜] L`. -/
noncomputable def restrict (S : Set ℕ) : L →L[𝕜] L :=
  let hsolid (x : L) := solid (𝕜 := 𝕜) x (S.indicator fun n ↦ x n) fun n ↦ by
    by_cases h : n ∈ S <;> simp [Set.indicator, h]
  ({ toFun := fun x ↦ (hsolid x).choose
     map_add' := fun x y ↦ ext (𝕜 := 𝕜) _ _ fun n ↦ by
       rw [(hsolid (x + y)).choose_spec.1 n, coe_add (𝕜 := 𝕜),
         (hsolid x).choose_spec.1 n, (hsolid y).choose_spec.1 n]
       by_cases h : n ∈ S <;> simp [Set.indicator, h, coe_add (𝕜 := 𝕜)]
     map_smul' := fun c x ↦ ext (𝕜 := 𝕜) _ _ fun n ↦ by
       rw [(hsolid (c • x)).choose_spec.1 n, RingHom.id_apply, coe_smul (𝕜 := 𝕜),
         (hsolid x).choose_spec.1 n]
       by_cases h : n ∈ S <;> simp [Set.indicator, h, coe_smul (𝕜 := 𝕜)] } :
    L →ₗ[𝕜] L).mkContinuous 1 fun x ↦ by simpa using (hsolid x).choose_spec.2

@[simp, grind =] theorem restrict_apply (S : Set ℕ) (x : L) (n : ℕ) [Decidable (n ∈ S)] :
    restrict 𝕜 L S x n = if n ∈ S then x n else 0 := by
  have h : ∀ m, ‖S.indicator (fun j ↦ x j) m‖ ≤ ‖x m‖ := fun m ↦ by
    by_cases hm : m ∈ S <;> simp [Set.indicator, hm]
  change (solid (𝕜 := 𝕜) x (S.indicator fun m ↦ x m) h).choose n = _
  rw [(solid (𝕜 := 𝕜) x (S.indicator fun m ↦ x m) h).choose_spec.1 n]
  by_cases hm : n ∈ S <;> simp [Set.indicator, hm]

theorem norm_restrict_apply_le (S : Set ℕ) (x : L) : ‖restrict 𝕜 L S x‖ ≤ ‖x‖ :=
  (solid (𝕜 := 𝕜) x (S.indicator fun m ↦ x m) fun m ↦ by
    by_cases h : m ∈ S <;> simp [Set.indicator, h]).choose_spec.2

theorem norm_restrict_le (S : Set ℕ) : ‖restrict 𝕜 L S‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa using norm_restrict_apply_le S x

theorem restrict_comp_restrict (S T : Set ℕ) :
    (restrict 𝕜 L S).comp (restrict 𝕜 L T) = restrict 𝕜 L (S ∩ T) := by
  classical
  ext1 x; refine ext (𝕜 := 𝕜) _ _ fun n ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, restrict_apply, Set.mem_inter_iff]
  split_ifs <;> tauto

theorem restrict_idem (S : Set ℕ) :
    (restrict 𝕜 L S).comp (restrict 𝕜 L S) = restrict 𝕜 L S := by
  simpa using restrict_comp_restrict (𝕜 := 𝕜) (L := L) S S

theorem restrict_add_compl (S : Set ℕ) :
    restrict 𝕜 L S + restrict 𝕜 L Sᶜ = ContinuousLinearMap.id 𝕜 L := by
  classical
  ext1 x; refine ext (𝕜 := 𝕜) _ _ fun n ↦ ?_
  simp only [FunLike.coe_add, Pi.add_apply, coe_add (𝕜 := 𝕜), restrict_apply,
    Set.mem_compl_iff, ContinuousLinearMap.id_apply]
  split_ifs <;> simp

theorem restrict_compl_comp_restrict (S : Set ℕ) :
    (restrict 𝕜 L Sᶜ).comp (restrict 𝕜 L S) = 0 := by
  classical
  ext1 x; refine ext (𝕜 := 𝕜) _ _ fun n ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, restrict_apply, Set.mem_compl_iff,
    FunLike.coe_zero, Pi.zero_apply, coe_zero (𝕜 := 𝕜)]
  split_ifs <;> tauto

end BasicAPI

end IsSolidBanachSequenceSpace

section LPInstance

/-- Every `lp (fun _ : ℕ ↦ 𝕜) p` with `1 ≤ p` is a canonical solid Banach sequence space
over `[RCLike 𝕜]`. -/
instance lp.instIsSolidBanachSequenceSpace {𝕜 : Type*} [RCLike 𝕜]
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    IsSolidBanachSequenceSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) where
  ext _ _ h := lp.ext (funext h)
  coe_add _ _ _ := rfl
  coe_smul _ _ _ := rfl
  solid x y hy :=
    ⟨⟨y, (lp.memℓp x).mono' hy⟩, fun _ ↦ rfl,
      lp.norm_mono (zero_lt_one.trans_le hp.elim).ne' hy⟩
  exists_single n := by
    refine ⟨lp.single p n (1 : 𝕜), lp.single_apply_self p n 1,
      fun m hm ↦ lp.single_apply_ne p n 1 hm, ?_⟩
    rw [lp.norm_single (zero_lt_one.trans_le hp.elim), norm_one]; exact one_pos

/-- Positive witness: `lp (fun _ : ℕ ↦ 𝕜) 1` is a nontrivial solid Banach sequence space. -/
theorem isSolidBanachSequenceSpace_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (lp (fun _ : ℕ ↦ 𝕜) 1) ∧
      IsSolidBanachSequenceSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := by
  refine ⟨⟨⟨lp.single (1 : ℝ≥0∞) 0 (1 : 𝕜), 0, fun h ↦ ?_⟩⟩, inferInstance⟩
  have h0 := congrArg (fun z : lp (fun _ : ℕ ↦ 𝕜) 1 ↦ z 0) h
  simp only [lp.single_apply, Pi.single_eq_same, FunLike.coe_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

end LPInstance

end SolidBanachSequenceSpace

/-! ### Köthe matrices and the Grothendieck–Pietsch condition -/

section KoetheMatrices

/-- A **Köthe matrix** on `ℕ` is a nonnegative matrix `a : ℕ → ℕ → ℝ` that is monotone
increasing in the second index (`a n k ≤ a n m` for `k ≤ m`) and strictly positive somewhere
in each row `n` (canonical specialization of `KotheSeqSpace.IsKotheMatrix` to `J = ℕ`). -/
@[expose]
def IsKoetheMatrix (a : ℕ → ℕ → ℝ) : Prop :=
  KotheSeqSpace.IsKotheMatrix a

@[simp, grind =] theorem isKoetheMatrix_iff {a : ℕ → ℕ → ℝ} :
    IsKoetheMatrix a ↔
      (∀ n k, 0 ≤ a n k) ∧ (∀ n {k m}, k ≤ m → a n k ≤ a n m) ∧
        (∀ n, ∃ k, 0 < a n k) := Iff.rfl

/-- Equivalence between `IsKoetheMatrix` and `KotheSeqSpace.IsKotheMatrix` on `ℕ`. -/
theorem isKoetheMatrix_iff_kotheSeqSpace {a : ℕ → ℕ → ℝ} :
    IsKoetheMatrix a ↔ KotheSeqSpace.IsKotheMatrix a := Iff.rfl

theorem IsKoetheMatrix.nonneg {a : ℕ → ℕ → ℝ} (ha : IsKoetheMatrix a) (n k : ℕ) :
    0 ≤ a n k := KotheSeqSpace.IsKotheMatrix.nonneg ha n k

theorem IsKoetheMatrix.monotone {a : ℕ → ℕ → ℝ} (ha : IsKoetheMatrix a) (n : ℕ)
    {k m : ℕ} (hkm : k ≤ m) : a n k ≤ a n m :=
  KotheSeqSpace.IsKotheMatrix.monotone ha n hkm

theorem IsKoetheMatrix.exists_pos {a : ℕ → ℕ → ℝ} (ha : IsKoetheMatrix a) (n : ℕ) :
    ∃ k : ℕ, 0 < a n k := KotheSeqSpace.IsKotheMatrix.exists_pos ha n

/-- A **positive Köthe matrix** on `ℕ` is a strictly positive matrix `a : ℕ → ℕ → ℝ`
that is monotone increasing in the second index. -/
@[expose]
def IsPositiveKoetheMatrix (a : ℕ → ℕ → ℝ) : Prop :=
  (∀ n k, 0 < a n k) ∧ (∀ n {k m}, k ≤ m → a n k ≤ a n m)

@[simp, grind =] theorem isPositiveKoetheMatrix_iff {a : ℕ → ℕ → ℝ} :
    IsPositiveKoetheMatrix a ↔
      (∀ n k, 0 < a n k) ∧ (∀ n {k m}, k ≤ m → a n k ≤ a n m) := Iff.rfl

theorem IsPositiveKoetheMatrix.pos {a : ℕ → ℕ → ℝ} (ha : IsPositiveKoetheMatrix a)
    (n k : ℕ) : 0 < a n k := ha.1 n k

theorem IsPositiveKoetheMatrix.monotone {a : ℕ → ℕ → ℝ} (ha : IsPositiveKoetheMatrix a)
    (n : ℕ) {k m : ℕ} (hkm : k ≤ m) : a n k ≤ a n m := ha.2 n hkm

/-- Every positive Köthe matrix is a Köthe matrix. -/
theorem IsPositiveKoetheMatrix.isKoetheMatrix {a : ℕ → ℕ → ℝ}
    (ha : IsPositiveKoetheMatrix a) : IsKoetheMatrix a :=
  ⟨fun n k ↦ (ha.pos n k).le, ha.monotone, fun n ↦ ⟨0, ha.pos n 0⟩⟩

/-- The **Grothendieck–Pietsch** condition for a Köthe matrix `a`: for every `k` there exists
`m ≥ k` and a summable nonnegative sequence `d : ℕ → ℝ` with `a n k ≤ d n * a n m` for all
`n` (avoiding division by zero when entries vanish). -/
@[expose]
def IsGrothendieckPietsch (a : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧
    ∃ d : ℕ → ℝ, (∀ n, 0 ≤ d n) ∧ Summable d ∧ ∀ n, a n k ≤ d n * a n m

@[simp, grind =] theorem isGrothendieckPietsch_iff {a : ℕ → ℕ → ℝ} :
    IsGrothendieckPietsch a ↔
      ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧
        ∃ d : ℕ → ℝ, (∀ n, 0 ≤ d n) ∧ Summable d ∧ ∀ n, a n k ≤ d n * a n m :=
  Iff.rfl

/-- For a matrix with strictly positive entries, the Grothendieck–Pietsch condition is
equivalent to summability of the quotients `a n k / a n m`. -/
theorem isGrothendieckPietsch_iff_summable_div {a : ℕ → ℕ → ℝ}
    (hpos : ∀ n k, 0 < a n k) :
    IsGrothendieckPietsch a ↔
      ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ Summable (fun n ↦ a n k / a n m) := by
  constructor
  · intro h k; obtain ⟨m, hkm, d, _, hd_sum, hle⟩ := h k
    exact ⟨m, hkm, hd_sum.of_nonneg_of_le
      (fun n ↦ div_nonneg (hpos n k).le (hpos n m).le)
      (fun n ↦ (div_le_iff₀ (hpos n m)).mpr (hle n))⟩
  · intro h k; obtain ⟨m, hkm, hsum⟩ := h k
    exact ⟨m, hkm, fun n ↦ a n k / a n m,
      fun n ↦ div_nonneg (hpos n k).le (hpos n m).le, hsum,
      fun n ↦ by rw [div_mul_cancel₀ _ (hpos n m).ne']⟩

/-- The rapidly decreasing power-series Köthe matrix `a_{n, k} = (n + 1)^k`, factored onto
`KotheSeqSpace.natRapidlyDecreasingMatrix`. -/
@[expose]
def rapidlyDecreasingMatrix : ℕ → ℕ → ℝ := KotheSeqSpace.natRapidlyDecreasingMatrix

@[simp, grind =] theorem rapidlyDecreasingMatrix_apply (n k : ℕ) :
    rapidlyDecreasingMatrix n k = ((n : ℝ) + 1) ^ k := rfl

/-- `rapidlyDecreasingMatrix` is a Köthe matrix. -/
theorem isKoetheMatrix_rapidlyDecreasingMatrix :
    IsKoetheMatrix rapidlyDecreasingMatrix :=
  KotheSeqSpace.isKotheMatrix_natRapidlyDecreasing

/-- `rapidlyDecreasingMatrix` is a positive Köthe matrix. -/
theorem isPositiveKoetheMatrix_rapidlyDecreasingMatrix :
    IsPositiveKoetheMatrix rapidlyDecreasingMatrix :=
  ⟨KotheSeqSpace.natRapidlyDecreasingMatrix_pos,
    isKoetheMatrix_rapidlyDecreasingMatrix.monotone⟩

/-- `rapidlyDecreasingMatrix` satisfies the Grothendieck–Pietsch condition (`m = k + 2`). -/
theorem isGrothendieckPietsch_rapidlyDecreasingMatrix :
    IsGrothendieckPietsch rapidlyDecreasingMatrix := by
  rw [isGrothendieckPietsch_iff_summable_div isPositiveKoetheMatrix_rapidlyDecreasingMatrix.pos]
  intro k; refine ⟨k + 2, Nat.le_add_right k 2, ?_⟩
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
    have h1 := Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num)
    rw [← summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1] at h1
    simpa only [Nat.cast_add, Nat.cast_one] using h1
  refine hsum.congr fun n ↦ ?_
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [rapidlyDecreasingMatrix_apply, pow_add]; field_simp [hn]

/-- The constant-one Köthe matrix `a_{n, k} = 1` defining `ℓ^p` itself, factored onto
`KotheSeqSpace.constOneMatrix ℕ`. -/
@[expose]
def constOneMatrix : ℕ → ℕ → ℝ := KotheSeqSpace.constOneMatrix ℕ

@[simp, grind =] theorem constOneMatrix_apply (n k : ℕ) : constOneMatrix n k = 1 := rfl

/-- `constOneMatrix` is a Köthe matrix. -/
theorem isKoetheMatrix_constOneMatrix : IsKoetheMatrix constOneMatrix :=
  KotheSeqSpace.isKotheMatrix_constOne ℕ

/-- `constOneMatrix` is a positive Köthe matrix. -/
theorem isPositiveKoetheMatrix_constOneMatrix : IsPositiveKoetheMatrix constOneMatrix :=
  ⟨fun _ _ ↦ one_pos, isKoetheMatrix_constOneMatrix.monotone⟩

/-- Negative witness: `constOneMatrix` fails the Grothendieck–Pietsch condition. -/
theorem not_isGrothendieckPietsch_constOneMatrix : ¬ IsGrothendieckPietsch constOneMatrix := by
  rw [isGrothendieckPietsch_iff_summable_div isPositiveKoetheMatrix_constOneMatrix.pos]
  intro h; obtain ⟨_, _, hsum⟩ := h 0
  simp only [constOneMatrix_apply, div_one, summable_const_iff] at hsum
  exact one_ne_zero hsum

end KoetheMatrices

/-! ### General $\ell$-Köthe echelon spaces -/

section KoetheSpaceDef

/-- The **$\ell$-Köthe echelon space** $\lambda^L(A)$ associated to a solid Banach sequence
space `L` over `[RCLike 𝕜]` and a matrix `a : ℕ → ℕ → ℝ`, of all scalar sequences
`x : ℕ → 𝕜` such that `n ↦ (a n k : 𝕜) * x n` lies in `L` for every `k : ℕ`. -/
@[ext]
structure KoetheSpace (𝕜 L : Type*) [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    [CompleteSpace L] [CoeFun L (fun _ ↦ ℕ → 𝕜)] (a : ℕ → ℕ → ℝ) where
  /-- The underlying scalar sequence `ℕ → 𝕜`. -/
  toFun : ℕ → 𝕜
  /-- For every `k : ℕ`, the weighted sequence `n ↦ (a n k : 𝕜) * toFun n` belongs to `L`. -/
  mem' : ∀ k : ℕ, ∃ y : L, ∀ n : ℕ, y n = (a n k : 𝕜) * toFun n

namespace KoetheSpace

section Algebra

variable {𝕜 L : Type*} [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
  [CompleteSpace L] [CoeFun L (fun _ ↦ ℕ → 𝕜)] {a : ℕ → ℕ → ℝ}

instance instCoeFun : CoeFun (KoetheSpace 𝕜 L a) (fun _ ↦ ℕ → 𝕜) :=
  ⟨KoetheSpace.toFun⟩

@[simp]
theorem coe_mk (f : ℕ → 𝕜)
    (hf : ∀ k : ℕ, ∃ y : L, ∀ n : ℕ, y n = (a n k : 𝕜) * f n) :
    ⇑(KoetheSpace.mk f hf : KoetheSpace 𝕜 L a) = f := rfl

theorem ext_of_forall {x y : KoetheSpace 𝕜 L a} (h : ∀ n : ℕ, x n = y n) : x = y :=
  KoetheSpace.ext (funext h)

variable [IsSolidBanachSequenceSpace 𝕜 L]

instance instZero : Zero (KoetheSpace 𝕜 L a) where
  zero := ⟨0, fun _ ↦
    ⟨0, fun n ↦ by simp [IsSolidBanachSequenceSpace.coe_zero (𝕜 := 𝕜)]⟩⟩

instance instInhabited : Inhabited (KoetheSpace 𝕜 L a) := ⟨0⟩

@[simp, grind =] theorem coe_zero (n : ℕ) : (0 : KoetheSpace 𝕜 L a) n = 0 := rfl

instance instAdd : Add (KoetheSpace 𝕜 L a) where
  add x y := ⟨x.toFun + y.toFun, fun k ↦
    let ⟨u, hu⟩ := x.mem' k; let ⟨v, hv⟩ := y.mem' k
    ⟨u + v, fun n ↦ by
      rw [IsSolidBanachSequenceSpace.coe_add (𝕜 := 𝕜), hu n, hv n]
      exact (mul_add _ _ _).symm⟩⟩

@[simp, grind =]
theorem coe_add (x y : KoetheSpace 𝕜 L a) (n : ℕ) : (x + y) n = x n + y n := rfl

instance instNeg : Neg (KoetheSpace 𝕜 L a) where
  neg x := ⟨-x.toFun, fun k ↦
    let ⟨u, hu⟩ := x.mem' k
    ⟨-u, fun n ↦ by
      rw [IsSolidBanachSequenceSpace.coe_neg (𝕜 := 𝕜), hu n]
      exact (mul_neg _ _).symm⟩⟩

@[simp, grind =] theorem coe_neg (x : KoetheSpace 𝕜 L a) (n : ℕ) : (-x) n = -x n := rfl

instance instSub : Sub (KoetheSpace 𝕜 L a) where
  sub x y := ⟨x.toFun - y.toFun, fun k ↦
    let ⟨u, hu⟩ := x.mem' k; let ⟨v, hv⟩ := y.mem' k
    ⟨u - v, fun n ↦ by
      rw [IsSolidBanachSequenceSpace.coe_sub (𝕜 := 𝕜), hu n, hv n]
      exact (mul_sub _ _ _).symm⟩⟩

@[simp, grind =]
theorem coe_sub (x y : KoetheSpace 𝕜 L a) (n : ℕ) : (x - y) n = x n - y n := rfl

instance instSMul {R : Type*} [Semiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜] :
    SMul R (KoetheSpace 𝕜 L a) where
  smul r x := ⟨fun n ↦ r • x.toFun n, fun k ↦
    let ⟨u, hu⟩ := x.mem' k
    ⟨(r • (1 : 𝕜)) • u, fun n ↦ by
      rw [IsSolidBanachSequenceSpace.coe_smul (𝕜 := 𝕜), hu n,
        mul_left_comm, smul_mul_assoc, one_mul]⟩⟩

@[simp, grind =]
theorem coe_smul {R : Type*} [Semiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜]
    (r : R) (x : KoetheSpace 𝕜 L a) (n : ℕ) :
    (r • x) n = r • x n := rfl

instance instAddCommGroup : AddCommGroup (KoetheSpace 𝕜 L a) :=
  Function.Injective.addCommGroup (fun x : KoetheSpace 𝕜 L a ↦ (x : ℕ → 𝕜))
    (fun _ _ h ↦ KoetheSpace.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =]
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → KoetheSpace 𝕜 L a) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coe_zero]
  | insert i s his ih => simp [his, coe_add, ih]

instance instModule {R : Type*} [Semiring R] [Module R 𝕜] [IsScalarTower R 𝕜 𝕜] :
    Module R (KoetheSpace 𝕜 L a) :=
  Function.Injective.module R
    { toFun := fun x : KoetheSpace 𝕜 L a ↦ (x : ℕ → 𝕜),
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ KoetheSpace.ext h) (fun _ _ ↦ rfl)

instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ 𝕜] [Module R₂ 𝕜] [IsScalarTower R₁ 𝕜 𝕜]
    [IsScalarTower R₂ 𝕜 𝕜] [IsScalarTower R₁ R₂ 𝕜] :
    IsScalarTower R₁ R₂ (KoetheSpace 𝕜 L a) where
  smul_assoc r₁ r₂ x := ext_of_forall fun n ↦ by simp [smul_assoc]

end Algebra

section WeightAndTopology

variable (𝕜 L : Type*) [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
  [CompleteSpace L] [CoeFun L (fun _ ↦ ℕ → 𝕜)] [IsSolidBanachSequenceSpace 𝕜 L]
  (a : ℕ → ℕ → ℝ)

/-- The canonical `𝕜`-linear weight map `KoetheSpace 𝕜 L a →ₗ[𝕜] L` at stage `k : ℕ`,
sending `x` to the unique element of `L` with coordinates `n ↦ (a n k : 𝕜) * x n`. -/
noncomputable def weightMapLM (k : ℕ) : KoetheSpace 𝕜 L a →ₗ[𝕜] L where
  toFun x := (x.mem' k).choose
  map_add' x y := IsSolidBanachSequenceSpace.ext (𝕜 := 𝕜) _ _ fun n ↦ by
    rw [IsSolidBanachSequenceSpace.coe_add (𝕜 := 𝕜), (x.mem' k).choose_spec n,
      (y.mem' k).choose_spec n, ((x + y).mem' k).choose_spec n, coe_add, mul_add]
  map_smul' c x := IsSolidBanachSequenceSpace.ext (𝕜 := 𝕜) _ _ fun n ↦ by
    rw [RingHom.id_apply, IsSolidBanachSequenceSpace.coe_smul (𝕜 := 𝕜),
      (x.mem' k).choose_spec n, ((c • x).mem' k).choose_spec n, coe_smul, smul_eq_mul,
      mul_left_comm]

@[simp, grind =] theorem weightMapLM_apply_coord (k : ℕ) (x : KoetheSpace 𝕜 L a) (n : ℕ) :
    weightMapLM 𝕜 L a k x n = (a n k : 𝕜) * x n := (x.mem' k).choose_spec n

/-- The canonical `𝕜`-linear embedding `KoetheSpace 𝕜 L a →ₗ[𝕜] (ℕ → L)` collecting
all weight maps `k ↦ weightMapLM 𝕜 L a k x`. -/
@[expose]
noncomputable def weightSeqLM : KoetheSpace 𝕜 L a →ₗ[𝕜] (ℕ → L) where
  toFun x k := weightMapLM 𝕜 L a k x
  map_add' x y := funext fun k ↦ (weightMapLM 𝕜 L a k).map_add x y
  map_smul' c x := funext fun k ↦ (weightMapLM 𝕜 L a k).map_smul c x

@[simp, grind =] theorem weightSeqLM_apply (x : KoetheSpace 𝕜 L a) (k : ℕ) :
    weightSeqLM 𝕜 L a x k = weightMapLM 𝕜 L a k x := rfl

/-- Uniform structure on `KoetheSpace 𝕜 L a` induced by `weightSeqLM 𝕜 L a`. -/
noncomputable instance instUniformSpace : UniformSpace (KoetheSpace 𝕜 L a) :=
  UniformSpace.comap (weightSeqLM 𝕜 L a) inferInstance

/-- `KoetheSpace 𝕜 L a` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (KoetheSpace 𝕜 L a) :=
  IsUniformAddGroup.comap (weightSeqLM 𝕜 L a).toAddMonoidHom

/-- The `k`-th seminorm on `KoetheSpace 𝕜 L a`, given by `‖weightMapLM 𝕜 L a k x‖`. -/
@[expose]
noncomputable def seminorm (k : ℕ) : Seminorm 𝕜 (KoetheSpace 𝕜 L a) :=
  (normSeminorm 𝕜 L).comp (weightMapLM 𝕜 L a k)

@[simp, grind =] theorem seminorm_apply (k : ℕ) (x : KoetheSpace 𝕜 L a) :
    seminorm 𝕜 L a k x = ‖weightMapLM 𝕜 L a k x‖ := rfl

/-- The topology of `KoetheSpace 𝕜 L a` is generated by `KoetheSpace.seminorm 𝕜 L a`. -/
theorem withSeminorms : WithSeminorms (seminorm 𝕜 L a) := by
  have hpi :=
    withSeminorms_pi (𝕜 := 𝕜) (E := fun _ : ℕ ↦ L) fun _ ↦ norm_withSeminorms 𝕜 L
  have hind := (weightSeqLM 𝕜 L a).withSeminorms_induced
    (hpi.congr_equiv (Equiv.sigmaPUnit ℕ).symm)
  convert hind using 1; ext k x; rfl

/-- Scalar multiplication by `𝕜` is continuous on `KoetheSpace 𝕜 L a`. -/
instance instContinuousSMul : ContinuousSMul 𝕜 (KoetheSpace 𝕜 L a) :=
  (withSeminorms 𝕜 L a).continuousSMul

/-- Scalar multiplication by `ℝ` is continuous on `KoetheSpace 𝕜 L a`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (KoetheSpace 𝕜 L a) :=
  IsScalarTower.continuousSMul 𝕜

/-- `KoetheSpace 𝕜 L a` is locally convex over `ℝ`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (KoetheSpace 𝕜 L a) :=
  (withSeminorms 𝕜 L a).toLocallyConvexSpace

/-- The canonical `k`-th weight map as a continuous `𝕜`-linear map
`KoetheSpace 𝕜 L a →L[𝕜] L`. -/
@[expose]
noncomputable def weightMap (k : ℕ) : KoetheSpace 𝕜 L a →L[𝕜] L where
  __ := weightMapLM 𝕜 L a k
  cont := (withSeminorms 𝕜 L a).continuous_normedSpace_rng L (weightMapLM 𝕜 L a k)
    ⟨{k}, 1, fun x ↦ by simp⟩

@[simp, grind =] theorem weightMap_apply_coord (k : ℕ) (x : KoetheSpace 𝕜 L a) (n : ℕ) :
    weightMap 𝕜 L a k x n = (a n k : 𝕜) * x n := weightMapLM_apply_coord 𝕜 L a k x n

@[simp, grind =] theorem toLinearMap_weightMap (k : ℕ) :
    (weightMap 𝕜 L a k : KoetheSpace 𝕜 L a →ₗ[𝕜] L) = weightMapLM 𝕜 L a k := rfl

theorem norm_weightMap_apply (k : ℕ) (x : KoetheSpace 𝕜 L a) :
    ‖weightMap 𝕜 L a k x‖ = seminorm 𝕜 L a k x := rfl

theorem isUniformInducing_weightSeqLM : IsUniformInducing (weightSeqLM 𝕜 L a) := ⟨rfl⟩

end WeightAndTopology

section Properties

variable (𝕜 L : Type*) [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
  [CompleteSpace L] [CoeFun L (fun _ ↦ ℕ → 𝕜)] [IsSolidBanachSequenceSpace 𝕜 L]
  {a : ℕ → ℕ → ℝ}

/-- For a Köthe matrix `a`, `KoetheSpace.seminorm 𝕜 L a` is monotone increasing in `k`. -/
theorem monotone_seminorm (ha : IsKoetheMatrix a) : Monotone (seminorm 𝕜 L a) := by
  intro k m hkm x
  have hle : ∀ n, ‖weightMapLM 𝕜 L a k x n‖ ≤
      ‖weightMapLM 𝕜 L a m x n‖ := fun n ↦ by
    rw [weightMapLM_apply_coord, weightMapLM_apply_coord, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (ha.nonneg n k),
      abs_of_nonneg (ha.nonneg n m)]
    exact ha.monotone n hkm
  obtain ⟨z, hz, hz_norm⟩ := IsSolidBanachSequenceSpace.solid (𝕜 := 𝕜)
    (weightMapLM 𝕜 L a m x) (fun n ↦ weightMapLM 𝕜 L a k x n) hle
  change ‖weightMapLM 𝕜 L a k x‖ ≤ ‖weightMapLM 𝕜 L a m x‖
  rw [← IsSolidBanachSequenceSpace.ext (𝕜 := 𝕜) z _ hz]; exact hz_norm

private theorem weightSeqLM_injective (ha : IsKoetheMatrix a) :
    Function.Injective (weightSeqLM 𝕜 L a) := by
  rw [injective_iff_map_eq_zero]
  intro x hx; refine ext_of_forall fun n ↦ ?_
  obtain ⟨k, hk⟩ := ha.exists_pos n
  have hcoord := congrArg (fun z : L ↦ z n) (congrFun hx k)
  rw [weightSeqLM_apply, weightMapLM_apply_coord, Pi.zero_apply,
    IsSolidBanachSequenceSpace.coe_zero (𝕜 := 𝕜)] at hcoord
  have hcast : (a n k : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hk.ne'
  simpa only [coe_zero] using (mul_eq_zero.mp hcoord).resolve_left hcast

/-- For every Köthe matrix `a`, `KoetheSpace 𝕜 L a` is Hausdorff (`T2Space`). -/
theorem t2Space (ha : IsKoetheMatrix a) : T2Space (KoetheSpace 𝕜 L a) :=
  Topology.IsEmbedding.t2Space
    ⟨(isUniformInducing_weightSeqLM 𝕜 L a).isInducing, weightSeqLM_injective 𝕜 L ha⟩

/-- For every Köthe matrix `a`, `KoetheSpace 𝕜 L a` is complete (`CompleteSpace`). -/
theorem completeSpace (ha : IsKoetheMatrix a) : CompleteSpace (KoetheSpace 𝕜 L a) := by
  have hrange : Set.range (weightSeqLM 𝕜 L a) =
      ⋂ (n : ℕ) (k₁ : ℕ) (k₂ : ℕ),
        { y : ℕ → L | (a n k₂ : 𝕜) * y k₁ n = (a n k₁ : 𝕜) * y k₂ n } := by
    ext y; simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩ n k₁ k₂
      change (a n k₂ : 𝕜) * weightMapLM 𝕜 L a k₁ x n =
        (a n k₁ : 𝕜) * weightMapLM 𝕜 L a k₂ x n
      rw [weightMapLM_apply_coord, weightMapLM_apply_coord]; ring
    · intro hy
      choose k₀ hk₀ using ha.exists_pos
      let x : ℕ → 𝕜 := fun n ↦ (a n (k₀ n) : 𝕜)⁻¹ * y (k₀ n) n
      have hrec : ∀ k n, (a n k : 𝕜) * x n = y k n := fun k n ↦ by
        have hpos : (a n (k₀ n) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hk₀ n).ne'
        calc (a n k : 𝕜) * x n
            = (a n (k₀ n) : 𝕜)⁻¹ * ((a n k : 𝕜) * y (k₀ n) n) := by simp only [x]; ring
          _ = (a n (k₀ n) : 𝕜)⁻¹ * ((a n (k₀ n) : 𝕜) * y k n) := by
                rw [← hy n k (k₀ n)]
          _ = y k n := inv_mul_cancel_left₀ hpos _
      have hx : ∀ k : ℕ, ∃ z : L, ∀ n : ℕ, z n = (a n k : 𝕜) * x n :=
        fun k ↦ ⟨y k, fun n ↦ (hrec k n).symm⟩
      refine ⟨⟨x, hx⟩, funext fun k ↦
        IsSolidBanachSequenceSpace.ext (𝕜 := 𝕜) _ _ fun n ↦ ?_⟩
      change weightMapLM 𝕜 L a k ⟨x, hx⟩ n = y k n
      rw [weightMapLM_apply_coord]; exact hrec k n
  have hclosed : IsClosed (Set.range (weightSeqLM 𝕜 L a)) := by
    rw [hrange]
    refine isClosed_iInter fun n ↦ isClosed_iInter fun k₁ ↦ isClosed_iInter fun k₂ ↦ ?_
    have hcont : ∀ k : ℕ, Continuous (fun y : ℕ → L ↦ y k n) := fun k ↦
      (IsSolidBanachSequenceSpace.evalCLM 𝕜 L n).continuous.comp (continuous_apply k)
    exact isClosed_eq (continuous_const.mul (hcont k₁)) (continuous_const.mul (hcont k₂))
  exact (completeSpace_iff_isComplete_range (isUniformInducing_weightSeqLM 𝕜 L a)).mpr
    hclosed.isComplete

/-- For every Köthe matrix `a`, `KoetheSpace 𝕜 L a` is a Fréchet space over `𝕜`. -/
theorem isFrechetSpace (ha : IsKoetheMatrix a) : IsFrechetSpace 𝕜 (KoetheSpace 𝕜 L a) :=
  have : T2Space (KoetheSpace 𝕜 L a) := t2Space 𝕜 L ha
  have : CompleteSpace (KoetheSpace 𝕜 L a) := completeSpace 𝕜 L ha
  IsFrechetSpace.of_withSeminorms (withSeminorms 𝕜 L a)

end Properties

section Coordinates

variable (𝕜 L : Type*) [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
  [CompleteSpace L] [CoeFun L (fun _ ↦ ℕ → 𝕜)] [IsSolidBanachSequenceSpace 𝕜 L]

/-- Coordinate evaluation `x ↦ x n` as a continuous linear functional
`KoetheSpace 𝕜 L a →L[𝕜] 𝕜` whenever `a` is a Köthe matrix. -/
noncomputable def evalCLM {a : ℕ → ℕ → ℝ} (ha : IsKoetheMatrix a) (n : ℕ) :
    KoetheSpace 𝕜 L a →L[𝕜] 𝕜 :=
  let k := (ha.exists_pos n).choose
  ((a n k : 𝕜)⁻¹ • IsSolidBanachSequenceSpace.evalCLM 𝕜 L n).comp (weightMap 𝕜 L a k)

@[simp, grind =] theorem evalCLM_apply {a : ℕ → ℕ → ℝ} (ha : IsKoetheMatrix a) (n : ℕ)
    (x : KoetheSpace 𝕜 L a) : evalCLM 𝕜 L ha n x = x n := by
  set k := (ha.exists_pos n).choose
  have hk : (a n k : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (ha.exists_pos n).choose_spec.ne'
  change (a n k : 𝕜)⁻¹ * weightMap 𝕜 L a k x n = x n
  rw [weightMap_apply_coord, inv_mul_cancel_left₀ hk]

/-- The canonical `n`-th coordinate unit vector in `KoetheSpace 𝕜 L a`. -/
noncomputable def single (a : ℕ → ℕ → ℝ) (n : ℕ) : KoetheSpace 𝕜 L a where
  toFun m := by classical exact if m = n then 1 else 0
  mem' k := ⟨(a n k : 𝕜) • IsSolidBanachSequenceSpace.single 𝕜 L n, fun m ↦ by
    classical
    rw [IsSolidBanachSequenceSpace.coe_smul (𝕜 := 𝕜),
      IsSolidBanachSequenceSpace.single_apply]
    split_ifs with hm <;> [subst hm; skip] <;> simp⟩

@[simp, grind =]
theorem single_apply_self (a : ℕ → ℕ → ℝ) (n : ℕ) : single 𝕜 L a n n = 1 := by
  classical simp [single]

theorem single_apply_ne (a : ℕ → ℕ → ℝ) {m n : ℕ} (hmn : m ≠ n) :
    single 𝕜 L a n m = 0 := by
  classical simp [single, hmn]

@[simp] theorem single_apply (a : ℕ → ℕ → ℝ) (m n : ℕ) [Decidable (m = n)] :
    single 𝕜 L a n m = if m = n then 1 else 0 := by
  split_ifs with h
  · subst h; exact single_apply_self 𝕜 L a m
  · exact single_apply_ne 𝕜 L a h

@[simp, grind =] theorem weightMap_single (a : ℕ → ℕ → ℝ) (k n : ℕ) :
    weightMap 𝕜 L a k (single 𝕜 L a n) =
      (a n k : 𝕜) • IsSolidBanachSequenceSpace.single 𝕜 L n := by
  refine IsSolidBanachSequenceSpace.ext (𝕜 := 𝕜) _ _ fun m ↦ ?_
  classical
  rw [weightMap_apply_coord, single_apply, IsSolidBanachSequenceSpace.coe_smul (𝕜 := 𝕜),
    IsSolidBanachSequenceSpace.single_apply]
  split_ifs with hm <;> [subst hm; skip] <;> simp

@[grind =] theorem seminorm_single (a : ℕ → ℕ → ℝ) (k n : ℕ) :
    seminorm 𝕜 L a k (single 𝕜 L a n) =
      |a n k| * ‖IsSolidBanachSequenceSpace.single 𝕜 L n‖ := by
  rw [← norm_weightMap_apply, weightMap_single, norm_smul, RCLike.norm_ofReal]

/-- Coordinate cutoff projection onto `S : Set ℕ` on `KoetheSpace 𝕜 L a`, as a continuous
`𝕜`-linear projection `KoetheSpace 𝕜 L a →L[𝕜] KoetheSpace 𝕜 L a`. -/
noncomputable def restrict (a : ℕ → ℕ → ℝ) (S : Set ℕ) :
    KoetheSpace 𝕜 L a →L[𝕜] KoetheSpace 𝕜 L a :=
  let f : KoetheSpace 𝕜 L a →ₗ[𝕜] KoetheSpace 𝕜 L a :=
    { toFun := fun x ↦
        { toFun := S.indicator fun n ↦ x n
          mem' := fun k ↦
            ⟨IsSolidBanachSequenceSpace.restrict 𝕜 L S (weightMap 𝕜 L a k x), fun n ↦ by
              classical
              rw [IsSolidBanachSequenceSpace.restrict_apply, weightMap_apply_coord]
              by_cases h : n ∈ S <;> simp [Set.indicator, h]⟩ }
      map_add' := fun x y ↦ ext_of_forall fun n ↦ by
        by_cases h : n ∈ S <;> simp [Set.indicator, h]
      map_smul' := fun c x ↦ ext_of_forall fun n ↦ by
        by_cases h : n ∈ S <;> simp [Set.indicator, h] }
  { __ := f
    cont := (withSeminorms 𝕜 L a).continuous_of_isBounded (withSeminorms 𝕜 L a) f fun k ↦
      ⟨{k}, 1, fun x ↦ by
        classical
        have hfx : weightMapLM 𝕜 L a k (f x) =
            IsSolidBanachSequenceSpace.restrict 𝕜 L S (weightMap 𝕜 L a k x) := by
          refine IsSolidBanachSequenceSpace.ext (𝕜 := 𝕜) _ _ fun n ↦ ?_
          rw [weightMapLM_apply_coord, IsSolidBanachSequenceSpace.restrict_apply,
            weightMap_apply_coord]
          change (a n k : 𝕜) * S.indicator (fun m ↦ x m) n = _
          by_cases h : n ∈ S <;> simp [Set.indicator, h]
        change ‖weightMapLM 𝕜 L a k (f x)‖ ≤
          ((1 : ℝ≥0) • ({k} : Finset ℕ).sup (seminorm 𝕜 L a)) x
        rw [hfx, Finset.sup_singleton, one_smul]
        exact IsSolidBanachSequenceSpace.norm_restrict_apply_le S (weightMap 𝕜 L a k x)⟩ }

@[simp, grind =]
theorem restrict_apply (a : ℕ → ℕ → ℝ) (S : Set ℕ) (x : KoetheSpace 𝕜 L a) (n : ℕ)
    [Decidable (n ∈ S)] : restrict 𝕜 L a S x n = if n ∈ S then x n else 0 := by
  change S.indicator (fun m ↦ x m) n = _
  by_cases h : n ∈ S <;> simp [Set.indicator, h]

theorem seminorm_restrict_le (a : ℕ → ℕ → ℝ) (S : Set ℕ) (k : ℕ)
    (x : KoetheSpace 𝕜 L a) :
    seminorm 𝕜 L a k (restrict 𝕜 L a S x) ≤ seminorm 𝕜 L a k x := by
  classical
  have hEq : weightMap 𝕜 L a k (restrict 𝕜 L a S x) =
      IsSolidBanachSequenceSpace.restrict 𝕜 L S (weightMap 𝕜 L a k x) := by
    refine IsSolidBanachSequenceSpace.ext (𝕜 := 𝕜) _ _ fun n ↦ ?_
    rw [weightMap_apply_coord, restrict_apply, IsSolidBanachSequenceSpace.restrict_apply,
      weightMap_apply_coord]
    split_ifs <;> simp
  rw [← norm_weightMap_apply, hEq]
  exact IsSolidBanachSequenceSpace.norm_restrict_apply_le S (weightMap 𝕜 L a k x)

theorem restrict_comp_restrict (a : ℕ → ℕ → ℝ) (S T : Set ℕ) :
    (restrict 𝕜 L a S).comp (restrict 𝕜 L a T) = restrict 𝕜 L a (S ∩ T) := by
  classical
  ext1 x; refine ext_of_forall fun n ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, restrict_apply, Set.mem_inter_iff]
  split_ifs <;> tauto

theorem restrict_idem (a : ℕ → ℕ → ℝ) (S : Set ℕ) :
    (restrict 𝕜 L a S).comp (restrict 𝕜 L a S) = restrict 𝕜 L a S := by
  simpa using restrict_comp_restrict 𝕜 L a S S

theorem restrict_add_compl (a : ℕ → ℕ → ℝ) (S : Set ℕ) :
    restrict 𝕜 L a S + restrict 𝕜 L a Sᶜ =
      ContinuousLinearMap.id 𝕜 (KoetheSpace 𝕜 L a) := by
  classical
  ext1 x; refine ext_of_forall fun n ↦ ?_
  simp only [FunLike.coe_add, Pi.add_apply, coe_add, restrict_apply,
    Set.mem_compl_iff, ContinuousLinearMap.id_apply]
  split_ifs <;> simp

theorem restrict_compl_comp_restrict (a : ℕ → ℕ → ℝ) (S : Set ℕ) :
    (restrict 𝕜 L a Sᶜ).comp (restrict 𝕜 L a S) = 0 := by
  classical
  ext1 x; refine ext_of_forall fun n ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, restrict_apply, Set.mem_compl_iff,
    FunLike.coe_zero, Pi.zero_apply, coe_zero]
  split_ifs <;> tauto

/-- For `1 ≤ p < ∞` and any matrix `a` with positive `k`-th column (`∀ n, 0 < a n k`),
`weightMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a k` has dense range in `ℓᵖ(ℕ, 𝕜)`. -/
theorem denseRange_weightMap_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a : ℕ → ℕ → ℝ} {k : ℕ} (hk : ∀ n, 0 < a n k) :
    DenseRange (weightMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a k) := by
  intro y
  refine mem_closure_of_tendsto (lp.hasSum_single hp y)
    (Filter.Eventually.of_forall fun s ↦ ?_)
  have hterm : ∀ n : ℕ, lp.single p n (y n) ∈
      Set.range (weightMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a k) := fun n ↦ by
    let c : 𝕜 := y n * (a n k : 𝕜)⁻¹
    refine ⟨c • single 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a n,
      IsSolidBanachSequenceSpace.ext (𝕜 := 𝕜) _ _ fun m ↦ ?_⟩
    rw [ContinuousLinearMap.map_smul, weightMap_single,
      IsSolidBanachSequenceSpace.coe_smul (𝕜 := 𝕜),
      IsSolidBanachSequenceSpace.coe_smul (𝕜 := 𝕜),
      IsSolidBanachSequenceSpace.single_apply]
    split_ifs with hm
    · subst hm
      have hne : (a m k : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hk m).ne'
      exact (by simp [c, inv_mul_cancel_right₀ hne] : c * ((a m k : 𝕜) * 1) = y m).trans
        (lp.single_apply_self (E := fun _ : ℕ ↦ 𝕜) p m (y m)).symm
    · exact (by simp : c * ((a n k : 𝕜) * 0) = 0).trans
        (lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) p n (y n) hm).symm
  induction s using Finset.induction_on with
  | empty => exact ⟨0, ContinuousLinearMap.map_zero _⟩
  | insert n s hns ih =>
    rw [Finset.sum_insert hns]
    obtain ⟨x₁, hx₁⟩ := hterm n; obtain ⟨x₂, hx₂⟩ := ih
    exact ⟨x₁ + x₂, by rw [ContinuousLinearMap.map_add, hx₁, hx₂]⟩

end Coordinates

section AbdeljawadYurdakul

variable {𝕜 L : Type*} [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
  [CompleteSpace L] [CoeFun L (fun _ ↦ ℕ → 𝕜)] [IsSolidBanachSequenceSpace 𝕜 L]

/-- **Abdeljawad–Yurdakul Theorem**: every $\ell$-Köthe echelon space `KoetheSpace 𝕜 L a`
associated to a Köthe matrix `a` over a solid Banach sequence space `L` has the SCBS property
(`HasSCBS 𝕜 (KoetheSpace 𝕜 L a)`). -/
theorem hasSCBS {a : ℕ → ℕ → ℝ} (ha : IsKoetheMatrix a) :
    HasSCBS 𝕜 (KoetheSpace 𝕜 L a) := by
  classical
  have : T2Space (KoetheSpace 𝕜 L a) := t2Space 𝕜 L ha
  have : CompleteSpace (KoetheSpace 𝕜 L a) := completeSpace 𝕜 L ha
  refine hasSCBS_of_withSeminorms_monotone (withSeminorms 𝕜 L a)
    (monotone_seminorm 𝕜 L ha) ?_
  intro Ω hΩ k₀ ε hε
  obtain ⟨M, hM_pos, hM⟩ : ∃ M : ℕ → ℝ,
      (∀ m, 0 < M m) ∧ ∀ m, ∀ x ∈ Ω, seminorm 𝕜 L a m x < M m := by
    choose M hM_pos hM using (withSeminorms 𝕜 L a).isVonNBounded_iff_seminorm_bounded.mp hΩ
    exact ⟨M, hM_pos, hM⟩
  let δ : ℕ → ℝ := fun m ↦ (ε / 2) * ((1 / 2 : ℝ) ^ (m + 1)) / M m
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ by positivity [hM_pos m]
  let Im : ℕ → Set ℕ := fun m ↦ { n : ℕ | δ m * a n m ≤ a n k₀ }
  let I : Set ℕ := ⋂ m : ℕ, Im m
  let P : KoetheSpace 𝕜 L a →L[𝕜] KoetheSpace 𝕜 L a := restrict 𝕜 L a I
  let Q : KoetheSpace 𝕜 L a →L[𝕜] KoetheSpace 𝕜 L a := restrict 𝕜 L a Iᶜ
  have hP_idem : IsIdempotentElem P := restrict_idem 𝕜 L a I
  have hPQ_add : P + Q = ContinuousLinearMap.id 𝕜 (KoetheSpace 𝕜 L a) :=
    restrict_add_compl 𝕜 L a I
  let B : Submodule 𝕜 (KoetheSpace 𝕜 L a) := P.range
  let F : Submodule 𝕜 (KoetheSpace 𝕜 L a) := P.ker
  have hBF : Submodule.IsTopCompl B F :=
    ContinuousLinearMap.IsIdempotentElem.isTopCompl hP_idem
  have hBc : CompleteSpace B := hBF.symm.isClosed'.completeSpace_coe
  have hBn : IsNormableSpace 𝕜 B := by
    let pB : SeminormFamily 𝕜 B ℕ := SeminormFamily.comp (seminorm 𝕜 L a) B.subtype
    have hpB : WithSeminorms pB :=
      Topology.IsInducing.subtypeVal.withSeminorms (withSeminorms 𝕜 L a)
    let p₀ : Seminorm 𝕜 B := pB k₀
    have hpB_bound : Seminorm.IsBounded (fun _ : Unit ↦ p₀) pB LinearMap.id := fun m ↦
      ⟨{()}, (δ m)⁻¹.toNNReal, fun b ↦ by
        simp only [Seminorm.comp_apply, LinearMap.id_apply, Finset.sup_singleton,
          FunLike.coe_smul, NNReal.smul_def]
        have hb_fix : P b.val = b.val := by
          obtain ⟨y, hy⟩ := b.property; rw [← hy]
          exact congrArg (fun f : KoetheSpace 𝕜 L a →L[𝕜] _ ↦ f y) hP_idem
        have hb_zero : ∀ n, n ∉ I → b.val n = 0 := fun n hn ↦ by
          have hn' := congrArg (fun z : KoetheSpace 𝕜 L a ↦ z n) hb_fix
          simpa only [P, restrict_apply, ite_eq_right hn] using hn'.symm
        have hcoord : ∀ n, ‖weightMap 𝕜 L a m b.val n‖ ≤
            ‖((δ m)⁻¹ : 𝕜) • weightMap 𝕜 L a k₀ b.val n‖ := fun n ↦ by
          by_cases hn : n ∈ I
          · have hinv : a n m ≤ (δ m)⁻¹ * a n k₀ :=
              (le_inv_mul_iff₀ (hδ_pos m)).mpr (Set.mem_iInter.mp hn m)
            rw [weightMap_apply_coord, weightMap_apply_coord, smul_eq_mul, norm_mul,
              norm_mul, norm_mul, norm_inv, RCLike.norm_ofReal, RCLike.norm_ofReal,
              RCLike.norm_ofReal, abs_of_nonneg (ha.nonneg n m),
              abs_of_nonneg (hδ_pos m).le, abs_of_nonneg (ha.nonneg n k₀), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
          · rw [weightMap_apply_coord, weightMap_apply_coord, hb_zero n hn, mul_zero,
              mul_zero, smul_zero, norm_zero]
        obtain ⟨z, hz, hz_norm⟩ := IsSolidBanachSequenceSpace.solid (𝕜 := 𝕜)
          (((δ m)⁻¹ : 𝕜) • weightMap 𝕜 L a k₀ b.val)
          (fun n ↦ weightMap 𝕜 L a m b.val n) fun n ↦ by
            simpa only [IsSolidBanachSequenceSpace.coe_smul (𝕜 := 𝕜), smul_eq_mul]
              using hcoord n
        have hbd : ‖weightMap 𝕜 L a m b.val‖ ≤
            (δ m)⁻¹ * ‖weightMap 𝕜 L a k₀ b.val‖ := by
          rw [← IsSolidBanachSequenceSpace.ext (𝕜 := 𝕜) z _ hz]
          refine hz_norm.trans_eq ?_
          rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (hδ_pos m).le]
        exact hbd.trans
          (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))⟩
    have hp₀_bound : Seminorm.IsBounded pB (fun _ : Unit ↦ p₀) LinearMap.id := fun _ ↦
      ⟨{k₀}, 1, by intro b; simp [p₀]⟩
    exact ⟨p₀, hpB.congr hp₀_bound hpB_bound⟩
  refine ⟨B, F, hBn, hBc, hBF, fun x hx ↦ ?_⟩
  have hxP : P x ∈ B := LinearMap.mem_range_self _ x
  have hxQ_mem : Q x ∈ F := by
    change Q x ∈ (P : KoetheSpace 𝕜 L a →ₗ[𝕜] KoetheSpace 𝕜 L a).ker
    rw [LinearMap.mem_ker]
    have hPQ_zero : P.comp Q = 0 := by
      have h := restrict_comp_restrict 𝕜 L a I Iᶜ
      rw [Set.inter_compl_self] at h
      refine h.trans ?_
      ext1 y; refine ext_of_forall fun n ↦ ?_; simp [restrict_apply]
    exact congrArg (fun f : KoetheSpace 𝕜 L a →L[𝕜] _ ↦ f x) hPQ_zero
  have hdecomp : P x + Q x = x := by
    have h := congrArg (fun f : KoetheSpace 𝕜 L a →L[𝕜] _ ↦ f x) hPQ_add
    simpa only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.id_apply] using h
  let J : ℕ → Set ℕ := fun m ↦ { n : ℕ | n ∉ Im m ∧ ∀ j < m, n ∈ Im j }
  have hJ_disj : Pairwise fun m₁ m₂ ↦ Disjoint (J m₁) (J m₂) := fun m₁ m₂ hne ↦
    Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hn₁.1 (hn₂.2 m₁ h)
      · exact hn₂.1 (hn₁.2 m₂ h)
  have hJ_union : ⋃ m : ℕ, J m = Iᶜ := by
    ext n; simp only [Set.mem_iUnion, Set.mem_compl_iff, I, Set.mem_iInter, not_forall]
    refine ⟨fun ⟨m, hm, _⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ?_⟩
    have hex : ∃ k, n ∉ Im k := ⟨m, hm⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ not_not.mp (Nat.find_min hex hj)⟩
  let w : ℕ → L := fun m ↦ weightMap 𝕜 L a k₀ (restrict 𝕜 L a (J m) x)
  have hw_norm : ∀ m, ‖w m‖ ≤ (ε / 2) * (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
    have hcoord : ∀ n, ‖w m n‖ ≤
        ‖(δ m : 𝕜) • weightMap 𝕜 L a m x n‖ := fun n ↦ by
      rw [smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hδ_pos m).le]
      by_cases hn : n ∈ J m
      · have hwm : w m n = (a n k₀ : 𝕜) * x n := by
          dsimp only [w]; rw [weightMap_apply_coord, restrict_apply, ite_eq_left hn]
        rw [hwm, weightMap_apply_coord, norm_mul, norm_mul, RCLike.norm_ofReal,
          RCLike.norm_ofReal, abs_of_nonneg (ha.nonneg n k₀),
          abs_of_nonneg (ha.nonneg n m), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (not_le.mp hn.1).le (norm_nonneg _)
      · have hw0 : w m n = 0 := by
          dsimp only [w]
          rw [weightMap_apply_coord, restrict_apply, ite_eq_right hn, mul_zero]
        rw [hw0, norm_zero]; exact mul_nonneg (hδ_pos m).le (norm_nonneg _)
    obtain ⟨z, hz, hz_norm⟩ := IsSolidBanachSequenceSpace.solid (𝕜 := 𝕜)
      ((δ m : 𝕜) • weightMap 𝕜 L a m x) (fun n ↦ w m n) fun n ↦ by
        simpa only [IsSolidBanachSequenceSpace.coe_smul (𝕜 := 𝕜), smul_eq_mul]
          using hcoord n
    have hbd : ‖w m‖ ≤ δ m * ‖weightMap 𝕜 L a m x‖ := by
      rw [← IsSolidBanachSequenceSpace.ext (𝕜 := 𝕜) z _ hz]
      refine hz_norm.trans_eq ?_
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hδ_pos m).le]
    calc ‖w m‖ ≤ δ m * ‖weightMap 𝕜 L a m x‖ := hbd
      _ ≤ δ m * M m := mul_le_mul_of_nonneg_left (hM m x hx).le (hδ_pos m).le
      _ = (ε / 2) * (1 / 2 : ℝ) ^ (m + 1) := by dsimp only [δ]; field_simp [(hM_pos m).ne']
  have hgeom_sum : Summable (fun m : ℕ ↦ (ε / 2) * (1 / 2 : ℝ) ^ (m + 1)) := by
    simpa only [pow_succ', ← mul_assoc] using
      (summable_nat_add_iff 1).mpr ((summable_geometric_two).mul_left (ε / 2))
  have hw_norm_sum : Summable (fun m ↦ ‖w m‖) :=
    hgeom_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hw_norm
  have htsum_eq : ∑' m, w m = weightMap 𝕜 L a k₀ (Q x) := by
    refine IsSolidBanachSequenceSpace.ext (𝕜 := 𝕜) _ _ fun n ↦ ?_
    have heval := (IsSolidBanachSequenceSpace.evalCLM 𝕜 L n).hasSum hw_norm_sum.of_norm.hasSum
    rw [← IsSolidBanachSequenceSpace.evalCLM_apply (𝕜 := 𝕜) n, ← heval.tsum_eq]
    simp only [IsSolidBanachSequenceSpace.evalCLM_apply]
    by_cases hn : n ∈ I
    · have hzero : ∀ m, w m n = 0 := fun m ↦ by
        have hnm : n ∉ J m := fun hnj ↦ (hJ_union ▸ Set.mem_iUnion.mpr ⟨m, hnj⟩) hn
        dsimp only [w]
        rw [weightMap_apply_coord, restrict_apply, ite_eq_right hnm, mul_zero]
      simp only [hzero, tsum_zero]; dsimp only [Q]
      rw [weightMap_apply_coord, restrict_apply,
        ite_eq_right (show n ∉ Iᶜ from not_not.mpr hn), mul_zero]
    · obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp (hJ_union ▸ hn : n ∈ ⋃ m : ℕ, J m)
      have hother : ∀ m ≠ m₀, w m n = 0 := fun m hm ↦ by
        have hnm : n ∉ J m := Set.disjoint_right.mp (hJ_disj hm) hm₀
        dsimp only [w]
        rw [weightMap_apply_coord, restrict_apply, ite_eq_right hnm, mul_zero]
      rw [tsum_eq_single m₀ hother]; dsimp only [w, Q]
      rw [weightMap_apply_coord, restrict_apply, ite_eq_left hm₀, weightMap_apply_coord,
        restrict_apply, ite_eq_left (show n ∈ Iᶜ from hn)]
  have hQx_le : seminorm 𝕜 L a k₀ (Q x) ≤ ε := by
    calc seminorm 𝕜 L a k₀ (Q x)
        = ‖∑' m, w m‖ := by rw [← norm_weightMap_apply, htsum_eq]
      _ ≤ ∑' m, ‖w m‖ := norm_tsum_le_tsum_norm hw_norm_sum
      _ ≤ ∑' m, (ε / 2) * (1 / 2 : ℝ) ^ (m + 1) := hw_norm_sum.tsum_le_tsum hw_norm hgeom_sum
      _ = (ε / 2) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) := by
          simp only [pow_succ, tsum_mul_left]
      _ = ε / 2 := by rw [tsum_mul_right, tsum_geometric_two]; ring
      _ ≤ ε := half_le_self hε.le
  exact Set.mem_add.mpr
    ⟨P x, hxP, Q x, ⟨(Seminorm.mem_closedBall_zero _).mpr hQx_le, hxQ_mem⟩, hdecomp⟩

variable (𝕜 L) in
/-- Positive nontrivial witness: for any solid Banach sequence space `L`, the rapidly decreasing
Köthe space `KoetheSpace 𝕜 L rapidlyDecreasingMatrix` is a nontrivial Fréchet space with the
SCBS property. -/
theorem isFrechetSpace_and_hasSCBS_rapidlyDecreasing :
    Nontrivial (KoetheSpace 𝕜 L rapidlyDecreasingMatrix) ∧
      IsFrechetSpace 𝕜 (KoetheSpace 𝕜 L rapidlyDecreasingMatrix) ∧
      HasSCBS 𝕜 (KoetheSpace 𝕜 L rapidlyDecreasingMatrix) := by
  refine ⟨⟨⟨single 𝕜 L rapidlyDecreasingMatrix 0, 0, fun h ↦ ?_⟩⟩,
    isFrechetSpace 𝕜 L isKoetheMatrix_rapidlyDecreasingMatrix,
    hasSCBS isKoetheMatrix_rapidlyDecreasingMatrix⟩
  have h0 := congrArg (fun z : KoetheSpace 𝕜 L rapidlyDecreasingMatrix ↦ z 0) h
  simp at h0

end AbdeljawadYurdakul

section KotheSeqSpaceBridge

/-- Construct `KotheSeqSpace.ValidParams a p` from `IsKoetheMatrix a` and `p = 0 ∨ 1 ≤ p`. -/
theorem validParams_of_isKoetheMatrix {a : ℕ → ℕ → ℝ} (ha : IsKoetheMatrix a) {p : ℝ}
    (hp : p = 0 ∨ 1 ≤ p) : KotheSeqSpace.ValidParams a p :=
  ⟨ha, hp⟩

/-- Underlying sequences of `KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a` satisfy
`KotheSeqSpace.IsKotheSeq 𝕜 a q` whenever `1 ≤ q` and `ENNReal.ofReal q = p`. -/
theorem kotheSeq_of_koetheSpace_lp {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → ℕ → ℝ}
    (ha : ∀ n k, 0 ≤ a n k) (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℝ} (hq : 1 ≤ q)
    (hpq : ENNReal.ofReal q = p) (y : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a) :
    KotheSeqSpace.IsKotheSeq 𝕜 a q y := by
  have htoReal : p.toReal = q := by rw [← hpq, ENNReal.toReal_ofReal (by linarith)]
  have htoReal_pos : 0 < p.toReal := by rw [htoReal]; linarith
  refine (KotheSeqSpace.isKotheSeq_of_one_le_iff hq).mpr fun k ↦ ?_
  obtain ⟨z, hz⟩ := y.mem' k
  have hsum := (memℓp_gen_iff htoReal_pos).mp (lp.memℓp z)
  rw [htoReal] at hsum
  refine hsum.congr fun n ↦ ?_
  have hzn : z n = (a n k : 𝕜) * y n := hz n
  rw [hzn, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (ha n k), mul_comm]

/-- Weighted sequences of `KotheSeqSpace 𝕜 a q` lie in `lp (fun _ : ℕ ↦ 𝕜) p`
whenever `1 ≤ q` and `ENNReal.ofReal q = p`. -/
theorem memℓp_of_kotheSeqSpace {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → ℕ → ℝ}
    (ha : ∀ n k, 0 ≤ a n k) (p : ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) (hpq : ENNReal.ofReal q = p)
    (x : KotheSeqSpace 𝕜 a q) (k : ℕ) :
    Memℓp (fun n : ℕ ↦ (a n k : 𝕜) * x n) p := by
  have htoReal : p.toReal = q := by rw [← hpq, ENNReal.toReal_ofReal (by linarith)]
  have htoReal_pos : 0 < p.toReal := by rw [htoReal]; linarith
  rw [memℓp_gen_iff htoReal_pos, htoReal]
  refine ((KotheSeqSpace.isKotheSeq_of_one_le_iff hq).mp x.mem k).congr fun n ↦ ?_
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (ha n k), mul_comm]

/-- Coordinatewise identification preserves generating seminorms between
`KotheSeqSpace 𝕜 a q` and `KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a`. -/
theorem kotheSeqSpace_seminorm_eq_koetheSpace_lp {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → ℕ → ℝ}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℝ} (hq : 1 ≤ q) (hpq : ENNReal.ofReal q = p)
    [h : KotheSeqSpace.ValidParams a q] (k : ℕ)
    (y : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a)
    (x : KotheSeqSpace 𝕜 a q) (hx : (x : ℕ → 𝕜) = y) :
    KotheSeqSpace.seminorm 𝕜 a q k x =
      seminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a k y := by
  have htoReal : p.toReal = q := by rw [← hpq, ENNReal.toReal_ofReal (by linarith)]
  have htoReal_pos : 0 < p.toReal := by rw [htoReal]; linarith
  rw [KotheSeqSpace.seminorm_eq_tsum hq, seminorm_apply,
    lp.norm_eq_tsum_rpow htoReal_pos, htoReal]
  congr 1; refine tsum_congr fun n ↦ ?_
  have hc : weightMapLM 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a k y n = (a n k : 𝕜) * y n :=
    weightMapLM_apply_coord 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a k y n
  rw [hc, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (h.isKotheMatrix.nonneg n k), mul_comm, hx]

/-- Canonical topological linear isomorphism between `KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a`
and `KotheSeqSpace 𝕜 a p.toReal` for any `1 ≤ p < ∞`, given by the identity on coordinates. -/
@[expose]
noncomputable def equivKotheSeqSpaceLp (𝕜 : Type*) [RCLike 𝕜] (a : ℕ → ℕ → ℝ)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    [h : KotheSeqSpace.ValidParams a p.toReal] :
    KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a ≃L[𝕜] KotheSeqSpace 𝕜 a p.toReal :=
  let hq : 1 ≤ p.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hp_top hp.elim
  let hpq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
  let toLM : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a →ₗ[𝕜] KotheSeqSpace 𝕜 a p.toReal :=
    { toFun := fun y ↦ ⟨y.toFun, kotheSeq_of_koetheSpace_lp h.isKotheMatrix.nonneg p hq hpq y⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let invLM : KotheSeqSpace 𝕜 a p.toReal →ₗ[𝕜] KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a :=
    { toFun := fun x ↦ ⟨x.toFun, fun k ↦
        ⟨⟨fun n ↦ (a n k : 𝕜) * x n,
          memℓp_of_kotheSeqSpace h.isKotheMatrix.nonneg p hq hpq x k⟩, fun _ ↦ rfl⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toLinearEquiv := LinearEquiv.ofLinearMap toLM invLM (by ext; rfl) (by ext; rfl)
    continuous_toFun :=
      (withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a).continuous_of_isBounded
        (KotheSeqSpace.withSeminorms 𝕜 a p.toReal) toLM fun k ↦
        ⟨{k}, 1, fun y ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
          rw [kotheSeqSpace_seminorm_eq_koetheSpace_lp p hq hpq k y (toLM y) rfl]⟩
    continuous_invFun :=
      (KotheSeqSpace.withSeminorms 𝕜 a p.toReal).continuous_of_isBounded
        (withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a) invLM fun k ↦
        ⟨{k}, 1, fun x ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
          rw [← kotheSeqSpace_seminorm_eq_koetheSpace_lp p hq hpq k (invLM x) x rfl]⟩ }

@[simp, grind =]
theorem equivKotheSeqSpaceLp_apply {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → ℕ → ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) [KotheSeqSpace.ValidParams a p.toReal]
    (y : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a) (n : ℕ) :
    equivKotheSeqSpaceLp 𝕜 a p hp_top y n = y n := rfl

@[simp, grind =]
theorem equivKotheSeqSpaceLp_symm_apply {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → ℕ → ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) [KotheSeqSpace.ValidParams a p.toReal]
    (x : KotheSeqSpace 𝕜 a p.toReal) (n : ℕ) :
    (equivKotheSeqSpaceLp 𝕜 a p hp_top).symm x n = x n := rfl

/-- `equivKotheSeqSpaceLp` preserves every generating `k`-th seminorm identically. -/
theorem seminorm_equivKotheSeqSpaceLp {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → ℕ → ℝ}
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    [KotheSeqSpace.ValidParams a p.toReal] (k : ℕ)
    (y : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a) :
    KotheSeqSpace.seminorm 𝕜 a p.toReal k (equivKotheSeqSpaceLp 𝕜 a p hp_top y) =
      seminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) a k y :=
  kotheSeqSpace_seminorm_eq_koetheSpace_lp p
    (ENNReal.toReal_one ▸ ENNReal.toReal_mono hp_top hp.elim)
    (ENNReal.ofReal_toReal hp_top) k y (equivKotheSeqSpaceLp 𝕜 a p hp_top y) rfl

/-- Canonical topological linear isomorphism
`KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p)) a ≃L[𝕜] KotheSeqSpace 𝕜 a p` for `1 ≤ p`. -/
@[expose]
noncomputable def equivKotheSeqSpaceLpOfReal (𝕜 : Type*) [RCLike 𝕜] (a : ℕ → ℕ → ℝ)
    (p : ℝ) (hp : 1 ≤ p) [h : KotheSeqSpace.ValidParams a p] [Fact (1 ≤ ENNReal.ofReal p)] :
    KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p)) a ≃L[𝕜] KotheSeqSpace 𝕜 a p :=
  let toLM : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p)) a →ₗ[𝕜]
      KotheSeqSpace 𝕜 a p :=
    { toFun := fun y ↦ ⟨y.toFun,
        kotheSeq_of_koetheSpace_lp h.isKotheMatrix.nonneg (ENNReal.ofReal p) hp rfl y⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let invLM : KotheSeqSpace 𝕜 a p →ₗ[𝕜]
      KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p)) a :=
    { toFun := fun x ↦ ⟨x.toFun, fun k ↦
        ⟨⟨fun n ↦ (a n k : 𝕜) * x n,
          memℓp_of_kotheSeqSpace h.isKotheMatrix.nonneg (ENNReal.ofReal p) hp rfl x k⟩,
          fun _ ↦ rfl⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toLinearEquiv := LinearEquiv.ofLinearMap toLM invLM (by ext; rfl) (by ext; rfl)
    continuous_toFun :=
      (withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p)) a).continuous_of_isBounded
        (KotheSeqSpace.withSeminorms 𝕜 a p) toLM fun k ↦
        ⟨{k}, 1, fun y ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
          rw [kotheSeqSpace_seminorm_eq_koetheSpace_lp (ENNReal.ofReal p) hp rfl k y (toLM y) rfl]⟩
    continuous_invFun :=
      (KotheSeqSpace.withSeminorms 𝕜 a p).continuous_of_isBounded
        (withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p)) a) invLM fun k ↦
        ⟨{k}, 1, fun x ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
          rw [← kotheSeqSpace_seminorm_eq_koetheSpace_lp (ENNReal.ofReal p) hp rfl k
            (invLM x) x rfl]⟩ }

@[simp, grind =]
theorem equivKotheSeqSpaceLpOfReal_apply {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → ℕ → ℝ}
    {p : ℝ} (hp : 1 ≤ p) [KotheSeqSpace.ValidParams a p] [Fact (1 ≤ ENNReal.ofReal p)]
    (y : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p)) a) (n : ℕ) :
    equivKotheSeqSpaceLpOfReal 𝕜 a p hp y n = y n := rfl

@[simp, grind =]
theorem equivKotheSeqSpaceLpOfReal_symm_apply {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → ℕ → ℝ}
    {p : ℝ} (hp : 1 ≤ p) [KotheSeqSpace.ValidParams a p] [Fact (1 ≤ ENNReal.ofReal p)]
    (x : KotheSeqSpace 𝕜 a p) (n : ℕ) :
    (equivKotheSeqSpaceLpOfReal 𝕜 a p hp).symm x n = x n := rfl

/-- `equivKotheSeqSpaceLpOfReal` preserves every generating `k`-th seminorm identically. -/
theorem seminorm_equivKotheSeqSpaceLpOfReal {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → ℕ → ℝ}
    {p : ℝ} (hp : 1 ≤ p) [KotheSeqSpace.ValidParams a p] [Fact (1 ≤ ENNReal.ofReal p)]
    (k : ℕ) (y : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p)) a) :
    KotheSeqSpace.seminorm 𝕜 a p k (equivKotheSeqSpaceLpOfReal 𝕜 a p hp y) =
      seminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p)) a k y :=
  kotheSeqSpace_seminorm_eq_koetheSpace_lp (ENNReal.ofReal p) hp rfl k y
    (equivKotheSeqSpaceLpOfReal 𝕜 a p hp y) rfl

/-- Canonical topological linear isomorphism
`KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) a ≃L[𝕜] KotheSeqSpace 𝕜 a 1`, given by the identity
on coordinates. -/
@[expose]
noncomputable def equivKotheSeqSpaceLpOne (𝕜 : Type*) [RCLike 𝕜] (a : ℕ → ℕ → ℝ)
    [h : KotheSeqSpace.ValidParams a 1] :
    KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) a ≃L[𝕜] KotheSeqSpace 𝕜 a 1 :=
  let toLM : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) a →ₗ[𝕜] KotheSeqSpace 𝕜 a 1 :=
    { toFun := fun y ↦ ⟨y.toFun,
        kotheSeq_of_koetheSpace_lp h.isKotheMatrix.nonneg 1 le_rfl ENNReal.ofReal_one y⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let invLM : KotheSeqSpace 𝕜 a 1 →ₗ[𝕜] KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) a :=
    { toFun := fun x ↦ ⟨x.toFun, fun k ↦
        ⟨⟨fun n ↦ (a n k : 𝕜) * x n,
          memℓp_of_kotheSeqSpace h.isKotheMatrix.nonneg 1 le_rfl ENNReal.ofReal_one x k⟩,
          fun _ ↦ rfl⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toLinearEquiv := LinearEquiv.ofLinearMap toLM invLM (by ext; rfl) (by ext; rfl)
    continuous_toFun :=
      (withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) a).continuous_of_isBounded
        (KotheSeqSpace.withSeminorms 𝕜 a 1) toLM fun k ↦
        ⟨{k}, 1, fun y ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
          rw [kotheSeqSpace_seminorm_eq_koetheSpace_lp 1 le_rfl ENNReal.ofReal_one k y
            (toLM y) rfl]⟩
    continuous_invFun :=
      (KotheSeqSpace.withSeminorms 𝕜 a 1).continuous_of_isBounded
        (withSeminorms 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) a) invLM fun k ↦
        ⟨{k}, 1, fun x ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
          rw [← kotheSeqSpace_seminorm_eq_koetheSpace_lp 1 le_rfl ENNReal.ofReal_one k
            (invLM x) x rfl]⟩ }

@[simp, grind =]
theorem equivKotheSeqSpaceLpOne_apply {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → ℕ → ℝ}
    [KotheSeqSpace.ValidParams a 1]
    (y : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) a) (n : ℕ) :
    equivKotheSeqSpaceLpOne 𝕜 a y n = y n := rfl

@[simp, grind =]
theorem equivKotheSeqSpaceLpOne_symm_apply {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → ℕ → ℝ}
    [KotheSeqSpace.ValidParams a 1] (x : KotheSeqSpace 𝕜 a 1) (n : ℕ) :
    (equivKotheSeqSpaceLpOne 𝕜 a).symm x n = x n := rfl

/-- `equivKotheSeqSpaceLpOne` preserves every generating `k`-th seminorm identically. -/
theorem seminorm_equivKotheSeqSpaceLpOne {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → ℕ → ℝ}
    [KotheSeqSpace.ValidParams a 1] (k : ℕ)
    (y : KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) a) :
    KotheSeqSpace.seminorm 𝕜 a 1 k (equivKotheSeqSpaceLpOne 𝕜 a y) =
      seminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) a k y :=
  kotheSeqSpace_seminorm_eq_koetheSpace_lp 1 le_rfl ENNReal.ofReal_one k y
    (equivKotheSeqSpaceLpOne 𝕜 a y) rfl

end KotheSeqSpaceBridge

end KoetheSpace

end KoetheSpaceDef
