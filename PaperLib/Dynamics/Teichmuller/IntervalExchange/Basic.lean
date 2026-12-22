module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Interval Exchange Transformations: Permutation Pairs, Subintervals, and Intersection Form

Defines positive length vectors, elementary addition matrices, combinatorial permutation pairs and
irreducibility, top and bottom subintervals, the skew-symmetric homological intersection matrix
`Ω^π`, translation vectors `Ω^π λ`, and interval exchange transformations (`ietMap`) together with
bijectivity, measurability, and Lebesgue measure preservation.

## Main declarations

* `Dynamics.IsPosLengthVec`, `Dynamics.elemAddMat`, `Dynamics.elemAddMat_eq_transvection`,
  `Dynamics.elemAddMat_mulVec`: positive length vectors and elementary transvection matrices.
* `Dynamics.PermPair`, `Dynamics.PermPair.swap`, `Dynamics.IsIrreduciblePermPair`,
  `Dynamics.topRightLabel`, `Dynamics.botRightLabel`, `Dynamics.rvCycle`: combinatorial
  permutation pairs, irreducibility, rightmost labels, and Rauzy–Veech cyclic shifts.
* `Dynamics.ietTotalLength`, `Dynamics.ietInterval`, `Dynamics.ietTopLeft`, `Dynamics.ietTopRight`,
  `Dynamics.ietTopSubinterval`, `Dynamics.ietBotSubinterval`: ambient domain and top/bottom
  subinterval partitions (`pairwise_disjoint_ietTopSubinterval`, `iUnion_ietTopSubinterval`).
* `Dynamics.ietIntersectionMatrix`, `Dynamics.ietTranslationVec`, `Dynamics.ietMap`,
  `Dynamics.bijOn_ietMap`, `Dynamics.measurable_ietMap`, `Dynamics.measurePreserving_ietMap`:
  skew-symmetric intersection form `Ω^π`, translation vector `Ω^π λ`, and Lebesgue-preserving IET.

## References

* Przemysław Berk, Frank Trujillo, *Rigidity for piece-wise smooth circle maps and certain
  GIETs*, arXiv:2210.14886 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function MeasureTheory Set
open scoped Matrix

namespace Dynamics

section PosLengthVec
variable {𝒜 : Type*}
/-- Strictly positive subinterval length vector `λ ∈ ℝ_{>0}^𝒜`. -/
def IsPosLengthVec (ℓ : 𝒜 → ℝ) : Prop := ∀ α : 𝒜, 0 < ℓ α

/-- Definitional equality for `Dynamics.IsPosLengthVec`. -/
lemma isPosLengthVec_def (ℓ : 𝒜 → ℝ) : IsPosLengthVec ℓ = (∀ α : 𝒜, 0 < ℓ α) := rfl

/-- Pointwise positivity characterization of `Dynamics.IsPosLengthVec`. -/
@[grind =] lemma isPosLengthVec_iff {ℓ : 𝒜 → ℝ} : IsPosLengthVec ℓ ↔ ∀ α, 0 < ℓ α := Iff.rfl

/-- Every coordinate of a positive length vector is strictly positive. -/
lemma IsPosLengthVec.pos {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ) (α : 𝒜) : 0 < ℓ α := hℓ α

/-- Every coordinate of a positive length vector is nonnegative. -/
lemma IsPosLengthVec.nonneg {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ) (α : 𝒜) : 0 ≤ ℓ α := (hℓ α).le

/-- Elementary integer matrix `I + E_{i, j}` defined without a `[DecidableEq 𝒜]` binder. -/
noncomputable def elemAddMat (i j : 𝒜) : Matrix 𝒜 𝒜 ℤ :=
  Matrix.of fun α β ↦ let := Classical.propDecidable
    (if α = β then 1 else 0) + (if α = i ∧ β = j then 1 else 0)

/-- Definitional matrix formula for `Dynamics.elemAddMat`. -/
lemma elemAddMat_def (i j : 𝒜) : elemAddMat i j = Matrix.of fun α β ↦
    let := Classical.propDecidable
    (if α = β then 1 else 0) + (if α = i ∧ β = j then 1 else 0) := rfl

/-- Entry evaluation of `elemAddMat i j` at `(α, β)`. -/
lemma elemAddMat_apply (i j α β : 𝒜) : elemAddMat i j α β =
    (let := Classical.propDecidable
     (if α = β then 1 else 0) + (if α = i ∧ β = j then 1 else 0)) := rfl

/-- Identification of `elemAddMat i j` with `Matrix.transvection i j 1` under `[DecidableEq 𝒜]`. -/
lemma elemAddMat_eq_transvection [DecidableEq 𝒜] (i j : 𝒜) :
    elemAddMat i j = Matrix.transvection i j 1 := by
  ext α β; simp only [elemAddMat_apply, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply, Matrix.single_apply]; congr 1 <;> split_ifs <;> simp_all
end PosLengthVec

/-- A combinatorial permutation pair `π = (π_t, π_b)` on a finite alphabet `𝒜`, consisting of
top and bottom order bijections `𝒜 ≃ Fin (Fintype.card 𝒜)`. -/
@[ext]
structure PermPair (𝒜 : Type*) [Fintype 𝒜] where
  /-- The top order bijection `𝒜 ≃ Fin (Fintype.card 𝒜)`. -/
  top : 𝒜 ≃ Fin (Fintype.card 𝒜)
  /-- The bottom order bijection `𝒜 ≃ Fin (Fintype.card 𝒜)`. -/
  bot : 𝒜 ≃ Fin (Fintype.card 𝒜)

section Combinatorics
variable {𝒜 : Type*} [Fintype 𝒜]
/-- Swapping the top and bottom bijections of a combinatorial permutation pair. -/
def PermPair.swap (π : PermPair 𝒜) : PermPair 𝒜 := ⟨π.bot, π.top⟩

/-- Definitional formula for `Dynamics.PermPair.swap`. -/
lemma PermPair.swap_def (π : PermPair 𝒜) : π.swap = ⟨π.bot, π.top⟩ := rfl

/-- The top bijection of `π.swap` is `π.bot`. -/
@[simp, grind =] lemma PermPair.swap_top (π : PermPair 𝒜) : π.swap.top = π.bot := rfl

/-- The bottom bijection of `π.swap` is `π.top`. -/
@[simp, grind =] lemma PermPair.swap_bot (π : PermPair 𝒜) : π.swap.bot = π.top := rfl

/-- Swapping a permutation pair twice recovers the original pair. -/
@[simp, grind =] lemma PermPair.swap_swap (π : PermPair 𝒜) : π.swap.swap = π := rfl

/-- `π` is irreducible if no prefix `{0, ..., k - 1}` (`1 ≤ k < |𝒜|`) matches on top and bottom. -/
def IsIrreduciblePermPair (π : PermPair 𝒜) : Prop :=
  ¬ ∃ k : ℕ, 1 ≤ k ∧ k < Fintype.card 𝒜 ∧ {α | (π.top α : ℕ) < k} = {α | (π.bot α : ℕ) < k}

/-- Definitional equality for `Dynamics.IsIrreduciblePermPair`. -/
lemma isIrreduciblePermPair_def (π : PermPair 𝒜) : IsIrreduciblePermPair π =
    (¬ ∃ k : ℕ, 1 ≤ k ∧ k < Fintype.card 𝒜 ∧
      {α | (π.top α : ℕ) < k} = {α | (π.bot α : ℕ) < k}) := rfl

/-- Universal prefix-inequality characterization of `Dynamics.IsIrreduciblePermPair`. -/
@[grind =] lemma isIrreduciblePermPair_iff {π : PermPair 𝒜} : IsIrreduciblePermPair π ↔
    ∀ k : ℕ, 1 ≤ k → k < Fintype.card 𝒜 → {α | (π.top α : ℕ) < k} ≠ {α | (π.bot α : ℕ) < k} := by
  simp only [IsIrreduciblePermPair, not_exists, not_and]

/-- Irreducibility is invariant under swapping top and bottom permutations. -/
@[simp, grind =] lemma isIrreduciblePermPair_swap_iff {π : PermPair 𝒜} :
    IsIrreduciblePermPair π.swap ↔ IsIrreduciblePermPair π := by
  simp only [isIrreduciblePermPair_iff, PermPair.swap_top, PermPair.swap_bot, ne_comm]

/-- Dot-notation projections of `isIrreduciblePermPair_swap_iff`. -/
alias ⟨IsIrreduciblePermPair.of_swap, IsIrreduciblePermPair.swap⟩ := isIrreduciblePermPair_swap_iff

/-- The rightmost label `α_t(π) = π.top⁻¹(m - 1)` in the top interval order. -/
def topRightLabel [Nonempty 𝒜] (π : PermPair 𝒜) : 𝒜 :=
  π.top.symm ⟨Fintype.card 𝒜 - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definitional formula for `Dynamics.topRightLabel`. -/
lemma topRightLabel_def [Nonempty 𝒜] (π : PermPair 𝒜) : topRightLabel π =
    π.top.symm ⟨Fintype.card 𝒜 - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := rfl

/-- The rightmost label `α_b(π) = π.bot⁻¹(m - 1)` in the bottom interval order. -/
def botRightLabel [Nonempty 𝒜] (π : PermPair 𝒜) : 𝒜 :=
  π.bot.symm ⟨Fintype.card 𝒜 - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definitional formula for `Dynamics.botRightLabel`. -/
lemma botRightLabel_def [Nonempty 𝒜] (π : PermPair 𝒜) : botRightLabel π =
    π.bot.symm ⟨Fintype.card 𝒜 - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := rfl

/-- The rightmost top label of `π.swap` is `botRightLabel π`. -/
@[simp, grind =] lemma topRightLabel_swap [Nonempty 𝒜] (π : PermPair 𝒜) :
    topRightLabel π.swap = botRightLabel π := rfl

/-- The rightmost bottom label of `π.swap` is `topRightLabel π`. -/
@[simp, grind =] lemma botRightLabel_swap [Nonempty 𝒜] (π : PermPair 𝒜) :
    botRightLabel π.swap = topRightLabel π := rfl

/-- The top index of `topRightLabel π` is `Fintype.card 𝒜 - 1`. -/
@[simp, grind =] lemma coe_top_topRightLabel [Nonempty 𝒜] (π : PermPair 𝒜) :
    (π.top (topRightLabel π) : ℕ) = Fintype.card 𝒜 - 1 := by simp [topRightLabel]

/-- The bottom index of `botRightLabel π` is `Fintype.card 𝒜 - 1`. -/
@[simp, grind =] lemma coe_bot_botRightLabel [Nonempty 𝒜] (π : PermPair 𝒜) :
    (π.bot (botRightLabel π) : ℕ) = Fintype.card 𝒜 - 1 := by simp [botRightLabel]

/-- A label equals `topRightLabel π` if and only if its top index is `Fintype.card 𝒜 - 1`. -/
lemma top_eq_topRightLabel_iff [Nonempty 𝒜] {π : PermPair 𝒜} {α : 𝒜} :
    α = topRightLabel π ↔ (π.top α : ℕ) = Fintype.card 𝒜 - 1 :=
  ⟨(· ▸ coe_top_topRightLabel π), fun h ↦ π.top.injective (Fin.ext (by simpa using h))⟩

/-- A label equals `botRightLabel π` if and only if its bottom index is `Fintype.card 𝒜 - 1`. -/
lemma bot_eq_botRightLabel_iff [Nonempty 𝒜] {π : PermPair 𝒜} {α : 𝒜} :
    α = botRightLabel π ↔ (π.bot α : ℕ) = Fintype.card 𝒜 - 1 :=
  top_eq_topRightLabel_iff (π := π.swap)

/-- A label has top index strictly less than `Fintype.card 𝒜 - 1` iff it is not
`topRightLabel π`. -/
lemma top_lt_card_sub_one_iff [Nonempty 𝒜] {π : PermPair 𝒜} {α : 𝒜} :
    (π.top α : ℕ) < Fintype.card 𝒜 - 1 ↔ α ≠ topRightLabel π := by
  rw [ne_eq, top_eq_topRightLabel_iff]; have := (π.top α).isLt; omega

/-- A label has bottom index strictly less than `Fintype.card 𝒜 - 1` iff it is not
`botRightLabel π`. -/
lemma bot_lt_card_sub_one_iff [Nonempty 𝒜] {π : PermPair 𝒜} {α : 𝒜} :
    (π.bot α : ℕ) < Fintype.card 𝒜 - 1 ↔ α ≠ botRightLabel π :=
  top_lt_card_sub_one_iff (π := π.swap)

/-- Irreducible permutation pairs with `2 ≤ Fintype.card 𝒜` have distinct rightmost labels. -/
theorem IsIrreduciblePermPair.topRightLabel_ne_botRightLabel [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) :
    topRightLabel π ≠ botRightLabel π := fun heq ↦
  isIrreduciblePermPair_iff.mp hπ (Fintype.card 𝒜 - 1) (by omega) (by omega) <| by
    ext α; simp only [Set.mem_ofPred_eq, top_lt_card_sub_one_iff, bot_lt_card_sub_one_iff, heq]

/-- For an irreducible pair with `2 ≤ Fintype.card 𝒜`, `π.top⁻¹(0)` is not at bottom index `0`. -/
theorem IsIrreduciblePermPair.bot_top_symm_zero_pos [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) :
    0 < (π.bot (π.top.symm ⟨0, Fintype.card_pos⟩) : ℕ) := by
  let α₀ : 𝒜 := π.top.symm ⟨0, Fintype.card_pos⟩
  have htop₀ : (π.top α₀ : ℕ) = 0 := by simp [α₀]
  by_contra hle; have hzero : (π.bot α₀ : ℕ) = 0 := Nat.eq_zero_of_not_pos hle
  refine isIrreduciblePermPair_iff.mp hπ 1 le_rfl hm ?_
  ext α; simp only [Set.mem_ofPred_eq, Nat.lt_one_iff]
  exact ⟨fun h ↦ (π.top.injective (Fin.ext (h.trans htop₀.symm)) : α = α₀) ▸ hzero,
    fun h ↦ (π.bot.injective (Fin.ext (h.trans hzero.symm)) : α = α₀) ▸ htop₀⟩

/-- Cyclic permutation of `Fin m` fixing `{0, ..., k}` and cycling `k + 1 ↦ ... ↦ m - 1 ↦ k + 1`
when `k + 1 < m`. -/
def rvCycle {m : ℕ} (k : Fin m) : Equiv.Perm (Fin m) where
  toFun i := if (i : ℕ) ≤ k then i else if h : (i : ℕ) + 1 < m then ⟨(i : ℕ) + 1, h⟩
    else if hk : (k : ℕ) + 1 < m then ⟨(k : ℕ) + 1, hk⟩ else i
  invFun j := if (j : ℕ) ≤ k then j else if hk : (k : ℕ) + 1 < m then
      if (j : ℕ) = (k : ℕ) + 1 then ⟨m - 1, by omega⟩ else ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
    else j
  left_inv i := by
    have := i.isLt; have := k.isLt; ext; dsimp only; split_ifs <;> simp_all <;> omega
  right_inv j := by
    have := j.isLt; have := k.isLt; ext; dsimp only
    by_cases h1 : (j : ℕ) ≤ k; · simp [h1]
    by_cases h2 : (k : ℕ) + 1 < m
    · by_cases h3 : (j : ℕ) = (k : ℕ) + 1 <;> (simp [h1, h2, h3]; split_ifs <;> simp <;> omega)
    · simp [h1, h2]; split_ifs <;> omega

/-- Definitional evaluation formula for `Dynamics.rvCycle`. -/
lemma rvCycle_def {m : ℕ} (k i : Fin m) : rvCycle k i = if (i : ℕ) ≤ k then i else
    if h : (i : ℕ) + 1 < m then ⟨(i : ℕ) + 1, h⟩ else
    if hk : (k : ℕ) + 1 < m then ⟨(k : ℕ) + 1, hk⟩ else i := rfl

/-- Evaluation formula for the inverse `(rvCycle k).symm`. -/
lemma rvCycle_symm_apply {m : ℕ} (k j : Fin m) : (rvCycle k).symm j = if (j : ℕ) ≤ k then j else
    if hk : (k : ℕ) + 1 < m then if (j : ℕ) = (k : ℕ) + 1 then ⟨m - 1, by omega⟩
      else ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ else j := rfl

/-- `rvCycle k` fixes every index `i ≤ k`. -/
lemma coe_rvCycle_of_le {m : ℕ} {k i : Fin m} (hi : (i : ℕ) ≤ k) :
    (rvCycle k i : ℕ) = i := by rw [rvCycle_def]; simp [hi]

/-- `rvCycle k` increments every index `i` satisfying `k < i` and `i + 1 < m`. -/
lemma coe_rvCycle_of_gt_of_lt {m : ℕ} {k i : Fin m}
    (hi : (k : ℕ) < i) (him : (i : ℕ) + 1 < m) : (rvCycle k i : ℕ) = (i : ℕ) + 1 := by
  rw [rvCycle_def]; simp [not_le.mpr hi, him]

/-- When `k + 1 < m`, `rvCycle k` maps the last index `m - 1` to `k + 1`. -/
lemma coe_rvCycle_last {m : ℕ} {k i : Fin m} (hk : (k : ℕ) + 1 < m) (hi : (i : ℕ) = m - 1) :
    (rvCycle k i : ℕ) = (k : ℕ) + 1 := by
  have h1 : ¬ (i : ℕ) ≤ k := by omega
  have h2 : ¬ (i : ℕ) + 1 < m := by omega
  rw [rvCycle_def]; simp [h1, h2, hk]

/-- Total interval length `|λ| = ∑_{α ∈ 𝒜} λ_α`. -/
def ietTotalLength (ℓ : 𝒜 → ℝ) : ℝ := ∑ α : 𝒜, ℓ α

/-- Unfolding `ietTotalLength ℓ` as the finite sum `∑ α : 𝒜, ℓ α`. -/
@[simp, grind =] lemma ietTotalLength_apply (ℓ : 𝒜 → ℝ) : ietTotalLength ℓ = ∑ α : 𝒜, ℓ α := rfl

/-- A positive length vector on a nonempty finite alphabet has strictly positive total length. -/
lemma IsPosLengthVec.ietTotalLength_pos [Nonempty 𝒜] {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ) :
    0 < ietTotalLength ℓ := Finset.sum_pos (fun α _ ↦ hℓ α) Finset.univ_nonempty

/-- Ambient half-open domain `J(λ) = [0, |λ|)` of an interval exchange transformation. -/
def ietInterval (ℓ : 𝒜 → ℝ) : Set ℝ := Set.Ico 0 (ietTotalLength ℓ)

/-- Definitional formula for `Dynamics.ietInterval`. -/
lemma ietInterval_def (ℓ : 𝒜 → ℝ) : ietInterval ℓ = Set.Ico 0 (ietTotalLength ℓ) := rfl

/-- Membership characterization for the ambient interval `ietInterval ℓ`. -/
@[simp, grind =] lemma mem_ietInterval_iff {ℓ : 𝒜 → ℝ} {x : ℝ} :
    x ∈ ietInterval ℓ ↔ 0 ≤ x ∧ x < ietTotalLength ℓ := Set.mem_Ico

/-- The ambient interval `ietInterval ℓ` is Borel measurable. -/
lemma measurableSet_ietInterval (ℓ : 𝒜 → ℝ) : MeasurableSet (ietInterval ℓ) := measurableSet_Ico

/-- Lebesgue measure of the ambient interval `ietInterval ℓ`. -/
lemma volume_ietInterval (ℓ : 𝒜 → ℝ) :
    volume (ietInterval ℓ) = ENNReal.ofReal (ietTotalLength ℓ) := by simp [ietInterval]

/-- Real-valued Lebesgue measure of `ietInterval ℓ` for nonnegative lengths `ℓ`. -/
lemma volume_real_ietInterval {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α) :
    volume.real (ietInterval ℓ) = ietTotalLength ℓ := by
  simp [ietInterval, Real.volume_real_Ico, Finset.sum_nonneg fun α _ ↦ hℓ α]

/-- Left endpoint `∑_{π_t(β) < π_t(α)} λ_β` of the top subinterval `I_α^t(π, λ)`. -/
def ietTopLeft (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) : ℝ := ∑ β with π.top β < π.top α, ℓ β

/-- Definitional sum formula for `Dynamics.ietTopLeft`. -/
lemma ietTopLeft_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    ietTopLeft π ℓ α = ∑ β with π.top β < π.top α, ℓ β := rfl

/-- Right endpoint `∑_{π_t(β) ≤ π_t(α)} λ_β` of the top subinterval `I_α^t(π, λ)`. -/
def ietTopRight (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) : ℝ := ∑ β with π.top β ≤ π.top α, ℓ β

/-- Definitional sum formula for `Dynamics.ietTopRight`. -/
lemma ietTopRight_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    ietTopRight π ℓ α = ∑ β with π.top β ≤ π.top α, ℓ β := rfl

/-- The right endpoint `ietTopRight π ℓ α` equals `ietTopLeft π ℓ α + ℓ α`. -/
@[simp, grind =] lemma ietTopRight_eq_add (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    ietTopRight π ℓ α = ietTopLeft π ℓ α + ℓ α := by
  classical
  have hsplit : (Finset.univ.filter fun β ↦ π.top β ≤ π.top α) =
      insert α (Finset.univ.filter fun β ↦ π.top β < π.top α) := by
    ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ (lt_or_eq_of_le h).elim Or.inr (fun e ↦ Or.inl (π.top.injective e)),
      fun h ↦ h.elim (fun e ↦ e ▸ le_rfl) le_of_lt⟩
  rw [ietTopRight_def, ietTopLeft_def, hsplit,
    Finset.sum_insert (by simp : α ∉ Finset.univ.filter fun β ↦ π.top β < π.top α), add_comm]

/-- Top subinterval `I_α^t(π, λ) = [∑_{π_t(β) < π_t(α)} λ_β, ∑_{π_t(β) ≤ π_t(α)} λ_β)`. -/
def ietTopSubinterval (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) : Set ℝ :=
  Set.Ico (ietTopLeft π ℓ α) (ietTopRight π ℓ α)

/-- Definitional half-open interval formula for `Dynamics.ietTopSubinterval`. -/
lemma ietTopSubinterval_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) : ietTopSubinterval π ℓ α =
    Set.Ico (∑ β with π.top β < π.top α, ℓ β) (∑ β with π.top β ≤ π.top α, ℓ β) := rfl

/-- Membership characterization for the top subinterval `ietTopSubinterval π ℓ α`. -/
@[simp, grind =] lemma mem_ietTopSubinterval_iff {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} {α : 𝒜} {x : ℝ} :
    x ∈ ietTopSubinterval π ℓ α ↔ ietTopLeft π ℓ α ≤ x ∧ x < ietTopRight π ℓ α := Set.mem_Ico

/-- Bottom subinterval `I_α^b(π, λ) = [∑_{π_b(β) < π_b(α)} λ_β, ∑_{π_b(β) ≤ π_b(α)} λ_β)`. -/
def ietBotSubinterval (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) : Set ℝ := ietTopSubinterval π.swap ℓ α

/-- Definitional half-open interval formula for `Dynamics.ietBotSubinterval`. -/
lemma ietBotSubinterval_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) : ietBotSubinterval π ℓ α =
    Set.Ico (∑ β with π.bot β < π.bot α, ℓ β) (∑ β with π.bot β ≤ π.bot α, ℓ β) := rfl

/-- Swapping `π` exchanges top subintervals with bottom subintervals. -/
@[simp, grind =] lemma ietTopSubinterval_swap (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    ietTopSubinterval π.swap ℓ α = ietBotSubinterval π ℓ α := rfl

/-- Swapping `π` exchanges bottom subintervals with top subintervals. -/
@[simp, grind =] lemma ietBotSubinterval_swap (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    ietBotSubinterval π.swap ℓ α = ietTopSubinterval π ℓ α := rfl

/-- Every top subinterval `ietTopSubinterval π ℓ α` is Borel measurable. -/
lemma measurableSet_ietTopSubinterval (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    MeasurableSet (ietTopSubinterval π ℓ α) := measurableSet_Ico

/-- Every bottom subinterval `ietBotSubinterval π ℓ α` is Borel measurable. -/
lemma measurableSet_ietBotSubinterval (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    MeasurableSet (ietBotSubinterval π ℓ α) := measurableSet_Ico

/-- Lebesgue measure of the top subinterval `ietTopSubinterval π ℓ α`. -/
@[simp, grind =] lemma volume_ietTopSubinterval (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    volume (ietTopSubinterval π ℓ α) = ENNReal.ofReal (ℓ α) := by
  simp [ietTopSubinterval, ietTopRight_eq_add]

/-- Lebesgue measure of the bottom subinterval `ietBotSubinterval π ℓ α`. -/
@[simp, grind =] lemma volume_ietBotSubinterval (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    volume (ietBotSubinterval π ℓ α) = ENNReal.ofReal (ℓ α) := volume_ietTopSubinterval π.swap ℓ α

/-- Real-valued Lebesgue measure of `ietTopSubinterval π ℓ α` for nonnegative lengths `ℓ`. -/
lemma volume_real_ietTopSubinterval (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) (α : 𝒜) :
    volume.real (ietTopSubinterval π ℓ α) = ℓ α := by
  simp [ietTopSubinterval, ietTopRight_eq_add, Real.volume_real_Ico, hℓ α]

/-- Real-valued Lebesgue measure of `ietBotSubinterval π ℓ α` for nonnegative lengths `ℓ`. -/
lemma volume_real_ietBotSubinterval (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) (α : 𝒜) :
    volume.real (ietBotSubinterval π ℓ α) = ℓ α := volume_real_ietTopSubinterval π.swap hℓ α

/-- If `π.top α < π.top β` and `ℓ` is nonnegative, then `ietTopRight π ℓ α ≤ ietTopLeft π ℓ β`. -/
lemma ietTopRight_le_ietTopLeft_of_lt {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) {α β : 𝒜}
    (h : π.top α < π.top β) : ietTopRight π ℓ α ≤ ietTopLeft π ℓ β :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun _ hγ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢; exact hγ.trans_lt h)
    fun γ _ _ ↦ hℓ γ

/-- For nonnegative lengths `ℓ`, every top left endpoint `ietTopLeft π ℓ α` is nonnegative. -/
lemma ietTopLeft_nonneg {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) (α : 𝒜) :
    0 ≤ ietTopLeft π ℓ α := Finset.sum_nonneg fun γ _ ↦ hℓ γ

/-- For nonnegative lengths `ℓ`, every top right endpoint is bounded by `ietTotalLength ℓ`. -/
lemma ietTopRight_le_total {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) (α : 𝒜) :
    ietTopRight π ℓ α ≤ ietTotalLength ℓ := Finset.sum_le_univ_sum_of_nonneg hℓ

/-- The right endpoint of the rightmost top subinterval equals `ietTotalLength ℓ`. -/
@[grind =] lemma ietTopRight_topRightLabel [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    ietTopRight π ℓ (topRightLabel π) = ietTotalLength ℓ := by
  rw [ietTopRight_def, ietTotalLength_apply]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def,
    coe_top_topRightLabel]; have := (π.top β).isLt; omega

/-- The left endpoint of the rightmost top subinterval equals
`ietTotalLength ℓ - ℓ (topRightLabel π)`. -/
@[simp, grind =] lemma ietTopLeft_topRightLabel [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    ietTopLeft π ℓ (topRightLabel π) = ietTotalLength ℓ - ℓ (topRightLabel π) := by
  linarith [ietTopRight_eq_add π ℓ (topRightLabel π), ietTopRight_topRightLabel π ℓ]

/-- The right endpoint of the rightmost bottom subinterval equals `ietTotalLength ℓ`. -/
@[grind =] lemma ietTopRight_swap_botRightLabel [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    ietTopRight π.swap ℓ (botRightLabel π) = ietTotalLength ℓ := ietTopRight_topRightLabel π.swap ℓ

/-- The left endpoint of the rightmost bottom subinterval equals
`ietTotalLength ℓ - ℓ (botRightLabel π)`. -/
@[simp, grind =] lemma ietTopLeft_swap_botRightLabel [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    ietTopLeft π.swap ℓ (botRightLabel π) = ietTotalLength ℓ - ℓ (botRightLabel π) :=
  ietTopLeft_topRightLabel π.swap ℓ

/-- The top subintervals `I_α^t(π, λ)` are pairwise disjoint for nonnegative length vectors. -/
theorem pairwise_disjoint_ietTopSubinterval (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) :
    Pairwise (Disjoint on ietTopSubinterval π ℓ) := by
  intro α β hne; change Disjoint (ietTopSubinterval π ℓ α) (ietTopSubinterval π ℓ β)
  rw [Set.disjoint_left]; intro x hxα hxβ
  rcases lt_trichotomy (π.top α) (π.top β) with hlt | heq | hgt
  · linarith [ietTopRight_le_ietTopLeft_of_lt hℓ hlt, hxα.2, hxβ.1]
  · exact hne (π.top.injective heq)
  · linarith [ietTopRight_le_ietTopLeft_of_lt hℓ hgt, hxβ.2, hxα.1]

/-- The bottom subintervals `I_α^b(π, λ)` are pairwise disjoint for nonnegative length vectors. -/
theorem pairwise_disjoint_ietBotSubinterval (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) :
    Pairwise (Disjoint on ietBotSubinterval π ℓ) := pairwise_disjoint_ietTopSubinterval π.swap hℓ

/-- Every top subinterval `I_α^t(π, λ)` is contained in `ietInterval ℓ` for nonnegative `ℓ`. -/
lemma ietTopSubinterval_subset_ietInterval (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ : ∀ γ, 0 ≤ ℓ γ) (α : 𝒜) : ietTopSubinterval π ℓ α ⊆ ietInterval ℓ :=
  fun _ hx ↦ ⟨(ietTopLeft_nonneg hℓ α).trans hx.1, hx.2.trans_le (ietTopRight_le_total hℓ α)⟩

/-- Every bottom subinterval `I_α^b(π, λ)` is contained in `ietInterval ℓ` for nonnegative `ℓ`. -/
lemma ietBotSubinterval_subset_ietInterval (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ : ∀ γ, 0 ≤ ℓ γ) (α : 𝒜) : ietBotSubinterval π ℓ α ⊆ ietInterval ℓ :=
  ietTopSubinterval_subset_ietInterval π.swap hℓ α

/-- The union of all top subintervals `I_α^t(π, λ)` equals `J(λ) = [0, |λ|)`. -/
theorem iUnion_ietTopSubinterval (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) :
    (⋃ α : 𝒜, ietTopSubinterval π ℓ α) = ietInterval ℓ := by
  refine Subset.antisymm (iUnion_subset fun α ↦ ietTopSubinterval_subset_ietInterval π hℓ α) ?_
  let P : ℕ → ℝ := fun k ↦ ∑ β with (π.top β : ℕ) < k, ℓ β
  have hPm : P (Fintype.card 𝒜) = ietTotalLength ℓ := by
    dsimp only [P]; rw [ietTotalLength_apply]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext; simp
  have hstep : ∀ k (hk : k < Fintype.card 𝒜),
      Set.Ico (P k) (P (k + 1)) = ietTopSubinterval π ℓ (π.top.symm ⟨k, hk⟩) := by
    intro k hk; have hα : (π.top (π.top.symm ⟨k, hk⟩) : ℕ) = k := by simp
    have hflt : (Finset.univ.filter fun β ↦ (π.top β : ℕ) < k + 1) =
        (Finset.univ.filter fun β ↦ π.top β ≤ π.top (π.top.symm ⟨k, hk⟩)) := by
      ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, hα]; omega
    rw [ietTopSubinterval, ietTopLeft_def, ietTopRight_def, ← hflt]; dsimp only [P]; congr 1
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hα]
  have hcov : ∀ n ≤ Fintype.card 𝒜, Set.Ico 0 (P n) ⊆ ⋃ α : 𝒜, ietTopSubinterval π ℓ α := by
    intro n hn; induction n with
    | zero => simp [P]
    | succ k ih =>
      intro y hy; by_cases hyk : y < P k
      · exact ih (Nat.le_of_succ_le hn) ⟨hy.1, hyk⟩
      · exact mem_iUnion.mpr ⟨π.top.symm ⟨k, hn⟩, hstep k hn ▸ ⟨le_of_not_gt hyk, hy.2⟩⟩
  intro x hx; rw [mem_ietInterval_iff, ← hPm] at hx; exact hcov (Fintype.card 𝒜) le_rfl hx

/-- The union of all bottom subintervals `I_α^b(π, λ)` equals `J(λ) = [0, |λ|)`. -/
theorem iUnion_ietBotSubinterval (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) :
    (⋃ α : 𝒜, ietBotSubinterval π ℓ α) = ietInterval ℓ := iUnion_ietTopSubinterval π.swap hℓ

/-- Skew-symmetric homological intersection matrix `Ω^π ∈ ℤ^{𝒜 × 𝒜}` with entries
`Ω^π_{α, β} = 1_{π_t(α) < π_t(β) ∧ π_b(α) > π_b(β)} - 1_{π_t(α) > π_t(β) ∧ π_b(α) < π_b(β)}`. -/
def ietIntersectionMatrix (π : PermPair 𝒜) : Matrix 𝒜 𝒜 ℤ :=
  Matrix.of fun α β ↦ (if π.top α < π.top β ∧ π.bot β < π.bot α then (1 : ℤ) else 0) -
    (if π.top β < π.top α ∧ π.bot α < π.bot β then (1 : ℤ) else 0)

/-- Definitional matrix formula for `Dynamics.ietIntersectionMatrix`. -/
lemma ietIntersectionMatrix_def (π : PermPair 𝒜) : ietIntersectionMatrix π = Matrix.of fun α β ↦
    (if π.top α < π.top β ∧ π.bot β < π.bot α then (1 : ℤ) else 0) -
      (if π.top β < π.top α ∧ π.bot α < π.bot β then (1 : ℤ) else 0) := rfl

/-- Entry evaluation of `ietIntersectionMatrix π` at `(α, β)`. -/
@[simp, grind =] lemma ietIntersectionMatrix_apply (π : PermPair 𝒜) (α β : 𝒜) :
    ietIntersectionMatrix π α β = (if π.top α < π.top β ∧ π.bot β < π.bot α then (1 : ℤ) else 0) -
      (if π.top β < π.top α ∧ π.bot α < π.bot β then (1 : ℤ) else 0) := rfl

/-- Diagonal entries of `ietIntersectionMatrix π` vanish. -/
@[grind =] lemma ietIntersectionMatrix_diag (π : PermPair 𝒜) (α : 𝒜) :
    ietIntersectionMatrix π α α = 0 := by simp

/-- `ietIntersectionMatrix π` is skew-symmetric: `(Ω^π)ᵀ = -Ω^π`. -/
@[simp, grind =] lemma ietIntersectionMatrix_transpose (π : PermPair 𝒜) :
    (ietIntersectionMatrix π)ᵀ = -ietIntersectionMatrix π := by
  ext α β; simp only [Matrix.transpose_apply, Matrix.neg_apply, ietIntersectionMatrix_apply]; omega

/-- Swapping `π` negates the intersection matrix `ietIntersectionMatrix π`. -/
@[simp, grind =] lemma ietIntersectionMatrix_swap (π : PermPair 𝒜) :
    ietIntersectionMatrix π.swap = -ietIntersectionMatrix π := by
  ext α β; simp only [ietIntersectionMatrix_apply, PermPair.swap_top, PermPair.swap_bot,
    Matrix.neg_apply, and_comm]; omega

/-- Translation vector `w(π, λ) = Ω^π λ ∈ ℝ^𝒜` of an interval exchange transformation. -/
def ietTranslationVec (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : 𝒜 → ℝ :=
  (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *ᵥ ℓ

/-- Definitional matrix-vector product formula for `Dynamics.ietTranslationVec`. -/
lemma ietTranslationVec_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    ietTranslationVec π ℓ = (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *ᵥ ℓ := rfl

/-- Swapping `π` negates the translation vector `ietTranslationVec π ℓ`. -/
@[simp, grind =] lemma ietTranslationVec_swap (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    ietTranslationVec π.swap ℓ = -ietTranslationVec π ℓ := by
  ext α; simp only [ietTranslationVec, Matrix.mulVec, dotProduct, Matrix.map_apply,
    ietIntersectionMatrix_swap, Matrix.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
    Pi.neg_apply]

/-- On each label `α`, `(Ω^π λ)_α` equals `ietTopLeft π.swap ℓ α - ietTopLeft π ℓ α`. -/
@[simp, grind =] theorem ietTranslationVec_apply (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    ietTranslationVec π ℓ α = ietTopLeft π.swap ℓ α - ietTopLeft π ℓ α := by
  have hpt : ∀ β : 𝒜, ((ietIntersectionMatrix π α β : ℤ) : ℝ) * ℓ β =
      (if π.bot β < π.bot α then ℓ β else 0) - (if π.top β < π.top α then ℓ β else 0) := by
    intro β; by_cases hne : β = α
    · subst hne; simp
    · rcases lt_or_gt_of_ne (fun h ↦ hne (π.top.injective h)) with ht | ht <;>
        rcases lt_or_gt_of_ne (fun h ↦ hne (π.bot.injective h)) with hb | hb <;>
        simp [ht, hb, not_lt.mpr ht.le, not_lt.mpr hb.le]
  simp only [ietTranslationVec, Matrix.mulVec, dotProduct, Matrix.map_apply, hpt,
    Finset.sum_sub_distrib]
  rw [ietTopLeft_def, ietTopLeft_def, PermPair.swap_top, Finset.sum_filter, Finset.sum_filter]

/-- Interval exchange map `T_{(π, λ)} : ℝ → ℝ` translating `I_α^t` by `(Ω^π λ)_α` onto `I_α^b`. -/
noncomputable def ietMap (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (x : ℝ) : ℝ :=
  let := Classical.propDecidable
  if h : ∃ α : 𝒜, x ∈ ietTopSubinterval π ℓ α then x + ietTranslationVec π ℓ h.choose else x

/-- Definitional piecewise formula for `Dynamics.ietMap`. -/
lemma ietMap_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (x : ℝ) : ietMap π ℓ x =
    (let := Classical.propDecidable
     if h : ∃ α : 𝒜, x ∈ ietTopSubinterval π ℓ α then x + ietTranslationVec π ℓ h.choose
     else x) := rfl

/-- Evaluation of `ietMap π ℓ` on a top subinterval `I_α^t(π, λ)`. -/
theorem ietMap_of_mem_ietTopSubinterval {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) {α : 𝒜}
    {x : ℝ} (hx : x ∈ ietTopSubinterval π ℓ α) : ietMap π ℓ x = x + ietTranslationVec π ℓ α := by
  have hex : ∃ β : 𝒜, x ∈ ietTopSubinterval π ℓ β := ⟨α, hx⟩
  have hch : hex.choose = α := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval π hℓ hne) hex.choose_spec hx
  rw [ietMap_def]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hex), hch]

/-- Outside `ietInterval ℓ`, `ietMap π ℓ` acts as the identity when `ℓ` is nonnegative. -/
lemma ietMap_of_notMem_ietInterval {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) {x : ℝ}
    (hx : x ∉ ietInterval ℓ) : ietMap π ℓ x = x := by
  have hnot : ¬ ∃ α, x ∈ ietTopSubinterval π ℓ α :=
    fun ⟨α, hα⟩ ↦ hx (ietTopSubinterval_subset_ietInterval π hℓ α hα)
  rw [ietMap_def]; dsimp only; rw [dite_eq_right_of_eq_false (eq_false hnot)]

/-- `ietMap π ℓ` sends each point of `I_α^t(π, λ)` into `I_α^b(π, λ)` for nonnegative `ℓ`. -/
lemma ietMap_mem_ietBotSubinterval {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) {α : 𝒜}
    {x : ℝ} (hx : x ∈ ietTopSubinterval π ℓ α) : ietMap π ℓ x ∈ ietBotSubinterval π ℓ α := by
  rw [ietMap_of_mem_ietTopSubinterval hℓ hx, ietTranslationVec_apply, ietBotSubinterval,
    mem_ietTopSubinterval_iff, ietTopRight_eq_add]
  rw [mem_ietTopSubinterval_iff, ietTopRight_eq_add] at hx; constructor <;> linarith

/-- Any `[a, b) ⊆ I_α^t(π, λ)` is translated rigidly onto `[a + (Ω^π λ)_α, b + (Ω^π λ)_α)`. -/
theorem image_ietMap_Ico_of_subset {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) {α : 𝒜}
    {a b : ℝ} (hsub : Set.Ico a b ⊆ ietTopSubinterval π ℓ α) :
    ietMap π ℓ '' Set.Ico a b =
      Set.Ico (a + ietTranslationVec π ℓ α) (b + ietTranslationVec π ℓ α) := by
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro y ⟨x, hx, rfl⟩; rw [ietMap_of_mem_ietTopSubinterval hℓ (hsub hx)]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx : y - ietTranslationVec π ℓ α ∈ Set.Ico a b := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact ⟨y - ietTranslationVec π ℓ α, hx,
    by rw [ietMap_of_mem_ietTopSubinterval hℓ (hsub hx)]; ring⟩

/-- The image of the top subinterval `I_α^t(π, λ)` under `ietMap π ℓ` is `I_α^b(π, λ)`. -/
lemma image_ietMap_ietTopSubinterval (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) (α : 𝒜) :
    ietMap π ℓ '' ietTopSubinterval π ℓ α = ietBotSubinterval π ℓ α := by
  rw [ietTopSubinterval, image_ietMap_Ico_of_subset hℓ Subset.rfl, ietTranslationVec_apply,
    ietTopRight_eq_add, ietBotSubinterval, ietTopSubinterval, ietTopRight_eq_add]; congr 1 <;> ring

/-- `ietMap π.swap ℓ` is the two-sided inverse of `ietMap π ℓ` on `ℝ` (and hence on `J(λ)`). -/
@[simp, grind =] theorem ietMap_swap_ietMap (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ : ∀ γ, 0 ≤ ℓ γ) (x : ℝ) : ietMap π.swap ℓ (ietMap π ℓ x) = x := by
  by_cases hx : x ∈ ietInterval ℓ
  · rw [← iUnion_ietTopSubinterval π hℓ, mem_iUnion] at hx; rcases hx with ⟨α, hxα⟩
    rw [ietMap_of_mem_ietTopSubinterval hℓ (ietMap_mem_ietBotSubinterval hℓ hxα),
      ietMap_of_mem_ietTopSubinterval hℓ hxα, ietTranslationVec_swap, Pi.neg_apply]; ring
  · rw [ietMap_of_notMem_ietInterval hℓ hx, ietMap_of_notMem_ietInterval hℓ hx]

/-- Right-inverse identity `ietMap π ℓ (ietMap π.swap ℓ x) = x` for nonnegative `ℓ`. -/
@[simp, grind =] theorem ietMap_ietMap_swap (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ : ∀ γ, 0 ≤ ℓ γ) (x : ℝ) : ietMap π ℓ (ietMap π.swap ℓ x) = x :=
  ietMap_swap_ietMap π.swap hℓ x

/-- `ietMap π ℓ` maps `ietInterval ℓ` bijectively onto itself. -/
theorem bijOn_ietMap (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) :
    Set.BijOn (ietMap π ℓ) (ietInterval ℓ) (ietInterval ℓ) := by
  have hmaps : ∀ π₁ : PermPair 𝒜, Set.MapsTo (ietMap π₁ ℓ) (ietInterval ℓ) (ietInterval ℓ) := by
    intro π₁ x hx; rw [← iUnion_ietTopSubinterval π₁ hℓ, mem_iUnion] at hx; rcases hx with ⟨α, hxα⟩
    exact ietBotSubinterval_subset_ietInterval π₁ hℓ α (ietMap_mem_ietBotSubinterval hℓ hxα)
  refine ⟨hmaps π, fun x _ y _ hxy ↦ ?_, fun y hy ↦ ⟨ietMap π.swap ℓ y, hmaps π.swap hy,
    ietMap_ietMap_swap π hℓ y⟩⟩
  simpa [ietMap_swap_ietMap π hℓ] using congrArg (ietMap π.swap ℓ) hxy

/-- `ietMap π ℓ` is Borel measurable on `ℝ`. -/
theorem measurable_ietMap (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) :
    Measurable (ietMap π ℓ) := by
  classical
  have heq : ietMap π ℓ = fun x ↦ (ietInterval ℓ)ᶜ.indicator id x +
      ∑ α : 𝒜, (ietTopSubinterval π ℓ α).indicator (· + ietTranslationVec π ℓ α) x := by
    ext x; by_cases hx : x ∈ ietInterval ℓ
    · have hnc : x ∉ (ietInterval ℓ)ᶜ := by simp [hx]
      rw [← iUnion_ietTopSubinterval π hℓ, mem_iUnion] at hx; rcases hx with ⟨α, hxα⟩
      rw [ietMap_of_mem_ietTopSubinterval hℓ hxα, Set.indicator_of_notMem hnc, zero_add,
        Finset.sum_eq_single α (fun β _ hβα ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval π hℓ hβα.symm) hxα) _)
          (by simp), Set.indicator_of_mem hxα]
    · rw [ietMap_of_notMem_ietInterval hℓ hx, Set.indicator_of_mem (show x ∈ (ietInterval ℓ)ᶜ
        from hx), id_eq, Finset.sum_eq_zero fun α _ ↦ Set.indicator_of_notMem
          (fun hxα ↦ hx (ietTopSubinterval_subset_ietInterval π hℓ α hxα)) _, add_zero]
  rw [heq]; exact (measurable_id.indicator (measurableSet_ietInterval ℓ).compl).add
    (Finset.measurable_sum .univ fun α _ ↦
      (measurable_id.add_const _).indicator (measurableSet_ietTopSubinterval π ℓ α))

/-- `ietMap π ℓ` preserves restricted Lebesgue measure `volume.restrict (ietInterval ℓ)`. -/
theorem measurePreserving_ietMap (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) :
    MeasurePreserving (ietMap π ℓ)
      (volume.restrict (ietInterval ℓ)) (volume.restrict (ietInterval ℓ)) := by
  have hm := measurable_ietMap π hℓ
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hs.preimage hm), Measure.restrict_apply hs]
  have hpre : ietMap π ℓ ⁻¹' s ∩ ietInterval ℓ =
      ⋃ α : 𝒜, ietTopSubinterval π ℓ α ∩ (· + ietTranslationVec π ℓ α) ⁻¹' s := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_iUnion]; refine ⟨fun ⟨hxs, hx⟩ ↦ ?_,
      fun ⟨α, hxα, hxs⟩ ↦ ⟨(ietMap_of_mem_ietTopSubinterval hℓ hxα).symm ▸ hxs,
        ietTopSubinterval_subset_ietInterval π hℓ α hxα⟩⟩
    rw [← iUnion_ietTopSubinterval π hℓ, mem_iUnion] at hx; rcases hx with ⟨α, hxα⟩
    exact ⟨α, hxα, ietMap_of_mem_ietTopSubinterval hℓ hxα ▸ hxs⟩
  rw [hpre, (by rw [← iUnion_ietBotSubinterval π hℓ, inter_iUnion] :
      s ∩ ietInterval ℓ = ⋃ α, s ∩ ietBotSubinterval π ℓ α), measure_iUnion, measure_iUnion]
  · refine tsum_congr fun α ↦ ?_
    have himg : (· + ietTranslationVec π ℓ α) ⁻¹' (s ∩ ietBotSubinterval π ℓ α) =
        ietTopSubinterval π ℓ α ∩ (· + ietTranslationVec π ℓ α) ⁻¹' s := by
      ext x; simp only [mem_preimage, mem_inter_iff, ietBotSubinterval, mem_ietTopSubinterval_iff,
        ietTopRight_eq_add, ietTranslationVec_apply]
      exact ⟨fun ⟨hxs, _, _⟩ ↦ ⟨⟨by linarith, by linarith⟩, hxs⟩,
        fun ⟨⟨_, _⟩, hxs⟩ ↦ ⟨hxs, by linarith, by linarith⟩⟩
    rw [← himg, measure_preimage_add_right]
  · exact fun _ _ h ↦ (pairwise_disjoint_ietBotSubinterval π hℓ h).mono
      inter_subset_right inter_subset_right
  · exact fun α ↦ hs.inter (measurableSet_ietBotSubinterval π ℓ α)
  · exact fun _ _ h ↦ (pairwise_disjoint_ietTopSubinterval π hℓ h).mono
      inter_subset_left inter_subset_left
  · exact fun α ↦ (measurableSet_ietTopSubinterval π ℓ α).inter
      (hs.preimage (measurable_id.add_const _))

/-- Action of the real-cast elementary matrix `elemAddMat i j` on a vector `v : 𝒜 → ℝ`. -/
lemma elemAddMat_mulVec [DecidableEq 𝒜] (i j : 𝒜) (v : 𝒜 → ℝ) (α : 𝒜) :
    ((elemAddMat i j).map (Int.cast : ℤ → ℝ) *ᵥ v) α = v α + if α = i then v j else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, elemAddMat_apply, Int.cast_add, add_mul,
    Finset.sum_add_distrib, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul]
  by_cases hα : α = i <;> simp [hα]

end Combinatorics

end Dynamics
